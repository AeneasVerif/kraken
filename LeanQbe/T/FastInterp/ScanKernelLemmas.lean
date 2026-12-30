/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.ScanKernel
public import LeanQbe.T.FastInterp.ScanKernelRefLemmas
public import LeanQbe.T.FastInterp.ScanKernelDecLemmas
public import LeanQbe.T.FastInterp.IndirectScanKernel

import LeanQbe.T.FastInterp.MemLemmas
import LeanQbe.T.FastInterp.FrameLemmas
import LeanQbe.T.FastInterp.FuseLiveLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas
import LeanQbe.T.FastInterp.IndirectScanKernelBaseLemmas
import LeanQbe.T.FastInterp.KernelMatchKit

/-!
# Soundness & Refinement Proofs for `ScanKernel` (`LeanQbe.T.FastInterp.ScanKernelLemmas`)
Re-exports `ScanKernelRefLemmas` & `ScanKernelDecLemmas`, and proves `checkScanU8WsAt_sound`,
`scanU8Ws_concrete_equiv`, `checkScanU32OrEqAt_sound`, `checkScanU32ShlEqAt_sound`,
`checkIndU32U32CountAt_local`, and `checkIndWatchCountAt_local` (`<= std3`, `0` sorry). -/
namespace LeanQbe.T.FastInterp
open LeanQbe.T
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
/-! ## 1. Pure Arithmetic, `AVM.step`, and Shared Sparse-Cases Peeling Helpers -/
section
variable {α : Type} {a b c d e f g h i : α} {l : List α}
private theorem sc_m0 : a ∈ a :: l := .head l
private theorem sc_m1 : b ∈ a :: b :: l := .tail _ sc_m0
private theorem sc_m2 : c ∈ a :: b :: c :: l := .tail _ sc_m1
private theorem sc_m3 : d ∈ a :: b :: c :: d :: l := .tail _ sc_m2
private theorem sc_m4 : e ∈ a :: b :: c :: d :: e :: l := .tail _ sc_m3
private theorem sc_m5 : f ∈ a :: b :: c :: d :: e :: f :: l := .tail _ sc_m4
private theorem sc_m6 : g ∈ a :: b :: c :: d :: e :: f :: g :: l := .tail _ sc_m5
private theorem sc_m7 : h ∈ a :: b :: c :: d :: e :: f :: g :: h :: l := .tail _ sc_m6
private theorem sc_m8 : i ∈ a :: b :: c :: d :: e :: f :: g :: h :: i :: l := .tail _ sc_m7
end
section
variable {a b c d e f g j m : Bool} {R : Prop}
private theorem ba2 (h : (a && b) = true) (k : a = true → b = true → R) : R := by
  cases a <;> cases b <;> first | exact k rfl rfl | exact nomatch h
private theorem ba3 (h : (a && b && c) = true) (k : a = true → b = true → c = true → R) : R :=
  ba2 h fun h1 hc => ba2 h1 fun ha hb => k ha hb hc
private theorem ba4 (h : (a && b && c && d) = true)
    (k : a = true → b = true → c = true → d = true → R) : R :=
  ba2 h fun h1 hd => ba3 h1 fun ha hb hc => k ha hb hc hd
private theorem ba5 (h : (a && b && c && d && e) = true)
    (k : a = true → b = true → c = true → d = true → e = true → R) : R :=
  ba2 h fun h1 he => ba4 h1 fun ha hb hc hd => k ha hb hc hd he
private theorem ba6 (h : (a && b && c && d && e && f) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → R) : R :=
  ba2 h fun h1 hf => ba5 h1 fun ha hb hc hd he => k ha hb hc hd he hf
private theorem ba7 (h : (a && b && c && d && e && f && g) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → g = true → R) : R :=
  ba2 h fun h1 hg => ba6 h1 fun ha hb hc hd he hf => k ha hb hc hd he hf hg
private theorem ba8 (h : (a && b && c && d && e && f && g && j) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → g = true →
      j = true → R) : R :=
  ba2 h fun h1 hj => ba7 h1 fun ha hb hc hd he hf hg => k ha hb hc hd he hf hg hj
private theorem ba9 (h : (a && b && c && d && e && f && g && j && m) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → g = true →
      j = true → m = true → R) : R :=
  ba2 h fun h1 hm => ba8 h1 fun ha hb hc hd he hf hg hj => k ha hb hc hd he hf hg hj hm
end
private theorem sc_all_lt {l : List Slot} {ns : Nat} (h : l.all (·.toNat < ns) = true)
    {s : Slot} (hm : s ∈ l) : s.toNat < ns := of_decide_eq_true (List.all_eq_true.mp h s hm)
private theorem sc_notIn {l : List Slot} {t s : Slot} (h : l.all (· != t) = true) (hm : s ∈ l) :
    s ≠ t := bne_iff_ne.mp (List.all_eq_true.mp h s hm)
private theorem sc_all_notIn {ts cs : List Slot} (h : ts.all (fun t => cs.all (· != t)) = true)
    {t c : Slot} (ht : t ∈ ts) (hc : c ∈ cs) : c ≠ t := sc_notIn (List.all_eq_true.mp h t ht) hc
private theorem sc_all_dead2 {ts : List Slot} {a b : Array Bool}
    (h : ts.all (fun t => !(a.getD t.toNat false) && !(b.getD t.toNat false)) = true)
    {t : Slot} (ht : t ∈ ts) : a.getD t.toNat false = false ∧ b.getD t.toNat false = false :=
  ba2 (List.all_eq_true.mp h t ht) fun h1 h2 =>
    ⟨Bool.not_eq_true' .. |>.mp h1, Bool.not_eq_true' .. |>.mp h2⟩
private theorem sc_all_pair_ne {ts : List Slot} {p q : Slot}
    (h : ts.all (fun t => t != p && t != q) = true) {t : Slot} (ht : t ∈ ts) : t ≠ p ∧ t ≠ q :=
  ba2 (List.all_eq_true.mp h t ht) fun h1 h2 => ⟨bne_iff_ne.mp h1, bne_iff_ne.mp h2⟩
private theorem sc_or2_eq {a b c d : Slot}
    (h : ((a == c && b == d) || (a == d && b == c)) = true) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  (Bool.or_eq_true .. |>.mp h).elim
    (fun h1 => Or.inl (ba2 h1 fun x y => ⟨beq_iff_eq.mp x, beq_iff_eq.mp y⟩))
    (fun h2 => Or.inr (ba2 h2 fun x y => ⟨beq_iff_eq.mp x, beq_iff_eq.mp y⟩))
private theorem sc_not_f {b : Bool} (h : (!b) = true) : b = false := Bool.not_eq_true' b |>.mp h
private theorem sc_lt_add {a b c d : Nat} (h : a + b < c) (hd : Nat.ble d b = true := by rfl) :
    a + d < c := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_ble_eq_true hd) a) h
private theorem sc_lt_add1 {a b c d : Nat} (h : a + b < c)
    (hd : Nat.ble (d + 1) b = true := by rfl) : a + d + 1 < c :=
  Nat.lt_of_le_of_lt (Nat.add_assoc a d 1 ▸ Nat.add_le_add_left (Nat.le_of_ble_eq_true hd) a) h
private theorem sc_dite_some {P : Prop} [Decidable P] {α : Type} {f : P → Option α} {x : α}
    (h : (if hp : P then f hp else none) = some x) : ∃ hp : P, f hp = some x :=
  if hp : P then ⟨hp, by rwa [dite_eq_left hp] at h⟩ else by rw [dite_eq_right hp] at h; cases h
private theorem sc_set_step {P : Prog} {pc0 pc1 : USize} {hi0 hi mem : ByteArray} {ns : Nat}
    {s : Slot} {v : UInt64} (hsz : hi0.size = hi.size) (hhi : hi.size < USize.size)
    (hns : ns * 8 ≤ hi.size) (hs : Frame.SlotOk hi0 s)
    (hst : LocalSteps P pc0 hi0 mem pc1 (Frame.set hi0 s v hs (hsz ▸ hhi)) mem) :
    ∃ hi', LocalSteps P pc0 hi0 mem pc1 hi' mem ∧ hi'.size = hi.size ∧
      hi'.size < USize.size ∧ ns * 8 ≤ hi'.size ∧ getSlotD hi' s = v ∧
      ∀ t, t ≠ s → getSlotD hi' t = getSlotD hi0 t := by
  obtain ⟨hi', h1, h2, h3⟩ := setSlot_opaque (v := v) hs (hsz ▸ hhi)
  exact ⟨hi', h1 ▸ hst, h2.trans hsz, (h2.trans hsz) ▸ hhi, (h2.trans hsz) ▸ hns,
    (h3 s).trans (ite_eq_left rfl), fun t ht => (h3 t).trans (ite_eq_right ht)⟩
private theorem sc_ne_of_dead1 {a : Array Bool} {u : Nat} {t : Slot}
    (hl : a.getD u false = true) (hd : a.getD t.toNat false = false) : u ≠ t.toNat :=
  fun h => by rw [h, hd] at hl; cases hl
private theorem sc_ne_of_dead2 {a b : Array Bool} {u : Nat} {t : Slot}
    (hl : a.getD u false = true ∨ b.getD u false = true)
    (ha : a.getD t.toNat false = false) (hb : b.getD t.toNat false = false) : u ≠ t.toNat :=
  hl.elim (fun h => sc_ne_of_dead1 h ha) (fun h => sc_ne_of_dead1 h hb)
private theorem sc_slot_ne_dead1 {a : Array Bool} {s t : Slot}
    (hl : a.getD s.toNat false = true) (hd : a.getD t.toNat false = false) : s ≠ t :=
  fun h => sc_ne_of_dead1 hl hd (congrArg UInt16.toNat h)
private theorem sc_slot_ne_dead2 {liveIn : Array (Array Bool)} {a b : Nat} {c : Bool} {s t : Slot}
    (hl : (liveIn.getD (if c then a else b) #[]).getD s.toNat false = true)
    (ha : (liveIn.getD a #[]).getD t.toNat false = false)
    (hb : (liveIn.getD b #[]).getD t.toNat false = false) : s ≠ t := by
  cases c; exact sc_slot_ne_dead1 hl hb; exact sc_slot_ne_dead1 hl ha
private theorem sc_comm_ok {hi : ByteArray} {a b x y : Slot} (hm : indCommArg? a b x = some y)
    (hx : Frame.SlotOk hi x) (hy : Frame.SlotOk hi y) : Frame.SlotOk hi a ∧ Frame.SlotOk hi b := by
  rcases indCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩; exact ⟨hx, hy⟩; exact ⟨hy, hx⟩
private theorem sc_u64_add1_toNat {i lim : UInt64} (hlt : i < lim) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlt lim.toNat_lt)
private theorem sc_u64_add1_of_lt_max {i : UInt64} (hnw : i < 0xffffffffffffffff) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hnw (by decide : 2 ^ 64 - 1 < 2 ^ 64))
private theorem sc_watchCount_step_lt {base lim i : UInt64} {memSz : Nat} {b : Bool}
    (hsz : memSz < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ memSz) (hlt : i < lim) :
    lim.toNat - (if b then i + 1 else i + 2).toNat < lim.toNat - i.toNat := by
  have h1 : (i.toNat + 1) * 4 ≤ 2 ^ 64 := Nat.le_trans (Nat.mul_le_mul_right 4 hlt)
    (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hfit (Nat.le_of_lt hsz)))
      USize.size_le)
  have h5 : i.toNat + 2 < (i.toNat + 1) * 4 := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by decide : 0 < 4)) 2)
      (Nat.add_lt_add_left (by decide : 2 < 4) _)
  have h2 : (i + 2).toNat = i.toNat + 2 := by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h5 h1)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, h2]
    exact Nat.sub_lt_sub_left hlt (Nat.lt_add_of_pos_right (by decide : 0 < 2))
  · simp only [↓reduceIte, sc_u64_add1_toNat hlt]
    exact Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _)
private theorem sc_watchCount_dec {base lim i : UInt64} {memSz m : Nat} {b : Bool}
    (hsz : memSz < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ memSz) (hlt : i < lim)
    (hle : lim.toNat - i.toNat ≤ m + 1) : lim.toNat - (if b then i + 1 else i + 2).toNat ≤ m :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (sc_watchCount_step_lt hsz hfit hlt) hle)
private theorem sc_sub_succ_lt_of_le {a b n : Nat} (hlt : b + 1 < a) (hle : a - b ≤ n) :
    a - (b + 1) < n :=
  Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_succ_lt hlt) (Nat.lt_succ_self b)) hle
private theorem sc_add_assoc1 (e st k : Nat) : e + (st + k) + 1 = e + (st + (k + 1)) := by
  rw [Nat.add_assoc, Nat.add_assoc]
private theorem sc_pre_lt {a b : Nat} {c : Bool} (h : (c || decide (a ≥ b)) = false) : a < b :=
  Nat.lt_of_not_le (decide_eq_false_iff_not.mp (Bool.or_eq_false_iff.mp h).2)
private theorem sc_u32_add_sub {e : Nat} {p : UInt32} (hle : e ≤ p.toNat) :
    p.toUSize.toNat = e + (p.toNat - e) := by rw [UInt32.toNat_toUSize, Nat.add_sub_of_le hle]
private theorem sc_u64_eq_of_le_sub0 {a b : UInt64} (hle : a ≤ b) (hsub : b.toNat - a.toNat = 0) :
    a = b := UInt64.toNat.inj (Nat.le_antisymm hle (Nat.le_of_sub_eq_zero hsub))
private theorem sc_u64_lt_of_sub_succ {a b : UInt64} {m : Nat} (hsub : b.toNat - a.toNat = m + 1) :
    a < b := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_sub_ne_zero (hsub ▸ Nat.succ_ne_zero m))
private theorem sc_u64_add1_eq_of_sub1 {a b : UInt64} (hinc : (a + 1).toNat = a.toNat + 1)
    (hsub : b.toNat - a.toNat = 1) : a + 1 = b := UInt64.toNat_inj.mp (by
  rw [hinc]; have h1 := Nat.sub_add_cancel
    (Nat.le_of_lt (Nat.lt_of_sub_ne_zero (hsub ▸ Nat.one_ne_zero)))
  rw [hsub, Nat.add_comm] at h1; exact h1)
private theorem sc_u64_add1_lt_of_sub_succ2 {a b : UInt64} {m : Nat}
    (hinc : (a + 1).toNat = a.toNat + 1) (hsub : b.toNat - a.toNat = m + 2) : a + 1 < b :=
  UInt64.lt_iff_toNat_lt.mpr (by
    rw [hinc]; have h1 := Nat.sub_add_cancel
      (Nat.le_of_lt (Nat.lt_of_sub_ne_zero (by rw [hsub]; exact Nat.succ_ne_zero _)))
    rw [hsub] at h1; rw [← h1, Nat.add_comm a.toNat 1]
    exact Nat.add_lt_add_right (Nat.lt_succ_of_le (Nat.le_add_left 1 m)) _)
private theorem sc_sub_add1_eq {a b m : Nat} (hsub : a - b = m + 1) : a - (b + 1) = m := by
  rw [Nat.sub_add_eq, hsub]; rfl
private theorem sc_sub_add1_eq2 {a b m : Nat} (hsub : a - b = m + 2) : a - (b + 1) = m + 1 := by
  rw [Nat.sub_add_eq, hsub]; rfl
private theorem sc_not_lt_of_sub0 {a b : UInt64} (hsub : b.toNat - a.toNat = 0) : ¬ a < b :=
  fun h => Nat.not_lt.mpr (Nat.le_of_sub_eq_zero hsub) (UInt64.lt_iff_toNat_lt.mp h)
private theorem sc_run_1 {P : Prog} {s s1 : AVM.State} (hs : AVM.step P s = .next s1) :
    ∀ r, AVM.run P (1 + r) s = AVM.run P r s1 := fun r => by
  rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hs]
private theorem sc_run_trans {P : Prog} {k1 k2 : Nat} {s s1 s2 : AVM.State}
    (h1 : ∀ r, AVM.run P (k1 + r) s = AVM.run P r s1)
    (h2 : ∀ r, AVM.run P (k2 + r) s1 = AVM.run P r s2) :
    ∀ r, AVM.run P ((k1 + k2) + r) s = AVM.run P r s2 := fun r => by rw [Nat.add_assoc, h1, h2]
private theorem sc_run_trap_trans {P : Prog} {k1 k2 : Nat} {s s1 : AVM.State}
    (h1 : ∀ r, AVM.run P (k1 + r) s = AVM.run P r s1)
    (h2 : ∀ r, AVM.run P (k2 + 1 + r) s1 = .trap) :
    ∀ r, AVM.run P (k1 + k2 + 1 + r) s = .trap := fun r => by
  rw [Nat.add_assoc k1 k2 1, Nat.add_assoc k1 (k2 + 1) r, h1, h2]
private theorem sc_comm_beq {a0 b0 sP sEnd : Slot} (hm : matchCommArg? a0 b0 sP = some sEnd)
    (f : List UInt64) :
    (AVM.frameGet f a0 == AVM.frameGet f b0) = (AVM.frameGet f sP == AVM.frameGet f sEnd) := by
  rcases matchCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩; rfl; exact u64_beq_comm _ _
private abbrev AVMCode (P : Prog) (fn : FnInfo) (slice : Array Instr) : Prop :=
  ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?
section
variable {P : Prog} {fn : FnInfo} {slice : Array Instr} {s : AVM.State} {off : Nat}
  (hc : AVMCode P fn slice) (hp : s.pc = fn.entry.toNat + off) (hb : off < slice.size)
include hc hp hb
private theorem sc_avm_step_next {s' : AVM.State} {ins : Instr} (hi : slice[off]? = some ins)
    (hsem : AVM.dstep P ins.sem s = .next s') : AVM.step P s = .next s' := by
  unfold AVM.step; rw [hp, hc off hb, hi]; exact hsem
private theorem sc_avm_step_trap {ins : Instr} (hi : slice[off]? = some ins)
    (hsem : AVM.dstep P ins.sem s = .trap) : AVM.step P s = .trap := by
  unfold AVM.step; rw [hp, hc off hb, hi]; exact hsem
private theorem sc_avm_step_jeq_eq {a b : Slot} {tgt : UInt32}
    (hi : slice[off]? = some (.jeq a b tgt)) (heq : AVM.frameGet s.frame a = AVM.frameGet s.frame b)
    (hle : fn.entry.toNat ≤ tgt.toNat) :
    AVM.step P s = .next { s with pc := fn.entry.toNat + (tgt.toNat - fn.entry.toNat) } :=
  sc_avm_step_next hc hp hb hi (by
    dsimp only [Instr.sem, AVM.dstep]
    simp only [heq, beq_self_eq_true, ↓reduceIte, Nat.add_sub_of_le hle])
private theorem sc_avm_step_jeq_ne {a b : Slot} {tgt : UInt32}
    (hi : slice[off]? = some (.jeq a b tgt))
    (hne : AVM.frameGet s.frame a ≠ AVM.frameGet s.frame b) :
    AVM.step P s = .next { s with pc := fn.entry.toNat + (off + 1) } :=
  sc_avm_step_next hc hp hb hi (by
    dsimp only [Instr.sem, AVM.dstep]
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hp, Nat.add_assoc])
private theorem sc_avm_step_jnz_t {tOff : Nat} {c : Slot} {tgt : UInt32}
    (hi : slice[off]? = some (.jnz c tgt)) (ht : (AVM.frameGet s.frame c != 0) = true)
    (htgt : tgt.toNat = fn.entry.toNat + tOff) :
    AVM.step P s = .next { s with pc := fn.entry.toNat + tOff } :=
  sc_avm_step_next hc hp hb hi
    (by dsimp only [Instr.sem, AVM.dstep]; simp only [ht, ↓reduceIte, htgt])
private theorem sc_avm_step_jnz_f {c : Slot} {tgt : UInt32}
    (hi : slice[off]? = some (.jnz c tgt)) (hf : (AVM.frameGet s.frame c != 0) = false) :
    AVM.step P s = .next { s with pc := fn.entry.toNat + (off + 1) } :=
  sc_avm_step_next hc hp hb hi (by
    dsimp only [Instr.sem, AVM.dstep]
    simp only [hf, Bool.false_eq_true, ↓reduceIte, hp, Nat.add_assoc])
private theorem sc_avm_step_jeqI0_f {c : Slot} {tgt : UInt32}
    (hi : slice[off]? = some (.jeqI c 0 tgt)) (hf : (AVM.frameGet s.frame c == 0) = false) :
    AVM.step P s = .next { s with pc := fn.entry.toNat + (off + 1) } :=
  sc_avm_step_next hc hp hb hi (by
    dsimp only [Instr.sem, AVM.dstep]
    simp only [hf, Bool.false_eq_true, ↓reduceIte, hp, Nat.add_assoc])
private theorem sc_avm_step_jeqI0_t {tOff : Nat} {c : Slot} {tgt : UInt32}
    (hi : slice[off]? = some (.jeqI c 0 tgt)) (ht : (AVM.frameGet s.frame c == 0) = true)
    (htgt : tgt.toNat = fn.entry.toNat + tOff) :
    AVM.step P s = .next { s with pc := fn.entry.toNat + tOff } :=
  sc_avm_step_next hc hp hb hi
    (by dsimp only [Instr.sem, AVM.dstep]; simp only [ht, ↓reduceIte, htgt])
private theorem sc_avm_step_mov {d a : Slot} {v : UInt64} (hi : slice[off]? = some (.mov d a))
    (hv : AVM.frameGet s.frame a = v) : AVM.step P s = .next
      { s with pc := fn.entry.toNat + (off + 1), frame := AVM.frameSet s.frame d v } :=
  sc_avm_step_next hc hp hb hi (by
    dsimp only [Instr.sem, AVM.dstep]; rw [hv, hp, Nat.add_assoc]; rfl)
private theorem sc_avm_step_jmp {tOff : Nat} {tgt : UInt32} (hi : slice[off]? = some (.jmp tgt))
    (htgt : tgt.toNat = fn.entry.toNat + tOff) :
    AVM.step P s = .next { s with pc := fn.entry.toNat + tOff } :=
  sc_avm_step_next hc hp hb hi (by dsimp only [Instr.sem, AVM.dstep]; rw [htgt])
private theorem sc_avm_step_ld1_some {sC sP : Slot} {c : UInt64}
    (hi : slice[off]? = some (.ld1 sC sP 255))
    (hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff = some c) : AVM.step P s = .next
      { s with pc := fn.entry.toNat + (off + 1), frame := AVM.frameSet s.frame sC c } :=
  sc_avm_step_next hc hp hb hi (by dsimp only [Instr.sem, AVM.dstep]; rw [hld, hp, Nat.add_assoc])
private theorem sc_avm_step_ld1_none {sC sP : Slot} (hi : slice[off]? = some (.ld1 sC sP 255))
    (hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff = none) :
    AVM.step P s = .trap :=
  sc_avm_step_trap hc hp hb hi (by dsimp only [Instr.sem, AVM.dstep]; rw [hld])
private theorem sc_avm_step_addI1 {d a : Slot} {v : UInt64}
    (hi : slice[off]? = some (.addI d a 1 0xffffffffffffffff)) (hv : AVM.frameGet s.frame a = v) :
    AVM.step P s = .next
      { s with pc := fn.entry.toNat + (off + 1), frame := AVM.frameSet s.frame d (v + 1) } :=
  sc_avm_step_next hc hp hb hi (by
    dsimp only [Instr.sem, AVM.dstep]; rw [hv, u64_and_allOnes_eq, hp, Nat.add_assoc])
end
private theorem sc_opt_orElse {α : Type} {o1 o2 : Option α} {d : α} {R : Prop}
    (h : Option.casesOn (motive := fun _ => Option α) o1 o2 some = some d)
    (k1 : o1 = some d → R) (k2 : o1 = none → o2 = some d → R) : R := by
  cases o1 with | none => exact k2 rfl h | some _ => exact k1 (congrArg some (Option.some.inj h))
private theorem sc_opt_cases {α β : Type} {o : Option α} {f : α → Option β} {d : β} {R : Prop}
    (h : Option.casesOn (motive := fun _ => Option β) o none f = some d)
    (k : ∀ v, o = some v → f v = some d → R) : R := by
  cases o with | none => exact km_none_elim h | some v => exact k v rfl h
/-! ### Shared Sparse-Cases Peeling Kit (`0` `km_pg` duplication, `0` pub constants) -/
section
variable {β : Type} {x : Option Instr} {d : β} {R : Prop}
private abbrev optSp {α : Type} (x : Option α) (f : α → Option β) : Option β :=
  skU64Ld8x0._sparseCasesOn_1 (motive := fun _ => Option β) x f (fun _ => none)
private abbrev dEq {α : Type} [DecidableEq α] (a b : α) (e : Option β) : Option β :=
  dite (a = b) (Eq.ndrec_symm (motive := fun _ => Option β) e) (fun _ => none)
private theorem peel_opt_sp {α : Type} {o : Option α} {f : α → Option β} (h : optSp o f = some d)
    (k : ∀ v, o = some v → f v = some d → R) : R := by
  cases o with | none => exact km_none_elim h | some v => exact k v rfl h
private theorem peel_dite1 {α : Type} {a b : α} [DecidableEq α] {e : Option β}
    (h : dEq a b e = some d) (k : a = b → e = some d → R) : R := by
  by_cases hab : a = b
  · subst hab; rw [dEq, dite_eq_left rfl] at h; exact k rfl h
  · rw [dEq, dite_eq_right hab] at h; exact km_none_elim h
private theorem peel_sp_mov {f : Slot → Slot → Option β}
    (h : optSp x (fun i => checkScanU8WsFormAAt._sparseCasesOn_1 (motive := fun _ => Option β) i f
      (fun _ => none)) = some d) (k : ∀ a b, x = some (.mov a b) → f a b = some d → R) : R :=
  peel_opt_sp h fun i hx h => by induction i <;> first | exact k _ _ hx h | exact km_none_elim h
private theorem peel_sp_jmp {f : UInt32 → Option β}
    (h : optSp x (fun i => checkScanU8WsFormAAt._sparseCasesOn_2 (motive := fun _ => Option β) i f
      (fun _ => none)) = some d) (k : ∀ t, x = some (.jmp t) → f t = some d → R) : R :=
  peel_opt_sp h fun i hx h => by induction i <;> first | exact k _ hx h | exact km_none_elim h
private theorem peel_sp_jeq {f : Slot → Slot → UInt32 → Option β}
    (h : optSp x (fun i => checkScanU8WsFormAAt._sparseCasesOn_7 (motive := fun _ => Option β) i f
      (fun _ => none)) = some d) (k : ∀ a b t, x = some (.jeq a b t) → f a b t = some d → R) : R :=
  peel_opt_sp h fun i hx h => by induction i <;> first | exact k _ _ _ hx h | exact km_none_elim h
private theorem peel_sp_ld1_m (m0 : UInt64) {f : Slot → Slot → Option β}
    (h : optSp x (fun i => checkScanU8WsFormAAt._sparseCasesOn_8 (motive := fun _ => Option β) i
      (fun sC sP m => dEq m m0 (f sC sP)) (fun _ => none)) = some d)
    (k : ∀ sC sP, x = some (.ld1 sC sP m0) → f sC sP = some d → R) : R :=
  peel_opt_sp h fun i hx h => by
    induction i <;> try exact km_none_elim h
    rename_i sC sP m; exact peel_dite1 h fun hm h' => by subst hm; exact k sC sP hx h'
private theorem peel_sp_addI_i (im0 : UInt64) {f : Slot → Slot → UInt64 → Option β}
    (h : optSp x (fun i => skU64AddI1._sparseCasesOn_1 (motive := fun _ => Option β) i
      (fun d0 a imm m => dEq imm im0 (f d0 a m)) (fun _ => none)) = some d)
    (k : ∀ d0 a m, x = some (.addI d0 a im0 m) → f d0 a m = some d → R) : R :=
  peel_opt_sp h fun i hx h => by
    induction i <;> try exact km_none_elim h
    rename_i d0 a imm m; exact peel_dite1 h fun h1 h' => by subst h1; exact k d0 a m hx h'
private theorem peel_sp_addI_im (im0 m0 : UInt64) {f : Slot → Slot → Option β}
    (h : optSp x (fun i => skU64AddI1._sparseCasesOn_1 (motive := fun _ => Option β) i
      (fun d0 a imm m => dEq imm im0 (dEq m m0 (f d0 a))) (fun _ => none)) = some d)
    (k : ∀ d0 a, x = some (.addI d0 a im0 m0) → f d0 a = some d → R) : R :=
  peel_sp_addI_i im0 h fun d0 a m hx h => peel_dite1 h fun h2 h' => by subst h2; exact k d0 a hx h'
private theorem peel_sp_cmpI_ci (c0 : CmpCode) (im0 : UInt64) {f : Slot → Slot → UInt8 → Option β}
    (h : optSp x (fun i => checkScanU8WsFormAAt._sparseCasesOn_9 (motive := fun _ => Option β) i
      (fun o d0 a imm sh => dEq o c0 (dEq imm im0 (f d0 a sh))) (fun _ => none)) = some d)
    (k : ∀ d0 a sh, x = some (.cmpI c0 d0 a im0 sh) → f d0 a sh = some d → R) : R :=
  peel_opt_sp h fun i hx h => by
    induction i <;> try exact km_none_elim h
    rename_i o d0 a imm sh
    exact peel_dite1 h fun h1 h' => peel_dite1 h' fun h2 h'' => by
      subst h1 h2; exact k d0 a sh hx h''
private theorem peel_sp_subI_im (im0 m0 : UInt64) {f : Slot → Slot → Option β}
    (h : optSp x (fun i => checkScanU8WsFormAAt._sparseCasesOn_10 (motive := fun _ => Option β) i
      (fun d0 a imm m => dEq imm im0 (dEq m m0 (f d0 a))) (fun _ => none)) = some d)
    (k : ∀ d0 a, x = some (.subI d0 a im0 m0) → f d0 a = some d → R) : R :=
  peel_opt_sp h fun i hx h => by
    induction i <;> try exact km_none_elim h
    rename_i d0 a imm m
    exact peel_dite1 h fun h1 h' => peel_dite1 h' fun h2 h'' => by
      subst h1 h2; exact k d0 a hx h''
private theorem peel_sp_or {f : Slot → Slot → Slot → Option β}
    (h : optSp x (fun i => checkScanU8WsFormAAt._sparseCasesOn_11 (motive := fun _ => Option β) i f
      (fun _ => none)) = some d)
    (k : ∀ d0 a b, x = some (.or d0 a b) → f d0 a b = some d → R) : R :=
  peel_opt_sp h fun i hx h => by induction i <;> first | exact k _ _ _ hx h | exact km_none_elim h
private theorem peel_sp_jnz {f : Slot → UInt32 → Option β}
    (h : optSp x (fun i => checkScanU8WsFormAAt._sparseCasesOn_12 (motive := fun _ => Option β) i f
      (fun _ => none)) = some d) (k : ∀ c t, x = some (.jnz c t) → f c t = some d → R) : R :=
  peel_opt_sp h fun i hx h => by induction i <;> first | exact k _ _ hx h | exact km_none_elim h
private theorem peel_sp_jnz_jeqI {f1 : Slot → UInt32 → Option β}
    {f2 : Slot → UInt64 → UInt32 → Option β} {ins : Instr}
    (h : checkScanU8WsFormBAt._sparseCasesOn_5 (motive := fun _ => Option β) ins f1 f2
      (fun _ => none) = some d) (k1 : ∀ c t, ins = .jnz c t → f1 c t = some d → R)
    (k2 : ∀ a imm t, ins = .jeqI a imm t → f2 a imm t = some d → R) : R := by
  induction ins <;> first | exact k1 _ _ rfl h | exact k2 _ _ _ rfl h | exact km_none_elim h
private theorem peel_sp_ld4x_0 {f : Slot → Slot → Slot → Option β}
    (h : optSp x (fun i => checkScanU32OrEqAt._sparseCasesOn_3 (motive := fun _ => Option β) i
      (fun d0 b j disp m => dEq disp 0 (dEq m 0xffffffff (f d0 b j))) (fun _ => none)) = some d)
    (k : ∀ d0 b j, x = some (.ld4x d0 b j 0 0xffffffff) → f d0 b j = some d → R) : R :=
  peel_opt_sp h fun i hx h => by
    induction i <;> try exact km_none_elim h
    rename_i d0 b j disp m
    exact peel_dite1 h fun h1 h' => peel_dite1 h' fun h2 h'' => by
      subst h1 h2; exact k d0 b j hx h''
private theorem peel_sp_cmp0 {f : Slot → Slot → Slot → UInt8 → Option β}
    (h : optSp x (fun i => checkScanU32OrEqAt._sparseCasesOn_4 (motive := fun _ => Option β) i
      (fun o d0 a b sh => dEq o 0 (f d0 a b sh)) (fun _ => none)) = some d)
    (k : ∀ d0 a b sh, x = some (.cmp 0 d0 a b sh) → f d0 a b sh = some d → R) : R :=
  peel_opt_sp h fun i hx h => by
    induction i <;> try exact km_none_elim h
    rename_i o d0 a b sh; exact peel_dite1 h fun h1 h' => by subst h1; exact k d0 a b sh hx h'
private theorem peel_sp_jult {f : Slot → Slot → UInt32 → Option β}
    (h : optSp x (fun i => skU64Jult._sparseCasesOn_1 (motive := fun _ => Option β) i f
      (fun _ => none)) = some d) (k : ∀ a b t, x = some (.jult a b t) → f a b t = some d → R) : R :=
  peel_opt_sp h fun i hx h => by induction i <;> first | exact k _ _ _ hx h | exact km_none_elim h
private theorem peel_sp_shlI {f : Slot → Slot → UInt8 → UInt64 → Option β}
    (h : optSp x (fun i => checkScanU32ShlEqAt._sparseCasesOn_3 (motive := fun _ => Option β) i f
      (fun _ => none)) = some d)
    (k : ∀ d0 a sh m, x = some (.shlI d0 a sh m) → f d0 a sh m = some d → R) : R :=
  peel_opt_sp h fun i hx h => by induction i <;> first | exact k _ _ _ _ hx h | exact km_none_elim h
private theorem peel_sp_jeq_addI1 {f1 : Slot → Slot → UInt32 → Option β}
    {f2 : Slot → Slot → UInt64 → Option β}
    (h : optSp x (fun i => checkScanU32ShlEqAt._sparseCasesOn_6 (motive := fun _ => Option β) i f1
      (fun d0 a imm m => dEq imm 1 (f2 d0 a m)) (fun _ => none)) = some d)
    (k1 : ∀ a b t, x = some (.jeq a b t) → f1 a b t = some d → R)
    (k2 : ∀ d0 a m, x = some (.addI d0 a 1 m) → f2 d0 a m = some d → R) : R :=
  peel_opt_sp h fun i hx h => by
    induction i <;> try exact km_none_elim h
    · rename_i d0 a imm m; exact peel_dite1 h fun h1 h' => by subst h1; exact k2 d0 a m hx h'
    · exact k1 _ _ _ hx h
private theorem peel_opt2_sp {α₁ α₂ : Type} {o1 : Option α₁} {o2 : Option α₂}
    {f : α₁ → α₂ → Option β} (h : optSp o1 (fun a => optSp o2 (f a)) = some d)
    (k : ∀ a b, o1 = some a → o2 = some b → f a b = some d → R) : R :=
  peel_opt_sp h fun a h1 h => peel_opt_sp h fun b h2 h => k a b h1 h2 h
private theorem peel_opt3_sp {α₁ α₂ α₃ : Type} {o1 : Option α₁} {o2 : Option α₂} {o3 : Option α₃}
    {f : α₁ → α₂ → α₃ → Option β}
    (h : optSp o1 (fun a => optSp o2 (fun b => optSp o3 (f a b))) = some d)
    (k : ∀ a b c, o1 = some a → o2 = some b → o3 = some c → f a b c = some d → R) : R :=
  peel_opt_sp h fun a h1 h => peel_opt_sp h fun b h2 h => peel_opt_sp h fun c h3 h =>
    k a b c h1 h2 h3 h
private theorem peel_formA_hdr {x0 x1 x2 x3 x4 x5 x6 x7 : Option Instr}
    {f : Slot → Slot → UInt32 → Slot → Slot → Slot → Slot → Slot → Slot → UInt8 → Slot → Slot →
      Slot → Slot → UInt8 → Slot → Slot → Slot → Slot → UInt32 → Option β}
    (h : checkScanU8WsFormAAt.match_7 (fun _ _ _ _ _ _ _ _ => Option β)
      x0 x1 x2 x3 x4 x5 x6 x7 f (fun _ _ _ _ _ _ _ _ => none) = some d)
    (k : ∀ a0 b0 eofPc sC sP sP1 sP2 t5 sC3 sh1 t6 sC4 t7 t6' sh2 t8 a6 b6 t8' contPc,
      x0 = some (.jeq a0 b0 eofPc) → x1 = some (.ld1 sC sP 255) →
      x2 = some (.addI sP1 sP2 1 0xffffffffffffffff) → x3 = some (.cmpI 0 t5 sC3 32 sh1) →
      x4 = some (.subI t6 sC4 9 0xffffffffffffffff) → x5 = some (.cmpI 2 t7 t6' 5 sh2) →
      x6 = some (.or t8 a6 b6) → x7 = some (.jnz t8' contPc) →
      f a0 b0 eofPc sC sP sP1 sP2 t5 sC3 sh1 t6 sC4 t7 t6' sh2 t8 a6 b6 t8' contPc = some d → R) :
    R := by
  unfold checkScanU8WsFormAAt.match_7 at h
  exact peel_sp_jeq h fun a0 b0 eofPc h0 h => peel_sp_ld1_m 255 h fun sC sP h1 h =>
    peel_sp_addI_im 1 0xffffffffffffffff h fun sP1 sP2 h2 h =>
    peel_sp_cmpI_ci 0 32 h fun t5 sC3 sh1 h3 h =>
    peel_sp_subI_im 9 0xffffffffffffffff h fun t6 sC4 h4 h =>
    peel_sp_cmpI_ci 2 5 h fun t7 t6' sh2 h5 h => peel_sp_or h fun t8 a6 b6 h6 h =>
    peel_sp_jnz h fun t8' contPc h7 h =>
      k a0 b0 eofPc sC sP sP1 sP2 t5 sC3 sh1 t6 sC4 t7 t6' sh2 t8 a6 b6 t8' contPc
        h0 h1 h2 h3 h4 h5 h6 h7 h
private theorem peel_formA_cont {x0 x1 : Option Instr} {f : Slot → Slot → UInt32 → Option β}
    (h : checkScanU8WsFormAAt.match_1 (fun _ _ => Option β) x0 x1 f (fun _ _ => none) = some d)
    (k : ∀ sPm sP1m backPc, x0 = some (.mov sPm sP1m) → x1 = some (.jmp backPc) →
      f sPm sP1m backPc = some d → R) : R := by
  unfold checkScanU8WsFormAAt.match_1 at h
  exact peel_sp_mov h fun sPm sP1m h0 h => peel_sp_jmp h fun backPc h1 h =>
    k sPm sP1m backPc h0 h1 h
private theorem peel_formB_hdr {x0 x1 x2 x3 x4 x5 x6 : Option Instr}
    {f : Slot → Slot → UInt32 → Slot → Slot → Slot → Slot → UInt8 → Slot → Slot →
      Slot → Slot → UInt8 → Slot → Slot → Slot → Instr → Option β}
    (h : checkScanU8WsFormBAt.match_10 (fun _ _ _ _ _ _ _ => Option β)
      x0 x1 x2 x3 x4 x5 x6 f (fun _ _ _ _ _ _ _ => none) = some d)
    (k : ∀ a0 b0 eofPc sC sP t5 sC2 sh1 t6 sC3 t7 t6' sh2 t8 a5 b5 i6,
      x0 = some (.jeq a0 b0 eofPc) → x1 = some (.ld1 sC sP 255) →
      x2 = some (.cmpI 0 t5 sC2 32 sh1) → x3 = some (.subI t6 sC3 9 0xffffffffffffffff) →
      x4 = some (.cmpI 2 t7 t6' 5 sh2) → x5 = some (.or t8 a5 b5) → x6 = some i6 →
      f a0 b0 eofPc sC sP t5 sC2 sh1 t6 sC3 t7 t6' sh2 t8 a5 b5 i6 = some d → R) : R := by
  unfold checkScanU8WsFormBAt.match_10 at h
  exact peel_sp_jeq h fun a0 b0 eofPc h0 h => peel_sp_ld1_m 255 h fun sC sP h1 h =>
    peel_sp_cmpI_ci 0 32 h fun t5 sC2 sh1 h2 h =>
    peel_sp_subI_im 9 0xffffffffffffffff h fun t6 sC3 h3 h =>
    peel_sp_cmpI_ci 2 5 h fun t7 t6' sh2 h4 h => peel_sp_or h fun t8 a5 b5 h5 h =>
    peel_opt_sp h fun i6 h6 h =>
      k a0 b0 eofPc sC sP t5 sC2 sh1 t6 sC3 t7 t6' sh2 t8 a5 b5 i6 h0 h1 h2 h3 h4 h5 h6 h
private theorem peel_orEq_hdr {x0 x1 x2 x3 x4 : Option Instr}
    {f : Slot → Slot → Slot → Slot → Slot → Slot → UInt8 → Slot → Slot → Slot → Slot → Slot →
      UInt64 → Slot → Slot → UInt32 → Option β}
    (h : checkScanU32OrEqAt.match_3 (fun _ _ _ _ _ => Option β) x0 x1 x2 x3 x4 f
      (fun _ _ _ _ _ => none) = some d)
    (k : ∀ t0 sBase sIdx t1 a1 b1 sh1 sAcc a2 b2 sIdx3d sIdx3s maskIdx sIdx4 sLim backPc,
      x0 = some (.ld4x t0 sBase sIdx 0 0xffffffff) → x1 = some (.cmp 0 t1 a1 b1 sh1) →
      x2 = some (.or sAcc a2 b2) → x3 = some (.addI sIdx3d sIdx3s 1 maskIdx) →
      x4 = some (.jult sIdx4 sLim backPc) →
      f t0 sBase sIdx t1 a1 b1 sh1 sAcc a2 b2 sIdx3d sIdx3s maskIdx sIdx4 sLim backPc = some d →
      R) : R := by
  unfold checkScanU32OrEqAt.match_3 at h
  exact peel_sp_ld4x_0 h fun t0 sBase sIdx h0 h => peel_sp_cmp0 h fun t1 a1 b1 sh1 h1 h =>
    peel_sp_or h fun sAcc a2 b2 h2 h => peel_sp_addI_i 1 h fun sIdx3d sIdx3s maskIdx h3 h =>
    peel_sp_jult h fun sIdx4 sLim backPc h4 h =>
      k t0 sBase sIdx t1 a1 b1 sh1 sAcc a2 b2 sIdx3d sIdx3s maskIdx sIdx4 sLim backPc
        h0 h1 h2 h3 h4 h
private theorem peel_shl1_body {x0 x1 x2 x3 x4 : Option Instr}
    {f : Slot → Slot → Slot → Slot → Slot → UInt8 → UInt64 → Slot → Slot → UInt32 →
      Slot → Slot → UInt64 → UInt32 → Option β}
    (h : checkScanU32ShlEqAt.match_3 (fun _ _ _ _ _ => Option β) x0 x1 x2 x3 x4 f
      (fun _ _ _ _ _ => none) = some d)
    (k : ∀ t0 sBase sIdx0 t1 t0' sh maskSh a2 b2 foundPc sIdx3d sIdx3s maskIdx backPc,
      x0 = some (.ld4x t0 sBase sIdx0 0 0xffffffff) → x1 = some (.shlI t1 t0' sh maskSh) →
      x2 = some (.jeq a2 b2 foundPc) → x3 = some (.addI sIdx3d sIdx3s 1 maskIdx) →
      x4 = some (.jmp backPc) →
      f t0 sBase sIdx0 t1 t0' sh maskSh a2 b2 foundPc sIdx3d sIdx3s maskIdx backPc = some d → R) :
    R := by
  unfold checkScanU32ShlEqAt.match_3 at h
  exact peel_sp_ld4x_0 h fun t0 sBase sIdx0 h0 h => peel_sp_shlI h fun t1 t0' sh maskSh h1 h =>
    peel_sp_jeq h fun a2 b2 foundPc h2 h => peel_sp_addI_i 1 h fun sIdx3d sIdx3s maskIdx h3 h =>
    peel_sp_jmp h fun backPc h4 h =>
      k t0 sBase sIdx0 t1 t0' sh maskSh a2 b2 foundPc sIdx3d sIdx3s maskIdx backPc
        h0 h1 h2 h3 h4 h
private theorem peel_shl2_body {x0 x1 x2 x3 : Option Instr}
    {f1 : Slot → Slot → Slot → Slot → Slot → UInt32 → Slot → Slot → UInt64 → Slot → Slot →
      UInt32 → Option β}
    {f2 : Slot → Slot → Slot → Slot → Slot → UInt64 → Slot → Slot → UInt32 → Slot → Slot →
      UInt32 → Option β}
    (h : checkScanU32ShlEqAt.match_6 (fun _ _ _ _ => Option β) x0 x1 x2 x3 f1 f2
      (fun _ _ _ _ => none) = some d)
    (k1 : ∀ t0 sBase sIdx a1 b1 foundPc sIdx2d sIdx2s maskIdx sIdx3 sLim backPc,
      x0 = some (.ld4x t0 sBase sIdx 0 0xffffffff) → x1 = some (.jeq a1 b1 foundPc) →
      x2 = some (.addI sIdx2d sIdx2s 1 maskIdx) → x3 = some (.jult sIdx3 sLim backPc) →
      f1 t0 sBase sIdx a1 b1 foundPc sIdx2d sIdx2s maskIdx sIdx3 sLim backPc = some d → R)
    (k2 : ∀ t0 sBase sIdx sIdx1d sIdx1s maskIdx a2 b2 foundPc sIdx3 sLim backPc,
      x0 = some (.ld4x t0 sBase sIdx 0 0xffffffff) → x1 = some (.addI sIdx1d sIdx1s 1 maskIdx) →
      x2 = some (.jeq a2 b2 foundPc) → x3 = some (.jult sIdx3 sLim backPc) →
      f2 t0 sBase sIdx sIdx1d sIdx1s maskIdx a2 b2 foundPc sIdx3 sLim backPc = some d → R) : R := by
  unfold checkScanU32ShlEqAt.match_6 at h
  exact peel_sp_ld4x_0 h fun t0 sBase sIdx h0 h => peel_sp_jeq_addI1 h
    (fun a1 b1 foundPc h1 h => peel_sp_addI_i 1 h fun sIdx2d sIdx2s maskIdx h2 h =>
      peel_sp_jult h fun sIdx3 sLim backPc h3 h =>
        k1 t0 sBase sIdx a1 b1 foundPc sIdx2d sIdx2s maskIdx sIdx3 sLim backPc h0 h1 h2 h3 h)
    (fun sIdx1d sIdx1s maskIdx h1 h => peel_sp_jeq h fun a2 b2 foundPc h2 h =>
      peel_sp_jult h fun sIdx3 sLim backPc h3 h =>
        k2 t0 sBase sIdx sIdx1d sIdx1s maskIdx a2 b2 foundPc sIdx3 sLim backPc h0 h1 h2 h3 h)
end
/-! ## 4. Bytecode Soundness for `scanU8SkipWs` (`checkScanU8WsAt_sound`) -/
/-- End-to-end bytecode soundness for `scanU8SkipWs` (`checkScanU8WsAt_sound`, `<= std3`). -/
private def ScanU8WsIterContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : ScanU8WsDesc) : Prop :=
  desc.sP.toNat < fn.numSlots.toNat ∧
  (∀ sc, desc.sC? = some sc → sc.toNat < fn.numSlots.toNat ∧ sc ≠ desc.sP) ∧
  (∀ sp1, desc.sP1? = some sp1 → sp1.toNat < fn.numSlots.toNat ∧ sp1 ≠ desc.sP ∧
    ∀ sc, desc.sC? = some sc → sp1 ≠ sc) ∧
  (liveIn.getD desc.eofOff #[]).size = fn.numSlots.toNat ∧
  (liveIn.getD desc.nonWsOff #[]).size = fn.numSlots.toNat ∧
  (∀ s : AVM.State, s.pc = fn.entry.toNat + desc.headerOff → s.frame.length = fn.numSlots.toNat →
    AVM.frameGet s.frame desc.sP = AVM.frameGet s.frame desc.sEnd →
    ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
      s1.pc = fn.entry.toNat + desc.eofOff ∧ s1.mem = s.mem ∧ s1.stk = s.stk ∧
      s1.retCount = s.retCount ∧ s1.frame = s.frame) ∧
  (∀ s : AVM.State, s.pc = fn.entry.toNat + desc.headerOff → s.frame.length = fn.numSlots.toNat →
    AVM.frameGet s.frame desc.sP ≠ AVM.frameGet s.frame desc.sEnd →
    match AVM.memLoad s.mem 1 false (AVM.frameGet s.frame desc.sP) 0xff with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some c =>
      if isAsciiWs c then
        ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
          s1.pc = fn.entry.toNat + desc.headerOff ∧ s1.mem = s.mem ∧ s1.stk = s.stk ∧
          s1.retCount = s.retCount ∧ s1.frame.length = fn.numSlots.toNat ∧
          AVM.frameGet s1.frame desc.sP = AVM.frameGet s.frame desc.sP + 1 ∧
          AVM.frameGet s1.frame desc.sEnd = AVM.frameGet s.frame desc.sEnd ∧
          (∀ sc, desc.sC? = some sc → AVM.frameGet s1.frame sc = c) ∧
          (∀ sp1, desc.sP1? = some sp1 →
            AVM.frameGet s1.frame sp1 = AVM.frameGet s.frame desc.sP + 1) ∧
          (∀ u, u < fn.numSlots.toNat → u ≠ desc.sP.toNat →
            (∀ sc, desc.sC? = some sc → u ≠ sc.toNat) →
            (∀ sp1, desc.sP1? = some sp1 → u ≠ sp1.toNat) →
            ((liveIn.getD desc.eofOff #[]).getD u false = true ∨
             (liveIn.getD desc.nonWsOff #[]).getD u false = true) →
            s1.frame.getD u 0 = s.frame.getD u 0)
      else
        ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
          s1.pc = fn.entry.toNat + desc.nonWsOff ∧ s1.mem = s.mem ∧ s1.stk = s.stk ∧
          s1.retCount = s.retCount ∧ s1.frame.length = fn.numSlots.toNat ∧
          AVM.frameGet s1.frame desc.sP = AVM.frameGet s.frame desc.sP ∧
          (∀ sc, desc.sC? = some sc → AVM.frameGet s1.frame sc = c) ∧
          (∀ sp1, desc.sP1? = some sp1 →
            AVM.frameGet s1.frame sp1 = AVM.frameGet s.frame desc.sP + 1) ∧
          (∀ u, u < fn.numSlots.toNat → u ≠ desc.sP.toNat →
            (∀ sc, desc.sC? = some sc → u ≠ sc.toNat) →
            (∀ sp1, desc.sP1? = some sp1 → u ≠ sp1.toNat) →
            (liveIn.getD desc.nonWsOff #[]).getD u false = true →
            s1.frame.getD u 0 = s.frame.getD u 0))
private theorem step_ws_pred {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st : Nat} {sC t5 t6 t7 t8 a b : Slot} {sh1 sh2 : UInt8} {s : AVM.State} {ns : Nat}
    (hcode : AVMCode P fn slice) (hbd : st + 3 < slice.size)
    (h0 : slice[st]? = some (.cmpI 0 t5 sC 32 sh1))
    (h1 : slice[st + 1]? = some (.subI t6 sC 9 0xffffffffffffffff))
    (h2 : slice[st + 2]? = some (.cmpI 2 t7 t6 5 sh2)) (h3 : slice[st + 3]? = some (.or t8 a b))
    (hor : (a = t5 ∧ b = t7) ∨ (a = t7 ∧ b = t5)) (hlen : s.frame.length = ns)
    (ht5Lt : t5.toNat < ns) (ht6Lt : t6.toNat < ns) (ht7Lt : t7.toNat < ns) (ht8Lt : t8.toNat < ns)
    (ht5NeC : t5 ≠ sC) (ht6Ne5 : t6 ≠ t5) (ht7Ne5 : t7 ≠ t5) (hpc : s.pc = fn.entry.toNat + st) :
    ∃ f', (∀ r, AVM.run P (4 + r) s =
        AVM.run P r { s with pc := fn.entry.toNat + (st + 4), frame := f' }) ∧
      f'.length = ns ∧ (AVM.frameGet f' t8 != 0) = isAsciiWs (AVM.frameGet s.frame sC) ∧
      ∀ u, u ≠ t5.toNat → u ≠ t6.toNat → u ≠ t7.toNat → u ≠ t8.toNat →
        f'.getD u 0 = s.frame.getD u 0 := by
  let c := AVM.frameGet s.frame sC; let v5 := evalCmp 0 sh1 c 32
  let f1 := AVM.frameSet s.frame t5 v5
  let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1), frame := f1 }
  have hs0 : AVM.step P s = .next s1 := sc_avm_step_next hcode hpc
    (sc_lt_add hbd (by rfl : Nat.ble 0 3 = true)) h0
    (by dsimp only [Instr.sem, AVM.dstep]; rw [hpc, Nat.add_assoc])
  let f2 := AVM.frameSet f1 t6 (c - 9)
  let s2 : AVM.State := { s1 with pc := fn.entry.toNat + (st + 2), frame := f2 }
  have hs1 : AVM.step P s1 = .next s2 := sc_avm_step_next hcode rfl
    (sc_lt_add hbd (by rfl : Nat.ble 1 3 = true)) h1 (by
      dsimp only [s1, Instr.sem, AVM.dstep]
      rw [frameGet_set_ne _ ht5NeC.symm, u64_and_allOnes_eq, sc_add_assoc1])
  let v7 := evalCmp 2 sh2 (c - 9) 5; let f3 := AVM.frameSet f2 t7 v7
  let s3 : AVM.State := { s2 with pc := fn.entry.toNat + (st + 3), frame := f3 }
  have hf1L : f1.length = ns := (List.length_set ..).trans hlen
  have hf2L : f2.length = ns := (List.length_set ..).trans hf1L
  have hf3L : f3.length = ns := (List.length_set ..).trans hf2L
  have hs2 : AVM.step P s2 = .next s3 := sc_avm_step_next hcode rfl
    (sc_lt_add hbd (by rfl : Nat.ble 2 3 = true)) h2 (by
      dsimp only [s2, s1, Instr.sem, AVM.dstep]
      rw [frameGet_frameSet_self _ (hf1L.symm ▸ ht6Lt), sc_add_assoc1])
  have hf35 : AVM.frameGet f3 t5 = v5 := by
    rw [frameGet_set_ne _ ht7Ne5.symm, frameGet_set_ne _ ht6Ne5.symm,
      frameGet_frameSet_self _ (hlen.symm ▸ ht5Lt)]
  have hf37 : AVM.frameGet f3 t7 = v7 := frameGet_frameSet_self _ (hf2L.symm ▸ ht7Lt)
  let v8 := AVM.frameGet f3 a ||| AVM.frameGet f3 b; let f4 := AVM.frameSet f3 t8 v8
  let s4 : AVM.State := { s with pc := fn.entry.toNat + (st + 4), frame := f4 }
  have hs3 : AVM.step P s3 = .next s4 := sc_avm_step_next hcode rfl hbd h3 (by
    dsimp only [s3, s2, s1, Instr.sem, AVM.dstep]; rw [sc_add_assoc1])
  have hv8Eq : (v8 != 0) = isAsciiWs c := by
    dsimp only [v8]; rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hf35, hf37]
    · exact (isAsciiWs_or_evalCmp sh1 sh2 c).1
    · exact (isAsciiWs_or_evalCmp sh1 sh2 c).2
  exact ⟨f4, sc_run_trans (sc_run_trans (sc_run_trans (sc_run_1 hs0) (sc_run_1 hs1)) (sc_run_1 hs2))
      (sc_run_1 hs3),
    (List.length_set ..).trans hf3L, by rw [frameGet_frameSet_self _ (hf3L.symm ▸ ht8Lt), hv8Eq],
    fun u hu5 hu6 hu7 hu8 => by
      dsimp only [f4, f3, f2, f1]
      rw [frameSet_getD_ne _ _ _ hu8, frameSet_getD_ne _ _ _ hu7,
        frameSet_getD_ne _ _ _ hu6, frameSet_getD_ne _ _ _ hu5]⟩
private theorem checkScanU8WsFormAAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8WsDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkScanU8WsFormAAt fn slice liveIn st = some desc) :
    ScanU8WsIterContract P fn liveIn desc := by
  unfold checkScanU8WsFormAAt at hchk; obtain ⟨hpreF, hchk0⟩ := km_ite_none hchk; clear hchk
  have hst8 : st + 8 < slice.size := sc_pre_lt hpreF
  refine peel_formA_hdr hchk0 fun a0 b0 eofPc sC sP sP1 sP2 t5 sC3 sh1 t6 sC4 t7 t6' sh2 t8 a6 b6
      t8' contPc h0 h1 h2 h3 h4 h5 h6 h7 hchk0 => ?_
  dsimp only at hchk0; unfold checkScanU8WsFormAAt.match_5 at hchk0
  refine sc_opt_cases hchk0 fun sEnd hmEnd hchk0 => ?_
  dsimp only at hchk0; obtain ⟨heLe, hchk2⟩ := km_ite_bind hchk0
  obtain ⟨hContBd, hchk3⟩ := km_ite_bind hchk2
  refine ba2 heLe fun hEofLe hContLe => ba2 hContBd fun hContLt _ => ?_
  have hEofLe := of_decide_eq_true hEofLe; have hContLe := of_decide_eq_true hContLe
  have hContLt := of_decide_eq_true hContLt
  refine peel_formA_cont hchk3 fun sPm sP1m backPc hCont0 hCont1 hchk4 => ?_
  obtain ⟨hcond0, hchkEq⟩ := km_ite_some hchk4
  refine ba5 hcond0 fun hP hR hB hD hDd => ba2 hR fun hRE hOr =>
    ba7 hRE fun e1 e2 e3 e4 e5 e6 e7 => ?_
  have e1 := beq_iff_eq.mp e1; have e2 := beq_iff_eq.mp e2; have e3 := beq_iff_eq.mp e3
  have e4 := beq_iff_eq.mp e4; have e5 := beq_iff_eq.mp e5; have e6 := beq_iff_eq.mp e6
  have e7 := beq_iff_eq.mp e7; clear hcond0 hR hRE
  subst sP2 sC3 sC4 t6' t8' sPm sP1m; rw [← hchkEq]; clear hchkEq
  refine ba3 hP fun hBackPc hEofSz hNonWsSz => ba2 hB fun hCLt hTLt =>
    ba9 hD fun hPEnd hPC hPP1 hEndC hEndP1 hCP1 ht65 ht75 hTDisj => ?_
  have hPC := bne_iff_ne.mp hPC; have hPP1 := bne_iff_ne.mp hPP1; have hCP1 := bne_iff_ne.mp hCP1
  refine ⟨sc_all_lt hCLt sc_m0, fun sc h => by cases h; exact ⟨sc_all_lt hCLt sc_m2, hPC.symm⟩,
    fun sp1 h => by
      cases h; exact ⟨sc_all_lt hCLt sc_m3, hPP1.symm, fun sc h2 => by cases h2; exact hCP1.symm⟩,
    beq_iff_eq.mp hEofSz, beq_iff_eq.mp hNonWsSz, ?_, ?_⟩
  · intro s hpc hlen heq
    have hs0 := sc_avm_step_jeq_eq hcode hpc (sc_lt_add hst8 (by rfl : Nat.ble 0 8 = true)) h0
      (beq_iff_eq.mp ((sc_comm_beq hmEnd s.frame).trans (beq_iff_eq.mpr heq))) hEofLe
    exact ⟨1, _, Nat.zero_lt_one, sc_run_1 hs0, rfl, rfl, rfl, rfl, rfl⟩
  · intro s hpc hlen hne
    have hs0 := sc_avm_step_jeq_ne hcode hpc (sc_lt_add hst8 (by rfl : Nat.ble 0 8 = true)) h0
      (fun h => hne (beq_iff_eq.mp ((sc_comm_beq hmEnd s.frame).symm.trans (beq_iff_eq.mpr h))))
    let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1) }
    cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff with
    | none =>
      have htrap := sc_avm_step_ld1_none (s := s1) hcode rfl
        (sc_lt_add hst8 (by rfl : Nat.ble 1 8 = true)) h1 hld
      exact ⟨1, sc_run_trap_trans (sc_run_1 hs0) (fun r => by
        rw [Nat.zero_add, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [htrap])⟩
    | some c =>
      let f2 := AVM.frameSet s.frame sC c
      let s2 : AVM.State := { s with pc := fn.entry.toNat + (st + 2), frame := f2 }
      have hs1 : AVM.step P s1 = .next s2 := sc_avm_step_ld1_some (s := s1) hcode rfl
        (sc_lt_add hst8 (by rfl : Nat.ble 1 8 = true)) h1 hld
      let f3 := AVM.frameSet f2 sP1 (AVM.frameGet s.frame sP + 1)
      let s3 : AVM.State := { s with pc := fn.entry.toNat + (st + 3), frame := f3 }
      have hs2 : AVM.step P s2 = .next s3 := sc_avm_step_addI1 (s := s2) hcode rfl
        (sc_lt_add hst8 (by rfl : Nat.ble 2 8 = true)) h2 (frameGet_set_ne _ hPC _)
      have hf2L : f2.length = fn.numSlots.toNat := (List.length_set ..).trans hlen
      have hf3L : f3.length = fn.numSlots.toNat := (List.length_set ..).trans hf2L
      have hf3C : AVM.frameGet f3 sC = c := by
        rw [frameGet_set_ne _ hCP1, frameGet_frameSet_self _ (hlen.symm ▸ sc_all_lt hCLt sc_m2)]
      obtain ⟨f7, hrun7, hlen7, ht8Eq, hpres7⟩ := step_ws_pred (st := st + 3) hcode
        (Nat.add_assoc st 3 3 ▸ sc_lt_add hst8 (by rfl : Nat.ble 6 8 = true)) h3 h4 h5 h6
        (sc_or2_eq hOr) hf3L (sc_all_lt hTLt sc_m0) (sc_all_lt hTLt sc_m1) (sc_all_lt hTLt sc_m2)
        (sc_all_lt hTLt sc_m3) (sc_all_notIn hTDisj sc_m0 sc_m2).symm (bne_iff_ne.mp ht65)
        (bne_iff_ne.mp ht75) rfl (s := s3)
      rw [show s3.frame = f3 from rfl, hf3C] at ht8Eq
      let s7 : AVM.State := { s with pc := fn.entry.toNat + (st + 7), frame := f7 }
      have hrunTo7 : ∀ r, AVM.run P (7 + r) s = AVM.run P r s7 :=
        sc_run_trans (sc_run_trans (sc_run_trans (sc_run_1 hs0) (sc_run_1 hs1)) (sc_run_1 hs2))
          (by simpa [s3, s7, Nat.add_assoc] using hrun7)
      have hpres3 : ∀ u, u ≠ sC.toNat → u ≠ sP1.toNat → f3.getD u 0 = s.frame.getD u 0 :=
        fun u huC huP1 => by
          dsimp only [f3, f2]; rw [frameSet_getD_ne _ _ _ huP1, frameSet_getD_ne _ _ _ huC]
      have h7c : ∀ {x : Slot}, x ∈ ([sP, sEnd, sC, sP1] : List Slot) →
          AVM.frameGet f7 x = AVM.frameGet f3 x := fun hm =>
        hpres7 _ (slot_toNat_ne_of_ne (sc_all_notIn hTDisj sc_m0 hm))
          (slot_toNat_ne_of_ne (sc_all_notIn hTDisj sc_m1 hm))
          (slot_toNat_ne_of_ne (sc_all_notIn hTDisj sc_m2 hm))
          (slot_toNat_ne_of_ne (sc_all_notIn hTDisj sc_m3 hm))
      have hf7P := (h7c sc_m0).trans (hpres3 _ (slot_toNat_ne_of_ne hPC) (slot_toNat_ne_of_ne hPP1))
      have hf7End := (h7c sc_m1).trans (hpres3 _ (slot_toNat_ne_of_ne (bne_iff_ne.mp hEndC))
        (slot_toNat_ne_of_ne (bne_iff_ne.mp hEndP1)))
      have hf7C := (h7c sc_m2).trans hf3C
      have hf7P1 := (h7c sc_m3).trans (frameGet_frameSet_self _ (hf2L.symm ▸ sc_all_lt hCLt sc_m3))
      by_cases hws : isAsciiWs c = true
      · simp only [hws, ↓reduceIte]
        let contOff := contPc.toNat - fn.entry.toNat
        let s8 : AVM.State := { s with pc := fn.entry.toNat + contOff, frame := f7 }
        have hs7 : AVM.step P s7 = .next s8 := sc_avm_step_jnz_t (s := s7) hcode rfl
          (sc_lt_add hst8 (by rfl : Nat.ble 7 8 = true)) h7 (ht8Eq.trans hws)
          (Nat.add_sub_of_le hContLe).symm
        let f9 := AVM.frameSet f7 sP (AVM.frameGet s.frame sP + 1)
        let s9 : AVM.State := { s with pc := fn.entry.toNat + (contOff + 1), frame := f9 }
        have hs8 : AVM.step P s8 = .next s9 :=
          sc_avm_step_mov (s := s8) hcode rfl (Nat.lt_of_succ_lt hContLt) hCont0 hf7P1
        let s10 : AVM.State := { s with pc := fn.entry.toNat + st, frame := f9 }
        have hs9 : AVM.step P s9 = .next s10 :=
          sc_avm_step_jmp (s := s9) hcode rfl hContLt hCont1 (beq_iff_eq.mp hBackPc)
        have hd5 := sc_all_dead2 hDd sc_m0; have hd6 := sc_all_dead2 hDd sc_m1
        have hd7 := sc_all_dead2 hDd sc_m2; have hd8 := sc_all_dead2 hDd sc_m3
        refine ⟨10, s10, by decide, sc_run_trans (sc_run_trans (sc_run_trans hrunTo7 (sc_run_1 hs7))
            (sc_run_1 hs8)) (sc_run_1 hs9), rfl, rfl, rfl, rfl, (List.length_set ..).trans hlen7,
          frameGet_frameSet_self _ (hlen7.symm ▸ sc_all_lt hCLt sc_m0),
          (frameGet_set_ne _ (bne_iff_ne.mp hPEnd).symm _).trans hf7End,
          fun sc h => by cases h; exact (frameGet_set_ne _ hPC.symm _).trans hf7C,
          fun sp1 h => by cases h; exact (frameGet_set_ne _ hPP1.symm _).trans hf7P1,
          fun u _ huP huC huP1 huLive => by
            rw [frameSet_getD_ne _ _ _ huP]
            exact (hpres7 u (sc_ne_of_dead2 huLive hd5.1 hd5.2) (sc_ne_of_dead2 huLive hd6.1 hd6.2)
              (sc_ne_of_dead2 huLive hd7.1 hd7.2) (sc_ne_of_dead2 huLive hd8.1 hd8.2)).trans
              (hpres3 u (huC sC rfl) (huP1 sP1 rfl))⟩
      · have hwsF : isAsciiWs c = false := Bool.eq_false_iff.mpr hws
        simp only [hwsF, Bool.false_eq_true, ↓reduceIte]
        let s8 : AVM.State := { s with pc := fn.entry.toNat + (st + 8), frame := f7 }
        have hs7 : AVM.step P s7 = .next s8 := sc_avm_step_jnz_f (s := s7) hcode rfl
          (sc_lt_add hst8 (by rfl : Nat.ble 7 8 = true)) h7 (ht8Eq.trans hwsF)
        exact ⟨8, s8, by decide, sc_run_trans hrunTo7 (sc_run_1 hs7), rfl, rfl, rfl, rfl, hlen7,
          hf7P, fun sc h => by cases h; exact hf7C, fun sp1 h => by cases h; exact hf7P1,
          fun u _ _ huC huP1 huLive =>
            (hpres7 u (sc_ne_of_dead1 huLive (sc_all_dead2 hDd sc_m0).2)
              (sc_ne_of_dead1 huLive (sc_all_dead2 hDd sc_m1).2)
              (sc_ne_of_dead1 huLive (sc_all_dead2 hDd sc_m2).2)
              (sc_ne_of_dead1 huLive (sc_all_dead2 hDd sc_m3).2)).trans
              (hpres3 u (huC sC rfl) (huP1 sP1 rfl))⟩
private theorem peel_formB_tail {e st : Nat} {slice : Array Instr} {sP t8 : Slot} {i6 : Instr}
    {nonWsOff : Nat}
    (hNw : checkScanU8WsFormBAt.match_5 (fun _ => Option Nat) i6
      (fun t8' backPc => if (t8' == t8 && decide (0 < st) && backPc.toNat == e + (st - 1)) = true
        then checkScanU8WsFormBAt.match_1 (fun _ => Option Nat) slice[st - 1]?
          (fun sPa sPb => if (sPa == sP && sPb == sP) = true then some (st + 7) else none)
          (fun _ => none)
        else none)
      (fun t8' imm nonWsPc => if (imm == 0 && t8' == t8 && decide (e ≤ nonWsPc.toNat) &&
          decide (st + 8 < slice.size)) = true
        then checkScanU8WsFormBAt.match_3 (fun _ _ => Option Nat) slice[st + 7]? slice[st + 8]?
          (fun sPa sPb backPc => if (sPa == sP && sPb == sP && backPc.toNat == e + st) = true
            then some (nonWsPc.toNat - e) else none) (fun _ _ => none)
        else none)
      (fun _ => none) = some nonWsOff) :
    (∃ backPc : UInt32, i6 = .jnz t8 backPc ∧ 0 < st ∧ backPc.toNat = e + (st - 1) ∧
      slice[st - 1]? = some (.addI sP sP 1 0xffffffffffffffff) ∧ nonWsOff = st + 7) ∨
    (∃ nonWsPc backPc : UInt32, i6 = .jeqI t8 0 nonWsPc ∧ e ≤ nonWsPc.toNat ∧
      st + 8 < slice.size ∧ slice[st + 7]? = some (.addI sP sP 1 0xffffffffffffffff) ∧
      slice[st + 8]? = some (.jmp backPc) ∧ backPc.toNat = e + st ∧
      nonWsOff = nonWsPc.toNat - e) := by
  unfold checkScanU8WsFormBAt.match_5 at hNw
  refine peel_sp_jnz_jeqI hNw (fun t8' backPc hi6 hNw => ?_) (fun t8' imm nonWsPc hi6 hNw => ?_)
  · obtain ⟨hB1, hNw1⟩ := km_ite_bind hNw
    refine ba3 hB1 fun e1 hstPos hBackEq => ?_; have e1 := beq_iff_eq.mp e1; subst e1
    unfold checkScanU8WsFormBAt.match_1 at hNw1
    refine peel_sp_addI_im 1 0xffffffffffffffff hNw1 fun sPa sPb hPrev hNw2 => ?_
    obtain ⟨hPaPb, hEq⟩ := km_ite_some hNw2
    refine ba2 hPaPb fun e2 e3 => ?_; have e2 := beq_iff_eq.mp e2; have e3 := beq_iff_eq.mp e3
    subst e2 e3
    exact Or.inl ⟨backPc, hi6, of_decide_eq_true hstPos, beq_iff_eq.mp hBackEq, hPrev, hEq.symm⟩
  · obtain ⟨hB2, hNw1⟩ := km_ite_bind hNw
    refine ba4 hB2 fun e1 e2 hNwLe hst8 => ?_
    have e1 := beq_iff_eq.mp e1; have e2 := beq_iff_eq.mp e2; subst e1 e2
    unfold checkScanU8WsFormBAt.match_3 at hNw1
    refine peel_sp_addI_im 1 0xffffffffffffffff hNw1 fun sPa sPb h7 hNw1 =>
      peel_sp_jmp hNw1 fun backPc h8 hNw2 => ?_
    obtain ⟨hT, hEq⟩ := km_ite_some hNw2
    refine ba3 hT fun e3 e4 hBackEq => ?_; have e3 := beq_iff_eq.mp e3
    have e4 := beq_iff_eq.mp e4; subst e3 e4
    exact Or.inr ⟨nonWsPc, backPc, hi6, of_decide_eq_true hNwLe, of_decide_eq_true hst8,
      h7, h8, beq_iff_eq.mp hBackEq, hEq.symm⟩
private theorem checkScanU8WsFormBAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8WsDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkScanU8WsFormBAt fn slice liveIn st = some desc) :
    ScanU8WsIterContract P fn liveIn desc := by
  unfold checkScanU8WsFormBAt at hchk; obtain ⟨hpreF, hchk0⟩ := km_ite_none hchk; clear hchk
  have hst7 : st + 7 < slice.size := sc_pre_lt hpreF
  refine peel_formB_hdr hchk0 fun a0 b0 eofPc sC sP t5 sC2 sh1 t6 sC3 t7 t6' sh2 t8 a5 b5 i6
      h0 h1 h2 h3 h4 h5 h6 hchk0 => ?_
  dsimp only at hchk0; unfold checkScanU8WsFormAAt.match_5 at hchk0
  refine sc_opt_cases hchk0 fun sEnd hmEnd hchk0 => ?_
  dsimp only at hchk0; obtain ⟨heLe, hchk2⟩ := km_prop_ite hchk0
  unfold checkScanU8WsFormBAt.match_8 at hchk2
  refine sc_opt_cases hchk2 fun nonWsOff hNw hchk2 => ?_
  dsimp only at hchk2; obtain ⟨hcond0, hchkEq⟩ := km_ite_some hchk2
  have hNonWsDef := peel_formB_tail hNw; clear hNw
  refine ba5 hcond0 fun hP hR hB hD hDd => ba2 hR fun hRE hOr => ba3 hRE fun e1 e2 e3 => ?_
  have e1 := beq_iff_eq.mp e1; have e2 := beq_iff_eq.mp e2; have e3 := beq_iff_eq.mp e3
  clear hcond0 hR hRE; subst sC2 sC3 t6'; rw [← hchkEq]; clear hchkEq
  refine ba4 hP fun _ _ hEofSz hNwSz => ba3 hB fun hPLt _ hTLt =>
    ba5 hD fun hPEnd ht5C ht65 ht75 hTDisj => ?_
  have hPLt := of_decide_eq_true hPLt; have hPEnd := bne_iff_ne.mp hPEnd
  refine ⟨hPLt, (fun _ h => by cases h), (fun _ h => by cases h),
    beq_iff_eq.mp hEofSz, beq_iff_eq.mp hNwSz, ?_, ?_⟩
  · intro s hpc hlen heq
    have hs0 := sc_avm_step_jeq_eq hcode hpc (sc_lt_add hst7 (by rfl : Nat.ble 0 7 = true)) h0
      (beq_iff_eq.mp ((sc_comm_beq hmEnd s.frame).trans (beq_iff_eq.mpr heq))) heLe
    exact ⟨1, _, Nat.zero_lt_one, sc_run_1 hs0, rfl, rfl, rfl, rfl, rfl⟩
  · intro s hpc hlen hne
    have hs0 := sc_avm_step_jeq_ne hcode hpc (sc_lt_add hst7 (by rfl : Nat.ble 0 7 = true)) h0
      (fun h => hne (beq_iff_eq.mp ((sc_comm_beq hmEnd s.frame).symm.trans (beq_iff_eq.mpr h))))
    let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1) }
    cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff with
    | none =>
      have htrap := sc_avm_step_ld1_none (s := s1) hcode rfl
        (sc_lt_add hst7 (by rfl : Nat.ble 1 7 = true)) h1 hld
      exact ⟨1, sc_run_trap_trans (sc_run_1 hs0) (fun r => by
        rw [Nat.zero_add, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [htrap])⟩
    | some c =>
      let f2 := AVM.frameSet s.frame sC c
      let s2 : AVM.State := { s with pc := fn.entry.toNat + (st + 2), frame := f2 }
      have hs1 : AVM.step P s1 = .next s2 := sc_avm_step_ld1_some (s := s1) hcode rfl
        (sc_lt_add hst7 (by rfl : Nat.ble 1 7 = true)) h1 hld
      have hf2L : f2.length = fn.numSlots.toNat := (List.length_set ..).trans hlen
      have hf2C : AVM.frameGet f2 sC = c :=
        frameGet_frameSet_self _ (hlen.symm ▸ sc_all_lt hTLt sc_m0)
      obtain ⟨f6, hrun6, hlen6, ht8Eq, hpres6⟩ := step_ws_pred (st := st + 2) hcode
        (Nat.add_assoc st 2 3 ▸ sc_lt_add hst7 (by rfl : Nat.ble 5 7 = true)) h2 h3 h4 h5
        (sc_or2_eq hOr) hf2L (sc_all_lt hTLt sc_m1) (sc_all_lt hTLt sc_m2) (sc_all_lt hTLt sc_m3)
        (sc_all_lt hTLt sc_m4) (bne_iff_ne.mp ht5C) (bne_iff_ne.mp ht65) (bne_iff_ne.mp ht75)
        rfl (s := s2)
      rw [show s2.frame = f2 from rfl, hf2C] at ht8Eq
      let s6 : AVM.State := { s with pc := fn.entry.toNat + (st + 6), frame := f6 }
      have hrunTo6 : ∀ r, AVM.run P (6 + r) s = AVM.run P r s6 :=
        sc_run_trans (sc_run_trans (sc_run_1 hs0) (sc_run_1 hs1))
          (by simpa [s2, s6, Nat.add_assoc] using hrun6)
      have hpres6All : ∀ u, u ≠ sC.toNat → u ≠ t5.toNat → u ≠ t6.toNat → u ≠ t7.toNat →
          u ≠ t8.toNat → f6.getD u 0 = s.frame.getD u 0 :=
        fun u huC hu5 hu6 hu7 hu8 => (hpres6 u hu5 hu6 hu7 hu8).trans (frameSet_getD_ne _ _ _ huC)
      have hf6P : AVM.frameGet f6 sP = AVM.frameGet s.frame sP := hpres6All _
        (slot_toNat_ne_of_ne (sc_all_pair_ne hTDisj sc_m0).1.symm)
        (slot_toNat_ne_of_ne (sc_all_pair_ne hTDisj sc_m1).1.symm)
        (slot_toNat_ne_of_ne (sc_all_pair_ne hTDisj sc_m2).1.symm)
        (slot_toNat_ne_of_ne (sc_all_pair_ne hTDisj sc_m3).1.symm)
        (slot_toNat_ne_of_ne (sc_all_pair_ne hTDisj sc_m4).1.symm)
      have hf6End : AVM.frameGet f6 sEnd = AVM.frameGet s.frame sEnd := hpres6All _
        (slot_toNat_ne_of_ne (sc_all_pair_ne hTDisj sc_m0).2.symm)
        (slot_toNat_ne_of_ne (sc_all_pair_ne hTDisj sc_m1).2.symm)
        (slot_toNat_ne_of_ne (sc_all_pair_ne hTDisj sc_m2).2.symm)
        (slot_toNat_ne_of_ne (sc_all_pair_ne hTDisj sc_m3).2.symm)
        (slot_toNat_ne_of_ne (sc_all_pair_ne hTDisj sc_m4).2.symm)
      have hddC := sc_all_dead2 hDd sc_m0; have hdd5 := sc_all_dead2 hDd sc_m1
      have hdd6 := sc_all_dead2 hDd sc_m2; have hdd7 := sc_all_dead2 hDd sc_m3
      have hdd8 := sc_all_dead2 hDd sc_m4
      have hpresLive2 : ∀ {u}, ((liveIn.getD (eofPc.toNat - fn.entry.toNat) #[]).getD u false =
          true ∨ (liveIn.getD nonWsOff #[]).getD u false = true) →
          f6.getD u 0 = s.frame.getD u 0 := fun hu =>
        hpres6All _ (sc_ne_of_dead2 hu hddC.1 hddC.2) (sc_ne_of_dead2 hu hdd5.1 hdd5.2)
          (sc_ne_of_dead2 hu hdd6.1 hdd6.2) (sc_ne_of_dead2 hu hdd7.1 hdd7.2)
          (sc_ne_of_dead2 hu hdd8.1 hdd8.2)
      have hpresLive1 : ∀ {u}, (liveIn.getD nonWsOff #[]).getD u false = true →
          f6.getD u 0 = s.frame.getD u 0 := fun hu =>
        hpres6All _ (sc_ne_of_dead1 hu hddC.2) (sc_ne_of_dead1 hu hdd5.2)
          (sc_ne_of_dead1 hu hdd6.2) (sc_ne_of_dead1 hu hdd7.2) (sc_ne_of_dead1 hu hdd8.2)
      rcases hNonWsDef with ⟨backPc, rfl, hstPos, hBackEq, hPrev, rfl⟩ |
          ⟨nonWsPc, backPc, rfl, hNwLe, hst8, h7, h8, hBackEq, rfl⟩
      · by_cases hws : isAsciiWs c = true
        · simp only [hws, ↓reduceIte]
          let sPre : AVM.State := { s with pc := fn.entry.toNat + (st - 1), frame := f6 }
          have hs6 : AVM.step P s6 = .next sPre := sc_avm_step_jnz_t (s := s6) hcode rfl
            (sc_lt_add hst7 (by rfl : Nat.ble 6 7 = true)) h6 (ht8Eq.trans hws) hBackEq
          let f7 := AVM.frameSet f6 sP (AVM.frameGet s.frame sP + 1)
          let s7 : AVM.State := { s with pc := fn.entry.toNat + st, frame := f7 }
          have hsPre : AVM.step P sPre = .next s7 := by
            have h := sc_avm_step_addI1 (s := sPre) hcode rfl
              (Nat.lt_of_le_of_lt (Nat.sub_le st 1) (sc_lt_add hst7 (by rfl : Nat.ble 0 7 = true)))
              hPrev hf6P
            rwa [Nat.sub_add_cancel hstPos] at h
          exact ⟨8, s7, by decide,
            sc_run_trans (sc_run_trans hrunTo6 (sc_run_1 hs6)) (sc_run_1 hsPre),
            rfl, rfl, rfl, rfl, (List.length_set ..).trans hlen6,
            frameGet_frameSet_self _ (hlen6.symm ▸ hPLt),
            (frameGet_set_ne _ hPEnd.symm _).trans hf6End,
            (fun _ h => by cases h), (fun _ h => by cases h),
            fun _ _ huP _ _ huLive => by rw [frameSet_getD_ne _ _ _ huP]; exact hpresLive2 huLive⟩
        · have hwsF : isAsciiWs c = false := Bool.eq_false_iff.mpr hws
          simp only [hwsF, Bool.false_eq_true, ↓reduceIte]
          let s7 : AVM.State := { s with pc := fn.entry.toNat + (st + 7), frame := f6 }
          have hs6 : AVM.step P s6 = .next s7 := sc_avm_step_jnz_f (s := s6) hcode rfl
            (sc_lt_add hst7 (by rfl : Nat.ble 6 7 = true)) h6 (ht8Eq.trans hwsF)
          exact ⟨7, s7, by decide, sc_run_trans hrunTo6 (sc_run_1 hs6), rfl, rfl, rfl, rfl, hlen6,
            hf6P, (fun _ h => by cases h), (fun _ h => by cases h),
            fun _ _ _ _ _ huLive => hpresLive1 huLive⟩
      · by_cases hws : isAsciiWs c = true
        · simp only [hws, ↓reduceIte]
          let s7 : AVM.State := { s with pc := fn.entry.toNat + (st + 7), frame := f6 }
          have hs6 : AVM.step P s6 = .next s7 := sc_avm_step_jeqI0_f (s := s6) hcode rfl
            (sc_lt_add hst7 (by rfl : Nat.ble 6 7 = true)) h6
            (beq_false_of_ne (bne_iff_ne.mp (ht8Eq.trans hws)))
          let f8 := AVM.frameSet f6 sP (AVM.frameGet s.frame sP + 1)
          let s8 : AVM.State := { s with pc := fn.entry.toNat + (st + 8), frame := f8 }
          have hs7 : AVM.step P s7 = .next s8 := sc_avm_step_addI1 (s := s7) hcode rfl hst7 h7 hf6P
          let s9 : AVM.State := { s with pc := fn.entry.toNat + st, frame := f8 }
          have hs8 : AVM.step P s8 = .next s9 := sc_avm_step_jmp (s := s8) hcode rfl hst8 h8 hBackEq
          exact ⟨9, s9, by decide, sc_run_trans (sc_run_trans (sc_run_trans hrunTo6 (sc_run_1 hs6))
              (sc_run_1 hs7)) (sc_run_1 hs8), rfl, rfl, rfl, rfl, (List.length_set ..).trans hlen6,
            frameGet_frameSet_self _ (hlen6.symm ▸ hPLt),
            (frameGet_set_ne _ hPEnd.symm _).trans hf6End,
            (fun _ h => by cases h), (fun _ h => by cases h),
            fun _ _ huP _ _ huLive => by rw [frameSet_getD_ne _ _ _ huP]; exact hpresLive2 huLive⟩
        · have hwsF : isAsciiWs c = false := Bool.eq_false_iff.mpr hws
          simp only [hwsF, Bool.false_eq_true, ↓reduceIte]
          let s7 : AVM.State :=
            { s with pc := fn.entry.toNat + (nonWsPc.toNat - fn.entry.toNat), frame := f6 }
          have hs6 : AVM.step P s6 = .next s7 := sc_avm_step_jeqI0_t (s := s6) hcode rfl
            (sc_lt_add hst7 (by rfl : Nat.ble 6 7 = true)) h6
            (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp (ht8Eq.trans hwsF)))
            (Nat.add_sub_of_le hNwLe).symm
          exact ⟨7, s7, by decide, sc_run_trans hrunTo6 (sc_run_1 hs6), rfl, rfl, rfl, rfl, hlen6,
            hf6P, (fun _ h => by cases h), (fun _ h => by cases h),
            fun _ _ _ _ _ huLive => hpresLive1 huLive⟩
private theorem frameSetOpt_length (f : List UInt64) (s? : Option Slot) (v : UInt64) :
    (frameSetOpt f s? v).length = f.length := by
  cases s? with | none => rfl | some _ => exact frameSet_length ..
private theorem frameSetOpt3_length (f : List UInt64) (sP : Slot) (sC? sP1? : Option Slot)
    (vP vC vP1 : UInt64) :
    (frameSetOpt (frameSetOpt (AVM.frameSet f sP vP) sC? vC) sP1? vP1).length = f.length := by
  rw [frameSetOpt_length, frameSetOpt_length, frameSet_length]
private theorem frameSetOpt_getD_ne (f : List UInt64) (s? : Option Slot) (v : UInt64) {u : Nat}
    (hne : ∀ sl, s? = some sl → u ≠ sl.toNat) : (frameSetOpt f s? v).getD u 0 = f.getD u 0 := by
  cases s? with | none => rfl | some sl => exact frameSet_getD_ne f sl v (hne sl rfl)
private theorem frameSetOpt_getD_eq {f : List UInt64} {s? : Option Slot} {sl : Slot} {v : UInt64}
    (h : s? = some sl) (hlt : sl.toNat < f.length) : (frameSetOpt f s? v).getD sl.toNat 0 = v := by
  rw [h]; exact frameSet_getD_eq hlt v
private theorem scanU8WsLoopMem64_congr (sC? sP1? : Option Slot) (pEnd : UInt64) (m : Mem 64) :
    ∀ (k : Nat) (p cA p1A cB p1B : UInt64),
      (sC?.isSome → cA = cB) → (sP1?.isSome → p1A = p1B) →
      (scanU8WsLoopMem64 pEnd m k p cA p1A = none ↔
       scanU8WsLoopMem64 pEnd m k p cB p1B = none) ∧
      (∀ isEof pF cF p1F, scanU8WsLoopMem64 pEnd m k p cA p1A = some (isEof, pF, cF, p1F) →
        ∃ cF' p1F', scanU8WsLoopMem64 pEnd m k p cB p1B = some (isEof, pF, cF', p1F') ∧
          (sC?.isSome → cF = cF') ∧ (sP1?.isSome → p1F = p1F')) := by
  intro k; cases k with
  | zero =>
    intro _ _ _ cB p1B hcE hpE
    exact ⟨Iff.intro (fun h => nomatch h) (fun h => nomatch h), fun _ _ _ _ h => by
      simp only [scanU8WsLoopMem64, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨cB, p1B, rfl, hcE, hpE⟩⟩
  | succ _ =>
    intro p _ _ cB p1B hcE hpE; unfold scanU8WsLoopMem64
    by_cases hpe : (p == pEnd) = true
    · simp only [hpe, ↓reduceIte]
      refine ⟨Iff.intro (fun h => nomatch h) (fun h => nomatch h), fun _ _ _ _ h => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨cB, p1B, rfl, hcE, hpE⟩
    · simp only [Bool.eq_false_iff.mpr hpe, Bool.false_eq_true, ↓reduceIte]
      cases hld : AVM.memLoad m 1 false p 0xff with
      | none => exact ⟨trivial, fun _ _ _ _ h => nomatch h⟩
      | some c' =>
        dsimp only; by_cases hws' : isAsciiWs c' = true
        · simp only [hws', ↓reduceIte]
          exact ⟨trivial, fun _ _ cF p1F h => ⟨cF, p1F, h, fun _ => rfl, fun _ => rfl⟩⟩
        · simp only [Bool.eq_false_iff.mpr hws', Bool.false_eq_true, ↓reduceIte]
          refine ⟨trivial, fun _ _ _ _ h => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨c', p + 1, rfl, fun _ => rfl, fun _ => rfl⟩
private theorem frameSetOpt3_getD_eq {f g : List UInt64} {ns : Nat} {sP : Slot}
    {sC? sP1? : Option Slot} {pV cV p1V : UInt64} {u : Nat}
    (hfl : f.length = ns) (hPLt : sP.toNat < ns)
    (hCLt : ∀ sc, sC? = some sc → sc.toNat < ns) (hP1Lt : ∀ sp1, sP1? = some sp1 → sp1.toNat < ns)
    (hP : AVM.frameGet g sP = pV) (hC : ∀ sc, sC? = some sc → AVM.frameGet g sc = cV)
    (hP1 : ∀ sp1, sP1? = some sp1 → AVM.frameGet g sp1 = p1V)
    (hOther : u ≠ sP.toNat → (∀ sc, sC? = some sc → u ≠ sc.toNat) →
      (∀ sp1, sP1? = some sp1 → u ≠ sp1.toNat) → f.getD u 0 = g.getD u 0) :
    (frameSetOpt (frameSetOpt (AVM.frameSet f sP pV) sC? cV) sP1? p1V).getD u 0 = g.getD u 0 := by
  have hl1 : (AVM.frameSet f sP pV).length = ns := (List.length_set ..).trans hfl
  have hl2 : (frameSetOpt (AVM.frameSet f sP pV) sC? cV).length = ns :=
    (frameSetOpt_length ..).trans hl1
  by_cases huP1 : ∃ sp1, sP1? = some sp1 ∧ u = sp1.toNat
  · rcases huP1 with ⟨sp1, hsp1, rfl⟩
    rw [frameSetOpt_getD_eq hsp1 (hl2.symm ▸ hP1Lt sp1 hsp1)]; exact (hP1 sp1 hsp1).symm
  · rw [frameSetOpt_getD_ne _ _ _ (fun sp1 h heq => huP1 ⟨sp1, h, heq⟩)]
    by_cases huC : ∃ sc, sC? = some sc ∧ u = sc.toNat
    · rcases huC with ⟨sc, hsc, rfl⟩
      rw [frameSetOpt_getD_eq hsc (hl1.symm ▸ hCLt sc hsc)]; exact (hC sc hsc).symm
    · rw [frameSetOpt_getD_ne _ _ _ (fun sc h heq => huC ⟨sc, h, heq⟩)]
      by_cases huP : u = sP.toNat
      · subst huP; rw [frameSet_getD_eq (hfl.symm ▸ hPLt)]; exact hP.symm
      · rw [frameSet_getD_ne _ _ _ huP]
        exact hOther huP (fun sc h heq => huC ⟨sc, h, heq⟩) (fun sp1 h heq => huP1 ⟨sp1, h, heq⟩)
private theorem scanU8Ws_contract_sound {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : ScanU8WsDesc} (hc : ScanU8WsIterContract P fn liveIn desc) :
    ∀ n s, s.pc = fn.entry.toNat + desc.headerOff → s.frame.length = fn.numSlots.toNat →
      AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd →
      (AVM.frameGet s.frame desc.sEnd).toNat - (AVM.frameGet s.frame desc.sP).toNat = n →
      (execScanU8WsAVM desc fn.entry.toNat s = none → ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
      (∀ sExec, execScanU8WsAVM desc fn.entry.toNat s = some sExec →
        ∃ k s' exitOff, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
          sExec.pc = fn.entry.toNat + exitOff ∧ s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
          s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
          FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame) := by
  have ⟨hcPLt, hcCLt, hcP1Lt, hcEofSz, hcNwSz, hcEofStep, hcIter⟩ := hc
  intro n; induction n with
  | zero =>
    intro s hpc hlen hle hdiff
    obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hf1⟩ :=
      hcEofStep s hpc hlen (sc_u64_eq_of_le_sub0 hle hdiff)
    unfold execScanU8WsAVM execScanU8WsAVM.match_1; dsimp only
    simp only [hdiff, scanU8WsLoopMem64, ↓reduceIte, Option.some.injEq]
    refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩; subst hsEq
    refine ⟨k1, s1, desc.eofOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
      (frameSetOpt3_length ..).trans hlen, hf1.symm ▸ hlen, hcEofSz, fun u _ _ => ?_⟩
    rw [hf1]
    exact frameSetOpt3_getD_eq hlen hcPLt (fun sc h => (hcCLt sc h).1)
      (fun sp1 h => (hcP1Lt sp1 h).1) rfl (fun sc h => by rw [h]) (fun sp1 h => by rw [h])
      (fun _ _ _ => rfl)
  | succ m ih =>
    intro s hpc hlen _ hdiff
    have hlt := sc_u64_lt_of_sub_succ hdiff
    have hne : AVM.frameGet s.frame desc.sP ≠ AVM.frameGet s.frame desc.sEnd :=
      fun heq => UInt64.lt_irrefl _ (heq ▸ hlt)
    have h1 := hcIter s hpc hlen hne; unfold execScanU8WsAVM
    simp only [hdiff, scanU8WsLoopMem64, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame desc.sP) 0xff with
    | none => simp only [hld] at h1 ⊢; exact ⟨fun _ => h1, fun _ h => by cases h⟩
    | some c =>
      simp only [hld] at h1 ⊢
      by_cases hws : isAsciiWs c = true
      · simp only [hws, ↓reduceIte] at h1 ⊢
        obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
          hP1, hEnd1, hC1, hP11, hLive1⟩ := h1
        have hinc := sc_u64_add1_toNat hlt
        have hdiff1 : (AVM.frameGet s1.frame desc.sEnd).toNat -
            (AVM.frameGet s1.frame desc.sP).toNat = m := by
          rw [hEnd1, hP1, hinc]; exact sc_sub_add1_eq hdiff
        have hle1 : AVM.frameGet s1.frame desc.sP ≤ AVM.frameGet s1.frame desc.sEnd := by
          show (AVM.frameGet s1.frame desc.sP).toNat ≤ (AVM.frameGet s1.frame desc.sEnd).toNat
          rw [hEnd1, hP1, hinc]; exact hlt
        obtain ⟨ihNone, ihSome⟩ := ih s1 hpc1 hlen1 hle1 hdiff1
        have hRel := scanU8WsLoopMem64_congr desc.sC? desc.sP1?
          (AVM.frameGet s.frame desc.sEnd) s.mem m (AVM.frameGet s.frame desc.sP + 1) c
          (AVM.frameGet s.frame desc.sP + 1)
          (Option.rec 0 (fun val => AVM.frameGet s1.frame val) desc.sC?)
          (Option.rec 0 (fun val => AVM.frameGet s1.frame val) desc.sP1?)
          (by cases hsc : desc.sC? with
            | none => intro h; cases h | some sc => intro _; exact (hC1 sc hsc).symm)
          (by cases hsp : desc.sP1? with
            | none => intro h; cases h | some sp1 => intro _; exact (hP11 sp1 hsp).symm)
        constructor
        · intro hnone
          have hloopN : scanU8WsLoopMem64 (AVM.frameGet s.frame desc.sEnd) s.mem m
              (AVM.frameGet s.frame desc.sP + 1) c (AVM.frameGet s.frame desc.sP + 1) = none := by
            cases htl : scanU8WsLoopMem64 (AVM.frameGet s.frame desc.sEnd) s.mem m
                (AVM.frameGet s.frame desc.sP + 1) c (AVM.frameGet s.frame desc.sP + 1) with
            | none => rfl | some _ => rw [htl] at hnone; cases hnone
          have hnone1 : execScanU8WsAVM desc fn.entry.toNat s1 = none := by
            unfold execScanU8WsAVM execScanU8WsAVM.match_1; dsimp only
            rw [hdiff1, hEnd1, hmem1, hP1, hRel.1.mp hloopN]
          obtain ⟨k2, hk2⟩ := ihNone hnone1; exact ⟨k1 + k2, sc_run_trap_trans hrun1 hk2⟩
        · intro sExec hexec
          cases htl : scanU8WsLoopMem64 (AVM.frameGet s.frame desc.sEnd) s.mem m
              (AVM.frameGet s.frame desc.sP + 1) c (AVM.frameGet s.frame desc.sP + 1) with
          | none => rw [htl] at hexec; cases hexec
          | some p2 =>
            obtain ⟨isEof, pF, cF, p1F⟩ := p2
            simp only [htl, Option.some.injEq] at hexec; subst hexec
            obtain ⟨cF', p1F', htl1, hcFEq, hp1FEq⟩ := hRel.2 isEof pF cF p1F htl
            let sExec1 : AVM.State := { s1 with
              pc := fn.entry.toNat + (if isEof then desc.eofOff else desc.nonWsOff)
              frame := frameSetOpt (frameSetOpt (AVM.frameSet s1.frame desc.sP pF) desc.sC? cF')
                desc.sP1? p1F' }
            have hexec1 : execScanU8WsAVM desc fn.entry.toNat s1 = some sExec1 := by
              unfold execScanU8WsAVM execScanU8WsAVM.match_1; dsimp only
              rw [hdiff1, hEnd1, hmem1, hP1, htl1]; dsimp only [sExec1]; rw [hmem1]
            obtain ⟨k2, s', exitOff, hk2Pos, hrun2, hpcE1, hpc2, hmem2, hstk2, hrc2, hag2⟩ :=
              ihSome sExec1 hexec1
            have hexitEq : exitOff = if isEof then desc.eofOff else desc.nonWsOff :=
              Nat.add_left_cancel hpcE1.symm
            subst hexitEq
            refine ⟨k1 + k2, s', if isEof then desc.eofOff else desc.nonWsOff,
              Nat.add_pos_left hk1Pos k2, sc_run_trans hrun1 hrun2, rfl, hpc2,
              hmem2.trans hmem1, hstk2.trans hstk1, hrc2.trans hrc1,
              (frameSetOpt3_length ..).trans hlen, hag2.2.1, hag2.2.2.1, fun u huLt huLive => ?_⟩
            have h2u := hag2.2.2.2 u huLt huLive; dsimp only [sExec1] at h2u; rw [← h2u]
            have hl1 : (AVM.frameSet s1.frame desc.sP pF).length = fn.numSlots.toNat :=
              (List.length_set ..).trans hlen1
            have hl2 : (frameSetOpt (AVM.frameSet s1.frame desc.sP pF) desc.sC? cF').length =
                fn.numSlots.toNat := (frameSetOpt_length ..).trans hl1
            refine frameSetOpt3_getD_eq hlen hcPLt (fun sc h => (hcCLt sc h).1)
              (fun sp1 h => (hcP1Lt sp1 h).1) ?_ ?_ ?_ (fun huP huC huP1 => ?_)
            · show (frameSetOpt (frameSetOpt (AVM.frameSet s1.frame desc.sP pF) desc.sC? cF')
                  desc.sP1? p1F').getD desc.sP.toNat 0 = pF
              rw [frameSetOpt_getD_ne _ _ _ (fun sp1 h =>
                    (slot_toNat_ne_of_ne (hcP1Lt sp1 h).2.1).symm),
                frameSetOpt_getD_ne _ _ _ (fun sc h => (slot_toNat_ne_of_ne (hcCLt sc h).2).symm),
                frameSet_getD_eq (hlen1.symm ▸ hcPLt)]
            · intro sc hsc
              show (frameSetOpt (frameSetOpt (AVM.frameSet s1.frame desc.sP pF) desc.sC? cF')
                  desc.sP1? p1F').getD sc.toNat 0 = cF
              rw [frameSetOpt_getD_ne _ _ _ (fun sp1 h =>
                    (slot_toNat_ne_of_ne ((hcP1Lt sp1 h).2.2 sc hsc)).symm),
                frameSetOpt_getD_eq hsc (hl1.symm ▸ (hcCLt sc hsc).1)]
              exact (hcFEq (by rw [hsc]; rfl)).symm
            · intro sp1 hsp1
              show (frameSetOpt (frameSetOpt (AVM.frameSet s1.frame desc.sP pF) desc.sC? cF')
                  desc.sP1? p1F').getD sp1.toNat 0 = p1F
              rw [frameSetOpt_getD_eq hsp1 (hl2.symm ▸ (hcP1Lt sp1 hsp1).1)]
              exact (hp1FEq (by rw [hsp1]; rfl)).symm
            · rw [frameSetOpt_getD_ne _ _ _ huP1, frameSetOpt_getD_ne _ _ _ huC,
                frameSet_getD_ne _ _ _ huP]
              have hOr : (liveIn.getD desc.eofOff #[]).getD u false = true ∨
                  (liveIn.getD desc.nonWsOff #[]).getD u false = true :=
                by cases isEof; exact Or.inr huLive; exact Or.inl huLive
              exact (hLive1 u huLt huP huC huP1 hOr).symm
      · have hwsF : isAsciiWs c = false := Bool.eq_false_iff.mpr hws
        simp only [hwsF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h1 ⊢
        obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
          hP1, hC1, hP11, hLive1⟩ := h1
        refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩; subst hsEq
        refine ⟨k1, s1, desc.nonWsOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
          (frameSetOpt3_length ..).trans hlen, hlen1, hcNwSz, fun u huLt huLive =>
          frameSetOpt3_getD_eq hlen hcPLt (fun sc h => (hcCLt sc h).1)
            (fun sp1 h => (hcP1Lt sp1 h).1) hP1 hC1 hP11
            (fun huP huC huP1 => (hLive1 u huLt huP huC huP1 huLive).symm)⟩
public theorem checkScanU8WsAt_sound_impl {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8WsDesc} {s : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU8WsAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff) (hlen : s.frame.length = fn.numSlots.toNat)
    (hle : AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd) :
    (execScanU8WsAVM desc fn.entry.toNat s = none → ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execScanU8WsAVM desc fn.entry.toNat s = some sExec →
      ∃ k s' exitOff, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        sExec.pc = fn.entry.toNat + exitOff ∧ s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame) := by
  have hcode : AVMCode P fn slice := hslice ▸ prog_code_eq_extractSlice_scan hwf hfn
  unfold checkScanU8WsAt at hchk
  cases h1 : checkScanU8WsFormAAt fn slice liveIn st with
  | some _ =>
    simp only [h1, Option.some.injEq] at hchk; subst hchk
    exact scanU8Ws_contract_sound (checkScanU8WsFormAAt_contract hcode h1) _ s hpc hlen hle rfl
  | none =>
    simp only [h1] at hchk
    exact scanU8Ws_contract_sound (checkScanU8WsFormBAt_contract hcode hchk) _ s hpc hlen hle rfl
public theorem checkScanU8WsAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8WsDesc} {s : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU8WsAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff) (hlen : s.frame.length = fn.numSlots.toNat)
    (hle : AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd) :
    (execScanU8WsAVM desc fn.entry.toNat s = none → ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execScanU8WsAVM desc fn.entry.toNat s = some sExec →
      ∃ k s' exitOff, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        sExec.pc = fn.entry.toNat + exitOff ∧ s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame) :=
  checkScanU8WsAt_sound_impl hwf hfn hslice hchk hpc hlen hle
public theorem scanU8Ws_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8WsDesc}
    {s sExec : AVM.State} {mem : ByteArray} (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU8WsAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff) (hlen : s.frame.length = fn.numSlots.toNat)
    (href : MemRefines mem s.mem) (hexec : execScanU8WsAVM desc fn.entry.toNat s = some sExec)
    (hbds : checkScanU8WsBounds (AVM.frameGet s.frame desc.sP)
      (AVM.frameGet s.frame desc.sEnd) mem = true) :
    ∃ k s' exitOff, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
      execScanU8WsFrame desc s.frame mem = some (exitOff, sExec.frame) ∧
      s'.pc = fn.entry.toNat + exitOff ∧ s'.mem = s.mem ∧ s'.stk = s.stk ∧
      s'.retCount = s.retCount ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame := by
  have hle : AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd := by
    by_cases hsz : mem.size < USize.size
    · exact (by simpa [checkScanU8WsBounds, hsz, Bool.and_eq_true] using hbds :
        AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd ∧ _).1
    · simp [checkScanU8WsBounds, hsz] at hbds
  obtain ⟨k, s', exitOff, hkPos, hrun, hpcE, hpc', hmem', hstk', hrc', hag⟩ :=
    (checkScanU8WsAt_sound hwf hfn hslice hchk hpc hlen hle).2 sExec hexec
  obtain ⟨nextOff, hfr, hpcF⟩ := execScanU8WsFrame_refines_AVM href hexec hbds
  have hoffEq : nextOff = exitOff := Nat.add_left_cancel (hpcF.symm.trans hpcE); subst hoffEq
  obtain ⟨_, _, _, _, _, hsEq⟩ := scanU8SkipWs_refines_execAVM href hexec hbds
  exact ⟨k, s', nextOff, hkPos, hrun, hfr, hpc'.trans hpcE, by rw [hmem', hsEq],
    by rw [hstk', hsEq], by rw [hrc', hsEq], hag⟩
/-! ## 7. Concrete `LocalSteps` Soundness for `scanU32OrEq` & `scanU32ShlEq` (`ScanKernel v2`) -/
private abbrev ScanU32OrEqStepFn (P : Prog) (entry st hiSz : Nat) (mem : ByteArray)
    (hsz : mem.size < USize.size) (sIdx sLim sBase sTarget sAcc t0 t1 : Slot) (idx32 : Bool) :
    Prop :=
  ∀ (pcC : USize) (hiC : ByteArray), hiC.size = hiSz → pcC.toNat = entry + st →
    scanIdxNoWrap idx32 (getSlotD hiC sIdx) (getSlotD hiC sLim) →
    (hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 < mem.size) →
    ∃ pcN hiN,
      pcN.toNat = entry + (if getSlotD hiC sIdx + 1 < getSlotD hiC sLim then st else st + 5) ∧
      LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hiC.size ∧
      getSlotD hiN sIdx = getSlotD hiC sIdx + 1 ∧
      getSlotD hiN sAcc =
        (if ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize hfitC hsz ==
            getSlotD hiC sTarget then getSlotD hiC sAcc ||| 1 else getSlotD hiC sAcc) ∧
      getSlotD hiN sLim = getSlotD hiC sLim ∧ getSlotD hiN sBase = getSlotD hiC sBase ∧
      getSlotD hiN sTarget = getSlotD hiC sTarget ∧
      (∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 → getSlotD hiN s = getSlotD hiC s)
section
variable {P : Prog} {entry st hiSz : Nat} {mem : ByteArray} {hsz : mem.size < USize.size}
  {sIdx sLim sBase sTarget sAcc t0 t1 : Slot} {idx32 : Bool} {limV baseV tgtV : UInt64}
private theorem scanU32OrEq_drain
    (hstep : ScanU32OrEqStepFn P entry st hiSz mem hsz sIdx sLim sBase sTarget sAcc t0 t1 idx32)
    (hlim32 : idx32 = true → limV ≤ 0xffffffff) (hfit : baseV.toNat + limV.toNat * 4 ≤ mem.size) :
    ∀ (n : Nat) (pcC : USize) (hiC : ByteArray), hiC.size = hiSz → pcC.toNat = entry + st →
      getSlotD hiC sLim = limV → getSlotD hiC sBase = baseV → getSlotD hiC sTarget = tgtV →
      ((getSlotD hiC sAcc &&& 1) != 0) = true → getSlotD hiC sIdx < limV →
      limV.toNat - (getSlotD hiC sIdx).toNat = n →
      ∃ pcEnd hiEnd, pcEnd.toNat = entry + (st + 5) ∧ LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧
        hiEnd.size = hiSz ∧ getSlotD hiEnd sIdx = limV ∧ getSlotD hiEnd sAcc = getSlotD hiC sAcc ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 →
          getSlotD hiEnd s = getSlotD hiC s) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ hltC hdiff; exact absurd hltC (sc_not_lt_of_sub0 hdiff)
  | succ m ih =>
    intro pcC hiC hszC hpcC hLimC hBaseC hTgtC hBit1 hltC hdiff
    have hnwC := scanIdxNoWrap_of_lt (fun h => hLimC.symm ▸ hlim32 h) (hLimC.symm ▸ hltC)
    have hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
        mem.size := by rw [hBaseC]; exact scanRange4_addr_ok hfit hsz hltC
    obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIdxN, hAccN, hLimN, hBaseN, hTgtN, hPresN⟩ :=
      hstep pcC hiC hszC hpcC hnwC hfitC
    have hAccStay : getSlotD hiN sAcc = getSlotD hiC sAcc := by
      rw [hAccN]; split <;> first | exact sc_u64_or1_of_bit0 hBit1 | rfl
    have hinc := (stepScanIdx_eq_add1 hnwC).2
    cases m with
    | zero =>
      have heqLim := sc_u64_add1_eq_of_sub1 hinc hdiff
      have hnlt : ¬ (getSlotD hiC sIdx + 1 < getSlotD hiC sLim) := by
        rw [hLimC, heqLim]; exact UInt64.lt_irrefl _
      simp only [hnlt, ↓reduceIte] at hpcN
      exact ⟨pcN, hiN, hpcN, hst1, hszN.trans hszC, hIdxN.trans heqLim, hAccStay, hPresN⟩
    | succ m' =>
      have hlt1 := sc_u64_add1_lt_of_sub_succ2 hinc hdiff
      have hlt1C : getSlotD hiC sIdx + 1 < getSlotD hiC sLim := hLimC.symm ▸ hlt1
      simp only [hlt1C, ↓reduceIte] at hpcN
      obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hAE, hPE⟩ :=
        ih pcN hiN (hszN.trans hszC) hpcN (hLimN.trans hLimC) (hBaseN.trans hBaseC)
          (hTgtN.trans hTgtC) (hAccStay.symm ▸ hBit1) (hIdxN.symm ▸ hlt1)
          (by rw [hIdxN, hinc]; exact sc_sub_add1_eq2 hdiff)
      exact ⟨pcE, hiE, hpcE, hst1.trans hst2, hszE, hIE, hAE.trans hAccStay,
        fun s hI hA h0 h1 => (hPE s hI hA h0 h1).trans (hPresN s hI hA h0 h1)⟩
private theorem scanU32OrEq_core
    (hstep : ScanU32OrEqStepFn P entry st hiSz mem hsz sIdx sLim sBase sTarget sAcc t0 t1 idx32)
    (hlim32 : idx32 = true → limV ≤ 0xffffffff) (hfit : baseV.toNat + limV.toNat * 4 ≤ mem.size) :
    ∀ (n : Nat) (pcC : USize) (hiC : ByteArray), hiC.size = hiSz → pcC.toNat = entry + st →
      getSlotD hiC sLim = limV → getSlotD hiC sBase = baseV → getSlotD hiC sTarget = tgtV →
      getSlotD hiC sIdx < limV → limV.toNat - (getSlotD hiC sIdx).toNat = n →
      let res :=
        scanU32OrEqCore baseV tgtV limV mem hsz hfit (getSlotD hiC sIdx) (getSlotD hiC sAcc)
      ∃ pcEnd hiEnd, pcEnd.toNat = entry + (st + 5) ∧ LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧
        hiEnd.size = hiSz ∧ getSlotD hiEnd sIdx = res.1 ∧ getSlotD hiEnd sAcc = res.2 ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 →
          getSlotD hiEnd s = getSlotD hiC s) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ hltC hdiff; exact absurd hltC (sc_not_lt_of_sub0 hdiff)
  | succ m ih =>
    intro pcC hiC hszC hpcC hLimC hBaseC hTgtC hltC hdiff
    have hnwC := scanIdxNoWrap_of_lt (fun h => hLimC.symm ▸ hlim32 h) (hLimC.symm ▸ hltC)
    have hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
        mem.size := by rw [hBaseC]; exact scanRange4_addr_ok hfit hsz hltC
    obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIdxN, hAccN, hLimN, hBaseN, hTgtN, hPresN⟩ :=
      hstep pcC hiC hszC hpcC hnwC hfitC
    have hinc := (stepScanIdx_eq_add1 hnwC).2
    have hldEq : ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize hfitC hsz =
        ld4 mem (scanU32Addr baseV (getSlotD hiC sIdx)).toUSize (scanRange4_addr_ok hfit hsz hltC)
          hsz := ld4_off_congr (by rw [hBaseC]) hfitC _
    rw [hldEq, hTgtC] at hAccN
    have hUnf : scanU32OrEqCore baseV tgtV limV mem hsz hfit (getSlotD hiC sIdx)
        (getSlotD hiC sAcc) =
        if ld4 mem (scanU32Addr baseV (getSlotD hiC sIdx)).toUSize
            (scanRange4_addr_ok hfit hsz hltC) hsz == tgtV
        then (limV, getSlotD hiC sAcc ||| 1)
        else scanU32OrEqCore baseV tgtV limV mem hsz hfit (getSlotD hiC sIdx + 1)
          (getSlotD hiC sAcc) := by
      conv => lhs; rw [scanU32OrEqCore_eq_unfold]; simp only [hltC, ↓reduceDIte]
    dsimp only; rw [hUnf]
    by_cases hhit : (ld4 mem (scanU32Addr baseV (getSlotD hiC sIdx)).toUSize
        (scanRange4_addr_ok hfit hsz hltC) hsz == tgtV) = true
    · simp only [hhit, ↓reduceIte] at hAccN ⊢
      cases m with
      | zero =>
        have heqLim := sc_u64_add1_eq_of_sub1 hinc hdiff
        have hnlt : ¬ (getSlotD hiC sIdx + 1 < getSlotD hiC sLim) := by
          rw [hLimC, heqLim]; exact UInt64.lt_irrefl _
        simp only [hnlt, ↓reduceIte] at hpcN
        exact ⟨pcN, hiN, hpcN, hst1, hszN.trans hszC, hIdxN.trans heqLim, hAccN, hPresN⟩
      | succ m' =>
        have hlt1 := sc_u64_add1_lt_of_sub_succ2 hinc hdiff
        have hlt1C : getSlotD hiC sIdx + 1 < getSlotD hiC sLim := hLimC.symm ▸ hlt1
        simp only [hlt1C, ↓reduceIte] at hpcN
        have hBit1 : ((getSlotD hiN sAcc &&& 1) != 0) = true := by
          rw [hAccN]; exact bne_iff_ne.mpr fun h0 => by
            have hlsb := congrArg (fun x : UInt64 => x.toBitVec.getLsbD 0) h0; simp at hlsb
        obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hAE, hPE⟩ :=
          scanU32OrEq_drain hstep hlim32 hfit (m' + 1) pcN hiN (hszN.trans hszC) hpcN
            (hLimN.trans hLimC) (hBaseN.trans hBaseC) (hTgtN.trans hTgtC) hBit1
            (hIdxN.symm ▸ hlt1) (by rw [hIdxN, hinc]; exact sc_sub_add1_eq2 hdiff)
        exact ⟨pcE, hiE, hpcE, hst1.trans hst2, hszE, hIE, hAE.trans hAccN,
          fun s hI hA h0 h1 => (hPE s hI hA h0 h1).trans (hPresN s hI hA h0 h1)⟩
    · have hhitF := Bool.eq_false_iff.mpr hhit
      simp only [hhitF, Bool.false_eq_true, ↓reduceIte] at hAccN ⊢
      cases m with
      | zero =>
        have heqLim := sc_u64_add1_eq_of_sub1 hinc hdiff
        have hnlt : ¬ (getSlotD hiC sIdx + 1 < getSlotD hiC sLim) := by
          rw [hLimC, heqLim]; exact UInt64.lt_irrefl _
        simp only [hnlt, ↓reduceIte] at hpcN
        have hDone : scanU32OrEqCore baseV tgtV limV mem hsz hfit (getSlotD hiC sIdx + 1)
            (getSlotD hiC sAcc) = (getSlotD hiC sIdx + 1, getSlotD hiC sAcc) := by
          conv => lhs; rw [scanU32OrEqCore_eq_unfold]
          simp only [show ¬ (getSlotD hiC sIdx + 1 < limV) from by
            rw [heqLim]; exact UInt64.lt_irrefl _, ↓reduceDIte]
        rw [hDone]; exact ⟨pcN, hiN, hpcN, hst1, hszN.trans hszC, hIdxN, hAccN, hPresN⟩
      | succ m' =>
        have hlt1 := sc_u64_add1_lt_of_sub_succ2 hinc hdiff
        have hlt1C : getSlotD hiC sIdx + 1 < getSlotD hiC sLim := hLimC.symm ▸ hlt1
        simp only [hlt1C, ↓reduceIte] at hpcN
        have hih := ih pcN hiN (hszN.trans hszC) hpcN (hLimN.trans hLimC) (hBaseN.trans hBaseC)
          (hTgtN.trans hTgtC) (hIdxN.symm ▸ hlt1) (by rw [hIdxN, hinc]; exact sc_sub_add1_eq2 hdiff)
        rw [hIdxN, hAccN] at hih; obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hAE, hPE⟩ := hih
        exact ⟨pcE, hiE, hpcE, hst1.trans hst2, hszE, hIE, hAE,
          fun s hI hA h0 h1 => (hPE s hI hA h0 h1).trans (hPresN s hI hA h0 h1)⟩
end
public theorem checkScanU32OrEqAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU32OrEqDesc}
    {pc : USize} {hi hi' mem : ByteArray} {bank : CallBank} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU32OrEqAt fn slice liveIn st = some desc)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execScanU32OrEqHi desc hi mem hhi = some (nextOff, hi')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  unfold checkScanU32OrEqAt at hchk; obtain ⟨hpreF, hchk⟩ := km_ite_none hchk
  have hst5 : st + 5 < slice.size := sc_pre_lt hpreF
  refine peel_orEq_hdr hchk fun t0 sBase sIdx t1 a1 b1 sh1 sAcc a2 b2 sIdx3d sIdx3s maskIdx sIdx4
      sLim backPc hs0 hs1 hs2 hs3 hs4 hchk => ?_
  dsimp only at hchk; unfold checkScanU32OrEqAt.match_1 at hchk
  refine peel_opt3_sp hchk fun idx32 sTarget sAccIn hidx32 hm1 hm2 hchk1 => ?_
  dsimp only at hchk1; obtain ⟨hcond0, hchkEq⟩ := km_ite_some hchk1
  refine ba5 hcond0 fun hP hR hB hD hDd => ba4 hR fun e1 e2 e3 e4 => ?_
  have e1 := beq_iff_eq.mp e1; have e2 := beq_iff_eq.mp e2
  have e3 := beq_iff_eq.mp e3; have e4 := beq_iff_eq.mp e4
  clear hcond0 hR; subst sAccIn sIdx3d sIdx3s sIdx4
  rw [← hchkEq] at hpc hexec; clear hchkEq; dsimp only at hpc
  refine ba2 hP fun hBackEq hExSz => ba3 hB fun hCLt ht0Lt ht1Lt =>
    ba6 hD fun hD1 _ hBA hTA ht0N ht1N =>
    ba7 hD1 fun hILim hIBase hITgt hIAcc _ _ hLimAcc =>
    ba2 hDd fun ht0Dead ht1Dead => ?_
  have hIdxLt := sc_all_lt hCLt sc_m0; have hLimLt := sc_all_lt hCLt sc_m1
  have hBaseLt := sc_all_lt hCLt sc_m2; have hTgtLt := sc_all_lt hCLt sc_m3
  have hAccLt := sc_all_lt hCLt sc_m4; have ht0Dead := sc_not_f ht0Dead
  have ht1Dead := sc_not_f ht1Dead; have hOkIdx := indOk hns hIdxLt
  have hOkLim := indOk hns hLimLt; have hOkBase := indOk hns hBaseLt
  have hOkTgt := indOk hns hTgtLt; have hOkAcc := indOk hns hAccLt
  have hstep : ScanU32OrEqStepFn P fn.entry.toNat st hi.size mem hsz
      sIdx sLim sBase sTarget sAcc t0 t1 idx32 :=
    fun pcC hiC hszC hpcC hnw hfitC =>
      scanU32OrEq_step1 hwf hcode hst5 (beq_iff_eq.mp hBackEq) hs0 hs1 hs2 hs3 hs4 hidx32 hm1 hm2
        ⟨hIdxLt, hLimLt, hBaseLt, hTgtLt, hAccLt, of_decide_eq_true ht0Lt, of_decide_eq_true ht1Lt⟩
        ⟨bne_iff_ne.mp hILim, bne_iff_ne.mp hIBase, bne_iff_ne.mp hITgt, bne_iff_ne.mp hIAcc,
          bne_iff_ne.mp hLimAcc, bne_iff_ne.mp hBA, bne_iff_ne.mp hTA,
          (sc_notIn ht0N sc_m0).symm, (sc_notIn ht0N sc_m1).symm, (sc_notIn ht0N sc_m2).symm,
          (sc_notIn ht0N sc_m3).symm, (sc_notIn ht0N sc_m4).symm,
          (sc_notIn ht1N sc_m0).symm, (sc_notIn ht1N sc_m1).symm, (sc_notIn ht1N sc_m2).symm,
          (sc_notIn ht1N sc_m3).symm, (sc_notIn ht1N sc_m4).symm⟩
        (pcC := pcC) (hiC := hiC) hsz (hszC.symm ▸ hhi) (hszC.symm ▸ hns) hpcC hnw hfitC
  rw [execScanU32OrEqHi_eq_scan] at hexec; dsimp only at hexec
  simp only [hOkIdx, hOkLim, hOkBase, hOkTgt, hOkAcc, ↓reduceDIte] at hexec
  cases hrun : scanU32OrEq idx32 (Frame.get hi sIdx hOkIdx hhi) (Frame.get hi sLim hOkLim hhi)
      (Frame.get hi sBase hOkBase hhi) (Frame.get hi sTarget hOkTgt hhi)
      (Frame.get hi sAcc hOkAcc hhi) mem with
  | none => rw [hrun] at hexec; cases hexec
  | some res =>
    obtain ⟨iFinal, accFinal⟩ := res
    rw [hrun] at hexec; simp only [Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    unfold scanU32OrEq at hrun; split at hrun; rotate_left; cases hrun; rename_i hBdsChk
    have hBdsParts : scanIdxNoWrapB idx32 (getSlotD hi sIdx) (getSlotD hi sLim) = true ∧
        scanAddr4OkU64 mem.size.toUInt64
          (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)) = true ∧
        scanRange4OkU64 mem.size.toUInt64 (getSlotD hi sIdx + 1) (getSlotD hi sLim)
          (getSlotD hi sBase) = true := by
      simpa [checkScanU32OrEqBounds, hsz, scanMemU64Size_eq_toUInt64 hsz,
        getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi, getSlotD_eq hOkBase hhi,
        Bool.and_eq_true, and_assoc] using hBdsChk
    have hnw0 := (scanIdxNoWrapB_iff ..).mp hBdsParts.1
    have hlim32 : idx32 = true → getSlotD hi sLim ≤ 0xffffffff := fun h32 => by
      unfold scanIdxNoWrap at hnw0; simp only [h32, ↓reduceIte] at hnw0; exact hnw0.2
    have hfit0 : (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize.toNat + 3 <
        mem.size := scanAddr4OkU64_lt hsz hBdsParts.2.1
    obtain ⟨pc1, hi1, hpc1, hst0, hsz1, hIdx1, hAcc1, hLim1, hBase1, hTgt1, hPres1⟩ :=
      hstep pc hi rfl hpc hnw0 hfit0
    have hfinish : ∀ (pcEnd : USize) (hiEnd : ByteArray),
        pcEnd.toNat = fn.entry.toNat + (st + 5) →
        LocalSteps P pc hi mem pcEnd hiEnd mem → hiEnd.size = hi.size →
        getSlotD hiEnd sIdx = iFinal → getSlotD hiEnd sAcc = accFinal →
        (∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 → getSlotD hiEnd s = getSlotD hi s) →
        ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + (st + 5) ∧
          PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
          FrameLiveAgree fn.numSlots (liveIn.getD (st + 5) #[]) hiEnd
            (frameSetSzHi hi.size hhi (frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx).1
              (frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx).2 sAcc accFinal hOkAcc).1 := by
      intro pcEnd hiEnd hpcE hstE hszE hIE hAE hPE
      let r1 := frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx
      let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 sAcc accFinal hOkAcc
      refine ⟨pcEnd, hiEnd, hpcE, hstE.toPackedStepRel hbank,
        sc_frameLiveAgree_of_getSlotD (beq_iff_eq.mp hExSz) (hszE.symm ▸ hns) (hszE.symm ▸ hhi)
          (r2.2.symm ▸ hns) (r2.2.symm ▸ hhi) fun s _ hlv => ?_⟩
      by_cases hA : s = sAcc
      · subst hA; rw [hAE]; dsimp only [r2, frameSetSzHi]; exact (getSlotD_set_same _ _).symm
      · dsimp only [r2, frameSetSzHi]; rw [getSlotD_set_ne _ _ hA]
        by_cases hI : s = sIdx
        · subst hI; rw [hIE]; exact (getSlotD_set_same hOkIdx hhi).symm
        · rw [getSlotD_set_ne hOkIdx hhi hI]
          exact hPE s hI hA (sc_slot_ne_dead1 hlv ht0Dead) (sc_slot_ne_dead1 hlv ht1Dead)
    have hfit0' : (scanU32Addr (Frame.get hi sBase hOkBase hhi)
        (Frame.get hi sIdx hOkIdx hhi)).toUSize.toNat + 3 < mem.size := by
      rw [← getSlotD_eq hOkBase hhi, ← getSlotD_eq hOkIdx hhi]; exact hfit0
    have hld0Eq : ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize
        hfit0 hsz = ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
          (Frame.get hi sIdx hOkIdx hhi)).toUSize hfit0' hsz :=
      ld4_off_congr (by rw [getSlotD_eq hOkBase hhi, getSlotD_eq hOkIdx hhi]) hfit0 hfit0'
    simp only [getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi, getSlotD_eq hOkBase hhi,
      getSlotD_eq hOkTgt hhi, getSlotD_eq hOkAcc hhi]
      at hpc1 hIdx1 hAcc1 hLim1 hBase1 hTgt1 hBdsParts
    by_cases hlt1 : Frame.get hi sIdx hOkIdx hhi + 1 < Frame.get hi sLim hOkLim hhi
    · simp only [hlt1, ↓reduceDIte] at hrun; simp only [hlt1, ↓reduceIte] at hpc1
      have hfitT : (getSlotD hi sBase).toNat + (getSlotD hi sLim).toNat * 4 ≤ mem.size := by
        rw [getSlotD_eq hOkBase hhi, getSlotD_eq hOkLim hhi]
        exact scanRange4OkU64_fit hsz hlt1 hBdsParts.2.2
      have hAcc1' : getSlotD hi1 sAcc =
          if ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
              (Frame.get hi sIdx hOkIdx hhi)).toUSize
              (scanAddr4OkU64_lt hsz hBdsParts.2.1) hsz == Frame.get hi sTarget hOkTgt hhi
          then Frame.get hi sAcc hOkAcc hhi ||| 1 else Frame.get hi sAcc hOkAcc hhi := by
        simpa [hld0Eq] using hAcc1
      rw [← hAcc1'] at hrun
      by_cases hbit : ((getSlotD hi1 sAcc &&& 1) != 0) = true
      · simp only [hbit, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hAE, hPE⟩ :=
          scanU32OrEq_drain hstep hlim32 hfitT _ pc1 hi1 hsz1 hpc1
            (hLim1.trans (getSlotD_eq hOkLim hhi).symm)
            (hBase1.trans (getSlotD_eq hOkBase hhi).symm)
            (hTgt1.trans (getSlotD_eq hOkTgt hhi).symm)
            hbit (by rw [hIdx1, getSlotD_eq hOkLim hhi]; exact hlt1) rfl
        exact hfinish pcE hiE hpcE (hst0.trans hst2) hszE
          (by rw [hIE, getSlotD_eq hOkLim hhi, hrun.1]) (hAE.trans hrun.2)
          (fun s hI hA h0 h1 => (hPE s hI hA h0 h1).trans (hPres1 s hI hA h0 h1))
      · simp only [Bool.eq_false_iff.mpr hbit, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hrun
        obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hAE, hPE⟩ :=
          scanU32OrEq_core hstep hlim32 hfitT _ pc1 hi1 hsz1 hpc1
            (hLim1.trans (getSlotD_eq hOkLim hhi).symm)
            (hBase1.trans (getSlotD_eq hOkBase hhi).symm)
            (hTgt1.trans (getSlotD_eq hOkTgt hhi).symm)
            (by rw [hIdx1, getSlotD_eq hOkLim hhi]; exact hlt1) rfl
        have hrun' : scanU32OrEqCore (getSlotD hi sBase) (getSlotD hi sTarget) (getSlotD hi sLim)
            mem hsz hfitT (getSlotD hi1 sIdx) (getSlotD hi1 sAcc) = (iFinal, accFinal) := by
          simpa [getSlotD_eq hOkBase hhi, getSlotD_eq hOkTgt hhi, getSlotD_eq hOkLim hhi,
            hIdx1] using hrun
        exact hfinish pcE hiE hpcE (hst0.trans hst2) hszE (hIE.trans (congrArg Prod.fst hrun'))
          (hAE.trans (congrArg Prod.snd hrun'))
          (fun s hI hA h0 h1 => (hPE s hI hA h0 h1).trans (hPres1 s hI hA h0 h1))
    · simp only [hlt1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
      simp only [hlt1, ↓reduceIte] at hpc1
      exact hfinish pc1 hi1 hpc1 hst0 hsz1 (hIdx1.trans hrun.1)
        (by simpa [hld0Eq] using hAcc1.trans (by simpa [hld0Eq] using hrun.2)) hPres1
private abbrev u32ShlEq1Cond (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) (sIdx sLim sBase sTarget t0 t1 : Slot) (sh : UInt8)
    (foundPc backPc : UInt32) : Bool :=
  let ns := fn.numSlots.toNat; let foundOff := foundPc.toNat - fn.entry.toNat
  let foundLive := liveIn.getD foundOff #[]; let exitLive := liveIn.getD (st + 1) #[]
  let core : List Slot := [sIdx, sLim, sBase, sTarget]
  (foundOff < slice.size && backPc.toNat == fn.entry.toNat + st &&
   foundLive.size == ns && exitLive.size == ns && sh.toNat < 64) &&
  (core.all (·.toNat < ns) && t0.toNat < ns && t1.toNat < ns) &&
  (sIdx != sLim && sIdx != sBase && sIdx != sTarget && sLim != sBase && sLim != sTarget &&
   sBase != sTarget && scanSlotNotIn t0 core && scanSlotNotIn t1 core) &&
  (!(foundLive.getD t0.toNat false) && !(exitLive.getD t0.toNat false) &&
   !(foundLive.getD t1.toNat false) && !(exitLive.getD t1.toNat false))
private abbrev u32ShlEq2Cond (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) (sIdx sLim sBase sTarget t0 : Slot) (foundPc backPc : UInt32) : Bool :=
  let ns := fn.numSlots.toNat; let foundOff := foundPc.toNat - fn.entry.toNat
  let foundLive := liveIn.getD foundOff #[]; let exitLive := liveIn.getD (st + 4) #[]
  let core : List Slot := [sIdx, sLim, sBase, sTarget]
  (foundOff < slice.size && backPc.toNat == fn.entry.toNat + st &&
   foundLive.size == ns && exitLive.size == ns) &&
  (core.all (·.toNat < ns) && t0.toNat < ns) &&
  (sIdx != sLim && sIdx != sBase && sIdx != sTarget && sLim != sBase && sLim != sTarget &&
   sBase != sTarget && scanSlotNotIn t0 core) &&
  (!(foundLive.getD t0.toNat false) && !(exitLive.getD t0.toNat false))
private abbrev ScanU32Shl1StepFn (P : Prog) (entry st hiSz : Nat) (mem : ByteArray)
    (hsz : mem.size < USize.size) (sIdx sLim sBase sTarget t0 t1 : Slot)
    (sh : UInt8) (maskSh limV baseV tgtV : UInt64) (foundOff : Nat)
    (hfit : baseV.toNat + limV.toNat * 4 ≤ mem.size) : Prop :=
  (∀ (pcC : USize) (hiC : ByteArray), hiC.size = hiSz → pcC.toNat = entry + st →
    getSlotD hiC sLim = limV → ¬ (getSlotD hiC sIdx < limV) →
    ∃ pcE, pcE.toNat = entry + (st + 1) ∧ LocalSteps P pcC hiC mem pcE hiC mem) ∧
  (∀ (pcC : USize) (hiC : ByteArray), hiC.size = hiSz → pcC.toNat = entry + st →
    getSlotD hiC sLim = limV → getSlotD hiC sBase = baseV → getSlotD hiC sTarget = tgtV →
    (hltC : getSlotD hiC sIdx < limV) →
    let vC := ld4 mem (scanU32Addr baseV (getSlotD hiC sIdx)).toUSize
      (scanRange4_addr_ok hfit hsz hltC) hsz
    if ((vC <<< sh.toUInt64) &&& maskSh) == tgtV then
      ∃ pcE hiE, pcE.toNat = entry + foundOff ∧ LocalSteps P pcC hiC mem pcE hiE mem ∧
        hiE.size = hiSz ∧ getSlotD hiE sIdx = getSlotD hiC sIdx ∧
        (∀ s : Slot, s ≠ t0 → s ≠ t1 → getSlotD hiE s = getSlotD hiC s)
    else
      ∃ pcN hiN, pcN.toNat = entry + st ∧ LocalSteps P pcC hiC mem pcN hiN mem ∧
        hiN.size = hiSz ∧ getSlotD hiN sIdx = getSlotD hiC sIdx + 1 ∧ getSlotD hiN sLim = limV ∧
        getSlotD hiN sBase = baseV ∧ getSlotD hiN sTarget = tgtV ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ t0 → s ≠ t1 → getSlotD hiN s = getSlotD hiC s))
private theorem scanU32ShlEqForm1_loop {P : Prog} {entry st hiSz foundOff : Nat} {mem : ByteArray}
    {hsz : mem.size < USize.size} {sIdx sLim sBase sTarget t0 t1 : Slot}
    {sh : UInt8} {maskSh limV baseV tgtV : UInt64} {hfit : baseV.toNat + limV.toNat * 4 ≤ mem.size}
    (hstep : ScanU32Shl1StepFn P entry st hiSz mem hsz sIdx sLim sBase sTarget t0 t1 sh maskSh
      limV baseV tgtV foundOff hfit) :
    ∀ (n : Nat) (pcC : USize) (hiC : ByteArray), hiC.size = hiSz → pcC.toNat = entry + st →
      getSlotD hiC sLim = limV → getSlotD hiC sBase = baseV → getSlotD hiC sTarget = tgtV →
      limV.toNat - (getSlotD hiC sIdx).toNat = n →
      let res := scanU32ShlEqCore baseV tgtV maskSh limV sh mem hsz hfit (getSlotD hiC sIdx)
      ∃ pcEnd hiEnd, pcEnd.toNat = entry + (if res.1 then foundOff else st + 1) ∧
        LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hiSz ∧
        getSlotD hiEnd sIdx = res.2 ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ t0 → s ≠ t1 → getSlotD hiEnd s = getSlotD hiC s) := by
  intro n; induction n with
  | zero =>
    intro pcC hiC hszC hpcC hLimC _ _ hdiff
    have hnlt := sc_not_lt_of_sub0 hdiff
    have hDone : scanU32ShlEqCore baseV tgtV maskSh limV sh mem hsz hfit (getSlotD hiC sIdx) =
        (false, getSlotD hiC sIdx) := by
      conv => lhs; rw [scanU32ShlEqCore_eq_unfold]; simp only [hnlt, ↓reduceDIte]
    dsimp only; rw [hDone]; obtain ⟨pcE, hpcE, hstE⟩ := hstep.1 pcC hiC hszC hpcC hLimC hnlt
    exact ⟨pcE, hiC, hpcE, hstE, hszC, rfl, fun _ _ _ _ => rfl⟩
  | succ m ih =>
    intro pcC hiC hszC hpcC hLimC hBaseC hTgtC hdiff
    have hltC := sc_u64_lt_of_sub_succ hdiff
    have hUnf : scanU32ShlEqCore baseV tgtV maskSh limV sh mem hsz hfit (getSlotD hiC sIdx) =
        let vC := ld4 mem (scanU32Addr baseV (getSlotD hiC sIdx)).toUSize
          (scanRange4_addr_ok hfit hsz hltC) hsz
        if ((vC <<< sh.toUInt64) &&& maskSh) == tgtV then (true, getSlotD hiC sIdx)
        else scanU32ShlEqCore baseV tgtV maskSh limV sh mem hsz hfit (getSlotD hiC sIdx + 1) := by
      conv => lhs; rw [scanU32ShlEqCore_eq_unfold]; simp only [hltC, ↓reduceDIte]
    have hs := hstep.2 pcC hiC hszC hpcC hLimC hBaseC hTgtC hltC
    dsimp only at hs ⊢; rw [hUnf]; dsimp only
    by_cases hhit : (((ld4 mem (scanU32Addr baseV (getSlotD hiC sIdx)).toUSize
        (scanRange4_addr_ok hfit hsz hltC) hsz <<< sh.toUInt64) &&& maskSh) == tgtV) = true
    · simp only [hhit, ↓reduceIte] at hs ⊢; obtain ⟨pcE, hiE, hpcE, hstE, hszE, hIE, hPE⟩ := hs
      exact ⟨pcE, hiE, hpcE, hstE, hszE, hIE, fun s _ h0 h1 => hPE s h0 h1⟩
    · simp only [Bool.eq_false_iff.mpr hhit, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      obtain ⟨pcN, hiN, hpcN, hstN, hszN, hIdxN, hLimN, hBaseN, hTgtN, hPresN⟩ := hs
      have hih := ih pcN hiN hszN hpcN hLimN hBaseN hTgtN
        (by rw [hIdxN, sc_u64_add1_toNat hltC]; exact sc_sub_add1_eq hdiff)
      rw [hIdxN] at hih; obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hIE, hPE⟩ := hih
      exact ⟨pcE, hiE, hpcE, hstN.trans hstRest, hszE, hIE,
        fun s hI h0 h1 => (hPE s hI h0 h1).trans (hPresN s hI h0 h1)⟩
private theorem checkScanU32ShlEqForm1_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU32ShlEqDesc}
    {pc : USize} {hi hi' mem : ByteArray} {bank : CallBank} {nextOff : Nat}
    {sIdx sLim sBase sTarget t0 t1 a2 b2 : Slot} {sh : UInt8}
    {maskSh maskIdx : UInt64} {bodyPc foundPc backPc : UInt32} {idx32 : Bool}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff) (hst1 : st + 1 < slice.size)
    (hBodyLe : fn.entry.toNat ≤ bodyPc.toNat)
    (hBt4 : bodyPc.toNat - fn.entry.toNat + 4 < slice.size)
    (hFndLe : fn.entry.toNat ≤ foundPc.toNat) (hsHdr : slice[st]? = some (.jult sIdx sLim bodyPc))
    (hb0 : slice[bodyPc.toNat - fn.entry.toNat]? = some (.ld4x t0 sBase sIdx 0 0xffffffff))
    (hb1 : slice[bodyPc.toNat - fn.entry.toNat + 1]? = some (.shlI t1 t0 sh maskSh))
    (hb2 : slice[bodyPc.toNat - fn.entry.toNat + 2]? = some (.jeq a2 b2 foundPc))
    (hb3 : slice[bodyPc.toNat - fn.entry.toNat + 3]? = some (.addI sIdx sIdx 1 maskIdx))
    (hb4 : slice[bodyPc.toNat - fn.entry.toNat + 4]? = some (.jmp backPc))
    (hidx32' : (if maskIdx == 0xffffffff then some true
      else if maskIdx == 0xffffffffffffffff then some false else none) = some idx32)
    (hm2 : matchCommArg? a2 b2 t1 = some sTarget)
    (hcond : u32ShlEq1Cond fn slice liveIn st sIdx sLim sBase sTarget t0 t1 sh foundPc backPc =
      true)
    (hdEq : desc = { sIdx, sLim, sBase, sTarget, sh, maskSh, idx32, isRotated := false,
                     headerOff := st, foundOff := foundPc.toNat - fn.entry.toNat,
                     exitOff := st + 1 })
    (hexec : execScanU32ShlEqHi desc hi mem hhi = some (nextOff, hi')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  subst hdEq; dsimp only at hpc; unfold u32ShlEq1Cond at hcond
  refine ba4 hcond fun hP hB hD hDd => ba5 hP fun _ hBackEq hFndSz hExSz hShLt =>
    ba3 hB fun hCLt ht0Lt ht1Lt => ba8 hD fun hILim hIBase hITgt _ _ _ ht0N ht1N =>
    ba4 hDd fun ht0Fnd ht0Ex ht1Fnd ht1Ex => ?_
  have hExSz := beq_iff_eq.mp hExSz; have hShLt := of_decide_eq_true hShLt
  have hIdxLt := sc_all_lt hCLt sc_m0; have hLimLt := sc_all_lt hCLt sc_m1
  have hBaseLt := sc_all_lt hCLt sc_m2; have hTgtLt := sc_all_lt hCLt sc_m3
  have ht0Lt := of_decide_eq_true ht0Lt; have ht1Lt := of_decide_eq_true ht1Lt
  have hOkIdx := indOk hns hIdxLt; have hOkLim := indOk hns hLimLt
  have hOkBase := indOk hns hBaseLt; have hOkTgt := indOk hns hTgtLt
  unfold execScanU32ShlEqHi execScanU32ShlEqStep at hexec
  have hnotAnd : ((sh &&& 0x80) != 0) = false :=
    sk_isAndNz_false_of_lt64 (d := ⟨0, 0, 0, 0, sh, 0, false, false, 0, 0, 0, false⟩) hShLt
  have hnotNe : (sh == 0x40) = false :=
    sk_isNeSent_false_of_lt64 (d := ⟨0, 0, 0, 0, sh, 0, false, false, 0, 0, 0, false⟩) hShLt
  dsimp only [ScanU32ShlEqDesc.isAndNz, ScanU32ShlEqDesc.isNeSent] at hexec
  simp only [hOkIdx, hOkLim, hOkBase, hOkTgt, hnotAnd, hnotNe, Bool.false_eq_true, ↓reduceDIte,
    ↓reduceIte] at hexec
  cases hrun : scanU32ShlEq idx32 false sh maskSh (Frame.get hi sIdx hOkIdx hhi)
      (Frame.get hi sLim hOkLim hhi) (Frame.get hi sBase hOkBase hhi)
      (Frame.get hi sTarget hOkTgt hhi) mem with
  | none => rw [hrun] at hexec; cases hexec
  | some res =>
    obtain ⟨found, iFinal⟩ := res; rw [hrun] at hexec
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec; unfold scanU32ShlEq at hrun
    split at hrun; rotate_left; cases hrun; rename_i hBdsChk
    simp only [Bool.false_eq_true, ↓reduceDIte] at hrun
    by_cases hlt0 : Frame.get hi sIdx hOkIdx hhi < Frame.get hi sLim hOkLim hhi
    · simp only [hlt0, ↓reduceDIte, Option.some.injEq] at hrun
      have hBdsP : (idx32 = false ∨ Frame.get hi sLim hOkLim hhi ≤ 0xffffffff) ∧
          scanRange4OkU64 mem.size.toUInt64 (Frame.get hi sIdx hOkIdx hhi)
            (Frame.get hi sLim hOkLim hhi) (Frame.get hi sBase hOkBase hhi) = true := by
        simpa [checkScanU32ShlEqBounds, hsz, scanMemU64Size_eq_toUInt64 hsz,
          decide_eq_true hlt0, Bool.and_eq_true] using hBdsChk
      have hlim32 : idx32 = true → getSlotD hi sLim ≤ 0xffffffff := fun h32 => by
        rw [getSlotD_eq hOkLim hhi]; rcases hBdsP.1 with h | h; · rw [h32] at h; cases h
        exact h
      have hfit : (getSlotD hi sBase).toNat + (getSlotD hi sLim).toNat * 4 ≤ mem.size := by
        rw [getSlotD_eq hOkBase hhi, getSlotD_eq hOkLim hhi]
        exact scanRange4OkU64_fit hsz hlt0 hBdsP.2
      have hstep1 : ScanU32Shl1StepFn P fn.entry.toNat st hi.size mem hsz
          sIdx sLim sBase sTarget t0 t1 sh maskSh (getSlotD hi sLim) (getSlotD hi sBase)
          (getSlotD hi sTarget) (foundPc.toNat - fn.entry.toNat) hfit := by
        refine ⟨fun pcC hiC hszC hpcC hLimC hnlt => ?_,
          fun pcC hiC hszC hpcC hLimC hBaseC hTgtC hltC => ?_⟩
        · obtain ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
          obtain ⟨stJ, hpc1⟩ := sc_step_jult hwf hcode hsHdr hpcC hst1 hsz hhiC
            (slotOk_of_lt hnsC hIdxLt) (slotOk_of_lt hnsC hLimLt)
          rw [hLimC] at stJ; simp only [hnlt, ↓reduceIte] at stJ
          exact ⟨pcC + 1, hpc1, stJ⟩
        · obtain ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
          obtain ⟨stJ, _⟩ := sc_step_jult hwf hcode hsHdr hpcC hst1 hsz hhiC
            (slotOk_of_lt hnsC hIdxLt) (slotOk_of_lt hnsC hLimLt)
          rw [hLimC] at stJ; simp only [hltC, ↓reduceIte] at stJ
          have hpcB0 : bodyPc.toUSize.toNat = fn.entry.toNat + (bodyPc.toNat - fn.entry.toNat) :=
            sc_u32_add_sub hBodyLe
          have hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
              mem.size := by rw [hBaseC]; exact scanRange4_addr_ok hfit hsz hltC
          have ok0 := slotOk_of_lt hnsC ht0Lt
          obtain ⟨stb0, hpcB1⟩ := sc_step_ld4x hwf hcode hb0 hpcB0 (sc_lt_add hBt4) hsz hhiC
            ok0 (slotOk_of_lt hnsC hBaseLt) (slotOk_of_lt hnsC hIdxLt) hfitC
          let vC := ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
            (scanRange4_addr_ok hfit hsz hltC) hsz
          rw [ld4_off_congr (by rw [hBaseC]) hfitC (scanRange4_addr_ok hfit hsz hltC)] at stb0
          obtain ⟨hi1, stb0, hsz1, hhi1, hns1, hg1s, hg1n⟩ :=
            sc_set_step (v := vC) hszC hhi hns ok0 stb0
          have ok1_1 := slotOk_of_lt hns1 ht1Lt; let wC := (vC <<< sh.toUInt64) &&& maskSh
          obtain ⟨stb1, hpcB2⟩ := sc_step_shlI hwf hcode hb1 hpcB1 (sc_lt_add1 hBt4) hsz hhi1
            ok1_1 (slotOk_of_lt hns1 ht0Lt)
          rw [hg1s] at stb1
          obtain ⟨hi2, stb1, hsz2, hhi2, hns2, hg2s, hg2n⟩ :=
            sc_set_step (v := wC) hsz1 hhi hns ok1_1 stb1
          have ok1_2 := slotOk_of_lt hns2 ht1Lt; have okTgt_2 := slotOk_of_lt hns2 hTgtLt
          have okA2 : Frame.SlotOk hi2 a2 := by
            rcases matchCommArg?_spec hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          have okB2 : Frame.SlotOk hi2 b2 := by
            rcases matchCommArg?_spec hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          obtain ⟨stb2, hpcB3⟩ :=
            sc_step_jeq hwf hcode hb2 hpcB2 (sc_lt_add1 hBt4) hsz hhi2 okA2 okB2
          have hpres2 : ∀ s : Slot, s ≠ t0 → s ≠ t1 → getSlotD hi2 s = getSlotD hiC s :=
            fun s h0 h1 => (hg2n s h1).trans (hg1n s h0)
          have hjeqV : (getSlotD hi2 a2 == getSlotD hi2 b2) = (wC == getSlotD hi sTarget) := by
            have hTgt2 := (hpres2 sTarget (sc_notIn ht0N sc_m3) (sc_notIn ht1N sc_m3)).trans hTgtC
            rcases matchCommArg?_spec hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · rw [hg2s, hTgt2]
            · rw [hTgt2, hg2s, u64_beq_comm]
          rw [hjeqV] at stb2; dsimp only
          by_cases hhit : (wC == getSlotD hi sTarget) = true
          · have hhit' : (((ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                (scanRange4_addr_ok hfit hsz hltC) hsz <<< sh.toUInt64) &&& maskSh) ==
                getSlotD hi sTarget) = true := hhit
            simp only [hhit, ↓reduceIte] at stb2; simp only [hhit', ↓reduceIte]
            exact ⟨foundPc.toUSize, hi2, sc_u32_add_sub hFndLe,
              ((stJ.trans stb0).trans stb1).trans stb2, hsz2,
              hpres2 sIdx (sc_notIn ht0N sc_m0) (sc_notIn ht1N sc_m0), hpres2⟩
          · have hhitF := Bool.eq_false_iff.mpr hhit
            have hhitF' : (((ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                (scanRange4_addr_ok hfit hsz hltC) hsz <<< sh.toUInt64) &&& maskSh) ==
                getSlotD hi sTarget) = false := hhitF
            simp only [hhitF, Bool.false_eq_true, ↓reduceIte] at stb2
            simp only [hhitF', Bool.false_eq_true, ↓reduceIte]
            have okIdx_2 := slotOk_of_lt hns2 hIdxLt
            have hnwC := scanIdxNoWrap_of_lt hlim32 hltC
            obtain ⟨stb3, hpcB4⟩ := sc_step_addI1 hwf hcode hb3 hpcB3 (sc_lt_add1 hBt4) hsz hhi2
              okIdx_2 okIdx_2
            rw [hpres2 sIdx (sc_notIn ht0N sc_m0) (sc_notIn ht1N sc_m0), sc_mask_step hidx32',
              (stepScanIdx_eq_add1 hnwC).1] at stb3
            obtain ⟨hi3, stb3, hsz3, hhi3, _, hg3s, hg3n⟩ :=
              sc_set_step (v := getSlotD hiC sIdx + 1) hsz2 hhi hns okIdx_2 stb3
            have stb4 := sc_step_jmp hcode hb4 hpcB4 hsz hhi3
            have hpres3 : ∀ s : Slot, s ≠ sIdx → s ≠ t0 → s ≠ t1 →
                getSlotD hi3 s = getSlotD hiC s :=
              fun s hI h0 h1 => (hg3n s hI).trans (hpres2 s h0 h1)
            exact ⟨backPc.toUSize, hi3, (UInt32.toNat_toUSize backPc).trans (beq_iff_eq.mp hBackEq),
              ((((stJ.trans stb0).trans stb1).trans stb2).trans stb3).trans stb4, hsz3, hg3s,
              (hpres3 sLim (bne_iff_ne.mp hILim).symm (sc_notIn ht0N sc_m1)
                (sc_notIn ht1N sc_m1)).trans hLimC,
              (hpres3 sBase (bne_iff_ne.mp hIBase).symm (sc_notIn ht0N sc_m2)
                (sc_notIn ht1N sc_m2)).trans hBaseC,
              (hpres3 sTarget (bne_iff_ne.mp hITgt).symm (sc_notIn ht0N sc_m3)
                (sc_notIn ht1N sc_m3)).trans hTgtC, hpres3⟩
      have hmain := scanU32ShlEqForm1_loop hstep1 _ pc hi rfl hpc rfl rfl rfl rfl
      have hresEq : scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) maskSh
          (getSlotD hi sLim) sh mem hsz hfit (getSlotD hi sIdx) = (found, iFinal) := by
        simpa [getSlotD_eq hOkBase hhi, getSlotD_eq hOkTgt hhi, getSlotD_eq hOkLim hhi,
          getSlotD_eq hOkIdx hhi] using hrun
      rw [hresEq] at hmain; obtain ⟨pcEnd, hiEnd, hpcE, hstE, hszE, hIE, hPE⟩ := hmain
      let hiOut := Frame.set hi sIdx iFinal hOkIdx hhi
      have hszOut : hiOut.size = hi.size := Frame.set_size ..
      refine ⟨pcEnd, hiEnd, hpcE, hstE.toPackedStepRel hbank,
        sc_frameLiveAgree_of_getSlotD (by cases found; exact hExSz; exact beq_iff_eq.mp hFndSz)
          (hszE.symm ▸ hns) (hszE.symm ▸ hhi) (hszOut.symm ▸ hns) (hszOut.symm ▸ hhi)
          fun s _ hlv => ?_⟩
      by_cases hI : s = sIdx
      · subst hI; rw [hIE, getSlotD_set_same hOkIdx hhi]
      · rw [getSlotD_set_ne hOkIdx hhi hI]
        exact hPE s hI (sc_slot_ne_dead2 hlv (sc_not_f ht0Fnd) (sc_not_f ht0Ex))
          (sc_slot_ne_dead2 hlv (sc_not_f ht1Fnd) (sc_not_f ht1Ex))
    · simp only [hlt0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨stJ, hpc1⟩ := sc_step_jult hwf hcode hsHdr hpc hst1 hsz hhi hOkIdx hOkLim
      rw [getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi] at stJ
      simp only [hlt0, ↓reduceIte] at stJ
      let hiOut := Frame.set hi sIdx (Frame.get hi sIdx hOkIdx hhi) hOkIdx hhi
      have hszOut : hiOut.size = hi.size := Frame.set_size ..
      refine ⟨pc + 1, hi, hpc1, stJ.toPackedStepRel hbank,
        sc_frameLiveAgree_of_getSlotD hExSz hns hhi
          (hszOut.symm ▸ hns) (hszOut.symm ▸ hhi) fun s _ _ => ?_⟩
      by_cases hI : s = sIdx
      · subst hI; rw [getSlotD_set_same hOkIdx hhi, getSlotD_eq hOkIdx hhi]
      · rw [getSlotD_set_ne hOkIdx hhi hI]
private theorem checkScanU32ShlEqForm2_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU32ShlEqDesc}
    {pc : USize} {hi hi' mem : ByteArray} {bank : CallBank} {nextOff : Nat}
    {t0 sBase sIdx aB bB sLim sTarget : Slot} {maskIdx : UInt64}
    {foundPc backPc : UInt32} {idx32 postInc : Bool} (hwf : Prog.wf P = true)
    (hcode : IndCode P fn slice) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff) (hst4 : st + 4 < slice.size)
    (hFndLe : fn.entry.toNat ≤ foundPc.toNat)
    (hs0 : slice[st]? = some (.ld4x t0 sBase sIdx 0 0xffffffff))
    (hmid : (postInc = false ∧ slice[st + 1]? = some (.jeq aB bB foundPc) ∧
             slice[st + 2]? = some (.addI sIdx sIdx 1 maskIdx)) ∨
            (postInc = true ∧ slice[st + 1]? = some (.addI sIdx sIdx 1 maskIdx) ∧
             slice[st + 2]? = some (.jeq aB bB foundPc)))
    (hs3 : slice[st + 3]? = some (.jult sIdx sLim backPc))
    (hidx32' : (if maskIdx == 0xffffffff then some true
      else if maskIdx == 0xffffffffffffffff then some false else none) = some idx32)
    (hm : matchCommArg? aB bB t0 = some sTarget)
    (hcond : u32ShlEq2Cond fn slice liveIn st sIdx sLim sBase sTarget t0 foundPc backPc = true)
    (hdEq : desc = { sIdx, sLim, sBase, sTarget, sh := 0, maskSh := 0xffffffff, idx32,
                     isRotated := true, headerOff := st, foundOff := foundPc.toNat - fn.entry.toNat,
                     exitOff := st + 4, postInc })
    (hexec : execScanU32ShlEqHi desc hi mem hhi = some (nextOff, hi')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  subst hdEq; unfold u32ShlEq2Cond at hcond
  refine ba4 hcond fun hP hB hD hDd => ba4 hP fun _ hBackEq hFndSz hExSz =>
    ba2 hB fun hCLt ht0Lt => ba7 hD fun hILim hIBase hITgt _ _ _ ht0N =>
    ba2 hDd fun ht0Fnd ht0Ex => ?_
  have hBackEq := beq_iff_eq.mp hBackEq; have hFndSz := beq_iff_eq.mp hFndSz
  have hExSz := beq_iff_eq.mp hExSz
  have hIdxLt := sc_all_lt hCLt sc_m0; have hLimLt := sc_all_lt hCLt sc_m1
  have hBaseLt := sc_all_lt hCLt sc_m2; have hTgtLt := sc_all_lt hCLt sc_m3
  have ht0Lt := of_decide_eq_true ht0Lt
  have hILim := bne_iff_ne.mp hILim; have hIBase := bne_iff_ne.mp hIBase
  have hITgt := bne_iff_ne.mp hITgt
  have ht0I := sc_notIn ht0N sc_m0; have ht0Lim := sc_notIn ht0N sc_m1
  have ht0Base := sc_notIn ht0N sc_m2; have ht0Tgt := sc_notIn ht0N sc_m3
  have ht0Fnd := sc_not_f ht0Fnd; have ht0Ex := sc_not_f ht0Ex
  have hjultTail : ∀ (pcC : USize) (hiC hi2 : ByteArray), hiC.size = hi.size → hi2.size = hi.size →
      (pcC + 1 + 1 + 1).toNat = fn.entry.toNat + (st + 3) →
      LocalSteps P pcC hiC mem (pcC + 1 + 1 + 1) hi2 mem →
      getSlotD hi2 sIdx = getSlotD hiC sIdx + 1 →
      (∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hi2 s = getSlotD hiC s) →
      ∃ pcN hiN, pcN.toNat = fn.entry.toNat +
          (if getSlotD hiC sIdx + 1 < getSlotD hiC sLim then st else st + 4) ∧
        LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hi.size ∧
        getSlotD hiN sIdx = getSlotD hiC sIdx + 1 ∧ getSlotD hiN sLim = getSlotD hiC sLim ∧
        getSlotD hiN sBase = getSlotD hiC sBase ∧ getSlotD hiN sTarget = getSlotD hiC sTarget ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hiN s = getSlotD hiC s) := by
    intro pcC hiC hi2 _ hsz2 hpc3 hst12 h2Idx hpres2
    obtain ⟨hhi2, hns2⟩ := indMeta hsz2 hhi hns
    obtain ⟨st3, hpc4⟩ := sc_step_jult hwf hcode hs3 hpc3 hst4 hsz hhi2
      (slotOk_of_lt hns2 hIdxLt) (slotOk_of_lt hns2 hLimLt)
    have h2Lim := hpres2 sLim hILim.symm ht0Lim; rw [h2Idx, h2Lim] at st3
    refine ⟨if getSlotD hiC sIdx + 1 < getSlotD hiC sLim then backPc.toUSize
        else pcC + 1 + 1 + 1 + 1, hi2,
      by by_cases hlt : getSlotD hiC sIdx + 1 < getSlotD hiC sLim <;>
        simp [hlt, UInt32.toNat_toUSize, hBackEq, hpc4],
      hst12.trans st3, hsz2, h2Idx, h2Lim, hpres2 sBase hIBase.symm ht0Base,
      hpres2 sTarget hITgt.symm ht0Tgt, hpres2⟩
  rcases hmid with ⟨rfl, hs1, hs2⟩ | ⟨rfl, hs1, hs2⟩
  · refine checkScanU32EqRot_loop (postInc := false) hsz hhi hns hbank hpc hFndSz hExSz
      hIdxLt hLimLt hBaseLt hTgtLt ht0Fnd ht0Ex (fun pcC hiC hszC hpcC hnw hfitC => ?_) hexec
    obtain ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
    let iC := getSlotD hiC sIdx; let ok0 := slotOk_of_lt hnsC ht0Lt
    let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
    obtain ⟨st0, hpc1⟩ := sc_step_ld4x hwf hcode hs0 hpcC (sc_lt_add hst4) hsz hhiC
      ok0 (slotOk_of_lt hnsC hBaseLt) (slotOk_of_lt hnsC hIdxLt) hfitC
    obtain ⟨hi1, st0, hsz1, hhi1, hns1, hg1s, hg1n⟩ := sc_set_step (v := vC) hszC hhi hns ok0 st0
    have okA1 : Frame.SlotOk hi1 aB := by
      have := slotOk_of_lt hns1 ht0Lt; have := slotOk_of_lt hns1 hTgtLt
      rcases matchCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
    have okB1 : Frame.SlotOk hi1 bB := by
      have := slotOk_of_lt hns1 ht0Lt; have := slotOk_of_lt hns1 hTgtLt
      rcases matchCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
    obtain ⟨st1, hpc2⟩ := sc_step_jeq hwf hcode hs1 hpc1 (sc_lt_add1 hst4) hsz hhi1 okA1 okB1
    have hjeqV : (getSlotD hi1 aB == getSlotD hi1 bB) = (vC == getSlotD hiC sTarget) := by
      rcases matchCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rw [hg1s, hg1n _ ht0Tgt]
      · rw [hg1n _ ht0Tgt, hg1s, u64_beq_comm]
    rw [hjeqV] at st1; constructor
    · intro hhit; rw [hhit] at st1; simp only [↓reduceIte] at st1
      exact ⟨foundPc.toUSize, hi1, sc_u32_add_sub hFndLe, st0.trans st1, hsz1,
        by simp only [Bool.false_eq_true, ↓reduceIte]; exact hg1n sIdx ht0I,
        fun s _ h0 => hg1n s h0⟩
    · intro hhitF; rw [hhitF] at st1; simp only [Bool.false_eq_true, ↓reduceIte] at st1
      have okIdx_1 := slotOk_of_lt hns1 hIdxLt
      obtain ⟨st2, hpc3⟩ :=
        sc_step_addI1 hwf hcode hs2 hpc2 (sc_lt_add1 hst4) hsz hhi1 okIdx_1 okIdx_1
      rw [hg1n sIdx ht0I, sc_mask_step hidx32', (stepScanIdx_eq_add1 hnw).1] at st2
      obtain ⟨hi2, st2, hsz2, _, _, hg2s, hg2n⟩ :=
        sc_set_step (v := iC + 1) hsz1 hhi hns okIdx_1 st2
      exact hjultTail pcC hiC hi2 hszC hsz2 hpc3 ((st0.trans st1).trans st2) hg2s
        fun s hI h0 => (hg2n s hI).trans (hg1n s h0)
  · refine checkScanU32EqRot_loop (postInc := true) hsz hhi hns hbank hpc hFndSz hExSz
      hIdxLt hLimLt hBaseLt hTgtLt ht0Fnd ht0Ex (fun pcC hiC hszC hpcC hnw hfitC => ?_) hexec
    obtain ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
    let iC := getSlotD hiC sIdx; let ok0 := slotOk_of_lt hnsC ht0Lt
    let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
    obtain ⟨st0, hpc1⟩ := sc_step_ld4x hwf hcode hs0 hpcC (sc_lt_add hst4) hsz hhiC
      ok0 (slotOk_of_lt hnsC hBaseLt) (slotOk_of_lt hnsC hIdxLt) hfitC
    obtain ⟨hi1, st0, hsz1, hhi1, hns1, hg1s, hg1n⟩ := sc_set_step (v := vC) hszC hhi hns ok0 st0
    have okIdx_1 := slotOk_of_lt hns1 hIdxLt
    obtain ⟨st1, hpc2⟩ :=
      sc_step_addI1 hwf hcode hs1 hpc1 (sc_lt_add1 hst4) hsz hhi1 okIdx_1 okIdx_1
    rw [hg1n sIdx ht0I, sc_mask_step hidx32', (stepScanIdx_eq_add1 hnw).1] at st1
    obtain ⟨hi2, st1, hsz2, hhi2, hns2, hg2s, hg2n⟩ :=
      sc_set_step (v := iC + 1) hsz1 hhi hns okIdx_1 st1
    have okA2 : Frame.SlotOk hi2 aB := by
      have := slotOk_of_lt hns2 ht0Lt; have := slotOk_of_lt hns2 hTgtLt
      rcases matchCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
    have okB2 : Frame.SlotOk hi2 bB := by
      have := slotOk_of_lt hns2 ht0Lt; have := slotOk_of_lt hns2 hTgtLt
      rcases matchCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
    obtain ⟨st2, hpc3⟩ := sc_step_jeq hwf hcode hs2 hpc2 (sc_lt_add1 hst4) hsz hhi2 okA2 okB2
    have hpres2 : ∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hi2 s = getSlotD hiC s :=
      fun s hI h0 => (hg2n s hI).trans (hg1n s h0)
    have hjeqV : (getSlotD hi2 aB == getSlotD hi2 bB) = (vC == getSlotD hiC sTarget) := by
      have h2t0 := (hg2n t0 ht0I.symm).trans hg1s; have h2Tgt := hpres2 sTarget hITgt.symm ht0Tgt
      rcases matchCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        simp [h2t0, h2Tgt, u64_beq_comm]
    rw [hjeqV] at st2; constructor
    · intro hhit; rw [hhit] at st2; simp only [↓reduceIte] at st2
      exact ⟨foundPc.toUSize, hi2, sc_u32_add_sub hFndLe, (st0.trans st1).trans st2, hsz2,
        by simp only [↓reduceIte]; exact hg2s, hpres2⟩
    · intro hhitF; rw [hhitF] at st2; simp only [Bool.false_eq_true, ↓reduceIte] at st2
      exact hjultTail pcC hiC hi2 hszC hsz2 hpc3 ((st0.trans st1).trans st2) hg2s hpres2
public theorem checkScanU32ShlEqAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU32ShlEqDesc}
    {pc : USize} {hi hi' mem : ByteArray} {bank : CallBank} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU32ShlEqAt fn slice liveIn st = some desc)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execScanU32ShlEqHi desc hi mem hhi = some (nextOff, hi')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  unfold checkScanU32ShlEqAt at hchk; obtain ⟨_, hchk0⟩ := km_ite_none hchk; clear hchk
  dsimp only at hchk0; unfold checkScanU32AndNzAt.match_14 at hchk0
  refine sc_opt_orElse hchk0 (fun hf1 => ?_) (fun _ hchk0 => ?_)
  · obtain ⟨hst1, hf1a⟩ := km_prop_ite hf1; clear hf1; unfold skU64Jult.match_1 at hf1a
    refine peel_sp_jult hf1a fun sIdx sLim bodyPc hsHdr hf1b => ?_
    obtain ⟨hBodyLe, hf1c⟩ := km_prop_ite hf1b; obtain ⟨hBt4, hf1d⟩ := km_prop_ite hf1c
    clear hf1b hf1c
    refine peel_shl1_body hf1d fun t0 sBase sIdx0 t1 t0' sh maskSh a2 b2 foundPc sIdx3d sIdx3s
        maskIdx backPc hb0 hb1 hb2 hb3 hb4 hf1d => ?_
    unfold checkScanU32ShlEqAt.match_1 at hf1d
    refine peel_opt2_sp hf1d fun idx32 sTarget hidx32' hm2 hf1e => ?_
    obtain ⟨hFndLe, hf1f⟩ := km_prop_ite hf1e; obtain ⟨hcond0, hEq⟩ := km_ite_some hf1f
    refine ba5 hcond0 fun hP hR hB hD hDd => ba4 hR fun e1 e2 e3 e4 => ?_
    have e1 := beq_iff_eq.mp e1; have e2 := beq_iff_eq.mp e2
    have e3 := beq_iff_eq.mp e3; have e4 := beq_iff_eq.mp e4
    clear hcond0 hR; subst sIdx0 t0' sIdx3d sIdx3s
    exact checkScanU32ShlEqForm1_sound hwf hcode hsz hhi hns hbank hpc hst1 hBodyLe hBt4 hFndLe
      hsHdr hb0 hb1 hb2 hb3 hb4 hidx32' hm2
      (Bool.and_eq_true .. |>.mpr ⟨Bool.and_eq_true .. |>.mpr
        ⟨Bool.and_eq_true .. |>.mpr ⟨hP, hB⟩, hD⟩, hDd⟩) hEq.symm hexec
  · refine sc_opt_orElse hchk0 (fun hf2 => ?_) (fun _ hchk0 => ?_)
    · obtain ⟨hst4, hf2a⟩ := km_prop_ite hf2; clear hf2
      have hmk4 : ∀ {a b c d : Bool}, a = true → b = true → c = true → d = true →
          (a && b && c && d) = true := fun ha hb hc hd =>
        Bool.and_eq_true .. |>.mpr ⟨Bool.and_eq_true .. |>.mpr
          ⟨Bool.and_eq_true .. |>.mpr ⟨ha, hb⟩, hc⟩, hd⟩
      refine peel_shl2_body hf2a
        (fun t0 sBase sIdx a1 b1 foundPc sIdx2d sIdx2s maskIdx sIdx3 sLim backPc
            hs0 hs1 hs2 hs3 hf2a => by
          unfold checkScanU32ShlEqAt.match_1 at hf2a
          refine peel_opt2_sp hf2a fun idx32 sTarget hidx32' hm1 hf2b => ?_
          obtain ⟨hFndLe, hf2c⟩ := km_prop_ite hf2b; obtain ⟨hcond0, hEq⟩ := km_ite_some hf2c
          refine ba5 hcond0 fun hP hR hB hD hDd => ba3 hR fun e1 e2 e3 => ?_
          have e1 := beq_iff_eq.mp e1; have e2 := beq_iff_eq.mp e2; have e3 := beq_iff_eq.mp e3
          clear hcond0 hR; subst sIdx2d sIdx2s sIdx3
          exact checkScanU32ShlEqForm2_sound hwf hcode hsz hhi hns hbank hpc hst4 hFndLe hs0
            (Or.inl ⟨rfl, hs1, hs2⟩) hs3 hidx32' hm1 (hmk4 hP hB hD hDd) hEq.symm hexec)
        (fun t0 sBase sIdx sIdx1d sIdx1s maskIdx a2 b2 foundPc sIdx3 sLim backPc
            hs0 hs1 hs2 hs3 hf2a => by
          unfold checkScanU32ShlEqAt.match_1 at hf2a
          refine peel_opt2_sp hf2a fun idx32 sTarget hidx32' hm2 hf2b => ?_
          obtain ⟨hFndLe, hf2c⟩ := km_prop_ite hf2b; obtain ⟨hcond0, hEq⟩ := km_ite_some hf2c
          refine ba5 hcond0 fun hP hR hB hD hDd => ba3 hR fun e1 e2 e3 => ?_
          have e1 := beq_iff_eq.mp e1; have e2 := beq_iff_eq.mp e2; have e3 := beq_iff_eq.mp e3
          clear hcond0 hR; subst sIdx1d sIdx1s sIdx3
          exact checkScanU32ShlEqForm2_sound hwf hcode hsz hhi hns hbank hpc hst4 hFndLe hs0
            (Or.inr ⟨rfl, hs1, hs2⟩) hs3 hidx32' hm2 (hmk4 hP hB hD hDd) hEq.symm hexec)
    · exact sc_opt_orElse hchk0
        (fun hf3 => checkScanU32AndNzAt_sound hwf hcode hsz hhi hns hbank hpc hf3 hexec)
        (fun _ hf4 => checkScanU32NeSentAt_sound hwf hcode hsz hhi hns hbank hpc hf4 hexec)
/-! ## 5. Mode C (`u32_u32_count`) Soundness -/
section
variable {P : Prog} {entry st hitOff hiSz : Nat} {mem : ByteArray} {hsz : mem.size < USize.size}
  {sIdx sLim sBase1 sOff1 sBound sBase2 sOff2 sAcc t0 t1 t2 t3 t4 t5 : Slot}
  {imm maskAcc limV b1V o1V bndV b2V o2V : UInt64}
private abbrev IndU32CountStepRes (P : Prog) (entry st exitOff hiSz : Nat) (mem : ByteArray)
    (pcC : USize) (hiC : ByteArray) (sIdx sLim sBase1 sOff1 sBound sBase2 sOff2 sAcc
      t0 t1 t2 t3 t4 t5 : Slot) (limV b1V o1V bndV b2V o2V accN : UInt64) : Prop :=
  ∃ pcN hiN, pcN.toNat = entry + (if getSlotD hiC sIdx + 1 < limV then st else exitOff) ∧
    LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hiSz ∧
    getSlotD hiN sIdx = getSlotD hiC sIdx + 1 ∧ getSlotD hiN sAcc = accN ∧
    getSlotD hiN sLim = limV ∧ getSlotD hiN sBase1 = b1V ∧ getSlotD hiN sOff1 = o1V ∧
    getSlotD hiN sBound = bndV ∧ getSlotD hiN sBase2 = b2V ∧ getSlotD hiN sOff2 = o2V ∧
    (∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 →
      s ≠ t4 → s ≠ t5 → getSlotD hiN s = getSlotD hiC s)
private abbrev IndU32CountStepFn (P : Prog) (entry st hitOff hiSz : Nat) (mem : ByteArray)
    (hsz : mem.size < USize.size) (sIdx sLim sBase1 sOff1 sBound sBase2 sOff2 sAcc
      t0 t1 t2 t3 t4 t5 : Slot) (imm maskAcc limV b1V o1V bndV b2V o2V : UInt64) : Prop :=
  ∀ (pcC : USize) (hiC : ByteArray), hiC.size = hiSz → pcC.toNat = entry + st →
    getSlotD hiC sLim = limV → getSlotD hiC sBase1 = b1V → getSlotD hiC sOff1 = o1V →
    getSlotD hiC sBound = bndV → getSlotD hiC sBase2 = b2V → getSlotD hiC sOff2 = o2V →
    (h1 : indAddr4Ok mem.size.toUInt64 (indU32Addr b1V (o1V + getSlotD hiC sIdx)) = true) →
    let c := ld4 mem (indU32Addr b1V (o1V + getSlotD hiC sIdx)).toUSize (indAddr4Ok_lt hsz h1) hsz
    if c < bndV then
      ∀ (h2 : indAddr4Ok mem.size.toUInt64 (indU32Addr b2V (o2V + c)) = true),
        let w := ld4 mem (indU32Addr b2V (o2V + c)).toUSize (indAddr4Ok_lt hsz h2) hsz
        IndU32CountStepRes P entry st (hitOff + 6) hiSz mem pcC hiC sIdx sLim sBase1 sOff1 sBound
          sBase2 sOff2 sAcc t0 t1 t2 t3 t4 t5 limV b1V o1V bndV b2V o2V
          (if w == imm then (getSlotD hiC sAcc + 1) &&& maskAcc else getSlotD hiC sAcc)
    else
      IndU32CountStepRes P entry st (st + 4) hiSz mem pcC hiC sIdx sLim sBase1 sOff1 sBound
        sBase2 sOff2 sAcc t0 t1 t2 t3 t4 t5 limV b1V o1V bndV b2V o2V (getSlotD hiC sAcc)
private theorem indU32U32Count_loop
    (hstep : IndU32CountStepFn P entry st hitOff hiSz mem hsz sIdx sLim sBase1 sOff1 sBound
      sBase2 sOff2 sAcc t0 t1 t2 t3 t4 t5 imm maskAcc limV b1V o1V bndV b2V o2V) :
    ∀ (n : Nat) (pcC : USize) (hiC : ByteArray), hiC.size = hiSz → pcC.toNat = entry + st →
      getSlotD hiC sLim = limV → getSlotD hiC sBase1 = b1V → getSlotD hiC sOff1 = o1V →
      getSlotD hiC sBound = bndV → getSlotD hiC sBase2 = b2V → getSlotD hiC sOff2 = o2V →
      limV.toNat - (getSlotD hiC sIdx).toNat ≤ n → ∀ (hitR : Bool) (iR accR : UInt64),
      indU32U32CountCore b1V o1V bndV b2V o2V imm maskAcc limV mem hsz
        (getSlotD hiC sIdx) (getSlotD hiC sAcc) = some (hitR, iR, accR) →
      ∃ pcEnd hiEnd, pcEnd.toNat = entry + (if hitR then hitOff + 6 else st + 4) ∧
        LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hiSz ∧
        getSlotD hiEnd sIdx = iR ∧ getSlotD hiEnd sAcc = accR ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 →
          s ≠ t4 → s ≠ t5 → getSlotD hiEnd s = getSlotD hiC s) := by
  intro n; refine Nat.strongRecOn n fun n ih => by
    intro pcC hiC hszC hpcC hLC hB1C hO1C hBndC hB2C hO2C hle hitR iR accR hrun
    conv at hrun => lhs; unfold indU32U32CountCore
    dsimp only at hrun; obtain ⟨h1, hrun⟩ := sc_dite_some hrun
    have hs := hstep pcC hiC hszC hpcC hLC hB1C hO1C hBndC hB2C hO2C h1; dsimp only at hs
    have hcont : ∀ (hitB : Bool) (acc1 : UInt64), getSlotD hiC sIdx < 0xffffffffffffffff →
        IndU32CountStepRes P entry st (if hitB then hitOff + 6 else st + 4) hiSz mem pcC hiC
          sIdx sLim sBase1 sOff1 sBound sBase2 sOff2 sAcc t0 t1 t2 t3 t4 t5
          limV b1V o1V bndV b2V o2V acc1 →
        (if hlt1 : getSlotD hiC sIdx + 1 < limV then
          indU32U32CountCore b1V o1V bndV b2V o2V imm maskAcc limV mem hsz
            (getSlotD hiC sIdx + 1) acc1
         else some (hitB, getSlotD hiC sIdx + 1, acc1)) = some (hitR, iR, accR) →
        ∃ pcEnd hiEnd, pcEnd.toNat = entry + (if hitR then hitOff + 6 else st + 4) ∧
          LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hiSz ∧
          getSlotD hiEnd sIdx = iR ∧ getSlotD hiEnd sAcc = accR ∧
          (∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 →
            s ≠ t4 → s ≠ t5 → getSlotD hiEnd s = getSlotD hiC s) := by
      intro hitB acc1 hnw hres hrun1
      obtain ⟨pcN, hiN, hpcN, hstN, hszN, hIdxN, hAccN, hLN, hB1N, hO1N, hBndN,
        hB2N, hO2N, hPresN⟩ := hres
      by_cases hlt1 : getSlotD hiC sIdx + 1 < limV
      · simp only [hlt1, ↓reduceDIte] at hrun1; simp only [hlt1, ↓reduceIte] at hpcN
        have hinc := sc_u64_add1_of_lt_max hnw
        obtain ⟨pcE, hiE, hpcE, hstR, hszE, hIE, hAE, hPE⟩ :=
          ih (limV.toNat - (getSlotD hiC sIdx + 1).toNat)
            (hinc.symm ▸ sc_sub_succ_lt_of_le (hinc ▸ hlt1) hle)
            pcN hiN hszN hpcN hLN hB1N hO1N hBndN hB2N hO2N
            (by rw [hIdxN]; exact Nat.le_refl _) hitR iR accR (by rwa [hIdxN, hAccN])
        exact ⟨pcE, hiE, hpcE, hstN.trans hstR, hszE, hIE, hAE, fun s hI hA h0 h1' h2' h3 h4 h5 =>
          (hPE s hI hA h0 h1' h2' h3 h4 h5).trans (hPresN s hI hA h0 h1' h2' h3 h4 h5)⟩
      · simp only [hlt1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun1
        simp only [hlt1, ↓reduceIte] at hpcN; obtain ⟨rfl, rfl, rfl⟩ := hrun1
        exact ⟨pcN, hiN, hpcN, hstN, hszN, hIdxN, hAccN, hPresN⟩
    by_cases hcLt : ld4 mem (indU32Addr b1V (o1V + getSlotD hiC sIdx)).toUSize
        (indAddr4Ok_lt hsz h1) hsz < bndV
    · simp only [hcLt, ↓reduceIte] at hs hrun
      obtain ⟨h2, hrun⟩ := sc_dite_some hrun; obtain ⟨hnw, hrun⟩ := sc_dite_some hrun
      exact hcont true _ hnw (hs h2) hrun
    · simp only [hcLt, ↓reduceIte] at hs hrun; obtain ⟨hnw, hrun⟩ := sc_dite_some hrun
      exact hcont false _ hnw hs hrun
end
public theorem checkIndU32U32CountAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32U32CountDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndU32U32CountAt fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndU32U32CountHi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  exact checkIndU32U32CountAt_spec hchk fun sIdx sLim sBase1 sOff1 sBound sBase2 sOff2 sAcc
      t0 t1 t2 t3 t4 t5 a0 b0 a2 b2 sh4 imm maskAcc hitPc backPc1 backPc2
      hst4 hHitLe hHit6 hBk1 hs0 hs1 hs2 hs3 hh0 hh1 hh2 hh3 hh4 hh5 hmO1 hmO2 hcond hdEq => by
    rw [hdEq] at hpc hexec; dsimp only at hpc; unfold indU32U32CountCond at hcond
    refine ba4 hcond fun hP hB hD hDd => ba3 hP fun hBk2 hSLvSz hHLvSz =>
      ba2 hB fun hCLt hTLt => ba7 hD fun hILim hIAcc hLimAcc hI5 hA5 ht54 hTDisj => ?_
    have hBk2 := beq_iff_eq.mp hBk2; have hSLvSz := beq_iff_eq.mp hSLvSz
    have hHLvSz := beq_iff_eq.mp hHLvSz; have hILim := bne_iff_ne.mp hILim
    have hIAcc := bne_iff_ne.mp hIAcc; have hLimAcc := bne_iff_ne.mp hLimAcc
    have hIdxLt := sc_all_lt hCLt sc_m0; have hLimLt := sc_all_lt hCLt sc_m1
    have hB1Lt := sc_all_lt hCLt sc_m2; have hO1Lt := sc_all_lt hCLt sc_m3
    have hBndLt := sc_all_lt hCLt sc_m4; have hB2Lt := sc_all_lt hCLt sc_m5
    have hO2Lt := sc_all_lt hCLt sc_m6; have hAccLt := sc_all_lt hCLt sc_m7
    have okIdx := indOk hns hIdxLt; have okLim := indOk hns hLimLt
    have okB1 := indOk hns hB1Lt; have okO1 := indOk hns hO1Lt
    have okBnd := indOk hns hBndLt; have okB2 := indOk hns hB2Lt
    have okO2 := indOk hns hO2Lt; have okAcc := indOk hns hAccLt
    unfold execIndU32U32CountHi at hexec; dsimp only at hexec
    simp only [hsz, okIdx, okLim, okB1, okO1, okBnd, okB2, okO2, okAcc, ↓reduceDIte] at hexec
    cases hcore : indU32U32CountCore (Frame.get hi sBase1 okB1 hhi) (Frame.get hi sOff1 okO1 hhi)
        (Frame.get hi sBound okBnd hhi) (Frame.get hi sBase2 okB2 hhi) (Frame.get hi sOff2 okO2 hhi)
        imm maskAcc (Frame.get hi sLim okLim hhi) mem hsz
        (Frame.get hi sIdx okIdx hhi) (Frame.get hi sAcc okAcc hhi) with
    | none => rw [hcore] at hexec; cases hexec
    | some res =>
      obtain ⟨lastHit, iF, accF⟩ := res; rw [hcore] at hexec
      simp only [KernelLinOut.ok.injEq] at hexec; obtain ⟨rfl, rfl, rfl⟩ := hexec
      have hstep : IndU32CountStepFn P fn.entry.toNat st (hitPc.toNat - fn.entry.toNat) hi.size mem
          hsz sIdx sLim sBase1 sOff1 sBound sBase2 sOff2 sAcc t0 t1 t2 t3 t4 t5 imm maskAcc
          (getSlotD hi sLim) (getSlotD hi sBase1) (getSlotD hi sOff1) (getSlotD hi sBound)
          (getSlotD hi sBase2) (getSlotD hi sOff2) := by
        intro pcC hiC hszC hpcC hLC hB1C hO1C hBndC hB2C hO2C h1
        obtain ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
        have ok0 := slotOk_of_lt hnsC (sc_all_lt hTLt sc_m0)
        have ⟨okA0, okB0⟩ := sc_comm_ok hmO1 (slotOk_of_lt hnsC hIdxLt) (slotOk_of_lt hnsC hO1Lt)
        obtain ⟨st0, hpc1⟩ :=
          ind_step_addM hwf hcode hs0 hpcC (sc_lt_add hst4) hsz hhiC ok0 okA0 okB0
        have hAdd0 : getSlotD hiC a0 + getSlotD hiC b0 = getSlotD hi sOff1 + getSlotD hiC sIdx := by
          rcases indCommArg?_spec hmO1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
            simp [hO1C, UInt64.add_comm]
        rw [hAdd0] at st0
        obtain ⟨hi1, st0, hsz1, hhi1, hns1, hg1s, hg1n⟩ :=
          sc_set_step (v := getSlotD hi sOff1 + getSlotD hiC sIdx) hszC hhi hns ok0 st0
        have ok1 := slotOk_of_lt hns1 (sc_all_lt hTLt sc_m1)
        have hB1_1 := (hg1n sBase1 (sc_all_notIn hTDisj sc_m0 sc_m2)).trans hB1C
        have hfit1 : (indU32Addr (getSlotD hi1 sBase1) (getSlotD hi1 t0)).toUSize.toNat + 3 <
            mem.size := by rw [hB1_1, hg1s]; exact indAddr4Ok_lt hsz h1
        obtain ⟨st1, hpc2⟩ := ind_step_ld4x hwf hcode hs1 hpc1 (sc_lt_add1 hst4) hsz hhi1 ok1
          (slotOk_of_lt hns1 hB1Lt) (slotOk_of_lt hns1 (sc_all_lt hTLt sc_m0)) hfit1
        let c := ld4 mem (indU32Addr (getSlotD hi sBase1)
          (getSlotD hi sOff1 + getSlotD hiC sIdx)).toUSize (indAddr4Ok_lt hsz h1) hsz
        rw [ld4_off_congr (by rw [hB1_1, hg1s]) hfit1 (indAddr4Ok_lt hsz h1)] at st1
        obtain ⟨hi2, st1, hsz2, hhi2, hns2, hg2s, hg2n⟩ := sc_set_step (v := c) hsz1 hhi hns ok1 st1
        obtain ⟨st2, hpc3⟩ := ind_step_jult hwf hcode hs2 hpc2 (sc_lt_add1 hst4) hsz hhi2
          (slotOk_of_lt hns2 (sc_all_lt hTLt sc_m1)) (slotOk_of_lt hns2 hBndLt)
        have hpres2 : ∀ s : Slot, s ≠ t0 → s ≠ t1 → getSlotD hi2 s = getSlotD hiC s :=
          fun s h0 h1' => (hg2n s h1').trans (hg1n s h0)
        have h2c : ∀ {x : Slot}, x ∈ ([sIdx, sLim, sBase1, sOff1, sBound, sBase2, sOff2, sAcc] :
            List Slot) → getSlotD hi2 x = getSlotD hiC x := fun hm =>
          hpres2 _ (sc_all_notIn hTDisj sc_m0 hm) (sc_all_notIn hTDisj sc_m1 hm)
        rw [hg2s, (h2c sc_m4).trans hBndC] at st2; dsimp only
        by_cases hcLt : c < getSlotD hi sBound
        · have hcLt' : ld4 mem (indU32Addr (getSlotD hi sBase1)
              (getSlotD hi sOff1 + getSlotD hiC sIdx)).toUSize (indAddr4Ok_lt hsz h1) hsz <
              getSlotD hi sBound := hcLt
          simp only [hcLt, ↓reduceIte] at st2; simp only [hcLt', ↓reduceIte]; intro h2
          have ok2_2 := slotOk_of_lt hns2 (sc_all_lt hTLt sc_m2)
          have ⟨okA2, okB2⟩ :=
            sc_comm_ok hmO2 (slotOk_of_lt hns2 (sc_all_lt hTLt sc_m1)) (slotOk_of_lt hns2 hO2Lt)
          obtain ⟨sth0, hpcH1⟩ := ind_step_addM hwf hcode hh0 (sc_u32_add_sub hHitLe)
            (sc_lt_add hHit6) hsz hhi2 ok2_2 okA2 okB2
          have h2_O2 := (h2c sc_m6).trans hO2C
          have hAdd2 : getSlotD hi2 a2 + getSlotD hi2 b2 = getSlotD hi sOff2 + c := by
            rcases indCommArg?_spec hmO2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · rw [hg2s, h2_O2, UInt64.add_comm]
            · rw [hg2s, h2_O2]
          rw [hAdd2] at sth0
          obtain ⟨hi3, sth0, hsz3, hhi3, hns3, hg3s, hg3n⟩ :=
            sc_set_step (v := getSlotD hi sOff2 + c) hsz2 hhi hns ok2_2 sth0
          have ok3_3 := slotOk_of_lt hns3 (sc_all_lt hTLt sc_m3)
          have h3_B2 := (hg3n sBase2 (sc_all_notIn hTDisj sc_m2 sc_m5)).trans
            ((h2c sc_m5).trans hB2C)
          have hfit2 : (indU32Addr (getSlotD hi3 sBase2) (getSlotD hi3 t2)).toUSize.toNat + 3 <
              mem.size := by rw [h3_B2, hg3s]; exact indAddr4Ok_lt hsz h2
          obtain ⟨sth1, hpcH2⟩ := ind_step_ld4x hwf hcode hh1 hpcH1 (sc_lt_add1 hHit6) hsz hhi3
            ok3_3 (slotOk_of_lt hns3 hB2Lt) (slotOk_of_lt hns3 (sc_all_lt hTLt sc_m2)) hfit2
          let w := ld4 mem (indU32Addr (getSlotD hi sBase2) (getSlotD hi sOff2 + c)).toUSize
            (indAddr4Ok_lt hsz h2) hsz
          rw [ld4_off_congr (by rw [h3_B2, hg3s]) hfit2 (indAddr4Ok_lt hsz h2)] at sth1
          obtain ⟨hi4, sth1, hsz4, hhi4, hns4, hg4s, hg4n⟩ :=
            sc_set_step (v := w) hsz3 hhi hns ok3_3 sth1
          have ok4_4 := slotOk_of_lt hns4 (sc_all_lt hTLt sc_m4)
          obtain ⟨sth2, hpcH3⟩ := ind_step_cmpI hwf hcode hh2 hpcH2 (sc_lt_add1 hHit6) hsz hhi4
            ok4_4 (slotOk_of_lt hns4 (sc_all_lt hTLt sc_m3))
          rw [hg4s, ind_vmEvalCmp_eq0] at sth2
          let cmpV := if w == imm then (1 : UInt64) else 0
          obtain ⟨hi5, sth2, hsz5, hhi5, hns5, hg5s, hg5n⟩ :=
            sc_set_step (v := cmpV) hsz4 hhi hns ok4_4 sth2
          have ok5_5 := slotOk_of_lt hns5 (sc_all_lt hTLt sc_m5)
          obtain ⟨sth3, hpcH4⟩ := ind_step_addI hwf hcode hh3 hpcH3 (sc_lt_add1 hHit6) hsz hhi5
            ok5_5 (slotOk_of_lt hns5 hAccLt)
          have h5_Acc := (hg5n sAcc (sc_all_notIn hTDisj sc_m4 sc_m7)).trans
            ((hg4n sAcc (sc_all_notIn hTDisj sc_m3 sc_m7)).trans
              ((hg3n sAcc (sc_all_notIn hTDisj sc_m2 sc_m7)).trans (h2c sc_m7)))
          rw [h5_Acc] at sth3
          obtain ⟨hi6, sth3, hsz6, hhi6, hns6, hg6s, hg6n⟩ :=
            sc_set_step (v := (getSlotD hiC sAcc + 1) &&& maskAcc) hsz5 hhi hns ok5_5 sth3
          have okAcc_6 := slotOk_of_lt hns6 hAccLt
          obtain ⟨sth4, hpcH5⟩ := ind_step_select hwf hcode hh4 hpcH4 (sc_lt_add1 hHit6) hsz hhi6
            okAcc_6 (slotOk_of_lt hns6 (sc_all_lt hTLt sc_m4))
            (slotOk_of_lt hns6 (sc_all_lt hTLt sc_m5)) okAcc_6
          have hSelV : (if getSlotD hi6 t4 != 0 then getSlotD hi6 t5 else getSlotD hi6 sAcc) =
              if w == imm then (getSlotD hiC sAcc + 1) &&& maskAcc else getSlotD hiC sAcc := by
            rw [(hg6n t4 (bne_iff_ne.mp ht54).symm).trans hg5s, hg6s,
              (hg6n sAcc (sc_all_notIn hTDisj sc_m5 sc_m7)).trans h5_Acc]
            dsimp only [cmpV]; by_cases h : (w == imm) = true <;> simp [h]
          rw [hSelV] at sth4
          let acc1 := if w == imm then (getSlotD hiC sAcc + 1) &&& maskAcc else getSlotD hiC sAcc
          obtain ⟨hi7, sth4, hsz7, hhi7, hns7, hg7s, hg7n⟩ :=
            sc_set_step (v := acc1) hsz6 hhi hns okAcc_6 sth4
          have okIdx_7 := slotOk_of_lt hns7 hIdxLt
          obtain ⟨sth5, hpcH6⟩ := ind_step_incjlt hwf hcode hh5 hpcH5 hHit6 hsz hhi7
            okIdx_7 (slotOk_of_lt hns7 hLimLt) hILim
          have hpres7 : ∀ s : Slot, s ≠ sAcc → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 →
              s ≠ t4 → s ≠ t5 → getSlotD hi7 s = getSlotD hiC s :=
            fun s hA h0 h1' h2' h3 h4 h5 => (hg7n s hA).trans ((hg6n s h5).trans ((hg5n s h4).trans
              ((hg4n s h3).trans ((hg3n s h2').trans (hpres2 s h0 h1')))))
          have h7c : ∀ {x : Slot}, x ≠ sAcc →
              x ∈ ([sIdx, sLim, sBase1, sOff1, sBound, sBase2, sOff2, sAcc] : List Slot) →
              getSlotD hi7 x = getSlotD hiC x := fun hA hm =>
            hpres7 _ hA (sc_all_notIn hTDisj sc_m0 hm) (sc_all_notIn hTDisj sc_m1 hm)
              (sc_all_notIn hTDisj sc_m2 hm) (sc_all_notIn hTDisj sc_m3 hm)
              (sc_all_notIn hTDisj sc_m4 hm) (sc_all_notIn hTDisj sc_m5 hm)
          rw [h7c hIAcc sc_m0, (h7c hLimAcc sc_m1).trans hLC] at sth5
          obtain ⟨hi8, sth5, hsz8, _, _, hg8s, hg8n⟩ :=
            sc_set_step (v := getSlotD hiC sIdx + 1) hsz7 hhi hns okIdx_7 sth5
          have hpres8 : ∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 →
              s ≠ t4 → s ≠ t5 → getSlotD hi8 s = getSlotD hiC s :=
            fun s hI hA h0 h1' h2' h3 h4 h5 => (hg8n s hI).trans (hpres7 s hA h0 h1' h2' h3 h4 h5)
          have h8c : ∀ {x : Slot}, x ≠ sIdx → x ≠ sAcc →
              x ∈ ([sIdx, sLim, sBase1, sOff1, sBound, sBase2, sOff2, sAcc] : List Slot) →
              getSlotD hi8 x = getSlotD hiC x := fun hI hA hm => (hg8n _ hI).trans (h7c hA hm)
          refine ⟨if getSlotD hiC sIdx + 1 < getSlotD hi sLim then backPc2.toUSize
              else hitPc.toUSize + 1 + 1 + 1 + 1 + 1 + 1, hi8, ?_,
            (((((((st0.trans st1).trans st2).trans sth0).trans sth1).trans sth2).trans
              sth3).trans sth4).trans sth5, hsz8, hg8s, (hg8n sAcc hIAcc.symm).trans hg7s,
            (h8c hILim.symm hLimAcc sc_m1).trans hLC,
            (h8c (sc_notIn hI5 sc_m0) (sc_notIn hA5 sc_m0) sc_m2).trans hB1C,
            (h8c (sc_notIn hI5 sc_m1) (sc_notIn hA5 sc_m1) sc_m3).trans hO1C,
            (h8c (sc_notIn hI5 sc_m2) (sc_notIn hA5 sc_m2) sc_m4).trans hBndC,
            (h8c (sc_notIn hI5 sc_m3) (sc_notIn hA5 sc_m3) sc_m5).trans hB2C,
            (h8c (sc_notIn hI5 sc_m4) (sc_notIn hA5 sc_m4) sc_m6).trans hO2C, hpres8⟩
          by_cases hlt1 : getSlotD hiC sIdx + 1 < getSlotD hi sLim
          · simp only [hlt1, ↓reduceIte]; exact (UInt32.toNat_toUSize backPc2).trans hBk2
          · simp only [hlt1, ↓reduceIte]; exact hpcH6
        · have hcLt' : ¬ (ld4 mem (indU32Addr (getSlotD hi sBase1)
              (getSlotD hi sOff1 + getSlotD hiC sIdx)).toUSize (indAddr4Ok_lt hsz h1) hsz <
              getSlotD hi sBound) := hcLt
          simp only [hcLt, ↓reduceIte] at st2; simp only [hcLt', ↓reduceIte]
          have okIdx_2 := slotOk_of_lt hns2 hIdxLt
          obtain ⟨st3, hpc4⟩ := ind_step_incjlt hwf hcode hs3 hpc3 hst4 hsz hhi2
            okIdx_2 (slotOk_of_lt hns2 hLimLt) hILim
          rw [h2c sc_m0, (h2c sc_m1).trans hLC] at st3
          obtain ⟨hi3, st3, hsz3, _, _, hg3s, hg3n⟩ :=
            sc_set_step (v := getSlotD hiC sIdx + 1) hsz2 hhi hns okIdx_2 st3
          have hpres3 : ∀ s : Slot, s ≠ sIdx → s ≠ t0 → s ≠ t1 → getSlotD hi3 s = getSlotD hiC s :=
            fun s hI h0 h1' => (hg3n s hI).trans (hpres2 s h0 h1')
          have h3c : ∀ {x : Slot}, x ≠ sIdx →
              x ∈ ([sIdx, sLim, sBase1, sOff1, sBound, sBase2, sOff2, sAcc] : List Slot) →
              getSlotD hi3 x = getSlotD hiC x := fun hI hm => (hg3n _ hI).trans (h2c hm)
          refine ⟨if getSlotD hiC sIdx + 1 < getSlotD hi sLim then backPc1.toUSize
              else pcC + 1 + 1 + 1 + 1, hi3, ?_, ((st0.trans st1).trans st2).trans st3, hsz3,
            hg3s, h3c hIAcc.symm sc_m7, (h3c hILim.symm sc_m1).trans hLC,
            (h3c (sc_notIn hI5 sc_m0) sc_m2).trans hB1C,
            (h3c (sc_notIn hI5 sc_m1) sc_m3).trans hO1C,
            (h3c (sc_notIn hI5 sc_m2) sc_m4).trans hBndC,
            (h3c (sc_notIn hI5 sc_m3) sc_m5).trans hB2C,
            (h3c (sc_notIn hI5 sc_m4) sc_m6).trans hO2C,
            fun s hI _ h0 h1' _ _ _ _ => hpres3 s hI h0 h1'⟩
          by_cases hlt1 : getSlotD hiC sIdx + 1 < getSlotD hi sLim
          · simp only [hlt1, ↓reduceIte]; exact (UInt32.toNat_toUSize backPc1).trans hBk1
          · simp only [hlt1, ↓reduceIte]; exact hpc4
      have hcore' : indU32U32CountCore (getSlotD hi sBase1) (getSlotD hi sOff1) (getSlotD hi sBound)
          (getSlotD hi sBase2) (getSlotD hi sOff2) imm maskAcc (getSlotD hi sLim) mem hsz
          (getSlotD hi sIdx) (getSlotD hi sAcc) = some (lastHit, iF, accF) := by
        simpa [getSlotD_eq okB1 hhi, getSlotD_eq okO1 hhi, getSlotD_eq okBnd hhi,
          getSlotD_eq okB2 hhi, getSlotD_eq okO2 hhi, getSlotD_eq okLim hhi,
          getSlotD_eq okIdx hhi, getSlotD_eq okAcc hhi] using hcore
      obtain ⟨pcE, hiE, hpcE, hstE, hszE, hIE, hAE, hPE⟩ :=
        indU32U32Count_loop hstep ((getSlotD hi sLim).toNat - (getSlotD hi sIdx).toNat) pc hi rfl
          hpc rfl rfl rfl rfl rfl rfl (Nat.le_refl _) lastHit iF accF hcore'
      let r1 := indSetSz hi.size hhi hi rfl sIdx iF okIdx
      let r2 := indSetSz hi.size hhi r1.1 r1.2 sAcc accF okAcc
      refine ⟨rfl, pcE, hiE, hpcE, hstE,
        ind_frameLiveAgree_of_getSlotD (by cases lastHit <;> assumption) (hszE.symm ▸ hns)
          (hszE.symm ▸ hhi) (r2.2.symm ▸ hns) (r2.2.symm ▸ hhi) fun s _ hlv => ?_⟩
      by_cases hA : s = sAcc
      · subst hA; rw [hAE]; dsimp only [r2, indSetSz]; exact (getSlotD_set_same _ _).symm
      · dsimp only [r2, indSetSz]; rw [getSlotD_set_ne _ _ hA]
        by_cases hI : s = sIdx
        · subst hI; rw [hIE]; exact (getSlotD_set_same okIdx hhi).symm
        · rw [getSlotD_set_ne okIdx hhi hI]
          have hd0 := sc_all_dead2 hDd sc_m0; have hd1 := sc_all_dead2 hDd sc_m1
          have hd2 := sc_all_dead2 hDd sc_m2; have hd3 := sc_all_dead2 hDd sc_m3
          have hd4 := sc_all_dead2 hDd sc_m4; have hd5 := sc_all_dead2 hDd sc_m5
          exact hPE s hI hA (sc_slot_ne_dead2 hlv hd0.2 hd0.1) (sc_slot_ne_dead2 hlv hd1.2 hd1.1)
            (sc_slot_ne_dead2 hlv hd2.2 hd2.1) (sc_slot_ne_dead2 hlv hd3.2 hd3.1)
            (sc_slot_ne_dead2 hlv hd4.2 hd4.1) (sc_slot_ne_dead2 hlv hd5.2 hd5.1)
section
variable (sIdx sCnt : Slot) (base maskBit maskCnt lim : UInt64) (mem : ByteArray)
  (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ mem.size)
  (hi : ByteArray) (hhi : hi.size < USize.size)
  (hsIdx : Frame.SlotOk hi sIdx) (hsCnt : Frame.SlotOk hi sCnt)
private theorem indWatchCountHiFast_props (hne : sIdx ≠ sCnt) (i cnt : UInt64) :
    let hi' := indWatchCountHiFast sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi hsIdx
      hsCnt i cnt
    hi'.size = hi.size ∧ ∀ s : Slot, s ≠ sIdx → s ≠ sCnt → getSlotD hi' s = getSlotD hi s := by
  unfold indWatchCountHiFast; split
  · exact indWatchCountHiFast_props hne _ _
  · have hsz1 := Frame.set_size hi sIdx i hsIdx hhi
    exact ⟨(Frame.set_size ..).trans hsz1, fun s h1 h2 =>
      (getSlotD_set_ne _ (hsz1 ▸ hhi) h2).trans (getSlotD_set_ne hsIdx hhi h1)⟩
termination_by lim.toNat - i.toNat
decreasing_by exact sc_watchCount_step_lt hsz hfit ‹i < lim›
private theorem indWatchCountHiFast_step (i cnt : UInt64) (hlt : i < lim) :
    let w := ld4 mem (indU32Addr base i).toUSize (indWatchAddr4_ok hfit hsz hlt) hsz
    indWatchCountHiFast sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi hsIdx hsCnt i cnt =
      indWatchCountHiFast sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi hsIdx hsCnt
        (if (w &&& maskBit) != 0 then i + 1 else i + 2) ((cnt + 1) &&& maskCnt) := by
  dsimp only; conv => lhs; unfold indWatchCountHiFast; simp only [hlt, ↓reduceDIte]
private theorem indWatchCountHiFast_done (i cnt : UInt64) (hnlt : ¬ i < lim) :
    have hsz1 : (Frame.set hi sIdx i hsIdx hhi).size = hi.size := Frame.set_size ..
    indWatchCountHiFast sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi hsIdx hsCnt i cnt =
      Frame.set (Frame.set hi sIdx i hsIdx hhi) sCnt cnt
        (by unfold Frame.SlotOk; rw [hsz1]; exact hsCnt) (hsz1 ▸ hhi) := by
  unfold indWatchCountHiFast; simp only [hnlt, ↓reduceDIte]
end
private abbrev IndWatchStepFn (P : Prog) (entry st hiSz : Nat) (mem : ByteArray)
    (hsz : mem.size < USize.size) (sIdx sLim sBase sCnt t0 t1 t2 t3 t4 : Slot)
    (base lim maskBit maskCnt : UInt64) (hfit : base.toNat + lim.toNat * 4 ≤ mem.size) : Prop :=
  ∀ (pcC : USize) (hiC : ByteArray) (i cnt : UInt64), hiC.size = hiSz → pcC.toNat = entry + st →
    getSlotD hiC sIdx = i → getSlotD hiC sCnt = cnt → getSlotD hiC sLim = lim →
    getSlotD hiC sBase = base → (hltC : i < lim) →
    let w := ld4 mem (indU32Addr base i).toUSize (indWatchAddr4_ok hfit hsz hltC) hsz
    let i' := if (w &&& maskBit) != 0 then i + 1 else i + 2
    ∃ pcN hiN, pcN.toNat = entry + (if i' < lim then st else st + 8) ∧
      LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hiSz ∧ getSlotD hiN sIdx = i' ∧
      getSlotD hiN sCnt = ((cnt + 1) &&& maskCnt) ∧ getSlotD hiN sLim = lim ∧
      getSlotD hiN sBase = base ∧
      (∀ s : Slot, s ≠ sIdx → s ≠ sCnt → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 → s ≠ t4 →
        getSlotD hiN s = getSlotD hiC s)
private theorem indWatchCount_loop {P : Prog} {entry st : Nat} {mem hi : ByteArray}
    {hsz : mem.size < USize.size} {hhi : hi.size < USize.size}
    {sIdx sLim sBase sCnt t0 t1 t2 t3 t4 : Slot} (hICnt : sIdx ≠ sCnt)
    {base lim maskBit maskCnt : UInt64} {hfit : base.toNat + lim.toNat * 4 ≤ mem.size}
    (okIdx : Frame.SlotOk hi sIdx) (okCnt : Frame.SlotOk hi sCnt)
    (hstep : IndWatchStepFn P entry st hi.size mem hsz sIdx sLim sBase sCnt t0 t1 t2 t3 t4
      base lim maskBit maskCnt hfit) :
    ∀ (n : Nat) (pcC : USize) (hiC : ByteArray) (i cnt : UInt64),
      hiC.size = hi.size → pcC.toNat = entry + st → getSlotD hiC sIdx = i →
      getSlotD hiC sCnt = cnt → getSlotD hiC sLim = lim → getSlotD hiC sBase = base →
      i < lim → lim.toNat - i.toNat ≤ n →
      let hiOut := indWatchCountHiFast sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi
        okIdx okCnt i cnt
      ∃ pcEnd hiEnd, pcEnd.toNat = entry + (st + 8) ∧ LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧
        hiEnd.size = hi.size ∧ getSlotD hiEnd sIdx = getSlotD hiOut sIdx ∧
        getSlotD hiEnd sCnt = getSlotD hiOut sCnt ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ sCnt → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 → s ≠ t4 →
          getSlotD hiEnd s = getSlotD hiC s) := by
  intro n; induction n with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ hlt hle
    exact absurd hlt (sc_not_lt_of_sub0 (Nat.eq_zero_of_le_zero hle))
  | succ m ih =>
    intro pcC hiC i cnt hszC hpcC hIC hCC hLC hBC hltC hle
    let w := ld4 mem (indU32Addr base i).toUSize (indWatchAddr4_ok hfit hsz hltC) hsz
    let i' := if (w &&& maskBit) != 0 then i + 1 else i + 2; let cnt' := (cnt + 1) &&& maskCnt
    obtain ⟨pcN, hiN, hpcN, hstN, hszN, hIdxN, hCntN, hLimN, hBaseN, hPresN⟩ :=
      hstep pcC hiC i cnt hszC hpcC hIC hCC hLC hBC hltC
    have hUnf := indWatchCountHiFast_step sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi
      okIdx okCnt i cnt hltC
    dsimp only at hUnf ⊢; rw [hUnf]; by_cases hlt' : i' < lim
    · have hlt'' : (if (ld4 mem (indU32Addr base i).toUSize (indWatchAddr4_ok hfit hsz hltC) hsz &&&
          maskBit) != 0 then i + 1 else i + 2) < lim := hlt'
      simp only [hlt'', ↓reduceIte] at hpcN
      obtain ⟨pcE, hiE, hpcE, hsteps2, hszE, hIE, hCE, hPE⟩ :=
        ih pcN hiN i' cnt' hszN hpcN hIdxN hCntN hLimN hBaseN hlt'
          (sc_watchCount_dec hsz hfit hltC hle)
      exact ⟨pcE, hiE, hpcE, hstN.trans hsteps2, hszE, hIE, hCE,
        fun s hI hC h0 h1 h2 h3 h4 => (hPE s hI hC h0 h1 h2 h3 h4).trans
          (hPresN s hI hC h0 h1 h2 h3 h4)⟩
    · have hlt'' : ¬ ((if (ld4 mem (indU32Addr base i).toUSize
          (indWatchAddr4_ok hfit hsz hltC) hsz &&& maskBit) != 0
          then i + 1 else i + 2) < lim) := hlt'
      simp only [hlt'', ↓reduceIte] at hpcN
      have hszSet : (Frame.set hi sIdx i' okIdx hhi).size = hi.size := Frame.set_size ..
      have hEnd := indWatchCountHiFast_done sIdx sCnt base maskBit maskCnt lim mem hsz hfit hi hhi
        okIdx okCnt i' cnt' hlt'
      dsimp only at hEnd; rw [hEnd]
      exact ⟨pcN, hiN, hpcN, hstN, hszN,
        by rw [hIdxN, getSlotD_set_ne _ (hszSet ▸ hhi) hICnt, getSlotD_set_same okIdx hhi],
        by rw [hCntN, getSlotD_set_same _ (hszSet ▸ hhi)], hPresN⟩
public theorem checkIndWatchCountAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {wc : IndWatchCountDesc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndWatchCountAt fn slice liveIn st = some wc)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + wc.headerOff)
    (hexec : execIndWatchCountHi wc hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode : IndCode P fn slice := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  rcases wc with ⟨sIdx, sLim, sBase, sCnt, maskBit, maskCnt, headerOff, exitOff⟩
  obtain ⟨t0, t1, t2, t3, t4, sh, backPc, hHdr, hEx, hst8, hBackEq, hExSz,
    hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hBds, hDisj, hDead⟩ := checkIndWatchCountAt_spec hchk
  dsimp only at hHdr hEx hBds hDisj hDead hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hpc
  subst headerOff; subst exitOff
  refine ba9 hDisj fun hD1 ht2N ht3N ht32 ht42 ht43 ht4L ht4B ht4C =>
    ba8 hD1 fun hILim hIBase hICnt _ hLimCnt hBaseCnt ht0N ht1N =>
    ba5 hDead fun ht0D ht1D ht2D ht3D ht4D => ?_
  have hICnt := bne_iff_ne.mp hICnt
  have hIdxLt := sc_all_lt hBds sc_m0; have hLimLt := sc_all_lt hBds sc_m1
  have hBaseLt := sc_all_lt hBds sc_m2; have hCntLt := sc_all_lt hBds sc_m3
  have ht0Lt := sc_all_lt hBds sc_m4; have ht1Lt := sc_all_lt hBds sc_m5
  have ht2Lt := sc_all_lt hBds sc_m6; have ht3Lt := sc_all_lt hBds sc_m7
  have ht4Lt := sc_all_lt hBds sc_m8
  unfold execIndWatchCountHi at hexec; dsimp only at hexec
  have okIdx := indOk hns hIdxLt; have okLim := indOk hns hLimLt
  have okBase := indOk hns hBaseLt; have okCnt := indOk hns hCntLt
  simp only [hsz, okIdx, okLim, okBase, okCnt, ↓reduceDIte] at hexec
  split at hexec; rotate_left; cases hexec; rename_i hrg
  simp only [KernelLinOut.ok.injEq] at hexec; rcases hexec with ⟨rfl, rfl, rfl⟩
  refine ba3 hrg fun hrg1 hrg2 hrg3 => ?_
  let base := Frame.get hi sBase okBase hhi; let lim := Frame.get hi sLim okLim hhi
  have hfit : base.toNat + lim.toNat * 4 ≤ mem.size :=
    indWatchRange4_fit hsz (Bool.and_eq_true .. |>.mpr ⟨hrg2, hrg3⟩)
  have hstep : IndWatchStepFn P fn.entry.toNat st hi.size mem hsz sIdx sLim sBase sCnt
      t0 t1 t2 t3 t4 base lim maskBit maskCnt hfit := by
    intro pcC hiC i cnt hszC hpcC hIC hCC hLC hBC hltC
    have ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
    have hfitC : (indU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
        mem.size := by rw [hBC, hIC]; exact indWatchAddr4_ok hfit hsz hltC
    let w := ld4 mem (indU32Addr base i).toUSize (indWatchAddr4_ok hfit hsz hltC) hsz
    let i' := if (w &&& maskBit) != 0 then i + 1 else i + 2; let cnt' := (cnt + 1) &&& maskCnt
    obtain ⟨st0, hpc1⟩ := ind_step_ld4x hwf hcode hs0 hpcC (sc_lt_add hst8) hsz hhiC
      (indOk hnsC ht0Lt) (indOk hnsC hBaseLt) (indOk hnsC hIdxLt) hfitC
    rw [ld4_off_congr (by rw [hBC, hIC]) hfitC (indWatchAddr4_ok hfit hsz hltC)] at st0
    obtain ⟨hi1, st0, hsz1, hhi1, hns1, hg1s, hg1n⟩ :=
      sc_set_step (v := w) hszC hhi hns (indOk hnsC ht0Lt) st0
    obtain ⟨st1, hpc2⟩ := ind_step_andI hwf hcode hs1 hpc1 (sc_lt_add1 hst8) hsz hhi1
      (indOk hns1 ht1Lt) (indOk hns1 ht0Lt)
    rw [hg1s] at st1
    obtain ⟨hi2, st1, hsz2, hhi2, hns2, hg2s, hg2n⟩ :=
      sc_set_step (v := w &&& maskBit) hsz1 hhi hns (indOk hns1 ht1Lt) st1
    obtain ⟨st2, hpc3⟩ := ind_step_cmpI_ne0 hwf hcode hs2 hpc2 (sc_lt_add1 hst8) hsz hhi2
      (indOk hns2 ht2Lt) (indOk hns2 ht1Lt)
    rw [hg2s] at st2
    let v2 : UInt64 := if (w &&& maskBit) != 0 then 1 else 0
    obtain ⟨hi3, st2, hsz3, hhi3, hns3, hg3s, hg3n⟩ :=
      sc_set_step (v := v2) hsz2 hhi hns (indOk hns2 ht2Lt) st2
    obtain ⟨st3, hpc4⟩ := ind_step_addI hwf hcode hs3 hpc3 (sc_lt_add1 hst8) hsz hhi3
      (indOk hns3 ht3Lt) (indOk hns3 hIdxLt)
    have h3Idx : getSlotD hi3 sIdx = i :=
      (hg3n sIdx (sc_notIn ht2N sc_m0)).trans ((hg2n sIdx (sc_notIn ht1N sc_m0)).trans
        ((hg1n sIdx (sc_notIn ht0N sc_m0)).trans hIC))
    rw [h3Idx, ind_u64_and_allOnes] at st3
    obtain ⟨hi4, st3, hsz4, hhi4, hns4, hg4s, hg4n⟩ :=
      sc_set_step (v := i + 1) hsz3 hhi hns (indOk hns3 ht3Lt) st3
    obtain ⟨st4, hpc5⟩ := ind_step_addI hwf hcode hs4 hpc4 (sc_lt_add1 hst8) hsz hhi4
      (indOk hns4 ht4Lt) (indOk hns4 hIdxLt)
    rw [(hg4n sIdx (sc_notIn ht3N sc_m0)).trans h3Idx, ind_u64_and_allOnes] at st4
    obtain ⟨hi5, st4, hsz5, hhi5, hns5, hg5s, hg5n⟩ :=
      sc_set_step (v := i + 2) hsz4 hhi hns (indOk hns4 ht4Lt) st4
    obtain ⟨st5, hpc6⟩ := ind_step_select hwf hcode hs5 hpc5 (sc_lt_add1 hst8) hsz hhi5
      (indOk hns5 hIdxLt) (indOk hns5 ht2Lt) (indOk hns5 ht3Lt) (indOk hns5 ht4Lt)
    have h5t2 : (getSlotD hi5 t2 != 0) = ((w &&& maskBit) != 0) := by
      have ht2 := (hg5n t2 (bne_iff_ne.mp ht42).symm).trans
        ((hg4n t2 (bne_iff_ne.mp ht32).symm).trans hg3s)
      rw [ht2]; dsimp only [v2]; by_cases hb : ((w &&& maskBit) != 0) = true <;> simp [hb]
    rw [h5t2, (hg5n t3 (bne_iff_ne.mp ht43).symm).trans hg4s, hg5s] at st5
    obtain ⟨hi6, st5, hsz6, hhi6, hns6, hg6s, hg6n⟩ :=
      sc_set_step (v := i') hsz5 hhi hns (indOk hns5 hIdxLt) st5
    obtain ⟨st6, hpc7⟩ := ind_step_addI hwf hcode hs6 hpc6 (sc_lt_add1 hst8) hsz hhi6
      (indOk hns6 hCntLt) (indOk hns6 hCntLt)
    have h6Cnt : getSlotD hi6 sCnt = cnt :=
      (hg6n sCnt hICnt.symm).trans ((hg5n sCnt (bne_iff_ne.mp ht4C).symm).trans
        ((hg4n sCnt (sc_notIn ht3N sc_m3)).trans ((hg3n sCnt (sc_notIn ht2N sc_m3)).trans
          ((hg2n sCnt (sc_notIn ht1N sc_m3)).trans
            ((hg1n sCnt (sc_notIn ht0N sc_m3)).trans hCC)))))
    rw [h6Cnt] at st6
    obtain ⟨hi7, st6, hsz7, hhi7, hns7, hg7s, hg7n⟩ :=
      sc_set_step (v := cnt') hsz6 hhi hns (indOk hns6 hCntLt) st6
    obtain ⟨st7, hpc8⟩ := sc_step_jult hwf hcode hs7 hpc7 hst8 hsz hhi7
      (indOk hns7 hIdxLt) (indOk hns7 hLimLt)
    have h7Idx : getSlotD hi7 sIdx = i' := (hg7n sIdx hICnt).trans hg6s
    have h7Pres : ∀ s : Slot, s ≠ sIdx → s ≠ sCnt → s ≠ t0 → s ≠ t1 → s ≠ t2 → s ≠ t3 →
        s ≠ t4 → getSlotD hi7 s = getSlotD hiC s := fun s hI hC h0 h1 h2 h3 h4 =>
      (hg7n s hC).trans ((hg6n s hI).trans ((hg5n s h4).trans ((hg4n s h3).trans
        ((hg3n s h2).trans ((hg2n s h1).trans (hg1n s h0))))))
    have h7Lim : getSlotD hi7 sLim = lim :=
      (h7Pres sLim (bne_iff_ne.mp hILim).symm (bne_iff_ne.mp hLimCnt) (sc_notIn ht0N sc_m1)
        (sc_notIn ht1N sc_m1) (sc_notIn ht2N sc_m1) (sc_notIn ht3N sc_m1)
        (bne_iff_ne.mp ht4L).symm).trans hLC
    have hsteps1 := ((((((st0.trans st1).trans st2).trans st3).trans st4).trans st5).trans
      st6).trans st7
    rw [h7Idx, h7Lim] at hsteps1
    refine ⟨if i' < lim then backPc.toUSize else pcC + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, hi7, ?_,
      hsteps1, hsz7, h7Idx, hg7s, h7Lim,
      (h7Pres sBase (bne_iff_ne.mp hIBase).symm (bne_iff_ne.mp hBaseCnt) (sc_notIn ht0N sc_m2)
        (sc_notIn ht1N sc_m2) (sc_notIn ht2N sc_m2) (sc_notIn ht3N sc_m2)
        (bne_iff_ne.mp ht4B).symm).trans hBC, h7Pres⟩
    dsimp only [i', w]
    by_cases hlt' : (if (ld4 mem (indU32Addr base i).toUSize
        (indWatchAddr4_ok hfit hsz hltC) hsz &&& maskBit) != 0 then i + 1 else i + 2) < lim
    · simp only [hlt', ↓reduceIte]; exact (UInt32.toNat_toUSize backPc).trans hBackEq
    · simp only [hlt', ↓reduceIte]; exact hpc8
  obtain ⟨pcE, hiE, hpcE, hsteps, hszE, hIE, hCE, hPE⟩ :=
    indWatchCount_loop hICnt okIdx okCnt hstep
      (lim.toNat - (Frame.get hi sIdx okIdx hhi).toNat) pc hi (Frame.get hi sIdx okIdx hhi)
      (Frame.get hi sCnt okCnt hhi) rfl hpc (getSlotD_eq okIdx hhi) (getSlotD_eq okCnt hhi)
      (getSlotD_eq okLim hhi) (getSlotD_eq okBase hhi) (of_decide_eq_true hrg1) (Nat.le_refl _)
  have ⟨hszOut, hOutPres⟩ := indWatchCountHiFast_props sIdx sCnt base maskBit maskCnt lim mem
    hsz hfit hi hhi okIdx okCnt hICnt (Frame.get hi sIdx okIdx hhi) (Frame.get hi sCnt okCnt hhi)
  refine ⟨rfl, pcE, hiE, hpcE, hsteps, sc_frameLiveAgree_of_getSlotD hExSz (hszE.symm ▸ hns)
    (hszE.symm ▸ hhi) (hszOut.symm ▸ hns) (hszOut.symm ▸ hhi) fun s _ hlv => ?_⟩
  by_cases hI : s = sIdx; · subst hI; exact hIE
  by_cases hC : s = sCnt; · subst hC; exact hCE
  have h4 : s ≠ t4 := fun h => by
    subst h; rcases Bool.or_eq_true .. |>.mp ht4D with h4I | h4Dead
    · exact hI (beq_iff_eq.mp h4I)
    · rw [hlv] at h4Dead; cases h4Dead
  exact (hPE s hI hC (sc_slot_ne_dead1 hlv (sc_not_f ht0D)) (sc_slot_ne_dead1 hlv (sc_not_f ht1D))
    (sc_slot_ne_dead1 hlv (sc_not_f ht2D)) (sc_slot_ne_dead1 hlv (sc_not_f ht3D)) h4).trans
    (hOutPres s hI hC).symm
public theorem checkIndU32U32CountAt_watchCount_none {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32U32CountDesc}
    (h : checkIndU32U32CountAt fn slice liveIn st = some d) : d.watchCount? = none :=
  checkIndU32U32CountAt_spec h fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd => by rw [hd]
end LeanQbe.T.FastInterp
