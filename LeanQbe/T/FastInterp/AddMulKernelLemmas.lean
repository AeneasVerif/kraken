/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.AddMulKernel
public import LeanQbe.T.FastInterp.KernelProofBase
public import LeanQbe.T.FastInterp.AVMFrameLemmas
public import LeanQbe.T.FastInterp.WordLemmas
import LeanQbe.T.FastInterp.AddMulKernelBaseLemmas

/-!
# Soundness Proofs for `AddMulKernel` (`LeanQbe.T.FastInterp.AddMulKernelLemmas`)

Proves soundness (`<= std3`, `0` `sorry`, `0` warnings) of generic `AddMulKernel` (`mul_1` and
`addmul_1`, `1x` and `4x` unrolled, with hoisted or in-loop `sZero` init and `jmp` or fallthrough
exits) against:
- Concrete bytecode VM (`checkAddMulAt_localSteps_sound` / `LocalSteps`,
  `checkAddMulAt_packedStepRel_sound` / `PackedStepRel`, `checkAddMulAt_vmStepSafe_sound` /
  `VMSafeSteps`, plus `checkAddMulSideTable_sound`).
- Abstract bytecode machine `AVM` (`checkAddMulAt_avm_sound` / `AVM.run`).
-/

namespace LeanQbe.T.FastInterp
open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false
/-! ## 3c. Machine-Generic Verified AddMul Loop Simulation & Frame Helpers -/
private theorem frameLiveAgree_of_eq {ns : UInt16} {exitLive : Array Bool} {hiE hi' : ByteArray}
    (hszL : exitLive.size = ns.toNat) (hnsE : ns.toNat * 8 ≤ hiE.size) (hhiE : hiE.size <
      USize.size) (hns' : ns.toNat * 8 ≤ hi'.size) (hhi' : hi'.size < USize.size) (hagree : ∀ s :
      Slot, s.toNat < ns.toNat → exitLive.getD s.toNat false = true → getSlotD hiE s =
      getSlotD hi' s) : FrameLiveAgree ns exitLive hiE hi' := ⟨hszL, hnsE, hhiE, hns', hhi',
  fun s hs hlv ha hb hza hzb => by
    rw [← getSlotD_eq ha hza, ← getSlotD_eq hb hzb]; exact (hagree s hs hlv).symm⟩
private theorem limbWrittenSlots_mem (isAddMul : Bool) (l : AddMulLimbLay) :
    (l.m ≠ 0 → l.jSlot ∈ limbWrittenSlots isAddMul l) ∧ l.tmpIdx ∈ limbWrittenSlots isAddMul l ∧
    l.bAddr ∈ limbWrittenSlots isAddMul l ∧ l.bVal ∈ limbWrittenSlots isAddMul l ∧
    l.lo ∈ limbWrittenSlots isAddMul l ∧ l.hi ∈ limbWrittenSlots isAddMul l ∧ l.loA ∈
      limbWrittenSlots isAddMul l ∧ l.cA ∈ limbWrittenSlots isAddMul l ∧ l.dstAddr ∈
      limbWrittenSlots isAddMul l ∧ (isAddMul = true → l.ov ∈ limbWrittenSlots isAddMul l ∧
      l.sum ∈ limbWrittenSlots isAddMul l ∧ l.cB ∈ limbWrittenSlots isAddMul l) := by
  unfold limbWrittenSlots; exact ⟨fun hm => by simp [beq_false_of_ne hm], by simp, by simp,
    by simp, by simp, by simp, by simp, by simp, by simp, fun had => by simp [had]⟩
private theorem usize_ofNat_lt (n : Nat) (h : n < USize.size) : (USize.ofNat n).toNat = n := by
  rw [USize.toNat_ofNat', Nat.mod_eq_of_lt h]
private theorem slotOkFast_eq_true {hi : ByteArray} (hhi : hi.size < USize.size) {s : Slot}
    (hok : Frame.SlotOk hi s) : slotOkFast hi hhi s = true := by
  unfold slotOkFast; rw [decide_eq_true_eq, USize.lt_iff_toNat_lt]
  have hszPow : USize.size = 2 ^ System.Platform.numBits := rfl
  have hlt8 : 8 < USize.size := Nat.lt_of_lt_of_le (by decide) (hszPow ▸ USize.le_size)
  have h7 : (7 : USize).toNat = 7 := usize_ofNat_lt 7 (Nat.lt_trans (by decide) hlt8)
  have h8 : (8 : USize).toNat = 8 := usize_ofNat_lt 8 hlt8; have hsN : s.toNat * 8 + 7 < hi.size :=
    hok
  have hmul : (s.toUSize * 8).toNat = s.toNat * 8 := by
    rw [USize.toNat_mul, UInt16.toNat_toUSize, h8, ← hszPow, Nat.mod_eq_of_lt (by omega)]
  have hszU : hi.usize.toNat = hi.size := usize_ofNat_lt hi.size hhi
  rw [USize.toNat_add, hmul, h7, ← hszPow, Nat.mod_eq_of_lt (by omega), hszU]; exact hsN
private abbrev MachPost {S M : Type} (pc : S → Nat) (mem : S → M) (get : S → Slot → UInt64)
    (inv : S → Prop) (metaEq : S → S → Prop) (Steps : S → S → Prop) (fn : FnInfo)
    (s : S) (off' : Nat) (m' : M) (upd : Slot → UInt64) : Prop :=
  ∃ s', pc s' = fn.entry.toNat + off' ∧ Steps s s' ∧ mem s' = m' ∧ inv s' ∧
    metaEq s s' ∧ ∀ u, get s' u = upd u
private structure AddMulMach (P : Prog) (fn : FnInfo) (slice : Array Instr) (S M : Type) where
  pc : S → Nat
  mem : S → M
  get : S → Slot → UInt64
  inv : S → Prop
  metaEq : S → S → Prop
  meta_refl : ∀ s, metaEq s s
  meta_trans : ∀ {s0 s1 s2}, metaEq s0 s1 → metaEq s1 s2 → metaEq s0 s2
  Steps : S → S → Prop
  steps_trans : ∀ {s0 s1 s2}, Steps s0 s1 → Steps s1 s2 → Steps s0 s2
  rd8 : M → UInt64 → UInt64 → Prop
  wr8 : M → UInt64 → UInt64 → M → Prop
  step_addI : ∀ {k} {s : S} {d r} {imm : UInt64}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.addI d r imm 0xffffffffffffffff) → k + 1 < slice.size →
    d.toNat < fn.numSlots.toNat → r.toNat < fn.numSlots.toNat →
    MachPost pc mem get inv metaEq Steps fn s (k + 1) (mem s)
      (fun u => if u = d then get s r + imm else get s u)
  step_shlI3 : ∀ {k} {s : S} {d r}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.shlI d r 3 0xffffffffffffffff) → k + 1 < slice.size →
    d.toNat < fn.numSlots.toNat → r.toNat < fn.numSlots.toNat →
    MachPost pc mem get inv metaEq Steps fn s (k + 1) (mem s)
      (fun u => if u = d then get s r <<< 3 else get s u)
  step_addM : ∀ {k} {s : S} {d a b}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.addM d a b 0xffffffffffffffff) → k + 1 < slice.size →
    d.toNat < fn.numSlots.toNat → a.toNat < fn.numSlots.toNat → b.toNat < fn.numSlots.toNat →
    MachPost pc mem get inv metaEq Steps fn s (k + 1) (mem s)
      (fun u => if u = d then get s a + get s b else get s u)
  step_movI0 : ∀ {k} {s : S} {d}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.movI d 0) → k + 1 < slice.size → d.toNat < fn.numSlots.toNat →
    MachPost pc mem get inv metaEq Steps fn s (k + 1) (mem s)
      (fun u => if u = d then 0 else get s u)
  step_umulw : ∀ {k} {s : S} {d0 d1 a b}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.umulw d0 d1 a b 64 0xffffffffffffffff) → k + 1 < slice.size →
    d0.toNat < fn.numSlots.toNat → d1.toNat < fn.numSlots.toNat → a.toNat < fn.numSlots.toNat →
    b.toNat < fn.numSlots.toNat → MachPost pc mem get inv metaEq Steps fn s (k + 1) (mem s)
      (fun u => if u = d1 then mulHi64 (get s a) (get s b) else
        if u = d0 then get s a * get s b else get s u)
  step_addc : ∀ {k} {s : S} {d0 d1 a b c}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.addc d0 d1 a b c 64 0xffffffffffffffff) → k + 1 < slice.size →
    d0.toNat < fn.numSlots.toNat → d1.toNat < fn.numSlots.toNat → a.toNat < fn.numSlots.toNat →
    b.toNat < fn.numSlots.toNat → c.toNat < fn.numSlots.toNat →
    let p := evalAddc 64 0xffffffffffffffff (get s a) (get s b) (get s c)
    MachPost pc mem get inv metaEq Steps fn s (k + 1) (mem s)
      (fun u => if u = d1 then p.2 else if u = d0 then p.1 else get s u)
  step_ld8 : ∀ {k} {s : S} {d a} {v}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.ld8 d a 0xffffffffffffffff) → k + 1 < slice.size →
    d.toNat < fn.numSlots.toNat → a.toNat < fn.numSlots.toNat → rd8 (mem s) (get s a) v →
    MachPost pc mem get inv metaEq Steps fn s (k + 1) (mem s)
      (fun u => if u = d then v else get s u)
  step_st8 : ∀ {k} {s : S} {v a} {m'}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.st8 v a) → k + 1 < slice.size → v.toNat < fn.numSlots.toNat →
    a.toNat < fn.numSlots.toNat → wr8 (mem s) (get s a) (get s v) m' →
    MachPost pc mem get inv metaEq Steps fn s (k + 1) m' (get s)
  step_jult : ∀ {k} {s : S} {a b} {tgt : UInt32}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.jult a b tgt) → k + 1 < slice.size → fn.entry.toNat ≤ tgt.toNat →
    a.toNat < fn.numSlots.toNat → b.toNat < fn.numSlots.toNat → MachPost pc mem get inv metaEq Steps
      fn s (if get s a < get s b then tgt.toNat - fn.entry.toNat else k + 1) (mem s) (get s)
  step_incjlt : ∀ {k} {s : S} {i lim} {tgt : UInt32}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.incjlt i lim tgt) → k + 1 < slice.size → fn.entry.toNat ≤ tgt.toNat →
    i.toNat < fn.numSlots.toNat → lim.toNat < fn.numSlots.toNat → i ≠ lim → MachPost pc mem get inv
      metaEq Steps fn s (if get s i + 1 < get s lim then tgt.toNat - fn.entry.toNat else k + 1)
      (mem s) (fun u => if u = i then get s i + 1 else get s u)
  step_jmp : ∀ {k} {s : S} {tgt : UInt32}, inv s → pc s = fn.entry.toNat + k →
    slice[k]? = some (.jmp tgt) → fn.entry.toNat ≤ tgt.toNat →
    MachPost pc mem get inv metaEq Steps fn s (tgt.toNat - fn.entry.toNat) (mem s) (get s)
private def MachStepMem {M : Type} (rd8 : M → UInt64 → UInt64 → Prop)
    (wr8 : M → UInt64 → UInt64 → M → Prop) (isAddMul : Bool) (bPtr oPtr mul : UInt64) (m : M)
    (j carry : UInt64) (m' : M) (carry' : UInt64) : Prop :=
  ∃ bv : UInt64, rd8 m (bPtr + (j <<< 3)) bv ∧
    if isAddMul then ∃ ov : UInt64, rd8 m (oPtr + (j <<< 3)) ov ∧
      let st := addMul1Step bv ov mul carry; wr8 m (oPtr + (j <<< 3)) st.1 m' ∧ carry' = st.2
    else let st := mul1Step bv mul carry; wr8 m (oPtr + (j <<< 3)) st.1 m' ∧ carry' = st.2
private def MachRunMem {M : Type} (rd8 : M → UInt64 → UInt64 → Prop)
    (wr8 : M → UInt64 → UInt64 → M → Prop) (isAddMul : Bool) (bPtr oPtr mul : UInt64) (m : M) :
    Nat → UInt64 → UInt64 → M → UInt64 → Prop
  | 0, _, carry, m', carry' => m' = m ∧ carry' = carry
  | n + 1, j, carry, m', carry' => ∃ m1 c1, MachStepMem rd8 wr8 isAddMul bPtr oPtr mul m j
      carry m1 c1 ∧ MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m1 n (j + 1) c1 m' carry'
section
variable {M : Type} {rd8 : M → UInt64 → UInt64 → Prop} {wr8 : M → UInt64 → UInt64 → M → Prop}
  {isAddMul : Bool} {bPtr oPtr mul : UInt64}
private theorem machRunMem_1 {m m' : M} {j carry c' : UInt64}
    (h : MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m 1 j carry m' c') :
    MachStepMem rd8 wr8 isAddMul bPtr oPtr mul m j carry m' c' := by
  rcases h with ⟨_, _, hs, rfl, rfl⟩; exact hs
private theorem machRunMem_add {m m' : M} {k1 k2 : Nat} {j carry c' : UInt64}
    (h : MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m (k1 + k2) j carry m' c') :
    ∃ m1 c1, MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m k1 j carry m1 c1 ∧
      MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m1 k2 (j + UInt64.ofNat k1) c1 m' c' := by
  induction k1 generalizing m j carry with
  | zero => exact ⟨m, carry, ⟨rfl, rfl⟩, by simpa [UInt64.add_zero] using h⟩
  | succ k ih =>
    rw [show k + 1 + k2 = (k + k2) + 1 by omega] at h; rcases h with ⟨m1, c1, hs1, hrem⟩
    obtain ⟨m2, c2, h1, h2⟩ := ih hrem; rw [u64_add_ofNat_step] at h2
    exact ⟨m2, c2, ⟨m1, c1, hs1, h1⟩, h2⟩
end
section
variable {S : Type} {get : S → Slot → UInt64}
private def LimbInvPres (get : S → Slot → UInt64) (d : AddMulDesc) (exitLive : Array Bool)
    (s0 s1 : S) (j lim bPtr oPtr mul : UInt64) : Prop :=
  get s1 d.sIdx = j ∧ get s1 d.sLim = lim ∧ get s1 d.sB = bPtr ∧ get s1 d.sO = oPtr ∧
  get s1 d.sMul = mul ∧ (∀ u : Slot, u ≠ d.sCarry → exitLive.getD u.toNat false = true →
    u ≠ d.sZero → get s1 u = get s0 u)
private theorem invPres_of_wr {ns : Nat} {d : AddMulDesc} {exitLive : Array Bool}
    {prev : List Slot} {l : AddMulLimbLay} {s0 s1 s2 : S} {j lim bPtr oPtr mul : UInt64}
    (hval : LimbValid ns d exitLive prev l)
    (hwr : ∀ u, get s2 u = get s1 u ∨ u ∈ limbWrittenSlots d.isAddMul l)
    (hp : LimbInvPres get d exitLive s0 s1 j lim bPtr oPtr mul) :
    LimbInvPres get d exitLive s0 s2 j lim bPtr oPtr mul := by
  have hnot : ∀ r, (∀ s' ∈ limbWrittenSlots d.isAddMul l, r ≠ s') → get s2 r = get s1 r :=
    fun r hr => (hwr r).resolve_right fun h => hr r h rfl
  have hw := hval.wr_ok
  refine ⟨(hnot _ fun _ s h => (hw _ s).2.1 h.symm).trans hp.1, (hnot _ fun _ s h =>
    (hw _ s).2.2.1 h.symm).trans hp.2.1, (hnot _ fun _ s h => (hw _ s).2.2.2.1 h.symm).trans
    hp.2.2.1, (hnot _ fun _ s h => (hw _ s).2.2.2.2.1 h.symm).trans hp.2.2.2.1, (hnot _ fun _ s h
    => (hw _ s).2.2.2.2.2.1 h.symm).trans hp.2.2.2.2.1, fun u huC hlv huZ => (hnot u fun _ s he =>
    (hw _ s).2.2.2.2.2.2.2.elim (fun h1 => huC (he.trans h1)) fun h2 => by
      rw [he, h2] at hlv; cases hlv).trans (hp.2.2.2.2.2 u huC hlv huZ)⟩
private theorem invPres_of_all_eq {d : AddMulDesc} {exitLive : Array Bool} {s0 s1 s2 : S}
    {j lim bPtr oPtr mul : UInt64} (hg : ∀ u, get s2 u = get s1 u)
    (hp : LimbInvPres get d exitLive s0 s1 j lim bPtr oPtr mul) :
    LimbInvPres get d exitLive s0 s2 j lim bPtr oPtr mul :=
  ⟨by rw [hg, hp.1], by rw [hg, hp.2.1], by rw [hg, hp.2.2.1], by rw [hg, hp.2.2.2.1],
   by rw [hg, hp.2.2.2.2.1], fun u hc hlv hz => by rw [hg, hp.2.2.2.2.2 u hc hlv hz]⟩
private theorem invPres_upd1 {ns : Nat} {d : AddMulDesc} {exitLive : Array Bool} {prev : List Slot}
    {l : AddMulLimbLay} {s0 s1 s2 : S} {d' : Slot} {v j lim bPtr oPtr mul : UInt64}
    (hval : LimbValid ns d exitLive prev l) (hm : d' ∈ limbWrittenSlots d.isAddMul l)
    (hg : ∀ u, get s2 u = if u = d' then v else get s1 u)
    (hp : LimbInvPres get d exitLive s0 s1 j lim bPtr oPtr mul) :
    LimbInvPres get d exitLive s0 s2 j lim bPtr oPtr mul :=
  invPres_of_wr hval (fun u => if h : u = d' then .inr (h ▸ hm) else .inl (by simp [hg, h])) hp
private theorem invPres_upd2 {ns : Nat} {d : AddMulDesc} {exitLive : Array Bool} {prev : List Slot}
    {l : AddMulLimbLay} {s0 s1 s2 : S} {d0 d1 : Slot} {v0 v1 j lim bPtr oPtr mul : UInt64}
    (hval : LimbValid ns d exitLive prev l) (hm0 : d0 ∈ limbWrittenSlots d.isAddMul l)
    (hm1 : d1 ∈ limbWrittenSlots d.isAddMul l)
    (hg : ∀ u, get s2 u = if u = d1 then v1 else if u = d0 then v0 else get s1 u)
    (hp : LimbInvPres get d exitLive s0 s1 j lim bPtr oPtr mul) :
    LimbInvPres get d exitLive s0 s2 j lim bPtr oPtr mul :=
  invPres_of_wr hval (fun u => if h1 : u = d1 then .inr (h1 ▸ hm1)
    else if h0 : u = d0 then .inr (h0 ▸ hm0) else .inl (by simp [hg, h1, h0])) hp
private theorem upd1_not_mem {prev : List Slot} {s0 s1 s2 : S} {d' : Slot} {v : UInt64}
    (hd : d' ∉ prev) (hg : ∀ u, get s2 u = if u = d' then v else get s1 u)
    (hp : ∀ u ∈ prev, get s1 u = get s0 u) : ∀ u ∈ prev, get s2 u = get s0 u :=
  fun u hu => by simp [hg, show u ≠ d' from fun h => hd (h ▸ hu), hp u hu]
private theorem upd2_not_mem {prev : List Slot} {s0 s1 s2 : S} {d0 d1 : Slot} {v0 v1 : UInt64}
    (hd0 : d0 ∉ prev) (hd1 : d1 ∉ prev)
    (hg : ∀ u, get s2 u = if u = d1 then v1 else if u = d0 then v0 else get s1 u)
    (hp : ∀ u ∈ prev, get s1 u = get s0 u) : ∀ u ∈ prev, get s2 u = get s0 u := fun u hu => by
  simp [hg, show u ≠ d0 from fun h => hd0 (h ▸ hu), show u ≠ d1 from fun h => hd1 (h ▸ hu), hp u hu]
private theorem upd2_pres_regs {d : AddMulDesc} {s s1 s2 : S} {d0 d1 : Slot} {v0 v1 : UInt64}
    (hn0 : slotNotInv d d0) (hn1 : slotNotInv d d1)
    (hg : ∀ u, get s2 u = if u = d1 then v1 else if u = d0 then v0 else get s1 u)
    (hp : get s1 d.sIdx = get s d.sIdx ∧ get s1 d.sLim = get s d.sLim ∧ get s1 d.sB = get s d.sB ∧
      get s1 d.sO = get s d.sO ∧ get s1 d.sMul = get s d.sMul ∧ get s1 d.sZero = get s d.sZero) :
    get s2 d.sIdx = get s d.sIdx ∧ get s2 d.sLim = get s d.sLim ∧ get s2 d.sB = get s d.sB ∧
      get s2 d.sO = get s d.sO ∧ get s2 d.sMul = get s d.sMul ∧ get s2 d.sZero = get s d.sZero :=
  ⟨by simp [hg, hn1.1.symm, hn0.1.symm, hp.1], by simp [hg, hn1.2.1.symm, hn0.2.1.symm, hp.2.1],
   by simp [hg, hn1.2.2.1.symm, hn0.2.2.1.symm, hp.2.2.1], by simp [hg, hn1.2.2.2.1.symm,
     hn0.2.2.2.1.symm, hp.2.2.2.1], by simp [hg, hn1.2.2.2.2.1.symm, hn0.2.2.2.2.1.symm,
     hp.2.2.2.2.1], by simp [hg, hn1.2.2.2.2.2.symm, hn0.2.2.2.2.2.symm, hp.2.2.2.2.2]⟩
end
private theorem limb_hoff_bnd {slice : Array Instr} {sIdx sB sO sMul sZero sCarry : Slot}
    {isAddMul : Bool} {off nextOff : Nat} {l : AddMulLimbLay} {cinW? : Option Slot}
    {cinA cinB : Slot} (hcode : LimbCodeSpec slice sIdx sB sO sMul sZero sCarry isAddMul off
      nextOff l cinW? cinA cinB) (hendLt : nextOff < slice.size) :
    let off0 := if l.m == 0 then off else off + 1
    let off1 := if l.zeroInitHere then off0 + 5 else off0 + 4
    off0 + 1 < slice.size ∧ off0 + 2 < slice.size ∧ off0 + 3 < slice.size ∧
    off0 + 4 < slice.size ∧ off1 + 1 < slice.size ∧ off1 + 2 < slice.size ∧
    off1 + 3 < slice.size ∧ (isAddMul = true → off1 + 4 < slice.size ∧ off1 + 5 < slice.size) := by
  have hnx := hcode.nextOff_eq
  cases hm : (l.m == 0) <;> cases hz : l.zeroInitHere <;> cases ha : isAddMul <;> (
    simp only [hm, hz, ha, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at hnx ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by first | exact fun h => False.elim h | exact fun _ => ⟨by omega, by omega⟩⟩)
section
variable {P : Prog} {fn : FnInfo} {slice : Array Instr} {S M : Type}
  (mach : AddMulMach P fn slice S M)
private abbrev LimbStepPost (exitLive : Array Bool) (d : AddMulDesc) (nextOff : Nat)
    (l : AddMulLimbLay) (s : S) (j lim bPtr oPtr mul carryNext : UInt64) (mNext : M) : Prop :=
  ∃ sE : S, mach.pc sE = fn.entry.toNat + nextOff ∧ mach.Steps s sE ∧ mach.mem sE = mNext ∧
    mach.inv sE ∧ mach.metaEq s sE ∧ LimbInvPres mach.get d exitLive s sE j lim bPtr oPtr mul ∧
    mach.get sE d.sZero = 0 ∧ (mach.get sE l.cA).toNat ≤ 1 ∧
    (d.isAddMul = true → (mach.get sE l.cB).toNat ≤ 1) ∧ carryNext.toNat =
      (mach.get sE l.hi).toNat + (mach.get sE l.cA).toNat +
        (if d.isAddMul then (mach.get sE l.cB).toNat else 0)
private abbrev LimbMCond (ns : Nat) (d : AddMulDesc) (prevCarries : List Slot)
    (l : AddMulLimbLay) (cinW? : Option Slot) (cinA cinB : Slot) (s : S)
    (hvPrev caPrev cbPrev : UInt64) : Prop :=
  if l.m == 0 then cinW? = none ∧ cinA = d.sZero ∧ cinB = d.sZero ∧
    prevCarries = [d.sCarry] ∧ hvPrev = mach.get s d.sCarry ∧ caPrev = 0 ∧ cbPrev = 0 ∧
    (l.zeroInitHere = true ∨ mach.get s d.sZero = 0)
  else ∃ wPrev, cinW? = some wPrev ∧ wPrev ∈ prevCarries ∧ cinA ∈ prevCarries ∧
    (d.isAddMul = true → cinB ∈ prevCarries) ∧
    (d.isAddMul = true → cinB = prevCarries.getD 2 d.sCarry) ∧
    wPrev.toNat < ns ∧ cinA.toNat < ns ∧ (d.isAddMul = true → cinB.toNat < ns) ∧
    hvPrev = mach.get s wPrev ∧ caPrev = mach.get s cinA ∧
    cbPrev = (if d.isAddMul then mach.get s cinB else 0) ∧
    l.zeroInitHere = false ∧ mach.get s d.sZero = 0
private theorem limb_front_steps {exitLive : Array Bool} {prevCarries : List Slot}
    {d : AddMulDesc} {off nextOff : Nat} {l : AddMulLimbLay} {cinW? : Option Slot}
    {cinA cinB : Slot} {s : S} {j lim bPtr oPtr mul hvPrev caPrev cbPrev bv : UInt64}
    (hreg : DescRegsOk fn.numSlots.toNat d) (hcode : LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul
      d.sZero d.sCarry d.isAddMul off nextOff l cinW? cinA cinB)
    (hvalid : LimbValid fn.numSlots.toNat d exitLive prevCarries l)
    (hzimpl : l.zeroInitHere = true → d.hasZeroInit = true)
    (hmcond : LimbMCond mach fn.numSlots.toNat d prevCarries l cinW? cinA cinB s hvPrev
      caPrev cbPrev) (hinv : mach.inv s) (hpc : mach.pc s = fn.entry.toNat + off)
    (hendLt : nextOff < slice.size) (hj : mach.get s d.sIdx = j) (hlim : mach.get s d.sLim = lim)
    (hb : mach.get s d.sB = bPtr) (ho : mach.get s d.sO = oPtr) (hmul : mach.get s d.sMul = mul)
    (hbvRd : mach.rd8 (mach.mem s) (bPtr + ((j + UInt64.ofNat l.m) <<< 3)) bv) :
    let off0 := if l.m == 0 then off else off + 1
    let off1 := if l.zeroInitHere then off0 + 5 else off0 + 4
    let pA := evalAddc 64 0xffffffffffffffff (bv * mul) hvPrev caPrev
    ∃ sG : S, mach.pc sG = fn.entry.toNat + (off1 + 2) ∧ mach.Steps s sG ∧
      mach.mem sG = mach.mem s ∧ mach.inv sG ∧ mach.metaEq s sG ∧
      LimbInvPres mach.get d exitLive s sG j lim bPtr oPtr mul ∧ mach.get sG d.sZero = 0 ∧
      mach.get sG l.loA = pA.1 ∧ mach.get sG l.cA = pA.2 ∧ mach.get sG l.hi = mulHi64 bv mul ∧
      mach.get sG l.dstAddr = oPtr + ((j + UInt64.ofNat l.m) <<< 3) ∧
      (d.isAddMul = true → mach.get sG cinB = cbPrev ∧ cinB.toNat < fn.numSlots.toNat ∧
        ∀ s' ∈ [l.loA, l.cA, l.dstAddr, l.ov], s' ≠ cinB) := by
  rcases limbWrittenSlots_mem d.isAddMul l with
    ⟨hJW, hTW, hBAW, hBVW, hLoW, hHiW, hLoAW, hcAW, hDstW, hAmW⟩
  have htmpOk := hvalid.wr_ok _ hTW; have hbAddrOk := hvalid.wr_ok _ hBAW
  have hbValOk := hvalid.wr_ok _ hBVW; have hloOk := hvalid.wr_ok _ hLoW
  have hhiOk := hvalid.wr_ok _ hHiW; have hloAOk := hvalid.wr_ok _ hLoAW
  have hcAOk := hvalid.wr_ok _ hcAW; have hdstOk := hvalid.wr_ok _ hDstW
  let jCur := j + UInt64.ofNat l.m; let off0 := if l.m == 0 then off else off + 1
  let off1 := if l.zeroInitHere then off0 + 5 else off0 + 4
  have hoffBnd := limb_hoff_bnd hcode hendLt
  have hpres0 : LimbInvPres mach.get d exitLive s s j lim bPtr oPtr mul :=
    ⟨hj, hlim, hb, ho, hmul, fun _ _ _ _ => rfl⟩
  obtain ⟨sA, hpcA, hstA, hmA, hiA, hmtA, hAtmp, hpA, hAz, hApc⟩ : ∃ sA : S,
      mach.pc sA = fn.entry.toNat + (off0 + 1) ∧ mach.Steps s sA ∧ mach.mem sA = mach.mem s ∧
      mach.inv sA ∧ mach.metaEq s sA ∧ mach.get sA l.tmpIdx = jCur <<< 3 ∧
      LimbInvPres mach.get d exitLive s sA j lim bPtr oPtr mul ∧
      mach.get sA d.sZero = mach.get s d.sZero ∧
      ∀ u ∈ prevCarries, mach.get sA u = mach.get s u := by
    have hhdr := hcode.m_hdr; have hshl := hcode.shl_eq; dsimp only at hhdr hshl
    by_cases hm0 : l.m = 0
    · have hm0b : (l.m == 0) = true := decide_eq_true hm0
      simp only [hm0b, ↓reduceIte] at hhdr hshl
      obtain ⟨sA, hpcA, hstA, hmA, hiA, hmtA, hgA⟩ := mach.step_shlI3 hinv hpc (hhdr ▸ hshl)
        (by simp [hm0b] at hoffBnd; exact hoffBnd.1) htmpOk.1 hreg.sIdx_lt
      exact ⟨sA, by simp [off0, hm0b, hpcA], hstA, hmA, hiA, hmtA,
        by simp [hgA, hj, jCur, hm0, UInt64.add_zero], invPres_upd1 hvalid hTW hgA hpres0,
        by simp [hgA, htmpOk.2.2.2.2.2.2.1.symm], upd1_not_mem hvalid.tmp_ne hgA fun _ _ => rfl⟩
    · have hm0b : (l.m == 0) = false := beq_false_of_ne hm0
      simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hhdr hshl
      have hjOk := hvalid.wr_ok _ (hJW hm0)
      obtain ⟨s0, hpc0, hst0, hm0e, hi0, hmt0, hg0⟩ := mach.step_addI hinv hpc hhdr.1
        (by simp [hm0b] at hoffBnd; omega) hjOk.1 hreg.sIdx_lt
      obtain ⟨sA, hpcA, hstA, hmA, hiA, hmtA, hgA⟩ := mach.step_shlI3 hi0 hpc0 hshl
        (by simp [hm0b] at hoffBnd; exact hoffBnd.1) htmpOk.1 hjOk.1
      exact ⟨sA, by simp [off0, hm0b, hpcA], mach.steps_trans hst0 hstA, hmA.trans hm0e, hiA,
        mach.meta_trans hmt0 hmtA, by simp [hgA, hg0, hj, jCur],
        invPres_upd1 hvalid hTW hgA (invPres_upd1 hvalid (hJW hm0) hg0 hpres0),
        by simp [hgA, hg0, htmpOk.2.2.2.2.2.2.1.symm, hjOk.2.2.2.2.2.2.1.symm],
        upd1_not_mem hvalid.tmp_ne hgA (upd1_not_mem (hvalid.j_ok hm0) hg0 fun _ _ => rfl)⟩
  obtain ⟨sB, hpcB, hstB, hmB, hiB, hmtB, hgB⟩ := mach.step_addM hiA hpcA hcode.addB_eq hoffBnd.2.1
    hbAddrOk.1 (by cases l.addBComm <;> simp [htmpOk.1, hreg.sB_lt])
    (by cases l.addBComm <;> simp [htmpOk.1, hreg.sB_lt])
  obtain ⟨sC, hpcC, hstC, hmC, hiC, hmtC, hgC⟩ := mach.step_ld8 hiB hpcB hcode.ldB_eq
    hoffBnd.2.2.1 hbValOk.1 hbAddrOk.1 (by
      rw [hmB, hmA, show mach.get sB l.bAddr = bPtr + (jCur <<< 3) by
        simp only [hgB, ↓reduceIte]; cases l.addBComm <;> simp [hpA.2.2.1, hAtmp]
        exact UInt64.add_comm _ _]; exact hbvRd)
  have hpC := invPres_upd1 hvalid hBVW hgC (invPres_upd1 hvalid hBAW hgB hpA)
  obtain ⟨sD, hpcD, hstD, hmD, hiD, hmtD, hgD⟩ := mach.step_umulw hiC hpcC hcode.umul_eq
    hoffBnd.2.2.2.1 hloOk.1 hhiOk.1 (by cases l.mulComm <;> simp [hbValOk.1, hreg.sMul_lt])
    (by cases l.mulComm <;> simp [hbValOk.1, hreg.sMul_lt])
  have hpD := invPres_upd2 hvalid hLoW hHiW hgD hpC
  have hCb : mach.get sC l.bVal = bv := by simp [hgC]
  have hDlo : mach.get sD l.lo = bv * mul := by
    simp only [hgD, hvalid.lo_hi_ne.1, ↓reduceIte]
    cases l.mulComm <;> simp [hCb, hpC.2.2.2.2.1]; exact UInt64.mul_comm _ _
  have hDhi : mach.get sD l.hi = mulHi64 bv mul := by
    simp only [hgD, ↓reduceIte]
    cases l.mulComm <;> simp [hCb, hpC.2.2.2.2.1]; exact mulHi64_comm _ _
  have hDtmp : mach.get sD l.tmpIdx = jCur <<< 3 := by simp [hgD,
    hvalid.lo_hi_ne.2.2.2.2.symm, hvalid.lo_hi_ne.2.2.2.1.symm, hgC, hvalid.bVal_ne.2.symm, hgB,
    hvalid.bAddr_ne.2.symm, hAtmp]
  have hDz : mach.get sD d.sZero = mach.get s d.sZero := by simp [hgD, hhiOk.2.2.2.2.2.2.1.symm,
    hloOk.2.2.2.2.2.2.1.symm, hgC, hbValOk.2.2.2.2.2.2.1.symm, hgB,
    hbAddrOk.2.2.2.2.2.2.1.symm, hAz]
  have hDpc := upd2_not_mem hvalid.lo_hi_ne.2.1 hvalid.lo_hi_ne.2.2.1 hgD
    (upd1_not_mem hvalid.bVal_ne.1 hgC (upd1_not_mem hvalid.bAddr_ne.1 hgB hApc))
  have hstAD := mach.steps_trans hstA (mach.steps_trans hstB (mach.steps_trans hstC hstD))
  have hmAD := hmD.trans (hmC.trans (hmB.trans hmA))
  have hmtAD := mach.meta_trans hmtA (mach.meta_trans hmtB (mach.meta_trans hmtC hmtD))
  obtain ⟨sE, hpcE, hstE, hmE, hiE, hmtE, hEtmp, hpE, hEz, hElo, hEhi, hEw, hEa, hEbPrev, hwLt,
      haLt, hbLt, hcinBNe⟩ : ∃ sE : S, mach.pc sE = fn.entry.toNat + off1 ∧ mach.Steps s sE ∧
      mach.mem sE = mach.mem s ∧ mach.inv sE ∧ mach.metaEq s sE ∧
      mach.get sE l.tmpIdx = jCur <<< 3 ∧
      LimbInvPres mach.get d exitLive s sE j lim bPtr oPtr mul ∧ mach.get sE d.sZero = 0 ∧
      mach.get sE l.lo = bv * mul ∧ mach.get sE l.hi = mulHi64 bv mul ∧
      mach.get sE (cinW?.getD d.sCarry) = hvPrev ∧ mach.get sE cinA = caPrev ∧
      (d.isAddMul = true → mach.get sE cinB = cbPrev) ∧ (cinW?.getD d.sCarry).toNat <
      fn.numSlots.toNat ∧ cinA.toNat < fn.numSlots.toNat ∧ (d.isAddMul = true → cinB.toNat <
      fn.numSlots.toNat) ∧ (d.isAddMul = true → ∀ s' ∈ [l.loA, l.cA, l.dstAddr, l.ov], s' ≠
      cinB) := by
    by_cases hm0 : l.m = 0
    · simp only [LimbMCond, beq_iff_eq.mpr hm0, ↓reduceIte] at hmcond
      rcases hmcond with ⟨rfl, rfl, rfl, rfl, rhv, rca, rcb, hzOr⟩
      have hcin : d.isAddMul = true → ∀ s' ∈ [l.loA, l.cA, l.dstAddr, l.ov], s' ≠ d.sZero :=
        fun hT s' hs => by rcases (by simpa using hs : s' = l.loA ∨ s' = l.cA ∨ s' = l.dstAddr ∨
          s' = l.ov) with rfl | rfl | rfl | rfl <;> simp [(hvalid.wr_ok _ (hAmW hT).1
          ).2.2.2.2.2.2.1, hloAOk.2.2.2.2.2.2.1, hcAOk.2.2.2.2.2.2.1, hdstOk.2.2.2.2.2.2.1]
      have hzc := hcode.zero_eq; by_cases hzh : l.zeroInitHere = true
      · simp only [hzh, ↓reduceIte] at hzc; have hzn := hreg.sZero_ne (hzimpl hzh)
        have hzV := hvalid.z_ne hzh
        obtain ⟨sE, hpcE, hstE, hmE, hiE, hmtE, hgE⟩ := mach.step_movI0 hiD hpcD hzc.2
          (by dsimp only [off1] at hoffBnd; simp only [hzh, ↓reduceIte] at hoffBnd; omega)
          hreg.sZero_lt
        exact ⟨sE, by simp [off1, hzh, hpcE], mach.steps_trans hstAD hstE, hmE.trans hmAD, hiE,
          mach.meta_trans hmtAD hmtE, by simp [hgE, hzV.2.1.symm, hDtmp], ⟨by simp [hgE,
          hreg.sIdx_ne.2.2.2.2.2, hpD.1], by simp [hgE, hzn.1.symm, hpD.2.1], by simp [hgE,
          hzn.2.1.symm, hpD.2.2.1], by simp [hgE, hzn.2.2.1.symm, hpD.2.2.2.1], by simp [hgE,
          hzn.2.2.2.symm, hpD.2.2.2.2.1], fun u huC hlv huZ => by simp [hgE, huZ,
          hpD.2.2.2.2.2 u huC hlv huZ]⟩, by simp [hgE], by simp [hgE, hzV.2.2.1.symm, hDlo],
          by simp [hgE, hzV.2.2.2.symm, hDhi], by simp [Option.getD, hgE, hreg.sCarry_ne.2.2.2.2.2,
          hDpc d.sCarry (by simp), rhv], by simp [hgE, rca], fun _ => by simp [hgE, rcb],
          hreg.sCarry_lt, hreg.sZero_lt, fun _ => hreg.sZero_lt, hcin⟩
      · have hzhF : l.zeroInitHere = false := Bool.eq_false_iff.mpr hzh
        rcases hzOr with hbad | hzEq; · rw [hbad] at hzhF; cases hzhF
        · exact ⟨sD, by simp [off1, hzhF, hpcD], hstAD, hmAD, hiD, hmtAD, hDtmp, hpD, hDz.trans
            hzEq, hDlo, hDhi, by simp [Option.getD, hDpc d.sCarry (by simp), rhv], by rw [rca, hDz,
            hzEq], fun _ => by rw [rcb, hDz, hzEq], hreg.sCarry_lt, hreg.sZero_lt, fun _ =>
            hreg.sZero_lt, hcin⟩
    · simp only [LimbMCond, beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte] at hmcond
      rcases hmcond with ⟨wP, rcW, hwIn, haIn, hbIn, hcBeq, hwLt, haLt, hbLt, rhv, rca, rcb,
        hzhF, hzEq⟩; subst rcW
      refine ⟨sD, by simp [off1, hzhF, hpcD], hstAD, hmAD, hiD, hmtAD, hDtmp, hpD, hDz.trans hzEq,
        hDlo, hDhi, by simp [Option.getD, hDpc wP hwIn, rhv], (hDpc cinA haIn).trans rca.symm,
        fun hT => by rw [hDpc cinB (hbIn hT), rcb]; simp [hT], hwLt, haLt, hbLt,
        fun hT s' hs' => ?_⟩
      have haNe := hvalid.addcA_ne.2.2.2.2.2 hT hm0; have hdNe := hvalid.dst_ne.2.2.2 hT hm0
      have hoNe := (hvalid.addmul_ne hT).2.2.2.2.1 hm0; rw [← hcBeq hT] at haNe hdNe hoNe
      rcases (by simpa using hs' : s' = l.loA ∨ s' = l.cA ∨ s' = l.dstAddr ∨ s' = l.ov) with
        rfl | rfl | rfl | rfl <;> simp [haNe.1, haNe.2, hdNe, hoNe]
  have haddcA_c := hcode.addcA_eq; dsimp only at haddcA_c
  let pA := evalAddc 64 0xffffffffffffffff (bv * mul) hvPrev caPrev
  obtain ⟨sF, hpcF, hstF, hmF, hiF, hmtF, hgF⟩ := mach.step_addc hiE hpcE haddcA_c
    hoffBnd.2.2.2.2.1 hloAOk.1 hcAOk.1 (by cases l.addcAComm <;> simp [hloOk.1, hwLt])
    (by cases l.addcAComm <;> simp [hloOk.1, hwLt]) haLt
  have hpF := invPres_upd2 hvalid hLoAW hcAW hgF hpE
  have hpAEq : evalAddc 64 0xffffffffffffffff (mach.get sE (if l.addcAComm then cinW?.getD d.sCarry
      else l.lo)) (mach.get sE (if l.addcAComm then l.lo else cinW?.getD d.sCarry))
      (mach.get sE cinA) = pA := by
    dsimp only [pA]; cases l.addcAComm <;> simp [hEa, hElo, hEw]; exact evalAddc64_comm _ _ _
  obtain ⟨sG, hpcG, hstG, hmG, hiG, hmtG, hgG⟩ := mach.step_addM hiF hpcF hcode.addO_eq
    hoffBnd.2.2.2.2.2.1 hdstOk.1 (by cases l.addOComm <;> simp [htmpOk.1, hreg.sO_lt])
    (by cases l.addOComm <;> simp [htmpOk.1, hreg.sO_lt])
  refine ⟨sG, hpcG, mach.steps_trans hstE (mach.steps_trans hstF hstG), hmG.trans (hmF.trans hmE),
    hiG, mach.meta_trans hmtE (mach.meta_trans hmtF hmtG), invPres_upd1 hvalid hDstW hgG hpF,
    (by simp [hgG, hdstOk.2.2.2.2.2.2.1.symm, hgF, hcAOk.2.2.2.2.2.2.1.symm,
      hloAOk.2.2.2.2.2.2.1.symm, hEz]),
    (by simp [hgG, hvalid.dst_ne.1.symm, hgF, hvalid.addcA_ne.1, hpAEq]; rfl),
    (by simp [hgG, hvalid.dst_ne.2.2.1.symm, hgF, hpAEq]; rfl),
    (by simp [hgG, hvalid.dst_ne.2.1.symm, hgF, hvalid.addcA_ne.2.2.2.2.1.symm,
      hvalid.addcA_ne.2.2.2.1.symm, hEhi]),
    by
      simp only [hgG, ↓reduceIte]; cases l.addOComm <;> simp [hpF.2.2.2.1, hgF,
        hvalid.addcA_ne.2.2.1.symm, hvalid.addcA_ne.2.1.symm, hEtmp, jCur]
      exact UInt64.add_comm _ _,
    fun hT => ⟨by simp [hgG, ((hcinBNe hT) l.dstAddr (by simp)).symm, hgF,
      ((hcinBNe hT) l.cA (by simp)).symm, ((hcinBNe hT) l.loA (by simp)).symm, hEbPrev hT],
      hbLt hT, hcinBNe hT⟩⟩
private theorem limb_mach_steps {exitLive : Array Bool} {prevCarries : List Slot} {d : AddMulDesc}
    {off nextOff : Nat} {l : AddMulLimbLay} {cinW? : Option Slot} {cinA cinB : Slot} {s : S}
    {j lim bPtr oPtr mul carry hvPrev caPrev cbPrev carryNext : UInt64} {mNext : M}
    (hreg : DescRegsOk fn.numSlots.toNat d) (hcode : LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul
      d.sZero d.sCarry d.isAddMul off nextOff l cinW? cinA cinB)
    (hvalid : LimbValid fn.numSlots.toNat d exitLive prevCarries l)
    (hzimpl : l.zeroInitHere = true → d.hasZeroInit = true)
    (hmcond : LimbMCond mach fn.numSlots.toNat d prevCarries l cinW? cinA cinB s hvPrev caPrev
      cbPrev) (hcaBnd : caPrev.toNat ≤ 1) (hcbBnd : d.isAddMul = true → cbPrev.toNat ≤ 1)
    (hcar : carry.toNat = hvPrev.toNat + caPrev.toNat + (if d.isAddMul then cbPrev.toNat else 0))
    (hinv : mach.inv s) (hpc : mach.pc s = fn.entry.toNat + off) (hendLt : nextOff < slice.size)
    (hj : mach.get s d.sIdx = j) (hlim : mach.get s d.sLim = lim) (hb : mach.get s d.sB = bPtr)
    (ho : mach.get s d.sO = oPtr) (hmul : mach.get s d.sMul = mul)
    (hstepM : MachStepMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul (mach.mem s)
      (j + UInt64.ofNat l.m) carry mNext carryNext) :
    LimbStepPost mach exitLive d nextOff l s j lim bPtr oPtr mul carryNext mNext := by
  have hwrM := limbWrittenSlots_mem d.isAddMul l; have hoffBnd := limb_hoff_bnd hcode hendLt
  have hloAOk := hvalid.wr_ok _ hwrM.2.2.2.2.2.2.1
  have hdstOk := hvalid.wr_ok _ hwrM.2.2.2.2.2.2.2.2.1; rcases hstepM with ⟨bv, hbvRd, hstepM'⟩
  obtain ⟨sG, hpcG, hstEG, hmEG, hiG, hmtEG, hpG, hGz, hGloA, hGcA, hGhi, hGdst, hGcin⟩ :=
    limb_front_steps mach hreg hcode hvalid hzimpl hmcond hinv hpc hendLt hj hlim hb ho hmul hbvRd
  let pA := evalAddc 64 0xffffffffffffffff (bv * mul) hvPrev caPrev
  let jCur := j + UInt64.ofNat l.m; let hi := mulHi64 bv mul
  have hstore := hcode.store_eq; dsimp only at hstore; by_cases hadd : d.isAddMul = true
  · simp only [hadd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstepM' hstore
    rcases hstepM' with ⟨ov, hovRd, hwrO, hcarN⟩; rcases hstore with ⟨hldO_c, haddcB_c, hstO_c, hnx⟩
    have hbn := hoffBnd.2.2.2.2.2.2.2 hadd; have hwrAm := hwrM.2.2.2.2.2.2.2.2.2 hadd
    have hovOk := hvalid.wr_ok _ hwrAm.1; have hsumOk := hvalid.wr_ok _ hwrAm.2.1
    have hcBOk := hvalid.wr_ok _ hwrAm.2.2; obtain ⟨hGbPrev, hcinBLt, hcinBNe⟩ := hGcin hadd
    rcases hvalid.addmul_ne hadd with ⟨hOD, hOA, hOH, hOC, _, hSC, hSD, hCD, hSH, hCH, hSA, hCA⟩
    obtain ⟨sH, hpcH, hstH, hmH, hiH, hmtH, hgH⟩ := mach.step_ld8 hiG hpcG hldO_c
      hoffBnd.2.2.2.2.2.2.1 hovOk.1 hdstOk.1 (by rw [hmEG, hGdst]; exact hovRd)
    let pB := evalAddc 64 0xffffffffffffffff ov pA.1 cbPrev
    obtain ⟨sI, hpcI, hstI, hmI, hiI, hmtI, hgI⟩ := mach.step_addc hiH hpcH haddcB_c hbn.1
      hsumOk.1 hcBOk.1 (by cases l.addcBComm <;> simp [hloAOk.1, hovOk.1])
      (by cases l.addcBComm <;> simp [hloAOk.1, hovOk.1]) hcinBLt
    have hpBEq : evalAddc 64 0xffffffffffffffff (mach.get sH (if l.addcBComm then l.loA else l.ov))
        (mach.get sH (if l.addcBComm then l.ov else l.loA)) (mach.get sH cinB) = pB := by
      dsimp only [pB, pA]; cases l.addcBComm <;> simp [hgH, (hcinBNe l.ov (by simp)).symm,
        hGbPrev, hOA.symm, hGloA]; exact evalAddc64_comm _ _ _
    have hIcA : mach.get sI l.cA = pA.2 := by
      dsimp only [pA]; simp [hgI, hCA.symm, hSA.symm, hgH, hOC.symm, hGcA]
    have hsplit := addMul1Step_split hcaBnd (hcbBnd hadd) (bv := bv) (ov := ov) (mul := mul)
      (by simpa [hadd] using hcar)
    obtain ⟨sJ, hpcJ, hstJ, hmJ, hiJ, hmtJ, hgJ⟩ := mach.step_st8 hiI hpcI hstO_c hbn.2 hsumOk.1
      hdstOk.1 (by rw [hmI.trans (hmH.trans hmEG), show mach.get sI l.dstAddr = oPtr + (jCur <<< 3)
        from by dsimp only [jCur]; simp [hgI, hCD.symm, hSD.symm, hgH, hOD.symm, hGdst],
        show mach.get sI l.sum = pB.1 from by simp [hgI, hSC, hpBEq], hsplit.1]; exact hwrO)
    refine ⟨sJ, hnx ▸ hpcJ, mach.steps_trans hstEG (mach.steps_trans hstH (mach.steps_trans hstI
      hstJ)), hmJ, hiJ, mach.meta_trans hmtEG (mach.meta_trans hmtH (mach.meta_trans hmtI hmtJ)),
      invPres_of_all_eq hgJ (invPres_upd2 hvalid hwrAm.2.1 hwrAm.2.2 hgI (invPres_upd1 hvalid
        hwrAm.1 hgH hpG)), by simp [hgJ, hgI, hcBOk.2.2.2.2.2.2.1.symm,
        hsumOk.2.2.2.2.2.2.1.symm, hgH, hovOk.2.2.2.2.2.2.1.symm, hGz], by rw [hgJ, hIcA]; exact
        hsplit.2.1, fun _ => by simp [hgJ, hgI, hpBEq]; exact hsplit.2.2.1, ?_⟩
    rw [hcarN, show mach.get sJ l.hi = hi by simp [hi, hgJ, hgI, hCH.symm, hSH.symm, hgH, hOH.symm,
      hGhi], show mach.get sJ l.cA = pA.2 by rw [hgJ, hIcA],
      show mach.get sJ l.cB = pB.2 by simp [hgJ, hgI, hpBEq], hadd]; simp [hsplit.2.2.2]; rfl
  · have haddF : d.isAddMul = false := Bool.eq_false_iff.mpr hadd
    simp only [haddF, Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hstepM' hstore
    rcases hstepM' with ⟨hwrO, hcarN⟩; rcases hstore with ⟨hstO_c, hnx, _⟩
    have hsplit := mul1Step_split hcaBnd (bv := bv) (mul := mul) (by simpa [haddF] using hcar)
    obtain ⟨sH, hpcH, hstH, hmH, hiH, hmtH, hgH⟩ := mach.step_st8 hiG hpcG hstO_c
      hoffBnd.2.2.2.2.2.2.1 hloAOk.1 hdstOk.1 (by rw [hmEG, hGdst, hGloA, hsplit.1]; exact hwrO)
    refine ⟨sH, hnx ▸ hpcH, mach.steps_trans hstEG hstH, hmH, hiH, mach.meta_trans hmtEG hmtH,
      invPres_of_all_eq hgH hpG, by rw [hgH]; exact hGz, by rw [hgH, hGcA]; exact hsplit.2.1,
      fun h => absurd h hadd, by rw [hcarN, show mach.get sH l.hi = hi by rw [hgH, hGhi],
        show mach.get sH l.cA = pA.2 by rw [hgH, hGcA], haddF]; simp [hsplit.2.2]; rfl⟩
end
private theorem fold_lt_slice {fnEntry hdr foldOff : Nat} {slice : Array Instr}
    {arch : AddMulMatchArch} {unroll4 : Bool} {sLim tFold deadC1 deadC2 : Slot}
    {foldCarrySwap fold1Comm fold2Comm : Bool} {bodyLen exitOff : Nat} {hasJmp : Bool}
    (hhl : hdr < foldOff) (hfl : FoldLatchSpec fnEntry slice hdr foldOff arch unroll4 sLim tFold
      deadC1 deadC2 foldCarrySwap fold1Comm fold2Comm bodyLen exitOff hasJmp) :
    foldOff + (if arch.isAddMul then 2 else 1) < slice.size ∧
    (foldOff + (if arch.isAddMul then 2 else 1)) + (if unroll4 then 2 else 1) < slice.size := by
  have hl := hfl.latch_eq; have he := hfl.exit_eq; dsimp only at hl he
  have haLt : hdr + bodyLen < slice.size := by
    by_cases hj : hasJmp = true <;> simp only [hj, Bool.false_eq_true, ↓reduceIte] at he
    · exact lt_size_of_getElem?_some he.2.choose_spec.2.2.2
    · exact he.2.1
  cases ha : arch.isAddMul <;> cases hu : unroll4 <;>
    simp only [ha, hu, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hl ⊢ <;>
    omega
section
variable {P : Prog} {fn : FnInfo} {slice : Array Instr} {S M : Type}
  (mach : AddMulMach P fn slice S M)
private theorem evalAddc64_comm0_fst {s : S} {comm : Bool} {x z : Slot} {vc : UInt64}
    (hz : mach.get s z = 0) :
    (evalAddc 64 0xffffffffffffffff (mach.get s (if comm then z else x))
      (mach.get s (if comm then x else z)) vc).1 =
    (evalAddc 64 0xffffffffffffffff (mach.get s x) 0 vc).1 := by
  cases comm <;> simp [hz]; exact congrArg Prod.fst (evalAddc64_comm _ _ _)
private theorem fold_mach_steps {liveIn : Array (Array Bool)} {d : AddMulDesc}
    {lay : AddMulLayout} {hdr foldOff : Nat} {archF : AddMulMatchArch} {cLast : List Slot}
    {s : S} {carryOut : UInt64} (harch : ArchEqDesc archF d)
    (hfl : FoldLatchSpec fn.entry.toNat slice hdr foldOff archF d.unroll4 d.sLim lay.tFold
      lay.deadC1 lay.deadC2 lay.foldCarrySwap lay.fold1Comm lay.fold2Comm lay.loopBodyLen d.exitOff
      lay.hasJmp) (hFv : FoldValid fn.numSlots.toNat d (liveIn.getD d.exitOff #[]) cLast lay)
    (hreg : DescRegsOk fn.numSlots.toNat d) (hhiLt : archF.hiPrev.toNat < fn.numSlots.toNat)
    (hcALt : archF.cAPrev.toNat < fn.numSlots.toNat)
    (hcBLt : d.isAddMul = true → archF.cBPrev.toNat < fn.numSlots.toNat)
    (hc2Eq : d.isAddMul = true → (if lay.foldCarrySwap then cLast.getD 1 0 else cLast.getD 2 0) =
      (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev)) (hinv : mach.inv s)
    (hpc : mach.pc s = fn.entry.toNat + foldOff)
    (hfBnd : foldOff + (if d.isAddMul then 2 else 1) < slice.size) (hsz0 : mach.get s d.sZero = 0)
    (hcaBnd : (mach.get s archF.cAPrev).toNat ≤ 1)
    (hcbBnd : d.isAddMul = true → (mach.get s archF.cBPrev).toNat ≤ 1)
    (hcar : carryOut.toNat = (mach.get s archF.hiPrev).toNat + (mach.get s archF.cAPrev).toNat +
      (if d.isAddMul then (mach.get s archF.cBPrev).toNat else 0)) :
    ∃ s' : S, mach.pc s' = fn.entry.toNat + (foldOff + if d.isAddMul then 2 else 1) ∧
      mach.Steps s s' ∧ mach.mem s' = mach.mem s ∧ mach.inv s' ∧ mach.metaEq s s' ∧
      mach.get s' d.sCarry = carryOut ∧ mach.get s' d.sZero = 0 ∧ mach.get s' d.sIdx =
      mach.get s d.sIdx ∧ mach.get s' d.sLim = mach.get s d.sLim ∧ mach.get s' d.sB =
      mach.get s d.sB ∧ mach.get s' d.sO = mach.get s d.sO ∧ mach.get s' d.sMul = mach.get s d.sMul
      ∧ (∀ u : Slot, u ≠ d.sCarry → (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
        u ≠ d.sZero → mach.get s' u = mach.get s u) := by
  dsimp only [ArchEqDesc] at harch; have hfe := hfl.fold_eq; have hok := hFv
  dsimp only [FoldValid] at hfe hok
  rw [harch.2.2.2.2.1, harch.2.2.2.2.2.1, harch.2.2.2.2.2.2.1] at hfe
  by_cases had : d.isAddMul = true
  · simp only [had, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfe hok hfBnd
    rcases hok with ⟨htLt, hd1Lt, hd2Lt, hd1Nt, htNc2, hd1Nc2, htNinv, hd1Ninv, hd2Nc, hd2Ninv,
      htfLive, hd1Dead, hd2Dead⟩; rw [hc2Eq had] at htNc2 hd1Nc2
    obtain ⟨s1, hpc1, hst1, hm1, hi1, hmt1, hg1⟩ := mach.step_addc hinv hpc hfe.2.1 (by omega) htLt
      hd1Lt (by cases lay.fold1Comm <;> simp [hhiLt, hreg.sZero_lt])
      (by cases lay.fold1Comm <;> simp [hhiLt, hreg.sZero_lt]) (by cases lay.foldCarrySwap <;>
        simp [hcALt, hcBLt had])
    have hs1r := upd2_pres_regs htNinv hd1Ninv hg1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    let c1 := mach.get s (if lay.foldCarrySwap then archF.cBPrev else archF.cAPrev)
    let c2 := mach.get s (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev)
    have htf1 : mach.get s1 lay.tFold =
        (evalAddc 64 0xffffffffffffffff (mach.get s archF.hiPrev) 0 c1).1 := by
      simp only [hg1, hd1Nt.symm, ↓reduceIte]; exact evalAddc64_comm0_fst mach hsz0
    obtain ⟨s2, hpc2, hst2, hm2, hi2, hmt2, hg2⟩ := mach.step_addc hi1 hpc1 hfe.2.2 hfBnd
      hreg.sCarry_lt hd2Lt (by cases lay.fold2Comm <;> simp [htLt, hreg.sZero_lt])
      (by cases lay.fold2Comm <;> simp [htLt, hreg.sZero_lt]) (by cases lay.foldCarrySwap <;>
        simp [hcALt, hcBLt had])
    have hs2r := upd2_pres_regs hreg.sCarry_ne hd2Ninv hg2 hs1r
    have hsz2 : mach.get s1 (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev) = c2 := by
      simp [hg1, hd1Nc2.symm, htNc2.symm, c2]
    have hs2c : mach.get s2 d.sCarry = carryOut := by
      simp only [hg2, hd2Nc.symm, ↓reduceIte]; rw [hsz2]
      rw [evalAddc64_comm0_fst mach (hs1r.2.2.2.2.2.trans hsz0), htf1]
      exact fold2_exact (by cases h : lay.foldCarrySwap <;> simp [c1, h, hcaBnd, hcbBnd had])
        (by cases h : lay.foldCarrySwap <;> simp [c2, h, hcaBnd, hcbBnd had]) (by cases hsw :
          lay.foldCarrySwap <;> simp only [c1, c2, hsw, ↓reduceIte, Bool.false_eq_true] <;>
          (rw [hcar]; simp [had]; try omega))
    refine ⟨s2, by simpa [had] using hpc2, mach.steps_trans hst1 hst2, hm2.trans hm1, hi2,
      mach.meta_trans hmt1 hmt2, hs2c, hs2r.2.2.2.2.2.trans hsz0, hs2r.1, hs2r.2.1, hs2r.2.2.1,
      hs2r.2.2.2.1, hs2r.2.2.2.2.1, fun u huC hlv _ => ?_⟩
    have hu2 : u ≠ lay.deadC2 := fun h => by rw [h, hd2Dead] at hlv; cases hlv
    have hu1 : u ≠ lay.deadC1 := fun h => by rw [h, hd1Dead] at hlv; cases hlv
    have hut : u ≠ lay.tFold := fun h => by
      rcases htfLive with htf | htd; exact huC (h.trans htf); rw [h, htd] at hlv; cases hlv
    simp [hg2, hu2, huC, hg1, hu1, hut]
  · have hadf : d.isAddMul = false := Bool.eq_false_iff.mpr had
    simp only [hadf, Bool.not_false, ↓reduceIte] at hfe hok hfBnd
    rcases hok with ⟨hd1Lt, hd1Nc, hd1Ninv, hd1Dead⟩
    obtain ⟨s1, hpc1, hst1, hm1, hi1, hmt1, hg1⟩ := mach.step_addc hinv hpc hfe.2 hfBnd
      hreg.sCarry_lt hd1Lt (by cases lay.fold1Comm <;> simp [hhiLt, hreg.sZero_lt])
      (by cases lay.fold1Comm <;> simp [hhiLt, hreg.sZero_lt]) hcALt
    have hs1r := upd2_pres_regs hreg.sCarry_ne hd1Ninv hg1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨s1, by simpa [hadf] using hpc1, hst1, hm1, hi1, hmt1, ?_, hs1r.2.2.2.2.2.trans hsz0,
      hs1r.1, hs1r.2.1, hs1r.2.2.1, hs1r.2.2.2.1, hs1r.2.2.2.2.1, fun u huC hlv _ => by
        have hu1 : u ≠ lay.deadC1 := fun h => by rw [h, hd1Dead] at hlv; cases hlv
        simp [hg1, hu1, huC]⟩
    simp only [hg1, hd1Nc.symm, ↓reduceIte]
    rw [evalAddc64_comm0_fst mach hsz0]; exact fold1_exact hcaBnd (by rw [hcar, hadf]; simp)
private theorem latch_mach_step {d : AddMulDesc} {lay : AddMulLayout} {hdr foldOff : Nat}
    {archF : AddMulMatchArch} {s : S} (harch : archF.sIdx = d.sIdx ∧ archF.isAddMul = d.isAddMul)
    (hfl : FoldLatchSpec fn.entry.toNat slice hdr foldOff archF d.unroll4 d.sLim lay.tFold
      lay.deadC1 lay.deadC2 lay.foldCarrySwap lay.fold1Comm lay.fold2Comm lay.loopBodyLen d.exitOff
      lay.hasJmp) (hsIdxLt : d.sIdx.toNat < fn.numSlots.toNat)
    (hsLimLt : d.sLim.toNat < fn.numSlots.toNat) (hsIdxNeLim : d.sIdx ≠ d.sLim)
    (hhdrLtFold : hdr < foldOff) (hinv : mach.inv s)
    (hpc : mach.pc s = fn.entry.toNat + (foldOff + if d.isAddMul then 2 else 1))
    (hlBnd : (foldOff + if d.isAddMul then 2 else 1) + (if d.unroll4 then 2 else 1) < slice.size) :
    let jNext := mach.get s d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1)
    ∃ s' : S, mach.Steps s s' ∧ mach.mem s' = mach.mem s ∧ mach.inv s' ∧ mach.metaEq s s' ∧
      mach.pc s' = fn.entry.toNat + (if jNext < mach.get s d.sLim then hdr else d.exitOff) ∧
      (∀ u : Slot, mach.get s' u = if u = d.sIdx then jNext else mach.get s u) := by
  dsimp only; let latchOff := if !archF.isAddMul then foldOff + 1 else foldOff + 2
  let afterOff := latchOff + if d.unroll4 then 2 else 1
  rw [show foldOff + (if d.isAddMul then 2 else 1) = latchOff from by
    dsimp only [latchOff]; rw [harch.2]; cases d.isAddMul <;> rfl] at hpc hlBnd
  have hl := hfl.latch_eq; have he := hfl.exit_eq; dsimp only at hl he; rw [harch.1] at hl
  have hlatGe : hdr ≤ latchOff := by dsimp only [latchOff]; cases archF.isAddMul <;> simp <;> omega
  rw [show hdr + lay.loopBodyLen = afterOff from by
    dsimp only [latchOff, afterOff] at hlatGe ⊢
    cases ha : archF.isAddMul <;> cases hu : d.unroll4 <;> simp only [ha, hu, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hl ⊢ <;> rw [hl.2.1] <;> omega] at he
  obtain ⟨s1, hst1, hm1, hi1, hmt1, hpc1, hg1⟩ : ∃ s1 : S, mach.Steps s s1 ∧
      mach.mem s1 = mach.mem s ∧ mach.inv s1 ∧ mach.metaEq s s1 ∧ mach.pc s1 = fn.entry.toNat +
        (if mach.get s d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1) < mach.get s d.sLim
          then hdr else afterOff) ∧ (∀ u : Slot, mach.get s1 u = if u = d.sIdx then
          mach.get s d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1) else mach.get s u) := by
    by_cases hu : d.unroll4 = true
    · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl hlBnd ⊢
      obtain ⟨_, _, haddI, _, hbGe, hbDiff, hjult⟩ := hl
      obtain ⟨sA, hpcA, hstA, hmA, hiA, hmtA, hgA⟩ := mach.step_addI hinv hpc haddI (by omega)
        hsIdxLt hsIdxLt
      obtain ⟨sB, hpcB, hstB, hmB, hiB, hmtB, hgB⟩ := mach.step_jult hiA hpcA hjult hlBnd hbGe
        hsIdxLt hsLimLt
      refine ⟨sB, mach.steps_trans hstA hstB, hmB.trans hmA, hiB, mach.meta_trans hmtA hmtB,
        by rw [hpcB, show mach.get sA d.sLim = mach.get s d.sLim by simp [hgA, hsIdxNeLim.symm],
          show mach.get sA d.sIdx = mach.get s d.sIdx + 4 by simp [hgA], show UInt64.ofNat 4 = 4
          from rfl, hbDiff]; split <;> simp [afterOff, latchOff, hu], fun u => by simp [hgB, hgA]⟩
    · have huf : d.unroll4 = false := Bool.eq_false_iff.mpr hu
      simp only [huf, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hl hlBnd ⊢
      obtain ⟨_, _, _, hbGe, hbDiff, hinc⟩ := hl
      obtain ⟨s1, hpc1, hst1, hm1, hi1, hmt1, hg1⟩ := mach.step_incjlt hinv hpc hinc hlBnd hbGe
        hsIdxLt hsLimLt hsIdxNeLim
      refine ⟨s1, hst1, hm1, hi1, hmt1, by
        rw [hpc1, show UInt64.ofNat 1 = 1 from rfl, hbDiff]; split <;> simp [afterOff, latchOff,
          huf], fun u => by simp [hg1]⟩
  by_cases hjmp : lay.hasJmp = true
  · simp only [hjmp, ↓reduceIte] at he; obtain ⟨_, _, heGe, heDiff, _, hjmpC⟩ := he
    by_cases hlt : mach.get s d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1) < mach.get s d.sLim
    · simp only [hlt, ↓reduceIte] at hpc1 ⊢; exact ⟨s1, hst1, hm1, hi1, hmt1, hpc1, hg1⟩
    · simp only [hlt, ↓reduceIte] at hpc1
      obtain ⟨s2, hpc2, hst2, hm2, hi2, hmt2, hg2⟩ := mach.step_jmp hi1 hpc1 hjmpC heGe
      exact ⟨s2, mach.steps_trans hst1 hst2, hm2.trans hm1, hi2, mach.meta_trans hmt1 hmt2,
        by simp [hlt, hpc2, heDiff], fun u => by rw [hg2, hg1]⟩
  · simp only [Bool.eq_false_iff.mpr hjmp, Bool.false_eq_true, ↓reduceIte] at he
    rw [he.2.2]; exact ⟨s1, hst1, hm1, hi1, hmt1, hpc1, hg1⟩
private def LoopStateInv (d : AddMulDesc) (exitLive : Array Bool) (s0 s : S)
    (j lim bPtr oPtr mul carry : UInt64) : Prop :=
  mach.inv s ∧ mach.pc s = fn.entry.toNat + d.headerOff ∧ mach.metaEq s0 s ∧
  mach.get s d.sIdx = j ∧ mach.get s d.sLim = lim ∧ mach.get s d.sB = bPtr ∧
  mach.get s d.sO = oPtr ∧ mach.get s d.sMul = mul ∧ mach.get s d.sCarry = carry ∧
  (d.hasZeroInit = true ∨ mach.get s d.sZero = 0) ∧ (∀ u : Slot, u ≠ d.sCarry →
    exitLive.getD u.toNat false = true → (d.hasZeroInit = true → u ≠ d.sZero) →
    u ≠ d.sIdx → mach.get s u = mach.get s0 u)
private abbrev LoopStepPost (d : AddMulDesc) (exitLive : Array Bool) (s0 sStart : S)
    (nextOff : Nat) (jNext lim bPtr oPtr mul carryNext : UInt64) (mNext : M) : Prop :=
  ∃ s' : S, mach.Steps sStart s' ∧ mach.mem s' = mNext ∧ mach.inv s' ∧ mach.metaEq s0 s' ∧
    mach.pc s' = fn.entry.toNat + nextOff ∧ mach.get s' d.sIdx = jNext ∧
    mach.get s' d.sLim = lim ∧ mach.get s' d.sB = bPtr ∧ mach.get s' d.sO = oPtr ∧
    mach.get s' d.sMul = mul ∧ mach.get s' d.sCarry = carryNext ∧ mach.get s' d.sZero = 0 ∧
    (∀ u : Slot, u ≠ d.sCarry → exitLive.getD u.toNat false = true →
      (d.hasZeroInit = true → u ≠ d.sZero) → u ≠ d.sIdx → mach.get s' u = mach.get s0 u)
private theorem invPres_trans {S : Type} {get : S → Slot → UInt64} {d : AddMulDesc}
    {exitLive : Array Bool} {s0 s1 s2 : S} {j lim bPtr oPtr mul : UInt64}
    (h1 : LimbInvPres get d exitLive s0 s1 j lim bPtr oPtr mul)
    (h2 : LimbInvPres get d exitLive s1 s2 j lim bPtr oPtr mul) :
    LimbInvPres get d exitLive s0 s2 j lim bPtr oPtr mul :=
  ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
    fun u hc hlv hz => (h2.2.2.2.2.2 u hc hlv hz).trans (h1.2.2.2.2.2 u hc hlv hz)⟩
section
variable {liveIn : Array (Array Bool)} {d : AddMulDesc} {lay : AddMulLayout}
  {off1 foldOff : Nat} {arch0 archF : AddMulMatchArch} {cLast : List Slot}
  (hcon : AddMulContract fn.numSlots.toNat fn.entry.toNat slice liveIn d lay off1 foldOff
    arch0 archF cLast)
include hcon
private theorem fold_latch_loop_tail {s0 sStart sB : S}
    {j jNext lim bPtr oPtr mul carryNext : UInt64} {mNext : M} {lLast : AddMulLimbLay}
    {cPrev : List Slot} (hlv : LimbValid fn.numSlots.toNat d (liveIn.getD d.exitOff #[])
      cPrev lLast) (haHi : archF.hiPrev = lLast.hi) (haCA : archF.cAPrev = lLast.cA)
    (haCB : d.isAddMul = true → archF.cBPrev = lLast.cB) (hcLast : d.isAddMul = true →
      (if lay.foldCarrySwap then cLast.getD 1 0 else cLast.getD 2 0) =
      (if lay.foldCarrySwap then archF.cAPrev else archF.cBPrev)) (hmt0 : mach.metaEq s0 sStart)
    (hzOr : d.hasZeroInit = true ∨ mach.get sStart d.sZero = 0)
    (hagr : ∀ u : Slot, u ≠ d.sCarry → (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
      (d.hasZeroInit = true → u ≠ d.sZero) → u ≠ d.sIdx → mach.get sStart u = mach.get s0 u)
    (hstB : mach.Steps sStart sB) (hmB : mach.mem sB = mNext) (hiB : mach.inv sB)
    (hmtB : mach.metaEq sStart sB) (hpcB : mach.pc sB = fn.entry.toNat + foldOff)
    (hpB : LimbInvPres mach.get d (liveIn.getD d.exitOff #[]) sStart sB j lim bPtr oPtr mul)
    (hjN : j + UInt64.ofNat (if d.unroll4 then 4 else 1) = jNext) (hszB : mach.get sB d.sZero = 0)
    (hcaB : (mach.get sB lLast.cA).toNat ≤ 1) (hcbB : d.isAddMul = true → (mach.get sB
      lLast.cB).toNat ≤ 1) (hcarB : carryNext.toNat = (mach.get sB lLast.hi).toNat +
      (mach.get sB lLast.cA).toNat + (if d.isAddMul then (mach.get sB lLast.cB).toNat else 0)) :
    LoopStepPost mach d (liveIn.getD d.exitOff #[]) s0 sStart
      (if jNext < lim then d.headerOff else d.exitOff) jNext lim bPtr oPtr mul carryNext mNext := by
  have harchF := hcon.archF_eq; dsimp only [ArchEqDesc] at harchF
  have hfoldBnd := fold_lt_slice hcon.hdr_lt_fold hcon.fold_latch_spec
  have hlwr := limbWrittenSlots_mem d.isAddMul lLast
  obtain ⟨sF, hpcF, hstF, hmF, hiF, hmtF, hcarF, hszF, hidxF, hlimF, hbF, hoF, hmulF, hagrF⟩ :=
    fold_mach_steps mach harchF hcon.fold_latch_spec hcon.fold_valid hcon.regs (haHi ▸ (hlv.wr_ok _
      hlwr.2.2.2.2.2.1).1) (haCA ▸ (hlv.wr_ok _ hlwr.2.2.2.2.2.2.2.1).1) (fun had => haCB had ▸
      (hlv.wr_ok _ (hlwr.2.2.2.2.2.2.2.2.2 had).2.2).1) hcLast hiB hpcB (harchF.2.2.2.2.2.2.1 ▸
      hfoldBnd.1) hszB (carryOut := carryNext) (haCA ▸ hcaB) (fun had => haCB had ▸ hcbB had)
      (by by_cases had : d.isAddMul = true <;> simp [had, haHi, haCA, haCB, hcarB])
  obtain ⟨sL, hstL, hmL, hiL, hmtL, hpcL, hgL⟩ := latch_mach_step mach ⟨harchF.1,
    harchF.2.2.2.2.2.2.1⟩ hcon.fold_latch_spec hcon.regs.sIdx_lt hcon.regs.sLim_lt
    hcon.regs.sIdx_ne.1 hcon.hdr_lt_fold hiF hpcF (harchF.2.2.2.2.2.2.1 ▸ hfoldBnd.2)
  have hjEq : mach.get sF d.sIdx + UInt64.ofNat (if d.unroll4 then 4 else 1) = jNext :=
    hidxF.symm ▸ hpB.1.symm ▸ hjN
  rcases hcon.regs.sIdx_ne with ⟨hneLim, hneB, hneO, hneMul, hneCar, hneZero⟩
  refine ⟨sL, mach.steps_trans hstB (mach.steps_trans hstF hstL), hmL.trans (hmF.trans hmB), hiL,
    mach.meta_trans hmt0 (mach.meta_trans hmtB (mach.meta_trans hmtF hmtL)), by simpa [hjEq,
    hlimF, hpB.2.1] using hpcL, by simp [hgL, hjEq], by simp [hgL, hneLim.symm, hlimF, hpB.2.1],
    by simp [hgL, hneB.symm, hbF, hpB.2.2.1], by simp [hgL, hneO.symm, hoF, hpB.2.2.2.1],
    by simp [hgL, hneMul.symm, hmulF, hpB.2.2.2.2.1], by simp [hgL, hneCar.symm, hcarF],
    by simp [hgL, hneZero.symm, hszF], fun u huC hlvU huZ huI => ?_⟩
  simp only [hgL, huI, ↓reduceIte]; by_cases hu0 : u = d.sZero
  · subst hu0; rcases hzOr with hbad | hz0; · exact absurd rfl (huZ hbad)
    · rw [hszF, hz0.symm.trans (hagr d.sZero huC hlvU huZ huI)]
  · rw [hagrF u huC hlvU hu0, hpB.2.2.2.2.2 u huC hlvU hu0, hagr u huC hlvU huZ huI]
private theorem iter_l0_mach_step {s : S} {j lim bPtr oPtr mul carry cNext : UInt64} {mNext : M}
    (hinv : mach.inv s) (hpc : mach.pc s = fn.entry.toNat + d.headerOff)
    (hj : mach.get s d.sIdx = j) (hlim : mach.get s d.sLim = lim) (hb : mach.get s d.sB = bPtr)
    (ho : mach.get s d.sO = oPtr) (hmul : mach.get s d.sMul = mul)
    (hcarS : mach.get s d.sCarry = carry) (hzOr : d.hasZeroInit = true ∨ mach.get s d.sZero = 0)
    (hoff : off1 < slice.size) (hstepM : MachStepMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul
      (mach.mem s) j carry mNext cNext) : LimbStepPost mach (liveIn.getD d.exitOff #[]) d off1
      lay.l0 s j lim bPtr oPtr mul cNext mNext := by
  obtain ⟨ha0, ha0z, _⟩ := hcon.arch0_eq; dsimp only [ArchEqDesc] at ha0
  refine limb_mach_steps mach hcon.regs hcon.l0_code hcon.l0_valid (hvPrev := carry) (caPrev := 0)
    (cbPrev := 0) (carryNext := cNext) (fun hz => by rw [← ha0.2.2.2.2.2.2.2, ha0z, hz]) (by
      simp only [LimbMCond, hcon.l0_m, beq_self_eq_true, ↓reduceIte]; exact ⟨trivial, trivial,
        trivial, trivial, hcarS.symm, trivial, trivial, hzOr.elim (fun h => .inl (by
        rw [← ha0z, ha0.2.2.2.2.2.2.2, h])) .inr⟩) (by decide) (fun _ => by decide)
    (by simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero]; split <;> rfl)
    hinv hpc hoff hj hlim hb ho hmul (by simpa [hcon.l0_m] using hstepM)
private theorem iter1_mach_steps (hu : d.unroll4 = false) {s0 s : S}
    {j lim bPtr oPtr mul carry carryNext : UInt64} {mNext : M}
    (hlv : LoopStateInv mach d (liveIn.getD d.exitOff #[]) s0 s j lim bPtr oPtr mul carry)
    (hstepM : MachStepMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul (mach.mem s) j carry mNext
      carryNext) : LoopStepPost mach d (liveIn.getD d.exitOff #[]) s0 s (if j + 1 < lim then
      d.headerOff else d.exitOff) (j + 1) lim bPtr oPtr mul carryNext mNext := by
  rcases hlv with ⟨hinv, hpc, hmt0, hj, hlim, hb, ho, hmul, hcarS, hzOr, hagr⟩
  have htail := hcon.tail_spec; simp only [hu, Bool.not_false, ↓reduceIte] at htail
  rcases htail with ⟨_, rfl, rfl, hcLastEq⟩
  have hfoldBnd := fold_lt_slice hcon.hdr_lt_fold hcon.fold_latch_spec
  obtain ⟨_, _, ha0Hi, ha0CA, ha0CB⟩ := hcon.arch0_eq; unfold carryList at hcLastEq
  obtain ⟨s1, hpc1, hst1, hm1, hi1, hmt1, hp1, hsz1, hca1, hcb1, hcar1⟩ :=
    iter_l0_mach_step mach hcon hinv hpc hj hlim hb ho hmul hcarS hzOr (by omega) hstepM
  exact fold_latch_loop_tail mach hcon hcon.l0_valid ha0Hi ha0CA
    (fun had => by rw [ha0CB, had]; simp)
    (fun had => by rw [hcLastEq, ha0CA, ha0CB, had]; cases lay.foldCarrySwap <;> simp)
    hmt0 hzOr hagr hst1 hm1 hi1 hmt1 hpc1 hp1 (by rw [hu]; rfl) hsz1 hca1 hcb1 hcar1
private theorem iter4_limb_step {offCur nextOff m : Nat} {lPrev l : AddMulLimbLay}
    {archPrev : AddMulMatchArch} {prevCarries : List Slot} {sBase s : S}
    {j lim bPtr oPtr mul carryPrev cNext : UInt64} {mNext : M} (hm : l.m = m) (hmPos : m ≠ 0)
    (hlz : l.zeroInitHere = false) (hcode : LimbCodeSpec slice d.sIdx d.sB d.sO d.sMul d.sZero
      d.sCarry d.isAddMul offCur nextOff l (some lPrev.hi) archPrev.cAPrev archPrev.cBPrev)
    (hlVal : LimbValid fn.numSlots.toNat d (liveIn.getD d.exitOff #[]) prevCarries l) (hlpVal : ∃
      pc', LimbValid fn.numSlots.toNat d (liveIn.getD d.exitOff #[]) pc' lPrev) (hprevC :
      prevCarries = if d.isAddMul then [lPrev.hi, lPrev.cA, lPrev.cB] else [lPrev.hi, lPrev.cA])
    (haCA : archPrev.cAPrev = lPrev.cA) (haCB : archPrev.cBPrev = if d.isAddMul then lPrev.cB else
      lPrev.cA) (hinv : mach.inv s) (hpc : mach.pc s = fn.entry.toNat + offCur) (hnext : nextOff <
      slice.size) (hp : LimbInvPres mach.get d (liveIn.getD d.exitOff #[]) sBase s j lim bPtr oPtr
      mul) (hsz : mach.get s d.sZero = 0) (hca : (mach.get s lPrev.cA).toNat ≤ 1)
    (hcb : d.isAddMul = true → (mach.get s lPrev.cB).toNat ≤ 1) (hcarP : carryPrev.toNat =
      (mach.get s lPrev.hi).toNat + (mach.get s lPrev.cA).toNat + (if d.isAddMul then (mach.get s
      lPrev.cB).toNat else 0)) (hstepM : MachStepMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul
      (mach.mem s) (j + UInt64.ofNat m) carryPrev mNext cNext) :
    LimbStepPost mach (liveIn.getD d.exitOff #[]) d nextOff l s j lim bPtr oPtr mul cNext mNext
      := by
  have hwrP := limbWrittenSlots_mem d.isAddMul lPrev
  have hpOk : ∀ u ∈ limbWrittenSlots d.isAddMul lPrev, u.toNat < fn.numSlots.toNat := fun u hu =>
    (hlpVal.choose_spec.wr_ok u hu).1
  refine limb_mach_steps mach hcon.regs hcode hlVal (hvPrev := mach.get s lPrev.hi) (caPrev :=
    mach.get s lPrev.cA) (cbPrev := if d.isAddMul then mach.get s lPrev.cB else 0) (carryNext :=
    cNext) (fun hz => by rw [hlz] at hz; cases hz) ?_ hca (fun h => by simp [h, hcb h])
    (by rw [hcarP]; cases d.isAddMul <;> simp) hinv hpc hnext hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
    hp.2.2.2.2.1 (by rw [hm]; exact hstepM)
  simp only [LimbMCond, beq_false_of_ne (hm ▸ hmPos), Bool.false_eq_true, ↓reduceIte]
  refine ⟨lPrev.hi, rfl, (by rw [hprevC]; cases d.isAddMul <;> simp),
    (by rw [hprevC, haCA]; cases d.isAddMul <;> simp),
    (fun h => by rw [hprevC, haCB, h]; simp), (fun h => by rw [hprevC, haCB, h]; simp),
    hpOk _ hwrP.2.2.2.2.2.1, haCA ▸ hpOk _ hwrP.2.2.2.2.2.2.2.1,
    (fun h => by rw [haCB, h]; exact hpOk _ (hwrP.2.2.2.2.2.2.2.2.2 h).2.2), rfl,
    by rw [haCA], (by by_cases ha : d.isAddMul = true <;> simp [ha, haCB]), hlz, hsz⟩
private theorem iter4_mach_steps (hu : d.unroll4 = true) {s0 s : S}
    {j lim bPtr oPtr mul carry carryNext : UInt64} {mNext : M}
    (hlv : LoopStateInv mach d (liveIn.getD d.exitOff #[]) s0 s j lim bPtr oPtr mul carry)
    (hstepM : MachRunMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul (mach.mem s) 4
      j carry mNext carryNext) :
    LoopStepPost mach d (liveIn.getD d.exitOff #[]) s0 s (if j + 4 < lim then d.headerOff else
      d.exitOff) (j + 4) lim bPtr oPtr mul carryNext mNext := by
  rcases hlv with ⟨hinv, hpc, hmt0, hj, hlim, hb, ho, hmul, hcarS, hzOr, hagr⟩
  have htail := hcon.tail_spec; simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    at htail
  rcases htail with ⟨l1, l2, l3, off2, off3, arch1, arch2, _, hl1m, hl1z, hl2m, hl2z, hl3m, hl3z,
    hl1Code, hl2Code, hl3Code, ⟨ha1Hi, ha1CA, ha1CB⟩, ⟨ha2Hi, ha2CA, ha2CB⟩,
    ⟨ha3Hi, ha3CA, ha3CB⟩, hl1Val, hl2Val, hl3Val, hcLastEq⟩
  dsimp only [carryList] at hl1Val hl2Val hl3Val hcLastEq
  have h1 := hcon.archF_eq.2.2.2.2.2.2.1 ▸ (fold_lt_slice hcon.hdr_lt_fold hcon.fold_latch_spec).1
  have hoff3Lt : off3 < slice.size := Nat.lt_of_lt_of_le hl3Code.off_lt (by omega)
  have hoff2Lt : off2 < slice.size := Nat.lt_of_lt_of_le hl2Code.off_lt (by omega)
  have hoff1Lt : off1 < slice.size := Nat.lt_of_lt_of_le hl1Code.off_lt (by omega)
  rcases hstepM with ⟨m1, c1, hsM0, m2, c2, hsM1, m3, c3, hsM2, hrest3⟩
  obtain ⟨_, _, ha0Hi, ha0CA, ha0CB⟩ := hcon.arch0_eq
  obtain ⟨s1, hpc1, hst1, hm1, hi1, hmt1, hp1, hsz1, hca1, hcb1, hcar1⟩ := iter_l0_mach_step mach
    hcon hinv hpc hj hlim hb ho hmul hcarS hzOr hoff1Lt hsM0
  obtain ⟨s2, hpc2, hst2, hm2, hi2, hmt2, hp2, hsz2, hca2, hcb2, hcar2⟩ := iter4_limb_step mach
    hcon hl1m (by decide) hl1z (ha0Hi ▸ hl1Code) hl1Val ⟨_, hcon.l0_valid⟩ rfl ha0CA ha0CB hi1
    hpc1 hoff2Lt hp1 hsz1 hca1 hcb1 hcar1 (hm1 ▸ hsM1)
  obtain ⟨s3, hpc3, hst3, hm3, hi3, hmt3, hp3, hsz3, hca3, hcb3, hcar3⟩ := iter4_limb_step mach
    hcon hl2m (by decide) hl2z (ha1Hi ▸ hl2Code) hl2Val ⟨_, hl1Val⟩ rfl ha1CA ha1CB hi2 hpc2
    hoff3Lt hp2 hsz2 hca2 hcb2 hcar2 (hm2 ▸ (u64_add_ofNat_step j 1) ▸ hsM2)
  obtain ⟨s4, hpc4, hst4, hm4, hi4, hmt4, hp4, hsz4, hca4, hcb4, hcar4⟩ := iter4_limb_step mach
    hcon hl3m (by decide) hl3z (nextOff := foldOff) (ha2Hi ▸ hl3Code) hl3Val ⟨_, hl2Val⟩ rfl
    ha2CA ha2CB hi3 hpc3 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1) hp3 hsz3 hca3 hcb3 hcar3
    (hm3 ▸ (by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl :
      ((j + 1) + 1) + UInt64.ofNat 1 = j + UInt64.ofNat 3) ▸ machRunMem_1 hrest3)
  exact fold_latch_loop_tail mach hcon hl3Val ha3Hi ha3CA (fun h => by rw [ha3CB, h]; simp)
    (fun had => by rw [hcLastEq, ha3CA, ha3CB, had]; cases lay.foldCarrySwap <;> simp) hmt0 hzOr
    hagr (mach.steps_trans hst1 (mach.steps_trans hst2 (mach.steps_trans hst3 hst4))) hm4 hi4
    (mach.meta_trans hmt1 (mach.meta_trans hmt2 (mach.meta_trans hmt3 hmt4))) hpc4
    (invPres_trans hp1 (invPres_trans hp2 (invPres_trans hp3 hp4))) (by rw [hu]; rfl) hsz4 hca4
    hcb4 hcar4
private theorem loop_mach_steps : ∀ (q : Nat) {s0 s : S} {j lim bPtr oPtr mul carry carryF : UInt64}
      {mF : M}, 0 < q → j.toNat + q * (if d.unroll4 then 4 else 1) = lim.toNat →
      lim.toNat < 2 ^ 64 →
      LoopStateInv mach d (liveIn.getD d.exitOff #[]) s0 s j lim bPtr oPtr mul carry →
      MachRunMem mach.rd8 mach.wr8 d.isAddMul bPtr oPtr mul (mach.mem s)
        (q * (if d.unroll4 then 4 else 1)) j carry mF carryF →
      ∃ sEnd : S, mach.Steps s sEnd ∧ mach.mem sEnd = mF ∧ mach.inv sEnd ∧
        mach.metaEq s0 sEnd ∧ mach.pc sEnd = fn.entry.toNat + d.exitOff ∧
        mach.get sEnd d.sIdx = lim ∧ mach.get sEnd d.sCarry = carryF ∧
        (d.hasZeroInit = true → mach.get sEnd d.sZero = 0) ∧ (∀ u : Slot, u ≠ d.sCarry →
          (liveIn.getD d.exitOff #[]).getD u.toNat false = true →
          (d.hasZeroInit = true → u ≠ d.sZero) → u ≠ d.sIdx → mach.get sEnd u = mach.get s0 u)
  | 0, _, _, _, _, _, _, _, _, _, _, hq => absurd hq (Nat.lt_irrefl 0)
  | q' + 1, s0, s, j, lim, bPtr, oPtr, mul, carry, carryF, mF, _ => by
    intro hjq hlimB hlv hrun; let step := if d.unroll4 then 4 else 1
    have hstepPos : 0 < step := by cases hu : d.unroll4 <;> simp [step, hu]
    have hqAdd : (q' + 1) * step = step + q' * step := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hjStepLt : j.toNat + step ≤ lim.toNat := by
      have := Nat.le_mul_of_pos_left step (Nat.succ_pos q'); dsimp only [step] at *; omega
    rw [hqAdd] at hrun; obtain ⟨m1, c1, hrun1, hrun2⟩ := machRunMem_add hrun
    have hjN := u64_add_ofNat_toNat (by omega : j.toNat + step < 2 ^ 64)
    obtain ⟨s1, hst1, hm1, hi1, hmt1, hpc1, hj1, hlim1, hb1, ho1, hmul1, hcar1, hsz1, hagr1⟩ :
        LoopStepPost mach d (liveIn.getD d.exitOff #[]) s0 s (if j + UInt64.ofNat step < lim
          then d.headerOff else d.exitOff) (j + UInt64.ofNat step) lim bPtr oPtr mul c1 m1 := by
      by_cases hu : d.unroll4 = true
      · simp only [step, hu, ↓reduceIte] at hrun1 ⊢; exact iter4_mach_steps mach hcon hu hlv hrun1
      · have huf : d.unroll4 = false := Bool.eq_false_iff.mpr hu
        simp only [step, huf, Bool.false_eq_true, ↓reduceIte] at hrun1 ⊢
        exact iter1_mach_steps mach hcon huf hlv (machRunMem_1 hrun1)
    cases q' with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul] at hjq hrun2; rcases hrun2 with ⟨rfl, rfl⟩
      have hjEq : j + UInt64.ofNat step = lim := UInt64.toNat.inj (hjN.trans hjq)
      simp only [(hjEq ▸ UInt64.lt_irrefl lim : ¬ (j + UInt64.ofNat step < lim)), ↓reduceIte]
        at hpc1
      exact ⟨s1, hst1, hm1, hi1, hmt1, hpc1, hj1.trans hjEq, hcar1, fun _ => hsz1, hagr1⟩
    | succ q'' =>
      have hpos : 0 < (q'' + 1) * step := Nat.mul_pos (Nat.succ_pos q'') hstepPos
      have hjq' : (j + UInt64.ofNat step).toNat + (q'' + 1) * (if d.unroll4 then 4 else 1) =
          lim.toNat := by
        rw [hjN]; change j.toNat + ((q'' + 1) + 1) * step = lim.toNat at hjq
        rw [Nat.add_mul, Nat.one_mul] at hjq; dsimp only [step] at hjq ⊢; omega
      have hltLim : j + UInt64.ofNat step < lim := by
        rw [UInt64.lt_iff_toNat_lt]; dsimp only [step] at hpos; omega
      simp only [hltLim, ↓reduceIte] at hpc1
      obtain ⟨sEnd, hst2, hm2, hi2, hmt2, hpc2, hj2, hcar2, hz2, hagr2⟩ := loop_mach_steps (q'' + 1)
        (Nat.succ_pos q'') hjq' hlimB ⟨hi1, hpc1, hmt1, hj1, hlim1, hb1, ho1, hmul1, hcar1,
        .inr hsz1, hagr1⟩ (hm1.symm ▸ hrun2)
      exact ⟨sEnd, mach.steps_trans hst1 hst2, hm2, hi2, hmt2, hpc2, hj2, hcar2, hz2, hagr2⟩
end
end

/-! ## 4a. Concrete Bytecode VM (`LocalSteps`, `PackedStepRel`, `VMSafeSteps`, Side-Table) -/
private def localMach (P : Prog) (fn : FnInfo) (slice : Array Instr) (hwf : Prog.wf P = true)
    (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) : AddMulMach P fn slice LocalSt ByteArray where
  pc s := s.pc.toNat; mem s := s.mem; get s u := getSlotD s.hi u
  inv s := s.mem.size < USize.size ∧ s.hi.size < USize.size ∧ fn.numSlots.toNat * 8 ≤ s.hi.size
  metaEq s0 s1 := s1.hi.size = s0.hi.size; meta_refl _ := rfl; meta_trans h1 h2 := h2.trans h1
  Steps s0 s1 := LocalSteps P s0.pc s0.hi s0.mem s1.pc s1.hi s1.mem; steps_trans := LocalSteps.trans
  rd8 m a v := ∃ hz : m.size < USize.size, ∃ hf : a.toUSize.toNat + 7 < m.size,
    ld8 m a.toUSize hf hz = v
  wr8 m a v m' := ∃ hz : m.size < USize.size, ∃ hf : a.toUSize.toNat + 7 < m.size,
    m' = st8 m a.toUSize v hf hz
  step_addI := @fun _ _ d a imm h hpc hg hk hd ha => ls_set1 hwf hbound hslice (.addI d a imm
    0xffffffffffffffff) _ h hpc hg hk hd rfl fun okD => have okA := slotOk_of_lt h.2.2 ha
    ⟨⟨okD, okA⟩, by
      dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq okA h.2.1, u64_and_all1]⟩
  step_shlI3 := @fun _ _ d a h hpc hg hk hd ha => ls_set1 hwf hbound hslice (.shlI d a 3
    0xffffffffffffffff) _ h hpc hg hk hd rfl fun okD => have okA := slotOk_of_lt h.2.2 ha
    ⟨⟨okD, okA⟩, by
      dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq okA h.2.1, u64_and_all1]; rfl⟩
  step_addM := @fun _ _ d a b h hpc hg hk hd ha hb => ls_set1 hwf hbound hslice (.addM d a b
    0xffffffffffffffff) _ h hpc hg hk hd rfl fun okD =>
    have okA := slotOk_of_lt h.2.2 ha; have okB := slotOk_of_lt h.2.2 hb
    ⟨⟨okD, okA, okB⟩, by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq okA h.2.1,
      ← getSlotD_eq okB h.2.1, u64_and_all1]⟩
  step_movI0 := @fun _ _ d h hpc hg hk hd =>
    ls_set1 hwf hbound hslice (.movI d 0) _ h hpc hg hk hd rfl fun okD => ⟨okD, rfl⟩
  step_umulw := @fun _ s d0 d1 a b h hpc hg hk hd0 hd1 ha hb => ls_set2 hwf hbound hslice
    (.umulw d0 d1 a b 64 0xffffffffffffffff) (getSlotD s.hi a * getSlotD s.hi b)
    (mulHi64 (getSlotD s.hi a) (getSlotD s.hi b)) h hpc hg hk hd0 hd1 rfl fun ok0 ok1h _ _ =>
    have okA := slotOk_of_lt h.2.2 ha; have okB := slotOk_of_lt h.2.2 hb
    ⟨⟨ok0, ok1h, okA, okB⟩, by
      dsimp only [vmStep0, VM.stepSafeAux]; simp only [beq_self_eq_true, ↓reduceIte]; congr 1
      exact frameSet2_congr (by rw [getSlotD_eq okA h.2.1, getSlotD_eq okB h.2.1])
        (by rw [getSlotD_eq okA h.2.1, getSlotD_eq okB h.2.1, VM.vmMulHi64_eq_mulHi64])
        ok0 ok0 h.2.1⟩
  step_addc := @fun _ s d0 d1 a b c h hpc hg hk hd0 hd1 ha hb hc => by
    let p := vmAddc64 (getSlotD s.hi a) (getSlotD s.hi b) (getSlotD s.hi c)
    have hr := ls_set2 hwf hbound hslice (.addc d0 d1 a b c 64 0xffffffffffffffff) p.1 p.2
      h hpc hg hk hd0 hd1 rfl fun ok0 ok1h _ _ =>
      have okA := slotOk_of_lt h.2.2 ha; have okB := slotOk_of_lt h.2.2 hb
      have okC := slotOk_of_lt h.2.2 hc
      ⟨⟨ok0, ok1h, okA, okB, okC⟩, by
        dsimp only [vmStep0, VM.stepSafeAux]; simp only [beq_self_eq_true, ↓reduceIte]
        rw [← getSlotD_eq okA h.2.1, ← getSlotD_eq okB h.2.1, ← getSlotD_eq okC h.2.1, show
          (decide (getSlotD s.hi c != 0)).toUInt64 = (!decide (getSlotD s.hi c = 0)).toUInt64 from
          by by_cases hvc : getSlotD s.hi c = 0 <;> simp [hvc] <;> decide]; rfl⟩
    dsimp only [p] at hr; rw [vmAddc64_eq_evalAddc] at hr; exact hr
  step_ld8 := @fun _ s d a _ h hpc hg hk hd ha ⟨_, hfit, hveq⟩ => hveq ▸ ls_set1 hwf hbound hslice
    (.ld8 d a 0xffffffffffffffff) _ h hpc hg hk hd rfl fun okD => by
      have okA := slotOk_of_lt h.2.2 ha
      have hfit' : (getSlotD s.hi a).toUSize.toNat + MemWidth.w8.bytes ≤ s.mem.size := by
        change (getSlotD s.hi a).toUSize.toNat + 8 ≤ s.mem.size; omega
      obtain ⟨hins, hst⟩ := ldPtr_vm (w := .w8) okD okA h.1 h.2.1 (by rw [getSlotD_eq okA h.2.1])
        hfit' (P := P) (pc := s.pc) (mask := 0xffffffffffffffff)
      rw [show loadWidthBA .w8 s.mem (getSlotD s.hi a).toUSize hfit' h.1 &&& 0xffffffffffffffff =
        ld8 s.mem (getSlotD s.hi a).toUSize hfit h.1 from by rw [u64_and_all1]; rfl] at hst
      exact ⟨hins, hst⟩
  step_st8 := @fun _ s v a _ h hpc hg hk hv ha ⟨_, hfit, hmeq⟩ =>
    let p := stPtr_vm (w := .w8) (slotOk_of_lt h.2.2 hv) (slotOk_of_lt h.2.2 ha) h.1 h.2.1
      (by rw [getSlotD_eq (slotOk_of_lt h.2.2 ha) h.2.1])
      (by change (getSlotD s.hi a).toUSize.toNat + 8 ≤ s.mem.size; omega) (P := P) (pc := s.pc)
    hmeq ▸ ⟨⟨s.pc + 1, s.hi, _⟩, ls_pc_add1 hwf hbound hslice hpc hk,
      ls_one_code hbound hslice (.st8 v a) hpc hg h.1 h.2.1 rfl p.1 p.2, rfl,
      ⟨(ByteArray.size_usetUInt64LE s.mem (getSlotD s.hi a).toUSize (getSlotD s.hi v) hfit).symm
        ▸ h.1, h.2.1, h.2.2⟩, rfl, fun _ => rfl⟩
  step_jult := @fun _ s a b tgt h hpc hg hk _ ha hb => by
    have okA := slotOk_of_lt h.2.2 ha; have okB := slotOk_of_lt h.2.2 hb
    have hst := ls_one_code hbound hslice (.jult a b tgt) hpc hg h.1 h.2.1 rfl ⟨okA, okB⟩ rfl
    rw [← getSlotD_eq okA h.2.1, ← getSlotD_eq okB h.2.1] at hst
    refine ⟨⟨if getSlotD s.hi a < getSlotD s.hi b then tgt.toUSize else s.pc + 1, s.hi, s.mem⟩,
      ?_, hst, rfl, h, rfl, fun _ => rfl⟩
    by_cases hlt : getSlotD s.hi a < getSlotD s.hi b; · simp [hlt, UInt32.toNat_toUSize]; omega
    · simp [hlt, ls_pc_add1 hwf hbound hslice hpc hk]
  step_incjlt := @fun _ s i lim tgt h hpc hg hk _ hi hl hne => by
    have okI := slotOk_of_lt h.2.2 hi; have okL := slotOk_of_lt h.2.2 hl
    let vi := getSlotD s.hi i + 1; let hi' := Frame.set s.hi i vi okI h.2.1
    have hsz' : hi'.size = s.hi.size := Frame.set_size ..
    have okL' : Frame.SlotOk hi' lim := by unfold Frame.SlotOk; rw [hsz']; exact okL
    refine ⟨⟨if vi < getSlotD s.hi lim then tgt.toUSize else s.pc + 1, hi', s.mem⟩, ?_,
      ls_one_code hbound hslice (.incjlt i lim tgt) hpc hg h.1 h.2.1 rfl ⟨okI, okL⟩ (by
        dsimp only [vmStep0, VM.stepSafeAux]; simp only [(getSlotD_eq okI h.2.1).symm, hi', vi,
          (getSlotD_eq okL' (hsz' ▸ h.2.1)).symm, getSlotD_set_ne okI h.2.1 hne.symm]),
      rfl, ⟨h.1, hsz' ▸ h.2.1, hsz' ▸ h.2.2⟩, hsz', fun _ => getSlotD_set okI h.2.1⟩
    dsimp only [vi]; by_cases hlt : getSlotD s.hi i + 1 < getSlotD s.hi lim
    · simp only [hlt, ↓reduceIte, UInt32.toNat_toUSize]; omega
    · simp only [hlt, ↓reduceIte, ls_pc_add1 hwf hbound hslice hpc hk]
  step_jmp := @fun _ s tgt h hpc hg _ => ⟨⟨tgt.toUSize, s.hi, s.mem⟩,
    (by dsimp only; rw [UInt32.toNat_toUSize]; omega), ls_one_code hbound hslice (.jmp tgt) hpc hg
    h.1 h.2.1 rfl trivial rfl, rfl, h, rfl, fun _ => rfl⟩
private theorem iterAddMulBA_to_machRunMem {isAddMul : Bool} {bPtr oPtr mul : UInt64} :
    ∀ (n : Nat) (j carry : UInt64) (mem : ByteArray) (hsz : mem.size < USize.size)
      (hfb : bPtr.toNat + (j.toNat + n) * 8 ≤ mem.size) (hfo : oPtr.toNat + (j.toNat + n) * 8 ≤
      mem.size), let res := iterAddMulBA isAddMul bPtr oPtr mul n j carry mem hsz hfb hfo
      MachRunMem (fun m a v => ∃ hz : m.size < USize.size, ∃ hf : a.toUSize.toNat + 7 < m.size,
        ld8 m a.toUSize hf hz = v) (fun m a v m' => ∃ hz : m.size < USize.size, ∃ hf :
        a.toUSize.toNat + 7 < m.size, m' = st8 m a.toUSize v hf hz) isAddMul bPtr oPtr mul mem n j
        carry res.1 res.2
  | 0, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, j, carry, mem, hsz, hfb, hfo => by
    have hbFit : (bPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size := by
      rw [(ptr_off_eq bPtr j mem.size hsz (by omega)).2]; omega
    have hoFit : (oPtr + (j <<< 3)).toUSize.toNat + 7 < mem.size := by
      rw [(ptr_off_eq oPtr j mem.size hsz (by omega)).2]; omega
    have hj1 := u64_add1_toNat hsz (by omega : j.toNat + 1 ≤ mem.size); unfold iterAddMulBA
    let bv := ld8 mem (bPtr + (j <<< 3)).toUSize hbFit hsz
    let st := limbStepBA isAddMul bPtr oPtr mul j carry mem hsz hbFit hoFit
    refine ⟨st.1, st.2, ⟨bv, ⟨hsz, hbFit, rfl⟩, ?_⟩, iterAddMulBA_to_machRunMem n (j + 1) st.2 st.1
      (by rw [limbStepBA_size]; exact hsz) (by rw [hj1, limbStepBA_size]; omega)
      (by rw [hj1, limbStepBA_size]; omega)⟩
    cases ha : isAddMul <;> simp only [st, limbStepBA, ha, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨⟨hsz, hoFit, rfl⟩, rfl⟩
    · exact ⟨_, ⟨hsz, hoFit, rfl⟩, ⟨hsz, hoFit, rfl⟩, rfl⟩
private theorem machRunMem_congr {M : Type} {rd8 : M → UInt64 → UInt64 → Prop}
    {wr8 : M → UInt64 → UInt64 → M → Prop} {isAddMul : Bool} {bPtr oPtr mul : UInt64} {m m' : M}
    {n1 n2 : Nat} {j carry c' : UInt64} (hn : n1 = n2)
    (h : MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m n1 j carry m' c') :
    MachRunMem rd8 wr8 isAddMul bPtr oPtr mul m n2 j carry m' c' := hn ▸ h
private theorem getSlotD_finishAddMulHi {hi1 : ByteArray} {sCarry sZero u : Slot} {hz : Bool}
    {c : UInt64} {okC : Frame.SlotOk hi1 sCarry} {okZ : Frame.SlotOk hi1 sZero}
    {hsz : hi1.size < USize.size} : getSlotD (finishAddMulHi hi1 sCarry sZero hz c okC okZ hsz) u =
      if hz && (u == sZero) then 0 else if u = sCarry then c else getSlotD hi1 u := by
  unfold finishAddMulHi
  have hsz2 : (Frame.set hi1 sCarry c okC hsz).size < USize.size := (Frame.set_size ..).symm ▸ hsz
  cases hz <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  · rw [getSlotD_set okC hsz]
  · rw [getSlotD_set (frameSet_slotOk okZ) hsz2]; by_cases h : u = sZero <;>
      simp [h, getSlotD_set okC hsz]
private theorem u4_q_div {n : Nat} {u4 : Bool} (hpos : 0 < n) (hdvd : u4 = true → n % 4 = 0) :
    n = (n / if u4 then 4 else 1) * (if u4 then 4 else 1) ∧ 0 < n / if u4 then 4 else 1 := by
  have hq : n = (n / if u4 then 4 else 1) * (if u4 then 4 else 1) := by
    by_cases hu : u4 = true; · simp only [hu, ↓reduceIte]; have := hdvd hu; omega
    · simp [Bool.eq_false_iff.mpr hu]
  exact ⟨hq, Nat.pos_of_ne_zero fun h => by rw [hq, h, Nat.zero_mul] at hpos; omega⟩
private theorem slot_agree_of_loop {d : AddMulDesc} {exitLive : Array Bool} {lim carryF : UInt64}
    {getE get0 : Slot → UInt64} (hz : d.hasZeroInit = true → getE d.sZero = 0)
    (hc : getE d.sCarry = carryF) (hi : getE d.sIdx = lim) (hagr : ∀ u, u ≠ d.sCarry →
      exitLive.getD u.toNat false = true → (d.hasZeroInit = true → u ≠ d.sZero) → u ≠ d.sIdx →
      getE u = get0 u) {u : Slot} (hlv : exitLive.getD u.toNat false = true) :
    getE u = if d.hasZeroInit && (u == d.sZero) then 0 else if u = d.sCarry then carryF
      else if u = d.sIdx then lim else get0 u := by
  by_cases husZ : d.hasZeroInit = true ∧ u = d.sZero; · simp [husZ.1, husZ.2, hz husZ.1]
  have hneZ : d.hasZeroInit = true → u ≠ d.sZero := fun h he => husZ ⟨h, he⟩
  rw [show (d.hasZeroInit && (u == d.sZero)) = false from by
    cases hd : d.hasZeroInit <;> simp only [Bool.false_and, Bool.true_and, beq_eq_false_iff_ne]
    exact hneZ hd]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases huC : u = d.sCarry; · simp [huC, hc]
  simp only [huC, ↓reduceIte]
  by_cases huI : u = d.sIdx; · simp [huI, hi]
  simp [huI, hagr u huC hlv hneZ huI]

/-- Soundness of `checkAddMulAt` against stack-free intra-function `LocalSteps` execution of `P`. -/
public theorem checkAddMulAt_localSteps_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : AddMulDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkAddMulAt P.fns fn slice liveIn hdr = some desc)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execAddMulHi desc hi mem hhi = some (hi', mem')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' := by
  unfold checkAddMulAt at hchk; rw [Option.map_eq_some_iff] at hchk
  obtain ⟨⟨d, lay⟩, hm, hdeq⟩ := hchk; subst hdeq
  obtain ⟨off1, foldOff, arch0, archF, cLast, hcon⟩ := matchAddMulAt_contract hm
  have hbound := prog_wf_fn_code_bound hwf hfn; have okIdx := slotOk_of_lt hns hcon.regs.sIdx_lt
  have okLim := slotOk_of_lt hns hcon.regs.sLim_lt; have okB := slotOk_of_lt hns hcon.regs.sB_lt
  have okO := slotOk_of_lt hns hcon.regs.sO_lt; have okMul := slotOk_of_lt hns hcon.regs.sMul_lt
  have okCarry := slotOk_of_lt hns hcon.regs.sCarry_lt
  have okZero := slotOk_of_lt hns hcon.regs.sZero_lt
  unfold execAddMulHi execAddMulHiWithMem at hexec
  simp only [hmem, ↓reduceDIte, slotOkFast_eq_true hhi okIdx, slotOkFast_eq_true hhi okLim,
    slotOkFast_eq_true hhi okB, slotOkFast_eq_true hhi okO, slotOkFast_eq_true hhi okMul,
    slotOkFast_eq_true hhi okCarry, slotOkFast_eq_true hhi okZero] at hexec
  let idx0 := Frame.get hi d.sIdx okIdx hhi; let lim := Frame.get hi d.sLim okLim hhi
  let bPtr := Frame.get hi d.sB okB hhi; let oPtr := Frame.get hi d.sO okO hhi
  let mul := Frame.get hi d.sMul okMul hhi; let carry0 := Frame.get hi d.sCarry okCarry hhi
  by_cases hzeroOk : (d.hasZeroInit || (Frame.get hi d.sZero okZero hhi == 0)) = true
  · simp only [hzeroOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexec
    split at hexec; rotate_left; cases hexec
    next hbd =>
    have hsp := checkAddMulBoundsU_spec hmem hbd; let hi1 := Frame.set hi d.sIdx lim okIdx hhi
    have hsz1 : hi1.size < USize.size := (Frame.set_size ..).symm ▸ hhi
    have okCarry1 : Frame.SlotOk hi1 d.sCarry := frameSet_slotOk okCarry
    have okZero1 : Frame.SlotOk hi1 d.sZero := frameSet_slotOk okZero
    let nLimbs := (lim - idx0).toUSize.toNat; have hidxLt : idx0.toNat < lim.toNat := hsp.idx_lt
    have hnEq : nLimbs = lim.toNat - idx0.toNat := hsp.cnt_toNat
    have hidxSum : idx0.toNat + nLimbs = lim.toNat := by dsimp only [nLimbs] at *; rw [hnEq]; omega
    have hbAll : bPtr.toNat + (idx0.toNat + nLimbs) * 8 ≤ mem.size := hidxSum ▸ hsp.b_end_le
    have hoAll : oPtr.toNat + (idx0.toNat + nLimbs) * 8 ≤ mem.size := hidxSum ▸ hsp.o_end_le
    rw [core_eq_iterAddMulBA d.isAddMul hi1 d.sCarry d.sZero d.hasZeroInit okCarry1 okZero1 hsz1
      bPtr oPtr idx0 mul carry0 (lim - idx0).toUSize mem hmem hbAll hoAll (USize.toNat.inj
        (hsp.bStart_toNat.trans (ptr_off_eq bPtr idx0 mem.size hmem (by omega)).2.symm))
      (USize.toNat.inj (hsp.oStart_toNat.trans
        (ptr_off_eq oPtr idx0 mem.size hmem (by omega)).2.symm)) hsp.b_fit hsp.o_fit] at hexec
    injection hexec with hpair
    let res := iterAddMulBA d.isAddMul bPtr oPtr mul nLimbs idx0 carry0 mem hmem hbAll hoAll
    have hhi'Eq : hi' = finishAddMulHi hi1 d.sCarry d.sZero d.hasZeroInit res.2 okCarry1 okZero1
        hsz1 := (congrArg Prod.fst hpair).symm
    obtain ⟨hqDiv, hqPos⟩ := u4_q_div (hnEq ▸ Nat.sub_pos_of_lt hidxLt)
      fun hu => hnEq ▸ hsp.u4_dvd hu
    have hzOr : d.hasZeroInit = true ∨ getSlotD hi d.sZero = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hzeroOk
      exact hzeroOk.elim .inl fun hz => .inr (by simp [getSlotD_eq okZero hhi, hz])
    have hlv0 : LoopStateInv (localMach P fn slice hwf hbound hslice) d
        (liveIn.getD d.exitOff #[]) ⟨pc, hi, mem⟩ ⟨pc, hi, mem⟩ idx0 lim bPtr oPtr mul carry0 :=
      ⟨⟨hmem, hhi, hns⟩, hpc, rfl, by simp [localMach, getSlotD_eq okIdx hhi, idx0],
        by simp [localMach, getSlotD_eq okLim hhi, lim], by simp [localMach, getSlotD_eq okB hhi,
        bPtr], by simp [localMach, getSlotD_eq okO hhi, oPtr], by simp [localMach,
        getSlotD_eq okMul hhi, mul], by simp [localMach, getSlotD_eq okCarry hhi, carry0], hzOr,
        fun _ _ _ _ _ => rfl⟩
    obtain ⟨sEnd, hstEnd, hmEnd, _, hmtEnd, hpcEnd, hjEnd, hcarEnd, hzEnd, hagrEnd⟩ :=
      loop_mach_steps (localMach P fn slice hwf hbound hslice) hcon
        (nLimbs / if d.unroll4 then 4 else 1) hqPos (by
          rw [← hqDiv, hnEq]; exact Nat.add_sub_cancel' (Nat.le_of_lt hidxLt)) lim.toNat_lt hlv0
        (machRunMem_congr hqDiv (@iterAddMulBA_to_machRunMem d.isAddMul bPtr oPtr mul nLimbs idx0
          carry0 mem hmem hbAll hoAll))
    have hfiSz : hi'.size = hi.size := by
      rw [hhi'Eq]; unfold finishAddMulHi; cases d.hasZeroInit <;> simp [hi1, Frame.set_size]
    have hmEq : sEnd.mem = mem' := hmEnd.trans (congrArg Prod.snd hpair)
    refine ⟨sEnd.pc, sEnd.hi, hpcEnd, hmEq ▸ hstEnd, frameLiveAgree_of_eq hcon.exit_live_sz
      (hmtEnd ▸ hns) (hmtEnd ▸ hhi) (hfiSz ▸ hns) (hfiSz ▸ hhi) fun u _ hlv => ?_⟩
    rw [hhi'Eq, getSlotD_finishAddMulHi]; dsimp only [hi1]; rw [getSlotD_set okIdx hhi]
    exact slot_agree_of_loop hzEnd hcarEnd hjEnd hagrEnd hlv
  · simp only [hzeroOk, Bool.not_false, ↓reduceIte] at hexec; cases hexec

/-- Soundness of `checkAddMulAt` lifted to `PackedStepRel` preserving an arbitrary well-formed
`CallBank`. -/
public theorem checkAddMulAt_packedStepRel_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : AddMulDesc} {c : BankCfg}
    {hi' mem' : ByteArray} (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkAddMulAt P.fns fn slice liveIn hdr = some desc) (hmem : c.mem.size < USize.size)
    (hhi : c.hi.size < USize.size) (hns : fn.numSlots.toNat * 8 ≤ c.hi.size)
    (hbank : CallBankOk c.bank) (hpc : c.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execAddMulHi desc c.hi c.mem hhi = some (hi', mem')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      PackedStepRel P c (.next pcEnd hiEnd mem' c.bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' :=
  let ⟨pcEnd, hiEnd, hpcEnd, hls, hagree⟩ :=
    checkAddMulAt_localSteps_sound hwf hfn hslice hchk hmem hhi hns hpc hexec
  ⟨pcEnd, hiEnd, hpcEnd, hls.toPackedStepRel hbank, hagree⟩

/-- Soundness of `checkAddMulAt` lifted to full `VMSafeSteps` preserving arbitrary `stk` and
`retCount`. -/
public theorem checkAddMulAt_vmStepSafe_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : AddMulDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray} {stk : List VM.SavedFrame} {rc : UInt16}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkAddMulAt P.fns fn slice liveIn hdr = some desc)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execAddMulHi desc hi mem hhi = some (hi', mem')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      VMSafeSteps P ⟨pc, hi, mem, stk, rc⟩ ⟨pcEnd, hiEnd, mem', stk, rc⟩ ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' :=
  let ⟨pcEnd, hiEnd, hpcEnd, hls, hagree⟩ :=
    checkAddMulAt_localSteps_sound hwf hfn hslice hchk hmem hhi hns hpc hexec
  ⟨pcEnd, hiEnd, hpcEnd, hls.toVMSafeSteps stk rc, hagree⟩

/-- Reflexive `BEq` soundness for `AddMulDesc`. -/
public theorem addMulDesc_eq_of_beq {a b : AddMulDesc} (h : (a == b) = true) : a = b := by
  cases a; cases b; change (_ && _) = true at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- Soundness of side-table validator `checkAddMulSideTable`: every entry `(fnIdx, desc)` resolves
to a function `fn` accepted by `checkFnLive`, `checkAddMulAt`, and `addMulDescSlotsLive`. -/
public theorem checkAddMulSideTable_sound {P : Prog} {entries : Array (Nat × AddMulDesc)}
    (hs : checkAddMulSideTable P entries = true) {i fnIdx : Nat} {desc : AddMulDesc}
    (he : entries[i]? = some (fnIdx, desc)) :
    ∃ fn, P.fns[fnIdx]? = some fn ∧
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn = true ∧
      checkAddMulAt P.fns fn slice liveIn desc.headerOff = some desc ∧
      addMulDescSlotsLive (liveIn.getD desc.headerOff #[]) desc = true := by
  unfold checkAddMulSideTable at hs
  exact checkKernelSideTable_sound_of addMulDesc_eq_of_beq
    (fun fn slice liveIn d => checkAddMulAt P.fns fn slice liveIn d.headerOff)
    (fun _ _ liveIn d => addMulDescSlotsLive (liveIn.getD d.headerOff #[]) d) hs he

/-! ## 4b. `AVM.run` Soundness (`checkAddMulAt_avm_sound`) -/
private def AvmSteps (P : Prog) (s sEnd : AVM.State) : Prop :=
  ∃ k, 0 < k ∧ ∀ r, AVM.run P (k + r) s = AVM.run P r sEnd
private theorem avmSteps_one {P : Prog} {s s1 : AVM.State} (h : AVM.step P s = .next s1) :
    AvmSteps P s s1 := ⟨1, Nat.zero_lt_one, fun r => by rw [Nat.add_comm]; simp [AVM.run, h]⟩
private theorem avmSteps_trans {P : Prog} {s0 s1 s2 : AVM.State}
    (h1 : AvmSteps P s0 s1) (h2 : AvmSteps P s1 s2) : AvmSteps P s0 s2 :=
  ⟨h1.choose + h2.choose, Nat.add_pos_left h1.choose_spec.1 _, fun r => by
    rw [Nat.add_assoc, h1.choose_spec.2, h2.choose_spec.2]⟩
private theorem avm_step1 {P : Prog} {fn : FnInfo} {slice : Array Instr} {s : AVM.State} {k : Nat}
    {d : Slot} {v : UInt64} {ins : Instr} (hc : ∀ k, k < slice.size →
      fn.entry.toNat + k < P.code.size ∧ P.code[fn.entry.toNat + k]? = slice[k]?)
    (hi : s.frame.length = fn.numSlots.toNat) (hpc : s.pc = fn.entry.toNat + k)
    (hg : slice[k]? = some ins) (hk : k + 1 < slice.size) (hd : d.toNat < fn.numSlots.toNat)
    (hs : P.code[s.pc]? = some ins →
      AVM.step P s = .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v }) :
    ∃ s', s'.pc = fn.entry.toNat + (k + 1) ∧ AvmSteps P s s' ∧ s'.mem = s.mem ∧ s'.frame.length =
      fn.numSlots.toNat ∧ (s'.stk = s.stk ∧ s'.retCount = s.retCount) ∧
      ∀ u, AVM.frameGet s'.frame u = if u = d then v else AVM.frameGet s.frame u :=
  ⟨_, by rw [hpc, Nat.add_assoc], avmSteps_one (hs (by rw [hpc, (hc k (Nat.lt_of_succ_lt hk)).2,
    hg])), rfl, by simp [frameSet_length, hi], ⟨rfl, rfl⟩, fun _ => frameGet_frameSet hi hd⟩
private theorem avm_step2 {P : Prog} {fn : FnInfo} {slice : Array Instr} {s : AVM.State} {k : Nat}
    {d0 d1 : Slot} {v0 v1 : UInt64} {ins : Instr} (hc : ∀ k, k < slice.size →
      fn.entry.toNat + k < P.code.size ∧ P.code[fn.entry.toNat + k]? = slice[k]?)
    (hi : s.frame.length = fn.numSlots.toNat) (hpc : s.pc = fn.entry.toNat + k)
    (hg : slice[k]? = some ins) (hk : k + 1 < slice.size)
    (hd0 : d0.toNat < fn.numSlots.toNat) (hd1 : d1.toNat < fn.numSlots.toNat)
    (hs : P.code[s.pc]? = some ins → AVM.step P s = .next
      { s with pc := s.pc + 1, frame := AVM.frameSet (AVM.frameSet s.frame d0 v0) d1 v1 }) :
    ∃ s', s'.pc = fn.entry.toNat + (k + 1) ∧ AvmSteps P s s' ∧ s'.mem = s.mem ∧ s'.frame.length =
      fn.numSlots.toNat ∧ (s'.stk = s.stk ∧ s'.retCount = s.retCount) ∧
      ∀ u, AVM.frameGet s'.frame u = if u = d1 then v1 else if u = d0 then v0 else
      AVM.frameGet s.frame u :=
  ⟨_, by rw [hpc, Nat.add_assoc], avmSteps_one (hs (by rw [hpc, (hc k (Nat.lt_of_succ_lt hk)).2,
    hg])), rfl, by simp [frameSet_length, hi], ⟨rfl, rfl⟩, fun _ => by
    rw [frameGet_frameSet (by simpa [frameSet_length] using hi) hd1, frameGet_frameSet hi hd0]⟩
private def avmMach (P : Prog) (fn : FnInfo) (slice : Array Instr) (hcode : ∀ k, k < slice.size →
    fn.entry.toNat + k < P.code.size ∧ P.code[fn.entry.toNat + k]? = slice[k]?) :
    AddMulMach P fn slice AVM.State (Mem 64) where
  pc s := s.pc; mem s := s.mem; get s u := AVM.frameGet s.frame u
  inv s := s.frame.length = fn.numSlots.toNat
  metaEq s0 s1 := s1.stk = s0.stk ∧ s1.retCount = s0.retCount
  meta_refl _ := ⟨rfl, rfl⟩; meta_trans h1 h2 := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  Steps := AvmSteps P; steps_trans := avmSteps_trans
  rd8 m a v := AVM.memLoad m 8 false a 0xffffffffffffffff = some v
  wr8 m a v m' := AVM.memStore m 8 a v = some m'
  step_addI := @fun _ _ _ _ _ hi hpc hg hk hd _ => avm_step1 hcode hi hpc hg hk hd fun hc => by
    simp [AVM.step, hc, AVM.dstep, Instr.sem, u64_and_allOnes_eq]
  step_shlI3 := @fun _ _ _ _ hi hpc hg hk hd _ => avm_step1 hcode hi hpc hg hk hd fun hc => by
    simp [AVM.step, hc, AVM.dstep, Instr.sem, u64_and_allOnes_eq]
  step_addM := @fun _ _ _ _ _ hi hpc hg hk hd _ _ => avm_step1 hcode hi hpc hg hk hd fun hc => by
    simp [AVM.step, hc, AVM.dstep, Instr.sem, u64_and_allOnes_eq]
  step_movI0 := @fun _ _ _ hi hpc hg hk hd =>
    avm_step1 hcode hi hpc hg hk hd fun hc => by simp [AVM.step, hc, AVM.dstep, Instr.sem]
  step_umulw := @fun _ s _ _ a b hi hpc hg hk hd0 hd1 _ _ => avm_step2 hcode hi hpc hg hk hd0
    hd1 fun hc => by simp [AVM.step, hc, AVM.dstep, Instr.sem, show evalUmulw 64 0xffffffffffffffff
      (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) = (AVM.frameGet s.frame a *
        AVM.frameGet s.frame b, mulHi64 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)) from rfl]
  step_addc := @fun _ _ _ _ _ _ _ hi hpc hg hk hd0 hd1 _ _ _ =>
    avm_step2 hcode hi hpc hg hk hd0 hd1 fun hc => by simp [AVM.step, hc, AVM.dstep, Instr.sem]
  step_ld8 := @fun _ _ _ _ _ hi hpc hg hk hd _ hrd =>
    avm_step1 hcode hi hpc hg hk hd fun hc => by simp [AVM.step, hc, AVM.dstep, Instr.sem, hrd]
  step_st8 := @fun k s v a m' hi hpc hg hk _ _ hwr =>
    ⟨{ s with pc := s.pc + 1, mem := m' }, (by rw [hpc, Nat.add_assoc]), avmSteps_one (by
      simp [AVM.step, show P.code[s.pc]? = some (.st8 v a) from by
        rw [hpc, (hcode k (Nat.lt_of_succ_lt hk)).2, hg], AVM.dstep, Instr.sem, hwr]),
      rfl, hi, ⟨rfl, rfl⟩, fun _ => rfl⟩
  step_jult := @fun k s a b tgt hi hpc hg hk _ _ _ =>
    let npc := if AVM.frameGet s.frame a < AVM.frameGet s.frame b then tgt.toNat else s.pc + 1
    ⟨{ s with pc := npc }, (by dsimp only [npc]; rw [hpc]; split <;> omega), avmSteps_one (by
      simp [AVM.step, show P.code[s.pc]? = some (.jult a b tgt) from by
        rw [hpc, (hcode k (Nat.lt_of_succ_lt hk)).2, hg], AVM.dstep, Instr.sem, npc]),
      rfl, hi, ⟨rfl, rfl⟩, fun _ => rfl⟩
  step_incjlt := @fun k s i lim tgt hi hpc hg hk _ hI _ hne =>
    let vi := AVM.frameGet s.frame i + 1; let f' := AVM.frameSet s.frame i vi
    let npc := if vi < AVM.frameGet f' lim then tgt.toNat else s.pc + 1
    ⟨{ s with pc := npc, frame := f' },
      (by dsimp only [npc]; rw [hpc, frameGet_set_ne s.frame hne.symm]; split <;> omega),
      avmSteps_one (by
        simp [AVM.step, show P.code[s.pc]? = some (.incjlt i lim tgt) from by
          rw [hpc, (hcode k (Nat.lt_of_succ_lt hk)).2, hg], AVM.dstep, Instr.sem, npc, vi, f']),
      rfl, by simp [f', frameSet_length, hi], ⟨rfl, rfl⟩, fun _ => frameGet_frameSet hi hI⟩
  step_jmp := @fun k s tgt hi hpc hg _ =>
    ⟨{ s with pc := tgt.toNat }, (by dsimp only; omega), avmSteps_one (by
      simp [AVM.step, show P.code[s.pc]? = some (.jmp tgt) from by
        rw [hpc, (hcode k (lt_size_of_getElem?_some hg)).2, hg], AVM.dstep, Instr.sem]),
      rfl, hi, ⟨rfl, rfl⟩, fun _ => rfl⟩
private theorem loopAddMulMem64_to_machRunMem {isAddMul : Bool} {bPtr oPtr mul : UInt64} :
    ∀ (n : Nat) (m : Mem 64) (j carry : UInt64) (m' : Mem 64) (carry' : UInt64),
      loopAddMulMem64 isAddMul bPtr oPtr mul m n j carry = some (m', carry') →
      MachRunMem (fun m a v => AVM.memLoad m 8 false a 0xffffffffffffffff = some v)
        (fun m a v m' => AVM.memStore m 8 a v = some m') isAddMul bPtr oPtr mul m n j carry m'
        carry'
  | 0, _, _, _, _, _, h => by unfold loopAddMulMem64 at h; cases h; exact ⟨rfl, rfl⟩
  | n + 1, m, j, carry, m', carry', h => by
    unfold loopAddMulMem64 at h; dsimp only at h
    cases hb : AVM.memLoad m 8 false (bPtr + (j <<< 3)) 0xffffffffffffffff with
    | none => simp [hb] at h | some bv =>
    rw [hb] at h; cases ha : isAddMul <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    · cases hs : AVM.memStore m 8 (oPtr + (j <<< 3)) (mul1Step bv mul carry).1 with
      | none => simp [hs] at h | some m1 =>
      rw [hs] at h; exact ⟨m1, (mul1Step bv mul carry).2, ⟨bv, hb, by simp [hs]⟩,
        loopAddMulMem64_to_machRunMem n m1 (j + 1) _ m' carry' h⟩
    · cases ho : AVM.memLoad m 8 false (oPtr + (j <<< 3)) 0xffffffffffffffff with
      | none => simp [ho] at h | some ov =>
      rw [ho] at h; dsimp only at h
      cases hs : AVM.memStore m 8 (oPtr + (j <<< 3)) (addMul1Step bv ov mul carry).1 with
      | none => simp [hs] at h | some m1 =>
      rw [hs] at h; exact ⟨m1, (addMul1Step bv ov mul carry).2, ⟨bv, hb, ⟨ov, ho, by simp [hs]⟩⟩,
        loopAddMulMem64_to_machRunMem n m1 (j + 1) _ m' carry' h⟩
private theorem frameGet_execAddMul {f : List UInt64} {n : Nat} (hl : f.length = n)
    {sIdx sCarry sZero u : Slot} {lim carry : UInt64} {hz : Bool} (hI : sIdx.toNat < n)
    (hC : sCarry.toNat < n) (hZ : sZero.toNat < n) : AVM.frameGet (if hz then AVM.frameSet
      (AVM.frameSet (AVM.frameSet f sIdx lim) sCarry carry) sZero 0 else AVM.frameSet
      (AVM.frameSet f sIdx lim) sCarry carry) u = if hz && (u == sZero) then 0 else if u = sCarry
      then carry else if u = sIdx then lim else AVM.frameGet f u := by
  have hf1 : (AVM.frameSet f sIdx lim).length = n := by simp [frameSet_length, hl]
  cases hz <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  · simp [frameGet_frameSet hf1 hC, frameGet_frameSet hl hI]
  · rw [frameGet_frameSet (by simp [frameSet_length, hl]) hZ]; by_cases h : u = sZero <;>
      simp [h, frameGet_frameSet hf1 hC, frameGet_frameSet hl hI]

/-- Soundness of `checkAddMulAt` against abstract `AVM.run` execution of `P`. -/
public theorem checkAddMulAt_avm_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : AddMulDesc} {s sExec : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkAddMulAt P.fns fn slice liveIn hdr = some desc)
    (hlen : s.frame.length = fn.numSlots.toNat) (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hexec : execAddMulAVM desc fn.entry.toNat s = some sExec) :
    ∃ k sEnd, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r sEnd) ∧
      sEnd.pc = sExec.pc ∧ sEnd.mem = sExec.mem ∧ sEnd.stk = s.stk ∧
      sEnd.retCount = s.retCount ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame sEnd.frame := by
  unfold checkAddMulAt at hchk; rw [Option.map_eq_some_iff] at hchk
  obtain ⟨⟨d, lay⟩, hm, hdeq⟩ := hchk; subst hdeq
  obtain ⟨off1, foldOff, arch0, archF, cLast, hcon⟩ := matchAddMulAt_contract hm
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  unfold execAddMulAVM execAddMulFrame at hexec; dsimp only at hexec
  cases hzeroOk : (d.hasZeroInit || AVM.frameGet s.frame d.sZero == 0); · simp [hzeroOk] at hexec
  cases hidxLt : decide (AVM.frameGet s.frame d.sIdx < AVM.frameGet s.frame d.sLim)
  · simp [hzeroOk, hidxLt] at hexec
  cases hu4 : (d.unroll4 && ((AVM.frameGet s.frame d.sLim - AVM.frameGet s.frame d.sIdx) &&&
      3 != 0)); rotate_left; · simp [hzeroOk, hidxLt, hu4] at hexec
  simp only [hzeroOk, hidxLt, hu4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexec
  let idx0 := AVM.frameGet s.frame d.sIdx; let lim := AVM.frameGet s.frame d.sLim
  let bPtr := AVM.frameGet s.frame d.sB; let oPtr := AVM.frameGet s.frame d.sO
  let mul := AVM.frameGet s.frame d.sMul; let carry0 := AVM.frameGet s.frame d.sCarry
  have hidxLt' : idx0 < lim := of_decide_eq_true hidxLt
  cases hloop : loopAddMulMem64 d.isAddMul bPtr oPtr mul s.mem (lim - idx0).toNat idx0 carry0 with
  | none => simp [lim, idx0, bPtr, oPtr, mul, carry0, hloop] at hexec | some pM =>
  rcases pM with ⟨m', carryF⟩; dsimp only [lim, idx0, bPtr, oPtr, mul, carry0] at hloop
  rw [hloop] at hexec; dsimp only at hexec; injection hexec with hsEx
  have hcnt := UInt64.toNat_sub_of_le lim idx0 (UInt64.le_of_lt hidxLt')
  obtain ⟨hqDiv, hqPos⟩ := u4_q_div (n := (lim - idx0).toNat) (u4 := d.unroll4)
      (by rw [hcnt]; exact Nat.sub_pos_of_lt hidxLt') fun hu => by
    have h0 := congrArg UInt64.toNat (show ((lim - idx0) &&& 3) = 0 from by
      dsimp only [lim, idx0]; simpa [hu, bne_eq_false_iff_eq] using hu4)
    rw [UInt64.toNat_and] at h0; change (lim - idx0).toNat &&& (2 ^ 2 - 1) = 0 at h0
    rw [Nat.and_two_pow_sub_one_eq_mod] at h0; omega
  have hzOr : d.hasZeroInit = true ∨ AVM.frameGet s.frame d.sZero = 0 := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using hzeroOk
  obtain ⟨sEnd, ⟨k, hk, hr⟩, hmEnd, hiEnd, hmtEnd, hpcEnd, hjEnd, hcarEnd, hzEnd, hagrEnd⟩ :=
    loop_mach_steps (avmMach P fn slice hcode) hcon ((lim - idx0).toNat / if d.unroll4 then 4 else
      1) hqPos (by rw [← hqDiv, hcnt]; exact Nat.add_sub_cancel' (UInt64.le_of_lt hidxLt'))
      lim.toNat_lt ⟨hlen, hpc, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hzOr,
        fun _ _ _ _ _ => rfl⟩ (hqDiv ▸ (@loopAddMulMem64_to_machRunMem d.isAddMul bPtr oPtr mul
          (lim - idx0).toNat s.mem idx0 carry0 m' carryF hloop))
  refine ⟨k, sEnd, hk, hr, hsEx ▸ hpcEnd, hsEx ▸ hmEnd, hmtEnd.1, hmtEnd.2, ?_, hiEnd,
    hcon.exit_live_sz, fun v hv hlv => ?_⟩
  · rw [← hsEx]; cases d.hasZeroInit <;> simp [frameSet_length, hlen]
  · let u : Slot := UInt16.ofNat v
    have huN : u.toNat = v := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv hcon.ns_le)
    rw [← huN]; change AVM.frameGet sExec.frame u = AVM.frameGet sEnd.frame u; rw [← hsEx]
    rw [frameGet_execAddMul hlen hcon.regs.sIdx_lt hcon.regs.sCarry_lt hcon.regs.sZero_lt]
    exact (slot_agree_of_loop hzEnd hcarEnd hjEnd hagrEnd (huN ▸ hlv)).symm

end LeanQbe.T.FastInterp
