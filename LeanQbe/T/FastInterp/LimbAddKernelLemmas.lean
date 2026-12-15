/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.LimbAddKernel
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.FuseLiveLemmas
public import LeanQbe.T.FastInterp.AVMFrameLemmas

import LeanQbe.T.FastInterp.FrameLemmas
import LeanQbe.T.FastInterp.KernelProofBase
import LeanQbe.T.FastInterp.KernelMatchKit
import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Soundness & Refinement Proofs for `LimbAddKernel` (`LeanQbe.T.FastInterp.LimbAddKernelLemmas`)

Establishes (`<= std3`, `0` sorry, `0` warnings):
1. `limbAddStep_eq_evalAddc`: exact agreement with `Descr.evalAddc 64 0xffffffffffffffff`.
2. `limbAddNCore_refines_mem64` & `runLimbAddRaw_refines_execAVM`: zero-bounds-check pure-Lean
   `ByteArray` `mpn_add_n` kernel refines `execLimbAddAVM` under `MemRefines`.
3. `execLimbAddFrame_refines_AVM` & `execLimbAddHi_refines_frame`: abstract and flat-`ByteArray`
   frame executors agree with `execLimbAddAVM` (ready for `Pack64VM` wiring).
4. `checkLimbAddAt_sound`: exact multi-iteration equivalence between recognized bytecode
   (`AVM.run P`, covering 17-op conditional-src, 11-op unconditional-src, and 18-op
   4×-unrolled `ld8x`/`st8x` `mpn_add_n`) and `execLimbAddAVM`, matching traps, memory, `stk`,
   `retCount`, exit PC, and `FrameAgree` on all live exit slots.
5. `limbAdd_concrete_equiv`: end-to-end concrete `execLimbAddFrame` ↔ `AVM.run` theorem.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T
open LeanQbe.T.Native
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

/-! ## 0. Compact Combinators & Shared Helpers -/

private theorem ba2 {a b : Bool} {R : Prop} (h : (a && b) = true)
    (k : a = true → b = true → R) : R :=
  let ⟨ha, hb⟩ := (Bool.and_eq_true a b).mp h; k ha hb

private theorem ba3 {a b c : Bool} {R : Prop} (h : (a && b && c) = true)
    (k : a = true → b = true → c = true → R) : R :=
  ba2 h fun h1 hc => ba2 h1 fun ha hb => k ha hb hc

private theorem ba4 {a b c d : Bool} {R : Prop} (h : (a && b && c && d) = true)
    (k : a = true → b = true → c = true → d = true → R) : R :=
  ba2 h fun h1 hd => ba3 h1 fun ha hb hc => k ha hb hc hd

private theorem ba5 {a b c d e : Bool} {R : Prop} (h : (a && b && c && d && e) = true)
    (k : a = true → b = true → c = true → d = true → e = true → R) : R :=
  ba2 h fun h1 he => ba4 h1 fun ha hb hc hd => k ha hb hc hd he

private theorem ba9 {a b c d e f g i j : Bool} {R : Prop}
    (h : (a && b && c && d && e && f && g && i && j) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true →
      g = true → i = true → j = true → R) : R :=
  ba5 h fun h1 hf hg hi hj => ba5 h1 fun ha hb hc hd he => k ha hb hc hd he hf hg hi hj

private theorem opt_bind_elim {α β : Type} {x : Option α} {f : α → Option β} {y : β} {R : Prop}
    (h : (x >>= f) = some y) (k : ∀ a, x = some a → f a = some y → R) : R := by
  cases x with | none => cases h | some a => exact k a rfl h

private theorem la_lt_add0 {st n sz : Nat} (h : st + n < sz) : st < sz :=
  Nat.lt_of_le_of_lt (Nat.le_add_right st n) h

private theorem la_lt_add {st k n sz : Nat} (h : st + n < sz) (hk : k ≤ n) : st + k < sz :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hk st) h

private theorem la_lt_add2 {st a b n sz : Nat} (h : st + n < sz) (hk : a + b ≤ n) :
    st + a + b < sz :=
  Nat.add_assoc st a b ▸ la_lt_add h hk

private theorem nat_add_eq_of_sub {a b d : Nat} (hle : a ≤ b) (hsub : b - a = d) : a + d = b := by
  rw [← hsub, Nat.add_comm, Nat.sub_add_cancel hle]

private theorem nat_add_le_of_sub {a b d k : Nat} (hle : a ≤ b) (hsub : b - a = d) (hk : k ≤ d) :
    a + k ≤ b := by
  rw [← nat_add_eq_of_sub hle hsub]; exact Nat.add_le_add_left hk a

private theorem la_frameSet_len {f : List UInt64} {s : Slot} {v : UInt64} {ns : Nat}
    (h : f.length = ns) : (AVM.frameSet f s v).length = ns := by
  unfold AVM.frameSet; rw [List.length_set, h]

private theorem la_bool_not_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b; cases h; rfl

private theorem la_slotNotIn_ne {s x : Slot} {L : List Slot}
    (h : slotNotIn s L = true) (hx : x ∈ L) : s ≠ x :=
  (bne_iff_ne.mp (List.all_eq_true.mp h x hx)).symm

private theorem la_all_lt {s : Slot} {L : List Slot} {ns : Nat}
    (h : L.all (·.toNat < ns) = true) (hs : s ∈ L) : s.toNat < ns :=
  of_decide_eq_true (List.all_eq_true.mp h s hs)

private theorem la_all_dead {u : Nat} {t : Slot} {L : List Slot} {row : Array Bool}
    (h : L.all (fun s => !(row.getD s.toNat false)) = true) (ht : t ∈ L)
    (hlv : row.getD u false = true) : u ≠ t.toNat := by
  have hd : (!(row.getD t.toNat false)) = true := List.all_eq_true.mp h t ht
  intro heq; rw [heq] at hlv; rw [hlv] at hd; cases hd

private theorem la_all_dead_or {u : Nat} {t sCarry : Slot} {L : List Slot} {row : Array Bool}
    (h : L.all (fun s => s == sCarry || !(row.getD s.toNat false)) = true) (ht : t ∈ L)
    (hvC : u ≠ sCarry.toNat) (hlv : row.getD u false = true) : u ≠ t.toNat := by
  have hd := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp h t ht)
  intro heq
  rcases hd with hc | hnd
  · exact hvC (heq.trans (congrArg UInt16.toNat (beq_iff_eq.mp hc)))
  · rw [heq] at hlv; rw [hlv] at hnd; cases hnd

private theorem la_run_compose {P : Prog} {s s1 s2 : AVM.State} {k1 k2 : Nat}
    (h1 : ∀ r, AVM.run P (k1 + r) s = AVM.run P r s1)
    (h2 : ∀ r, AVM.run P (k2 + r) s1 = AVM.run P r s2) :
    ∀ r, AVM.run P (k1 + k2 + r) s = AVM.run P r s2 :=
  fun r => (Nat.add_assoc k1 k2 r ▸ h1 (k2 + r)).trans (h2 r)

private theorem la_trap_compose {P : Prog} {s s1 : AVM.State} {k1 k2 : Nat}
    (h1 : ∀ r, AVM.run P (k1 + r) s = AVM.run P r s1)
    (h2 : ∀ r, AVM.run P (k2 + 1 + r) s1 = .trap) :
    ∀ r, AVM.run P (k1 + k2 + 1 + r) s = .trap :=
  fun r => by
    rw [Nat.add_assoc k1 k2 1, Nat.add_assoc k1 (k2 + 1) r, h1]; exact h2 r

private theorem la_frameAgree_base {ns : Nat} {row : Array Bool} {f0 f1 : List UInt64}
    {sIdx sCarry : Slot} {limV c1 : UInt64}
    (hlen0 : f0.length = ns) (hlen1 : f1.length = ns) (hrow : row.size = ns)
    (hne : sIdx ≠ sCarry) (hiLt : sIdx.toNat < ns) (hcLt : sCarry.toNat < ns)
    (hIdx : AVM.frameGet f1 sIdx = limV) (hCarry : AVM.frameGet f1 sCarry = c1)
    (hlive : ∀ v, v < ns → v ≠ sIdx.toNat → v ≠ sCarry.toNat →
      row.getD v false = true → f1.getD v 0 = f0.getD v 0) :
    FrameAgree ns row (AVM.frameSet (AVM.frameSet f0 sIdx limV) sCarry c1) f1 := by
  refine ⟨la_frameSet_len (la_frameSet_len hlen0), hlen1, hrow, fun v hvLt hvLive => ?_⟩
  by_cases hvC : v = sCarry.toNat
  · rw [list_getD_eq_frameGet _ sCarry hvC, list_getD_eq_frameGet _ sCarry hvC,
      frameGet_frameSet_self _ (by rw [la_frameSet_len hlen0]; exact hcLt), hCarry]
  · by_cases hvI : v = sIdx.toNat
    · rw [list_getD_eq_frameGet _ sIdx hvI, list_getD_eq_frameGet _ sIdx hvI,
        frameGet_set_ne _ hne, frameGet_frameSet_self _ (hlen0.symm ▸ hiLt), hIdx]
    · rw [frameSet_getD_ne _ _ _ hvC, frameSet_getD_ne _ _ _ hvI]
      exact (hlive v hvLt hvI hvC hvLive).symm

private theorem la_frameAgree_step {ns : Nat} {row : Array Bool} {f0 f1 f2 : List UInt64}
    {sIdx sCarry : Slot} {lim0 lim1 c' : UInt64}
    (hlen0 : f0.length = ns) (hlen1 : f1.length = ns) (hrow : row.size = ns)
    (hne : sIdx ≠ sCarry) (hiLt : sIdx.toNat < ns) (hcLt : sCarry.toNat < ns)
    (hlive1 : ∀ v, v < ns → v ≠ sIdx.toNat → v ≠ sCarry.toNat →
      row.getD v false = true → f1.getD v 0 = f0.getD v 0)
    (hag2 : FrameAgree ns row (AVM.frameSet (AVM.frameSet f1 sIdx lim1) sCarry c') f2)
    (hLim : lim1 = lim0) :
    FrameAgree ns row (AVM.frameSet (AVM.frameSet f0 sIdx lim0) sCarry c') f2 := by
  refine ⟨la_frameSet_len (la_frameSet_len hlen0), hag2.2.1, hrow, fun v hvLt hvLive => ?_⟩
  have h2v := hag2.2.2.2 v hvLt hvLive
  by_cases hvC : v = sCarry.toNat
  · rw [← h2v, list_getD_eq_frameGet _ sCarry hvC, list_getD_eq_frameGet _ sCarry hvC,
      frameGet_frameSet_self _ (by rw [la_frameSet_len hlen0]; exact hcLt),
      frameGet_frameSet_self _ (by rw [la_frameSet_len hlen1]; exact hcLt)]
  · by_cases hvI : v = sIdx.toNat
    · rw [← h2v, list_getD_eq_frameGet _ sIdx hvI, list_getD_eq_frameGet _ sIdx hvI,
        frameGet_set_ne _ hne, frameGet_set_ne _ hne,
        frameGet_frameSet_self _ (hlen0.symm ▸ hiLt),
        frameGet_frameSet_self _ (hlen1.symm ▸ hiLt), hLim]
    · rw [← h2v, frameSet_getD_ne _ _ _ hvC, frameSet_getD_ne _ _ _ hvI,
        frameSet_getD_ne _ _ _ hvC, frameSet_getD_ne _ _ _ hvI]
      exact (hlive1 v hvLt hvI hvC hvLive).symm

/-! ## 1. Arithmetic & Concrete `ByteArray` ↔ `Mem 64` Refinement -/

public theorem limbAddStep_eq_evalAddc (a b c : UInt64) :
    limbAddStep a b c = evalAddc 64 0xffffffffffffffff a b c := by
  unfold limbAddStep evalAddc; simp

private theorem memLoad8_eq_loadBytes {m : Mem 64} {addr v : UInt64}
    (h : AVM.memLoad m 8 false addr 0xffffffffffffffff = some v) :
    ∃ bs : List UInt8, m.loadBytes addr.toBitVec 8 = some bs ∧
      v = UInt64.ofNat (Nat.ofBytes bs) := by
  unfold AVM.memLoad at h
  refine opt_bind_elim h fun z hz heq => ?_
  rw [ite_eq_right Bool.false_ne_true] at heq
  injection heq with hv; subst hv
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hz
  obtain ⟨bs, hbs, rfl⟩ := hz
  exact ⟨bs, hbs, by rw [u64_and_allOnes_eq, int_ofBytes_eq_nat_ofBytes, Int.toNat_natCast]⟩

private theorem int_toBytes_natCast_add (n k : Nat) :
    Int.toBytes n (k : Int) = Nat.toBytes n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    dsimp only [Int.toBytes, Nat.toBytes, Int.take, Nat.take]
    have hmod : ((k : Int) % (2 : Int) ^ 8).toNat = k % 2 ^ 8 := by
      rw [show (2 : Int) ^ 8 = ((2 ^ 8 : Nat) : Int) by decide, ← Int.natCast_emod]; rfl
    have hdiv : (k : Int) / 256 = ((k / 256 : Nat) : Int) := rfl
    rw [hmod, hdiv, ih (k / 256)]

private theorem st8_refines_memStore_add {mem : ByteArray} {m m' : Mem 64} {addr val : UInt64}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hst : AVM.memStore m 8 addr val = some m')
    (h : addr.toUSize.toNat + 7 < mem.size) :
    (st8 mem addr.toUSize val h hsz).size = mem.size ∧
      MemRefines (st8 mem addr.toUSize val h hsz) m' := by
  unfold AVM.memStore at hst
  cases hli : m.loadInt addr.toBitVec 8 with
  | none => rw [hli] at hst; cases hst
  | some z =>
    rw [hli] at hst; injection hst with hm'; subst hm'
    rw [mem_loadInt_def, Option.map_eq_some_iff] at hli; obtain ⟨oldBs, hload, -⟩ := hli
    have hfit := (memRefines_loadBytes href hsz (by decide) hload).1
    have hoff : addr.toUSize.toNat = addr.toBitVec.toNat := by
      have ha : addr.toNat = addr.toBitVec.toNat := rfl
      have haLt : addr.toNat < USize.size :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 8) hfit) hsz
      rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt haLt]; exact ha
    let mem' := writeBytesNatIn mem addr.toBitVec.toNat 8 val.toNat
    have hmem'_sz : mem'.size = mem.size := writeBytesNatIn_size ..
    have hmem'_list : mem'.data.toList =
        mem.data.toList.take addr.toBitVec.toNat ++ Nat.toBytes 8 val.toNat ++
        mem.data.toList.drop (addr.toBitVec.toNat + 8) :=
      writeBytesNatIn_data_toList mem addr.toBitVec.toNat 8 val.toNat hfit
    have hst_eq : st8 mem addr.toUSize val h hsz = mem' := by
      rw [st8_eq_spec]; unfold st8Spec stKSpec; rw [hoff]
    have hm'_eq : m.storeInt addr.toBitVec 8 (val.toNat : Int) =
        m.storeBytes addr.toBitVec (Nat.toBytes 8 val.toNat) := by
      rw [mem_storeInt_def, int_toBytes_natCast_add]
    rw [hst_eq, hm'_eq]
    exact ⟨hmem'_sz, memRefines_storeBytes href hsz (by decide) hload
      (Nat.toBytes_length 8 val.toNat) hmem'_sz hmem'_list⟩

private theorem readLimbAddFast1_eq_mem64 {mem : ByteArray} {m : Mem 64}
    (len? : Option UInt64) (base i : UInt64) (hsz : mem.size < USize.size)
    (hok : limbAddSrc1OkU64 len?.isSome mem.size.toUInt64 i base (len?.getD 0) = true)
    {av : UInt64} (href : MemRefines mem m)
    (hread : readLimbAddMem64 m base len? i = some av) :
    readLimbAddFast1 len?.isSome i base (len?.getD 0) mem hsz hok = av := by
  cases len? with
  | none =>
    dsimp only [Option.isSome_none, Option.getD_none,
      readLimbAddMem64, readLimbAddFast1] at hok hread ⊢
    obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes hread
    exact ld8_of_loadBytes href hsz hload (limbAddAddr8OkU64_lt hsz hok)
  | some len =>
    dsimp only [Option.isSome_some, Option.getD_some,
      readLimbAddMem64, readLimbAddFast1] at hok hread ⊢
    by_cases hc : i < len
    · rw [ite_eq_left hc] at hread; rw [dite_eq_left rfl, dite_eq_left hc]
      obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes hread
      have hok' : limbAddAddr8OkU64 mem.size.toUInt64 (limbAddAddr base i) = true := by
        unfold limbAddSrc1OkU64 at hok; rw [decide_eq_true hc] at hok; exact hok
      exact ld8_of_loadBytes href hsz hload (limbAddAddr8OkU64_lt hsz hok')
    · rw [ite_eq_right hc] at hread; rw [dite_eq_left rfl, dite_eq_right hc]
      exact Option.some.inj hread

private theorem readLimbAddFast_eq_mem64 {mem : ByteArray} {m : Mem 64}
    (len? : Option UInt64) (base i lim : UInt64) (hsz : mem.size < USize.size) (hlt : i < lim)
    (hsafe : limbAddSrcSafe len?.isSome i lim base (len?.getD 0) mem.size)
    {av : UInt64} (href : MemRefines mem m)
    (hread : readLimbAddMem64 m base len? i = some av) :
    readLimbAddFast len?.isSome i lim base (len?.getD 0) mem hsz hlt hsafe = av := by
  cases len? with
  | none =>
    dsimp only [Option.isSome_none, Option.getD_none,
      readLimbAddMem64, readLimbAddFast] at hsafe hread ⊢
    obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes hread
    exact ld8_of_loadBytes href hsz hload (limbAddRangeSafe_addr_ok hsafe hsz hlt)
  | some len =>
    dsimp only [Option.isSome_some, Option.getD_some,
      readLimbAddMem64, readLimbAddFast] at hsafe hread ⊢
    by_cases hc : i < len
    · rw [ite_eq_left hc] at hread; rw [dite_eq_left rfl, dite_eq_left hc]
      obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes hread
      have hltHi : i < (if len < lim then len else lim) := by
        by_cases hll : len < lim
        · rw [ite_eq_left hll]; exact hc
        · rw [ite_eq_right hll]; exact hlt
      exact ld8_of_loadBytes href hsz hload (limbAddRangeSafe_addr_ok hsafe hsz hltHi)
    · rw [ite_eq_right hc] at hread; rw [dite_eq_left rfl, dite_eq_right hc]
      exact Option.some.inj hread

private theorem u64_add1_toNat {i lim : UInt64} (hlt : i < lim) :
    (i + 1).toNat = i.toNat + 1 := by
  have hltN : i.toNat < lim.toNat := hlt
  have hno : i.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hltN lim.toNat_lt
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hno]

private theorem opt_map_isSome {α β : Type} (o : Option α) (f : α → β) :
    (o.map f).isSome = o.isSome := by
  cases o <;> rfl

public theorem limbAddNCore_refines_mem64 {desc : LimbAddDesc} {f : List UInt64} {lim : UInt64} :
    ∀ (n : Nat) (i c : UInt64) (m m' : Mem 64) (c' : UInt64) (mem : ByteArray)
      (hsafe : LimbAddLoopSafe desc.sAlen?.isSome desc.sBlen?.isSome i lim
        (AVM.frameGet f desc.sAbase) ((desc.sAlen?.map (AVM.frameGet f)).getD 0)
        (AVM.frameGet f desc.sBbase) ((desc.sBlen?.map (AVM.frameGet f)).getD 0)
        (AVM.frameGet f desc.sObase) mem.size),
      lim.toNat - i.toNat = n →
      MemRefines mem m →
      limbAddLoopMem64 desc f lim n i c m = some (c', m') →
      let res := limbAddNCore desc.sAlen?.isSome desc.sBlen?.isSome i lim c
        (AVM.frameGet f desc.sAbase) ((desc.sAlen?.map (AVM.frameGet f)).getD 0)
        (AVM.frameGet f desc.sBbase) ((desc.sBlen?.map (AVM.frameGet f)).getD 0)
        (AVM.frameGet f desc.sObase) mem hsafe
      res.1 = c' ∧ res.2.size = mem.size ∧ MemRefines res.2 m' := by
  intro n; induction n with
  | zero =>
    intro i c m m' c' mem hsafe hdiff href hloop
    have hnot : ¬ (i < lim) := fun hlt =>
      Nat.not_le_of_gt hlt (Nat.le_of_sub_eq_zero hdiff)
    dsimp only [limbAddLoopMem64] at hloop
    injection hloop with hlp; rcases Prod.mk.inj hlp with ⟨rfl, rfl⟩
    unfold limbAddNCore; rw [dite_eq_right hnot]; exact ⟨rfl, rfl, href⟩
  | succ k ih =>
    intro i c m m' c' mem hsafe hdiff href hloop
    have hlt : i < lim := UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_sub_eq_succ hdiff)
    unfold limbAddLoopMem64 at hloop; rw [ite_eq_left hlt] at hloop
    cases hst : stepLimbAddMem64 desc f i c m with
    | none => rw [hst] at hloop; cases hloop
    | some p =>
      obtain ⟨cout, m1⟩ := p; rw [hst] at hloop; dsimp only at hloop
      unfold stepLimbAddMem64 at hst; dsimp only at hst
      cases hrA : readLimbAddMem64 m (AVM.frameGet f desc.sAbase)
          (desc.sAlen?.map (AVM.frameGet f)) i with
      | none => rw [hrA] at hst; cases hst
      | some av =>
        rw [hrA] at hst; dsimp only at hst
        cases hrB : readLimbAddMem64 m (AVM.frameGet f desc.sBbase)
            (desc.sBlen?.map (AVM.frameGet f)) i with
        | none => rw [hrB] at hst; cases hst
        | some bv =>
          rw [hrB] at hst; dsimp only at hst
          cases hms : AVM.memStore m 8 (limbAddAddr (AVM.frameGet f desc.sObase) i)
              (limbAddStep av bv c).1 with
          | none => rw [hms] at hst; cases hst
          | some mStore =>
            rw [hms] at hst
            injection hst with h1; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
            have hAis := opt_map_isSome desc.sAlen? (AVM.frameGet f)
            have hBis := opt_map_isSome desc.sBlen? (AVM.frameGet f)
            have hAvEq : readLimbAddFast desc.sAlen?.isSome i lim (AVM.frameGet f desc.sAbase)
                ((desc.sAlen?.map (AVM.frameGet f)).getD 0) mem hsafe.1 hlt
                  (hsafe.2 hlt).1 = av := by
              have h := readLimbAddFast_eq_mem64 (desc.sAlen?.map (AVM.frameGet f))
                (AVM.frameGet f desc.sAbase) i lim hsafe.1 hlt
                (hAis.symm ▸ (hsafe.2 hlt).1) href hrA
              simpa [hAis] using h
            have hBvEq : readLimbAddFast desc.sBlen?.isSome i lim (AVM.frameGet f desc.sBbase)
                ((desc.sBlen?.map (AVM.frameGet f)).getD 0) mem hsafe.1 hlt
                  (hsafe.2 hlt).2.1 = bv := by
              have h := readLimbAddFast_eq_mem64 (desc.sBlen?.map (AVM.frameGet f))
                (AVM.frameGet f desc.sBbase) i lim hsafe.1 hlt
                (hBis.symm ▸ (hsafe.2 hlt).2.1) href hrB
              simpa [hBis] using h
            have hOut := limbAddRangeSafe_addr_ok (hsafe.2 hlt).2.2 hsafe.1 hlt
            obtain ⟨hsz1, href1⟩ := st8_refines_memStore_add href hsafe.1 hms hOut
            have hsafe1 := hsz1.symm ▸ limbAddLoopSafe_step hsafe hlt
            have hdiff1 : lim.toNat - (i + 1).toNat = k := by
              rw [u64_add1_toNat hlt, Nat.sub_add_eq, hdiff]; rfl
            obtain ⟨h1, h2, h3⟩ := ih (i + 1) (limbAddStep av bv c).2 mStore m' c'
              (st8 mem (limbAddAddr (AVM.frameGet f desc.sObase) i).toUSize
                (limbAddStep av bv c).1 hOut hsafe.1) hsafe1 hdiff1 href1 hloop
            dsimp only; rw [limbAddNCore, dite_eq_left hlt]
            simp only [hAvEq, hBvEq]; exact ⟨h1, h2.trans hsz1, h3⟩

private theorem runLimbAddTail_eq_core (condA condB : Bool)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray)
    (hchk : checkLimbAddTailBounds condA condB i lim pA na pB nb pOut mem = true)
    (hlt : i < lim)
    (hsafe : LimbAddLoopSafe condA condB i lim pA na pB nb pOut mem.size) :
    runLimbAddTail condA condB i lim c pA na pB nb pOut mem =
      let res := limbAddNCore condA condB i lim c pA na pB nb pOut mem hsafe
      some (lim, res.1, res.2) := by
  unfold runLimbAddTail runLimbAddTailOk
  rw [dite_eq_left hchk, dite_eq_left hlt]
  cases condA <;> cases condB <;> rfl

private theorem limbAddRangeOk_to_safe {sz : Nat} (hsz : sz < USize.size) {lo hi base : UInt64}
    (hok : limbAddRangeOkU64 sz.toUInt64 lo hi base = true) :
    limbAddRangeSafe lo hi base sz := by
  intro hlt
  unfold limbAddRangeOkU64 at hok
  rw [decide_eq_true hlt, Bool.not_true, Bool.false_or] at hok
  refine ba2 hok fun hbB hhiB => ?_
  have hb := of_decide_eq_true hbB; have hhi := of_decide_eq_true hhiB
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : sz.toUInt64.toNat = sz := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hsz husz)
  have hsub : (sz.toUInt64 - base).toNat = sz - base.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hb, hszNat]
  have hshr : ((sz.toUInt64 - base) >>> 3).toNat = (sz - base.toNat) / 8 := by
    rw [UInt64.toNat_shiftRight, show (3 : UInt64).toNat % 64 = 3 from rfl, hsub,
      Nat.shiftRight_eq_div_pow]
  have hbN : base.toNat ≤ sz := hszNat ▸ hb
  have hhiN : hi.toNat ≤ (sz - base.toNat) / 8 := hshr ▸ hhi
  exact Nat.add_comm (hi.toNat * 8) base.toNat ▸
    Nat.add_le_of_le_sub hbN (Nat.mul_le_of_le_div 8 hi.toNat (sz - base.toNat) hhiN)

private theorem limbAddTailBounds_to_safe {condA condB : Bool} {i lim pA na pB nb pOut : UInt64}
    {mem : ByteArray} (hsz : mem.size < USize.size)
    (htail : checkLimbAddTailBounds condA condB i lim pA na pB nb pOut mem = true) :
    LimbAddLoopSafe condA condB i lim pA na pB nb pOut mem.size := by
  refine ⟨hsz, fun hlt => ?_⟩
  unfold checkLimbAddTailBounds at htail
  rw [dite_eq_left hsz, decide_eq_true hlt, Bool.not_true, Bool.false_or] at htail
  refine ba3 htail fun hA hB hO => ?_
  have srcOf : ∀ {isCond : Bool} {base len : UInt64},
      limbAddSrcOkU64 isCond mem.size.toUInt64 i lim base len = true →
      limbAddSrcSafe isCond i lim base len mem.size := fun {isCond} _ _ hs => by
    cases isCond <;> exact limbAddRangeOk_to_safe hsz hs
  exact ⟨srcOf hA, srcOf hB, limbAddRangeOk_to_safe hsz hO⟩

private theorem checkLimbAddBounds_elim {condA condB : Bool} {i lim pA na pB nb pOut : UInt64}
    {mem : ByteArray}
    (hchk : checkLimbAddBounds condA condB i lim pA na pB nb pOut mem = true) :
    mem.size < USize.size ∧
      limbAddSrc1ModeOkU64 condA condB mem.size.toUInt64 i lim pA na = true ∧
      limbAddSrc1OkU64 condB mem.size.toUInt64 i pB nb = true ∧
      limbAddAddr8OkU64 mem.size.toUInt64 (limbAddAddr pOut i) = true ∧
      checkLimbAddTailBounds condA condB (i + 1) lim pA na pB nb pOut mem = true := by
  unfold checkLimbAddBounds at hchk
  by_cases hsz : mem.size < USize.size
  · rw [dite_eq_left hsz] at hchk
    exact ba4 hchk fun h1 h2 h3 h4 => ⟨hsz, h1, h2, h3, h4⟩
  · rw [dite_eq_right hsz] at hchk; cases hchk

private theorem execLimbAddFrame_eq (desc : LimbAddDesc) (f : List UInt64) (mem : ByteArray) :
    execLimbAddFrame desc f mem =
      match runLimbAddRaw desc.sAlen?.isSome desc.sBlen?.isSome
          (AVM.frameGet f desc.sIdx) (AVM.frameGet f desc.sLim) (AVM.frameGet f desc.sCarry)
          (AVM.frameGet f desc.sAbase) ((desc.sAlen?.map (AVM.frameGet f)).getD 0)
          (AVM.frameGet f desc.sBbase) ((desc.sBlen?.map (AVM.frameGet f)).getD 0)
          (AVM.frameGet f desc.sObase) mem with
      | none => none
      | some (i', c', mem') =>
        some (AVM.frameSet (AVM.frameSet f desc.sIdx i') desc.sCarry c', mem') := by
  unfold execLimbAddFrame; cases desc.sAlen? <;> cases desc.sBlen? <;> rfl

public theorem runLimbAddRaw_refines_execAVM {desc : LimbAddDesc} {fnEntry : Nat}
    {s sExec : AVM.State} {mem : ByteArray}
    (href : MemRefines mem s.mem)
    (hexec : execLimbAddAVM desc fnEntry s = some sExec)
    (hchk : checkLimbAddBounds desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
      (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
      (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
      (AVM.frameGet s.frame desc.sObase) mem = true) :
    ∃ i' c' mem',
      runLimbAddRaw desc.sAlen?.isSome desc.sBlen?.isSome
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
        (AVM.frameGet s.frame desc.sCarry)
        (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
        (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
        (AVM.frameGet s.frame desc.sObase) mem = some (i', c', mem') ∧
      sExec = { s with
        pc := fnEntry + desc.exitOff
        frame := AVM.frameSet (AVM.frameSet s.frame desc.sIdx i') desc.sCarry c'
        mem := sExec.mem } ∧
      mem'.size = mem.size ∧ MemRefines mem' sExec.mem := by
  unfold execLimbAddAVM at hexec; dsimp only at hexec
  cases hst : stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sCarry) s.mem with
  | none => rw [hst] at hexec; cases hexec
  | some p1 =>
    obtain ⟨c1, m1⟩ := p1; rw [hst] at hexec; dsimp only at hexec
    unfold stepLimbAddMem64 at hst; dsimp only at hst
    cases hrA : readLimbAddMem64 s.mem (AVM.frameGet s.frame desc.sAbase)
        (desc.sAlen?.map (AVM.frameGet s.frame)) (AVM.frameGet s.frame desc.sIdx) with
    | none => rw [hrA] at hst; cases hst
    | some av =>
      rw [hrA] at hst; dsimp only at hst
      cases hrB : readLimbAddMem64 s.mem (AVM.frameGet s.frame desc.sBbase)
          (desc.sBlen?.map (AVM.frameGet s.frame)) (AVM.frameGet s.frame desc.sIdx) with
      | none => rw [hrB] at hst; cases hst
      | some bv =>
        rw [hrB] at hst; dsimp only at hst
        cases hms : AVM.memStore s.mem 8
            (limbAddAddr (AVM.frameGet s.frame desc.sObase) (AVM.frameGet s.frame desc.sIdx))
            (limbAddStep av bv (AVM.frameGet s.frame desc.sCarry)).1 with
        | none => rw [hms] at hst; cases hst
        | some mStore =>
          rw [hms] at hst; injection hst with h1; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          obtain ⟨hsz, hp1, hp2, hp3, hp4⟩ := checkLimbAddBounds_elim hchk
          have hsrc1A := limbAddSrc1ModeOkU64_to_src1 hp1
          have hAis := opt_map_isSome desc.sAlen? (AVM.frameGet s.frame)
          have hBis := opt_map_isSome desc.sBlen? (AVM.frameGet s.frame)
          have hAvEq : readLimbAddFast1 desc.sAlen?.isSome (AVM.frameGet s.frame desc.sIdx)
              (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
              mem hsz hsrc1A = av := by
            have h := readLimbAddFast1_eq_mem64 (desc.sAlen?.map (AVM.frameGet s.frame))
              (AVM.frameGet s.frame desc.sAbase) (AVM.frameGet s.frame desc.sIdx) hsz
              (hAis.symm ▸ hsrc1A) href hrA
            simpa [hAis] using h
          have hBvEq : readLimbAddFast1 desc.sBlen?.isSome (AVM.frameGet s.frame desc.sIdx)
              (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
              mem hsz hp2 = bv := by
            have h := readLimbAddFast1_eq_mem64 (desc.sBlen?.map (AVM.frameGet s.frame))
              (AVM.frameGet s.frame desc.sBbase) (AVM.frameGet s.frame desc.sIdx) hsz
              (hBis.symm ▸ hp2) href hrB
            simpa [hBis] using h
          have hOut := limbAddAddr8OkU64_lt hsz hp3
          obtain ⟨hsz1, href1⟩ := st8_refines_memStore_add href hsz hms hOut
          let mem1 := st8 mem (limbAddAddr (AVM.frameGet s.frame desc.sObase)
            (AVM.frameGet s.frame desc.sIdx)).toUSize
            (limbAddStep av bv (AVM.frameGet s.frame desc.sCarry)).1 hOut hsz
          have htailChk : checkLimbAddTailBounds desc.sAlen?.isSome desc.sBlen?.isSome
              (AVM.frameGet s.frame desc.sIdx + 1) (AVM.frameGet s.frame desc.sLim)
              (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
              (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
              (AVM.frameGet s.frame desc.sObase) mem1 = true := by
            unfold checkLimbAddTailBounds; rw [hsz1]; exact hp4
          have hrawEq : runLimbAddRaw desc.sAlen?.isSome desc.sBlen?.isSome
              (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
              (AVM.frameGet s.frame desc.sCarry)
              (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
              (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
              (AVM.frameGet s.frame desc.sObase) mem =
            runLimbAddTail desc.sAlen?.isSome desc.sBlen?.isSome
              (AVM.frameGet s.frame desc.sIdx + 1) (AVM.frameGet s.frame desc.sLim)
              (limbAddStep av bv (AVM.frameGet s.frame desc.sCarry)).2
              (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
              (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
              (AVM.frameGet s.frame desc.sObase) mem1 := by
            unfold runLimbAddRaw runLimbAddRawOk runLimbAddTail
            rw [dite_eq_left hchk, dite_eq_left htailChk]; simp only [hAvEq, hBvEq, mem1]
          rw [hrawEq]
          by_cases hlt : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
          · rw [ite_eq_left hlt] at hexec
            cases hloop : limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim)
                ((AVM.frameGet s.frame desc.sLim).toNat -
                  (AVM.frameGet s.frame desc.sIdx + 1).toNat)
                (AVM.frameGet s.frame desc.sIdx + 1)
                (limbAddStep av bv (AVM.frameGet s.frame desc.sCarry)).2 mStore with
            | none => rw [hloop] at hexec; cases hexec
            | some p2 =>
              obtain ⟨c', m'⟩ := p2; rw [hloop] at hexec
              injection hexec with hsEq; subst hsEq
              have hsafeTail := limbAddTailBounds_to_safe (hsz1.symm ▸ hsz) htailChk
              rw [runLimbAddTail_eq_core _ _ _ _ _ _ _ _ _ _ mem1 htailChk hlt hsafeTail]
              obtain ⟨hcEq, hsz2, href2⟩ :=
                limbAddNCore_refines_mem64 _ _ _ _ _ _ mem1 hsafeTail rfl href1 hloop
              exact ⟨AVM.frameGet s.frame desc.sLim, c', _, by dsimp only; rw [hcEq],
                rfl, hsz2.trans hsz1, href2⟩
          · rw [ite_eq_right hlt] at hexec; injection hexec with hsEq; subst hsEq
            unfold runLimbAddTail runLimbAddTailOk
            rw [dite_eq_left htailChk, dite_eq_right hlt]
            exact ⟨AVM.frameGet s.frame desc.sIdx + 1,
              (limbAddStep av bv (AVM.frameGet s.frame desc.sCarry)).2, mem1, rfl, rfl, hsz1, href1⟩

public theorem execLimbAddFrame_refines_AVM {desc : LimbAddDesc} {fnEntry : Nat}
    {s sExec : AVM.State} {mem : ByteArray}
    (href : MemRefines mem s.mem)
    (hexec : execLimbAddAVM desc fnEntry s = some sExec)
    (hchk : checkLimbAddBounds desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
      (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
      (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
      (AVM.frameGet s.frame desc.sObase) mem = true) :
    ∃ mem',
      execLimbAddFrame desc s.frame mem = some (sExec.frame, mem') ∧
      mem'.size = mem.size ∧ MemRefines mem' sExec.mem := by
  obtain ⟨i', c', mem', hraw, hsEq, hsz, href'⟩ :=
    runLimbAddRaw_refines_execAVM href hexec hchk
  refine ⟨mem', ?_, hsz, href'⟩
  rw [execLimbAddFrame_eq, hraw, hsEq]

private theorem dite_laSlot_pos {α : Type} {hi : ByteArray} {hhi : hi.size < USize.size} {s : Slot}
    {t : s.toNat * 8 + 7 < hi.size → α} {e : ¬ s.toNat * 8 + 7 < hi.size → α}
    (hs : s.toNat * 8 + 7 < hi.size) :
    @dite α _ (decLimbAddSlotOk hi hhi s) t e = t hs := by
  cases decLimbAddSlotOk hi hhi s with
  | isTrue _ => rfl
  | isFalse h => exact absurd hs h

private theorem limbReadCondSlot_ok {hi : ByteArray} {hhi : hi.size < USize.size}
    {f : List UInt64} {ns : Nat} (hsz : ns * 8 ≤ hi.size)
    (hget : ∀ s : Slot, s.toNat < ns → ∀ h : Frame.SlotOk hi s,
      Frame.get hi s h hhi = AVM.frameGet f s)
    {s? : Option Slot} (hbd : ∀ s, s? = some s → s.toNat < ns) :
    limbReadCondSlot hi hhi s? = some (s?.isSome, (s?.map (AVM.frameGet f)).getD 0) := by
  cases s? with
  | none => rfl
  | some s =>
    have hlt := hbd s rfl; have hok := slotOk_of_lt hsz hlt
    dsimp only [limbReadCondSlot]; rw [dite_laSlot_pos hok, hget s hlt hok]; rfl

public theorem execLimbAddHi_refines_frame {desc : LimbAddDesc} {ns : Nat}
    {hi mem : ByteArray} {f : List UInt64}
    (hhi : hi.size < USize.size) (hsz : ns * 8 ≤ hi.size) (hlen : f.length = ns)
    (hget : ∀ s : Slot, s.toNat < ns → ∀ h : Frame.SlotOk hi s,
      Frame.get hi s h hhi = AVM.frameGet f s)
    (hIdx : desc.sIdx.toNat < ns) (hLim : desc.sLim.toNat < ns)
    (hCarry : desc.sCarry.toNat < ns) (hA : desc.sAbase.toNat < ns)
    (hB : desc.sBbase.toNat < ns) (hO : desc.sObase.toNat < ns)
    (hAlen : ∀ s, desc.sAlen? = some s → s.toNat < ns)
    (hBlen : ∀ s, desc.sBlen? = some s → s.toNat < ns)
    {f' : List UInt64} {mem' : ByteArray}
    (hfr : execLimbAddFrame desc f mem = some (f', mem')) :
    ∃ hi', execLimbAddHi desc hi mem hhi = .ok () hi' mem' ∧
      hi'.size = hi.size ∧
      ∀ s : Slot, s.toNat < ns → ∀ (h' : Frame.SlotOk hi' s) (hhi' : hi'.size < USize.size),
        Frame.get hi' s h' hhi' = AVM.frameGet f' s := by
  have hsIdx := slotOk_of_lt hsz hIdx; have hsLim := slotOk_of_lt hsz hLim
  have hsCarry := slotOk_of_lt hsz hCarry; have hsA := slotOk_of_lt hsz hA
  have hsB := slotOk_of_lt hsz hB; have hsO := slotOk_of_lt hsz hO
  rw [execLimbAddFrame_eq] at hfr
  cases hraw : runLimbAddRaw desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet f desc.sIdx) (AVM.frameGet f desc.sLim) (AVM.frameGet f desc.sCarry)
      (AVM.frameGet f desc.sAbase) ((desc.sAlen?.map (AVM.frameGet f)).getD 0)
      (AVM.frameGet f desc.sBbase) ((desc.sBlen?.map (AVM.frameGet f)).getD 0)
      (AVM.frameGet f desc.sObase) mem with
  | none => rw [hraw] at hfr; cases hfr
  | some p =>
    obtain ⟨i', c', memOut⟩ := p; rw [hraw] at hfr
    injection hfr with hfp; rcases Prod.mk.inj hfp with ⟨rfl, rfl⟩
    unfold runLimbAddRaw at hraw
    by_cases hchk : checkLimbAddBounds desc.sAlen?.isSome desc.sBlen?.isSome
        (AVM.frameGet f desc.sIdx) (AVM.frameGet f desc.sLim)
        (AVM.frameGet f desc.sAbase) ((desc.sAlen?.map (AVM.frameGet f)).getD 0)
        (AVM.frameGet f desc.sBbase) ((desc.sBlen?.map (AVM.frameGet f)).getD 0)
        (AVM.frameGet f desc.sObase) mem = true
    · rw [dite_eq_left hchk] at hraw; injection hraw with hok
      let hi1 := Frame.set hi desc.sIdx i' hsIdx hhi
      have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx i' hsIdx hhi
      have hsCarry1 : Frame.SlotOk hi1 desc.sCarry := by
        unfold Frame.SlotOk; rw [hsz1]; exact hsCarry
      let hi2 := Frame.set hi1 desc.sCarry c' hsCarry1 (hsz1.symm ▸ hhi)
      have hsz2 : hi2.size = hi.size :=
        (Frame.set_size hi1 desc.sCarry c' hsCarry1 (hsz1.symm ▸ hhi)).trans hsz1
      have hexec : execLimbAddHi desc hi mem hhi = .ok () hi2 memOut := by
        unfold execLimbAddHi
        rw [dite_laSlot_pos hsIdx, dite_laSlot_pos hsLim, dite_laSlot_pos hsCarry,
          dite_laSlot_pos hsA, dite_laSlot_pos hsB, dite_laSlot_pos hsO,
          limbReadCondSlot_ok hsz hget hAlen, limbReadCondSlot_ok hsz hget hBlen]
        dsimp (config := { zeta := false }) only
        rw [hget _ hIdx hsIdx, hget _ hLim hsLim, hget _ hCarry hsCarry,
          hget _ hA hsA, hget _ hB hsB, hget _ hO hsO, dite_eq_left hchk, hok]
      refine ⟨hi2, hexec, hsz2, fun s hsLt h' hhi' => ?_⟩
      by_cases hC : s = desc.sCarry
      · subst hC
        rw [Frame.get_set_same,
          frameGet_frameSet_self _ (by rw [la_frameSet_len hlen]; exact hCarry)]
      · have hs0 := slotOk_of_lt hsz hsLt
        have hs1 : Frame.SlotOk hi1 s := by unfold Frame.SlotOk; rw [hsz1]; exact hs0
        rw [Frame.get_set_other hi1 desc.sCarry s c' (Ne.symm hC) hsCarry1 hs1 (hsz1.symm ▸ hhi),
          frameGet_set_ne _ hC]
        by_cases hI : s = desc.sIdx
        · subst hI
          rw [Frame.get_set_same hi desc.sIdx i' hsIdx hhi,
            frameGet_frameSet_self _ (hlen.symm ▸ hIdx)]
        · rw [Frame.get_set_other hi desc.sIdx s i' (Ne.symm hI) hsIdx hs0 hhi,
            frameGet_set_ne _ hI]
          exact hget s hsLt hs0
    · rw [dite_eq_right hchk] at hraw; cases hraw

/-! ## 2. Bytecode Execution Soundness (`checkLimbAddAt_sound`) -/

private theorem matchBaseAdd?_spec {a b off base : Slot}
    (h : matchBaseAdd? a b off = some base) :
    (a = off ∧ b = base ∧ base ≠ off) ∨ (b = off ∧ a = base ∧ base ≠ off) := by
  unfold matchBaseAdd? at h
  by_cases h1 : (a == off && b != off) = true
  · rw [ite_eq_left h1] at h; injection h with hb; subst hb
    exact ba2 h1 fun ha hb => Or.inl ⟨beq_iff_eq.mp ha, rfl, bne_iff_ne.mp hb⟩
  · rw [ite_eq_right h1] at h
    by_cases h2 : (b == off && a != off) = true
    · rw [ite_eq_left h2] at h; injection h with ha; subst ha
      exact ba2 h2 fun hb ha => Or.inr ⟨beq_iff_eq.mp hb, rfl, bne_iff_ne.mp ha⟩
    · rw [ite_eq_right h2] at h; cases h

private theorem addM_base_off (base off : UInt64) :
    (base + off) &&& 0xffffffffffffffff = base + off ∧
    (off + base) &&& 0xffffffffffffffff = base + off :=
  ⟨u64_and_allOnes_eq _, by rw [u64_and_allOnes_eq, UInt64.add_comm]⟩

private theorem addc_comm_args (va vb c : UInt64) :
    evalAddc 64 0xffffffffffffffff vb va c = limbAddStep va vb c := by
  rw [← limbAddStep_eq_evalAddc]; unfold limbAddStep
  have hcomm : vb + va = va + vb := UInt64.add_comm vb va
  have hlt : (va + vb < vb) ↔ (va + vb < va) := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
    have ha := va.toNat_lt; have hb := vb.toNat_lt
    by_cases hov : va.toNat + vb.toNat < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hov]
      exact ⟨fun h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _)),
        fun h => absurd h (Nat.not_lt_of_ge (Nat.le_add_right _ _))⟩
    · have hge := Nat.le_of_not_lt hov
      have hlt64 : va.toNat + vb.toNat - 2 ^ 64 < 2 ^ 64 :=
        Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add ha hb)
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt64]
      exact ⟨fun _ => Nat.sub_lt_left_of_lt_add hge
          (Nat.add_comm va.toNat (2 ^ 64) ▸ Nat.add_lt_add_left hb va.toNat),
        fun _ => Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add_right ha vb.toNat)⟩
  have hd : decide (va + vb < vb) = decide (va + vb < va) :=
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, decide_eq_true_iff]; exact hlt)
  dsimp only; rw [hcomm, hd]

private theorem step_limb_read {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st : Nat} {t1 t1' va sIdx sBase : Slot} {a b : Slot} {s : AVM.State} {ns : Nat}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hbd : st + 2 < slice.size)
    (h0 : slice[st]? = some (.shlI t1 sIdx 3 0xffffffffffffffff))
    (h1 : slice[st + 1]? = some (.addM t1' a b 0xffffffffffffffff))
    (h2 : slice[st + 2]? = some (.ld8 va t1' 0xffffffffffffffff))
    (hm : matchBaseAdd? a b t1 = some sBase)
    (hlen : s.frame.length = ns) (ht1Lt : t1.toNat < ns) (ht1'Lt : t1'.toNat < ns)
    (hvaLt : va.toNat < ns) (ht1NeBase : t1 ≠ sBase)
    (hpc : s.pc = fn.entry.toNat + st) :
    match AVM.memLoad s.mem 8 false
        (limbAddAddr (AVM.frameGet s.frame sBase) (AVM.frameGet s.frame sIdx))
        0xffffffffffffffff with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some v =>
      ∃ f', (∀ r, AVM.run P (3 + r) s =
          AVM.run P r { s with pc := fn.entry.toNat + (st + 3), frame := f' }) ∧
        f'.length = ns ∧ AVM.frameGet f' va = v ∧
        ∀ u, u ≠ t1.toNat → u ≠ t1'.toNat → u ≠ va.toNat → f'.getD u 0 = s.frame.getD u 0 := by
  let offV := AVM.frameGet s.frame sIdx <<< 3
  let addrV := limbAddAddr (AVM.frameGet s.frame sBase) (AVM.frameGet s.frame sIdx)
  let f1 := AVM.frameSet s.frame t1 offV
  let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1), frame := f1 }
  have hs1 : AVM.step P s = .next s1 :=
    avm_step_un hcode (la_lt_add0 hbd) h0 rfl hpc (u64_and_allOnes_eq _)
  let f2 := AVM.frameSet f1 t1' addrV
  let s2 : AVM.State := { s with pc := fn.entry.toNat + (st + 2), frame := f2 }
  have haddVal : (AVM.frameGet f1 a + AVM.frameGet f1 b) &&& 0xffffffffffffffff = addrV := by
    rcases matchBaseAdd?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [frameGet_frameSet_self _ (hlen.symm ▸ ht1Lt),
        frameGet_set_ne _ ht1NeBase.symm, (addM_base_off _ _).2]; rfl
    · rw [frameGet_frameSet_self _ (hlen.symm ▸ ht1Lt),
        frameGet_set_ne _ ht1NeBase.symm, (addM_base_off _ _).1]; rfl
  have hs2 : AVM.step P s1 = .next s2 :=
    avm_step_bin hcode (la_lt_add hbd (by decide)) h1 rfl rfl haddVal
  have hlen1 := la_frameSet_len (s := t1) (v := offV) hlen
  have hlen2 := la_frameSet_len (s := t1') (v := addrV) hlen1
  have haddrGet : AVM.frameGet f2 t1' = addrV :=
    frameGet_frameSet_self _ (hlen1.symm ▸ ht1'Lt)
  cases hld : AVM.memLoad s.mem 8 false addrV 0xffffffffffffffff with
  | none =>
    exact ⟨2, avm_run_trap_2 hs1 hs2 (avm_step_ld (s := s2) hcode hbd h2 rfl rfl haddrGet hld)⟩
  | some v =>
    exact ⟨AVM.frameSet f2 va v,
      avm_run_3 hs1 hs2 (avm_step_ld (s := s2) hcode hbd h2 rfl rfl haddrGet hld),
      la_frameSet_len hlen2, frameGet_frameSet_self _ (hlen2.symm ▸ hvaLt),
      fun u h1u h2u h3u => by
        rw [frameSet_getD_ne _ _ _ h3u, frameSet_getD_ne _ _ _ h2u, frameSet_getD_ne _ _ _ h1u]⟩

private theorem step_cond_read {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st : Nat} {t1 t1' va sIdx sBase sLen : Slot} {a b : Slot}
    {pc3 pc6 : UInt32} {s : AVM.State} {ns : Nat}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hbd : st + 5 < slice.size)
    (h0 : slice[st]? = some (.jult sIdx sLen pc3))
    (h1 : slice[st + 1]? = some (.movI va 0))
    (h2 : slice[st + 2]? = some (.jmp pc6))
    (h3 : slice[st + 3]? = some (.shlI t1 sIdx 3 0xffffffffffffffff))
    (h4 : slice[st + 4]? = some (.addM t1' a b 0xffffffffffffffff))
    (h5 : slice[st + 5]? = some (.ld8 va t1' 0xffffffffffffffff))
    (hpc3 : pc3.toNat = fn.entry.toNat + (st + 3))
    (hpc6 : pc6.toNat = fn.entry.toNat + (st + 6))
    (hm : matchBaseAdd? a b t1 = some sBase)
    (hlen : s.frame.length = ns) (ht1Lt : t1.toNat < ns) (ht1'Lt : t1'.toNat < ns)
    (hvaLt : va.toNat < ns) (ht1NeBase : t1 ≠ sBase)
    (hpc : s.pc = fn.entry.toNat + st) :
    match readLimbAddMem64 s.mem (AVM.frameGet s.frame sBase)
        (some (AVM.frameGet s.frame sLen)) (AVM.frameGet s.frame sIdx) with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some v =>
      ∃ k f', 0 < k ∧
        (∀ r, AVM.run P (k + r) s =
          AVM.run P r { s with pc := fn.entry.toNat + (st + 6), frame := f' }) ∧
        f'.length = ns ∧ AVM.frameGet f' va = v ∧
        ∀ u, u ≠ t1.toNat → u ≠ t1'.toNat → u ≠ va.toNat → f'.getD u 0 = s.frame.getD u 0 := by
  dsimp only [readLimbAddMem64]
  by_cases hlt : AVM.frameGet s.frame sIdx < AVM.frameGet s.frame sLen
  · rw [ite_eq_left hlt]
    let s3 : AVM.State := { s with pc := fn.entry.toNat + (st + 3) }
    have hs0 : AVM.step P s = .next s3 :=
      avm_step_brc hcode (la_lt_add0 hbd) h0 rfl hpc
        (by rw [decide_eq_true hlt, ite_eq_left rfl, hpc3])
    have hread := step_limb_read (st := st + 3) hcode (Nat.add_assoc st 3 2 ▸ hbd)
      h3 (Nat.add_assoc st 3 1 ▸ h4) (Nat.add_assoc st 3 2 ▸ h5) hm hlen ht1Lt ht1'Lt
      hvaLt ht1NeBase rfl (s := s3)
    cases hld : AVM.memLoad s.mem 8 false
        (limbAddAddr (AVM.frameGet s.frame sBase) (AVM.frameGet s.frame sIdx))
        0xffffffffffffffff with
    | none =>
      rw [hld] at hread; obtain ⟨kt, hkt⟩ := hread
      exact ⟨1 + kt, la_trap_compose (avm_run_1 hs0) hkt⟩
    | some v =>
      rw [hld] at hread; obtain ⟨f3, hrun3, hlen3, hva3, hpres3⟩ := hread
      exact ⟨4, f3, by decide,
        Nat.add_assoc st 3 3 ▸ la_run_compose (avm_run_1 hs0) hrun3, hlen3, hva3, hpres3⟩
  · rw [ite_eq_right hlt]
    let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1) }
    have hs0 : AVM.step P s = .next s1 :=
      avm_step_brc hcode (la_lt_add0 hbd) h0 rfl hpc
        (by rw [decide_eq_false hlt, ite_eq_right Bool.false_ne_true])
    let f2 := AVM.frameSet s.frame va 0
    let s2 : AVM.State := { s with pc := fn.entry.toNat + (st + 2), frame := f2 }
    have hs1 : AVM.step P s1 = .next s2 :=
      avm_step_const (s := s1) hcode (la_lt_add hbd (by decide)) h1 rfl rfl
    let s3 : AVM.State := { s with pc := fn.entry.toNat + (st + 6), frame := f2 }
    have hs2 : AVM.step P s2 = .next s3 :=
      avm_step_jmp (s := s2) hcode (la_lt_add hbd (by decide)) h2 rfl hpc6
    exact ⟨3, f2, by decide, avm_run_3 hs0 hs1 hs2, la_frameSet_len hlen,
      frameGet_frameSet_self _ (hlen.symm ▸ hvaLt),
      fun u _ _ h3u => frameSet_getD_ne s.frame va 0 h3u⟩

private theorem step_addc_store_inc {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st : Nat} {sSum sCarry argA argB t3 t3' sIdx sLim sObase : Slot} {a14 b14 : Slot}
    {backPc : UInt32} {va bv : UInt64} {s : AVM.State} {ns : Nat}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hbd : st + 4 < slice.size)
    (h0 : slice[st]? = some (.addc sSum sCarry argA argB sCarry 64 0xffffffffffffffff))
    (h1 : slice[st + 1]? = some (.shlI t3 sIdx 3 0xffffffffffffffff))
    (h2 : slice[st + 2]? = some (.addM t3' a14 b14 0xffffffffffffffff))
    (h3 : slice[st + 3]? = some (.st8 sSum t3'))
    (h4 : slice[st + 4]? = some (.incjlt sIdx sLim backPc))
    (hm : matchBaseAdd? a14 b14 t3 = some sObase)
    (hargs : (AVM.frameGet s.frame argA = va ∧ AVM.frameGet s.frame argB = bv) ∨
      (AVM.frameGet s.frame argA = bv ∧ AVM.frameGet s.frame argB = va))
    (hlen : s.frame.length = ns)
    (hSumLt : sSum.toNat < ns) (hCarryLt : sCarry.toNat < ns) (ht3Lt : t3.toNat < ns)
    (ht3'Lt : t3'.toNat < ns) (hIdxLt : sIdx.toNat < ns)
    (hSumNeCarry : sSum ≠ sCarry) (hSumNeIdx : sSum ≠ sIdx) (hCarryNeIdx : sCarry ≠ sIdx)
    (hSumNeO : sSum ≠ sObase) (hCarryNeO : sCarry ≠ sObase)
    (hSumNeLim : sSum ≠ sLim) (hCarryNeLim : sCarry ≠ sLim)
    (ht3NeO : t3 ≠ sObase) (ht3NeSum : t3 ≠ sSum) (ht3'NeSum : t3' ≠ sSum)
    (ht3NeIdx : t3 ≠ sIdx) (ht3'NeIdx : t3' ≠ sIdx)
    (ht3NeLim : t3 ≠ sLim) (ht3'NeLim : t3' ≠ sLim)
    (ht3NeCarry : t3 ≠ sCarry) (ht3'NeCarry : t3' ≠ sCarry)
    (hIdxNeLim : sIdx ≠ sLim)
    (hpc : s.pc = fn.entry.toNat + st) :
    match AVM.memStore s.mem 8
        (limbAddAddr (AVM.frameGet s.frame sObase) (AVM.frameGet s.frame sIdx))
        (limbAddStep va bv (AVM.frameGet s.frame sCarry)).1 with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some m1 =>
      ∃ f',
        (∀ r, AVM.run P (5 + r) s = AVM.run P r
          { s with
            pc := if AVM.frameGet s.frame sIdx + 1 < AVM.frameGet s.frame sLim
                  then backPc.toNat else fn.entry.toNat + (st + 5)
            frame := f', mem := m1 }) ∧
        f'.length = ns ∧
        AVM.frameGet f' sIdx = AVM.frameGet s.frame sIdx + 1 ∧
        AVM.frameGet f' sCarry = (limbAddStep va bv (AVM.frameGet s.frame sCarry)).2 ∧
        ∀ u, u ≠ sSum.toNat → u ≠ sCarry.toNat → u ≠ t3.toNat → u ≠ t3'.toNat →
          u ≠ sIdx.toNat → f'.getD u 0 = s.frame.getD u 0 := by
  have hev : evalAddc 64 0xffffffffffffffff (AVM.frameGet s.frame argA)
      (AVM.frameGet s.frame argB) (AVM.frameGet s.frame sCarry) =
      limbAddStep va bv (AVM.frameGet s.frame sCarry) := by
    rcases hargs with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rw [hA, hB, ← limbAddStep_eq_evalAddc]
    · rw [hA, hB, addc_comm_args]
  let sumV := (limbAddStep va bv (AVM.frameGet s.frame sCarry)).1
  let coutV := (limbAddStep va bv (AVM.frameGet s.frame sCarry)).2
  let f1 := AVM.frameSet (AVM.frameSet s.frame sSum sumV) sCarry coutV
  have hlen1 := la_frameSet_len (s := sCarry) (v := coutV)
    (la_frameSet_len (s := sSum) (v := sumV) hlen)
  let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1), frame := f1 }
  have hs0 : AVM.step P s = .next s1 :=
    avm_step_tern2 hcode (la_lt_add0 hbd) h0 rfl hpc hev
  have hf1Idx : AVM.frameGet f1 sIdx = AVM.frameGet s.frame sIdx := by
    rw [frameGet_set_ne _ hCarryNeIdx.symm, frameGet_set_ne _ hSumNeIdx.symm]
  have hf1O : AVM.frameGet f1 sObase = AVM.frameGet s.frame sObase := by
    rw [frameGet_set_ne _ hCarryNeO.symm, frameGet_set_ne _ hSumNeO.symm]
  have hf1Sum : AVM.frameGet f1 sSum = sumV := by
    rw [frameGet_set_ne _ hSumNeCarry, frameGet_frameSet_self _ (hlen.symm ▸ hSumLt)]
  let f2 := AVM.frameSet f1 t3 (AVM.frameGet s.frame sIdx <<< 3)
  have hlen2 := la_frameSet_len (s := t3) (v := AVM.frameGet s.frame sIdx <<< 3) hlen1
  let s2 : AVM.State := { s with pc := fn.entry.toNat + (st + 2), frame := f2 }
  have hs1 : AVM.step P s1 = .next s2 :=
    avm_step_un (s := s1) hcode (la_lt_add hbd (by decide)) h1 rfl rfl
      (by dsimp only [s1]; rw [hf1Idx, u64_and_allOnes_eq]; rfl)
  let addrV := limbAddAddr (AVM.frameGet s.frame sObase) (AVM.frameGet s.frame sIdx)
  let f3 := AVM.frameSet f2 t3' addrV
  have hlen3 := la_frameSet_len (s := t3') (v := addrV) hlen2
  let s3 : AVM.State := { s with pc := fn.entry.toNat + (st + 3), frame := f3 }
  have haddVal : (AVM.frameGet f2 a14 + AVM.frameGet f2 b14) &&& 0xffffffffffffffff = addrV := by
    rcases matchBaseAdd?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [frameGet_frameSet_self _ (hlen1.symm ▸ ht3Lt),
        frameGet_set_ne _ ht3NeO.symm, hf1O, (addM_base_off _ _).2]; rfl
    · rw [frameGet_frameSet_self _ (hlen1.symm ▸ ht3Lt),
        frameGet_set_ne _ ht3NeO.symm, hf1O, (addM_base_off _ _).1]; rfl
  have hs2 : AVM.step P s2 = .next s3 :=
    avm_step_bin (s := s2) hcode (la_lt_add hbd (by decide)) h2 rfl rfl haddVal
  have hf3Addr : AVM.frameGet f3 t3' = addrV := frameGet_frameSet_self _ (hlen2.symm ▸ ht3'Lt)
  have hf3Sum : AVM.frameGet f3 sSum = sumV := by
    rw [frameGet_set_ne _ ht3'NeSum.symm, frameGet_set_ne _ ht3NeSum.symm, hf1Sum]
  cases hms : AVM.memStore s.mem 8 addrV sumV with
  | none =>
    exact ⟨3, avm_run_trap_3 hs0 hs1 hs2
      (avm_step_st (s := s3) hcode (la_lt_add hbd (by decide)) h3 rfl rfl hf3Sum hf3Addr hms)⟩
  | some m1 =>
    let s4 : AVM.State := { s with pc := fn.entry.toNat + (st + 4), frame := f3, mem := m1 }
    have hs3 : AVM.step P s3 = .next s4 :=
      avm_step_st (s := s3) hcode (la_lt_add hbd (by decide)) h3 rfl rfl hf3Sum hf3Addr hms
    have hf3Idx : AVM.frameGet f3 sIdx = AVM.frameGet s.frame sIdx := by
      rw [frameGet_set_ne _ ht3'NeIdx.symm, frameGet_set_ne _ ht3NeIdx.symm, hf1Idx]
    have hf3Lim : AVM.frameGet f3 sLim = AVM.frameGet s.frame sLim := by
      rw [frameGet_set_ne _ ht3'NeLim.symm, frameGet_set_ne _ ht3NeLim.symm,
        frameGet_set_ne _ hCarryNeLim.symm, frameGet_set_ne _ hSumNeLim.symm]
    let f4 := AVM.frameSet f3 sIdx (AVM.frameGet s.frame sIdx + 1)
    let s5 : AVM.State :=
      { s with
        pc := if AVM.frameGet s.frame sIdx + 1 < AVM.frameGet s.frame sLim
              then backPc.toNat else fn.entry.toNat + (st + 5)
        frame := f4, mem := m1 }
    have hs4 : AVM.step P s4 = .next s5 :=
      avm_step_incjlt (s := s4) hcode hbd h4 rfl (congrArg (· + 1) hf3Idx)
        (by dsimp only [s4]; rw [frameGet_set_ne _ hIdxNeLim.symm, hf3Lim]) rfl
    refine ⟨f4, avm_run_5 hs0 hs1 hs2 hs3 hs4, la_frameSet_len hlen3,
      frameGet_frameSet_self _ (hlen3.symm ▸ hIdxLt), ?_, ?_⟩
    · rw [frameGet_set_ne _ hCarryNeIdx, frameGet_set_ne _ ht3'NeCarry.symm,
        frameGet_set_ne _ ht3NeCarry.symm,
        frameGet_frameSet_self _ (by rw [la_frameSet_len hlen]; exact hCarryLt)]
    · intro u hu1 hu2 hu3 hu4 hu5
      rw [frameSet_getD_ne _ _ _ hu5, frameSet_getD_ne _ _ _ hu4, frameSet_getD_ne _ _ _ hu3,
        frameSet_getD_ne _ _ _ hu2, frameSet_getD_ne _ _ _ hu1]

/-- Shared single-iteration contract satisfied by both `checkLimbAddCondAt` and
`checkLimbAddUncondAt`. -/
private def LimbAddIterContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : LimbAddDesc) : Prop :=
  desc.sIdx ≠ desc.sCarry ∧
  desc.sIdx.toNat < fn.numSlots.toNat ∧
  desc.sCarry.toNat < fn.numSlots.toNat ∧
  (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat ∧
  (∀ s : AVM.State,
    s.pc = fn.entry.toNat + desc.headerOff →
    s.frame.length = fn.numSlots.toNat →
    match stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
        (AVM.frameGet s.frame desc.sCarry) s.mem with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some (c1, m1) =>
      ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
        s1.pc = fn.entry.toNat +
          (if AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
           then desc.headerOff else desc.exitOff) ∧
        s1.mem = m1 ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
        s1.frame.length = fn.numSlots.toNat ∧
        AVM.frameGet s1.frame desc.sIdx = AVM.frameGet s.frame desc.sIdx + 1 ∧
        AVM.frameGet s1.frame desc.sCarry = c1 ∧
        AVM.frameGet s1.frame desc.sLim = AVM.frameGet s.frame desc.sLim ∧
        AVM.frameGet s1.frame desc.sAbase = AVM.frameGet s.frame desc.sAbase ∧
        (∀ sl, desc.sAlen? = some sl → AVM.frameGet s1.frame sl = AVM.frameGet s.frame sl) ∧
        AVM.frameGet s1.frame desc.sBbase = AVM.frameGet s.frame desc.sBbase ∧
        (∀ sl, desc.sBlen? = some sl → AVM.frameGet s1.frame sl = AVM.frameGet s.frame sl) ∧
        AVM.frameGet s1.frame desc.sObase = AVM.frameGet s.frame desc.sObase ∧
        (∀ v, v < fn.numSlots.toNat → v ≠ desc.sIdx.toNat → v ≠ desc.sCarry.toNat →
          (liveIn.getD desc.exitOff #[]).getD v false = true →
          s1.frame.getD v 0 = s.frame.getD v 0))

private theorem la_finish_iter {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st tailOff exitOff : Nat} {invs : List Slot}
    {sIdx sLim sAbase sBbase sObase sCarry t1 t1' va0 t2 t2' vb0
     sSum argA argB t3 t3' a14 b14 : Slot}
    {sAlen? sBlen? : Option Slot} {backPc : UInt32} {s : AVM.State} {fA fB : List UInt64}
    {kA kB : Nat} {av bv : UInt64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hExitEq : tailOff + 5 = exitOff) (hbd : tailOff + 4 < slice.size)
    (hbackPc : backPc.toNat = fn.entry.toNat + st)
    (h12 : slice[tailOff]? = some (.addc sSum sCarry argA argB sCarry 64 0xffffffffffffffff))
    (h13 : slice[tailOff + 1]? = some (.shlI t3 sIdx 3 0xffffffffffffffff))
    (h14 : slice[tailOff + 2]? = some (.addM t3' a14 b14 0xffffffffffffffff))
    (h15 : slice[tailOff + 3]? = some (.st8 sSum t3'))
    (h16 : slice[tailOff + 4]? = some (.incjlt sIdx sLim backPc))
    (hmO : matchBaseAdd? a14 b14 t3 = some sObase)
    (hArg : (argA = va0 ∧ argB = vb0) ∨ (argA = vb0 ∧ argB = va0))
    (hIdxLt : sIdx.toNat < fn.numSlots.toNat) (hCarryLt : sCarry.toNat < fn.numSlots.toNat)
    (hTempsLt :
      [t1, t1', va0, t2, t2', vb0, sSum, t3, t3'].all (·.toNat < fn.numSlots.toNat) = true)
    (hIC : sIdx ≠ sCarry) (hInI : slotNotIn sIdx invs = true)
    (hInC : slotNotIn sCarry invs = true)
    (hTDisj : [t1, t1', va0, t2, t2', vb0, sSum, t3, t3'].all
      (fun t => t != sIdx && t != sCarry && slotNotIn t invs) = true)
    (ht2Va : t2 ≠ va0) (ht2'Va : t2' ≠ va0) (hvbVa : vb0 ≠ va0)
    (ht3Sum : t3 ≠ sSum) (ht3'Sum : t3' ≠ sSum)
    (hDead : [t1, t1', va0, t2, t2', vb0, sSum, t3, t3'].all
      (fun t => !((liveIn.getD exitOff #[]).getD t.toNat false)) = true)
    (hInvsMem : sLim ∈ invs ∧ sAbase ∈ invs ∧ sBbase ∈ invs ∧ sObase ∈ invs ∧
      (∀ sl, sAlen? = some sl → sl ∈ invs) ∧ (∀ sl, sBlen? = some sl → sl ∈ invs))
    {midOff : Nat}
    (hrunA : ∀ r,
      AVM.run P (kA + r) s = AVM.run P r { s with pc := fn.entry.toNat + midOff, frame := fA })
    (hvaGet : AVM.frameGet fA va0 = av)
    (hpresA : ∀ u, u ≠ t1.toNat → u ≠ t1'.toNat → u ≠ va0.toNat → fA.getD u 0 = s.frame.getD u 0)
    (hrunB : ∀ r, AVM.run P (kB + r) { s with pc := fn.entry.toNat + midOff, frame := fA } =
      AVM.run P r { s with pc := fn.entry.toNat + tailOff, frame := fB })
    (hlenB : fB.length = fn.numSlots.toNat) (hvbGet : AVM.frameGet fB vb0 = bv)
    (hpresB : ∀ u, u ≠ t2.toNat → u ≠ t2'.toNat → u ≠ vb0.toNat → fB.getD u 0 = fA.getD u 0) :
    match (match AVM.memStore s.mem 8
        (limbAddAddr (AVM.frameGet s.frame sObase) (AVM.frameGet s.frame sIdx))
        (limbAddStep av bv (AVM.frameGet s.frame sCarry)).1 with
      | none => none
      | some m' => some ((limbAddStep av bv (AVM.frameGet s.frame sCarry)).2, m')) with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some (c1, m1) =>
      ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
        s1.pc = fn.entry.toNat +
          (if AVM.frameGet s.frame sIdx + 1 < AVM.frameGet s.frame sLim then st else exitOff) ∧
        s1.mem = m1 ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
        s1.frame.length = fn.numSlots.toNat ∧
        AVM.frameGet s1.frame sIdx = AVM.frameGet s.frame sIdx + 1 ∧
        AVM.frameGet s1.frame sCarry = c1 ∧
        AVM.frameGet s1.frame sLim = AVM.frameGet s.frame sLim ∧
        AVM.frameGet s1.frame sAbase = AVM.frameGet s.frame sAbase ∧
        (∀ sl, sAlen? = some sl → AVM.frameGet s1.frame sl = AVM.frameGet s.frame sl) ∧
        AVM.frameGet s1.frame sBbase = AVM.frameGet s.frame sBbase ∧
        (∀ sl, sBlen? = some sl → AVM.frameGet s1.frame sl = AVM.frameGet s.frame sl) ∧
        AVM.frameGet s1.frame sObase = AVM.frameGet s.frame sObase ∧
        (∀ v, v < fn.numSlots.toNat → v ≠ sIdx.toNat → v ≠ sCarry.toNat →
          (liveIn.getD exitOff #[]).getD v false = true →
          s1.frame.getD v 0 = s.frame.getD v 0) := by
  have td : ∀ t ∈ [t1, t1', va0, t2, t2', vb0, sSum, t3, t3'],
      t ≠ sIdx ∧ t ≠ sCarry ∧ slotNotIn t invs = true := fun t ht =>
    ba3 (List.all_eq_true.mp hTDisj t ht) fun h1 h2 h3 =>
      ⟨bne_iff_ne.mp h1, bne_iff_ne.mp h2, h3⟩
  have hpresAB : ∀ u, u ≠ t1.toNat → u ≠ t1'.toNat → u ≠ va0.toNat →
      u ≠ t2.toNat → u ≠ t2'.toNat → u ≠ vb0.toNat →
      fB.getD u 0 = s.frame.getD u 0 := fun u h1 h2 h3 h4 h5 h6 =>
    (hpresB u h4 h5 h6).trans (hpresA u h1 h2 h3)
  have hAB_inv : ∀ x ∈ invs, AVM.frameGet fB x = AVM.frameGet s.frame x := fun x hx =>
    hpresAB _ (slot_toNat_ne_of_ne (la_slotNotIn_ne (td t1 (by simp)).2.2 hx).symm)
      (slot_toNat_ne_of_ne (la_slotNotIn_ne (td t1' (by simp)).2.2 hx).symm)
      (slot_toNat_ne_of_ne (la_slotNotIn_ne (td va0 (by simp)).2.2 hx).symm)
      (slot_toNat_ne_of_ne (la_slotNotIn_ne (td t2 (by simp)).2.2 hx).symm)
      (slot_toNat_ne_of_ne (la_slotNotIn_ne (td t2' (by simp)).2.2 hx).symm)
      (slot_toNat_ne_of_ne (la_slotNotIn_ne (td vb0 (by simp)).2.2 hx).symm)
  have hIdxB : AVM.frameGet fB sIdx = AVM.frameGet s.frame sIdx :=
    hpresAB _ (slot_toNat_ne_of_ne (td t1 (by simp)).1.symm)
      (slot_toNat_ne_of_ne (td t1' (by simp)).1.symm)
      (slot_toNat_ne_of_ne (td va0 (by simp)).1.symm)
      (slot_toNat_ne_of_ne (td t2 (by simp)).1.symm)
      (slot_toNat_ne_of_ne (td t2' (by simp)).1.symm)
      (slot_toNat_ne_of_ne (td vb0 (by simp)).1.symm)
  have hCarryB : AVM.frameGet fB sCarry = AVM.frameGet s.frame sCarry :=
    hpresAB _ (slot_toNat_ne_of_ne (td t1 (by simp)).2.1.symm)
      (slot_toNat_ne_of_ne (td t1' (by simp)).2.1.symm)
      (slot_toNat_ne_of_ne (td va0 (by simp)).2.1.symm)
      (slot_toNat_ne_of_ne (td t2 (by simp)).2.1.symm)
      (slot_toNat_ne_of_ne (td t2' (by simp)).2.1.symm)
      (slot_toNat_ne_of_ne (td vb0 (by simp)).2.1.symm)
  have hvaB : AVM.frameGet fB va0 = av :=
    (hpresB _ (slot_toNat_ne_of_ne ht2Va.symm) (slot_toNat_ne_of_ne ht2'Va.symm)
      (slot_toNat_ne_of_ne hvbVa.symm)).trans hvaGet
  have hargsB : (AVM.frameGet fB argA = av ∧ AVM.frameGet fB argB = bv) ∨
      (AVM.frameGet fB argA = bv ∧ AVM.frameGet fB argB = av) := by
    rcases hArg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hvaB, hvbGet⟩
    · exact Or.inr ⟨hvbGet, hvaB⟩
  let sB : AVM.State := { s with pc := fn.entry.toNat + tailOff, frame := fB }
  have hrunAB := la_run_compose hrunA hrunB
  have hTail := step_addc_store_inc (st := tailOff) (va := av) (bv := bv)
    hcode hbd h12 h13 h14 h15 h16 hmO hargsB hlenB
    (la_all_lt hTempsLt (by simp)) hCarryLt (la_all_lt hTempsLt (by simp))
    (la_all_lt hTempsLt (by simp)) hIdxLt
    (td sSum (by simp)).2.1 (td sSum (by simp)).1 hIC.symm
    (la_slotNotIn_ne (td sSum (by simp)).2.2 hInvsMem.2.2.2.1)
    (la_slotNotIn_ne hInC hInvsMem.2.2.2.1)
    (la_slotNotIn_ne (td sSum (by simp)).2.2 hInvsMem.1)
    (la_slotNotIn_ne hInC hInvsMem.1)
    (la_slotNotIn_ne (td t3 (by simp)).2.2 hInvsMem.2.2.2.1)
    ht3Sum ht3'Sum (td t3 (by simp)).1 (td t3' (by simp)).1
    (la_slotNotIn_ne (td t3 (by simp)).2.2 hInvsMem.1)
    (la_slotNotIn_ne (td t3' (by simp)).2.2 hInvsMem.1)
    (td t3 (by simp)).2.1 (td t3' (by simp)).2.1
    (la_slotNotIn_ne hInI hInvsMem.1) rfl (s := sB)
  rw [show sB.mem = s.mem from rfl, hCarryB, hAB_inv sObase hInvsMem.2.2.2.1,
    hIdxB, hAB_inv sLim hInvsMem.1] at hTail
  cases hms : AVM.memStore s.mem 8
      (limbAddAddr (AVM.frameGet s.frame sObase) (AVM.frameGet s.frame sIdx))
      (limbAddStep av bv (AVM.frameGet s.frame sCarry)).1 with
  | none =>
    rw [hms] at hTail; obtain ⟨kt, hkt⟩ := hTail
    exact ⟨kA + kB + kt, la_trap_compose hrunAB hkt⟩
  | some m1 =>
    rw [hms] at hTail; obtain ⟨fF, hrunF, hlenF, hIdxF, hCarryF, hpresF⟩ := hTail
    let sF : AVM.State :=
      { s with
        pc := fn.entry.toNat +
          (if AVM.frameGet s.frame sIdx + 1 < AVM.frameGet s.frame sLim then st else exitOff)
        frame := fF, mem := m1 }
    have hpcF : (if AVM.frameGet s.frame sIdx + 1 < AVM.frameGet s.frame sLim
        then backPc.toNat else fn.entry.toNat + (tailOff + 5)) = sF.pc := by
      dsimp only [sF]
      by_cases hlt : AVM.frameGet s.frame sIdx + 1 < AVM.frameGet s.frame sLim
      · rw [ite_eq_left hlt, ite_eq_left hlt, hbackPc]
      · rw [ite_eq_right hlt, ite_eq_right hlt, hExitEq]
    have hpresInv : ∀ x ∈ invs, AVM.frameGet fF x = AVM.frameGet s.frame x := fun x hx =>
      (hpresF _ (slot_toNat_ne_of_ne (la_slotNotIn_ne (td sSum (by simp)).2.2 hx).symm)
        (slot_toNat_ne_of_ne (la_slotNotIn_ne hInC hx).symm)
        (slot_toNat_ne_of_ne (la_slotNotIn_ne (td t3 (by simp)).2.2 hx).symm)
        (slot_toNat_ne_of_ne (la_slotNotIn_ne (td t3' (by simp)).2.2 hx).symm)
        (slot_toNat_ne_of_ne (la_slotNotIn_ne hInI hx).symm)).trans (hAB_inv x hx)
    refine ⟨kA + kB + 5, sF, Nat.add_pos_right _ (by decide),
      la_run_compose hrunAB (fun r => by have h := hrunF r; rwa [hpcF] at h),
      rfl, rfl, rfl, rfl, hlenF, hIdxF, hCarryF,
      hpresInv sLim hInvsMem.1, hpresInv sAbase hInvsMem.2.1,
      fun sl h => hpresInv sl (hInvsMem.2.2.2.2.1 sl h),
      hpresInv sBbase hInvsMem.2.2.1,
      fun sl h => hpresInv sl (hInvsMem.2.2.2.2.2 sl h),
      hpresInv sObase hInvsMem.2.2.2.1,
      fun v _ hvI hvC hvLive =>
        (hpresF v (la_all_dead hDead (by simp) hvLive) hvC
          (la_all_dead hDead (by simp) hvLive) (la_all_dead hDead (by simp) hvLive) hvI).trans
        (hpresAB v (la_all_dead hDead (by simp) hvLive) (la_all_dead hDead (by simp) hvLive)
          (la_all_dead hDead (by simp) hvLive) (la_all_dead hDead (by simp) hvLive)
          (la_all_dead hDead (by simp) hvLive) (la_all_dead hDead (by simp) hvLive))⟩

private theorem checkLimbAddCondAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkLimbAddCondAt fn slice liveIn st = some desc) :
    LimbAddIterContract P fn liveIn desc := by
  refine checkLimbAddCondAt_unpack hchk fun sIdx sLim sAbase alen sBbase blen sObase sCarry
      t1 t1' va0 t2 t2' vb0 sSum argA argB t3 t3' a4 b4 a10 b10 a14 b14
      pc3 pc6 pc9 pc12 backPc hst17 hExitSz
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
      hmA hmB hmO hArg hcond hdEq => ?_
  rw [hdEq]
  refine ba4 hcond fun hPcs hBds hDisj hDead =>
    ba5 hPcs fun hpc3B hpc6B hpc9B hpc12B hbackPcB =>
    ba4 hBds fun hIdxLtB hCarryLtB _ hTempsLt =>
    ba9 hDisj fun hICB hInI hInC hTDisj ht2VaB ht2'VaB hvbVaB ht3SumB ht3'SumB => ?_
  have hIC := bne_iff_ne.mp hICB
  have hIdxLt := of_decide_eq_true hIdxLtB; have hCarryLt := of_decide_eq_true hCarryLtB
  let invs : List Slot := [sLim, sAbase, alen, sBbase, blen, sObase]
  let temps : List Slot := [t1, t1', va0, t2, t2', vb0, sSum, t3, t3']
  have td : ∀ t ∈ temps, t ≠ sIdx ∧ t ≠ sCarry ∧ slotNotIn t invs = true := fun t ht =>
    ba3 (List.all_eq_true.mp hTDisj t ht) fun h1 h2 h3 =>
      ⟨bne_iff_ne.mp h1, bne_iff_ne.mp h2, h3⟩
  refine ⟨hIC, hIdxLt, hCarryLt, hExitSz, fun s hpc hlen => ?_⟩
  unfold stepLimbAddMem64; dsimp only [Option.map_some]
  have hrA := step_cond_read (st := st) hcode (la_lt_add hst17 (by decide))
    h0 h1 h2 h3 h4 h5 (beq_iff_eq.mp hpc3B) (beq_iff_eq.mp hpc6B) hmA hlen
    (la_all_lt hTempsLt (by simp)) (la_all_lt hTempsLt (by simp)) (la_all_lt hTempsLt (by simp))
    (la_slotNotIn_ne (td t1 (by simp [temps])).2.2 (by simp [invs])) hpc
  cases hA : readLimbAddMem64 s.mem (AVM.frameGet s.frame sAbase)
      (some (AVM.frameGet s.frame alen)) (AVM.frameGet s.frame sIdx) with
  | none => rw [hA] at hrA; exact hrA
  | some av =>
    rw [hA] at hrA
    obtain ⟨kA, fA, _, hrunA, hlenA, hvaGet, hpresA⟩ := hrA
    let sA : AVM.State := { s with pc := fn.entry.toNat + (st + 6), frame := fA }
    have hA_inv : ∀ x ∈ invs, AVM.frameGet fA x = AVM.frameGet s.frame x := fun x hx =>
      hpresA _ (slot_toNat_ne_of_ne (la_slotNotIn_ne (td t1 (by simp [temps])).2.2 hx).symm)
        (slot_toNat_ne_of_ne (la_slotNotIn_ne (td t1' (by simp [temps])).2.2 hx).symm)
        (slot_toNat_ne_of_ne (la_slotNotIn_ne (td va0 (by simp [temps])).2.2 hx).symm)
    have hIdxA : AVM.frameGet fA sIdx = AVM.frameGet s.frame sIdx :=
      hpresA _ (slot_toNat_ne_of_ne (td t1 (by simp [temps])).1.symm)
        (slot_toNat_ne_of_ne (td t1' (by simp [temps])).1.symm)
        (slot_toNat_ne_of_ne (td va0 (by simp [temps])).1.symm)
    have hrB := step_cond_read (st := st + 6) hcode (la_lt_add2 hst17 (by decide))
      h6 (Nat.add_assoc st 6 1 ▸ h7) (Nat.add_assoc st 6 2 ▸ h8)
      (Nat.add_assoc st 6 3 ▸ h9) (Nat.add_assoc st 6 4 ▸ h10) (Nat.add_assoc st 6 5 ▸ h11)
      (Nat.add_assoc st 6 3 ▸ beq_iff_eq.mp hpc9B) (Nat.add_assoc st 6 6 ▸ beq_iff_eq.mp hpc12B)
      hmB hlenA (la_all_lt hTempsLt (by simp)) (la_all_lt hTempsLt (by simp))
      (la_all_lt hTempsLt (by simp))
      (la_slotNotIn_ne (td t2 (by simp [temps])).2.2 (by simp [invs]))
      rfl (s := sA)
    rw [show sA.mem = s.mem from rfl, hA_inv sBbase (by simp [invs]),
      hA_inv blen (by simp [invs]), hIdxA] at hrB
    cases hB : readLimbAddMem64 s.mem (AVM.frameGet s.frame sBbase)
        (some (AVM.frameGet s.frame blen)) (AVM.frameGet s.frame sIdx) with
    | none =>
      rw [hB] at hrB; obtain ⟨kt, hkt⟩ := hrB
      exact ⟨kA + kt, la_trap_compose hrunA hkt⟩
    | some bv =>
      rw [hB] at hrB; obtain ⟨kB, fB, _, hrunB, hlenB, hvbGet, hpresB⟩ := hrB
      dsimp only
      exact la_finish_iter (invs := invs) (tailOff := st + 12) (exitOff := st + 17)
        (sAbase := sAbase) (sBbase := sBbase)
        (sAlen? := some alen) (sBlen? := some blen) hcode (Nat.add_assoc st 12 5)
        (la_lt_add2 hst17 (by decide)) (beq_iff_eq.mp hbackPcB)
        h12 (Nat.add_assoc st 12 1 ▸ h13) (Nat.add_assoc st 12 2 ▸ h14)
        (Nat.add_assoc st 12 3 ▸ h15) (Nat.add_assoc st 12 4 ▸ h16) hmO hArg
        hIdxLt hCarryLt hTempsLt hIC hInI hInC hTDisj
        (bne_iff_ne.mp ht2VaB) (bne_iff_ne.mp ht2'VaB) (bne_iff_ne.mp hvbVaB)
        (bne_iff_ne.mp ht3SumB) (bne_iff_ne.mp ht3'SumB) hDead
        ⟨by simp [invs], by simp [invs], by simp [invs], by simp [invs],
         fun sl h => by injection h with e; subst e; simp [invs],
         fun sl h => by injection h with e; subst e; simp [invs]⟩
        hrunA hvaGet hpresA (Nat.add_assoc st 6 6 ▸ hrunB) hlenB hvbGet hpresB

private theorem checkLimbAddUncondAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkLimbAddUncondAt fn slice liveIn st = some desc) :
    LimbAddIterContract P fn liveIn desc := by
  refine checkLimbAddUncondAt_unpack hchk fun sIdx sLim sAbase sBbase sObase sCarry
      t1 t1' va t2 t2' vb sSum argA argB t3 t3' a1 b1 a4 b4 a8 b8 backPc hst11 hExitSz
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hmA hmB hmO hArg hcond hdEq => ?_
  rw [hdEq]
  refine ba4 hcond fun hbackPcB hBds hDisj hDead =>
    ba4 hBds fun hIdxLtB hCarryLtB _ hTempsLt =>
    ba9 hDisj fun hICB hInI hInC hTDisj ht2VaB ht2'VaB hvbVaB ht3SumB ht3'SumB => ?_
  have hIC := bne_iff_ne.mp hICB
  have hIdxLt := of_decide_eq_true hIdxLtB; have hCarryLt := of_decide_eq_true hCarryLtB
  let invs : List Slot := [sLim, sAbase, sBbase, sObase]
  let temps : List Slot := [t1, t1', va, t2, t2', vb, sSum, t3, t3']
  have td : ∀ t ∈ temps, t ≠ sIdx ∧ t ≠ sCarry ∧ slotNotIn t invs = true := fun t ht =>
    ba3 (List.all_eq_true.mp hTDisj t ht) fun h1 h2 h3 =>
      ⟨bne_iff_ne.mp h1, bne_iff_ne.mp h2, h3⟩
  refine ⟨hIC, hIdxLt, hCarryLt, hExitSz, fun s hpc hlen => ?_⟩
  unfold stepLimbAddMem64 readLimbAddMem64; dsimp only [Option.map_none]
  have hrA := step_limb_read (st := st) hcode (la_lt_add hst11 (by decide)) h0 h1 h2 hmA hlen
    (la_all_lt hTempsLt (by simp)) (la_all_lt hTempsLt (by simp)) (la_all_lt hTempsLt (by simp))
    (la_slotNotIn_ne (td t1 (by simp [temps])).2.2 (by simp [invs])) hpc
  cases hA : AVM.memLoad s.mem 8 false
      (limbAddAddr (AVM.frameGet s.frame sAbase) (AVM.frameGet s.frame sIdx))
      0xffffffffffffffff with
  | none => rw [hA] at hrA; exact hrA
  | some av =>
    rw [hA] at hrA; obtain ⟨fA, hrunA, hlenA, hvaGet, hpresA⟩ := hrA
    let sA : AVM.State := { s with pc := fn.entry.toNat + (st + 3), frame := fA }
    have hBbaseA : AVM.frameGet fA sBbase = AVM.frameGet s.frame sBbase :=
      hpresA _ (slot_toNat_ne_of_ne
        (la_slotNotIn_ne (td t1 (by simp [temps])).2.2 (by simp [invs])).symm)
        (slot_toNat_ne_of_ne (la_slotNotIn_ne (td t1' (by simp [temps])).2.2 (by simp [invs])).symm)
        (slot_toNat_ne_of_ne (la_slotNotIn_ne (td va (by simp [temps])).2.2 (by simp [invs])).symm)
    have hIdxA : AVM.frameGet fA sIdx = AVM.frameGet s.frame sIdx :=
      hpresA _ (slot_toNat_ne_of_ne (td t1 (by simp [temps])).1.symm)
        (slot_toNat_ne_of_ne (td t1' (by simp [temps])).1.symm)
        (slot_toNat_ne_of_ne (td va (by simp [temps])).1.symm)
    have hrB := step_limb_read (st := st + 3) hcode (la_lt_add2 hst11 (by decide))
      h3 (Nat.add_assoc st 3 1 ▸ h4) (Nat.add_assoc st 3 2 ▸ h5) hmB hlenA
      (la_all_lt hTempsLt (by simp)) (la_all_lt hTempsLt (by simp)) (la_all_lt hTempsLt (by simp))
      (la_slotNotIn_ne (td t2 (by simp [temps])).2.2 (by simp [invs])) rfl (s := sA)
    rw [show sA.mem = s.mem from rfl, hBbaseA, hIdxA] at hrB
    cases hB : AVM.memLoad s.mem 8 false
        (limbAddAddr (AVM.frameGet s.frame sBbase) (AVM.frameGet s.frame sIdx))
        0xffffffffffffffff with
    | none =>
      rw [hB] at hrB; obtain ⟨kt, hkt⟩ := hrB
      exact ⟨3 + kt, la_trap_compose hrunA hkt⟩
    | some bv =>
      rw [hB] at hrB; obtain ⟨fB, hrunB, hlenB, hvbGet, hpresB⟩ := hrB
      dsimp only
      exact la_finish_iter (invs := invs) (tailOff := st + 6) (exitOff := st + 11)
        (sAbase := sAbase) (sBbase := sBbase)
        (sAlen? := none) (sBlen? := none) hcode (Nat.add_assoc st 6 5)
        (la_lt_add2 hst11 (by decide)) (beq_iff_eq.mp hbackPcB)
        h6 (Nat.add_assoc st 6 1 ▸ h7) (Nat.add_assoc st 6 2 ▸ h8)
        (Nat.add_assoc st 6 3 ▸ h9) (Nat.add_assoc st 6 4 ▸ h10) hmO hArg
        hIdxLt hCarryLt hTempsLt hIC hInI hInC hTDisj
        (bne_iff_ne.mp ht2VaB) (bne_iff_ne.mp ht2'VaB) (bne_iff_ne.mp hvbVaB)
        (bne_iff_ne.mp ht3SumB) (bne_iff_ne.mp ht3'SumB) hDead
        ⟨by simp [invs], by simp [invs], by simp [invs], by simp [invs],
         (fun _ h => by cases h), (fun _ h => by cases h)⟩
        hrunA hvaGet hpresA (Nat.add_assoc st 3 3 ▸ hrunB) hlenB hvbGet hpresB

private theorem stepLimbAddMem64_frame_congr {desc : LimbAddDesc} {f1 f2 : List UInt64}
    (hA : AVM.frameGet f1 desc.sAbase = AVM.frameGet f2 desc.sAbase)
    (hAl : ∀ sl, desc.sAlen? = some sl → AVM.frameGet f1 sl = AVM.frameGet f2 sl)
    (hB : AVM.frameGet f1 desc.sBbase = AVM.frameGet f2 desc.sBbase)
    (hBl : ∀ sl, desc.sBlen? = some sl → AVM.frameGet f1 sl = AVM.frameGet f2 sl)
    (hO : AVM.frameGet f1 desc.sObase = AVM.frameGet f2 desc.sObase) :
    ∀ i c m, stepLimbAddMem64 desc f1 i c m = stepLimbAddMem64 desc f2 i c m := by
  intro i c m
  have hAlEq : desc.sAlen?.map (AVM.frameGet f1) = desc.sAlen?.map (AVM.frameGet f2) := by
    cases h : desc.sAlen? with | none => rfl | some sl => exact congrArg some (hAl sl h)
  have hBlEq : desc.sBlen?.map (AVM.frameGet f1) = desc.sBlen?.map (AVM.frameGet f2) := by
    cases h : desc.sBlen? with | none => rfl | some sl => exact congrArg some (hBl sl h)
  unfold stepLimbAddMem64; rw [hA, hAlEq, hB, hBlEq, hO]

private theorem limbAddLoopMem64_frame_congr {desc : LimbAddDesc} {f1 f2 : List UInt64}
    {lim : UInt64}
    (hA : AVM.frameGet f1 desc.sAbase = AVM.frameGet f2 desc.sAbase)
    (hAl : ∀ sl, desc.sAlen? = some sl → AVM.frameGet f1 sl = AVM.frameGet f2 sl)
    (hB : AVM.frameGet f1 desc.sBbase = AVM.frameGet f2 desc.sBbase)
    (hBl : ∀ sl, desc.sBlen? = some sl → AVM.frameGet f1 sl = AVM.frameGet f2 sl)
    (hO : AVM.frameGet f1 desc.sObase = AVM.frameGet f2 desc.sObase) :
    ∀ n i c m,
      limbAddLoopMem64 desc f1 lim n i c m = limbAddLoopMem64 desc f2 lim n i c m := by
  intro n; induction n with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro i c m; unfold limbAddLoopMem64
    by_cases hlt : i < lim
    · rw [ite_eq_left hlt, ite_eq_left hlt, stepLimbAddMem64_frame_congr hA hAl hB hBl hO]
      cases stepLimbAddMem64 desc f2 i c m with
      | none => rfl
      | some p => exact ih (i + 1) p.1 p.2
    · rw [ite_eq_right hlt, ite_eq_right hlt]

private theorem limbAdd_tail_equiv {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : LimbAddDesc} (hc : LimbAddIterContract P fn liveIn desc) :
    ∀ n s,
      s.pc = fn.entry.toNat + desc.headerOff →
      s.frame.length = fn.numSlots.toNat →
      AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim →
      (AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx).toNat = n →
      match limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim) n
          (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with
      | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
      | some (c', m') =>
        ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
          s'.pc = fn.entry.toNat + desc.exitOff ∧ s'.mem = m' ∧
          s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
          FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[])
            (AVM.frameSet (AVM.frameSet s.frame desc.sIdx (AVM.frameGet s.frame desc.sLim))
              desc.sCarry c') s'.frame := by
  intro n; induction n with
  | zero =>
    intro s _ _ hlt hdiff
    exact absurd hlt (Nat.not_lt_of_ge (Nat.le_of_sub_eq_zero hdiff))
  | succ m ih =>
    intro s hpc hlen hlt hdiff
    have ⟨hcNe, hcILt, hcCLt, hcExSz, hcIter⟩ := hc
    have h1 := hcIter s hpc hlen
    unfold limbAddLoopMem64; rw [ite_eq_left hlt]
    cases hst : stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
        (AVM.frameGet s.frame desc.sCarry) s.mem with
    | none => rw [hst] at h1; exact h1
    | some p =>
      obtain ⟨c1, m1⟩ := p; rw [hst] at h1
      obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
        hIdx1, hCarry1, hLim1, hA1, hAl1, hB1, hBl1, hO1, hLive1⟩ := h1
      have hinc := u64_add1_toNat hlt
      cases m with
      | zero =>
        have hEqN : (AVM.frameGet s.frame desc.sIdx + 1).toNat =
            (AVM.frameGet s.frame desc.sLim).toNat := by
          rw [hinc]; exact nat_add_eq_of_sub (Nat.le_of_lt hlt) hdiff
        have heqLim : AVM.frameGet s.frame desc.sIdx + 1 = AVM.frameGet s.frame desc.sLim :=
          UInt64.toNat.inj hEqN
        have hnot : ¬ (AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim) :=
          fun h => Nat.lt_irrefl _ (hEqN ▸ UInt64.lt_iff_toNat_lt.mp h)
        rw [ite_eq_right hnot] at hpc1
        exact ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1,
          la_frameAgree_base hlen hlen1 hcExSz hcNe hcILt hcCLt (hIdx1.trans heqLim) hCarry1 hLive1⟩
      | succ m' =>
        have hdiff1 : (AVM.frameGet s.frame desc.sLim).toNat -
            (AVM.frameGet s.frame desc.sIdx + 1).toNat = m' + 1 := by
          rw [hinc, Nat.sub_add_eq, hdiff]; rfl
        have hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim :=
          UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_sub_eq_succ hdiff1)
        rw [ite_eq_left hlt1] at hpc1
        dsimp only
        have hcongr := limbAddLoopMem64_frame_congr (lim := AVM.frameGet s.frame desc.sLim)
          hA1 hAl1 hB1 hBl1 hO1 (m' + 1) (AVM.frameGet s.frame desc.sIdx + 1) c1 m1
        rw [← hcongr, ← hLim1, ← hIdx1, ← hCarry1, ← hmem1]
        have hih := ih s1 hpc1 hlen1 (by rw [hIdx1, hLim1]; exact hlt1)
          (by rw [hLim1, hIdx1]; exact hdiff1)
        cases hloop : limbAddLoopMem64 desc s1.frame (AVM.frameGet s1.frame desc.sLim) (m' + 1)
            (AVM.frameGet s1.frame desc.sIdx) (AVM.frameGet s1.frame desc.sCarry) s1.mem with
        | none =>
          rw [hloop] at hih; obtain ⟨k2, hk2⟩ := hih
          exact ⟨k1 + k2, la_trap_compose hrun1 hk2⟩
        | some p2 =>
          obtain ⟨c', m'⟩ := p2; rw [hloop] at hih
          obtain ⟨k2, s', hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hag2⟩ := hih
          exact ⟨k1 + k2, s', Nat.add_pos_left hk1Pos _, la_run_compose hrun1 hrun2,
            hpc2, hmem2, hstk2.trans hstk1, hrc2.trans hrc1,
            la_frameAgree_step hlen hlen1 hcExSz hcNe hcILt hcCLt hLive1 hag2 rfl⟩

private theorem limbAdd_contract_sound {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : LimbAddDesc} {s : AVM.State}
    (hc : LimbAddIterContract P fn liveIn desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat) :
    (execLimbAddAVM desc fn.entry.toNat s = none →
      ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execLimbAddAVM desc fn.entry.toNat s = some sExec →
      ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame) := by
  have ⟨hcNe, hcILt, hcCLt, hcExSz, hcIter⟩ := hc
  have h1 := hcIter s hpc hlen
  unfold execLimbAddAVM; dsimp only
  cases hst : stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sCarry) s.mem with
  | none => rw [hst] at h1; exact ⟨fun _ => h1, fun _ h => by cases h⟩
  | some p1 =>
    obtain ⟨c1, m1⟩ := p1; rw [hst] at h1; dsimp only
    obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
      hIdx1, hCarry1, hLim1, hA1, hAl1, hB1, hBl1, hO1, hLive1⟩ := h1
    by_cases hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
    · rw [ite_eq_left hlt1] at hpc1 ⊢
      have hcongr := limbAddLoopMem64_frame_congr (lim := AVM.frameGet s.frame desc.sLim)
        hA1 hAl1 hB1 hBl1 hO1
        ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx + 1).toNat)
        (AVM.frameGet s.frame desc.sIdx + 1) c1 m1
      rw [← hcongr, ← hLim1, ← hIdx1, ← hCarry1, ← hmem1]
      have htail := limbAdd_tail_equiv hc
        ((AVM.frameGet s1.frame desc.sLim).toNat - (AVM.frameGet s1.frame desc.sIdx).toNat)
        s1 hpc1 hlen1 (by rw [hIdx1, hLim1]; exact hlt1) rfl
      cases hloop : limbAddLoopMem64 desc s1.frame (AVM.frameGet s1.frame desc.sLim)
          ((AVM.frameGet s1.frame desc.sLim).toNat - (AVM.frameGet s1.frame desc.sIdx).toNat)
          (AVM.frameGet s1.frame desc.sIdx) (AVM.frameGet s1.frame desc.sCarry) s1.mem with
      | none =>
        rw [hloop] at htail
        refine ⟨fun _ => ?_, fun _ h => by cases h⟩
        obtain ⟨k2, hk2⟩ := htail
        exact ⟨k1 + k2, la_trap_compose hrun1 hk2⟩
      | some p2 =>
        obtain ⟨c', m'⟩ := p2; rw [hloop] at htail; dsimp only
        refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
        injection hsEq with hsEq; subst hsEq
        obtain ⟨k2, s', hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hag2⟩ := htail
        exact ⟨k1 + k2, s', Nat.add_pos_left hk1Pos _, la_run_compose hrun1 hrun2,
          hpc2, hmem2, hstk2.trans hstk1, hrc2.trans hrc1,
          la_frameAgree_step hlen hlen1 hcExSz hcNe hcILt hcCLt hLive1 hag2 rfl⟩
    · rw [ite_eq_right hlt1] at hpc1 ⊢
      refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
      injection hsEq with hsEq; subst hsEq
      exact ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1,
        la_frameAgree_base hlen hlen1 hcExSz hcNe hcILt hcCLt hIdx1 hCarry1 hLive1⟩

private theorem prog_code_eq_extractSlice {P : Prog} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) :
    ∀ k, k < (extractSlice P.code fn).size →
      P.code[fn.entry.toNat + k]? = (extractSlice P.code fn)[k]? := by
  have hfnOk := prog_wf_fn_code_bound hwf hfn
  have hcode := extractSlice_code_props hfnOk (slice := extractSlice P.code fn) rfl
  exact fun k hk => (hcode k hk).2

private theorem asLd8xU4?_spec {o : Option Instr} {d b i : Slot} {disp : UInt64}
    (h : asLd8xU4? o = some (d, b, i, disp)) : o = some (.ld8x d b i disp 0xffffffffffffffff) := by
  unfold asLd8xU4? at h; km_p0 o h; obtain ⟨hm, heq⟩ := km_ite_some h
  rw [beq_iff_eq.mp hm]
  rcases Prod.mk.inj heq with ⟨rfl, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
private theorem asSt8xU4?_spec {o : Option Instr} {v b i : Slot} {disp : UInt64}
    (h : asSt8xU4? o = some (v, b, i, disp)) : o = some (.st8x v b i disp) := by
  unfold asSt8xU4? at h; km_p0 o h
  have heq := Option.some.inj h
  rcases Prod.mk.inj heq with ⟨rfl, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
private theorem asAddc64U4?_spec {o : Option Instr} {d0 d1 a b c : Slot}
    (h : asAddc64U4? o = some (d0, d1, a, b, c)) :
    o = some (.addc d0 d1 a b c 64 0xffffffffffffffff) := by
  unfold asAddc64U4? at h; km_p0 o h; obtain ⟨hnm, heq⟩ := km_ite_some h
  refine ba2 hnm fun hn hm => ?_
  rw [beq_iff_eq.mp hn, beq_iff_eq.mp hm]
  rcases Prod.mk.inj heq with ⟨rfl, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; rfl
private theorem asAddI4U4?_spec {o : Option Instr} {d a : Slot}
    (h : asAddI4U4? o = some (d, a)) : o = some (.addI d a 4 0xffffffffffffffff) := by
  unfold asAddI4U4? at h; km_p0 o h; obtain ⟨him, heq⟩ := km_ite_some h
  refine ba2 him fun hi hm => ?_
  rw [beq_iff_eq.mp hi, beq_iff_eq.mp hm]
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
private theorem asJultU4?_spec {o : Option Instr} {a b : Slot} {tgt : UInt32}
    (h : asJultU4? o = some (a, b, tgt)) : o = some (.jult a b tgt) := by
  unfold asJultU4? at h; km_p0 o h
  have heq := Option.some.inj h
  rcases Prod.mk.inj heq with ⟨rfl, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rfl

private theorem u64_ld8x_addr_eq (base idx : UInt64) (m : Nat)
    (hno : idx.toNat + m < 2 ^ 64) :
    base + (idx <<< 3) + UInt64.ofNat (8 * m) = limbAddAddr base (idx + UInt64.ofNat m) := by
  have hmLt : m < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left m idx.toNat) hno
  have hsh : ∀ x : UInt64, (x <<< 3).toNat = (x.toNat * 8) % 2 ^ 64 := fun x => by
    rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]
  have hidxM : (idx + UInt64.ofNat m).toNat = idx.toNat + m := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hmLt, Nat.mod_eq_of_lt hno]
  apply UInt64.toNat.inj
  unfold limbAddAddr
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', hsh, hsh, hidxM]
  have hrhs : (base.toNat + ((idx.toNat + m) * 8) % 2 ^ 64) % 2 ^ 64 =
      (base.toNat + (idx.toNat * 8 + 8 * m)) % 2 ^ 64 := by
    rw [Nat.add_mod base.toNat (((idx.toNat + m) * 8) % 2 ^ 64), Nat.mod_mod,
      ← Nat.add_mod, Nat.add_mul, Nat.mul_comm m 8]
  have hlhs : ((base.toNat + (idx.toNat * 8) % 2 ^ 64) % 2 ^ 64 + (8 * m) % 2 ^ 64) % 2 ^ 64 =
      (base.toNat + (idx.toNat * 8 + 8 * m)) % 2 ^ 64 := by
    have h1 : (base.toNat + (idx.toNat * 8) % 2 ^ 64) % 2 ^ 64 =
        (base.toNat + idx.toNat * 8) % 2 ^ 64 := by
      rw [Nat.add_mod base.toNat ((idx.toNat * 8) % 2 ^ 64), Nat.mod_mod, ← Nat.add_mod]
    rw [h1, Nat.add_mod ((base.toNat + idx.toNat * 8) % 2 ^ 64) ((8 * m) % 2 ^ 64),
      Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  exact hlhs.trans hrhs.symm

private def U4InvAgree (desc : LimbAddDesc) (f f0 : List UInt64) : Prop :=
  AVM.frameGet f desc.sIdx = AVM.frameGet f0 desc.sIdx ∧
  AVM.frameGet f desc.sLim = AVM.frameGet f0 desc.sLim ∧
  AVM.frameGet f desc.sAbase = AVM.frameGet f0 desc.sAbase ∧
  AVM.frameGet f desc.sBbase = AVM.frameGet f0 desc.sBbase ∧
  AVM.frameGet f desc.sObase = AVM.frameGet f0 desc.sObase

private theorem u4InvAgree_refl (desc : LimbAddDesc) (f : List UInt64) :
    U4InvAgree desc f f := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem step_u4_one_limb {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {exitLive : Array Bool} {desc : LimbAddDesc} {cIn : Slot} {off m : Nat}
    {step : LimbAddU4Step} {s : AVM.State} {f0 : List UInt64} {c : UInt64} {ns : Nat}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hbd : off + 3 < slice.size)
    (hm : matchLimbAddU4Step? slice ns exitLive desc.sIdx desc.sLim desc.sAbase desc.sBbase
      desc.sObase desc.sCarry cIn off (UInt64.ofNat (8 * m)) = some step)
    (hAlen : desc.sAlen? = some desc.sLim) (hBlen : desc.sBlen? = none)
    (hlen : s.frame.length = ns)
    (hCarry : AVM.frameGet s.frame cIn = c)
    (hInv : U4InvAgree desc s.frame f0)
    (hno : (AVM.frameGet f0 desc.sIdx).toNat + m < 2 ^ 64)
    (hmLt : AVM.frameGet f0 desc.sIdx + UInt64.ofNat m < AVM.frameGet f0 desc.sLim)
    (hpc : s.pc = fn.entry.toNat + off) :
    match stepLimbAddMem64 desc f0 (AVM.frameGet f0 desc.sIdx + UInt64.ofNat m) c s.mem with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some (cout, m') =>
      ∃ f',
        (∀ r, AVM.run P (4 + r) s =
          AVM.run P r { s with pc := fn.entry.toNat + (off + 4), frame := f', mem := m' }) ∧
        f'.length = ns ∧ AVM.frameGet f' step.cOut = cout ∧ U4InvAgree desc f' f0 ∧
        ∀ v, v < ns → v ≠ desc.sCarry.toNat → exitLive.getD v false = true →
          f'.getD v 0 = s.frame.getD v 0 := by
  unfold matchLimbAddU4Step? at hm
  rcases hmA : asLd8xU4? slice[off]? with _ | ⟨va, aBase, idxA, dispA⟩
  · rw [hmA] at hm; cases hm
  rw [hmA] at hm; dsimp only at hm
  rcases hmB : asLd8xU4? slice[off + 1]? with _ | ⟨vb, bBase, idxB, dispB⟩
  · rw [hmB] at hm; cases hm
  rw [hmB] at hm; dsimp only at hm
  rcases hmC : asAddc64U4? slice[off + 2]? with _ | ⟨sSum, cOut, argA, argB, cInOp⟩
  · rw [hmC] at hm; cases hm
  rw [hmC] at hm; dsimp only at hm
  rcases hmO : asSt8xU4? slice[off + 3]? with _ | ⟨sumSt, oBase, idxO, dispO⟩
  · rw [hmO] at hm; cases hm
  rw [hmO] at hm; dsimp only at hm
  obtain ⟨hcond, hStepEq⟩ := km_ite_some hm; subst hStepEq
  refine ba4 hcond fun hOps hBds hDisj hDead =>
    ba4 hOps fun hOps0 hCinB hStB hArgB =>
    ba9 hOps0 fun heAB heBB heOB hiAB hiBB hiOB hdAB hdBB hdOB =>
    ba5 hDisj fun hWrDisj hvaCinB hvbVaB hvbCinB hSumCoutB => ?_
  have h0 := asLd8xU4?_spec hmA; have h1 := asLd8xU4?_spec hmB
  have h2 := asAddc64U4?_spec hmC; have h3 := asSt8xU4?_spec hmO
  rw [beq_iff_eq.mp heAB, beq_iff_eq.mp hiAB, beq_iff_eq.mp hdAB] at h0
  rw [beq_iff_eq.mp heBB, beq_iff_eq.mp hiBB, beq_iff_eq.mp hdBB] at h1
  rw [beq_iff_eq.mp hCinB] at h2
  rw [beq_iff_eq.mp hStB, beq_iff_eq.mp heOB, beq_iff_eq.mp hiOB, beq_iff_eq.mp hdOB] at h3
  let invs : List Slot := [desc.sIdx, desc.sLim, desc.sAbase, desc.sBbase, desc.sObase]
  let wrs : List Slot := [va, vb, sSum, cOut]
  have wrNe : ∀ t ∈ wrs, ∀ x ∈ invs, t ≠ x := fun t ht x hx =>
    la_slotNotIn_ne (List.all_eq_true.mp hWrDisj t ht) hx
  have hvaLt : va.toNat < ns := la_all_lt hBds (by simp)
  have hvbLt : vb.toNat < ns := la_all_lt hBds (by simp)
  have hSumLt : sSum.toNat < ns := la_all_lt hBds (by simp)
  have hcOutLt : cOut.toNat < ns := la_all_lt hBds (by simp)
  have hvaCin := bne_iff_ne.mp hvaCinB; have hvbVa := bne_iff_ne.mp hvbVaB
  have hvbCin := bne_iff_ne.mp hvbCinB; have hSumCout := bne_iff_ne.mp hSumCoutB
  let idxV := AVM.frameGet f0 desc.sIdx
  let aBaseV := AVM.frameGet f0 desc.sAbase; let bBaseV := AVM.frameGet f0 desc.sBbase
  let oBaseV := AVM.frameGet f0 desc.sObase; let idxM := idxV + UInt64.ofNat m
  unfold stepLimbAddMem64 readLimbAddMem64
  dsimp only; rw [hAlen, hBlen]; dsimp only [Option.map_some, Option.map_none]
  rw [ite_eq_left hmLt]
  rcases hInv with ⟨hInvI, hInvL, hInvA, hInvB, hInvO⟩
  have hadrA := u64_ld8x_addr_eq aBaseV idxV m hno
  have hadrB := u64_ld8x_addr_eq bBaseV idxV m hno
  have hadrO := u64_ld8x_addr_eq oBaseV idxV m hno
  rcases hldA : AVM.memLoad s.mem 8 false (limbAddAddr aBaseV idxM) 0xffffffffffffffff with _ | av
  · exact ⟨0, avm_run_trap_0
      (avm_step_ldx hcode (la_lt_add0 hbd) h0 rfl hpc (by rw [hInvA, hInvI, hadrA]) hldA)⟩
  let f1 := AVM.frameSet s.frame va av
  have hlen1 := la_frameSet_len (s := va) (v := av) hlen
  let s1 : AVM.State := { s with pc := fn.entry.toNat + (off + 1), frame := f1 }
  have hs0 : AVM.step P s = .next s1 :=
    avm_step_ldx hcode (la_lt_add0 hbd) h0 rfl hpc (by rw [hInvA, hInvI, hadrA]) hldA
  have hf1B : AVM.frameGet f1 desc.sBbase = bBaseV := by
    rw [frameGet_set_ne _ (wrNe va (by simp [wrs]) desc.sBbase (by simp [invs])).symm]; exact hInvB
  have hf1I : AVM.frameGet f1 desc.sIdx = idxV := by
    rw [frameGet_set_ne _ (wrNe va (by simp [wrs]) desc.sIdx (by simp [invs])).symm]; exact hInvI
  rcases hldB : AVM.memLoad s.mem 8 false (limbAddAddr bBaseV idxM) 0xffffffffffffffff with _ | bv
  · exact ⟨1, avm_run_trap_1 hs0
      (avm_step_ldx (s := s1) hcode (la_lt_add hbd (by decide)) h1 rfl rfl
      (by dsimp only [s1]; rw [hf1B, hf1I, hadrB]) hldB)⟩
  let f2 := AVM.frameSet f1 vb bv
  have hlen2 := la_frameSet_len (s := vb) (v := bv) hlen1
  let s2 : AVM.State := { s with pc := fn.entry.toNat + (off + 2), frame := f2 }
  have hs1 : AVM.step P s1 = .next s2 :=
    avm_step_ldx (s := s1) hcode (la_lt_add hbd (by decide)) h1 rfl rfl
      (by dsimp only [s1]; rw [hf1B, hf1I, hadrB]) hldB
  have hf2Va : AVM.frameGet f2 va = av := by
    rw [frameGet_set_ne _ hvbVa.symm, frameGet_frameSet_self _ (hlen.symm ▸ hvaLt)]
  have hf2Vb : AVM.frameGet f2 vb = bv := frameGet_frameSet_self _ (hlen1.symm ▸ hvbLt)
  have hf2Cin : AVM.frameGet f2 cIn = c := by
    rw [frameGet_set_ne _ hvbCin.symm, frameGet_set_ne _ hvaCin.symm]; exact hCarry
  have hev : evalAddc 64 0xffffffffffffffff (AVM.frameGet f2 argA)
      (AVM.frameGet f2 argB) (AVM.frameGet f2 cIn) = limbAddStep av bv c := by
    rw [hf2Cin]
    rcases (Bool.or_eq_true _ _).mp hArgB with h1' | h2'
    · exact ba2 h1' fun ha hb => by
        rw [beq_iff_eq.mp ha, beq_iff_eq.mp hb, hf2Va, hf2Vb, ← limbAddStep_eq_evalAddc]
    · exact ba2 h2' fun ha hb => by
        rw [beq_iff_eq.mp ha, beq_iff_eq.mp hb, hf2Vb, hf2Va, addc_comm_args]
  let sumV := (limbAddStep av bv c).1; let coutV := (limbAddStep av bv c).2
  let f3 := AVM.frameSet (AVM.frameSet f2 sSum sumV) cOut coutV
  have hlen3a := la_frameSet_len (s := sSum) (v := sumV) hlen2
  have hlen3 := la_frameSet_len (s := cOut) (v := coutV) hlen3a
  let s3 : AVM.State := { s with pc := fn.entry.toNat + (off + 3), frame := f3 }
  have hs2 : AVM.step P s2 = .next s3 :=
    avm_step_tern2 (s := s2) hcode (la_lt_add hbd (by decide)) h2 rfl rfl hev
  have hpresF3 : ∀ u, u ≠ va.toNat → u ≠ vb.toNat → u ≠ sSum.toNat → u ≠ cOut.toNat →
      f3.getD u 0 = s.frame.getD u 0 := fun u h1u h2u h3u h4u => by
    rw [frameSet_getD_ne _ _ _ h4u, frameSet_getD_ne _ _ _ h3u,
      frameSet_getD_ne _ _ _ h2u, frameSet_getD_ne _ _ _ h1u]
  have hf3Get : ∀ x ∈ invs, AVM.frameGet f3 x = AVM.frameGet s.frame x := fun x hx =>
    hpresF3 _ (slot_toNat_ne_of_ne (wrNe va (by simp [wrs]) x hx).symm)
      (slot_toNat_ne_of_ne (wrNe vb (by simp [wrs]) x hx).symm)
      (slot_toNat_ne_of_ne (wrNe sSum (by simp [wrs]) x hx).symm)
      (slot_toNat_ne_of_ne (wrNe cOut (by simp [wrs]) x hx).symm)
  have hf3Inv : U4InvAgree desc f3 f0 :=
    ⟨(hf3Get desc.sIdx (by simp [invs])).trans hInvI,
     (hf3Get desc.sLim (by simp [invs])).trans hInvL,
     (hf3Get desc.sAbase (by simp [invs])).trans hInvA,
     (hf3Get desc.sBbase (by simp [invs])).trans hInvB,
     (hf3Get desc.sObase (by simp [invs])).trans hInvO⟩
  have hf3Sum : AVM.frameGet f3 sSum = sumV := by
    rw [frameGet_set_ne _ hSumCout, frameGet_frameSet_self _ (hlen2.symm ▸ hSumLt)]
  cases hms : AVM.memStore s.mem 8 (limbAddAddr oBaseV idxM) sumV with
  | none =>
    have hms' := hms; dsimp only [oBaseV, idxM, idxV, sumV] at hms; dsimp only; rw [hms]
    exact ⟨3, avm_run_trap_3 hs0 hs1 hs2 (avm_step_stx (s := s3) hcode hbd h3 rfl rfl hf3Sum
      (by dsimp only [s3]; rw [hf3Inv.2.2.2.2, hf3Inv.1, hadrO]) hms')⟩
  | some m' =>
    have hms' := hms; dsimp only [oBaseV, idxM, idxV, sumV] at hms; dsimp only; rw [hms]
    let s4 : AVM.State := { s with pc := fn.entry.toNat + (off + 4), frame := f3, mem := m' }
    have hs3 : AVM.step P s3 = .next s4 := avm_step_stx (s := s3) hcode hbd h3 rfl rfl hf3Sum
      (by dsimp only [s3]; rw [hf3Inv.2.2.2.2, hf3Inv.1, hadrO]) hms'
    exact ⟨f3, avm_run_4 hs0 hs1 hs2 hs3, hlen3, frameGet_frameSet_self _ (hlen3a.symm ▸ hcOutLt),
      hf3Inv, fun v _ hvC hvLive =>
        hpresF3 v (la_all_dead_or hDead (by simp) hvC hvLive)
          (la_all_dead_or hDead (by simp) hvC hvLive)
          (la_all_dead_or hDead (by simp) hvC hvLive)
          (la_all_dead_or hDead (by simp) hvC hvLive)⟩

private theorem u4_loop_mem64_step4 {desc : LimbAddDesc} {f : List UInt64} {lim i c : UInt64}
    {m : Mem 64} {n : Nat} (h4 : i.toNat + 4 ≤ lim.toNat) :
    limbAddLoopMem64 desc f lim (4 + n) i c m =
      match stepLimbAddMem64 desc f (i + UInt64.ofNat 0) c m with
      | none => none
      | some (c1, m1) =>
        match stepLimbAddMem64 desc f (i + UInt64.ofNat 1) c1 m1 with
        | none => none
        | some (c2, m2) =>
          match stepLimbAddMem64 desc f (i + UInt64.ofNat 2) c2 m2 with
          | none => none
          | some (c3, m3) =>
            match stepLimbAddMem64 desc f (i + UInt64.ofNat 3) c3 m3 with
            | none => none
            | some (c4, m4) => limbAddLoopMem64 desc f lim n (i + 4) c4 m4 := by
  have hlim64 := lim.toNat_lt
  have hadd : ∀ k : Nat, k ≤ 4 → (i + UInt64.ofNat k).toNat = i.toNat + k := fun k hk => by
    have hk4 : i.toNat + k < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left hk _) h4) hlim64
    rw [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k _) hk4), Nat.mod_eq_of_lt hk4]
  have haddK : ∀ k : Nat, k ≤ 3 → i + UInt64.ofNat k + 1 = i + UInt64.ofNat (k + 1) :=
    fun k hk => UInt64.toNat.inj <| by
      have hk1 : k + 1 ≤ 4 := Nat.succ_le_succ hk
      rw [hadd (k + 1) hk1, UInt64.toNat_add, hadd k (Nat.le_trans hk (by decide)),
        show (1 : UInt64).toNat = 1 from rfl, Nat.add_assoc,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left hk1 _) h4) hlim64)]
  have hltK : ∀ k : Nat, k ≤ 3 → i + UInt64.ofNat k < lim := fun k hk =>
    UInt64.lt_iff_toNat_lt.mpr <| by
      rw [hadd k (Nat.le_trans hk (by decide))]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hk) _) h4
  have he2 : i + 1 + 1 = i + UInt64.ofNat 2 := haddK 1 (by decide)
  have he3 : i + 1 + 1 + 1 = i + UInt64.ofNat 3 := by rw [he2]; exact haddK 2 (by decide)
  have he4 : i + 1 + 1 + 1 + 1 = i + 4 := by rw [he3]; exact haddK 3 (by decide)
  rw [Nat.add_comm 4 n]; dsimp only [limbAddLoopMem64]
  rw [he4, he3, he2, show i + 1 = i + UInt64.ofNat 1 from rfl,
    show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
  have hlt0 : i < lim :=
    UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h4)
  rw [ite_eq_left hlt0]
  rcases stepLimbAddMem64 desc f i c m with _ | ⟨c1, m1⟩; · rfl
  dsimp only; rw [ite_eq_left (hltK 1 (by decide))]
  rcases stepLimbAddMem64 desc f (i + UInt64.ofNat 1) c1 m1 with _ | ⟨c2, m2⟩; · rfl
  dsimp only; rw [ite_eq_left (hltK 2 (by decide))]
  rcases stepLimbAddMem64 desc f (i + UInt64.ofNat 2) c2 m2 with _ | ⟨c3, m3⟩; · rfl
  dsimp only; rw [ite_eq_left (hltK 3 (by decide))]
  rcases stepLimbAddMem64 desc f (i + UInt64.ofNat 3) c3 m3 with _ | ⟨c4, m4⟩ <;> rfl

private theorem u4_loop_mem64_split4 {desc : LimbAddDesc} {f : List UInt64} {lim i c : UInt64}
    {m : Mem 64} {n : Nat} (h4 : i.toNat + 4 ≤ lim.toNat) :
    limbAddLoopMem64 desc f lim (4 + n) i c m =
      match limbAddLoopMem64 desc f lim 4 i c m with
      | none => none
      | some (c4, m4) => limbAddLoopMem64 desc f lim n (i + 4) c4 m4 := by
  rw [u4_loop_mem64_step4 (n := n) h4, show (4 : Nat) = 4 + 0 from rfl,
    u4_loop_mem64_step4 (n := 0) h4]
  rcases stepLimbAddMem64 desc f (i + UInt64.ofNat 0) c m with _ | ⟨c1, m1⟩; · rfl
  dsimp only; rcases stepLimbAddMem64 desc f (i + UInt64.ofNat 1) c1 m1 with _ | ⟨c2, m2⟩; · rfl
  dsimp only; rcases stepLimbAddMem64 desc f (i + UInt64.ofNat 2) c2 m2 with _ | ⟨c3, m3⟩; · rfl
  dsimp only; rcases stepLimbAddMem64 desc f (i + UInt64.ofNat 3) c3 m3 with _ | ⟨c4, m4⟩; · rfl
  dsimp only [limbAddLoopMem64]

private def LimbAddU4IterContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : LimbAddDesc) : Prop :=
  desc.sIdx ≠ desc.sCarry ∧
  desc.sIdx.toNat < fn.numSlots.toNat ∧
  desc.sCarry.toNat < fn.numSlots.toNat ∧
  (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat ∧
  desc.sAlen? = some desc.sLim ∧
  desc.sBlen? = none ∧
  (∀ (s : AVM.State),
    s.pc = fn.entry.toNat + desc.headerOff →
    s.frame.length = fn.numSlots.toNat →
    (AVM.frameGet s.frame desc.sIdx).toNat + 4 ≤ (AVM.frameGet s.frame desc.sLim).toNat →
    match limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim) 4
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some (c4, m4) =>
      ∃ s1,
        (∀ r, AVM.run P (18 + r) s = AVM.run P r s1) ∧
        s1.pc = fn.entry.toNat +
          (if AVM.frameGet s.frame desc.sIdx + 4 < AVM.frameGet s.frame desc.sLim
           then desc.headerOff else desc.exitOff) ∧
        s1.mem = m4 ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
        s1.frame.length = fn.numSlots.toNat ∧
        AVM.frameGet s1.frame desc.sIdx = AVM.frameGet s.frame desc.sIdx + 4 ∧
        AVM.frameGet s1.frame desc.sCarry = c4 ∧
        AVM.frameGet s1.frame desc.sLim = AVM.frameGet s.frame desc.sLim ∧
        AVM.frameGet s1.frame desc.sAbase = AVM.frameGet s.frame desc.sAbase ∧
        AVM.frameGet s1.frame desc.sBbase = AVM.frameGet s.frame desc.sBbase ∧
        AVM.frameGet s1.frame desc.sObase = AVM.frameGet s.frame desc.sObase ∧
        (∀ v, v < fn.numSlots.toNat → v ≠ desc.sIdx.toNat → v ≠ desc.sCarry.toNat →
          (liveIn.getD desc.exitOff #[]).getD v false = true →
          s1.frame.getD v 0 = s.frame.getD v 0))

private theorem u4_chain {P : Prog} {fn : FnInfo} {slice : Array Instr} {exitLive : Array Bool}
    {d : LimbAddDesc} {cIn : Slot} {off m kPrev : Nat} {step : LimbAddU4Step}
    {s0 : AVM.State} {fCur : List UInt64} {cCur : UInt64} {mCur : Mem 64}
    {ns : Nat} {R : UInt64 → Mem 64 → Option (UInt64 × Mem 64)}
    {Cont : UInt64 → Mem 64 → Prop}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hbd : off + 3 < slice.size)
    (hm : matchLimbAddU4Step? slice ns exitLive d.sIdx d.sLim d.sAbase d.sBbase
      d.sObase d.sCarry cIn off (UInt64.ofNat (8 * m)) = some step)
    (hAlen : d.sAlen? = some d.sLim) (hBlen : d.sBlen? = none)
    (hrunPrev : ∀ r, AVM.run P (kPrev + r) s0 =
      AVM.run P r { s0 with pc := fn.entry.toNat + off, frame := fCur, mem := mCur })
    (hlenCur : fCur.length = ns) (hCarryCur : AVM.frameGet fCur cIn = cCur)
    (hInvCur : U4InvAgree d fCur s0.frame)
    (hPresPrev : ∀ v, v < ns → v ≠ d.sCarry.toNat → exitLive.getD v false = true →
      fCur.getD v 0 = s0.frame.getD v 0)
    (hno : (AVM.frameGet s0.frame d.sIdx).toNat + m < 2 ^ 64)
    (hmLt : AVM.frameGet s0.frame d.sIdx + UInt64.ofNat m < AVM.frameGet s0.frame d.sLim)
    (kNext : ∀ cN mN fN,
      (∀ r, AVM.run P (kPrev + 4 + r) s0 =
        AVM.run P r { s0 with pc := fn.entry.toNat + (off + 4), frame := fN, mem := mN }) →
      fN.length = ns → AVM.frameGet fN step.cOut = cN → U4InvAgree d fN s0.frame →
      (∀ v, v < ns → v ≠ d.sCarry.toNat → exitLive.getD v false = true →
        fN.getD v 0 = s0.frame.getD v 0) →
      match R cN mN with
      | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s0 = .trap
      | some (c', m') => Cont c' m') :
    match (match stepLimbAddMem64 d s0.frame (AVM.frameGet s0.frame d.sIdx + UInt64.ofNat m)
        cCur mCur with | none => none | some (cN, mN) => R cN mN) with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s0 = .trap
    | some (c', m') => Cont c' m' := by
  let sCur : AVM.State := { s0 with pc := fn.entry.toNat + off, frame := fCur, mem := mCur }
  have hst := step_u4_one_limb (desc := d) (m := m) (f0 := s0.frame) (s := sCur)
    hcode hbd hm hAlen hBlen hlenCur hCarryCur hInvCur hno hmLt rfl
  rcases hS : stepLimbAddMem64 d s0.frame (AVM.frameGet s0.frame d.sIdx + UInt64.ofNat m)
      cCur mCur with _ | ⟨cN, mN⟩
  · rw [hS] at hst; obtain ⟨kt, hkt⟩ := hst
    exact ⟨kPrev + kt, la_trap_compose hrunPrev hkt⟩
  · rw [hS] at hst; obtain ⟨fN, hrunN, hlenN, hcN, hinvN, hpresN⟩ := hst
    exact kNext cN mN fN (la_run_compose hrunPrev hrunN) hlenN hcN hinvN
      (fun v hvLt hvC hvLv => (hpresN v hvLt hvC hvLv).trans (hPresPrev v hvLt hvC hvLv))

private theorem checkLimbAddUnroll4At_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkLimbAddUnroll4At fn slice liveIn st = some desc) :
    LimbAddU4IterContract P fn liveIn desc := by
  unfold checkLimbAddUnroll4At at hchk
  obtain ⟨hpreF, hchk⟩ := km_ite_none hchk
  obtain ⟨hliveSzF, hchk⟩ := km_ite_none hchk
  have hst18 : st + 18 < slice.size :=
    Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp hpreF).2)
  have hExitSz : (liveIn.getD (st + 18) #[]).size = fn.numSlots.toNat :=
    of_decide_eq_true (by
      have h : (!((liveIn.getD (st + 18) #[]).size == fn.numSlots.toNat)) = false := hliveSzF
      cases hb : ((liveIn.getD (st + 18) #[]).size == fn.numSlots.toNat)
      · rw [hb] at h; cases h
      · exact hb)
  rcases hh0 : asLd8xU4? slice[st]? with _ | ⟨_, sAbase, sIdx, _⟩
  · rw [hh0] at hchk; cases hchk
  rw [hh0] at hchk; dsimp only at hchk
  rcases hh1 : asLd8xU4? slice[st + 1]? with _ | ⟨_, sBbase, _, _⟩
  · rw [hh1] at hchk; cases hchk
  rw [hh1] at hchk; dsimp only at hchk
  rcases hh2 : asAddc64U4? slice[st + 2]? with _ | ⟨_, _, _, _, sCarry⟩
  · rw [hh2] at hchk; cases hchk
  rw [hh2] at hchk; dsimp only at hchk
  rcases hh3 : asSt8xU4? slice[st + 3]? with _ | ⟨_, sObase, _, _⟩
  · rw [hh3] at hchk; cases hchk
  rw [hh3] at hchk; dsimp only at hchk
  rcases hh16 : asAddI4U4? slice[st + 16]? with _ | ⟨idxAddDst, idxAddSrc⟩
  · rw [hh16] at hchk; cases hchk
  rw [hh16] at hchk; dsimp only at hchk
  rcases hh17 : asJultU4? slice[st + 17]? with _ | ⟨idxCmp, sLim, backPc⟩
  · rw [hh17] at hchk; cases hchk
  rw [hh17] at hchk; dsimp only at hchk
  obtain ⟨hhdrNeg, hchk⟩ := km_ite_none hchk
  have hhdr : (idxAddDst == sIdx && idxAddSrc == sIdx && idxCmp == sIdx &&
      backPc.toNat == fn.entry.toNat + st && sIdx != sCarry &&
      slotNotIn sIdx [sLim, sAbase, sBbase, sObase] &&
      slotNotIn sCarry [sIdx, sLim, sAbase, sBbase, sObase] &&
      decide (sCarry.toNat < fn.numSlots.toNat) &&
      [sIdx, sLim, sAbase, sBbase, sObase].all (·.toNat < fn.numSlots.toNat)) = true :=
    la_bool_not_false hhdrNeg
  refine ba9 hhdr fun hd1B hd2B hd3B hbackPcB hICB hInI _ hCarryLtB hInvsLt => ?_
  have h16 := asAddI4U4?_spec hh16; have h17 := asJultU4?_spec hh17
  rw [beq_iff_eq.mp hd1B, beq_iff_eq.mp hd2B] at h16
  rw [beq_iff_eq.mp hd3B] at h17
  have hbackPc := beq_iff_eq.mp hbackPcB; have hIC := bne_iff_ne.mp hICB
  have hCarryLt := of_decide_eq_true hCarryLtB
  have hIdxLt : sIdx.toNat < fn.numSlots.toNat := la_all_lt hInvsLt (by simp)
  rcases hm0 : matchLimbAddU4Step? slice fn.numSlots.toNat (liveIn.getD (st + 18) #[])
      sIdx sLim sAbase sBbase sObase sCarry sCarry st 0 with _ | l0
  · rw [hm0] at hchk; cases hchk
  rw [hm0] at hchk; dsimp only at hchk
  rcases hm1 : matchLimbAddU4Step? slice fn.numSlots.toNat (liveIn.getD (st + 18) #[])
      sIdx sLim sAbase sBbase sObase sCarry l0.cOut (st + 4) 8 with _ | l1
  · rw [hm1] at hchk; cases hchk
  rw [hm1] at hchk; dsimp only at hchk
  rcases hm2 : matchLimbAddU4Step? slice fn.numSlots.toNat (liveIn.getD (st + 18) #[])
      sIdx sLim sAbase sBbase sObase sCarry l1.cOut (st + 8) 16 with _ | l2
  · rw [hm2] at hchk; cases hchk
  rw [hm2] at hchk; dsimp only at hchk
  rcases hm3 : matchLimbAddU4Step? slice fn.numSlots.toNat (liveIn.getD (st + 18) #[])
      sIdx sLim sAbase sBbase sObase sCarry l2.cOut (st + 12) 24 with _ | l3
  · rw [hm3] at hchk; cases hchk
  rw [hm3] at hchk; dsimp only at hchk
  obtain ⟨hc3EqB, hdEq⟩ := km_ite_some hchk; subst hdEq
  have hc3Eq := beq_iff_eq.mp hc3EqB
  let d : LimbAddDesc :=
    { sIdx := sIdx, sLim := sLim, sAbase := sAbase, sAlen? := some sLim,
      sBbase := sBbase, sBlen? := none, sObase := sObase, sCarry := sCarry,
      headerOff := st, exitOff := st + 18 }
  change LimbAddU4IterContract P fn liveIn d
  refine ⟨hIC, hIdxLt, hCarryLt, hExitSz, rfl, rfl, fun s hpc hlen h4 => ?_⟩
  have hlim64 := (AVM.frameGet s.frame sLim).toNat_lt
  have hnoK : ∀ m : Nat, m ≤ 3 → (AVM.frameGet s.frame d.sIdx).toNat + m < 2 ^ 64 :=
    fun m hm => Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hm (by decide)) _) h4) hlim64
  have hmLt : ∀ m : Nat, m ≤ 3 →
      AVM.frameGet s.frame d.sIdx + UInt64.ofNat m < AVM.frameGet s.frame d.sLim := fun m hm =>
    UInt64.lt_iff_toNat_lt.mpr <| by
      have hm4 : m < 4 := Nat.lt_succ_of_le hm
      rw [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left m _) (hnoK m hm)),
        Nat.mod_eq_of_lt (hnoK m hm)]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm4 _) h4
  rw [show (4 : Nat) = 4 + 0 from rfl, u4_loop_mem64_step4 (desc := d) (n := 0) h4]
  have hrun0 : ∀ r, AVM.run P (0 + r) s =
      AVM.run P r { s with pc := fn.entry.toNat + st, frame := s.frame, mem := s.mem } :=
    fun r => by rw [Nat.zero_add, ← hpc]
  refine u4_chain (d := d) (m := 0) (kPrev := 0) hcode (la_lt_add hst18 (by decide))
    hm0 rfl rfl hrun0 hlen rfl (u4InvAgree_refl d _) (fun _ _ _ _ => rfl)
    (hnoK 0 (by decide)) (hmLt 0 (by decide)) fun c1 m1 f1 hrun1 hlen1 hc1 hinv1 hpres1 => ?_
  refine u4_chain (d := d) (m := 1) (kPrev := 4) hcode (la_lt_add2 hst18 (by decide))
    hm1 rfl rfl hrun1 hlen1 hc1 hinv1 hpres1
    (hnoK 1 (by decide)) (hmLt 1 (by decide)) fun c2 m2 f2 hrun2 hlen2 hc2 hinv2 hpres2 => ?_
  refine u4_chain (d := d) (m := 2) (kPrev := 8) hcode (la_lt_add2 hst18 (by decide))
    hm2 rfl rfl (Nat.add_assoc st 4 4 ▸ hrun2) hlen2 hc2 hinv2 hpres2
    (hnoK 2 (by decide)) (hmLt 2 (by decide)) fun c3 m3 f3 hrun3 hlen3 hc3 hinv3 hpres3 => ?_
  refine u4_chain (d := d) (m := 3) (kPrev := 12) hcode (la_lt_add2 hst18 (by decide))
    hm3 rfl rfl (Nat.add_assoc st 8 4 ▸ hrun3) hlen3 hc3 hinv3 hpres3
    (hnoK 3 (by decide)) (hmLt 3 (by decide)) fun c4 m4 f4 hrun4 hlen4 hc4 hinv4 hpres4 => ?_
  dsimp only [limbAddLoopMem64]
  rw [hc3Eq] at hc4
  rcases hinv4 with ⟨hinv4I, hinv4L, hinv4A, hinv4B, hinv4O⟩
  let sD : AVM.State := { s with pc := fn.entry.toNat + (st + 16), frame := f4, mem := m4 }
  let f5 := AVM.frameSet f4 sIdx (AVM.frameGet s.frame sIdx + 4)
  let sE : AVM.State := { s with pc := fn.entry.toNat + (st + 17), frame := f5, mem := m4 }
  have hsD : AVM.step P sD = .next sE := avm_step_binI (s := sD) hcode
    (la_lt_add hst18 (by decide)) h16 rfl rfl
    (by dsimp only [sD]; rw [hinv4I, u64_and_allOnes_eq])
  let sF : AVM.State :=
    { s with
      pc := fn.entry.toNat +
        (if AVM.frameGet s.frame sIdx + 4 < AVM.frameGet s.frame sLim then st else st + 18)
      frame := f5, mem := m4 }
  have hf5Idx : AVM.frameGet f5 sIdx = AVM.frameGet s.frame sIdx + 4 :=
    frameGet_frameSet_self _ (hlen4.symm ▸ hIdxLt)
  have hILim : sIdx ≠ sLim := la_slotNotIn_ne hInI (by simp)
  have hf5Lim : AVM.frameGet f5 sLim = AVM.frameGet s.frame sLim := by
    rw [frameGet_set_ne _ hILim.symm]; exact hinv4L
  have hsE : AVM.step P sE = .next sF :=
    avm_step_brc (s := sE) hcode (la_lt_add hst18 (by decide)) h17 rfl rfl (by
      dsimp only [sE]; rw [hf5Idx, hf5Lim]
      by_cases hlt4 : AVM.frameGet s.frame sIdx + 4 < AVM.frameGet s.frame sLim
      · rw [decide_eq_true hlt4, ite_eq_left rfl, ite_eq_left hlt4, hbackPc]
      · rw [decide_eq_false hlt4, ite_eq_right Bool.false_ne_true, ite_eq_right hlt4])
  have hIAb : sIdx ≠ sAbase := la_slotNotIn_ne hInI (by simp)
  have hIBb : sIdx ≠ sBbase := la_slotNotIn_ne hInI (by simp)
  have hIOb : sIdx ≠ sObase := la_slotNotIn_ne hInI (by simp)
  exact ⟨sF, la_run_compose (s1 := sD)
    (fun r => by dsimp only [sD]; rw [← Nat.add_assoc st 12 4]; exact hrun4 r) (avm_run_2 hsD hsE),
    rfl, rfl, rfl, rfl, la_frameSet_len hlen4, hf5Idx,
    by rw [frameGet_set_ne _ hIC.symm]; exact hc4, hf5Lim,
    by rw [frameGet_set_ne _ hIAb.symm]; exact hinv4A,
    by rw [frameGet_set_ne _ hIBb.symm]; exact hinv4B,
    by rw [frameGet_set_ne _ hIOb.symm]; exact hinv4O,
    fun v hvLt hvI hvC hvLive =>
      (frameSet_getD_ne f4 sIdx _ hvI).trans (hpres4 v hvLt hvC hvLive)⟩

private theorem u4_blocks_equiv {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : LimbAddDesc} (hc : LimbAddU4IterContract P fn liveIn desc) :
    ∀ q s, s.pc = fn.entry.toNat + desc.headerOff → s.frame.length = fn.numSlots.toNat →
      (AVM.frameGet s.frame desc.sIdx).toNat < (AVM.frameGet s.frame desc.sLim).toNat →
      (AVM.frameGet s.frame desc.sLim).toNat -
        (AVM.frameGet s.frame desc.sIdx).toNat = 4 * (q + 1) →
      match limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim) (4 * (q + 1))
          (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with
      | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
      | some (c', m') =>
        ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
          s'.pc = fn.entry.toNat + desc.exitOff ∧
          s'.mem = m' ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
          FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[])
            (AVM.frameSet (AVM.frameSet s.frame desc.sIdx (AVM.frameGet s.frame desc.sLim))
              desc.sCarry c') s'.frame := by
  have ⟨hcNe, hcILt, hcCLt, hcExSz, hcAlEq, hcBlEq, hcIter4⟩ := hc
  have hadd4 : ∀ (i lim : UInt64), i.toNat + 4 ≤ lim.toNat → (i + 4).toNat = i.toNat + 4 :=
    fun i lim h4 => by
      rw [UInt64.toNat_add, show (4 : UInt64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h4 lim.toNat_lt)]
  intro q; induction q with
  | zero =>
    intro s hpc hlen hlt hdiff
    have hEq4 : (AVM.frameGet s.frame desc.sIdx).toNat + 4 =
        (AVM.frameGet s.frame desc.sLim).toNat :=
      nat_add_eq_of_sub (Nat.le_of_lt hlt) hdiff
    have h4 : (AVM.frameGet s.frame desc.sIdx).toNat + 4 ≤
        (AVM.frameGet s.frame desc.sLim).toNat := Nat.le_of_eq hEq4
    have h1 := hcIter4 s hpc hlen h4; rw [show 4 * (0 + 1) = 4 from rfl]
    rcases hloop : limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim) 4
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with _ | ⟨c4, m4⟩
    · rw [hloop] at h1; exact h1
    rw [hloop] at h1
    obtain ⟨s1, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1, hIdx1, hCarry1, _, _, _, _, hLive1⟩ := h1
    have hEqN := (hadd4 _ _ h4).trans hEq4
    have heqLim : AVM.frameGet s.frame desc.sIdx + 4 = AVM.frameGet s.frame desc.sLim :=
      UInt64.toNat.inj hEqN
    have hnot : ¬ (AVM.frameGet s.frame desc.sIdx + 4 < AVM.frameGet s.frame desc.sLim) :=
      fun h => Nat.lt_irrefl _ (hEqN ▸ UInt64.lt_iff_toNat_lt.mp h)
    rw [ite_eq_right hnot] at hpc1
    exact ⟨18, s1, by decide, hrun1, hpc1, hmem1, hstk1, hrc1,
      la_frameAgree_base hlen hlen1 hcExSz hcNe hcILt hcCLt (hIdx1.trans heqLim) hCarry1 hLive1⟩
  | succ q' ih =>
    intro s hpc hlen hlt hdiff
    have h4 : (AVM.frameGet s.frame desc.sIdx).toNat + 4 ≤
        (AVM.frameGet s.frame desc.sLim).toNat :=
      nat_add_le_of_sub (Nat.le_of_lt hlt) hdiff (Nat.le_mul_of_pos_right 4 (Nat.succ_pos _))
    have hinc4 := hadd4 _ _ h4
    have hdiff1 : (AVM.frameGet s.frame desc.sLim).toNat -
        (AVM.frameGet s.frame desc.sIdx + 4).toNat = 4 * (q' + 1) := by
      rw [hinc4, Nat.sub_add_eq, hdiff, Nat.mul_succ, Nat.add_sub_cancel]
    rw [show 4 * (q' + 1 + 1) = 4 + 4 * (q' + 1) by rw [Nat.mul_succ, Nat.add_comm],
      u4_loop_mem64_split4 (n := 4 * (q' + 1)) h4]
    have h1 := hcIter4 s hpc hlen h4
    rcases hloop1 : limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim) 4
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with _ | ⟨c4, m4⟩
    · rw [hloop1] at h1; exact h1
    rw [hloop1] at h1; dsimp only
    obtain ⟨s1, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
      hIdx1, hCarry1, hLim1, hA1, hB1, hO1, hLive1⟩ := h1
    have hlt4N : (AVM.frameGet s.frame desc.sIdx + 4).toNat <
        (AVM.frameGet s.frame desc.sLim).toNat :=
      Nat.lt_of_sub_pos (hdiff1.symm ▸ Nat.mul_pos (by decide) (Nat.succ_pos _))
    have hlt4 : AVM.frameGet s.frame desc.sIdx + 4 < AVM.frameGet s.frame desc.sLim :=
      UInt64.lt_iff_toNat_lt.mpr hlt4N
    rw [ite_eq_left hlt4] at hpc1
    have hAl1 : ∀ sl, desc.sAlen? = some sl →
        AVM.frameGet s1.frame sl = AVM.frameGet s.frame sl :=
      fun sl hsl => by rw [hcAlEq] at hsl; injection hsl with e; subst e; exact hLim1
    have hBl1 : ∀ sl, desc.sBlen? = some sl →
        AVM.frameGet s1.frame sl = AVM.frameGet s.frame sl :=
      fun sl hsl => by rw [hcBlEq] at hsl; cases hsl
    have hcongr := limbAddLoopMem64_frame_congr (lim := AVM.frameGet s.frame desc.sLim)
      hA1 hAl1 hB1 hBl1 hO1 (4 * (q' + 1)) (AVM.frameGet s.frame desc.sIdx + 4) c4 m4
    rw [← hcongr, ← hLim1, ← hIdx1, ← hCarry1, ← hmem1]
    have hih := ih s1 hpc1 hlen1 (by rw [hIdx1, hLim1]; exact hlt4N)
      (by rw [hLim1, hIdx1]; exact hdiff1)
    rcases hloop2 : limbAddLoopMem64 desc s1.frame (AVM.frameGet s1.frame desc.sLim) (4 * (q' + 1))
        (AVM.frameGet s1.frame desc.sIdx) (AVM.frameGet s1.frame desc.sCarry) s1.mem with
      _ | ⟨c', m'⟩
    · rw [hloop2] at hih; obtain ⟨k2, hk2⟩ := hih
      exact ⟨18 + k2, la_trap_compose hrun1 hk2⟩
    rw [hloop2] at hih
    obtain ⟨k2, s', _, hrun2, hpc2, hmem2, hstk2, hrc2, hag2⟩ := hih
    exact ⟨18 + k2, s', Nat.add_pos_left (by decide) _, la_run_compose hrun1 hrun2,
      hpc2, hmem2, hstk2.trans hstk1, hrc2.trans hrc1,
      la_frameAgree_step hlen hlen1 hcExSz hcNe hcILt hcCLt hLive1 hag2 rfl⟩

private theorem limbAddU4_contract_sound {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : LimbAddDesc} {s : AVM.State}
    (hc : LimbAddU4IterContract P fn liveIn desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (halign : limbAddUnroll4AlignOk desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim) = true) :
    (execLimbAddAVM desc fn.entry.toNat s = none →
      ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execLimbAddAVM desc fn.entry.toNat s = some sExec →
      ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame) := by
  rw [hc.2.2.2.2.1, hc.2.2.2.2.2.1] at halign
  unfold limbAddUnroll4AlignOk at halign
  dsimp only [Option.isSome_some, Option.isSome_none, Bool.and_true, Bool.not_false,
    Bool.not_true, Bool.false_or] at halign
  refine ba2 halign fun hltB handB => ?_
  have hlt : AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim :=
    of_decide_eq_true hltB
  have hand := beq_iff_eq.mp handB
  have hltN : (AVM.frameGet s.frame desc.sIdx).toNat <
      (AVM.frameGet s.frame desc.sLim).toNat := hlt
  have hcnt64 := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt)
  have hmod4 : ((AVM.frameGet s.frame desc.sLim).toNat -
      (AVM.frameGet s.frame desc.sIdx).toNat) % 4 = 0 := by
    have h0 := congrArg UInt64.toNat hand
    rw [UInt64.toNat_and, hcnt64] at h0
    change ((AVM.frameGet s.frame desc.sLim).toNat -
      (AVM.frameGet s.frame desc.sIdx).toNat) &&& (2 ^ 2 - 1) = 0 at h0
    rwa [Nat.and_two_pow_sub_one_eq_mod] at h0
  let dN := (AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx).toNat
  have hdPos : 0 < dN := Nat.sub_pos_of_lt hltN
  have hqPos : 0 < dN / 4 :=
    Nat.div_pos (Nat.le_of_dvd hdPos (Nat.dvd_of_mod_eq_zero hmod4)) (by decide)
  let q := dN / 4 - 1
  have hdiff4 : dN = 4 * (q + 1) := by
    rw [Nat.sub_add_cancel hqPos, ← Nat.add_zero (4 * (dN / 4)), ← hmod4, Nat.div_add_mod]
  have hi1Nat := u64_add1_toNat hlt
  have hremEq : (AVM.frameGet s.frame desc.sLim).toNat -
      (AVM.frameGet s.frame desc.sIdx + 1).toNat = 4 * q + 3 := by
    rw [hi1Nat, Nat.sub_add_eq]; change dN - 1 = 4 * q + 3
    rw [hdiff4, Nat.mul_succ]; rfl
  have hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim :=
    UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_sub_pos (hremEq.symm ▸ Nat.succ_pos _))
  have hblk := u4_blocks_equiv hc q s hpc hlen hltN hdiff4
  have hloopEq : limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim) (4 * (q + 1))
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem =
      match stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
          (AVM.frameGet s.frame desc.sCarry) s.mem with
      | none => none
      | some (c1, m1) =>
        limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim)
          ((AVM.frameGet s.frame desc.sLim).toNat -
            (AVM.frameGet s.frame desc.sIdx + 1).toNat)
          (AVM.frameGet s.frame desc.sIdx + 1) c1 m1 := by
    rw [hremEq, show 4 * (q + 1) = (4 * q + 3) + 1 from Nat.mul_succ 4 q]
    unfold limbAddLoopMem64; rw [ite_eq_left hlt]
    cases stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
        (AVM.frameGet s.frame desc.sCarry) s.mem with
    | none => rfl
    | some p => rfl
  rw [hloopEq] at hblk
  unfold execLimbAddAVM; dsimp only
  cases hst : stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sCarry) s.mem with
  | none => rw [hst] at hblk; exact ⟨fun _ => hblk, fun _ h => by cases h⟩
  | some p1 =>
    obtain ⟨c1, m1⟩ := p1; rw [hst] at hblk; dsimp only at hblk ⊢; rw [ite_eq_left hlt1]
    cases hloop : limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim)
        ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx + 1).toNat)
        (AVM.frameGet s.frame desc.sIdx + 1) c1 m1 with
    | none => rw [hloop] at hblk; exact ⟨fun _ => hblk, fun _ h => by cases h⟩
    | some p2 =>
      obtain ⟨c', m'⟩ := p2; rw [hloop] at hblk; dsimp only
      refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
      injection hsEq with hsEq; subst hsEq; exact hblk

/-- End-to-end bytecode soundness for `checkLimbAddAt`: exact multi-iteration equivalence
between `AVM.run P` from `fn.entry + desc.headerOff` and `execLimbAddAVM` (`<= std3`). -/
public theorem checkLimbAddAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc} {s : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkLimbAddAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (halign : limbAddUnroll4AlignOk desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim) = true := by decide) :
    (execLimbAddAVM desc fn.entry.toNat s = none →
      ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execLimbAddAVM desc fn.entry.toNat s = some sExec →
      ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame) := by
  have hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]? :=
    hslice ▸ prog_code_eq_extractSlice hwf hfn
  unfold checkLimbAddAt at hchk
  cases h1 : checkLimbAddCondAt fn slice liveIn st with
  | some d =>
    rw [h1] at hchk; injection hchk with e; subst e
    exact limbAdd_contract_sound (checkLimbAddCondAt_contract hcode h1) hpc hlen
  | none =>
    rw [h1] at hchk
    cases h2 : checkLimbAddUncondAt fn slice liveIn st with
    | some d =>
      rw [h2] at hchk; injection hchk with e; subst e
      exact limbAdd_contract_sound (checkLimbAddUncondAt_contract hcode h2) hpc hlen
    | none =>
      rw [h2] at hchk
      exact limbAddU4_contract_sound (checkLimbAddUnroll4At_contract hcode hchk) hpc hlen halign

/-- End-to-end concrete `ByteArray` refinement combining `checkLimbAddAt_sound` and
`execLimbAddFrame_refines_AVM` (`<= std3`). -/
public theorem limbAdd_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc}
    {s sExec : AVM.State} {mem : ByteArray}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkLimbAddAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (href : MemRefines mem s.mem)
    (hexec : execLimbAddAVM desc fn.entry.toNat s = some sExec)
    (hbds : checkLimbAddBounds desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
      (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
      (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
      (AVM.frameGet s.frame desc.sObase) mem = true) :
    ∃ k s' mem', 0 < k ∧
      (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
      execLimbAddFrame desc s.frame mem = some (sExec.frame, mem') ∧
      s'.pc = fn.entry.toNat + desc.exitOff ∧
      s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
      mem'.size = mem.size ∧ MemRefines mem' s'.mem ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame := by
  have halign := limbAddSrc1ModeOkU64_to_align (checkLimbAddBounds_elim hbds).2.1
  obtain ⟨k, s', hkPos, hrun, hpc', hmem', hstk', hrc', hag⟩ :=
    (checkLimbAddAt_sound hwf hfn hslice hchk hpc hlen halign).2 sExec hexec
  obtain ⟨mem', hfr, hsz, href'⟩ := execLimbAddFrame_refines_AVM href hexec hbds
  have hpcStk : sExec.pc = fn.entry.toNat + desc.exitOff ∧
      sExec.stk = s.stk ∧ sExec.retCount = s.retCount := by
    unfold execLimbAddAVM at hexec; dsimp only at hexec
    cases hst : stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
        (AVM.frameGet s.frame desc.sCarry) s.mem with
    | none => rw [hst] at hexec; cases hexec
    | some p1 =>
      obtain ⟨c1, m1⟩ := p1; rw [hst] at hexec; dsimp only at hexec
      by_cases hlt : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
      · rw [ite_eq_left hlt] at hexec
        cases hloop : limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim)
            ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx + 1).toNat)
            (AVM.frameGet s.frame desc.sIdx + 1) c1 m1 with
        | none => rw [hloop] at hexec; cases hexec
        | some p2 => rw [hloop] at hexec; injection hexec with e; subst e; exact ⟨rfl, rfl, rfl⟩
      · rw [ite_eq_right hlt] at hexec
        injection hexec with e; subst e; exact ⟨rfl, rfl, rfl⟩
  exact ⟨k, s', mem', hkPos, hrun, hfr, hpc'.trans hpcStk.1,
    hstk'.trans hpcStk.2.1, hrc'.trans hpcStk.2.2, hsz, hmem'.symm ▸ href', hag⟩

end LeanQbe.T.FastInterp
