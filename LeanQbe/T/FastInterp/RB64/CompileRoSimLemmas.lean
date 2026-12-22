/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.CompileRoWfLemmas
public import LeanQbe.T.FastInterp.RB64.CompileLemmasRel
public import LeanQbe.T.FastInterp.RB64.EmitLemmas
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.FastInterp.RB64.SemLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas
import LeanQbe.T.FastInterp.CompileSoundCommon
import LeanQbe.T.FastInterp.EnvRelLemmas
import LeanQbe.T.FastInterp.WordDescrLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas

/-!
# Unified `wpRoInd` → `RB64.Sem` Simulation Engine (`RB64.CompileRoSimLemmas`)

Proves the unified simulation engine (`<= std3`, A7-clean: zero `FastInterp.Instr`/`CallBank`
imports) from `LeanQbe.T.wpRoInd` to `RB64.Sem` for `QbeToRB64.compileModuleRo`, supporting
simultaneously:
* `.roAddr sym k` via `RB64.Instr.roAddr` (`P.roBase + off`),
* `.fnAddr sym k` via existing `RB64.Instr.movi` (`fnHandle idx`),
* `.callInd fn bs args k` via `RB64.Instr.bcalli`,
* `.call` / `.callTable`,
* `.stackalloc size align ts body k` via `RB64.Instr.stackAddr` + per-function 16B-aligned static
  slabs (`fnStackBytes`, `spInit`), proving `P1-12` `(bs.At p).inter ro.mem = ∅`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.RB64

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## 1. Stack-Pointer Arithmetic & `FrameMemInvRo` Separation-Logic Helpers -/

private theorem nat_le_add_r {a b c : Nat} (h : a ≤ b) : a ≤ b + c :=
  Nat.le_trans h (Nat.le_add_right b c)

private theorem nat_add_le_l {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h

private theorem nat_add_le_r {a b c : Nat} (h : a + b ≤ c) : b ≤ c :=
  Nat.le_trans (Nat.le_add_left b a) h

private theorem nat_add_lt_l {a b c : Nat} (h : a + b < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) h

private theorem nat_add_lt_r {a b c : Nat} (h : a + b < c) : b < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_left b a) h

private theorem nat_add_assoc_le {a b c d : Nat} (h : a + (b + c) ≤ d) : a + b + c ≤ d :=
  Nat.add_assoc a b c ▸ h

private theorem nat_add_assoc_le_l {a b c d : Nat} (h : a + (b + c) ≤ d) : a + b ≤ d :=
  nat_add_le_l (Nat.add_assoc a b c ▸ h)

private theorem nat_add_assoc_lt_l {a b c d : Nat} (h : a + (b + c) ≤ d) (hc : 0 < c) :
    a + b < d :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hc) (Nat.add_assoc a b c ▸ h)

private theorem nat_add_sub_cancel_mid {a b c : Nat} (h : a ≤ b) : c + a + (b - a) = c + b := by
  rw [Nat.add_assoc, Nat.add_sub_cancel' h]

private theorem nat_sub_eq_add_sub {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    c - a = (b - a) + (c - b) :=
  (Nat.eq_sub_of_add_eq (by
    rw [Nat.add_assoc, Nat.add_comm (c - b), ← Nat.add_assoc,
      Nat.sub_add_cancel h1, Nat.add_sub_cancel' h2])).symm

private theorem nat_sub_add_eq_sub_sub {a b c : Nat} (h1 : b ≤ c) (h2 : c ≤ a) :
    b + (a - c) = a - (c - b) :=
  Nat.eq_sub_of_add_eq (by
    rw [Nat.add_assoc, Nat.add_comm (a - c), ← Nat.add_assoc,
      Nat.add_sub_cancel' h1, Nat.add_sub_cancel' h2])

private theorem nat_sub_sub_eq {a b c d : Nat} (h1 : d + b ≤ a) (h2 : b + c = a - d) :
    a - b - c = d := by
  rw [Nat.sub_sub, h2, Nat.sub_sub_self (nat_add_le_l h1)]

private theorem nat_sub_mod16 {a b : Nat} (ha : a % 16 = 0) (hb : b % 16 = 0) :
    (a - b) % 16 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb))

private theorem nat_eq_of_lt_succ_not_lt {j n : Nat} (h1 : j < n + 1) (h2 : ¬ j < n) : j = n :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)

/-- Exact `Nat` sum of caller stack slab sizes along saved return PCs `stkPcs`. -/
@[expose] public def sumStackBytesNat (fns : Array RB64.FnInfo) (fnStackBytes : Array UInt32) :
    List Nat → Nat
  | [] => 0
  | retPc :: rest =>
    (pcStackBytes fns fnStackBytes retPc).toNat + sumStackBytesNat fns fnStackBytes rest

private theorem sumStackBytes_eq_ofNat_rb64 (fns : Array RB64.FnInfo)
    (fnStackBytes : Array UInt32) :
    ∀ (pcs : List Nat),
      sumStackBytesNat fns fnStackBytes pcs < 2 ^ 64 →
      sumStackBytes fns fnStackBytes pcs = UInt64.ofNat (sumStackBytesNat fns fnStackBytes pcs)
  | [], _ => rfl
  | pc :: rest, hlt => by
    change (pcStackBytes fns fnStackBytes pc).toUInt64 + sumStackBytes fns fnStackBytes rest = _
    have hltRest : sumStackBytesNat fns fnStackBytes rest < 2 ^ 64 := nat_add_lt_r hlt
    rw [sumStackBytes_eq_ofNat_rb64 fns fnStackBytes rest hltRest]
    apply UInt64.toNat.inj
    have h1 : (pcStackBytes fns fnStackBytes pc).toUInt64.toNat =
        (pcStackBytes fns fnStackBytes pc).toNat := UInt32.toNat_toUInt64 _
    have h2 : (UInt64.ofNat (sumStackBytesNat fns fnStackBytes rest)).toNat =
        sumStackBytesNat fns fnStackBytes rest := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hltRest]
    have hlt' : (pcStackBytes fns fnStackBytes pc).toNat +
        sumStackBytesNat fns fnStackBytes rest < 2 ^ 64 := hlt
    rw [UInt64.toNat_add, h1, h2, Nat.mod_eq_of_lt hlt',
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]; rfl

private theorem evalSp_at_fn_rb64 {R : RB64.Prog} {idx : Nat} {info : RB64.FnInfo} {slab : Nat}
    {pc : Nat} {stk : List AVM.SavedFrame}
    (hact : R.stackActive = true) (hfns : R.fns[idx]? = some info)
    (hslab : R.fnStackBytes[idx]? = some (UInt32.ofNat slab)) (hslab32 : slab < 2 ^ 32)
    (hlo : info.entry.toNat ≤ pc) (hhi : pc < info.entry.toNat + info.codeLen.toNat)
    (hfit : slab + sumStackBytesNat R.fns R.fnStackBytes (stk.map (·.pc)) ≤ R.spInit.toNat) :
    R.evalSp pc (stk.map (·.pc)) =
      UInt64.ofNat (R.spInit.toNat - slab -
        sumStackBytesNat R.fns R.fnStackBytes (stk.map (·.pc))) ∧
    pcStackBytes R.fns R.fnStackBytes pc = UInt32.ofNat slab := by
  have hidx : idx < R.fns.size := (Array.getElem?_eq_some_iff.mp hfns).1
  have hfnEq : R.fns[idx]'hidx = info := (Array.getElem?_eq_some_iff.mp hfns).2
  have hpcSb := pcStackBytes_eq_of_stackLayoutOk_rb64 hact hidx
    (hfnEq.symm ▸ hlo) (hfnEq.symm ▸ hhi)
  have hgd : R.fnStackBytes.getD idx 0 = UInt32.ofNat slab := by
    rw [Array.getD_eq_getD_getElem?, hslab]; rfl
  rw [hgd] at hpcSb
  refine ⟨?_, hpcSb⟩
  have hsp64 : R.spInit.toNat < 2 ^ 64 := R.spInit.toBitVec.isLt
  have hsumLt : sumStackBytesNat R.fns R.fnStackBytes (stk.map (·.pc)) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (nat_add_le_r hfit) hsp64
  have hslabNat : (UInt32.ofNat slab).toUInt64.toNat = slab := by
    rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hslab32]
  unfold RB64.Prog.evalSp evalSpAt
  have hact' : stackLayoutOk R.fns R.fnStackBytes = true := hact
  simp only [hact', ↓reduceIte, hpcSb]
  rw [sumStackBytes_eq_ofNat_rb64 _ _ _ hsumLt]
  apply UInt64.toNat.inj
  have hle1 : (UInt32.ofNat slab).toUInt64 ≤ R.spInit := by
    rw [UInt64.le_iff_toNat_le, hslabNat]; exact nat_add_le_l hfit
  have hsub1 : (R.spInit - (UInt32.ofNat slab).toUInt64).toNat = R.spInit.toNat - slab := by
    rw [UInt64.toNat_sub_of_le _ _ hle1, hslabNat]
  have hle2 : UInt64.ofNat (sumStackBytesNat R.fns R.fnStackBytes (stk.map (·.pc))) ≤
      R.spInit - (UInt32.ofNat slab).toUInt64 := by
    rw [UInt64.le_iff_toNat_le, hsub1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hsumLt]
    exact Nat.le_sub_of_add_le' hfit
  have hsubLt : R.spInit.toNat - slab -
      sumStackBytesNat R.fns R.fnStackBytes (stk.map (·.pc)) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) hsp64
  rw [UInt64.toNat_sub_of_le _ _ hle2, hsub1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hsumLt,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hsubLt]

private theorem aligned_frameBase_add_ro {frameBase relOff align : Nat}
    (hfb : frameBase % 16 = 0) (hdvd : align ∣ 16) (hrel : align ∣ relOff)
    (hlt : frameBase + relOff < 2 ^ 64) :
    aligned (BitVec.ofNat 64 (frameBase + relOff)) align := by
  unfold aligned
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdFb : align ∣ frameBase := Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hfb)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hdFb hrel)

private theorem envRel_nil_ro (frame : List UInt64) : EnvRel [] frame :=
  envRel_of_agree (envRel_initFrame (ts := []) () (numSlots := 0) (Nat.le_refl 0) (by decide))
    (by simp [AVM.initFrame]) (fun _ hk => by cases hk)

private theorem envRel_of_append_right_ro :
    ∀ (vs_tgt pre : List ((t : Ty) × Val t)) {frame : List UInt64},
      (pre ++ vs_tgt).length ≤ 65536 →
      EnvRel (pre ++ vs_tgt) frame →
      EnvRel vs_tgt frame
  | [], _, _, _, _ => envRel_nil_ro _
  | ⟨t, v⟩ :: rest, pre, frame, h65, h => by
    have hsplit : pre ++ ⟨t, v⟩ :: rest = (pre ++ [⟨t, v⟩]) ++ rest := by simp
    have hrest : EnvRel rest frame :=
      envRel_of_append_right_ro rest (pre ++ [⟨t, v⟩]) (hsplit ▸ h65) (hsplit ▸ h)
    have hlen := h.len_le
    rw [List.length_append, List.length_cons] at hlen h65
    have hrLtF : rest.length < frame.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (nat_add_le_r hlen)
    have hrLt65 : rest.length < 65536 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (nat_add_le_r h65)
    have hcons := envRel_cons hrest hrLtF hrLt65 t v
    have hgetMid : (pre ++ ⟨t, v⟩ :: rest)[pre.length]? = some ⟨t, v⟩ := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hslotMid := h.slot_eq pre.length (by simp) t v hgetMid
    have hidxEq : pre.length + (rest.length + 1) - 1 - pre.length = rest.length := by
      rw [← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_comm, Nat.add_sub_cancel]
    rw [List.length_append, List.length_cons, hidxEq] at hslotMid
    refine envRel_of_agree hcons (by rw [frameSet_length]; exact Nat.le_refl _) fun k hk => ?_
    dsimp only [AVM.frameSet]
    rw [u16_toNat_ofNat_lt hrLt65]
    by_cases hkr : k = rest.length
    · subst hkr; rw [List.getElem?_set_self hrLtF]; exact hslotMid
    · rw [List.getElem?_set_ne (Ne.symm hkr)]

private theorem region_split_at_ro (base n1 n2 : Nat) (h : base + n1 + n2 ≤ 2 ^ 64) :
    region (BitVec.ofNat 64 base) (n1 + n2) =
      (region (BitVec.ofNat 64 base) n1 ⋆ region (BitVec.ofNat 64 (base + n1)) n2) := by
  rw [region_split (nat_add_le_r (Nat.add_assoc base n1 n2 ▸ h))]
  have hbv : BitVec.ofNat 64 base + BitVec.ofNat 64 n1 = BitVec.ofNat 64 (base + n1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
  rw [hbv]

/-- Unified separation-logic frame memory invariant combining immutable `.rodata`/`.data.rel.ro`
`roMem`, mutable heap `m_cur`, remaining callee stack arena `[spLo, frameBase)`, unallocated local
slab `[frameBase + spCur, frameBase + slab)`, and outer caller frame `R_frame`. -/
private def FrameMemInvRo (roMem : Mem 64) (spLo frameBase slab spCur : Nat)
    (R_frame : Mem 64 → Prop) (m_cur m_full : Mem 64) : Prop :=
  (Eq roMem ⋆ Eq m_cur ⋆ region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆
    region (BitVec.ofNat 64 (frameBase + spCur)) (slab - spCur) ⋆ R_frame) m_full

private theorem frameMemInvRo_loadVal {roMem : Mem 64} {spLo frameBase slab spCur : Nat}
    {R_frame : Mem 64 → Prop} {m_cur m_full : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (hinv : FrameMemInvRo roMem spLo frameBase slab spCur R_frame m_cur m_full)
    (hload : loadVal (roLoadMem roMem m_cur) t a = some v) :
    loadVal m_full t a = some v := by
  unfold FrameMemInvRo at hinv
  have hsep : ((Eq roMem ⋆ Eq m_cur) ⋆ (region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆
      region (BitVec.ofNat 64 (frameBase + spCur)) (slab - spCur) ⋆ R_frame)) m_full :=
    sep_cast hinv (by ac_rfl)
  rcases sep_iff.mp hsep with ⟨m_rm, m_rest, hu1, hdj1, hmrm, _⟩
  rcases sep_iff.mp hmrm with ⟨m_ro, m_c, hu2, _, rfl, rfl⟩
  have hrmEq : roLoadMem roMem m_cur = m_rm := hu2
  rw [hrmEq] at hload
  have hfull : (Eq m_rm ⋆ fun _ => True) m_full :=
    sep_iff.mpr ⟨m_rm, m_rest, hu1, hdj1, rfl, trivial⟩
  exact loadVal_frame hfull hload

private theorem frameMemInvRo_store {roMem : Mem 64} {spLo frameBase slab spCur : Nat}
    {R_frame : Mem 64 → Prop} {m_cur m_full : Mem 64} {t : Ty} {a : BitVec 64} (v : Val t)
    (hinv : FrameMemInvRo roMem spLo frameBase slab spCur R_frame m_cur m_full)
    (hok : storeOk m_cur t a) :
    (∃ li, m_full.loadInt a t.bytes = some li) ∧
      FrameMemInvRo roMem spLo frameBase slab spCur R_frame
        (storeMem m_cur t a v) (storeMem m_full t a v) := by
  unfold FrameMemInvRo at hinv ⊢
  let Rest := Eq roMem ⋆ region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆
    region (BitVec.ofNat 64 (frameBase + spCur)) (slab - spCur) ⋆ R_frame
  have hsep : (Eq m_cur ⋆ Rest) m_full := sep_cast hinv (by dsimp only [Rest]; ac_rfl)
  exact ⟨storeOk_frame hsep hok,
    sep_cast (storeMem_frame hsep hok v) (by dsimp only [Rest]; ac_rfl)⟩

private theorem frameMemInvRo_stackalloc {roMem : Mem 64}
    {spLo frameBase slab spCur size align : Nat}
    {R_frame : Mem 64 → Prop} {m_cur m_s : Mem 64}
    (hfbHi : frameBase + slab < 2 ^ 64)
    (hfb16 : frameBase % 16 = 0)
    (hok : StackAllocOk size align)
    (hnextLe : stackAlignUp spCur align + size ≤ slab)
    (hmem : FrameMemInvRo roMem spLo frameBase slab spCur R_frame m_cur m_s) :
    let relOff := stackAlignUp spCur align
    let spNext := relOff + size
    let p : BitVec 64 := BitVec.ofNat 64 (frameBase + relOff)
    let R_pad : Mem 64 → Prop := region (BitVec.ofNat 64 (frameBase + spCur)) (relOff - spCur)
    ∃ (bs : List UInt8) (m_all : Mem 64),
      aligned p align ∧
      bs.length = size ∧
      (bs.At p).inter roMem = ∅ ∧
      (Eq m_cur ⋆ bytes p bs) m_all ∧
      FrameMemInvRo roMem spLo frameBase slab spNext (R_pad ⋆ R_frame) m_all m_s ∧
      (∀ m_out m' m_s',
        (Eq m' ⋆ region p size) m_out →
        FrameMemInvRo roMem spLo frameBase slab spNext (R_pad ⋆ R_frame) m_out m_s' →
        FrameMemInvRo roMem spLo frameBase slab spCur R_frame m' m_s') := by
  dsimp only
  let relOff := stackAlignUp spCur align
  let spNext := relOff + size
  let p : BitVec 64 := BitVec.ofNat 64 (frameBase + relOff)
  let R_pad : Mem 64 → Prop := region (BitVec.ofNat 64 (frameBase + spCur)) (relOff - spCur)
  let R_tail : Mem 64 → Prop := region (BitVec.ofNat 64 (frameBase + spNext)) (slab - spNext)
  have hrelGe : spCur ≤ relOff := stackAlignUp_ge spCur align hok.1
  have hrelLe : relOff ≤ slab := nat_add_le_l hnextLe
  have hrelDvd : align ∣ relOff := stackAlignUp_dvd spCur align
  have hfbSlabLe : frameBase + slab ≤ 2 ^ 64 := Nat.le_of_lt hfbHi
  have hpAlign : aligned p align :=
    aligned_frameBase_add_ro hfb16 hok.2.1 hrelDvd
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hrelLe frameBase) hfbHi)
  have hregSplit : region (BitVec.ofNat 64 (frameBase + spCur)) (slab - spCur) =
      (R_pad ⋆ region p size ⋆ R_tail) := by
    have hspCurLe : spCur ≤ slab := Nat.le_trans hrelGe hrelLe
    have h2 : slab - relOff = size + (slab - spNext) := by
      have h := nat_sub_eq_add_sub (Nat.le_add_right relOff size) hnextLe
      rwa [Nat.add_sub_cancel_left] at h
    have h1 : slab - spCur = (relOff - spCur) + (size + (slab - spNext)) := by
      rw [← h2]; exact nat_sub_eq_add_sub hrelGe hrelLe
    have hb1 : frameBase + spCur + (relOff - spCur) + (size + (slab - spNext)) ≤ 2 ^ 64 := by
      rw [Nat.add_assoc, ← h1, nat_add_sub_cancel_mid hspCurLe]; exact hfbSlabLe
    have hb2 : frameBase + relOff + size + (slab - spNext) ≤ 2 ^ 64 := by
      rw [Nat.add_assoc frameBase relOff size, nat_add_sub_cancel_mid hnextLe]; exact hfbSlabLe
    rw [h1, region_split_at_ro (frameBase + spCur) (relOff - spCur) (size + (slab - spNext)) hb1,
      nat_add_sub_cancel_mid hrelGe,
      region_split_at_ro (frameBase + relOff) size (slab - spNext) hb2,
      Nat.add_assoc frameBase relOff size]
    dsimp only [R_pad, p, R_tail, spNext]; ac_rfl
  have hmemFocus : (region p size ⋆ (Eq roMem ⋆ Eq m_cur ⋆
      region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆ (R_pad ⋆ R_frame) ⋆ R_tail)) m_s := by
    unfold FrameMemInvRo at hmem
    rw [hregSplit] at hmem
    exact sep_cast hmem (by ac_rfl)
  obtain ⟨bs, hbsLen, hmemBytes⟩ := region_sep_elim hmemFocus
  have hdisjRo : (bs.At p).inter roMem = ∅ := by
    have hfocusRo : (Eq (bs.At p : Mem 64) ⋆ (Eq roMem ⋆ (Eq m_cur ⋆
        region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆ (R_pad ⋆ R_frame) ⋆ R_tail))) m_s :=
      sep_cast hmemBytes (by ac_rfl)
    rcases sep_iff.mp hfocusRo with ⟨_, m_r1, _, hdj1, rfl, hm1⟩
    rcases sep_iff.mp hm1 with ⟨_, m_r2, hu2, _, rfl, _⟩
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]
    intro k hk
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    have h0 := ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj1 k
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
    have hmr1 : k ∈ m_r1 := by
      rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hk.2
    exact h0 ⟨hk.1, hmr1⟩
  have hmemGroup : ((Eq m_cur ⋆ bytes p bs) ⋆
      (Eq roMem ⋆ region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆ R_tail ⋆
        (R_pad ⋆ R_frame))) m_s := by
    change ((Eq m_cur ⋆ Eq (bs.At p : Mem 64)) ⋆
      (Eq roMem ⋆ region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆ R_tail ⋆
        (R_pad ⋆ R_frame))) m_s
    change (Eq (bs.At p : Mem 64) ⋆ (Eq roMem ⋆ Eq m_cur ⋆
      region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆ (R_pad ⋆ R_frame) ⋆ R_tail))
      m_s at hmemBytes
    exact sep_cast hmemBytes (by ac_rfl)
  rcases sep_iff.mp hmemGroup with ⟨m_all, m_rest, huAll, hdjAll, hmAllSep, hmRest⟩
  have hmemBody : FrameMemInvRo roMem spLo frameBase slab spNext (R_pad ⋆ R_frame) m_all m_s := by
    unfold FrameMemInvRo
    exact sep_cast (sep_iff.mpr ⟨m_all, m_rest, huAll, hdjAll, rfl, hmRest⟩)
      (by dsimp only [R_tail]; ac_rfl)
  refine ⟨bs, m_all, hpAlign, hbsLen, hdisjRo, hmAllSep, hmemBody, ?_⟩
  intro m_out m' m_s' hmOut hinvOut
  unfold FrameMemInvRo at hinvOut ⊢
  have hinv' : (Eq m_out ⋆ (Eq roMem ⋆ region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆
      R_tail ⋆ (R_pad ⋆ R_frame))) m_s' :=
    sep_cast hinvOut (by dsimp only [R_tail, R_pad, spNext, relOff]; ac_rfl)
  have hmOut' : (Eq m' ⋆ region p size) m_out := hmOut
  have hsub := sep_eq_subst hmOut' hinv'
  rw [hregSplit]
  exact sep_cast hsub (by ac_rfl)

/-! ## 2. Layout Agreement, Direct/Indirect Callee Invariants, & Label Relation -/

/-- Exact agreement between `ro : RoState` and compiled `(roTable, roBase, M.fns)` handles. -/
public structure RoLayoutAgree (M : Module) (ro : RoState) (roTable : List RoEntry)
    (roBase : UInt64) : Prop where
  roAddr_agree : ∀ sym p, ro.addr sym = some p →
    ∃ off, lookupRoOff roTable sym = some off ∧ off < 2 ^ 32 ∧
      roBase + (UInt32.ofNat off).toUInt64 = encVal (t := i64) p
  codeAddr_agree : ∀ sym p, ro.codeAddr sym = some p →
    ∃ idx, idx < M.fns.length ∧
      lookupFnNameIdx (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) sym = some idx ∧
      fnHandle (UInt32.ofNat idx) = encVal (t := i64) p

private theorem u64_add_u32_eq_encVal_bv64 {roBase : UInt64} {off : Nat}
    (hoff32 : off < 2 ^ 32) (h64 : roBase.toNat + off < 2 ^ 64) :
    roBase + (UInt32.ofNat off).toUInt64 =
      encVal (t := i64) (BitVec.ofNat 64 (roBase.toNat + off)) := by
  dsimp only [encVal]
  apply UInt64.toNat.inj
  rw [UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hoff32,
    Nat.mod_eq_of_lt h64, UInt64.toNat_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64,
    Nat.mod_eq_of_lt h64]

public theorem encVal_i64_toBitVec (u : UInt64) : encVal (t := i64) u.toBitVec = u := by
  dsimp only [encVal]
  apply UInt64.toNat.inj
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt u.toBitVec.isLt, UInt64.toNat_toBitVec]

private theorem mem_fst_of_mem_zipIdx.{u} {α : Type u} :
    ∀ {l : List α} {k : Nat} {x : α} {i : Nat}, (x, i) ∈ l.zipIdx k → x ∈ l
  | [], _, _, _, h => by simp at h
  | a :: _, _, _, _, h => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (mem_fst_of_mem_zipIdx hrest)

/-- `packRodataAt roBase.toBitVec (RoCodeMap.ofModule M).addrOfSym M.rodata = .ok ro` satisfies
`RoLayoutAgree` whenever `buildRoTable M.rodata = .ok (roTable, roSize)` and `roBase` is
suitably aligned (in particular whenever `roBase.toNat % 4096 = 0`). -/
public theorem roLayoutAgree_of_packRodataAt {M : Module} {roBase : UInt64}
    {roTable : List RoEntry} {roSize : Nat} {ro : RoState}
    (h32 : M.fns.length < 2 ^ 32) (hnd : (M.fns.map Fn.name).Nodup)
    (hbuild : buildRoTable M.rodata = .ok (roTable, roSize))
    (hdvd : ∀ d ∈ M.rodata, d.align ∣ roBase.toNat)
    (h64 : roBase.toNat + roSize < 2 ^ 64)
    (hpack : packRodataAt roBase.toBitVec (RoCodeMap.ofModule M).addrOfSym M.rodata = .ok ro) :
    RoLayoutAgree M ro roTable roBase := by
  obtain ⟨roAddr, hpackAddrs, hagree⟩ := buildRoTable_eq_packRodataAddrsAux hbuild hdvd h64
  have hroSpec := buildRoTable_spec hbuild
  unfold packRodataAt at hpack
  split at hpack; · cases hpack
  rw [UInt64.toNat_toBitVec, hpackAddrs] at hpack
  dsimp only at hpack
  cases hmem : packRodataMemAtAux roAddr (RoCodeMap.ofModule M).addrOfSym M.rodata with
  | error _ => rw [hmem] at hpack; cases hpack
  | ok mem =>
    rw [hmem] at hpack
    obtain rfl := Except.ok.inj hpack
    refine ⟨?_, ?_⟩
    · intro sym p hp
      dsimp only at hp
      rw [hagree sym] at hp
      cases hlu : lookupRoOff roTable sym with
      | none => rw [hlu] at hp; cases hp
      | some off =>
        rw [hlu] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
        have hoffSpec := hroSpec.2.2.2.1 sym off hlu
        exact ⟨off, rfl, hoffSpec.2,
          u64_add_u32_eq_encVal_bv64 hoffSpec.2
            (Nat.lt_of_le_of_lt (Nat.add_le_add_left hoffSpec.1 roBase.toNat) h64)⟩
    · intro sym p hp
      dsimp only [RoCodeMap.ofModule] at hp
      have hmemSym : sym ∈ M.fns.map Fn.name := by
        cases hfind : ((M.fns.zipIdx.map fun (fn, idx) =>
            (fn.name, ((0x8000000000000000 : UInt64) ||| (UInt64.ofNat idx <<< 3)).toBitVec)).find?
          (·.1 == sym)) with
        | none => rw [hfind] at hp; cases hp
        | some pair =>
          have hmemP := List.mem_of_find?_eq_some hfind
          have hpred := List.find?_some hfind
          have hEq : pair.1 = sym := beq_iff_eq.mp hpred
          rcases List.mem_map.mp hmemP with ⟨⟨fn, idx⟩, hzip, hpEq⟩
          have hfnMem : fn ∈ M.fns := mem_fst_of_mem_zipIdx hzip
          have hnm : fn.name = sym := by rw [← hEq, ← hpEq]
          exact List.mem_map.mpr ⟨fn, hfnMem, hnm⟩
      have hcont : (M.fns.map Fn.name).contains sym = true := by
        simp [List.contains_eq_mem, hmemSym]
      rcases lookupFnNameIdx_of_contains M sym hcont with ⟨idx, fn, hlt, hget, hnm, hlu⟩
      have hcm := roCodeMap_ofModule_addrOfSym h32 hnd hget
      rw [hnm] at hcm
      dsimp only [RoCodeMap.ofModule] at hcm
      rw [hcm] at hp; injection hp with hpEq; subst hpEq
      exact ⟨idx, hlt, hlu, (encVal_i64_toBitVec _).symm⟩

private theorem lookupFnIdx_name_eq (M : Module) {f : Sym} {as bs : List Ty} {idx : Nat} {fn : Fn}
    (hget : M.fns[idx]? = some fn)
    (hlu : lookupFnIdx (M.fns.mapIdx fun i g => (g.name, i, g.as, g.rs)) f as bs = some idx) :
    fn.name = f := by
  dsimp only [lookupFnIdx] at hlu
  rw [fnTable_eq] at hlu
  cases hf2 : (fnTableFrom 0 M.fns).find? (fun (nm, _, as', bs') =>
      nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
  | none => rw [hf2] at hlu; cases hlu
  | some ent =>
    rcases ent with ⟨nm, idx2, as2, bs2⟩
    rw [hf2] at hlu; injection hlu with h2; subst h2
    have hpred := List.find?_some hf2
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    have hft := find?_fnTableFrom f as bs 0 M.fns
    rw [hf2] at hft
    cases hf1 : M.fns.find? (fun fn =>
        fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) with
    | none => rw [hf1] at hft; exact False.elim hft
    | some fn1 =>
      rw [hf1] at hft
      rcases hft with ⟨hnm1, _, _, _, _, hget1⟩
      simp only [Nat.sub_zero] at hget1
      rw [hget] at hget1; injection hget1 with hfeq; subst hfeq
      exact hnm1.symm.trans hpred.1.1

private theorem lookupL_eq_some_iff_ro {ls_d : List ((ts : List Ty) × Cont ts)}
    {ts : List Ty} {j : Nat} {J : Cont ts} (h : lookupL ls_d ts j = some J) :
    ls_d[j]? = some ⟨ts, J⟩ := by
  dsimp only [lookupL] at h; rw [listGet?_eq_getElem?] at h
  cases hg : ls_d[j]? with
  | none => rw [hg] at h; cases h
  | some ent =>
    rcases ent with ⟨ts', J'⟩; rw [hg] at h; dsimp only [castListTy] at h
    cases hdec : listTyDecEq ts' ts with
    | isFalse _ => rw [hdec] at h; cases h
    | isTrue heq => rw [hdec] at h; cases heq; cases h; rfl

/-- Direct-call soundness invariant for `Γ_sub` under `compileModuleRo` up to `boundIdx`. -/
@[expose] public def DirectEnvSoundRo (R : RB64.Prog) (M : Module) (ro : RoState)
    (spLo : Nat) (spInit : UInt64) (Γ_sub : Env) (boundIdx : Nat) : Prop :=
  ∀ (f : Sym) (as bs : List Ty) (vargs : Tup Val as) (m_cur : Mem 64)
    (PostC : Post bs) (ExC : XPost),
    Γ_sub f as bs vargs m_cur PostC ExC →
    (∀ g cs xs m', ExC g cs xs m' → False) →
    ∃ (cIdx : Nat) (fn : Fn) (calleeInfo : RB64.FnInfo) (ha : fn.as = as) (_hb : fn.rs = bs),
      fn.name = f ∧
      cIdx < boundIdx ∧
      M.fns[cIdx]? = some fn ∧
      R.fns[cIdx]? = some calleeInfo ∧
      ∀ (callerBase : Nat) (R_caller : Mem 64 → Prop) (s_callee : AVM.State),
        spLo + prefixStackBytes R.fnStackBytes boundIdx ≤ callerBase →
        callerBase ≤ spInit.toNat →
        callerBase % 16 = 0 →
        sumStackBytesNat R.fns R.fnStackBytes (s_callee.stk.map (·.pc)) =
          spInit.toNat - callerBase →
        s_callee.pc = calleeInfo.entry.toNat →
        s_callee.frame = AVM.initFrame calleeInfo.numSlots.toNat (encTup (ha ▸ vargs)) →
        s_callee.retCount = calleeInfo.retCount.toNat →
        (Eq ro.mem ⋆ Eq m_cur ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller)
          s_callee.mem →
        ∃ (rets : Tup Val bs) (m_ret m_end : Mem 64),
          PostC rets m_ret ∧
          (Eq ro.mem ⋆ Eq m_ret ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller)
            m_end ∧
          RB64SimCont R s_callee rets m_end

/-- Indirect-call soundness invariant for `Ψ` under `compileModuleRo` up to `boundIdx`. -/
@[expose] public def IndEnvSoundRo (R : RB64.Prog) (M : Module) (ro : RoState)
    (spLo : Nat) (spInit : UInt64) (Ψ : CodeSpecEnv) (boundIdx : Nat) : Prop :=
  ∀ (fnPtr : BitVec 64) (as bs : List Ty) (vargs : Tup Val as) (m_cur : Mem 64)
    (PostC : Post bs) (ExC : XPost),
    Ψ fnPtr as bs vargs m_cur PostC ExC →
    (∀ g cs xs m', ExC g cs xs m' → False) →
    ∃ (cIdx : Nat) (fn : Fn) (calleeInfo : RB64.FnInfo) (ha : fn.as = as) (_hb : fn.rs = bs),
      fnPtr = (fnHandle (UInt32.ofNat cIdx)).toBitVec ∧
      cIdx < boundIdx ∧
      M.fns[cIdx]? = some fn ∧
      R.fns[cIdx]? = some calleeInfo ∧
      ∀ (callerBase : Nat) (R_caller : Mem 64 → Prop) (s_callee : AVM.State),
        spLo + prefixStackBytes R.fnStackBytes boundIdx ≤ callerBase →
        callerBase ≤ spInit.toNat →
        callerBase % 16 = 0 →
        sumStackBytesNat R.fns R.fnStackBytes (s_callee.stk.map (·.pc)) =
          spInit.toNat - callerBase →
        s_callee.pc = calleeInfo.entry.toNat →
        s_callee.frame = AVM.initFrame calleeInfo.numSlots.toNat (encTup (ha ▸ vargs)) →
        s_callee.retCount = calleeInfo.retCount.toNat →
        (Eq ro.mem ⋆ Eq m_cur ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller)
          s_callee.mem →
        ∃ (rets : Tup Val bs) (m_ret m_end : Mem 64),
          PostC rets m_ret ∧
          (Eq ro.mem ⋆ Eq m_ret ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller)
            m_end ∧
          RB64SimCont R s_callee rets m_end

private def RB64RoLblEntryOk (R : RB64.Prog) (infoFn : RB64.FnInfo) (roMem : Mem 64)
    (spLo frameBase slab spCur : Nat) (R_frame : Mem 64 → Prop) {rs : List Ty}
    (RetGoal : Tup Val rs → Mem 64 → Prop) (stk0 : List AVM.SavedFrame)
    (vs : List ((t : Ty) × Val t))
    (ent : (ts : List Ty) × Cont ts) (lbl : LblInfo) : Prop :=
  ∃ vs_tgt pre,
    vs = pre ++ vs_tgt ∧
    lbl.savedDepth = vs_tgt.length ∧
    lbl.arity = ent.1.length ∧
    infoFn.entry.toNat ≤ lbl.pc ∧
    lbl.pc < infoFn.entry.toNat + infoFn.codeLen.toNat ∧
    ∀ (vargs : Tup Val ent.1) (m_jmp : Mem 64) (s_jmp : AVM.State),
      ent.2 vargs m_jmp →
      s_jmp.pc = lbl.pc →
      s_jmp.retCount = infoFn.retCount.toNat →
      s_jmp.stk = stk0 →
      s_jmp.frame.length = infoFn.numSlots.toNat →
      EnvRel (pushTup vargs vs_tgt) s_jmp.frame →
      FrameMemInvRo roMem spLo frameBase slab spCur R_frame m_jmp s_jmp.mem →
      ∃ rets m_end, RetGoal rets m_end ∧ RB64SimCont R s_jmp rets m_end

private def RB64RoLblRel (R : RB64.Prog) (infoFn : RB64.FnInfo) (roMem : Mem 64)
    (spLo frameBase slab spCur : Nat) (R_frame : Mem 64 → Prop) {rs : List Ty}
    (RetGoal : Tup Val rs → Mem 64 → Prop) (stk0 : List AVM.SavedFrame)
    (vs : List ((t : Ty) × Val t))
    (ls_d : List ((ts : List Ty) × Cont ts)) (lbls : List LblInfo) : Prop :=
  ls_d.length = lbls.length ∧
  ∀ j, j < ls_d.length →
    ∃ ent lbl,
      ls_d[j]? = some ent ∧
      lbls[j]? = some lbl ∧
      RB64RoLblEntryOk R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs ent lbl

private theorem rb64RoLblRel_cons_vs {R : RB64.Prog} {infoFn : RB64.FnInfo} {roMem : Mem 64}
    {spLo frameBase slab spCur : Nat} {R_frame : Mem 64 → Prop} {rs : List Ty}
    {RetGoal : Tup Val rs → Mem 64 → Prop} {stk0 : List AVM.SavedFrame}
    {vs : List ((t : Ty) × Val t)} {ls_d : List ((ts : List Ty) × Cont ts)}
    {lbls : List LblInfo} {t : Ty} (v : Val t)
    (h : RB64RoLblRel R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs ls_d lbls) :
    RB64RoLblRel R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0
      (⟨t, v⟩ :: vs) ls_d lbls := by
  refine ⟨h.1, fun j hj => ?_⟩
  rcases h.2 j hj with ⟨ent, lbl, hg1, hg2, vs_tgt, pre, hsplit, hrest⟩
  exact ⟨ent, lbl, hg1, hg2, vs_tgt, ⟨t, v⟩ :: pre, by simp [hsplit], hrest⟩

private theorem rb64RoLblRel_pushTup {R : RB64.Prog} {infoFn : RB64.FnInfo} {roMem : Mem 64}
    {spLo frameBase slab spCur : Nat} {R_frame : Mem 64 → Prop} {rs : List Ty}
    {RetGoal : Tup Val rs → Mem 64 → Prop} {stk0 : List AVM.SavedFrame}
    {ls_d : List ((ts : List Ty) × Cont ts)} {lbls : List LblInfo} :
    {ts : List Ty} → (r : Tup Val ts) → {vs : List ((t : Ty) × Val t)} →
    RB64RoLblRel R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs ls_d lbls →
    RB64RoLblRel R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0
      (pushTup r vs) ls_d lbls
  | [], (), _, h => h
  | _ :: _, (v, vr), _, h => rb64RoLblRel_pushTup vr (rb64RoLblRel_cons_vs v h)

private def mkGroupJsRo (R : RB64.Prog) (infoFn : RB64.FnInfo) (roMem : Mem 64)
    (spLo frameBase slab spCur : Nat) (R_frame : Mem 64 → Prop) {rs : List Ty}
    (RetGoal : Tup Val rs → Mem 64 → Prop) (stk0 : List AVM.SavedFrame)
    (vs : List ((t : Ty) × Val t)) (dctx' : DepthCtx) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → Tup Cont sig
  | [], .nil, _ => ()
  | ts :: _, .cons b bs, curPc =>
    let sz := QbeToRB64.sizeRo (dctx'.pushDepth ts.length) b
    let J_head : Cont ts := fun vargs m_jmp =>
      ∀ (s_jmp : AVM.State),
        s_jmp.pc = curPc →
        s_jmp.retCount = infoFn.retCount.toNat →
        s_jmp.stk = stk0 →
        s_jmp.frame.length = infoFn.numSlots.toNat →
        EnvRel (pushTup vargs vs) s_jmp.frame →
        FrameMemInvRo roMem spLo frameBase slab spCur R_frame m_jmp s_jmp.mem →
        ∃ rets m_end, RetGoal rets m_end ∧ RB64SimCont R s_jmp rets m_end
    (J_head, mkGroupJsRo R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs dctx' bs
      (curPc + sz))

private theorem pushTup_mkGroupJsRo_length (R : RB64.Prog) (infoFn : RB64.FnInfo)
    (roMem : Mem 64) (spLo frameBase slab spCur : Nat) (R_frame : Mem 64 → Prop) {rs : List Ty}
    (RetGoal : Tup Val rs → Mem 64 → Prop) (stk0 : List AVM.SavedFrame)
    (vs : List ((t : Ty) × Val t)) (dctx' : DepthCtx) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (curPc : Nat) →
    (pushTup (mkGroupJsRo R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs
      dctx' bodies curPc) []).length = sig.length
  | [], .nil, _ => rfl
  | ts :: sig', .cons b bs, curPc => by
    let tailJs := mkGroupJsRo R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs
      dctx' bs (curPc + QbeToRB64.sizeRo (dctx'.pushDepth ts.length) b)
    let headJ := (mkGroupJsRo R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs
      dctx' (.cons (ts := ts) b bs) curPc).1
    have hp : pushTup (mkGroupJsRo R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0
        vs dctx' (.cons (ts := ts) b bs) curPc) [] =
        pushTup tailJs [] ++ [⟨ts, headJ⟩] :=
      pushTup_append tailJs [⟨ts, headJ⟩]
    rw [hp, List.length_append,
      pushTup_mkGroupJsRo_length R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs
        dctx' bs _]
    simp

private theorem mkGroupJsRo_lblRel_prefix (R : RB64.Prog) (infoFn : RB64.FnInfo)
    (roMem : Mem 64) (spLo frameBase slab spCur : Nat) (R_frame : Mem 64 → Prop) {rs : List Ty}
    (RetGoal : Tup Val rs → Mem 64 → Prop) (stk0 : List AVM.SavedFrame)
    (vs : List ((t : Ty) × Val t)) (dctx' : DepthCtx) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (curPc : Nat) →
    infoFn.entry.toNat ≤ curPc →
    curPc + QbeToRB64.sizeBlocksRo dctx' bodies ≤ infoFn.entry.toNat + infoFn.codeLen.toNat →
    ∀ j, j < sig.length →
      ∃ ent lbl,
        (pushTup (mkGroupJsRo R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs
          dctx' bodies curPc) [])[j]? = some ent ∧
        (QbeToRB64.collectGroupLblsRo dctx' vs.length bodies curPc [])[j]? = some lbl ∧
        RB64RoLblEntryOk R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs ent lbl
  | [], .nil, _, _, _, _, hj => by cases hj
  | ts :: sig', .cons b bs, curPc, hlo, hhi, j, hj => by
    change curPc + (QbeToRB64.sizeRo (dctx'.pushDepth ts.length) b +
      QbeToRB64.sizeBlocksRo dctx' bs) ≤ _ at hhi
    let sz := QbeToRB64.sizeRo (dctx'.pushDepth ts.length) b
    have hszPos : 0 < QbeToRB64.sizeRo (dctx'.pushDepth ts.length) b := rb64_sizeRo_pos _ b
    let J0 : Cont ts := (mkGroupJsRo R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0
      vs dctx' (.cons (ts := ts) b bs) curPc).1
    let tailJs := mkGroupJsRo R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs
      dctx' bs (curPc + sz)
    have hpEq : pushTup (mkGroupJsRo R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0
        vs dctx' (.cons (ts := ts) b bs) curPc) [] =
        pushTup tailJs [] ++ [⟨ts, J0⟩] :=
      pushTup_append tailJs [⟨ts, J0⟩]
    have hcEq := rb64_collectGroupLblsRo_append dctx' vs.length bs (curPc + sz)
      [⟨curPc, vs.length, ts.length⟩]
    have hlen1 : (pushTup tailJs []).length = sig'.length :=
      pushTup_mkGroupJsRo_length R infoFn roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs
        dctx' bs (curPc + sz)
    have hlen2 : (QbeToRB64.collectGroupLblsRo dctx' vs.length bs (curPc + sz) []).length =
        sig'.length := by
      simpa using rb64_collectGroupLblsRo_length dctx' vs.length bs (curPc + sz) []
    by_cases hlt : j < sig'.length
    · obtain ⟨ent, lbl, hg1, hg2, hok⟩ := mkGroupJsRo_lblRel_prefix R infoFn roMem spLo frameBase
        slab spCur R_frame RetGoal stk0 vs dctx' bs (curPc + sz) (nat_le_add_r hlo)
        (nat_add_assoc_le hhi) j hlt
      refine ⟨ent, lbl, ?_, ?_, hok⟩
      · rw [hpEq, List.getElem?_append_left (hlen1.symm ▸ hlt)]; exact hg1
      · change (QbeToRB64.collectGroupLblsRo dctx' vs.length bs (curPc + sz)
          [⟨curPc, vs.length, ts.length⟩])[j]? = _
        rw [hcEq, List.getElem?_append_left (hlen2.symm ▸ hlt)]; exact hg2
    · have heq : j = sig'.length := nat_eq_of_lt_succ_not_lt hj hlt
      subst heq
      refine ⟨⟨ts, J0⟩, ⟨curPc, vs.length, ts.length⟩, ?_, ?_, ?_⟩
      · rw [hpEq, List.getElem?_append_right (hlen1 ▸ Nat.le_refl _), hlen1, Nat.sub_self]; rfl
      · change (QbeToRB64.collectGroupLblsRo dctx' vs.length bs (curPc + sz)
          [⟨curPc, vs.length, ts.length⟩])[sig'.length]? = _
        rw [hcEq, List.getElem?_append_right (hlen2 ▸ Nat.le_refl _), hlen2, Nat.sub_self]; rfl
      · have hcurLt : curPc < infoFn.entry.toNat + infoFn.codeLen.toNat :=
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hszPos) (nat_add_assoc_le_l hhi)
        refine ⟨vs, [], rfl, rfl, rfl, hlo, hcurLt, ?_⟩
        intro vargs m_jmp s_jmp hJ hpc hrc hstk hflen hrel hmem
        exact hJ s_jmp hpc hrc hstk hflen hrel hmem

/-! ## 3. Single-Step Execution Helpers (`roAddr`, `fnAddr`, `stackAddr`, `call*`, `jump`) -/

private theorem readSlice_agree_ro {f1 f2 : List UInt64} {base count : Nat}
    (h : ∀ k, k < base + count → f1[k]? = f2[k]?) :
    AVM.readSlice f1 base count = AVM.readSlice f2 base count := by
  induction count generalizing base with
  | zero => rfl
  | succ c ih =>
    dsimp only [AVM.readSlice]
    have h0 : f1[base]? = f2[base]? :=
      h base (Nat.lt_add_of_pos_right (Nat.succ_pos c))
    have hgd : f1.getD base 0 = f2.getD base 0 := by simp [List.getD_eq_getElem?_getD, h0]
    rw [hgd, ih (fun k hk => h k (by rwa [Nat.succ_add, ← Nat.add_succ] at hk))]

private theorem encVal_i32_toNat_ro (v : Val i32) :
    (encVal v).toNat = v.toNat ∧ (encVal v).toNat < 2 ^ 32 := by
  dsimp only [encVal]
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  have h64 : v.toNat < 2 ^ 64 := Nat.lt_trans hlt (by decide)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]
  exact ⟨rfl, hlt⟩

private theorem rb64_step_roAddr_one {R : RB64.Prog} {info : RB64.FnInfo}
    {vs : List ((t : Ty) × Val t)} {s : AVM.State} {off : Nat} {p : BitVec 64}
    (h65 : info.numSlots.toNat < 65536)
    (hreq : vs.length + 1 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hrel : EnvRel vs s.frame)
    (hget : R.code[s.pc]? = some (.roAddr (UInt16.ofNat vs.length) (UInt32.ofNat off)))
    (hval : R.roBase + (UInt32.ofNat off).toUInt64 = encVal (t := i64) p) :
    let frame1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal (t := i64) p)
    RB64.ReachIn R 1 s { s with pc := s.pc + 1, frame := frame1 } ∧
      frame1.length = info.numSlots.toNat ∧
      EnvRel (⟨i64, p⟩ :: vs) frame1 := by
  have hst := RB64.step_of_codeAt_roAddr hget
  rw [hval] at hst
  have hltF : vs.length < s.frame.length := hlen ▸ hreq
  exact ⟨RB64.reachIn_step hst, by rw [frameSet_length, hlen],
    envRel_cons hrel hltF (Nat.lt_trans (hlen ▸ hltF) h65) i64 p⟩

private theorem rb64_step_fnAddr_one {R : RB64.Prog} {info : RB64.FnInfo}
    {vs : List ((t : Ty) × Val t)} {s : AVM.State} {idx : Nat} {p : BitVec 64}
    (h65 : info.numSlots.toNat < 65536)
    (hreq : vs.length + 1 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hrel : EnvRel vs s.frame)
    (hget : R.code[s.pc]? =
      some (.movi (UInt16.ofNat vs.length) (fnHandle (UInt32.ofNat idx))))
    (hval : fnHandle (UInt32.ofNat idx) = encVal (t := i64) p) :
    let frame1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal (t := i64) p)
    RB64.ReachIn R 1 s { s with pc := s.pc + 1, frame := frame1 } ∧
      frame1.length = info.numSlots.toNat ∧
      EnvRel (⟨i64, p⟩ :: vs) frame1 := by
  have hst := RB64.step_of_codeAt_movi hget
  rw [hval] at hst
  have hltF : vs.length < s.frame.length := hlen ▸ hreq
  exact ⟨RB64.reachIn_step hst, by rw [frameSet_length, hlen],
    envRel_cons hrel hltF (Nat.lt_trans (hlen ▸ hltF) h65) i64 p⟩

private theorem m_fns_ne_nil_of_getElem? {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R) {fnIdx : Nat} {info : RB64.FnInfo}
    (hfns : R.fns[fnIdx]? = some info) : M.fns ≠ [] := fun hem => by
  have hlenEq := (compileModuleRo_fns_size hc).1
  have hlt : fnIdx < R.fns.size := (Array.getElem?_eq_some_iff.mp hfns).1
  rw [hem, List.length_nil] at hlenEq
  exact Nat.not_lt_zero fnIdx (hlenEq ▸ hlt)

private theorem rb64_step_stackAddr_one {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {fnIdx : Nat} {info : RB64.FnInfo} {slab frameBase relOff : Nat}
    (hfns : R.fns[fnIdx]? = some info)
    (hslab : R.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab))
    (hslab32 : slab < 2 ^ 32)
    (h65 : info.numSlots.toNat < 65536)
    (hfbHi : frameBase + slab ≤ spInit.toNat)
    (hrelLe : relOff ≤ slab)
    {stk0 : List AVM.SavedFrame}
    (hsum : slab + sumStackBytesNat R.fns R.fnStackBytes (stk0.map (·.pc)) =
      spInit.toNat - frameBase)
    {vs : List ((t : Ty) × Val t)} {s : AVM.State}
    (hstk : s.stk = stk0)
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc < info.entry.toNat + info.codeLen.toNat)
    (hreq : vs.length + 1 ≤ info.numSlots.toNat)
    (hflen : s.frame.length = info.numSlots.toNat)
    (hrel : EnvRel vs s.frame)
    (hsaGet : R.code[s.pc]? =
      some (.stackAddr (UInt16.ofNat vs.length) (UInt32.ofNat relOff))) :
    let p : BitVec 64 := BitVec.ofNat 64 (frameBase + relOff)
    let frame1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal (t := i64) p)
    RB64.ReachIn R 1 s { s with pc := s.pc + 1, frame := frame1 } ∧
      frame1.length = info.numSlots.toNat ∧
      EnvRel (⟨i64, p⟩ :: vs) frame1 := by
  have hsp64 : spInit.toNat < 2 ^ 64 := spInit.toBitVec.isLt
  have hact : R.stackActive = true :=
    (compileModuleRo_stackActive hc (m_fns_ne_nil_of_getElem? hc hfns)).1
  have hspInitEq : R.spInit = spInit := (compileModuleRo_spInit hc).1
  have hspVal : R.evalSp s.pc (s.stk.map (·.pc)) + (UInt32.ofNat relOff).toUInt64 =
      encVal (t := i64) (BitVec.ofNat 64 (frameBase + relOff)) := by
    have hfit : slab + sumStackBytesNat R.fns R.fnStackBytes (s.stk.map (·.pc)) ≤
        R.spInit.toNat := by
      rw [hstk, hspInitEq, hsum]; exact Nat.sub_le _ _
    have hev := (evalSp_at_fn_rb64 (stk := s.stk) hact hfns hslab hslab32 hlo hhi hfit).1
    rw [hstk] at hev ⊢
    rw [hev, hspInitEq, nat_sub_sub_eq hfbHi hsum]
    have hrel32 : (UInt32.ofNat relOff).toUInt64.toNat = relOff := by
      rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hrelLe hslab32)]
    have hfb64 : frameBase < 2 ^ 64 := Nat.lt_of_le_of_lt (nat_add_le_l hfbHi) hsp64
    have hadd64 : frameBase + relOff < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left hrelLe frameBase) hfbHi) hsp64
    dsimp only [encVal]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfb64, hrel32,
      Nat.mod_eq_of_lt hadd64, UInt64.toNat_ofNat', BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hadd64, Nat.mod_eq_of_lt hadd64]
  have hst := RB64.step_of_codeAt_stackAddr hsaGet
  rw [hspVal] at hst
  have hltF : vs.length < s.frame.length := hflen ▸ hreq
  exact ⟨RB64.reachIn_step hst, by rw [frameSet_length, hflen],
    envRel_cons hrel hltF (Nat.lt_trans (hflen ▸ hltF) h65) i64 _⟩

private theorem rb64_simCont_invokeCallee_ro {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {fnIdx spLo frameBase slab spCur : Nat}
    {info : RB64.FnInfo} (hfns : R.fns[fnIdx]? = some info)
    (hslab : R.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab))
    (hslab32 : slab < 2 ^ 32)
    (hbud : spLo + prefixStackBytes R.fnStackBytes fnIdx ≤ frameBase)
    (hfb16 : frameBase % 16 = 0)
    (hfbHi : frameBase + slab ≤ spInit.toNat)
    {stk0 : List AVM.SavedFrame}
    (hcallerSum : slab + sumStackBytesNat R.fns R.fnStackBytes (stk0.map (·.pc)) =
      spInit.toNat - frameBase)
    {as bs : List Ty} {vargs : Tup Val as} {m_cur : Mem 64} {PostC : Post bs}
    {calleeFn : Fn} {calleeInfo : RB64.FnInfo} (ha : calleeFn.as = as)
    {sMid : AVM.State} {retPc vsLen : Nat} {R_frame : Mem 64 → Prop}
    (hmidRc : sMid.retCount = info.retCount.toNat)
    (hmidMem : FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_cur sMid.mem)
    (hretPcLo : info.entry.toNat ≤ retPc)
    (hretPcHi : retPc < info.entry.toNat + info.codeLen.toNat)
    (hstepCall : RB64.ReachIn R 1 sMid
      { pc := calleeInfo.entry.toNat
        frame := AVM.initFrame calleeInfo.numSlots.toNat (encTup (ha ▸ vargs))
        retCount := calleeInfo.retCount.toNat
        mem := sMid.mem
        stk := ⟨retPc, sMid.frame, sMid.retCount, UInt16.ofNat vsLen⟩ :: stk0 })
    (hrunCallee : ∀ (callerBase : Nat) (R_caller : Mem 64 → Prop) (s_callee : AVM.State),
      spLo + prefixStackBytes R.fnStackBytes fnIdx ≤ callerBase →
      callerBase ≤ spInit.toNat →
      callerBase % 16 = 0 →
      sumStackBytesNat R.fns R.fnStackBytes (s_callee.stk.map (·.pc)) =
        spInit.toNat - callerBase →
      s_callee.pc = calleeInfo.entry.toNat →
      s_callee.frame = AVM.initFrame calleeInfo.numSlots.toNat (encTup (ha ▸ vargs)) →
      s_callee.retCount = calleeInfo.retCount.toNat →
      (Eq ro.mem ⋆ Eq m_cur ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller)
        s_callee.mem →
      ∃ (rets : Tup Val bs) (m_ret m_end : Mem 64),
        PostC rets m_ret ∧
        (Eq ro.mem ⋆ Eq m_ret ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller)
          m_end ∧
        RB64SimCont R s_callee rets m_end) :
    ∃ (rets : Tup Val bs) (m_ret m_mid : Mem 64),
      PostC rets m_ret ∧
      FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_ret m_mid ∧
      ∃ kSteps, RB64.ReachIn R kSteps sMid
        { pc := retPc
          frame := AVM.writeSlice sMid.frame (UInt16.ofNat vsLen).toNat (encTup rets)
          retCount := info.retCount.toNat
          mem := m_mid
          stk := stk0 } := by
  have hact : R.stackActive = true :=
    (compileModuleRo_stackActive hc (m_fns_ne_nil_of_getElem? hc hfns)).1
  have hspInitEq : R.spInit = spInit := (compileModuleRo_spInit hc).1
  let saved : AVM.SavedFrame := ⟨retPc, sMid.frame, sMid.retCount, UInt16.ofNat vsLen⟩
  let sCallee : AVM.State :=
    { pc := calleeInfo.entry.toNat
      frame := AVM.initFrame calleeInfo.numSlots.toNat (encTup (ha ▸ vargs))
      retCount := calleeInfo.retCount.toNat
      mem := sMid.mem
      stk := saved :: stk0 }
  have hfitCaller : slab + sumStackBytesNat R.fns R.fnStackBytes (stk0.map (·.pc)) ≤
      R.spInit.toNat := by
    rw [hspInitEq, hcallerSum]; exact Nat.sub_le _ _
  have hpcSb := (evalSp_at_fn_rb64 hact hfns hslab hslab32 hretPcLo hretPcHi hfitCaller).2
  have hsumCallee : sumStackBytesNat R.fns R.fnStackBytes (sCallee.stk.map (·.pc)) =
      spInit.toNat - frameBase := by
    dsimp only [sCallee, saved, List.map, sumStackBytesNat]
    rw [hpcSb, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hslab32]
    exact hcallerSum
  let R_callee : Mem 64 → Prop :=
    region (BitVec.ofNat 64 (frameBase + spCur)) (slab - spCur) ⋆ R_frame
  have hmemCallee : (Eq ro.mem ⋆ Eq m_cur ⋆ region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆
      R_callee) sCallee.mem := by
    dsimp only [sCallee, R_callee]; unfold FrameMemInvRo at hmidMem
    exact sep_cast hmidMem (by ac_rfl)
  obtain ⟨rets, m_ret, m_mid, hPost, hmemOut, hsimC⟩ :=
    hrunCallee frameBase R_callee sCallee hbud (nat_add_le_l hfbHi) hfb16 hsumCallee rfl rfl rfl
      hmemCallee
  dsimp only [RB64SimCont, sCallee, saved] at hsimC
  rcases hsimC with ⟨kRet, hrRet⟩
  rw [hmidRc] at hstepCall hrRet
  have hinvOut : FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_ret m_mid := by
    unfold FrameMemInvRo; dsimp only [R_callee] at hmemOut
    exact sep_cast hmemOut (by ac_rfl)
  exact ⟨rets, m_ret, m_mid, hPost, hinvOut, 1 + kRet, RB64.reachIn_trans hstepCall hrRet⟩

private theorem rb64_simCont_jump_ro {R : RB64.Prog} {info : RB64.FnInfo} {roMem : Mem 64}
    {spLo frameBase slab spCur : Nat} {R_frame : Mem 64 → Prop} {rs ts : List Ty}
    {ro : RoState} {Γ_sub : Env} {Ψ : CodeSpecEnv} {Q : Post rs} {X : XPost}
    {RetGoal : Tup Val rs → Mem 64 → Prop} {stk0 : List AVM.SavedFrame}
    {vs : List ((t : Ty) × Val t)} {ls_d : List ((ts : List Ty) × Cont ts)}
    {ctx : RoCtx} {m_cur : Mem 64} {s : AVM.State} {j : Nat} {args : Tup (Arg K) ts}
    (h32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32)
    (h65 : info.numSlots.toNat < 65536)
    (hrc : s.retCount = info.retCount.toNat)
    (hstk : s.stk = stk0)
    (hdep : vs.length = ctx.depth)
    (hreq : QbeToRB64.reqSlotsTFlatRo ctx.toDepth (.jump (rs := rs) j args) ≤ info.numSlots.toNat)
    (hflen : s.frame.length = info.numSlots.toNat)
    (hrel : EnvRel vs s.frame)
    (hmem : FrameMemInvRo roMem spLo frameBase slab spCur R_frame m_cur s.mem)
    (hlbl : RB64RoLblRel R info roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs ls_d
      ctx.lbls)
    (hcode : RB64CodeAtRo R s.pc ctx (.jump (rs := rs) j args))
    (hwp : wpRoInd ro Γ_sub Ψ Q X (denote Val Cont (.jump (rs := rs) j args) vs ls_d) m_cur) :
    ∃ rets m_end, RetGoal rets m_end ∧ RB64SimCont R s rets m_end := by
  dsimp only [denote] at hwp
  cases hj : lookupL ls_d ts j with
  | none => rw [hj] at hwp; exact False.elim hwp
  | some J =>
    cases hargs : denoteArgs vs args with
    | none => rw [hj, hargs] at hwp; exact False.elim hwp
    | some dargs =>
      rw [hj, hargs] at hwp; dsimp only [wpRoInd] at hwp
      have heva := evalArgs_of_denoteArgs hargs
      have hgetLs := lookupL_eq_some_iff_ro hj
      have hjLt : j < ls_d.length :=
        Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hgetLs; cases hgetLs)
      rcases hlbl.2 j hjLt with ⟨ent, lbl, hentEq, hlblGet, hok⟩
      rw [hgetLs] at hentEq; injection hentEq with hEnt; subst hEnt
      rcases hok with ⟨vs_tgt, pre, hvsSplit, hsd, _, _, hpcHi, hcont⟩
      have hlblGet' : listLblGet? ctx.lbls j = some lbl := by rwa [listLblGet?_eq_getElem?]
      change RB64.CodeSliceAt R.code s.pc
        (match listLblGet? ctx.lbls j with
          | none => [.trap]
          | some info => emitJumpMoves ctx.depth info.savedDepth info.pc args) at hcode
      rw [hlblGet'] at hcode
      change (match listNatGet? (ctx.lbls.map (·.savedDepth)) j with
        | none => ctx.depth
        | some savedDepth => max ctx.depth (savedDepth + ts.length) + ts.length) ≤
        info.numSlots.toNat at hreq
      rw [listNatGet?_map_savedDepth, hlblGet'] at hreq
      dsimp only [Option.map] at hcode hreq
      rw [← hdep, hsd] at hcode hreq
      have hvsLe65 : vs.length ≤ 65536 :=
        Nat.le_of_lt (Nat.lt_of_le_of_lt (hflen ▸ hrel.len_le) h65)
      have hrelTgt : EnvRel vs_tgt s.frame :=
        envRel_of_append_right_ro vs_tgt pre (hvsSplit ▸ hvsLe65) (hvsSplit ▸ hrel)
      have hsdLeVs : vs_tgt.length ≤ vs.length := by
        rw [hvsSplit, List.length_append]; exact Nat.le_add_left _ _
      obtain ⟨frame', hrJm, hflen', _, hrel', _⟩ :=
        rb64_reachIn_emitJumpMoves (R := R) (info := info) h65 h32 s vs vs_tgt lbl.pc args
          (vals dargs) hcode hpcHi hrel hrelTgt hsdLeVs hreq hflen heva
      obtain ⟨rets, m_end, hgoal, hsimJ⟩ :=
        hcont (vals dargs) m_cur { s with pc := lbl.pc, frame := frame' }
          hwp rfl hrc hstk hflen' hrel' hmem
      exact ⟨rets, m_end, hgoal, rb64SimCont_of_reachIn hrJm rfl hsimJ⟩

private theorem callee_info_eq_ro {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {cIdx : Nat} {calleeFn : Fn} {calleeInfo : RB64.FnInfo}
    (hfnCIdx : M.fns[cIdx]? = some calleeFn) (hpfnsC : R.fns[cIdx]? = some calleeInfo) :
    (UInt32.ofNat cIdx).toNat = cIdx ∧
      calleeInfo.arity.toNat = calleeFn.as.length ∧
      calleeInfo.retCount.toNat = calleeFn.rs.length := by
  have hfnCMem : calleeFn ∈ M.fns := List.mem_of_getElem? hfnCIdx
  rcases compileModuleRo_fn_info hc hfnCMem with
    ⟨_, _, cIdx', calleeInfo', _, hfnCIdx', hpfnsC', _, _, _, _, _, _, _, _, harEq, hrcEq, _⟩
  have hidxEq : cIdx = cIdx' := nodup_getElem?_inj (compileModuleRo_namesNodup hc)
    (by rw [List.getElem?_map, hfnCIdx]; rfl) (by rw [List.getElem?_map, hfnCIdx']; rfl)
  subst cIdx'
  have hinfoEq : calleeInfo = calleeInfo' := Option.some.inj (hpfnsC.symm.trans hpfnsC')
  subst hinfoEq
  have hc32 : cIdx < 2 ^ 32 :=
    Nat.lt_trans (Array.getElem?_eq_some_iff.mp hpfnsC).1 (compileModuleRo_fns_size hc).2.2
  exact ⟨by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hc32], harEq, hrcEq⟩

private theorem rb64_call_finish_ro {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {fnIdx spLo frameBase slab spCur : Nat}
    {info : RB64.FnInfo} (hfns : R.fns[fnIdx]? = some info)
    (hslab : R.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab)) (hslab32 : slab < 2 ^ 32)
    (h65 : info.numSlots.toNat < 65536)
    (hbud : spLo + prefixStackBytes R.fnStackBytes fnIdx ≤ frameBase)
    (hfbHi : frameBase + slab ≤ spInit.toNat) (hfb16 : frameBase % 16 = 0)
    {stk0 : List AVM.SavedFrame}
    (hsum : slab + sumStackBytesNat R.fns R.fnStackBytes (stk0.map (·.pc)) =
      spInit.toNat - frameBase)
    {rs as bs : List Ty} {vs : List ((t : Ty) × Val t)} {ctx : RoCtx}
    {m_cur : Mem 64} {s : AVM.State} {R_frame : Mem 64 → Prop}
    {vargs : Tup Val as} {PostC : Post bs} {calleeFn : Fn} {calleeInfo : RB64.FnInfo}
    (ha : calleeFn.as = as) {k : TFlat rs} {kPre midPc retPc : Nat} {midFrame : List UInt64}
    (hrc : s.retCount = info.retCount.toNat) (hstk : s.stk = stk0)
    (hmem : FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_cur s.mem)
    (hreqB : vs.length + bs.length ≤ info.numSlots.toNat)
    (hmidLen : midFrame.length = info.numSlots.toNat) (hmidRel : EnvRel vs midFrame)
    (hretPcLo : info.entry.toNat ≤ retPc) (hretPcHi : retPc < info.entry.toNat + info.codeLen.toNat)
    (hrPre : RB64.ReachIn R kPre s { s with pc := midPc, frame := midFrame })
    (hstepCall : RB64.ReachIn R 1 { s with pc := midPc, frame := midFrame }
      { pc := calleeInfo.entry.toNat
        frame := AVM.initFrame calleeInfo.numSlots.toNat (encTup (ha ▸ vargs))
        retCount := calleeInfo.retCount.toNat
        mem := s.mem
        stk := ⟨retPc, midFrame, s.retCount, UInt16.ofNat vs.length⟩ :: stk0 })
    (hkCode : RB64CodeAtRo R retPc (ctx.pushDepth bs.length) k)
    (hrunCallee : ∀ (callerBase : Nat) (R_caller : Mem 64 → Prop) (s_callee : AVM.State),
      spLo + prefixStackBytes R.fnStackBytes fnIdx ≤ callerBase →
      callerBase ≤ spInit.toNat → callerBase % 16 = 0 →
      sumStackBytesNat R.fns R.fnStackBytes (s_callee.stk.map (·.pc)) = spInit.toNat - callerBase →
      s_callee.pc = calleeInfo.entry.toNat →
      s_callee.frame = AVM.initFrame calleeInfo.numSlots.toNat (encTup (ha ▸ vargs)) →
      s_callee.retCount = calleeInfo.retCount.toNat →
      (Eq ro.mem ⋆ Eq m_cur ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller)
        s_callee.mem →
      ∃ (rets : Tup Val bs) (m_ret m_end : Mem 64),
        PostC rets m_ret ∧
        (Eq ro.mem ⋆ Eq m_ret ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller)
          m_end ∧
        RB64SimCont R s_callee rets m_end) :
    ∃ (rets : Tup Val bs) (m_ret m_mid : Mem 64) (postFrame : List UInt64) (kSteps : Nat),
      PostC rets m_ret ∧
      FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_ret m_mid ∧
      postFrame.length = info.numSlots.toNat ∧
      EnvRel (pushTup rets vs) postFrame ∧
      RB64CodeAtRo R retPc (ctx.pushDepth bs.length) k ∧
      RB64.ReachIn R kSteps s { s with pc := retPc, frame := postFrame, mem := m_mid } := by
  let sMid : AVM.State := { s with pc := midPc, frame := midFrame }
  obtain ⟨rets, m_ret, m_mid, hPostRet, hmemMid, kCall, hrCall⟩ :=
    rb64_simCont_invokeCallee_ro (sMid := sMid) hc hfns hslab hslab32 hbud hfb16 hfbHi hsum ha
      hrc hmem hretPcLo hretPcHi hstepCall hrunCallee
  let postFrame := AVM.writeSlice midFrame (UInt16.ofNat vs.length).toNat (encTup rets)
  have hvsLt65 : vs.length < 65536 := Nat.lt_of_le_of_lt (nat_add_le_l hreqB) h65
  have hvsBsLt65 : vs.length + bs.length < 65536 := Nat.lt_of_le_of_lt hreqB h65
  have huVs : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt hvsLt65
  have hpostLenF : postFrame.length = info.numSlots.toNat := by
    dsimp only [postFrame]; rw [writeSlice_length, hmidLen]
  have hpostRel : EnvRel (pushTup rets vs) postFrame := by
    dsimp only [postFrame]; rw [huVs]
    exact envRel_pushTup_writeSlice rets hmidRel (hmidLen ▸ hreqB) (Nat.le_of_lt hvsBsLt65)
  have hrAll : RB64.ReachIn R (kPre + kCall) s
      { s with pc := retPc, frame := postFrame, mem := m_mid } := by
    have hcomb := RB64.reachIn_trans hrPre hrCall
    simpa only [sMid, postFrame, hrc, hstk] using hcomb
  exact ⟨rets, m_ret, m_mid, postFrame, _, hPostRet, hmemMid, hpostLenF, hpostRel, hkCode, hrAll⟩

private theorem rb64_call_prep_mat_ro {R : RB64.Prog} {info calleeInfo : RB64.FnInfo}
    {calleeFn : Fn} {as bs : List Ty} {mt : Ty} {vs : List ((t : Ty) × Val t)}
    {s : AVM.State} {args : Tup (Arg K) as} {matArg : Arg K mt}
    {dargs : Tup (Arg Val) as} {dMat : Arg Val mt}
    (h65 : info.numSlots.toNat < 65536)
    (hreq : vs.length + max (as.length + argImmCost matArg) bs.length ≤ info.numSlots.toNat)
    (hflen : s.frame.length = info.numSlots.toNat) (hrel : EnvRel vs s.frame)
    (hpreArgs : RB64.CodeSliceAt R.code s.pc (emitArgsTo vs.length vs.length args))
    (hpreMat : RB64.CodeSliceAt R.code (s.pc + as.length)
      (QbeToRB64.materializeArg vs.length (vs.length + as.length) matArg).1)
    (hargs : denoteArgs vs args = some dargs) (hmat : denoteArg vs matArg = some dMat)
    (ha : calleeFn.as = as) (hb : calleeFn.rs = bs)
    (harEq : calleeInfo.arity.toNat = calleeFn.as.length)
    (hrcEq : calleeInfo.retCount.toNat = calleeFn.rs.length) :
    ∃ (midFrame : List UInt64) (kPre : Nat),
      RB64.ReachIn R kPre s
        { s with pc := s.pc + as.length + argImmCost matArg, frame := midFrame } ∧
      midFrame.length = info.numSlots.toNat ∧
      EnvRel vs midFrame ∧
      AVM.frameGet midFrame
        (QbeToRB64.materializeArg vs.length (vs.length + as.length) matArg).2.1 =
        encVal dMat.val ∧
      calleeInfo.arity = UInt16.ofNat as.length ∧
      calleeInfo.retCount = UInt16.ofNat bs.length ∧
      AVM.readSlice midFrame (UInt16.ofNat vs.length).toNat calleeInfo.arity.toNat =
        encTup (ha ▸ vals dargs) := by
  have hreqA : vs.length + (as.length + argImmCost matArg) ≤ info.numSlots.toNat :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hreq
  have hreqA' : vs.length + as.length + argImmCost matArg ≤ info.numSlots.toNat :=
    nat_add_assoc_le hreqA
  have hreqArgs : vs.length + as.length ≤ info.numSlots.toNat := nat_add_le_l hreqA'
  have hreqB : vs.length + bs.length ≤ info.numSlots.toNat :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hreq
  have hpreReach := rb64_reachIn_emitArgsTo (R := R) h65 vs.length args (vals dargs) s
    hpreArgs hrel (evalArgs_of_denoteArgs hargs) (Nat.le_refl _) hreqArgs hflen
  let preFrame := AVM.writeSlice s.frame vs.length (encTup (vals dargs))
  let sPre : AVM.State := { s with pc := s.pc + as.length, frame := preFrame }
  have hpreLenF : preFrame.length = info.numSlots.toNat := by
    dsimp only [preFrame]; rw [writeSlice_length, hflen]
  have hpreRel : EnvRel vs preFrame :=
    envRel_writeSlice_ge hrel (Nat.le_refl _) (encTup (vals dargs))
  rcases rb64_reachIn_materializeArg (R := R) (s := sPre) (scratch := vs.length + as.length)
      hpreMat hpreRel (evalArg_of_denoteArg hmat) (Nat.le_add_right _ _) hreqA' h65 hpreLenF with
    ⟨midFrame, hrMat, hmidLen, hmidRel, hmidPres, hmidMatVal, _⟩
  have hmatLen := rb64_materializeArg_length vs.length (vs.length + as.length) matArg
  have hrAll : RB64.ReachIn R (as.length + argImmCost matArg) s
      { s with pc := s.pc + as.length + argImmCost matArg, frame := midFrame } := by
    have hcomb := RB64.reachIn_trans hpreReach hrMat
    dsimp only [sPre] at hcomb
    rwa [hmatLen] at hcomb
  have harU16 : calleeInfo.arity = UInt16.ofNat as.length := by
    apply UInt16.toNat.inj
    rw [harEq, ha, u16_toNat_ofNat_lt (Nat.lt_of_le_of_lt (nat_add_le_r hreqArgs) h65)]
  have hrcU16 : calleeInfo.retCount = UInt16.ofNat bs.length := by
    apply UInt16.toNat.inj
    rw [hrcEq, hb, u16_toNat_ofNat_lt (Nat.lt_of_le_of_lt (nat_add_le_r hreqB) h65)]
  have hreadArgs : AVM.readSlice midFrame (UInt16.ofNat vs.length).toNat
      calleeInfo.arity.toNat = encTup (ha ▸ vals dargs) := by
    have henc : encTup (ha ▸ vals dargs) = encTup (vals dargs) := by cases ha; rfl
    rw [henc, u16_toNat_ofNat_lt (Nat.lt_of_le_of_lt (nat_add_le_l hreqArgs) h65), harEq, ha,
      readSlice_agree_ro hmidPres]
    have hbd : vs.length + (encTup (vals dargs)).length ≤ s.frame.length := by
      rw [encTup_length, hflen]; exact hreqArgs
    simpa only [encTup_length] using
      readSlice_writeSlice s.frame vs.length (encTup (vals dargs)) hbd
  exact ⟨midFrame, _, hrAll, hmidLen, hmidRel, hmidMatVal, harU16, hrcU16, hreadArgs⟩

private theorem rb64_simCont_callInd_ro {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {Ψ : CodeSpecEnv} {fnIdx spLo frameBase slab spCur : Nat}
    {info : RB64.FnInfo} (hfns : R.fns[fnIdx]? = some info)
    (hslab : R.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab)) (hslab32 : slab < 2 ^ 32)
    (h65 : info.numSlots.toNat < 65536) (hInd : IndEnvSoundRo R M ro spLo spInit Ψ fnIdx)
    (hbud : spLo + prefixStackBytes R.fnStackBytes fnIdx ≤ frameBase)
    (hfbHi : frameBase + slab ≤ spInit.toNat) (hfb16 : frameBase % 16 = 0)
    {stk0 : List AVM.SavedFrame}
    (hsum : slab + sumStackBytesNat R.fns R.fnStackBytes (stk0.map (·.pc)) =
      spInit.toNat - frameBase)
    {rs as bs : List Ty} {vs : List ((t : Ty) × Val t)} {ctx : RoCtx}
    {m_cur : Mem 64} {s : AVM.State} {R_frame : Mem 64 → Prop}
    {fnArg : Arg K i64} {args : Tup (Arg K) as} {k : TFlat rs}
    {PostC : Post bs} {ExC : XPost} {dFn : Arg Val i64} {dargs : Tup (Arg Val) as}
    (hrc : s.retCount = info.retCount.toNat) (hstk : s.stk = stk0)
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + QbeToRB64.sizeRo ctx.toDepth (.callInd fnArg bs args k) ≤
      info.entry.toNat + info.codeLen.toNat)
    (hdep : vs.length = ctx.depth)
    (hreq : vs.length + max (as.length + argImmCost fnArg) bs.length ≤ info.numSlots.toNat)
    (hflen : s.frame.length = info.numSlots.toNat) (hrel : EnvRel vs s.frame)
    (hmem : FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_cur s.mem)
    (hfnArg : denoteArg vs fnArg = some dFn) (hargs : denoteArgs vs args = some dargs)
    (hcode : RB64CodeAtRo R s.pc ctx (.callInd fnArg bs args k))
    (hΨ : Ψ dFn.val as bs (vals dargs) m_cur PostC ExC)
    (hExFalse : ∀ g cs xs m', ExC g cs xs m' → False) :
    ∃ (rets : Tup Val bs) (m_ret m_mid : Mem 64) (postFrame : List UInt64) (kSteps : Nat),
      PostC rets m_ret ∧
      FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_ret m_mid ∧
      postFrame.length = info.numSlots.toNat ∧ EnvRel (pushTup rets vs) postFrame ∧
      RB64CodeAtRo R (s.pc + as.length + argImmCost fnArg + 1) (ctx.pushDepth bs.length) k ∧
      RB64.ReachIn R kSteps s
        { s with
          pc := s.pc + as.length + argImmCost fnArg + 1
          frame := postFrame
          mem := m_mid } := by
  obtain ⟨cIdx, calleeFn, calleeInfo, ha, hb, hptrEq, _, hfnCIdx, hpfnsC, hrunCallee⟩ :=
    hInd dFn.val as bs (vals dargs) m_cur PostC ExC hΨ hExFalse
  obtain ⟨huFn, harEq, hrcEq⟩ := callee_info_eq_ro hc hfnCIdx hpfnsC
  have hca := rb64CodeAtRo_callInd hcode
  dsimp only at hca
  rw [← hdep, rb64_emitArgsTo_length, rb64_materializeArg_length] at hca
  rcases hca with ⟨hpreArgs, hprePtr, hcallGet, hkCode⟩
  obtain ⟨midFrame, _, hrPre, hmidLen, hmidRel, hmidPtrVal, harU16, hrcU16, hreadArgs⟩ :=
    rb64_call_prep_mat_ro h65 hreq hflen hrel hpreArgs hprePtr hargs hfnArg ha hb harEq hrcEq
  let sMid : AVM.State := { s with pc := s.pc + as.length + argImmCost fnArg, frame := midFrame }
  have hdecPtr : decodeFnHandle? (AVM.frameGet sMid.frame
      (QbeToRB64.materializeArg vs.length (vs.length + as.length) fnArg).2.1) =
      some (UInt32.ofNat cIdx) := by
    dsimp only [sMid]; rw [hmidPtrVal, hptrEq, encVal_i64_toBitVec, decodeFnHandle?_fnHandle]
  have hstepCall : RB64.ReachIn R 1 sMid
      { pc := calleeInfo.entry.toNat
        frame := AVM.initFrame calleeInfo.numSlots.toNat (encTup (ha ▸ vals dargs))
        retCount := calleeInfo.retCount.toNat
        mem := s.mem
        stk := ⟨s.pc + as.length + argImmCost fnArg + 1, midFrame, s.retCount,
          UInt16.ofNat vs.length⟩ :: stk0 } := by
    have hst := RB64.step_of_codeAt_bcalli (s := sMid) hcallGet hdecPtr
      (by rw [huFn]; exact hpfnsC) harU16 hrcU16
    rw [hreadArgs, show sMid.stk = stk0 from hstk] at hst; exact RB64.reachIn_step hst
  have hposK := rb64_sizeRo_pos (ctx.toDepth.pushDepth bs.length) k
  change s.pc + (as.length + argImmCost fnArg + 1 +
    QbeToRB64.sizeRo (ctx.toDepth.pushDepth bs.length) k) ≤ _ at hhi
  have hhi' : s.pc + as.length + argImmCost fnArg + 1 +
      QbeToRB64.sizeRo (ctx.toDepth.pushDepth bs.length) k ≤
      info.entry.toNat + info.codeLen.toNat := by
    rwa [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at hhi
  exact rb64_call_finish_ro hc hfns hslab hslab32 h65 hbud hfbHi hfb16 hsum ha hrc hstk hmem
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hreq) hmidLen hmidRel
    (nat_le_add_r (nat_le_add_r (nat_le_add_r hlo)))
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hposK) hhi') hrPre hstepCall hkCode hrunCallee

private theorem rb64_simCont_call_ro {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {Γ_sub : Env} {fnIdx spLo frameBase slab spCur : Nat}
    {info : RB64.FnInfo} (hfns : R.fns[fnIdx]? = some info)
    (hslab : R.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab)) (hslab32 : slab < 2 ^ 32)
    (h65 : info.numSlots.toNat < 65536) (hDirect : DirectEnvSoundRo R M ro spLo spInit Γ_sub fnIdx)
    (hbud : spLo + prefixStackBytes R.fnStackBytes fnIdx ≤ frameBase)
    (hfbHi : frameBase + slab ≤ spInit.toNat) (hfb16 : frameBase % 16 = 0)
    {stk0 : List AVM.SavedFrame}
    (hsum : slab + sumStackBytesNat R.fns R.fnStackBytes (stk0.map (·.pc)) =
      spInit.toNat - frameBase)
    {rs as bs : List Ty} {f : Sym} {vs : List ((t : Ty) × Val t)} {ctx : RoCtx}
    {m_cur : Mem 64} {s : AVM.State} {R_frame : Mem 64 → Prop}
    {args : Tup (Arg K) as} {k : TFlat rs} {hint : InlineHint}
    {PostC : Post bs} {ExC : XPost} {dargs : Tup (Arg Val) as}
    (hrc : s.retCount = info.retCount.toNat) (hstk : s.stk = stk0)
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + QbeToRB64.sizeRo ctx.toDepth (.call f bs args k hint) ≤
      info.entry.toNat + info.codeLen.toNat)
    (hdep : vs.length = ctx.depth)
    (hreq : vs.length + max as.length bs.length ≤ info.numSlots.toNat)
    (hflen : s.frame.length = info.numSlots.toNat) (hrel : EnvRel vs s.frame)
    (hmem : FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_cur s.mem)
    (hfnt : ctx.fnTable = (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)))
    (hargs : denoteArgs vs args = some dargs)
    (hcode : RB64CodeAtRo R s.pc ctx (.call f bs args k hint))
    (hsupF : (M.fns.map Fn.sig).any (SigEntry.beq (f, as, bs)) = true)
    (hΓ : Γ_sub f as bs (vals dargs) m_cur PostC ExC)
    (hExFalse : ∀ g cs xs m', ExC g cs xs m' → False) :
    ∃ (rets : Tup Val bs) (m_ret m_mid : Mem 64) (postFrame : List UInt64) (kSteps : Nat),
      PostC rets m_ret ∧
      FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_ret m_mid ∧
      postFrame.length = info.numSlots.toNat ∧ EnvRel (pushTup rets vs) postFrame ∧
      RB64CodeAtRo R (s.pc + as.length + 1) (ctx.pushDepth bs.length) k ∧
      RB64.ReachIn R kSteps s
        { s with pc := s.pc + as.length + 1, frame := postFrame, mem := m_mid } := by
  obtain ⟨cIdx, calleeFn, calleeInfo, ha, _, hnameC, _, hfnCIdx, hpfnsC, hrunCallee⟩ :=
    hDirect f as bs (vals dargs) m_cur PostC ExC hΓ hExFalse
  rcases lookupFn_eq_lookupFnIdx M f as bs hsupF with ⟨idxL, fnL, _, hfnLIdx, _, hluIdx, _, _, _⟩
  have hidxEq : cIdx = idxL := nodup_getElem?_inj (compileModuleRo_namesNodup hc)
    (by rw [List.getElem?_map, hfnCIdx]; exact congrArg some hnameC)
    (by rw [List.getElem?_map, hfnLIdx]
        exact congrArg some (lookupFnIdx_name_eq M hfnLIdx hluIdx))
  subst idxL
  have hca := rb64CodeAtRo_call (hcode : RB64CodeAtRo R s.pc ctx (.call f bs args k))
  dsimp only at hca
  rw [hfnt, hluIdx, ← hdep, rb64_emitArgsTo_length] at hca
  dsimp only at hca
  rcases hca with ⟨hpreArgs, hcallGet, hkCode⟩
  obtain ⟨huFn, harEq, _⟩ := callee_info_eq_ro hc hfnCIdx hpfnsC
  have hreqA : vs.length + as.length ≤ info.numSlots.toNat :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hreq
  have hpreReach := rb64_reachIn_emitArgsTo (R := R) h65 vs.length args (vals dargs) s
    hpreArgs hrel (evalArgs_of_denoteArgs hargs) (Nat.le_refl _) hreqA hflen
  let preFrame := AVM.writeSlice s.frame vs.length (encTup (vals dargs))
  let sPre : AVM.State := { s with pc := s.pc + as.length, frame := preFrame }
  have hpreLenF : preFrame.length = info.numSlots.toNat := by
    dsimp only [preFrame]; rw [writeSlice_length, hflen]
  have hpreRel : EnvRel vs preFrame :=
    envRel_writeSlice_ge hrel (Nat.le_refl _) (encTup (vals dargs))
  have hreadArgs : AVM.readSlice preFrame (UInt16.ofNat vs.length).toNat
      calleeInfo.arity.toNat = encTup (ha ▸ vals dargs) := by
    have henc : encTup (ha ▸ vals dargs) = encTup (vals dargs) := by cases ha; rfl
    rw [henc, u16_toNat_ofNat_lt (Nat.lt_of_le_of_lt (nat_add_le_l hreqA) h65), harEq, ha]
    have hbd : vs.length + (encTup (vals dargs)).length ≤ s.frame.length := by
      rw [encTup_length, hflen]; exact hreqA
    simpa only [encTup_length] using
      readSlice_writeSlice s.frame vs.length (encTup (vals dargs)) hbd
  have hstepCall : RB64.ReachIn R 1 sPre
      { pc := calleeInfo.entry.toNat
        frame := AVM.initFrame calleeInfo.numSlots.toNat (encTup (ha ▸ vals dargs))
        retCount := calleeInfo.retCount.toNat
        mem := s.mem
        stk := ⟨s.pc + as.length + 1, preFrame, s.retCount, UInt16.ofNat vs.length⟩ :: stk0 } := by
    have hst := RB64.step_of_codeAt_bcall (s := sPre) hcallGet (by rw [huFn]; exact hpfnsC)
    rw [hreadArgs, show sPre.stk = stk0 from hstk] at hst; exact RB64.reachIn_step hst
  have hposK := rb64_sizeRo_pos (ctx.toDepth.pushDepth bs.length) k
  change s.pc + (as.length + 1 + QbeToRB64.sizeRo (ctx.toDepth.pushDepth bs.length) k) ≤ _ at hhi
  have hhi' : s.pc + as.length + 1 + QbeToRB64.sizeRo (ctx.toDepth.pushDepth bs.length) k ≤
      info.entry.toNat + info.codeLen.toNat := by
    rwa [← Nat.add_assoc, ← Nat.add_assoc] at hhi
  exact rb64_call_finish_ro hc hfns hslab hslab32 h65 hbud hfbHi hfb16 hsum ha hrc hstk hmem
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hreq) hpreLenF hpreRel
    (nat_le_add_r (nat_le_add_r hlo))
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hposK) hhi') hpreReach hstepCall hkCode hrunCallee

private theorem rb64_simCont_callTable_ro {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {Γ_sub : Env} {fnIdx spLo frameBase slab spCur : Nat}
    {info : RB64.FnInfo} (hfns : R.fns[fnIdx]? = some info)
    (hslab : R.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab)) (hslab32 : slab < 2 ^ 32)
    (h65 : info.numSlots.toNat < 65536) (hDirect : DirectEnvSoundRo R M ro spLo spInit Γ_sub fnIdx)
    (hbud : spLo + prefixStackBytes R.fnStackBytes fnIdx ≤ frameBase)
    (hfbHi : frameBase + slab ≤ spInit.toNat) (hfb16 : frameBase % 16 = 0)
    {stk0 : List AVM.SavedFrame}
    (hsum : slab + sumStackBytesNat R.fns R.fnStackBytes (stk0.map (·.pc)) =
      spInit.toNat - frameBase)
    {rs as bs : List Ty} {tbl : CallTable} {f : Sym} {vs : List ((t : Ty) × Val t)}
    {ctx : RoCtx} {m_cur : Mem 64} {s : AVM.State} {R_frame : Mem 64 → Prop}
    {idxArg : Arg K i32} {args : Tup (Arg K) as} {k : TFlat rs}
    {PostC : Post bs} {ExC : XPost} {dIdx : Arg Val i32} {dargs : Tup (Arg Val) as}
    (hrc : s.retCount = info.retCount.toNat) (hstk : s.stk = stk0)
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + QbeToRB64.sizeRo ctx.toDepth (.callTable tbl bs idxArg args k) ≤
      info.entry.toNat + info.codeLen.toNat)
    (hdep : vs.length = ctx.depth)
    (hreq : vs.length + max (as.length + argImmCost idxArg) bs.length ≤ info.numSlots.toNat)
    (hflen : s.frame.length = info.numSlots.toNat) (hrel : EnvRel vs s.frame)
    (hmem : FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_cur s.mem)
    (hct : ctx.ctTable = collectFnsCallTables (M.fns.map fnToTFlatFn))
    (hiArg : denoteArg vs idxArg = some dIdx) (hargs : denoteArgs vs args = some dargs)
    (htg : tbl.targets[dIdx.val.toNat]? = some f)
    (hcode : RB64CodeAtRo R s.pc ctx (.callTable tbl bs idxArg args k))
    (hfAny : (M.fns.map Fn.sig).any (SigEntry.beq (f, as, bs)) = true)
    (hctMem : (tbl, as, bs) ∈ ctx.ctTable)
    (hΓ : Γ_sub f as bs (vals dargs) m_cur PostC ExC)
    (hExFalse : ∀ g cs xs m', ExC g cs xs m' → False) :
    ∃ (rets : Tup Val bs) (m_ret m_mid : Mem 64) (postFrame : List UInt64) (kSteps : Nat),
      PostC rets m_ret ∧
      FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_ret m_mid ∧
      postFrame.length = info.numSlots.toNat ∧ EnvRel (pushTup rets vs) postFrame ∧
      RB64CodeAtRo R (s.pc + as.length + argImmCost idxArg + 1) (ctx.pushDepth bs.length) k ∧
      RB64.ReachIn R kSteps s
        { s with
          pc := s.pc + as.length + argImmCost idxArg + 1
          frame := postFrame
          mem := m_mid } := by
  obtain ⟨cIdx, calleeFn, calleeInfo, ha, hb, hnameC, _, hfnCIdx, hpfnsC, hrunCallee⟩ :=
    hDirect f as bs (vals dargs) m_cur PostC ExC hΓ hExFalse
  rcases lookupFn_eq_lookupFnIdx M f as bs hfAny with ⟨idxL, fnL, _, hfnLIdx, _, hluIdx, _, _, _⟩
  have hidxEq : cIdx = idxL := nodup_getElem?_inj (compileModuleRo_namesNodup hc)
    (by rw [List.getElem?_map, hfnCIdx]; exact congrArg some hnameC)
    (by rw [List.getElem?_map, hfnLIdx]
        exact congrArg some (lookupFnIdx_name_eq M hfnLIdx hluIdx))
  subst idxL
  rcases lookupCallTableIdx_of_mem hctMem with ⟨tblIdx, hluTbl, _, hctGet⟩
  rw [hct] at hctGet
  rcases compileModuleRo_callTables_eq hc with ⟨hRcts, hRcts32⟩
  rcases resolveCallTables_getElem? hctGet htg hluIdx with ⟨tblArr, hgetArr, hgetEntry⟩
  rw [← hRcts] at hgetArr
  have htbl32 : tblIdx < 2 ^ 32 :=
    Nat.lt_trans (Array.getElem?_eq_some_iff.mp hgetArr).1 hRcts32
  have huTbl : (UInt32.ofNat tblIdx).toNat = tblIdx := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt htbl32]
  obtain ⟨huFn, harEq, hrcEq⟩ := callee_info_eq_ro hc hfnCIdx hpfnsC
  have hca := rb64CodeAtRo_callTable hcode
  dsimp only at hca
  rw [hluTbl, ← hdep, rb64_emitArgsTo_length, rb64_materializeArg_length] at hca
  dsimp only at hca
  rcases hca with ⟨hpreArgs, hpreIdx, hcallGet, hkCode⟩
  obtain ⟨midFrame, _, hrPre, hmidLen, hmidRel, hmidIdxVal, harU16, hrcU16, hreadArgs⟩ :=
    rb64_call_prep_mat_ro h65 hreq hflen hrel hpreArgs hpreIdx hargs hiArg ha hb harEq hrcEq
  let sMid : AVM.State := { s with pc := s.pc + as.length + argImmCost idxArg, frame := midFrame }
  have hstepCall : RB64.ReachIn R 1 sMid
      { pc := calleeInfo.entry.toNat
        frame := AVM.initFrame calleeInfo.numSlots.toNat (encTup (ha ▸ vals dargs))
        retCount := calleeInfo.retCount.toNat
        mem := s.mem
        stk := ⟨s.pc + as.length + argImmCost idxArg + 1, midFrame, s.retCount,
          UInt16.ofNat vs.length⟩ :: stk0 } := by
    have ⟨hvNat, _⟩ := encVal_i32_toNat_ro dIdx.val
    have hidxNat : (AVM.frameGet sMid.frame
        (QbeToRB64.materializeArg vs.length (vs.length + as.length) idxArg).2.1).toNat =
        dIdx.val.toNat := by
      dsimp only [sMid]; rw [hmidIdxVal, hvNat]
    have hst := RB64.step_of_codeAt_bcallt (s := sMid) hcallGet
      (by rw [hidxNat]; exact dIdx.val.isLt) (by rw [huTbl]; exact hgetArr)
      (by rw [hidxNat]; exact hgetEntry) (by rw [huFn]; exact hpfnsC) harU16 hrcU16
    rw [hreadArgs, show sMid.stk = stk0 from hstk] at hst; exact RB64.reachIn_step hst
  have hposK := rb64_sizeRo_pos (ctx.toDepth.pushDepth bs.length) k
  change s.pc + (as.length + argImmCost idxArg + 1 +
    QbeToRB64.sizeRo (ctx.toDepth.pushDepth bs.length) k) ≤ _ at hhi
  have hhi' : s.pc + as.length + argImmCost idxArg + 1 +
      QbeToRB64.sizeRo (ctx.toDepth.pushDepth bs.length) k ≤
      info.entry.toNat + info.codeLen.toNat := by
    rwa [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at hhi
  exact rb64_call_finish_ro hc hfns hslab hslab32 h65 hbud hfbHi hfb16 hsum ha hrc hstk hmem
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hreq) hmidLen hmidRel
    (nat_le_add_r (nat_le_add_r (nat_le_add_r hlo)))
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hposK) hhi') hrPre hstepCall hkCode hrunCallee

private theorem rb64RoLblRel_group_push {R : RB64.Prog} {info : RB64.FnInfo} {roMem : Mem 64}
    {spLo frameBase slab spCur : Nat} {R_frame : Mem 64 → Prop} {rs : List Ty}
    {sig : List (List Ty)} {RetGoal : Tup Val rs → Mem 64 → Prop}
    {stk0 : List AVM.SavedFrame} {vs : List ((t : Ty) × Val t)}
    {ls_d : List ((ts : List Ty) × Cont ts)} {ctx : RoCtx} {pc : Nat}
    {bodies : TBlocks rs sig} {k : TFlat rs}
    (hlbl : RB64RoLblRel R info roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs ls_d
      ctx.lbls)
    (hlo : info.entry.toNat ≤ pc)
    (hhi : pc + QbeToRB64.sizeRo (rb64GroupInnerCtxRo pc ctx bodies k).toDepth k +
        QbeToRB64.sizeBlocksRo (rb64GroupInnerCtxRo pc ctx bodies k).toDepth bodies ≤
      info.entry.toNat + info.codeLen.toNat)
    (hdep : vs.length = ctx.depth) :
    let ctx' := rb64GroupInnerCtxRo pc ctx bodies k
    let dctx' := ctx'.toDepth
    let startPc := pc + QbeToRB64.sizeRo dctx' k
    let Js := mkGroupJsRo R info roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs dctx'
      bodies startPc
    RB64RoLblRel R info roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs
      (pushTup Js ls_d) ctx'.lbls := by
  let ctx' := rb64GroupInnerCtxRo pc ctx bodies k
  have hto := rb64GroupInnerCtxRo_toDepth pc ctx bodies k
  let dctx' := ctx'.toDepth
  let startPc := pc + QbeToRB64.sizeRo dctx' k
  let Js := mkGroupJsRo R info roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs dctx'
    bodies startPc
  have hpApp := pushTup_append Js ls_d
  have hcApp : ctx'.lbls =
      QbeToRB64.collectGroupLblsRo dctx' vs.length bodies startPc [] ++ ctx.lbls := by
    dsimp only [dctx', startPc]
    rw [hto, hdep]
    dsimp only [ctx', rb64GroupInnerCtxRo]
    exact rb64_collectGroupLblsRo_append _ ctx.depth bodies _ ctx.lbls
  have hlen1 : (pushTup Js []).length = sig.length :=
    pushTup_mkGroupJsRo_length R info roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs
      dctx' bodies startPc
  have hlen2 : (QbeToRB64.collectGroupLblsRo dctx' vs.length bodies startPc []).length =
      sig.length := by
    simpa using rb64_collectGroupLblsRo_length dctx' vs.length bodies startPc []
  change RB64RoLblRel R info roMem spLo frameBase slab spCur R_frame RetGoal stk0 vs
    (pushTup Js ls_d) ctx'.lbls
  rw [hpApp, hcApp]
  refine ⟨by rw [List.length_append, List.length_append, hlen1, hlen2, hlbl.1], fun j hj => ?_⟩
  rw [List.length_append, hlen1] at hj
  by_cases hlt : j < sig.length
  · obtain ⟨ent, lbl, hg1, hg2, hok⟩ := mkGroupJsRo_lblRel_prefix R info roMem spLo frameBase
      slab spCur R_frame RetGoal stk0 vs dctx' bodies startPc (nat_le_add_r hlo) hhi j hlt
    exact ⟨ent, lbl,
      by rw [List.getElem?_append_left (hlen1.symm ▸ hlt)]; exact hg1,
      by rw [List.getElem?_append_left (hlen2.symm ▸ hlt)]; exact hg2, hok⟩
  · have hge : sig.length ≤ j := Nat.le_of_not_lt hlt
    have hsubLt : j - sig.length < ls_d.length := Nat.sub_lt_left_of_lt_add hge hj
    obtain ⟨ent, lbl, hg1, hg2, hok⟩ := hlbl.2 (j - sig.length) hsubLt
    exact ⟨ent, lbl,
      by rw [List.getElem?_append_right (hlen1.symm ▸ hge), hlen1]; exact hg1,
      by rw [List.getElem?_append_right (hlen2.symm ▸ hge), hlen2]; exact hg2, hok⟩

private theorem rb64RoLblRel_stackalloc_done {R : RB64.Prog} {info : RB64.FnInfo} {roMem : Mem 64}
    {spLo frameBase slab spNext : Nat} {R_frame' : Mem 64 → Prop} {rs ts : List Ty}
    {RetGoal : Tup Val rs → Mem 64 → Prop} {stk0 : List AVM.SavedFrame}
    {vs : List ((t : Ty) × Val t)} {p : BitVec 64} {donePc depth : Nat}
    (doneC : Cont ts)
    (hdep : vs.length = depth)
    (hlo : info.entry.toNat ≤ donePc) (hhi : donePc < info.entry.toNat + info.codeLen.toNat)
    (hJ : ∀ (vargs : Tup Val ts) (m_jmp : Mem 64) (s_jmp : AVM.State),
      doneC vargs m_jmp → s_jmp.pc = donePc → s_jmp.retCount = info.retCount.toNat →
      s_jmp.stk = stk0 → s_jmp.frame.length = info.numSlots.toNat →
      EnvRel (pushTup vargs vs) s_jmp.frame →
      FrameMemInvRo roMem spLo frameBase slab spNext R_frame' m_jmp s_jmp.mem →
      ∃ rets m_end, RetGoal rets m_end ∧ RB64SimCont R s_jmp rets m_end) :
    RB64RoLblRel R info roMem spLo frameBase slab spNext R_frame' RetGoal stk0
      (⟨i64, p⟩ :: vs) [⟨ts, doneC⟩] [⟨donePc, depth, ts.length⟩] := by
  refine ⟨rfl, fun j hj => ?_⟩
  have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  subst hj0
  exact ⟨⟨ts, doneC⟩, ⟨donePc, depth, ts.length⟩, rfl, rfl,
    vs, [⟨i64, p⟩], rfl, hdep.symm, rfl, hlo, hhi, hJ⟩

private theorem rb64_step_bnez_var_ro {R : RB64.Prog} {s : AVM.State}
    {vs : List ((t : Ty) × Val t)} {i tgtPc : Nat} {b : Bool}
    (hbrGet : R.code[s.pc]? = some (.bnez (slotOf vs.length i) (UInt32.ofNat tgtPc)))
    (hrel : EnvRel vs s.frame) (h65 : vs.length < 65536)
    (hevc : evalArg vs (Arg.var (t := .bool) i) = some b) (htgt32 : tgtPc < 2 ^ 32) :
    RB64.ReachIn R 1 s { s with pc := if b then tgtPc else s.pc + 1 } := by
  have hl := envRel_lookupV hrel h65 hevc
  have htgt : (UInt32.ofNat tgtPc).toNat = tgtPc := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt htgt32]
  have hst := RB64.step_of_codeAt_bnez hbrGet
  cases b with
  | true =>
    have hne1 : (encVal (t := .bool) true != 0) = true := by decide
    simp only [hl, hne1, ↓reduceIte, htgt] at hst
    exact RB64.reachIn_step hst
  | false =>
    have heq0 : (encVal (t := .bool) false != 0) = false := by decide
    simp only [hl, heq0, Bool.false_eq_true, ↓reduceIte] at hst
    exact RB64.reachIn_step hst

private theorem rb64_simCont_ret_ro {R : RB64.Prog} {info : RB64.FnInfo} {roMem : Mem 64}
    {spLo frameBase slab spCur : Nat} {R_frame : Mem 64 → Prop} {rs : List Ty}
    {ro : RoState} {Γ_sub : Env} {Ψ : CodeSpecEnv} {Q : Post rs} {X : XPost}
    {RetGoal : Tup Val rs → Mem 64 → Prop} {vs : List ((t : Ty) × Val t)}
    {ls_d : List ((ts : List Ty) × Cont ts)} {ctx : RoCtx} {m_cur : Mem 64} {s : AVM.State}
    {vs' : Tup (Arg K) rs}
    (hwfr : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536)
    (hRet : ∀ r m_c m_f, Q r m_c →
      FrameMemInvRo roMem spLo frameBase slab spCur R_frame m_c m_f → RetGoal r m_f)
    (hrc : s.retCount = info.retCount.toNat) (hrcLen : info.retCount.toNat = rs.length)
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + QbeToRB64.sizeRo ctx.toDepth (.ret vs') ≤ info.entry.toNat + info.codeLen.toNat)
    (hdep : vs.length = ctx.depth)
    (hreq : QbeToRB64.reqSlotsTFlatRo ctx.toDepth (.ret vs') ≤ info.numSlots.toNat)
    (hflen : s.frame.length = info.numSlots.toNat) (hrel : EnvRel vs s.frame)
    (hmem : FrameMemInvRo roMem spLo frameBase slab spCur R_frame m_cur s.mem)
    (hcode : RB64CodeAtRo R s.pc ctx (.ret vs'))
    (hwp : wpRoInd ro Γ_sub Ψ Q X (denote Val Cont (.ret vs') vs ls_d) m_cur) :
    ∃ rets m_end, RetGoal rets m_end ∧ RB64SimCont R s rets m_end := by
  dsimp only [denote] at hwp
  cases hvs' : denoteArgs vs vs' with
  | none => rw [hvs'] at hwp; exact False.elim hwp
  | some dargs =>
    rw [hvs'] at hwp; dsimp only [wpRoInd] at hwp
    have hev := evalArgs_of_denoteArgs hvs'
    change RB64.CodeSliceAt R.code s.pc (emitRet ctx.depth vs') at hcode
    change s.pc + sizeRet vs' ≤ info.entry.toNat + info.codeLen.toNat at hhi
    change ctx.depth + rs.length ≤ info.numSlots.toNat at hreq
    rw [← hdep] at hcode hreq
    have hlenRet := rb64_emitRet_length vs.length vs'
    have hret := RB64.emitRet_sound hwfr h65 s vs vs' (vals dargs) hcode hlo
      (hlenRet.symm ▸ hhi) hrel hreq hflen (hrc.trans hrcLen) hev
    have hsim : RB64SimCont R s (vals dargs) s.mem := by
      dsimp only [RB64SimCont]
      cases hstk' : s.stk with
      | nil => exact ⟨_, hret.1 hstk'⟩
      | cons saved rest => exact ⟨_, hret.2 saved rest hstk'⟩
    exact ⟨vals dargs, s.mem, hRet (vals dargs) m_cur s.mem hwp hmem, hsim⟩

private theorem rb64_step_let_ro {R : RB64.Prog} {info : RB64.FnInfo} {rs ts : List Ty}
    {ro : RoState} {Γ_sub : Env} {Ψ : CodeSpecEnv} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls_d : List ((ts : List Ty) × Cont ts)} {ctx : RoCtx}
    {m_cur : Mem 64} {s : AVM.State} {op : Op K ts} {k : TFlat rs}
    (hwfr : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + QbeToRB64.sizeRo ctx.toDepth (.let_ op k) ≤
      info.entry.toNat + info.codeLen.toNat)
    (hdep : vs.length = ctx.depth)
    (hreq : QbeToRB64.reqSlotsTFlatRo ctx.toDepth (.let_ op k) ≤ info.numSlots.toNat)
    (hflen : s.frame.length = info.numSlots.toNat) (hrel : EnvRel vs s.frame)
    (hcode : RB64CodeAtRo R s.pc ctx (.let_ op k))
    (hsup : opCodeFiSupported op.code = true)
    (hwp : wpRoInd ro Γ_sub Ψ Q X (denote Val Cont (.let_ op k) vs ls_d) m_cur) :
    ∃ (r : Tup Val ts) (frame' : List UInt64) (n : Nat),
      RB64.ReachIn R n s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length op).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ EnvRel (pushTup r vs) frame' ∧
      RB64CodeAtRo R (s.pc + (QbeToRB64.emitOp vs.length op).length) (ctx.pushDepth ts.length) k ∧
      s.pc + (QbeToRB64.emitOp vs.length op).length +
        QbeToRB64.sizeRo (ctx.pushDepth ts.length).toDepth k ≤
        info.entry.toNat + info.codeLen.toNat ∧
      QbeToRB64.reqSlotsTFlatRo (ctx.pushDepth ts.length).toDepth k ≤ info.numSlots.toNat ∧
      wpRoInd ro Γ_sub Ψ Q X (denote Val Cont k (pushTup r vs) ls_d) m_cur := by
  dsimp only [denote] at hwp
  cases hargs : denoteArgs vs op.args with
  | none => rw [hargs] at hwp; exact False.elim hwp
  | some dargs =>
    rw [hargs] at hwp; dsimp only [wpRoInd] at hwp
    rcases OpCode.eval?_of_wp op.code (vals dargs) hwp with ⟨r, hevalOp, hwpK⟩
    have heval : evalOp vs op = some r := by
      dsimp only [evalOp]; rw [evalArgs_of_denoteArgs hargs]; exact hevalOp
    change s.pc + (sizeOp op + QbeToRB64.sizeRo (ctx.toDepth.pushDepth ts.length) k) ≤ _ at hhi
    change max (opReqSlots ctx.depth op)
      (QbeToRB64.reqSlotsTFlatRo (ctx.toDepth.pushDepth ts.length) k) ≤ _ at hreq
    have hca := rb64CodeAtRo_let hcode; rw [← hdep] at hca
    have hlenOp := rb64_emitOp_length vs.length op
    have hhi' := nat_add_assoc_le hhi
    rcases RB64.emitOp_sound hwfr h65 s vs op r hsup hca.1 hlo
      (hlenOp.symm ▸ nat_add_le_l hhi')
      hrel (by rw [hdep]; exact Nat.le_trans (Nat.le_max_left _ _) hreq) hflen heval with
      ⟨frame', hrOp, hflen', _, hrel', _⟩
    exact ⟨r, frame', _, hrOp, hflen', hrel', hca.2,
      by rw [hlenOp, roCtx_pushDepth_toDepth]; exact hhi',
      by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq, hwpK⟩

private theorem rb64_step_load_ro {R : RB64.Prog} {info : RB64.FnInfo} {ro : RoState}
    {spLo frameBase slab spCur : Nat} {R_frame : Mem 64 → Prop} {rs : List Ty} {t : Ty}
    {Γ_sub : Env} {Ψ : CodeSpecEnv} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls_d : List ((ts : List Ty) × Cont ts)} {ctx : RoCtx}
    {m_cur : Mem 64} {s : AVM.State} {a : Arg K i64} {k : TFlat rs}
    (hwfr : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + QbeToRB64.sizeRo ctx.toDepth (.load t a k) ≤
      info.entry.toNat + info.codeLen.toNat)
    (hdep : vs.length = ctx.depth)
    (hreq : QbeToRB64.reqSlotsTFlatRo ctx.toDepth (.load t a k) ≤ info.numSlots.toNat)
    (hflen : s.frame.length = info.numSlots.toNat) (hrel : EnvRel vs s.frame)
    (hmem : FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_cur s.mem)
    (hcode : RB64CodeAtRo R s.pc ctx (.load t a k))
    (hsup : tyFiMemSupported t = true)
    (hwp : wpRoInd ro Γ_sub Ψ Q X (denote Val Cont (.load t a k) vs ls_d) m_cur) :
    ∃ (v : Val t) (frame' : List UInt64) (n : Nat),
      RB64.ReachIn R n s
        { s with pc := s.pc + (QbeToRB64.emitLoad vs.length t a).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ EnvRel (⟨t, v⟩ :: vs) frame' ∧
      RB64CodeAtRo R (s.pc + (QbeToRB64.emitLoad vs.length t a).length) (ctx.pushDepth 1) k ∧
      s.pc + (QbeToRB64.emitLoad vs.length t a).length +
        QbeToRB64.sizeRo (ctx.pushDepth 1).toDepth k ≤ info.entry.toNat + info.codeLen.toNat ∧
      QbeToRB64.reqSlotsTFlatRo (ctx.pushDepth 1).toDepth k ≤ info.numSlots.toNat ∧
      wpRoInd ro Γ_sub Ψ Q X (denote Val Cont k (⟨t, v⟩ :: vs) ls_d) m_cur := by
  dsimp only [denote] at hwp
  cases ha : denoteArg vs a with
  | none => rw [ha] at hwp; exact False.elim hwp
  | some da =>
    rw [ha] at hwp; dsimp only [wpRoInd] at hwp
    rcases hwp with ⟨v, hld, hwpK⟩
    change s.pc + (sizeLoad t a + QbeToRB64.sizeRo (ctx.toDepth.pushDepth 1) k) ≤ _ at hhi
    change max (ctx.depth + 1)
      (QbeToRB64.reqSlotsTFlatRo (ctx.toDepth.pushDepth 1) k) ≤ _ at hreq
    have hca := rb64CodeAtRo_load hcode; rw [← hdep] at hca
    have hlenLd := rb64_emitLoad_length vs.length t a
    have hhi' := nat_add_assoc_le hhi
    rcases RB64.emitLoad_sound hwfr h65 s vs t a da.val v hsup hca.1 hlo
      (hlenLd.symm ▸ nat_add_le_l hhi') hrel
      (by rw [hdep]; exact Nat.le_trans (Nat.le_max_left _ _) hreq) hflen
      (evalArg_of_denoteArg ha) (frameMemInvRo_loadVal hmem hld) with
      ⟨frame', hrLd, hflen', hrel', _⟩
    exact ⟨v, frame', _, hrLd, hflen', hrel', hca.2,
      by rw [hlenLd, roCtx_pushDepth_toDepth]; exact hhi',
      by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq, hwpK⟩

private theorem rb64_step_store_ro {R : RB64.Prog} {info : RB64.FnInfo} {ro : RoState}
    {spLo frameBase slab spCur : Nat} {R_frame : Mem 64 → Prop} {rs : List Ty} {t : Ty}
    {Γ_sub : Env} {Ψ : CodeSpecEnv} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls_d : List ((ts : List Ty) × Cont ts)} {ctx : RoCtx}
    {m_cur : Mem 64} {s : AVM.State} {v : Arg K t} {a : Arg K i64} {k : TFlat rs}
    (hwfr : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + QbeToRB64.sizeRo ctx.toDepth (.store v a k) ≤
      info.entry.toNat + info.codeLen.toNat)
    (hdep : vs.length = ctx.depth)
    (hreq : QbeToRB64.reqSlotsTFlatRo ctx.toDepth (.store v a k) ≤ info.numSlots.toNat)
    (hflen : s.frame.length = info.numSlots.toNat) (hrel : EnvRel vs s.frame)
    (hmem : FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_cur s.mem)
    (hcode : RB64CodeAtRo R s.pc ctx (.store v a k))
    (hsup : tyFiMemSupported t = true)
    (hwp : wpRoInd ro Γ_sub Ψ Q X (denote Val Cont (.store v a k) vs ls_d) m_cur) :
    ∃ (dv : Val t) (da : Val i64) (frame' : List UInt64) (n : Nat),
      RB64.ReachIn R n s
        { s with
          pc := s.pc + (QbeToRB64.emitStore vs.length v a).length
          frame := frame'
          mem := storeMem s.mem t da dv } ∧
      frame'.length = info.numSlots.toNat ∧ EnvRel vs frame' ∧
      FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame
        (storeMem m_cur t da dv) (storeMem s.mem t da dv) ∧
      RB64CodeAtRo R (s.pc + (QbeToRB64.emitStore vs.length v a).length) ctx k ∧
      s.pc + (QbeToRB64.emitStore vs.length v a).length + QbeToRB64.sizeRo ctx.toDepth k ≤
        info.entry.toNat + info.codeLen.toNat ∧
      QbeToRB64.reqSlotsTFlatRo ctx.toDepth k ≤ info.numSlots.toNat ∧
      wpRoInd ro Γ_sub Ψ Q X (denote Val Cont k vs ls_d) (storeMem m_cur t da dv) := by
  dsimp only [denote] at hwp
  cases hv : denoteArg vs v with
  | none => rw [hv] at hwp; exact False.elim hwp
  | some dv =>
    cases ha : denoteArg vs a with
    | none => rw [hv, ha] at hwp; exact False.elim hwp
    | some da =>
      rw [hv, ha] at hwp; dsimp only [wpRoInd] at hwp
      rcases hwp with ⟨hok, hwpK⟩
      obtain ⟨⟨li, hliTot⟩, hmem'⟩ := frameMemInvRo_store dv.val hmem hok
      change s.pc + (sizeStore v a + QbeToRB64.sizeRo ctx.toDepth k) ≤ _ at hhi
      change max (ctx.depth + 2)
        (QbeToRB64.reqSlotsTFlatRo ctx.toDepth k) ≤ _ at hreq
      have hca := rb64CodeAtRo_store hcode; rw [← hdep] at hca
      have hlenSt := rb64_emitStore_length vs.length v a
      have hhi' := nat_add_assoc_le hhi
      rcases RB64.emitStore_sound hwfr h65 s vs v a dv.val da.val hsup hca.1 hlo
        (hlenSt.symm ▸ nat_add_le_l hhi')
        hrel (by rw [hdep]; exact Nat.le_trans (Nat.le_max_left _ _) hreq) hflen
        (evalArg_of_denoteArg hv) (evalArg_of_denoteArg ha)
        (propext ⟨fun _ => rfl, fun _ => ⟨li, hliTot⟩⟩) with ⟨frame', hrSt, hflen', hrel', _⟩
      exact ⟨dv.val, da.val, frame', _, hrSt, hflen', hrel', hmem', hca.2,
        hlenSt.symm ▸ hhi', Nat.le_trans (Nat.le_max_right _ _) hreq, hwpK⟩

/-! ## 4. Main Mutual `wpRoInd` Simulation (`tflatRo_wpRoInd_simCont`) -/

private theorem rb64_wfRange_of_prog_wf_ro {R : RB64.Prog} (hwf : R.wf = true)
    {idx : Nat} {info : RB64.FnInfo} (hget : R.fns[idx]? = some info) :
    RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true := by
  have hwf2 := Array.all_eq_true.mp ((Bool.and_eq_true _ _).mp hwf).2
  have hlt : idx < R.fns.size := (Array.getElem?_eq_some_iff.mp hget).1
  have hinf : R.fns[idx]'hlt = info := (Array.getElem?_eq_some_iff.mp hget).2
  exact ((Bool.and_eq_true _ _).mp (hinf ▸ hwf2 idx hlt)).2

private theorem rb64_step_stackalloc_prep_ro {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {fnIdx spLo frameBase slab spCur allocSz align : Nat}
    {info : RB64.FnInfo} (hfns : R.fns[fnIdx]? = some info)
    (hslab : R.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab)) (hslab32 : slab < 2 ^ 32)
    (h65 : info.numSlots.toNat < 65536) (hfbHi : frameBase + slab ≤ spInit.toNat)
    (hfb16 : frameBase % 16 = 0) {stk0 : List AVM.SavedFrame}
    (hsum : slab + sumStackBytesNat R.fns R.fnStackBytes (stk0.map (·.pc)) =
      spInit.toNat - frameBase)
    {rs ts : List Ty} {vs : List ((t : Ty) × Val t)} {ctx : RoCtx}
    {m_cur : Mem 64} {s : AVM.State} {R_frame : Mem 64 → Prop}
    {body : TFlat rs} {k : TFlat rs}
    (hmax : tflatMaxStackBytes spCur (.stackalloc allocSz align ts body k) ≤ slab)
    (hstk : s.stk = stk0) (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + QbeToRB64.sizeRo ctx.toDepth (.stackalloc allocSz align ts body k) ≤
      info.entry.toNat + info.codeLen.toNat)
    (hdep : vs.length = ctx.depth)
    (hreq : QbeToRB64.reqSlotsTFlatRo ctx.toDepth (.stackalloc allocSz align ts body k) ≤
      info.numSlots.toNat)
    (hflen : s.frame.length = info.numSlots.toNat) (hrel : EnvRel vs s.frame)
    (hmem : FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_cur s.mem)
    (hso : ctx.stackOff = spCur)
    (hcode : RB64CodeAtRo R s.pc ctx (.stackalloc allocSz align ts body k))
    (hok : StackAllocOk allocSz align) :
    let relOff := stackAlignUp spCur align
    let spNext := relOff + allocSz
    let p : BitVec 64 := BitVec.ofNat 64 (frameBase + relOff)
    let R_pad : Mem 64 → Prop := region (BitVec.ofNat 64 (frameBase + spCur)) (relOff - spCur)
    let bodyDctx : DepthCtx := { depth := ctx.depth + 1, lbls := [ctx.depth] }
    let donePc := s.pc + 1 + QbeToRB64.sizeRo bodyDctx body
    let bodyCtx : RoCtx :=
      { ctx with
        depth := ctx.depth + 1
        lbls := [⟨donePc, ctx.depth, ts.length⟩]
        stackOff := spNext }
    ∃ (bs : List UInt8) (m_all : Mem 64),
      aligned p align ∧ bs.length = allocSz ∧ (bs.At p).inter ro.mem = ∅ ∧
      (Eq m_cur ⋆ bytes p bs) m_all ∧
      FrameMemInvRo ro.mem spLo frameBase slab spNext (R_pad ⋆ R_frame) m_all s.mem ∧
      (∀ m_out m' m_s',
        (Eq m' ⋆ region p allocSz) m_out →
        FrameMemInvRo ro.mem spLo frameBase slab spNext (R_pad ⋆ R_frame) m_out m_s' →
        FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m' m_s') ∧
      tflatMaxStackBytes spNext body ≤ slab ∧ tflatMaxStackBytes spCur k ≤ slab ∧
      RB64.ReachIn R 1 s
        { s with
          pc := s.pc + 1
          frame := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal (t := i64) p) } ∧
      (AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal (t := i64) p)).length =
        info.numSlots.toNat ∧
      EnvRel (⟨i64, p⟩ :: vs)
        (AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal (t := i64) p)) ∧
      RB64CodeAtRo R (s.pc + 1) bodyCtx body ∧
      RB64CodeAtRo R donePc (ctx.pushDepth ts.length) k ∧
      donePc + QbeToRB64.sizeRo (ctx.pushDepth ts.length).toDepth k ≤
        info.entry.toNat + info.codeLen.toNat ∧
      donePc < info.entry.toNat + info.codeLen.toNat ∧
      QbeToRB64.reqSlotsTFlatRo bodyDctx body ≤ info.numSlots.toNat ∧
      QbeToRB64.reqSlotsTFlatRo (ctx.pushDepth ts.length).toDepth k ≤ info.numSlots.toNat := by
  dsimp only
  let relOff := stackAlignUp spCur align
  let spNext := relOff + allocSz
  let bodyDctx : DepthCtx := { depth := ctx.depth + 1, lbls := [ctx.depth] }
  let donePc := s.pc + 1 + QbeToRB64.sizeRo bodyDctx body
  let bodyCtx : RoCtx :=
    { ctx with
      depth := ctx.depth + 1
      lbls := [⟨donePc, ctx.depth, ts.length⟩]
      stackOff := spNext }
  have hmaxBody : tflatMaxStackBytes spNext body ≤ slab := Nat.le_trans (Nat.le_max_left _ _) hmax
  have hmaxK : tflatMaxStackBytes spCur k ≤ slab := Nat.le_trans (Nat.le_max_right _ _) hmax
  have hnextLe : spNext ≤ slab := Nat.le_trans (tflatMaxStackBytes_ge spNext body) hmaxBody
  have hfb64 : frameBase + slab < 2 ^ 64 := Nat.lt_of_le_of_lt hfbHi spInit.toBitVec.isLt
  obtain ⟨bs, m_all, hpAlign, hbsLen, hdisjRo, hmAllSep, hmemBody, hreclaim⟩ :=
    frameMemInvRo_stackalloc hfb64 hfb16 hok hnextLe hmem
  have hca := rb64CodeAtRo_stackalloc hcode
  dsimp only at hca; rw [hso, ← hdep] at hca
  rcases hca with ⟨hsaGet, hcBody, hcK⟩
  change s.pc + (1 + QbeToRB64.sizeRo bodyDctx body +
    QbeToRB64.sizeRo (ctx.toDepth.pushDepth ts.length) k) ≤ _ at hhi
  have hhiDone : donePc + QbeToRB64.sizeRo (ctx.toDepth.pushDepth ts.length) k ≤
      info.entry.toNat + info.codeLen.toNat := by
    change s.pc + 1 + QbeToRB64.sizeRo bodyDctx body + _ ≤ _
    rwa [← Nat.add_assoc, ← Nat.add_assoc] at hhi
  have hposK := rb64_sizeRo_pos (ctx.toDepth.pushDepth ts.length) k
  have hdoneLt : donePc < info.entry.toNat + info.codeLen.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hposK) hhiDone
  have hpcLt : s.pc < info.entry.toNat + info.codeLen.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self s.pc) (Nat.le_add_right _ _))
      (Nat.le_of_lt hdoneLt)
  change max (ctx.depth + 1) (max (QbeToRB64.reqSlotsTFlatRo bodyDctx body)
    (QbeToRB64.reqSlotsTFlatRo (ctx.toDepth.pushDepth ts.length) k)) ≤ _ at hreq
  obtain ⟨hrSa, hflen1, hrel1⟩ := rb64_step_stackAddr_one hc hfns hslab hslab32 h65 hfbHi
    (nat_add_le_l hnextLe) hsum hstk hlo hpcLt
    (by rw [hdep]; exact Nat.le_trans (Nat.le_max_left _ _) hreq) hflen hrel hsaGet
  have hreqBody : QbeToRB64.reqSlotsTFlatRo bodyDctx body ≤ info.numSlots.toNat :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hreq)
  have hreqK : QbeToRB64.reqSlotsTFlatRo (ctx.pushDepth ts.length).toDepth k ≤
      info.numSlots.toNat := by
    rw [roCtx_pushDepth_toDepth]
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hreq)
  refine ⟨bs, m_all, hpAlign, hbsLen, hdisjRo, hmAllSep, hmemBody, hreclaim, hmaxBody, hmaxK,
    hrSa, hflen1, hrel1, ?_, ?_, ?_, hdoneLt, hreqBody, hreqK⟩
  · simpa only [bodyCtx, donePc, bodyDctx, spNext, relOff, ← hdep] using hcBody
  · simpa only [donePc, bodyDctx, ← hdep] using hcK
  · rwa [roCtx_pushDepth_toDepth]

mutual
private theorem tflatRo_wpRoInd_simCont {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {roTable : List RoEntry} {Γ_sub : Env} {Ψ : CodeSpecEnv}
    {fnIdx spLo slab : Nat} {info : RB64.FnInfo}
    (hRoAgree : RoLayoutAgree M ro roTable roBase)
    (hfns : R.fns[fnIdx]? = some info)
    (hslab : R.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab))
    (hslab32 : slab < 2 ^ 32)
    (hwfr : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true)
    (h32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32) (h65 : info.numSlots.toNat < 65536)
    (hDirect : DirectEnvSoundRo R M ro spLo spInit Γ_sub fnIdx)
    (hInd : IndEnvSoundRo R M ro spLo spInit Ψ fnIdx) {rs : List Ty} :
    (tf : TFlat rs) → (frameBase spCur : Nat) → (R_frame : Mem 64 → Prop) →
    (Q : Post rs) → (X : XPost) → (RetGoal : Tup Val rs → Mem 64 → Prop) →
    (stk0 : List AVM.SavedFrame) → (vs : List ((t : Ty) × Val t)) →
    (ls_d : List ((ts : List Ty) × Cont ts)) → (ctx : RoCtx) → (m_cur : Mem 64) → (s : AVM.State) →
    (∀ g cs xs m', X g cs xs m' → False) →
    (∀ r m_c m_f, Q r m_c → FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_c m_f →
      RetGoal r m_f) →
    spLo + prefixStackBytes R.fnStackBytes fnIdx ≤ frameBase →
    frameBase + slab ≤ spInit.toNat → frameBase % 16 = 0 →
    slab + sumStackBytesNat R.fns R.fnStackBytes (stk0.map (·.pc)) = spInit.toNat - frameBase →
    tflatMaxStackBytes spCur tf ≤ slab →
    s.retCount = info.retCount.toNat → info.retCount.toNat = rs.length → s.stk = stk0 →
    info.entry.toNat ≤ s.pc →
    s.pc + QbeToRB64.sizeRo ctx.toDepth tf ≤ info.entry.toNat + info.codeLen.toNat →
    vs.length = ctx.depth → QbeToRB64.reqSlotsTFlatRo ctx.toDepth tf ≤ info.numSlots.toNat →
    s.frame.length = info.numSlots.toNat → EnvRel vs s.frame →
    FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_cur s.mem →
    RB64RoLblRel R info ro.mem spLo frameBase slab spCur R_frame RetGoal stk0 vs ls_d ctx.lbls →
    ctx.fnTable = (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) →
    ctx.ctTable = collectFnsCallTables (M.fns.map fnToTFlatFn) →
    ctx.roTable = roTable → ctx.stackOff = spCur → RB64CodeAtRo R s.pc ctx tf →
    tflatFiRoSupported (M.fns.map Fn.sig) (M.fns.map Fn.name)
      (M.rodata.map RodataDef.name) tf = true →
    tflatCallTablesIn ctx.ctTable tf →
    wpRoInd ro Γ_sub Ψ Q X (denote Val Cont tf vs ls_d) m_cur →
    ∃ rets m_end, RetGoal rets m_end ∧ RB64SimCont R s rets m_end
  | .let_ (ts := ts) op k, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d, ctx,
      m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hreq, hflen, hrel, hmem, hlbl, hfnt, hct, hrt, hso, hcode, hsup, hctIn, hwp => by
    have hsup := (Bool.and_eq_true _ _).mp hsup
    obtain ⟨r, frame', _, hrOp, hflen', hrel', hcK, hhiK, hreqK, hwpK⟩ :=
      rb64_step_let_ro hwfr h65 hlo hhi hdep hreq hflen hrel hcode hsup.1 hwp
    obtain ⟨rets, m_end, hgoal, hsimK⟩ :=
      tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd k
        frameBase spCur R_frame Q X RetGoal stk0 (pushTup r vs) ls_d (ctx.pushDepth ts.length)
        m_cur { s with pc := s.pc + (QbeToRB64.emitOp vs.length op).length, frame := frame' }
        hX hRet hbud hfbHi hfb16 hsum hmax hrc hrcLen hstk (nat_le_add_r hlo) hhiK
        (by rw [pushTup_length, hdep]; rfl) hreqK
        hflen' hrel' hmem (rb64RoLblRel_pushTup r hlbl) hfnt hct hrt hso hcK hsup.2 hctIn hwpK
    exact ⟨rets, m_end, hgoal, rb64SimCont_of_reachIn hrOp rfl hsimK⟩
  | .roAddr sym k, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d, ctx,
      m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hreq, hflen, hrel, hmem, hlbl, hfnt, hct, hrt, hso, hcode, hsup, hctIn, hwp => by
    rcases hwp with ⟨p, hp, hwpK⟩
    rcases hRoAgree.roAddr_agree sym p hp with ⟨off, hluOff, _, hval⟩
    have hsup := (Bool.and_eq_true _ _).mp hsup
    change s.pc + (1 + QbeToRB64.sizeRo (ctx.toDepth.pushDepth 1) k) ≤ _ at hhi
    change max (ctx.depth + 1) (QbeToRB64.reqSlotsTFlatRo (ctx.toDepth.pushDepth 1) k) ≤ _ at hreq
    have hca := rb64CodeAtRo_roAddr hcode
    dsimp only at hca; rw [hrt, hluOff, ← hdep] at hca; dsimp only at hca
    obtain ⟨hr1, hflen1, hrel1⟩ := rb64_step_roAddr_one (R := R) (info := info) (p := p) h65
      (by rw [hdep]; exact Nat.le_trans (Nat.le_max_left _ _) hreq) hflen hrel hca.1
      (by rw [compileModuleRo_roBase hc]; exact hval)
    obtain ⟨rets, m_end, hgoal, hsimK⟩ :=
      tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd k
        frameBase spCur R_frame Q X RetGoal stk0 (⟨i64, p⟩ :: vs) ls_d (ctx.pushDepth 1) m_cur
        { s with
          pc := s.pc + 1
          frame := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal (t := i64) p) }
        hX hRet hbud hfbHi hfb16 hsum hmax hrc hrcLen hstk (nat_le_add_r hlo)
        (by rw [roCtx_pushDepth_toDepth]; exact nat_add_assoc_le hhi)
        (congrArg Nat.succ hdep)
        (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
        hflen1 hrel1 hmem (rb64RoLblRel_cons_vs (t := i64) p hlbl)
        hfnt hct hrt hso hca.2 hsup.2 hctIn hwpK
    exact ⟨rets, m_end, hgoal, rb64SimCont_of_reachIn hr1 rfl hsimK⟩
  | .fnAddr sym k, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d, ctx,
      m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hreq, hflen, hrel, hmem, hlbl, hfnt, hct, hrt, hso, hcode, hsup, hctIn, hwp => by
    rcases hwp with ⟨p, hp, hwpK⟩
    rcases hRoAgree.codeAddr_agree sym p hp with ⟨idx, _, hluIdx, hval⟩
    have hsup := (Bool.and_eq_true _ _).mp hsup
    change s.pc + (1 + QbeToRB64.sizeRo (ctx.toDepth.pushDepth 1) k) ≤ _ at hhi
    change max (ctx.depth + 1) (QbeToRB64.reqSlotsTFlatRo (ctx.toDepth.pushDepth 1) k) ≤ _ at hreq
    have hca := rb64CodeAtRo_fnAddr hcode
    dsimp only at hca; rw [hfnt, hluIdx, ← hdep] at hca; dsimp only at hca
    obtain ⟨hr1, hflen1, hrel1⟩ := rb64_step_fnAddr_one (R := R) (info := info) (p := p) h65
      (by rw [hdep]; exact Nat.le_trans (Nat.le_max_left _ _) hreq) hflen hrel hca.1 hval
    obtain ⟨rets, m_end, hgoal, hsimK⟩ :=
      tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd k
        frameBase spCur R_frame Q X RetGoal stk0 (⟨i64, p⟩ :: vs) ls_d (ctx.pushDepth 1) m_cur
        { s with
          pc := s.pc + 1
          frame := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal (t := i64) p) }
        hX hRet hbud hfbHi hfb16 hsum hmax hrc hrcLen hstk (nat_le_add_r hlo)
        (by rw [roCtx_pushDepth_toDepth]; exact nat_add_assoc_le hhi)
        (congrArg Nat.succ hdep)
        (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
        hflen1 hrel1 hmem (rb64RoLblRel_cons_vs (t := i64) p hlbl)
        hfnt hct hrt hso hca.2 hsup.2 hctIn hwpK
    exact ⟨rets, m_end, hgoal, rb64SimCont_of_reachIn hr1 rfl hsimK⟩
  | .load t a k, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d, ctx,
      m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hreq, hflen, hrel, hmem, hlbl, hfnt, hct, hrt, hso, hcode, hsup, hctIn, hwp => by
    have hsup := (Bool.and_eq_true _ _).mp hsup
    obtain ⟨v, frame', _, hrLd, hflen', hrel', hcK, hhiK, hreqK, hwpK⟩ :=
      rb64_step_load_ro hwfr h65 hlo hhi hdep hreq hflen hrel hmem hcode hsup.1 hwp
    obtain ⟨rets, m_end, hgoal, hsimK⟩ :=
      tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd k
        frameBase spCur R_frame Q X RetGoal stk0 (⟨t, v⟩ :: vs) ls_d (ctx.pushDepth 1) m_cur
        { s with pc := s.pc + (QbeToRB64.emitLoad vs.length t a).length, frame := frame' }
        hX hRet hbud hfbHi hfb16 hsum hmax hrc hrcLen hstk (nat_le_add_r hlo) hhiK
        (congrArg Nat.succ hdep) hreqK
        hflen' hrel' hmem (rb64RoLblRel_cons_vs v hlbl) hfnt hct hrt hso hcK hsup.2 hctIn hwpK
    exact ⟨rets, m_end, hgoal, rb64SimCont_of_reachIn hrLd rfl hsimK⟩
  | .store (t := t) v a k, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d, ctx,
      m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hreq, hflen, hrel, hmem, hlbl, hfnt, hct, hrt, hso, hcode, hsup, hctIn, hwp => by
    have hsup := (Bool.and_eq_true _ _).mp hsup
    obtain ⟨dv, da, frame', _, hrSt, hflen', hrel', hmem', hcK, hhiK, hreqK, hwpK⟩ :=
      rb64_step_store_ro hwfr h65 hlo hhi hdep hreq hflen hrel hmem hcode hsup.1 hwp
    obtain ⟨rets, m_end, hgoal, hsimK⟩ :=
      tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd k
        frameBase spCur R_frame Q X RetGoal stk0 vs ls_d ctx (storeMem m_cur t da dv)
        { s with
          pc := s.pc + (QbeToRB64.emitStore vs.length v a).length
          frame := frame'
          mem := storeMem s.mem t da dv }
        hX hRet hbud hfbHi hfb16 hsum hmax hrc hrcLen hstk (nat_le_add_r hlo) hhiK
        hdep hreqK hflen' hrel' hmem' hlbl hfnt hct hrt hso hcK hsup.2 hctIn hwpK
    exact ⟨rets, m_end, hgoal, rb64SimCont_of_reachIn hrSt rfl hsimK⟩
  | .call f (as := as) bs args k hint, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d,
      ctx, m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hreq, hflen, hrel, hmem, hlbl, hfnt, hct, hrt, hso, hcode, hsup, hctIn, hwp => by
    dsimp only [denote] at hwp
    cases hargs : denoteArgs vs args with
    | none => rw [hargs] at hwp; exact False.elim hwp
    | some dargs =>
      rw [hargs] at hwp; dsimp only [wpRoInd] at hwp
      rcases hwp with ⟨PostC, ExC, hΓ, hPost, hEx⟩
      have hExFalse : ∀ g cs xs m', ExC g cs xs m' → False := fun g cs xs m' he =>
        hX g cs xs m' (hEx g cs xs m' he)
      have hsup := (Bool.and_eq_true _ _).mp hsup
      change max (ctx.depth + max as.length bs.length)
        (QbeToRB64.reqSlotsTFlatRo (ctx.toDepth.pushDepth bs.length) k) ≤ _ at hreq
      have hreqC : vs.length + max as.length bs.length ≤ info.numSlots.toNat := by
        rw [hdep]; exact Nat.le_trans (Nat.le_max_left _ _) hreq
      obtain ⟨rets, m_ret, m_mid, postFrame, _, hPostRet, hmemMid, hpostLenF, hpostRel,
          hkCode, hrAll⟩ :=
        rb64_simCont_call_ro hc hfns hslab hslab32 h65 hDirect hbud hfbHi hfb16 hsum
          hrc hstk hlo hhi hdep hreqC hflen hrel hmem hfnt hargs hcode hsup.1 hΓ hExFalse
      change s.pc + (as.length + 1 +
        QbeToRB64.sizeRo (ctx.toDepth.pushDepth bs.length) k) ≤ _ at hhi
      obtain ⟨retsFin, m_end, hgoal, hsimK⟩ :=
        tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd k
          frameBase spCur R_frame Q X RetGoal stk0 (pushTup rets vs) ls_d (ctx.pushDepth bs.length)
          m_ret { s with pc := s.pc + as.length + 1, frame := postFrame, mem := m_mid }
          hX hRet hbud hfbHi hfb16 hsum hmax hrc hrcLen hstk (nat_le_add_r (nat_le_add_r hlo))
          (by rw [roCtx_pushDepth_toDepth]; rwa [← Nat.add_assoc, ← Nat.add_assoc] at hhi)
          (by rw [pushTup_length, hdep]; rfl)
          (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
          hpostLenF hpostRel hmemMid (rb64RoLblRel_pushTup rets hlbl) hfnt hct hrt hso
          hkCode hsup.2 hctIn (hPost rets m_ret hPostRet)
      exact ⟨retsFin, m_end, hgoal, rb64SimCont_of_reachIn hrAll rfl hsimK⟩
  | .callTable tbl (as := as) bs idxArg args k, frameBase, spCur, R_frame, Q, X, RetGoal, stk0,
      vs, ls_d, ctx, m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo,
      hhi, hdep, hreq, hflen, hrel, hmem, hlbl, hfnt, hct, hrt, hso, hcode, hsup, hctIn, hwp => by
    dsimp only [denote] at hwp
    cases hiArg : denoteArg vs idxArg with
    | none => rw [hiArg] at hwp; exact False.elim hwp
    | some dIdx =>
      cases hargs : denoteArgs vs args with
      | none => rw [hiArg, hargs] at hwp; exact False.elim hwp
      | some dargs =>
        rw [hiArg, hargs] at hwp; dsimp only [wpRoInd] at hwp
        rcases hwp with ⟨f, htg, PostC, ExC, hΓ, hPost, hEx⟩
        have hExFalse : ∀ g cs xs m', ExC g cs xs m' → False := fun g cs xs m' he =>
          hX g cs xs m' (hEx g cs xs m' he)
        have hsup := (Bool.and_eq_true _ _).mp hsup
        have hsup1 := (Bool.and_eq_true _ _).mp hsup.1
        change max (ctx.depth + max (as.length + argImmCost idxArg) bs.length)
          (QbeToRB64.reqSlotsTFlatRo (ctx.toDepth.pushDepth bs.length) k) ≤ _ at hreq
        have hreqC : vs.length + max (as.length + argImmCost idxArg) bs.length ≤
            info.numSlots.toNat := by
          rw [hdep]; exact Nat.le_trans (Nat.le_max_left _ _) hreq
        have hfAny : (M.fns.map Fn.sig).any (SigEntry.beq (f, as, bs)) = true :=
          List.all_eq_true.mp hsup1.2 f (List.mem_of_getElem? htg)
        obtain ⟨rets, m_ret, m_mid, postFrame, _, hPostRet, hmemMid, hpostLenF, hpostRel,
            hkCode, hrAll⟩ :=
          rb64_simCont_callTable_ro hc hfns hslab hslab32 h65 hDirect hbud hfbHi hfb16 hsum
            hrc hstk hlo hhi hdep hreqC hflen hrel hmem hct hiArg hargs htg hcode hfAny
            hctIn.1 hΓ hExFalse
        change s.pc + (as.length + argImmCost idxArg + 1 +
          QbeToRB64.sizeRo (ctx.toDepth.pushDepth bs.length) k) ≤ _ at hhi
        obtain ⟨retsFin, m_end, hgoal, hsimK⟩ :=
          tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd k
            frameBase spCur R_frame Q X RetGoal stk0 (pushTup rets vs) ls_d
            (ctx.pushDepth bs.length) m_ret
            { s with
              pc := s.pc + as.length + argImmCost idxArg + 1
              frame := postFrame
              mem := m_mid }
            hX hRet hbud hfbHi hfb16 hsum hmax hrc hrcLen hstk
            (nat_le_add_r (nat_le_add_r (nat_le_add_r hlo)))
            (by rw [roCtx_pushDepth_toDepth]
                rwa [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at hhi)
            (by rw [pushTup_length, hdep]; rfl)
            (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
            hpostLenF hpostRel hmemMid (rb64RoLblRel_pushTup rets hlbl) hfnt hct hrt hso
            hkCode hsup.2 hctIn.2 (hPost rets m_ret hPostRet)
        exact ⟨retsFin, m_end, hgoal, rb64SimCont_of_reachIn hrAll rfl hsimK⟩
  | .callInd fnArg (as := as) bs args k, frameBase, spCur, R_frame, Q, X, RetGoal, stk0,
      vs, ls_d, ctx, m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo,
      hhi, hdep, hreq, hflen, hrel, hmem, hlbl, hfnt, hct, hrt, hso, hcode, hsup, hctIn, hwp => by
    dsimp only [denote] at hwp
    cases hfnA : denoteArg vs fnArg with
    | none => rw [hfnA] at hwp; exact False.elim hwp
    | some dFn =>
      cases hargs : denoteArgs vs args with
      | none => rw [hfnA, hargs] at hwp; exact False.elim hwp
      | some dargs =>
        rw [hfnA, hargs] at hwp; dsimp only [wpRoInd] at hwp
        rcases hwp with ⟨PostC, ExC, hΨ, hPost, hEx⟩
        have hExFalse : ∀ g cs xs m', ExC g cs xs m' → False := fun g cs xs m' he =>
          hX g cs xs m' (hEx g cs xs m' he)
        have hsup := (Bool.and_eq_true _ _).mp hsup
        change max (ctx.depth + max (as.length + argImmCost fnArg) bs.length)
          (QbeToRB64.reqSlotsTFlatRo (ctx.toDepth.pushDepth bs.length) k) ≤ _ at hreq
        have hreqC : vs.length + max (as.length + argImmCost fnArg) bs.length ≤
            info.numSlots.toNat := by
          rw [hdep]; exact Nat.le_trans (Nat.le_max_left _ _) hreq
        obtain ⟨rets, m_ret, m_mid, postFrame, _, hPostRet, hmemMid, hpostLenF, hpostRel,
            hkCode, hrCall⟩ :=
          rb64_simCont_callInd_ro hc hfns hslab hslab32 h65 hInd hbud hfbHi hfb16 hsum
            hrc hstk hlo hhi hdep hreqC hflen hrel hmem hfnA hargs hcode hΨ hExFalse
        change s.pc + (as.length + argImmCost fnArg + 1 +
          QbeToRB64.sizeRo (ctx.toDepth.pushDepth bs.length) k) ≤ _ at hhi
        obtain ⟨retsFin, m_end, hgoal, hsimK⟩ :=
          tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd k
            frameBase spCur R_frame Q X RetGoal stk0 (pushTup rets vs) ls_d
            (ctx.pushDepth bs.length) m_ret
            { s with
              pc := s.pc + as.length + argImmCost fnArg + 1
              frame := postFrame
              mem := m_mid }
            hX hRet hbud hfbHi hfb16 hsum hmax hrc hrcLen hstk
            (nat_le_add_r (nat_le_add_r (nat_le_add_r hlo)))
            (by rw [roCtx_pushDepth_toDepth]
                rwa [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at hhi)
            (by rw [pushTup_length, hdep]; rfl)
            (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
            hpostLenF hpostRel hmemMid (rb64RoLblRel_pushTup rets hlbl) hfnt hct hrt hso
            hkCode hsup.2 hctIn (hPost rets m_ret hPostRet)
        exact ⟨retsFin, m_end, hgoal, rb64SimCont_of_reachIn hrCall rfl hsimK⟩
  | .stackalloc allocSz align ts body k, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d,
      ctx, m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hreq, hflen, hrel, hmem, hlbl, hfnt, hct, hrt, hso, hcode, hsup, hctIn, hwp => by
    rcases hwp with ⟨hok, hbodyAll⟩
    have hsup := (Bool.and_eq_true _ _).mp hsup
    have hsup1 := (Bool.and_eq_true _ _).mp hsup.1
    let relOff := stackAlignUp spCur align; let spNext := relOff + allocSz
    let p : BitVec 64 := BitVec.ofNat 64 (frameBase + relOff)
    let R_pad : Mem 64 → Prop := region (BitVec.ofNat 64 (frameBase + spCur)) (relOff - spCur)
    let bodyDctx : DepthCtx := { depth := ctx.depth + 1, lbls := [ctx.depth] }
    let donePc := s.pc + 1 + QbeToRB64.sizeRo bodyDctx body
    let bodyCtx : RoCtx :=
      { ctx with
        depth := ctx.depth + 1
        lbls := [⟨donePc, ctx.depth, ts.length⟩]
        stackOff := spNext }
    obtain ⟨bs, m_all, hpAlign, hbsLen, hdisjRo, hmAllSep, hmemBody, hreclaim, hmaxBody, hmaxK,
        hrSa, hflen1, hrel1, hcBody, hcK, hhiDone, hdoneLt, hreqBody, hreqK⟩ :=
      rb64_step_stackalloc_prep_ro hc hfns hslab hslab32 h65 hfbHi hfb16 hsum
        hmax hstk hlo hhi hdep hreq hflen hrel hmem hso hcode hok
    let doneC : Cont ts := fun res m_out =>
      ∀ s_done : AVM.State, s_done.pc = donePc → s_done.retCount = info.retCount.toNat →
        s_done.stk = stk0 → s_done.frame.length = info.numSlots.toNat →
        EnvRel (pushTup res vs) s_done.frame →
        FrameMemInvRo ro.mem spLo frameBase slab spNext (R_pad ⋆ R_frame) m_out s_done.mem →
        ∃ rets m_end, RetGoal rets m_end ∧ RB64SimCont R s_done rets m_end
    have hdoneLo : info.entry.toNat ≤ donePc := nat_le_add_r (nat_le_add_r hlo)
    have hdoneOk : ∀ res m_out, (∃ m', (Eq m' ⋆ region p allocSz) m_out ∧
          wpRoInd ro Γ_sub Ψ Q X (denote Val Cont k (pushTup res vs) ls_d) m') →
        doneC res m_out := by
      rintro res m_out ⟨m', hmOut, hwpK⟩ s_done hpcD hrcD hstkD hflenD hrelD hinvD
      exact tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd k
        frameBase spCur R_frame Q X RetGoal stk0 (pushTup res vs) ls_d (ctx.pushDepth ts.length)
        m' s_done hX hRet hbud hfbHi hfb16 hsum hmaxK hrcD hrcLen hstkD
        (hpcD ▸ hdoneLo) (hpcD ▸ hhiDone) (by rw [pushTup_length, hdep]; rfl) hreqK
        hflenD hrelD (hreclaim m_out m' s_done.mem hmOut hinvD) (rb64RoLblRel_pushTup res hlbl)
        hfnt hct hrt hso (hpcD ▸ hcK) hsup.2 hctIn.2 hwpK
    have hwpBody := hbodyAll p bs hpAlign hbsLen hdisjRo m_all hmAllSep doneC hdoneOk
    have hlblBody : RB64RoLblRel R info ro.mem spLo frameBase slab spNext (R_pad ⋆ R_frame)
        RetGoal stk0 (⟨i64, p⟩ :: vs) [⟨ts, doneC⟩] [⟨donePc, ctx.depth, ts.length⟩] :=
      rb64RoLblRel_stackalloc_done doneC hdep hdoneLo hdoneLt (fun _ _ s_jmp hJ => hJ s_jmp)
    have hXBody : ∀ g cs xs m_out, (X g cs xs ⋆ region p allocSz) m_out → False :=
      fun g cs xs _ hsep => let ⟨m1, _, _, _, hx, _⟩ := sep_iff.mp hsep; hX g cs xs m1 hx
    have hRetBody : ∀ r m_out m_f, (∃ m', (Eq m' ⋆ region p allocSz) m_out ∧ Q r m') →
        FrameMemInvRo ro.mem spLo frameBase slab spNext (R_pad ⋆ R_frame) m_out m_f →
        RetGoal r m_f :=
      fun r m_out m_f ⟨m', hmOut, hq⟩ hinvOut =>
        hRet r m' m_f hq (hreclaim m_out m' m_f hmOut hinvOut)
    obtain ⟨rets, m_end, hgoal, hsimBody⟩ :=
      tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd body
        frameBase spNext (R_pad ⋆ R_frame)
        (fun r m_out => ∃ m', (Eq m' ⋆ region p allocSz) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p allocSz) m_out)
        RetGoal stk0 (⟨i64, p⟩ :: vs) [⟨ts, doneC⟩] bodyCtx m_all
        { s with
          pc := s.pc + 1
          frame := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal (t := i64) p) }
        hXBody hRetBody hbud hfbHi hfb16 hsum hmaxBody hrc hrcLen hstk (nat_le_add_r hlo)
        (Nat.le_of_lt hdoneLt) (congrArg Nat.succ hdep) hreqBody
        hflen1 hrel1 hmemBody hlblBody hfnt hct hrt rfl hcBody hsup1.2 hctIn.1 hwpBody
    exact ⟨rets, m_end, hgoal, rb64SimCont_of_reachIn hrSa rfl hsimBody⟩
  | .jnz c t e, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d, ctx,
      m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hreq, hflen, hrel, hmem, hlbl, hfnt, hct, hrt, hso, hcode, hsup, hctIn, hwp => by
    dsimp only [denote] at hwp
    cases hcArg : denoteArg vs c with
    | none => rw [hcArg] at hwp; exact False.elim hwp
    | some dc =>
      rw [hcArg] at hwp; dsimp only [wpRoInd] at hwp
      have hevc := evalArg_of_denoteArg hcArg
      obtain ⟨hsupT, hsupE⟩ := (Bool.and_eq_true _ _).mp hsup
      have hmaxT := Nat.le_trans (Nat.le_max_left _ _) hmax
      have hmaxE := Nat.le_trans (Nat.le_max_right _ _) hmax
      cases c with
      | imm b =>
        dsimp only [denoteArg] at hcArg; injection hcArg with hdc; subst hdc
        cases b
        · exact tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd e
            frameBase spCur R_frame Q X RetGoal stk0 vs ls_d ctx m_cur s hX hRet hbud hfbHi hfb16
            hsum hmaxE hrc hrcLen hstk hlo hhi hdep hreq hflen hrel hmem hlbl hfnt hct hrt hso
            (rb64CodeAtRo_jnz_imm_false hcode) hsupE hctIn.2 (hwp.2 rfl)
        · exact tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd t
            frameBase spCur R_frame Q X RetGoal stk0 vs ls_d ctx m_cur s hX hRet hbud hfbHi hfb16
            hsum hmaxT hrc hrcLen hstk hlo hhi hdep hreq hflen hrel hmem hlbl hfnt hct hrt hso
            (rb64CodeAtRo_jnz_imm_true hcode) hsupT hctIn.1 (hwp.1 rfl)
      | var i =>
        change s.pc + (1 + QbeToRB64.sizeRo ctx.toDepth e + QbeToRB64.sizeRo ctx.toDepth t) ≤ _
          at hhi
        change max ctx.depth (max (QbeToRB64.reqSlotsTFlatRo ctx.toDepth e)
          (QbeToRB64.reqSlotsTFlatRo ctx.toDepth t)) ≤ _ at hreq
        have hreqE := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hreq)
        have hreqT := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hreq)
        have hdepLe : vs.length ≤ info.numSlots.toNat := by
          rw [hdep]; exact Nat.le_trans (Nat.le_max_left _ _) hreq
        have hca := rb64CodeAtRo_jnz_var hcode
        dsimp only at hca
        rcases hca with ⟨hbrGet, hcE, hcT⟩; rw [← hdep] at hbrGet
        have hhiT : s.pc + 1 + QbeToRB64.sizeRo ctx.toDepth e + QbeToRB64.sizeRo ctx.toDepth t ≤
            info.entry.toNat + info.codeLen.toNat := by
          rwa [← Nat.add_assoc, ← Nat.add_assoc] at hhi
        have hhiE : s.pc + 1 + QbeToRB64.sizeRo ctx.toDepth e ≤
            info.entry.toNat + info.codeLen.toNat := nat_add_le_l hhiT
        have hrBr := rb64_step_bnez_var_ro hbrGet hrel (Nat.lt_of_le_of_lt hdepLe h65) hevc
          (Nat.lt_of_le_of_lt hhiE h32)
        cases hb : dc.val
        · have hrE : RB64.ReachIn R 1 s { s with pc := s.pc + 1 } := by simpa [hb] using hrBr
          obtain ⟨rets, m_end, hgoal, hsimE⟩ :=
            tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd e
              frameBase spCur R_frame Q X RetGoal stk0 vs ls_d ctx m_cur { s with pc := s.pc + 1 }
              hX hRet hbud hfbHi hfb16 hsum hmaxE hrc hrcLen hstk (nat_le_add_r hlo)
              hhiE hdep hreqE hflen hrel hmem hlbl hfnt hct hrt hso
              hcE hsupE hctIn.2 (hwp.2 hb)
          exact ⟨rets, m_end, hgoal, rb64SimCont_of_reachIn hrE rfl hsimE⟩
        · have hrT : RB64.ReachIn R 1 s
              { s with pc := s.pc + 1 + QbeToRB64.sizeRo ctx.toDepth e } := by
            simpa [hb] using hrBr
          obtain ⟨rets, m_end, hgoal, hsimT⟩ :=
            tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd t
              frameBase spCur R_frame Q X RetGoal stk0 vs ls_d ctx m_cur
              { s with pc := s.pc + 1 + QbeToRB64.sizeRo ctx.toDepth e }
              hX hRet hbud hfbHi hfb16 hsum hmaxT hrc hrcLen hstk (nat_le_add_r (nat_le_add_r hlo))
              hhiT hdep hreqT hflen hrel hmem hlbl hfnt hct hrt hso
              hcT hsupT hctIn.1 (hwp.1 hb)
          exact ⟨rets, m_end, hgoal, rb64SimCont_of_reachIn hrT rfl hsimT⟩
  | .jump j args, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hrc, _, hstk, _, _, hdep, hreq, hflen, hrel, hmem, hlbl, _, _, _, _, hcode, _, _, hwp =>
    rb64_simCont_jump_ro h32 h65 hrc hstk hdep hreq hflen hrel hmem hlbl hcode hwp
  | .ret vs', _, _, _, _, _, _, _, _, _, _, _, _, _, hRet, _, _, _, _, _,
      hrc, hrcLen, _, hlo, hhi, hdep, hreq, hflen, hrel, hmem, _, _, _, _, _, hcode, _, _, hwp =>
    rb64_simCont_ret_ro hwfr h65 hRet hrc hrcLen hlo hhi hdep hreq hflen hrel hmem hcode hwp
  | .exit f args, _, _, _, _, _, _, _, vs, _, _, m_cur, _, hX, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwp => by
    dsimp only [denote] at hwp
    cases hargs : denoteArgs vs args with
    | none => rw [hargs] at hwp; exact False.elim hwp
    | some dargs => rw [hargs] at hwp; exact False.elim (hX f _ (vals dargs) m_cur hwp)
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwp => False.elim hwp
  | .group (sig := sig) bodies k, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d,
      ctx, m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hreq, hflen, hrel, hmem, hlbl, hfnt, hct, hrt, hso, hcode, hsup, hctIn, hwp => by
    have hsup := (Bool.and_eq_true _ _).mp hsup
    let ctx' := rb64GroupInnerCtxRo s.pc ctx bodies k
    have hto := rb64GroupInnerCtxRo_toDepth s.pc ctx bodies k
    change s.pc + (QbeToRB64.sizeRo
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig ctx.toDepth.lbls } k +
      QbeToRB64.sizeBlocksRo
        { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig ctx.toDepth.lbls }
        bodies) ≤ _ at hhi
    change max (QbeToRB64.reqSlotsTFlatRo
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig ctx.toDepth.lbls } k)
      (QbeToRB64.reqSlotsTBlocksRo
        { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig ctx.toDepth.lbls }
        bodies) ≤ _ at hreq
    have hca := rb64CodeAtRo_group hcode
    dsimp only at hca
    rcases hca with ⟨hcK, hcBlocks⟩
    let startPc := s.pc + QbeToRB64.sizeRo ctx'.toDepth k
    have hhi' : startPc + QbeToRB64.sizeBlocksRo ctx'.toDepth bodies ≤
        info.entry.toNat + info.codeLen.toNat := by
      dsimp only [startPc]; rw [hto]; exact nat_add_assoc_le hhi
    let Js := mkGroupJsRo R info ro.mem spLo frameBase slab spCur R_frame RetGoal stk0 vs
      ctx'.toDepth bodies startPc
    have hlbl' := rb64RoLblRel_group_push hlbl hlo hhi' hdep
    have hclosed := tblocksRo_wpRoInd_closed hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect
      hInd bodies frameBase spCur R_frame Q X RetGoal stk0 vs (pushTup Js ls_d) ctx' startPc
      hX hRet hbud hfbHi hfb16 hsum (Nat.le_trans (Nat.le_max_left _ _) hmax) hrcLen
      (nat_le_add_r hlo) hhi' hdep
      (by rw [hto]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
      hlbl' hfnt hct hrt hso hcBlocks hsup.1 hctIn.1 rfl
    exact tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd k
      frameBase spCur R_frame Q X RetGoal stk0 vs (pushTup Js ls_d) ctx' m_cur s
      hX hRet hbud hfbHi hfb16 hsum (Nat.le_trans (Nat.le_max_right _ _) hmax) hrc hrcLen hstk
      hlo (nat_add_le_l hhi') hdep (by rw [hto]; exact Nat.le_trans (Nat.le_max_left _ _) hreq)
      hflen hrel hmem hlbl' hfnt hct hrt hso hcK hsup.2 hctIn.2 (hwp Js hclosed)

private theorem tblocksRo_wpRoInd_closed {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {roTable : List RoEntry} {Γ_sub : Env} {Ψ : CodeSpecEnv}
    {fnIdx spLo slab : Nat} {info : RB64.FnInfo}
    (hRoAgree : RoLayoutAgree M ro roTable roBase)
    (hfns : R.fns[fnIdx]? = some info)
    (hslab : R.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab))
    (hslab32 : slab < 2 ^ 32)
    (hwfr : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true)
    (h32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32)
    (h65 : info.numSlots.toNat < 65536)
    (hDirect : DirectEnvSoundRo R M ro spLo spInit Γ_sub fnIdx)
    (hInd : IndEnvSoundRo R M ro spLo spInit Ψ fnIdx) {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (frameBase spCur : Nat) →
    (R_frame : Mem 64 → Prop) →
    (Q : Post rs) → (X : XPost) →
    (RetGoal : Tup Val rs → Mem 64 → Prop) →
    (stk0 : List AVM.SavedFrame) →
    (vs : List ((t : Ty) × Val t)) →
    (ls_d : List ((ts : List Ty) × Cont ts)) →
    (ctx' : RoCtx) → (curPc : Nat) →
    (∀ g cs xs m', X g cs xs m' → False) →
    (∀ r m_c m_f, Q r m_c → FrameMemInvRo ro.mem spLo frameBase slab spCur R_frame m_c m_f →
      RetGoal r m_f) →
    spLo + prefixStackBytes R.fnStackBytes fnIdx ≤ frameBase →
    frameBase + slab ≤ spInit.toNat →
    frameBase % 16 = 0 →
    slab + sumStackBytesNat R.fns R.fnStackBytes (stk0.map (·.pc)) = spInit.toNat - frameBase →
    tblocksMaxStackBytes spCur bodies ≤ slab →
    info.retCount.toNat = rs.length →
    info.entry.toNat ≤ curPc →
    curPc + QbeToRB64.sizeBlocksRo ctx'.toDepth bodies ≤ info.entry.toNat + info.codeLen.toNat →
    vs.length = ctx'.depth →
    QbeToRB64.reqSlotsTBlocksRo ctx'.toDepth bodies ≤ info.numSlots.toNat →
    RB64RoLblRel R info ro.mem spLo frameBase slab spCur R_frame RetGoal stk0 vs ls_d ctx'.lbls →
    ctx'.fnTable = (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) →
    ctx'.ctTable = collectFnsCallTables (M.fns.map fnToTFlatFn) →
    ctx'.roTable = roTable →
    ctx'.stackOff = spCur →
    RB64.CodeSliceAt R.code curPc (QbeToRB64.emitBlocksRo curPc ctx' bodies) →
    tblocksFiRoSupported (M.fns.map Fn.sig) (M.fns.map Fn.name)
      (M.rodata.map RodataDef.name) bodies = true →
    tblocksCallTablesIn ctx'.ctTable bodies →
    ∀ {dctx' : DepthCtx}, dctx' = ctx'.toDepth →
    ClosedRoInd ro Γ_sub Ψ Q X (denoteB Val Cont bodies vs ls_d)
      (mkGroupJsRo R info ro.mem spLo frameBase slab spCur R_frame RetGoal stk0 vs
        dctx' bodies curPc)
  | [], .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _ => trivial
  | ts :: _, .cons b bs, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d, ctx', curPc,
      hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrcLen, hlo, hhi, hdep, hreq, hlbl,
      hfnt, hct, hrt, hso, hcode, hsup, hctIn, _, hdctx => by
    subst hdctx
    have hsup := (Bool.and_eq_true _ _).mp hsup
    change curPc + (QbeToRB64.sizeRo (ctx'.toDepth.pushDepth ts.length) b +
      QbeToRB64.sizeBlocksRo ctx'.toDepth bs) ≤ _ at hhi
    change max (QbeToRB64.reqSlotsTFlatRo (ctx'.toDepth.pushDepth ts.length) b)
      (QbeToRB64.reqSlotsTBlocksRo ctx'.toDepth bs) ≤ _ at hreq
    change RB64.CodeSliceAt R.code curPc
      (QbeToRB64.emitRo curPc (ctx'.pushDepth ts.length) b ++
        QbeToRB64.emitBlocksRo
          (curPc + (QbeToRB64.emitRo curPc (ctx'.pushDepth ts.length) b).length)
          ctx' bs) at hcode
    have hbCode := rb64CodeSliceAt_append_left hcode
    have hbsCode := rb64CodeSliceAt_append_right hcode
    rw [rb64_emitRo_length, roCtx_pushDepth_toDepth] at hbsCode
    have hhi' := nat_add_assoc_le hhi
    refine ⟨?_, tblocksRo_wpRoInd_closed hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd
      bs frameBase spCur R_frame Q X RetGoal stk0 vs ls_d ctx'
      (curPc + QbeToRB64.sizeRo (ctx'.toDepth.pushDepth ts.length) b)
      hX hRet hbud hfbHi hfb16 hsum (Nat.le_trans (Nat.le_max_right _ _) hmax) hrcLen
      (nat_le_add_r hlo) hhi' hdep (Nat.le_trans (Nat.le_max_right _ _) hreq) hlbl
      hfnt hct hrt hso hbsCode hsup.2 hctIn.2 rfl⟩
    intro vargs m_jmp hwpB s_jmp hpcJ hrcJ hstkJ hflenJ hrelJ hmemJ
    exact tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab hslab32 hwfr h32 h65 hDirect hInd b
      frameBase spCur R_frame Q X RetGoal stk0 (pushTup vargs vs) ls_d (ctx'.pushDepth ts.length)
      m_jmp s_jmp hX hRet hbud hfbHi hfb16 hsum (Nat.le_trans (Nat.le_max_left _ _) hmax)
      hrcJ hrcLen hstkJ (hpcJ ▸ hlo)
      (by rw [hpcJ, roCtx_pushDepth_toDepth]; exact nat_add_le_l hhi')
      (by rw [pushTup_length, hdep]; rfl)
      (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_left _ _) hreq)
      hflenJ hrelJ hmemJ (rb64RoLblRel_pushTup vargs hlbl) hfnt hct hrt hso
      (hpcJ ▸ hbCode) hsup.1 hctIn.1 hwpB
end

/-- Per-function `wpRoInd` simulation lemma given sound direct (`Γ_sub`) and indirect (`Ψ`) callee
environments below `fnIdx`. -/
public theorem fnRo_wpRoInd_sim_of_envs {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {roTable : List RoEntry} {roSize : Nat} {Γ_sub : Env} {Ψ : CodeSpecEnv}
    {fnIdx spLo : Nat} {fn : Fn} {info : RB64.FnInfo}
    (hbuild : buildRoTable M.rodata = .ok (roTable, roSize))
    (hRoAgree : RoLayoutAgree M ro roTable roBase)
    (hfnMem : fn ∈ M.fns) (hfnIdx : M.fns[fnIdx]? = some fn) (hfns : R.fns[fnIdx]? = some info)
    (hDirect : DirectEnvSoundRo R M ro spLo spInit Γ_sub fnIdx)
    (hInd : IndEnvSoundRo R M ro spLo spInit Ψ fnIdx)
    {args : Tup Val fn.as} {m_cur : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hX : ∀ g cs xs m', X g cs xs m' → False)
    (hwp : wpRoInd ro Γ_sub Ψ Q X (denote Val Cont (reifyFunc fn.body) (pushTup args []) []) m_cur)
    {callerBase : Nat} {R_caller : Mem 64 → Prop} {s : AVM.State}
    (hbud : spLo + prefixStackBytes R.fnStackBytes (fnIdx + 1) ≤ callerBase)
    (hcbHi : callerBase ≤ spInit.toNat)
    (hcb16 : callerBase % 16 = 0)
    (hsum : sumStackBytesNat R.fns R.fnStackBytes (s.stk.map (·.pc)) = spInit.toNat - callerBase)
    (hpc : s.pc = info.entry.toNat)
    (hframe : s.frame = AVM.initFrame info.numSlots.toNat (encTup args))
    (hrc : s.retCount = info.retCount.toNat)
    (hmem : (Eq ro.mem ⋆ Eq m_cur ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller)
      s.mem) :
    ∃ (rets : Tup Val fn.rs) (m_ret m_end : Mem 64),
      Q rets m_ret ∧
      (Eq ro.mem ⋆ Eq m_ret ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller)
        m_end ∧
      RB64SimCont R s rets m_end := by
  rcases compileModuleRo_fn_info hc hfnMem with
    ⟨roTable', _, fnIdx', info', hro', hfnIdx', hfns', _, _, hslab', hslab32, hsup,
      hclenEq, _, h32, harEq, hrcEq, harLe, h65, hreqSlots, hcodeAt⟩
  have hidxEq : fnIdx = fnIdx' := nodup_getElem?_inj (compileModuleRo_namesNodup hc)
    (by rw [List.getElem?_map, hfnIdx]; rfl)
    (by rw [List.getElem?_map, hfnIdx']; rfl)
  subst fnIdx'
  have hinfoEq : info = info' := Option.some.inj (hfns.symm.trans hfns')
  subst info'
  have hrtEq : roTable' = roTable := by
    have h1 := hro'.symm.trans hbuild
    injection h1 with hp; exact congrArg Prod.fst hp
  subst roTable'
  let slab := fnStackSlabBytes (reifyFunc fn.body)
  have hslabGd : (R.fnStackBytes.getD fnIdx 0).toNat = slab := by
    rw [Array.getD_eq_getD_getElem?, hslab']; dsimp only [Option.getD]
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hslab32]
  have hprefStep : prefixStackBytes R.fnStackBytes (fnIdx + 1) =
      prefixStackBytes R.fnStackBytes fnIdx + slab := by
    dsimp only [prefixStackBytes]; rw [hslabGd]
  have hbudSub : spLo + prefixStackBytes R.fnStackBytes fnIdx + slab ≤ callerBase := by
    rwa [hprefStep, ← Nat.add_assoc] at hbud
  let frameBase := callerBase - slab
  have hslabLeCb : slab ≤ callerBase := nat_add_le_r hbudSub
  have hbudFb : spLo + prefixStackBytes R.fnStackBytes fnIdx ≤ frameBase :=
    Nat.le_sub_of_add_le hbudSub
  have hspLoLeFb : spLo ≤ frameBase := nat_add_le_l hbudFb
  have hfbAddSlab : frameBase + slab = callerBase := Nat.sub_add_cancel hslabLeCb
  have hfbMod : frameBase % 16 = 0 :=
    nat_sub_mod16 hcb16 (fnStackSlabBytes_mod16 (reifyFunc fn.body))
  have hsp64 : spInit.toNat < 2 ^ 64 := spInit.toBitVec.isLt
  have hregSplit : region (BitVec.ofNat 64 spLo) (callerBase - spLo) =
      (region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆
        region (BitVec.ofNat 64 (frameBase + 0)) (slab - 0)) := by
    have h1 : callerBase - spLo = (frameBase - spLo) + slab := by
      have h := nat_sub_eq_add_sub hspLoLeFb (Nat.sub_le callerBase slab)
      rwa [Nat.sub_sub_self hslabLeCb] at h
    have hle64 : spLo + (frameBase - spLo) + slab ≤ 2 ^ 64 := by
      rw [Nat.add_sub_cancel' hspLoLeFb, hfbAddSlab]
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt hcbHi hsp64)
    rw [h1, region_split_at_ro spLo (frameBase - spLo) slab hle64,
      Nat.add_sub_cancel' hspLoLeFb, Nat.add_zero, Nat.sub_zero]
  have hmemInv : FrameMemInvRo ro.mem spLo frameBase slab 0 R_caller m_cur s.mem := by
    unfold FrameMemInvRo
    rw [hregSplit] at hmem
    exact sep_cast hmem (by ac_rfl)
  have hwfR : R.wf = true := (compileModuleRo_wf hc).1
  have hwfr := rb64_wfRange_of_prog_wf_ro hwfR hfns
  have hflen : s.frame.length = info.numSlots.toNat := by
    rw [hframe, initFrame_length]
  have hrel : EnvRel (pushTup args []) s.frame := by
    rw [hframe]
    exact envRel_initFrame args (harEq ▸ harLe) h65
  let ctx0 : RoCtx :=
    { depth := fn.as.length, lbls := [],
      fnTable := M.fns.mapIdx fun idx g => (g.name, idx, g.as, g.rs),
      ctTable := collectFnsCallTables (M.fns.map fnToTFlatFn),
      roTable := roTable, stackOff := 0 }
  let RetGoal : Tup Val fn.rs → Mem 64 → Prop := fun r m_f =>
    ∃ m_ret, Q r m_ret ∧
      (Eq ro.mem ⋆ Eq m_ret ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller) m_f
  have hRetOk : ∀ r m_c m_f, Q r m_c →
      FrameMemInvRo ro.mem spLo frameBase slab 0 R_caller m_c m_f → RetGoal r m_f := by
    intro r m_c m_f hq hinv
    refine ⟨m_c, hq, ?_⟩
    unfold FrameMemInvRo at hinv
    rw [hregSplit]
    exact sep_cast hinv (by ac_rfl)
  have hlbl0 : RB64RoLblRel R info ro.mem spLo frameBase slab 0 R_caller RetGoal s.stk
      (pushTup args []) [] ctx0.lbls :=
    ⟨rfl, fun _ hj => by cases hj⟩
  have hsumFb : slab + sumStackBytesNat R.fns R.fnStackBytes (s.stk.map (·.pc)) =
      spInit.toNat - frameBase := by
    rw [hsum]; exact nat_sub_add_eq_sub_sub hslabLeCb hcbHi
  obtain ⟨rets, m_end, ⟨m_ret, hQ, hmemOut⟩, hsim⟩ :=
    tflatRo_wpRoInd_simCont hc hRoAgree hfns hslab' hslab32 hwfr h32 h65 hDirect hInd
      (reifyFunc fn.body) frameBase 0 R_caller Q X RetGoal s.stk (pushTup args []) [] ctx0 m_cur s
      hX hRetOk hbudFb (hfbAddSlab ▸ hcbHi) hfbMod
      hsumFb (fnStackSlabBytes_ge (reifyFunc fn.body)) hrc hrcEq rfl
      (hpc ▸ Nat.le_refl _)
      (by change s.pc +
            QbeToRB64.sizeRo { depth := fn.as.length, lbls := [] } (reifyFunc fn.body) ≤ _
          rw [hpc, ← hclenEq]; exact Nat.le_refl _)
      (by rw [pushTup_length, List.length_nil, Nat.zero_add]) hreqSlots hflen hrel
      hmemInv hlbl0 rfl rfl rfl rfl (hpc ▸ hcodeAt) hsup
      (collectFnsCallTables_in hfnMem) hwp
  exact ⟨rets, m_ret, m_end, hQ, hmemOut, hsim⟩

end LeanQbe.T.FastInterp.RB64
