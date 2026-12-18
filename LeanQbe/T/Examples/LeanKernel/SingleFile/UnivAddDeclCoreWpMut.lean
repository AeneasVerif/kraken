/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `AddConstFaithful` & `CleanUpdFaithful` (`UnivAddDeclCoreWpMut`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) discharge of:

1. **`AddConstFaithful` (`univAddDeclDen_addConst_step`, `univAddDeclDen_addConstFaithful`):**
   Full walk of `Env/ProofsEnvMut.lkEnvInsertCoreSpec` (`allowOw = 0#32`) on `univAddDeclDen`:
   extracts `LiveNameIn H name ci.name` from `LiveCInfoIn H declPtr ci`, handles both `cap = 0 → 16`
   and load-factor growth rehashes via `lkEnvRehashSpec_denEnv_step`, increments `name` and
   `declPtr` via `lkIncSpec_denEnv_step`, and installs the new slot via
   `lkEnvFindInsertSlot_set_props` into `univAddDeclDenEnv` for `lkenv.addConst ci = some lkenv'`.
2. **`CleanUpdFaithful` (`univAddDeclDen_setEntryClean_step`, `univAddDeclDen_cleanUpdFaithful`):**
   Unwraps `lk_env_update_clean_single` via `AddDeclCoreExtCompat` + `univAddDeclDenEnv_same_live`
   and `Env/Std3CleanCacheWp.lkEnvSetEntryCleanSpec` + `lkEnvSetEntryClean_preserves_slots_wf`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpMut leaked arch imports: {arch.toList}"

private theorem sep_here {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : ∃ F, (P ⋆ F) m :=
  ⟨emp, by rwa [sep_emp]⟩

private theorem sep_in_l {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, A m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hA, _⟩ := sep_iff.mp h
  obtain ⟨F, hF⟩ := k hA
  have t : ((P ⋆ F) ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hF, rfl⟩
  rw [sep_assoc] at t; exact ⟨F ⋆ Eq m2, t⟩

private theorem sep_in_r {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, B m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m :=
  sep_in_l (sep_comm A B ▸ h) k

local syntax "sep_pick " ident : tactic
local macro_rules
  | `(tactic| sep_pick $h) =>
    `(tactic| first
      | exact sep_here $h
      | (refine sep_in_r $h fun $h => ?_; sep_pick $h)
      | (refine sep_in_l $h fun $h => ?_; sep_pick $h))

private theorem lkEnvSlots_getElem_cells_m :
    ∀ (slots : List LkEnvSlot) (base : BitVec 64) (F : Mem 64 → Prop) (m : Mem 64),
      (lkEnvSlots base slots ⋆ F) m →
      ∀ (i : Nat) (hi : i < slots.length),
        let p := base + BitVec.ofNat 64 (i * 32)
        UpCell64 m p slots[i].name ∧ UpCell64 m (p + 8#64) slots[i].hash ∧
        UpCell64 m (p + 16#64) slots[i].cinfo ∧ UpCell64 m (p + 24#64) slots[i].state
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | s :: ss, base, F, m, hm, i, hi => by
    dsimp only [lkEnvSlots] at hm; rw [sep_assoc] at hm
    cases i with
    | zero =>
      dsimp only [LkEnvSlot.atPtr] at hm
      simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]
      exact ⟨by sep_pick hm, by sep_pick hm, by sep_pick hm, by sep_pick hm⟩
    | succ k =>
      rw [sep_comm (s.atPtr base), sep_assoc] at hm
      have ih := lkEnvSlots_getElem_cells_m ss (base + 32#64) (F ⋆ s.atPtr base) m hm k
        (Nat.lt_of_succ_lt_succ hi)
      have haddr : base + 32#64 + BitVec.ofNat 64 (k * 32) =
          base + BitVec.ofNat 64 ((k + 1) * 32) := by
        rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
          ← BitVec.ofNat_add]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; omega
      simpa [haddr] using ih

private theorem lkEnvSlots_det_m {base : BitVec 64} {s1 s2 : List LkEnvSlot}
    {F1 F2 : Mem 64 → Prop} {m : Mem 64} (hlen : s1.length = s2.length)
    (h1 : (lkEnvSlots base s1 ⋆ F1) m) (h2 : (lkEnvSlots base s2 ⋆ F2) m) : s1 = s2 := by
  apply List.ext_getElem hlen; intro i h1i h2i
  have g1 := lkEnvSlots_getElem_cells_m s1 base F1 m h1 i h1i
  have g2 := lkEnvSlots_getElem_cells_m s2 base F2 m h2 i h2i
  cases hs1 : s1[i] with | mk n1 h1' c1 st1 =>
  cases hs2 : s2[i] with | mk n2 h2' c2 st2 =>
  rw [hs1] at g1; rw [hs2] at g2; dsimp only at g1 g2
  rw [upCell64_det g1.1 g2.1, upCell64_det g1.2.1 g2.2.1,
    upCell64_det g1.2.2.1 g2.2.2.1, upCell64_det g1.2.2.2 g2.2.2.2]

private theorem lkEnvFullMem_det_m {p es1 cap1 len1 tombs1 ver1 up1 gen1
    es2 cap2 len2 tombs2 ver2 up2 gen2 : BitVec 64} {qi1 tl1 qi2 tl2 : BitVec 32}
    {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (lkEnvFullMem p es1 cap1 len1 tombs1 qi1 tl1 ver1 up1 gen1 ⋆ F1) m)
    (h2 : (lkEnvFullMem p es2 cap2 len2 tombs2 qi2 tl2 ver2 up2 gen2 ⋆ F2) m) :
    es1 = es2 ∧ cap1 = cap2 ∧ len1 = len2 ∧ tombs1 = tombs2 ∧ qi1 = qi2 ∧ tl1 = tl2 ∧
    ver1 = ver2 ∧ up1 = up2 ∧ gen1 = gen2 := by
  dsimp only [lkEnvFullMem, lkEnvStructMem] at h1 h2
  exact ⟨upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell32_det (by sep_pick h1) (by sep_pick h2),
    upCell32_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2)⟩

private theorem lkEnvCountUsed_lt_of_nonused :
    ∀ {xs : List LkEnvSlot} {i : Nat} (hi : i < xs.length),
      ((xs[i]'hi).state &&& 3#64) ≠ 1#64 → lkEnvCountUsed xs < xs.length
  | [], _, hi, _ => by cases hi
  | x :: xs, 0, _, hne => by
    simp only [List.getElem_cons_zero] at hne
    simp only [lkEnvCountUsed, List.countP_cons, beq_iff_eq, hne, ↓reduceIte, List.length_cons]
    have hle := List.countP_le_length
      (p := fun s : LkEnvSlot => (s.state &&& 3#64) == 1#64) (l := xs)
    omega
  | x :: xs, k + 1, hi, hne => by
    simp only [List.getElem_cons_succ] at hne
    have ih := lkEnvCountUsed_lt_of_nonused (Nat.lt_of_succ_lt_succ hi) hne
    simp only [lkEnvCountUsed, List.countP_cons, List.length_cons] at ih ⊢
    split <;> omega

public section

/-! ## 1. Extracting `LiveNameIn` & `H`-Membership from `LiveCInfoIn` -/

/-- For ALL 8 `LkConstInfo` variants, reading `declPtr + 8 → vp + 8 → cv + 8` yields `ci.name`! -/
theorem liveCInfoIn_extract_name {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {declPtr vp cv nmP : BitVec 64} {ci : LkConstInfo} {R1 R2 R3 : Mem 64 → Prop}
    (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H declPtr ci)
    (h1 : (cell64 (declPtr + 8#64) vp ⋆ R1) m)
    (h2 : (cell64 (vp + 8#64) cv ⋆ R2) m)
    (h3 : (cell64 (cv + 8#64) nmP ⋆ R3) m) :
    LiveNameIn H nmP ci.name := by
  have extractCv : ∀ {vp0 : BitVec 64} {cval : LkConstantVal} {cvp0 : BitVec 64}
      {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty vp0 0 (cvp0 :: objs) sc →
      cval.Realizes H LkPersistMap.empty cvp0 →
      vp = vp0 → LiveNameIn H nmP cval.name := by
    intro vp0 cval cvp0 objs sc hvc hcv hvpeq
    subst hvpeq
    obtain ⟨_, _, _, _, hov⟩ := liveCtor_extract_hdr_objs hinv hvc
    have h0v : UpCell64 m (vp + 8#64) cvp0 := by
      have h0 := hov 0 (Nat.zero_lt_succ _)
      simpa only [Nat.zero_mul, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
        List.getElem_cons_zero] using h0
    have ecv : cv = cvp0 := upCell64_det ⟨R2, h2⟩ h0v
    subst ecv
    rcases cval with ⟨nm, lps, ty⟩
    rcases hcv with ⟨np, lp, tp, hcc, hnm, _, _⟩
    obtain ⟨_, _, _, _, hoc⟩ := liveCtor_extract_hdr_objs hinv hcc
    have enm : nmP = np := upCell64_det ⟨R3, h3⟩ (by simpa using hoc 0 (by simp))
    subst enm; exact hnm
  cases ci with
  | axInfo v =>
    rcases v with ⟨cval, _⟩
    rcases hci with ⟨vp0, hc0, cvp0, hvc, hcv⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | defnInfo v =>
    rcases v with ⟨cval, _, _, _, _⟩
    rcases hci with ⟨vp0, hc0, cvp0, _, _, _, hvc, hcv, _, _, _⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | thmInfo v =>
    rcases v with ⟨cval, _, _⟩
    rcases hci with ⟨vp0, hc0, cvp0, _, _, hvc, hcv, _, _⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | opaqueInfo v =>
    rcases v with ⟨cval, _, _, _⟩
    rcases hci with ⟨vp0, hc0, cvp0, _, _, hvc, hcv, _, _⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | quotInfo v =>
    rcases v with ⟨cval, _⟩
    rcases hci with ⟨vp0, hc0, cvp0, hvc, hcv⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | inductInfo v =>
    rcases v with ⟨cval, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases hci with ⟨vp0, hc0, _, cvp0, _, _, _, _, _, hvc, hcv, _, _, _, _, _⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | ctorInfo v =>
    rcases v with ⟨cval, _, _, _, _, _⟩
    rcases hci with ⟨vp0, hc0, cvp0, _, _, _, _, hvc, hcv, _, _, _, _⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))
  | recInfo v =>
    rcases v with ⟨cval, _, _, _, _, _, _, _, _⟩
    rcases hci with ⟨vp0, hc0, cvp0, _, _, _, _, _, _, hvc, hcv, _, _, _, _, _, _⟩
    obtain ⟨_, _, _, _, ho0⟩ := liveCtor_extract_hdr_objs hinv hc0
    exact extractCv hvc hcv (upCell64_det ⟨R1, h1⟩ (by simpa using ho0 0 (by simp)))

theorem liveNameIn_in_heap_or_scalar {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ eo, H p = some eo := by
  cases nm with
  | anonymous =>
    have hp : p = 1#64 := h; subst hp; right; left; decide
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨eo, heo, _⟩ | ⟨_, hpers, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨eo, heo⟩)
    · cases hpers

theorem liveCInfoIn_in_heap {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : ∃ eo, H p = some eo := by
  have ofCtor : ∀ {t objs sc},
      LkTwoZoneCtor H LkPersistMap.empty p t objs sc → ∃ eo, H p = some eo :=
    fun ⟨_, _, h1⟩ => by
      rcases h1 with ⟨eo, heo, _⟩ | ⟨_, hpers, _⟩
      · exact ⟨eo, heo⟩
      · cases hpers
  cases ci <;> exact ofCtor h.choose_spec.1

/-! ## 2. `lkEnvInsertPhase2Spec` & `AddConstFaithful` (`univAddDeclDen_addConstFaithful`) -/

private theorem lkIncSpec_mono_m : SpecMono lkIncSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkIncSpec] at h ⊢
  by_cases hb : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, R, hm, hk⟩
  exact ⟨hdr, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩

private theorem lkEnvRehashSpec_mono_m : SpecMono lkEnvRehashSpec := by
  rintro ⟨mh, env, nc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨oe, oc, len, tombs, qi, tl, ver, up, gen, R, hbr⟩ hi
  refine ⟨oe, oc, len, tombs, qi, tl, ver, up, gen, R, ?_⟩
  by_cases hbad : nc = 0#64 ∨ (nc &&& (nc - 1#64)) ≠ 0#64 ∨
      0x04000000 < nc.toNat ∨ nc.toNat ≤ len.toNat
  · rw [ite_eq_left hbad] at hbr ⊢; exact ⟨hbr.1, hi _ _ hbr.2⟩
  rw [ite_eq_right hbad] at hbr ⊢
  rcases hbr with ⟨regs, live, os, oa, hok, hm, hoom, hpost⟩
  exact ⟨regs, live, os, oa, hok, hm,
    fun m1 h1 h2 => hi _ _ (hoom m1 h1 h2),
    fun ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 h8 =>
      hi _ _ (hpost ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 h8)⟩

/-- Existential complement of `(lkEnvFullMem envPtr es cap ... ⋆ lkEnvSlots es slots)` inside
`univAddDeclDenEnvCore`, intersected with an arbitrary caller frame `R`. -/
private def EnvRestInv (rt : BitVec 64) (addrs : LkTcCallbackAddrs)
    (opsPtr envPtr es cap : BitVec 64) (pinned : LkHeapMap → Prop) (qg : Bool) (lkenv : LkEnv)
    (slots : List LkEnvSlot) (R : Mem 64 → Prop) (mR : Mem 64) : Prop :=
  R mR ∧
  ∃ (H' : LkHeapMap) (regs' : List RegionEntry) (live' : AllocMap) (rm' : LkRtMeta)
    (addrsH' : List (BitVec 64)) (errBuf' pad' : BitVec 32) (entAlloc' : Nat) (F' : Mem 64 → Prop),
    pinned H' ∧
    addrsH'.Nodup ∧ (∀ p, (∃ o, H' p = some o) ↔ p ∈ addrsH') ∧
    (∀ p o, H' p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live' p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live' mpD = some lcap)) ∧
    cap.toNat * 32 ≤ entAlloc' ∧ entAlloc' ≤ 2 ^ 64 ∧
    (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H' ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H' ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H' ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H' ent.cinfo ci) ∧
    (∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64) ∧
    IntervalNotInLive live' opsPtr 56 ∧
    IntervalNotInLive live' envPtr 64 ∧
    (0 < rm'.delCap → ∃ dcap, live' rm'.delStack = some dcap) ∧
    (IntervalNotInLive live' es entAlloc' ∨
      (live' es = some entAlloc' ∧ (0 < rm'.delCap → es ≠ rm'.delStack))) ∧
    (qg = true → lkenv.quotInit = false →
      (∀ p o, H' p = some o → p.toNat < 2 ^ 48 ∧ o.pay.mpzBuf? = none) ∧
      rm'.delCap < 2 ^ 64 ∧ (0 < rm'.delCap → rm'.delStack ∉ addrsH') ∧
      (∀ p, (∃ c, live' p = some c) ↔
        p ∈ addrsH' ∨ (0 < rm'.delCap ∧ p = rm'.delStack) ∨
        (cap ≠ 0#64 ∧ live' es = some entAlloc' ∧ p = es))) ∧
    ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H' addrsH') ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf' pad' ⋆
     region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc' - cap.toNat * 32) ⋆ F') mR

private theorem univAddDeclDenEnv_split_restInv {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr es cap len tombs ver upEnv upGen : BitVec 64} {qi tl : BitVec 32}
    {pinned : LkHeapMap → Prop} {qg : Bool} {lkenv : LkEnv} {slots : List LkEnvSlot}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcap0 : cap ≠ 0#64) (hsl : slots.length = cap.toNat)
    (hEnv : univAddDeclDenEnvCore rt addrs opsPtr pinned qg m envPtr lkenv)
    (hm : (lkEnvFullMem envPtr es cap len tombs qi tl ver upEnv upGen ⋆
      lkEnvSlots es slots ⋆ R) m) :
    envPtr ≠ 0#64 ∧ es ≠ 0#64 ∧ upEnv = 0#64 ∧
    ((qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ tl.toNat = lkenv.trustLevel ∧
    lkEnvCountUsed slots = len.toNat ∧ LkEnvProbeWf slots ∧
    (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots ⋆
      EnvRestInv rt addrs opsPtr envPtr es cap pinned qg lkenv slots R) m := by
  rcases hEnv with ⟨H, regs, live, rm, addrsH, errBuf, pad, es0, cap0, len0, tomb0, ver0, upGen0,
    qi0, tl0, slots0, entAlloc0, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl0, _, hcne, hcnt0,
    hpwf0, hsnd0, hcmp0, hun0, hopsNi, henvNi, hdelL, hentNi, hqg0, hmem0⟩
  have hED : es = es0 ∧ cap = cap0 ∧ len = len0 ∧ tombs = tomb0 ∧ qi = qi0 ∧ tl = tl0 ∧
      ver = ver0 ∧ upEnv = 0#64 ∧ upGen = upGen0 := by
    have h2 : ∃ F2,
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2
    exact lkEnvFullMem_det_m (by rwa [sep_assoc] at hm) hf2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hED
  have hSlEq : slots = slots0 := by
    have hS1 : (lkEnvSlots es slots ⋆
        (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆ R)) m := by
      have e : (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆
            lkEnvSlots es slots ⋆ R) =
        (lkEnvSlots es slots ⋆
          (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆ R)) := by ac_rfl
      exact e ▸ hm
    have hS0 : ∃ F0, (lkEnvSlots es slots0 ⋆ F0) m := by
      rw [ite_eq_right hcap0] at hmem0; sep_pick hmem0
    obtain ⟨F0, hF0⟩ := hS0
    exact lkEnvSlots_det_m (hsl.trans hsl0.symm) hS1 hF0
  subst hSlEq
  let Prest := (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc0 - cap.toNat * 32) ⋆ F
  have hM0 : ((lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots) ⋆
      Prest) m := by
    rw [ite_eq_right hcap0] at hmem0
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆
         (lkEnvSlots es slots ⋆
          region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc0 - cap.toNat * 32))) ⋆ F) =
      ((lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots) ⋆
        Prest) := by dsimp only [Prest]; ac_rfl
    exact e ▸ hmem0
  obtain ⟨mR0, hmR0, hPR0⟩ := sep_tighten_r hM0
  obtain ⟨mRR, hmRR, hPRR⟩ := sep_tighten_r hm
  have hD := hasFixedDom_sep (hasFixedDom_lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen)
    (hasFixedDom_lkEnvSlots es slots)
  have rflR : mR0 = mRR := sep_fixedDom_cancel hD hD hmR0 hmRR
  subst rflR
  obtain ⟨mA, _, hu, hd, hA, rfl⟩ := sep_iff.mp hmRR
  have hce := hcne hcap0
  refine ⟨hne, hce.1, rfl, hqi, htl, hcnt0, hpwf0,
    sep_iff.mpr ⟨mA, mR0, hu, hd, hA, hPRR, H, regs, live, rm, addrsH, errBuf, pad, entAlloc0, F,
      hpin, hnd, hdom, hwf, hce.2.2.2.1, hce.2.2.2.2, hsnd0, hcmp0, hun0, hopsNi, henvNi, hdelL,
      hentNi hcap0, hqg0, hPR0⟩⟩

private theorem univAddDeclDen_insertPhase2_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr declPtr name : BitVec 64} {pinned : LkHeapMap → Prop} {qg : Bool}
    {lkenv : LkEnv} {ci : LkConstInfo}
    {es cap len tombs ver upEnv upGen : BitVec 64} {qi tl : BitVec 32}
    {slots : List LkEnvSlot} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hMono : StickyMonoPred pinned)
    (hCiPin : ∀ H, pinned H → LiveCInfoIn H declPtr ci)
    (hNmPin : ∀ H, pinned H → LiveNameIn H name ci.name)
    (hEnv : univAddDeclDenEnvCore rt addrs opsPtr pinned qg m envPtr lkenv)
    (hFresh : lkenv.find? ci.name = none)
    (hP2 : lkEnvInsertPhase2Spec envPtr declPtr name ci.name.hash es cap len tombs qi tl ver
      upEnv upGen slots R m Q) :
    ∃ R' : Mem 64 → Prop,
      lkEnvInsertPhase2Spec envPtr declPtr name ci.name.hash es cap len tombs qi tl ver
        upEnv upGen slots R' m
        (fun (rc, ()) m2 =>
          Q (rc, ()) m2 ∧
          (rc = 0#32 → ∃ lkenv',
            univAddDeclDenEnvCore rt addrs opsPtr pinned qg m2 envPtr lkenv' ∧
            lkenv.addConst ci = some lkenv')) := by
  rcases hP2 with ⟨hcap0, hpow, hclt, hsl, hm, hbr⟩
  obtain ⟨hne, hes0, rfl, hqi, htl, hcnt, hpwf, hmInv⟩ :=
    univAddDeclDenEnv_split_restInv hcap0 hsl hEnv hm
  let InvR := EnvRestInv rt addrs opsPtr envPtr es cap pinned qg lkenv slots R
  have hWeak : ∀ {P : Mem 64 → Prop} {mx : Mem 64}, (P ⋆ InvR) mx → (P ⋆ R) mx := by
    intro P mx hx; obtain ⟨ma, mb, hu, hd, ha, hb⟩ := sep_iff.mp hx
    exact sep_iff.mpr ⟨ma, mb, hu, hd, ha, hb.1⟩
  refine ⟨InvR, hcap0, hpow, hclt, hsl, hmInv, ?_⟩
  cases hfi : lkEnvFindInsertSlot slots (cap - 1#64) (ci.name.hash &&& (cap - 1#64)) cap cap
      cap.toNat with
  | none =>
    rw [hfi] at hbr; dsimp only at hbr ⊢
    exact ⟨hbr, fun h => absurd h (by decide)⟩
  | some p =>
    rcases p with ⟨dst, reusedTomb⟩
    rw [hfi] at hbr; dsimp only at hbr ⊢
    let tombs' := if reusedTomb then tombs - 1#64 else tombs
    intro m0 hm0
    have h1 := hbr m0 (hWeak hm0)
    have hEnv0 : univAddDeclDenEnvCore rt addrs opsPtr pinned qg m0 envPtr lkenv := by
      obtain ⟨mES, mR0, hu0, hd0, hES, _, H0, regs0, live0, rm0, addrsH0, errBuf0, pad0,
        entAlloc0, F0, hpin0, hnd0, hdom0, hwf0, haLe0, haFit0, hsnd0, hcmp0, hun0, hopsNi0,
        henvNi0, hdelL0, hentNi0, hqg0, hP0⟩ := sep_iff.mp hm0
      have hmem0' : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H0 addrsH0) ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆
          (lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc0 - cap.toNat * 32))) ⋆
          F0) m0 := by
        rw [ite_eq_right hcap0]
        have t : ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
            lkEnvSlots es slots) ⋆
            ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H0 addrsH0) ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc0 - cap.toNat * 32) ⋆ F0))
            m0 := sep_iff.mpr ⟨mES, mR0, hu0, hd0, hES, hP0⟩
        have e : ((lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
            lkEnvSlots es slots) ⋆
            ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H0 addrsH0) ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc0 - cap.toNat * 32) ⋆ F0)) =
          ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H0 addrsH0) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆
           (lkEnvFullMem envPtr es cap len tombs' qi tl ver 0#64 upGen ⋆
            (lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc0 - cap.toNat * 32))) ⋆
           F0) := by ac_rfl
        exact e ▸ t
      exact ⟨H0, regs0, live0, rm0, addrsH0, errBuf0, pad0, es, cap, len, tombs', ver, upGen, qi,
        tl, slots, entAlloc0, F0, hpin0, hnd0, hdom0, hwf0, hne, hqi, htl, hsl,
        fun hz => absurd hz hcap0, fun _ => ⟨hes0, hpow, hclt, haLe0, haFit0⟩, hcnt, hpwf,
        hsnd0, hcmp0, hun0, hopsNi0, henvNi0, hdelL0, fun _ => hentNi0, hqg0, hmem0'⟩
    refine lkIncSpec_mono_m _ _ _ _ _ _
      (lkIncSpec_denEnvCore_step hMono hEnv0 (Or.inr (Or.inr fun _ _ => Or.inr trivial))
        (fun Hx _ hpx => liveNameIn_in_heap_or_scalar (hNmPin Hx hpx)) h1) ?_
    rintro ⟨⟩ m1 ⟨h2, hEnv1⟩
    refine lkIncSpec_mono_m _ _ _ _ _ _
      (lkIncSpec_denEnvCore_step hMono hEnv1 (Or.inr (Or.inr fun _ _ => Or.inr trivial))
        (fun Hx _ hpx => Or.inr (Or.inr (liveCInfoIn_in_heap (hCiPin Hx hpx)))) h2) ?_
    rintro ⟨⟩ m2 ⟨⟨R2, hm2R, hk3⟩, hEnv2⟩
    let InvR2 := EnvRestInv rt addrs opsPtr envPtr es cap pinned qg lkenv slots R2
    have hWeak2 : ∀ {P : Mem 64 → Prop} {mx : Mem 64}, (P ⋆ InvR2) mx → (P ⋆ R2) mx := by
      intro P mx hx; obtain ⟨ma, mb, hu, hd, ha, hb⟩ := sep_iff.mp hx
      exact sep_iff.mpr ⟨ma, mb, hu, hd, ha, hb.1⟩
    obtain ⟨_, _, _, _, _, _, _, hm2Inv⟩ :=
      univAddDeclDenEnv_split_restInv hcap0 hsl hEnv2 hm2R
    refine ⟨InvR2, hm2Inv, fun m3 hm3 => ⟨hk3 m3 (hWeak2 hm3), fun _ => ?_⟩⟩
    obtain ⟨hdst, hdstNe, hsl', hcnt', hpwf', hmemIff⟩ :=
      lkEnvFindInsertSlot_set_props hcap0 hpow hsl hpwf hfi (name := name) (cinfo := declPtr)
    have hltCap : len.toNat < cap.toNat := by
      rw [← hcnt, ← hsl]; exact lkEnvCountUsed_lt_of_nonused hdst hdstNe
    have hlenSucc : (len + 1#64).toNat = len.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hcF : lkenv.contains ci.name = false := by
      unfold LkEnv.contains; simp [hFresh]
    let lkenv' : LkEnv :=
      { constants := (ci.name, ci) :: lkenv.constants
        quotInit := lkenv.quotInit
        trustLevel := lkenv.trustLevel }
    have hAddEq : lkenv.addConst ci = some lkenv' := by
      unfold LkEnv.addConst; simp [hcF, lkenv']
    refine ⟨lkenv', ?_, hAddEq⟩
    obtain ⟨mES, mR3, hu3, hd3, hES, _, H3, regs3, live3, rm3, addrsH3, errBuf3, pad3,
      entAlloc3, F3, hpin3, hnd3, hdom3, hwf3, haLe3, haFit3, hsnd3, hcmp3, hun3, hopsNi3, henvNi3,
      hdelL3, hentNi3, hqg3, hP3⟩ := sep_iff.mp hm3
    let slots' := slots.set dst.toNat ⟨name, ci.name.hash, declPtr, 1#64⟩
    have hmem3' : ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H3 addrsH3) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
        (lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots' ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc3 - cap.toNat * 32))) ⋆
        F3) m3 := by
      rw [ite_eq_right hcap0]
      have t : ((lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
          lkEnvSlots es slots') ⋆
          ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H3 addrsH3) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc3 - cap.toNat * 32) ⋆ F3))
          m3 := sep_iff.mpr ⟨mES, mR3, hu3, hd3, hES, hP3⟩
      have e : ((lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
          lkEnvSlots es slots') ⋆
          ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H3 addrsH3) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc3 - cap.toNat * 32) ⋆ F3)) =
        ((MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆ lkHeapObjsMem H3 addrsH3) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf3 pad3 ⋆
         (lkEnvFullMem envPtr es cap (len + 1#64) tombs' qi tl (ver + 1#64) 0#64 upGen ⋆
          (lkEnvSlots es slots' ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc3 - cap.toNat * 32))) ⋆
         F3) := by ac_rfl
      exact e ▸ t
    refine ⟨H3, regs3, live3, rm3, addrsH3, errBuf3, pad3, es, cap, len + 1#64, tombs',
      ver + 1#64, upGen, qi, tl, slots', entAlloc3, F3, hpin3, hnd3, hdom3, hwf3, hne, hqi, htl,
      hsl'.trans hsl, fun hz => absurd hz hcap0, fun _ => ⟨hes0, hpow, hclt, haLe3, haFit3⟩,
      by rw [hlenSucc, ← hcnt]; exact hcnt', hpwf', ?_, ?_, ?_, hopsNi3, henvNi3, hdelL3,
      fun _ => hentNi3, hqg3, hmem3'⟩
    · intro ent hent hst
      rcases (hmemIff ent).mp ⟨hent, hst⟩ with rfl | ⟨hOld, hOldU⟩
      · refine ⟨ci.name, ci, hNmPin H3 hpin3, rfl, hCiPin H3 hpin3, rfl, ?_⟩
        unfold LkEnv.find?; simp [lkenv']
      · obtain ⟨nm, c0, hnm, hh, hci0, hcnm, hf⟩ := hsnd3 ent hOld hOldU
        have hneNm : ci.name ≠ nm := fun he => by subst he; rw [hFresh] at hf; cases hf
        refine ⟨nm, c0, hnm, hh, hci0, hcnm, ?_⟩
        unfold LkEnv.find? at hf ⊢
        simp only [lkenv', List.find?_cons, beq_eq_false_iff_ne.mpr hneNm]; exact hf
    · intro nm c0 hf
      unfold LkEnv.find? at hf; dsimp only [lkenv'] at hf
      by_cases hEq : ci.name = nm
      · subst hEq; simp only [List.find?_cons, beq_self_eq_true, Option.map_some,
          Option.some.injEq] at hf; subst hf
        have h1u : ((⟨name, ci.name.hash, declPtr, 1#64⟩ : LkEnvSlot).state &&& 3#64) = 1#64 :=
          show (1#64 &&& 3#64) = 1#64 from by decide
        have hIn := (hmemIff ⟨name, ci.name.hash, declPtr, 1#64⟩).mpr (Or.inl rfl)
        exact ⟨⟨name, ci.name.hash, declPtr, 1#64⟩, hIn.1, h1u, hNmPin H3 hpin3, rfl,
          hCiPin H3 hpin3⟩
      · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf
        obtain ⟨ent, hent, hst, hnm, hh, hci0⟩ := hcmp3 nm c0 hf
        have hIn := (hmemIff ent).mpr (Or.inr ⟨hent, hst⟩)
        exact ⟨ent, hIn.1, hIn.2, hnm, hh, hci0⟩
    · intro ent hent hneU
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hent
      have hj' : j < slots.length := hsl' ▸ hj
      by_cases hjd : j = dst.toNat
      · subst hjd; dsimp only [slots'] at hneU; rw [List.getElem_set_self] at hneU
        exact absurd (show (1#64 &&& 3#64) = 1#64 from by decide) hneU
      · dsimp only [slots'] at hneU ⊢; rw [List.getElem_set_ne (Ne.symm hjd)] at hneU ⊢
        exact hun3 (slots[j]'hj') (List.getElem_mem hj') hneU

private theorem lkEnvInsertPhase2Spec_mono {env cinfo name h es cap len tombs ver upEnv upGen :
    BitVec 64} {qi tl : BitVec 32} {slots : List LkEnvSlot} {R : Mem 64 → Prop} {m : Mem 64}
    {Q1 Q2 : Post [i32]}
    (h1 : lkEnvInsertPhase2Spec env cinfo name h es cap len tombs qi tl ver upEnv upGen slots R m
      Q1)
    (hi : ∀ r m', Q1 r m' → Q2 r m') :
    lkEnvInsertPhase2Spec env cinfo name h es cap len tombs qi tl ver upEnv upGen slots R m Q2 := by
  rcases h1 with ⟨hc, hp, hl, hs, hm, hbr⟩
  refine ⟨hc, hp, hl, hs, hm, ?_⟩
  cases hfi : lkEnvFindInsertSlot slots (cap - 1#64) (h &&& (cap - 1#64)) cap cap cap.toNat with
  | none => rw [hfi] at hbr; exact hi _ _ hbr
  | some p =>
    rcases p with ⟨dst, rt_⟩; rw [hfi] at hbr; dsimp only at hbr ⊢
    intro m0 hm0
    exact lkIncSpec_mono_m _ _ _ _ _ _ (hbr m0 hm0) fun _ _ h2 =>
      lkIncSpec_mono_m _ _ _ _ _ _ h2 fun _ _ ⟨R2, hm2, hk3⟩ =>
        ⟨R2, hm2, fun m3 hm3 => hi _ _ (hk3 m3 hm3)⟩

/-- Single-step `lkEnvInsertCoreSpec` (`allowOw = 0#32`) faithfulness theorem on
`univAddDeclDenEnvCore`: handles both no-rehash and rehash (`0 → 16` / growth) paths, advancing
`lkenv` to `lkenv'` with `lkenv.addConst ci = some lkenv'`. -/
theorem univAddDeclDen_addConstCore_step {rt pool envPtr declPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {pinned : LkHeapMap → Prop} {qg : Bool}
    {lkenv : LkEnv} {ci : LkConstInfo} {m1 : Mem 64} {Q : Post [i32]}
    (hMono : StickyMonoPred pinned)
    (hCiPin : ∀ H, pinned H → LiveCInfoIn H declPtr ci)
    (hEnv : univAddDeclDenEnvCore rt addrs opsPtr pinned qg m1 envPtr lkenv)
    (hFresh : lkenv.find? ci.name = none)
    (hIns : lkEnvInsertCoreSpec (rt, pool, envPtr, declPtr, 0#32, ()) m1 Q
      (fun _ _ _ _ => False)) :
    lkEnvInsertCoreSpec (rt, pool, envPtr, declPtr, 0#32, ()) m1
      (fun (rc, ()) m2 =>
        Q (rc, ()) m2 ∧
        (rc = 0#32 → ∃ lkenv',
          univAddDeclDenEnvCore rt addrs opsPtr pinned qg m2 envPtr lkenv' ∧
          lkenv.addConst ci = some lkenv'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkEnvInsertCoreSpec] at hIns ⊢
  by_cases hbad : declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left hbad] at hIns ⊢; exact ⟨hIns, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hbad] at hIns ⊢
  have hns : isTaggedScalar declPtr = false :=
    Bool.eq_false_iff.mpr fun h => hbad (Or.inr h)
  dsimp only [lkCinfoKindSpec, lkObjTagSpec] at hIns ⊢
  rw [hns] at hIns ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hIns ⊢
  rcases hIns with ⟨hdr, Rh, hmh, h0⟩
  refine ⟨hdr, Rh, hmh, ?_⟩
  by_cases hk : 7 < (hdr.tag.setWidth 32).toNat
  · rw [ite_eq_left hk] at h0 ⊢; exact ⟨h0, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hk] at h0 ⊢
  dsimp only [lkCinfoCValFieldSpec] at h0 ⊢
  rcases h0 with ⟨vp, cv, name, R1, R2, R3, hm1, hm2, hm3, h1⟩
  refine ⟨vp, cv, name, R1, R2, R3, hm1, hm2, hm3, ?_⟩
  by_cases hn0 : name = 0#64
  · rw [ite_eq_left hn0] at h1 ⊢; exact ⟨h1, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hn0] at h1 ⊢
  -- Extract `LiveNameIn H name ci.name` for EVERY `H` realizing `m1` (and build sticky-monotone
  -- `pinned'` carrying `LiveNameIn H name ci.name`)!
  obtain ⟨H0, _, _, _, hpin0, _, hInv0, _⟩ := univAddDeclDenEnvCore_to_core hEnv
  have hNm0 : LiveNameIn H0 name ci.name :=
    liveCInfoIn_extract_name hInv0 (hCiPin H0 hpin0) hm1 hm2 hm3
  have hNmPin : ∀ H, pinned H → LkLiveHeapInv rt H m1 → LiveNameIn H name ci.name :=
    fun H hpinH hInvH => liveCInfoIn_extract_name hInvH (hCiPin H hpinH) hm1 hm2 hm3
  -- Define sticky-monotone `pinned'` carrying `LiveNameIn H name ci.name`!
  let pinned' : LkHeapMap → Prop := fun H => pinned H ∧ LiveNameIn H name ci.name
  have hMono' : StickyMonoPred pinned' := fun H1 H2 hle ⟨hp1, hn1⟩ =>
    ⟨hMono H1 H2 hle hp1, liveNameIn_mono hle.1 hn1⟩
  have hEnv' : univAddDeclDenEnvCore rt addrs opsPtr pinned' qg m1 envPtr lkenv := by
    rcases hEnv with ⟨H, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen,
      qi, tl, slots, entAlloc, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt,
      hpwf, hsnd, hcmp, hun0, hopsNi, henvNi, hdelL, hentNi, hqg0, hmem⟩
    have hInvH : LkLiveHeapInv rt H m1 := by
      obtain ⟨m123, mF, hu1, hd1, h123, _⟩ := sep_iff.mp hmem
      obtain ⟨m12, mE, hu2, hd2, h12, _⟩ := sep_iff.mp h123
      obtain ⟨mC, mO, hu3, hd3, hC, _⟩ := sep_iff.mp h12
      have hCore : LkLiveHeapInvCore rt H mC := ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hC⟩
      have s : (((LkLiveHeapInvCore rt H ⋆ Eq mO) ⋆ Eq mE) ⋆ Eq mF) m1 :=
        sep_iff.mpr ⟨m123, mF, hu1, hd1,
          sep_iff.mpr ⟨m12, mE, hu2, hd2, sep_iff.mpr ⟨mC, mO, hu3, hd3, hCore, rfl⟩, rfl⟩, rfl⟩
      rw [sep_assoc, sep_assoc] at s; exact ⟨_, s⟩
    exact ⟨H, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
      slots, entAlloc, F, ⟨hpin, hNmPin H hpin hInvH⟩, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0,
      hcne, hcnt, hpwf, hsnd, hcmp, hun0, hopsNi, henvNi, hdelL, hentNi, hqg0, hmem⟩
  have hDropPin : ∀ {mx : Mem 64} {lke : LkEnv},
      univAddDeclDenEnvCore rt addrs opsPtr pinned' qg mx envPtr lke →
      univAddDeclDenEnvCore rt addrs opsPtr pinned qg mx envPtr lke := by
    intro mx lke h
    rcases h with ⟨H, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi,
      tl, slots, entAlloc, F, hpin, rest⟩
    exact ⟨H, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
      slots, entAlloc, F, hpin.1, rest⟩
  rcases h1 with ⟨qnm, es, cap, len, tombs, qi, tl, ver, upEnv, upGen, slots, R, hqnm, hmEnv, hbr⟩
  have hqEq : ci.name = qnm := liveNameIn_eq_of_upNameAt hInv0 hNm0 hqnm
  subst hqEq
  have hUp0 : upEnv = 0#64 := by
    rcases hEnv with ⟨_, _, _, _, _, _, _, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0⟩
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m1 := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2
    exact (lkEnvFullMem_det_m (by rwa [sep_assoc] at hmEnv) hf2).2.2.2.2.2.2.2.1
  subst hUp0
  -- Helper for `lkEnvInsertAfterLocalSpec` (works for both `cap = 0`, growth rehash, and direct)
  have hAfterLocal : ∀ {R0 : Mem 64 → Prop},
      (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆
       (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R0) m1 →
      lkEnvInsertAfterLocalSpec rt envPtr declPtr name ci.name.hash 0#32
        es cap len tombs qi tl ver 0#64 upGen slots R0 m1 Q →
      ∃ R1 : Mem 64 → Prop,
        (lkEnvFullMem envPtr es cap len tombs qi tl ver 0#64 upGen ⋆
         (if cap ≠ 0#64 ∧ es ≠ 0#64 then lkEnvSlots es slots else emp) ⋆ R1) m1 ∧
        lkEnvInsertAfterLocalSpec rt envPtr declPtr name ci.name.hash 0#32
          es cap len tombs qi tl ver 0#64 upGen slots R1 m1
          (fun (rc, ()) m2 =>
            Q (rc, ()) m2 ∧
            (rc = 0#32 → ∃ lkenv',
              univAddDeclDenEnvCore rt addrs opsPtr pinned qg m2 envPtr lkenv' ∧
              lkenv.addConst ci = some lkenv')) := by
    intro R0 hmE0 hAL
    have hnoUp : ¬ ((0#32 : BitVec 32) = 0#32 ∧ (0#64 : BitVec 64) ≠ 0#64) :=
      fun hx => hx.2 rfl
    dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec] at hAL
    rw [ite_eq_right hnoUp] at hAL
    by_cases hc0 : cap = 0#64
    · rw [ite_eq_left hc0] at hAL
      refine ⟨R0, hmE0, ?_⟩
      dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec]
      rw [ite_eq_right hnoUp, ite_eq_left hc0]
      refine lkEnvRehashSpec_mono_m _ _ _ _ _ _
        (lkEnvRehashSpec_denEnvCore_step hEnv' hAL) ?_
      rintro ⟨ok, ⟨⟩⟩ mR ⟨hbrR, hEnvR⟩
      by_cases hok0 : ok = 0#64
      · rw [ite_eq_left hok0] at hbrR ⊢; exact ⟨hbrR, fun h => absurd h (by decide)⟩
      rw [ite_eq_right hok0] at hbrR ⊢
      rcases hbrR with ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1, R1, hWrap⟩
      dsimp only [lkEnvInsertSlotWrap] at hWrap
      rw [ite_eq_left rfl] at hWrap
      obtain ⟨R1', hP2'⟩ := univAddDeclDen_insertPhase2_step hMono'
        (fun H h => hCiPin H h.1) (fun H h => h.2) (hEnvR hok0) hFresh hWrap
      refine ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1, R1', ?_⟩
      dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]
      exact lkEnvInsertPhase2Spec_mono hP2' fun ⟨rc, ⟨⟩⟩ m2 ⟨hq, hres⟩ =>
        ⟨hq, fun hrc => let ⟨lke', he', ha'⟩ := hres hrc; ⟨lke', hDropPin he', ha'⟩⟩
    rw [ite_eq_right hc0] at hAL
    by_cases hgrow : (cap * 3#64).ult ((len + tombs + 1#64) * 4#64) = true
    · rw [ite_eq_left hgrow] at hAL
      refine ⟨R0, hmE0, ?_⟩
      dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec]
      rw [ite_eq_right hnoUp, ite_eq_right hc0, ite_eq_left hgrow]
      refine lkEnvRehashSpec_mono_m _ _ _ _ _ _
        (lkEnvRehashSpec_denEnvCore_step hEnv' hAL) ?_
      rintro ⟨ok, ⟨⟩⟩ mR ⟨hbrR, hEnvR⟩
      by_cases hok0 : ok = 0#64
      · rw [ite_eq_left hok0] at hbrR ⊢; exact ⟨hbrR, fun h => absurd h (by decide)⟩
      rw [ite_eq_right hok0] at hbrR ⊢
      rcases hbrR with ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1, R1, hWrap⟩
      dsimp only [lkEnvInsertSlotWrap] at hWrap
      rw [ite_eq_left rfl] at hWrap
      obtain ⟨R1', hP2'⟩ := univAddDeclDen_insertPhase2_step hMono'
        (fun H h => hCiPin H h.1) (fun H h => h.2) (hEnvR hok0) hFresh hWrap
      refine ⟨es1, cap1, len1, tombs1, qi1, tl1, ver1, up1, gen1, slots1, R1', ?_⟩
      dsimp only [lkEnvInsertSlotWrap]; rw [ite_eq_left rfl]
      exact lkEnvInsertPhase2Spec_mono hP2' fun ⟨rc, ⟨⟩⟩ m2 ⟨hq, hres⟩ =>
        ⟨hq, fun hrc => let ⟨lke', he', ha'⟩ := hres hrc; ⟨lke', hDropPin he', ha'⟩⟩
    rw [ite_eq_right hgrow] at hAL
    dsimp only [lkEnvInsertSlotWrap] at hAL
    rw [ite_eq_left rfl] at hAL
    obtain ⟨R1', hP2'⟩ := univAddDeclDen_insertPhase2_step hMono'
      (fun H h => hCiPin H h.1) (fun H h => h.2) hEnv' hFresh hAL
    have hesNe : es ≠ 0#64 := by
      rcases hEnv with ⟨_, _, _, _, _, _, _, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, _,
        _, _, _, _, _, _, _, _, _, _, _, hcne0, _, _, _, _, _, _, _, _, _, _, hmem0⟩
      have h2 : ∃ F2,
          (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m1 := by
        sep_pick hmem0
      obtain ⟨F2, hf2⟩ := h2
      have hDet := lkEnvFullMem_det_m (by rwa [sep_assoc] at hmE0) hf2
      rw [hDet.1]; exact (hcne0 (hDet.2.1 ▸ hc0)).1
    refine ⟨R1', ?_, ?_⟩
    · rw [ite_eq_left ⟨hc0, hesNe⟩]; exact hP2'.2.2.2.2.1
    · dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec, lkEnvInsertSlotWrap]
      rw [ite_eq_right hnoUp, ite_eq_right hc0, ite_eq_right hgrow, ite_eq_left rfl]
      exact lkEnvInsertPhase2Spec_mono hP2' fun ⟨rc, ⟨⟩⟩ m2 ⟨hq, hres⟩ =>
        ⟨hq, fun hrc => let ⟨lke', he', ha'⟩ := hres hrc; ⟨lke', hDropPin he', ha'⟩⟩
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc] at hbr
    rcases hbr with ⟨kns, hpow, hclt, hsl, hmeta, hres⟩
    cases hfs : lkEnvFindSlot slots kns ci.name.hash ci.name (cap - 1#64)
        (ci.name.hash &&& (cap - 1#64)) cap.toNat with
    | some j =>
      rw [hfs] at hres; dsimp only at hres
      refine ⟨ci.name, es, cap, len, tombs, qi, tl, ver, 0#64, upGen, slots, R, hqnm, hmEnv, ?_⟩
      rw [ite_eq_left hloc]
      refine ⟨kns, hpow, hclt, hsl, hmeta, ?_⟩
      rw [hfs]; dsimp only
      exact ⟨hres, fun h => absurd h (by decide)⟩
    | none =>
      rw [hfs] at hres; dsimp only at hres
      obtain ⟨R1, hm1', hAL'⟩ := hAfterLocal hmEnv hres
      refine ⟨ci.name, es, cap, len, tombs, qi, tl, ver, 0#64, upGen, slots, R1, hqnm, hm1', ?_⟩
      rw [ite_eq_left hloc]
      refine ⟨kns, hpow, hclt, hsl, hmeta, ?_⟩
      rw [hfs]; exact hAL'
  · rw [ite_eq_right hloc] at hbr
    obtain ⟨R1, hm1', hAL'⟩ := hAfterLocal hmEnv hbr
    refine ⟨ci.name, es, cap, len, tombs, qi, tl, ver, 0#64, upGen, slots, R1, hqnm, hm1', ?_⟩
    rw [ite_eq_right hloc]; exact hAL'

theorem univAddDeclDen_addConst_step {rt pool envPtr declPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {pinned : LkHeapMap → Prop}
    {lkenv : LkEnv} {ci : LkConstInfo} {m1 : Mem 64} {Q : Post [i32]}
    (hMono : StickyMonoPred pinned)
    (hCiPin : ∀ H, pinned H → LiveCInfoIn H declPtr ci)
    (hEnv : univAddDeclDenEnv rt addrs opsPtr pinned m1 envPtr lkenv)
    (hFresh : lkenv.find? ci.name = none)
    (hIns : lkEnvInsertCoreSpec (rt, pool, envPtr, declPtr, 0#32, ()) m1 Q
      (fun _ _ _ _ => False)) :
    lkEnvInsertCoreSpec (rt, pool, envPtr, declPtr, 0#32, ()) m1
      (fun (rc, ()) m2 =>
        Q (rc, ()) m2 ∧
        (rc = 0#32 → ∃ lkenv',
          univAddDeclDenEnv rt addrs opsPtr pinned m2 envPtr lkenv' ∧
          lkenv.addConst ci = some lkenv'))
      (fun _ _ _ _ => False) :=
  univAddDeclDen_addConstCore_step hMono hCiPin hEnv hFresh hIns

/-- Exact discharge of `DeclCicBridgeCore.AddConstFaithful` (`DeclCicBridgeCore.lean:528`) on
`univAddDeclDen`! -/
theorem univAddDeclDen_addConstFaithful
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv0 lkenv : LkEnv} {lps : List LkName}
    {pinned : LkHeapMap → Prop} {ci : LkConstInfo}
    (hMono : StickyMonoPred pinned)
    (hCiPin : ∀ H, pinned H → LiveCInfoIn H declPtr ci) :
    AddConstFaithful
      (univAddDeclDen rt addrs opsPtr env lkenv0 lps pinned)
      rt pool envPtr declPtr lkenv ci :=
  fun hEnv hFresh hIns => univAddDeclDen_addConst_step hMono hCiPin hEnv hFresh hIns

/-! ## 3. `lkEnvSetEntryCleanSpec` & `CleanUpdFaithful` (`univAddDeclDen_cleanUpdFaithful`) -/

/-- Preserving `univAddDeclDenEnvCore` across `Env/Std3CleanCacheWp.lkEnvSetEntryCleanSpec`:
setting bit 32 (`LK_ENTRY_STD3_CLEAN`) on any slot leaves `(state &&& 3#64)`, `LkEnvProbeWf`,
`lkEnvCountUsed`, `H`, `live`, and `lkenv` 100% intact! -/
theorem univAddDeclDen_setEntryCleanCore_step {rt pool envPtr nmPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {pinned : LkHeapMap → Prop} {qg : Bool}
    {lkenv : LkEnv} {m : Mem 64} {Q : Post [i32]}
    (hEnv : univAddDeclDenEnvCore rt addrs opsPtr pinned qg m envPtr lkenv)
    (hSet : lkEnvSetEntryCleanSpec (pool, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkEnvSetEntryCleanSpec (pool, envPtr, nmPtr, ()) m
      (fun r m' => Q r m' ∧ univAddDeclDenEnvCore rt addrs opsPtr pinned qg m' envPtr lkenv)
      (fun _ _ _ _ => False) := by
  dsimp only [lkEnvSetEntryCleanSpec, scCps, lkEnvCleanValidSpec] at hSet ⊢
  by_cases h0 : envPtr = 0#64
  · rw [ite_eq_left h0] at hSet ⊢
    rw [ite_eq_left (Or.inl rfl)] at hSet ⊢; exact ⟨hSet, hEnv⟩
  rw [ite_eq_right h0] at hSet ⊢
  rcases hSet with ⟨upEnv, Ru, hmu, hbr⟩
  refine ⟨upEnv, Ru, hmu, ?_⟩
  by_cases hup : upEnv ≠ 0#64
  · rw [ite_eq_left hup] at hbr ⊢
    rw [ite_eq_left (Or.inl rfl)] at hbr ⊢; exact ⟨hbr, hEnv⟩
  rw [ite_eq_right hup] at hbr ⊢
  rcases hbr with ⟨qi, Rq, hmq, hbr2⟩
  refine ⟨qi, Rq, hmq, ?_⟩
  by_cases hcv : (if (qi &&& 0x100#32) ≠ 0#32 then (1#32 : BitVec 32) else 0#32) = 0#32 ∨
      nmPtr = 0#64
  · rw [ite_eq_left hcv] at hbr2 ⊢; exact ⟨hbr2, hEnv⟩
  rw [ite_eq_right hcv] at hbr2 ⊢
  rcases hbr2 with ⟨es, cap, R1, hm1, hbr3⟩
  refine ⟨es, cap, R1, hm1, ?_⟩
  by_cases hce : cap = 0#64 ∨ es = 0#64
  · rw [ite_eq_left hce] at hbr3 ⊢; exact ⟨hbr3, hEnv⟩
  rw [ite_eq_right hce] at hbr3 ⊢
  have ⟨hcapNe, hesNe⟩ := not_or.mp hce
  rcases hbr3 with ⟨slots, kns, qnm, Rs, hpow, hclt, hsl, hms, hqnm, hmeta, hres⟩
  obtain ⟨mRs, hmsT, hRs⟩ := sep_tighten_r hms
  refine ⟨slots, kns, qnm, Eq mRs, hpow, hclt, hsl, hmsT, hqnm, hmeta, ?_⟩
  cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
      cap.toNat with
  | none =>
    rw [hfs] at hres; dsimp only at hres ⊢; exact ⟨hres, hEnv⟩
  | some j =>
    rw [hfs] at hres; dsimp only at hres ⊢
    intro m2 hm2
    have hQ2 : Q (1#32, ()) m2 := by
      obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm2
      exact hres m2 (sep_iff.mpr ⟨ma, mRs, hu, hd, ha, hRs⟩)
    refine ⟨hQ2, ?_⟩
    rcases hEnv with ⟨H, regs, live, rm, addrsH, errBuf, pad, es0, cap0, len0, tomb0, ver0,
      upGen0, qi0, tl0, slots0, entAlloc0, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl0, hc0,
      hcne, hcnt0, hpwf0, hsnd0, hcmp0, hun0, hopsNi, henvNi, hdelL, hentNi, hqg0, hmem0⟩
    have hEC : es = es0 ∧ cap = cap0 := by
      have hEF : ∃ F0,
          (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F0) m := by
        sep_pick hmem0
      obtain ⟨F0, hF0⟩ := hEF; dsimp only [lkEnvFullMem, lkEnvStructMem] at hF0
      exact ⟨upCell64_det (by sep_pick hm1) (by sep_pick hF0),
        upCell64_det (by sep_pick hm1) (by sep_pick hF0)⟩
    obtain ⟨rfl, rfl⟩ := hEC
    rw [ite_eq_right hcapNe] at hmem0
    have hSlEq : slots = slots0 := by
      have hS0 : ∃ F0, (lkEnvSlots es slots0 ⋆ F0) m := by sep_pick hmem0
      obtain ⟨F0, hF0⟩ := hS0
      exact lkEnvSlots_det_m (hsl.trans hsl0.symm) hmsT hF0
    subst hSlEq
    let Prest := (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      lkEnvFullMem envPtr es cap len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
      region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc0 - cap.toNat * 32) ⋆ F
    have hM0 : (lkEnvSlots es slots ⋆ Prest) m := by
      have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
          (lkEnvFullMem envPtr es cap len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
           (lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc0 - cap.toNat * 32))) ⋆ F) =
        (lkEnvSlots es slots ⋆ Prest) := by dsimp only [Prest]; ac_rfl
      exact e ▸ hmem0
    obtain ⟨mP0, hmP0, hP0⟩ := sep_tighten_r hM0
    have rflP : mP0 = mRs := lkEnvSlots_det_split rfl hmP0 hmsT
    subst rflP
    obtain ⟨hj, _, _, _⟩ := lkEnvFindSlot_some_props hfs
    obtain ⟨hsl', hcnt', hpwf', hElem⟩ := lkEnvSetEntryClean_preserves_slots_wf hj hpwf0
    let s := slots[j]!
    let slots' := slots.set j { s with state := s.state ||| 0x0000000100000000#64 }
    have hmem2 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es cap len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots' ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc0 - cap.toNat * 32))) ⋆
        F) m2 := by
      rw [ite_eq_right hcapNe]
      have t : (lkEnvSlots es slots' ⋆ Prest) m2 := by
        obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm2
        exact sep_iff.mpr ⟨ma, mP0, hu, hd, ha, hP0⟩
      have e : (lkEnvSlots es slots' ⋆ Prest) =
        ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
         (lkEnvFullMem envPtr es cap len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
          (lkEnvSlots es slots' ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc0 - cap.toNat * 32))) ⋆
         F) := by dsimp only [Prest]; ac_rfl
      exact e ▸ t
    refine ⟨H, regs, live, rm, addrsH, errBuf, pad, es, cap, len0, tomb0, ver0, upGen0, qi0, tl0,
      slots', entAlloc0, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl'.trans hsl0, hc0, hcne,
      hcnt'.trans hcnt0, hpwf', ?_, ?_, ?_, hopsNi, henvNi, hdelL, hentNi, hqg0, hmem2⟩
    · intro ent hent hst
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hent
      have hi' : i < slots.length := hsl' ▸ hi
      obtain ⟨hnEq, hhEq, hcEq, hstEq⟩ := hElem i hi'
      obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ :=
        hsnd0 (slots[i]'hi') (List.getElem_mem hi') (hstEq.symm.trans hst)
      exact ⟨nm, ci, hnEq ▸ hnm, hhEq ▸ hh, hcEq ▸ hci, hcnm, hf⟩
    · intro nm ci hf
      obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp0 nm ci hf
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hent
      obtain ⟨hnEq, hhEq, hcEq, hstEq⟩ := hElem i hi
      refine ⟨slots'[i]'(hsl'.symm ▸ hi), List.getElem_mem (hsl'.symm ▸ hi),
        hstEq.trans hst, hnEq.symm ▸ hnm, hhEq.symm ▸ hh, hcEq.symm ▸ hci⟩
    · intro ent hent hneU
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hent
      have hi' : i < slots.length := hsl' ▸ hi
      obtain ⟨hnEq, _, _, hstEq⟩ := hElem i hi'
      rw [hnEq]; exact hun0 (slots[i]'hi') (List.getElem_mem hi') (fun h => hneU (hstEq.trans h))

theorem univAddDeclDen_setEntryClean_step {rt pool envPtr nmPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {pinned : LkHeapMap → Prop}
    {lkenv : LkEnv} {m : Mem 64} {Q : Post [i32]}
    (hEnv : univAddDeclDenEnv rt addrs opsPtr pinned m envPtr lkenv)
    (hSet : lkEnvSetEntryCleanSpec (pool, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkEnvSetEntryCleanSpec (pool, envPtr, nmPtr, ()) m
      (fun r m' => Q r m' ∧ univAddDeclDenEnv rt addrs opsPtr pinned m' envPtr lkenv)
      (fun _ _ _ _ => False) :=
  univAddDeclDen_setEntryCleanCore_step hEnv hSet

/-- Exact discharge of `DeclCicBridgeCore.CleanUpdFaithful` (`DeclCicBridgeCore.lean:542`) on
`univAddDeclDen` using `AddDeclCoreExtCompat` and `Env/Std3CleanCacheWp.lkEnvSetEntryCleanSpec`! -/
theorem univAddDeclDen_cleanUpdFaithful
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv0 : LkEnv} {lps : List LkName} {pinned : LkHeapMap → Prop}
    (hExt : AddDeclCoreExtCompat Γext) :
    CleanUpdFaithful
      (univAddDeclDen rt addrs opsPtr env lkenv0 lps pinned)
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32])
      rt pool envPtr declPtr := by
  intro lkenv' m2 Q hEnv hCall
  obtain ⟨Q', hExtCall, hQ'⟩ := lkFullLayer3Base_unwrap_extern
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hCall
  obtain ⟨Q'', hUpd, hQ''⟩ := hExt.clean_upd_sound hExtCall
  refine lkFullLayer3Base_enter_extern
    (notin_lkAddDeclIndFullFns_of_any_false _ (by t_kernel_rfl)) (hExt.clean_upd_enter ?_)
  rcases hUpd with ⟨regs, live, mR, hm, hk⟩
  refine ⟨regs, live, mR, hm, fun regs' m1 hgeom hm1 => ?_⟩
  have hEnv1 : univAddDeclDenEnv rt addrs opsPtr pinned m1 envPtr lkenv' :=
    univAddDeclDenEnv_same_live hEnv hm hm1
  rcases hk regs' m1 hgeom hm1 with hq0 | ⟨nm, hSet⟩
  · exact Or.inl ⟨hQ' _ _ (hQ'' _ _ hq0), hEnv1⟩
  · right; refine ⟨nm, ?_⟩
    exact lkEnvSetEntryCleanSpec_mono _ _ _ _ _ _ (univAddDeclDen_setEntryClean_step hEnv1 hSet)
      fun r m3 ⟨hq, he⟩ => ⟨hQ' r m3 (hQ'' r m3 hq), he⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 liveCInfoIn_extract_name
#assert_std3 liveNameIn_in_heap_or_scalar
#assert_std3 liveCInfoIn_in_heap
#assert_std3 univAddDeclDen_addConstCore_step
#assert_std3 univAddDeclDen_addConst_step
#assert_std3 univAddDeclDen_addConstFaithful
#assert_std3 univAddDeclDen_setEntryCleanCore_step
#assert_std3 univAddDeclDen_setEntryClean_step
#assert_std3 univAddDeclDen_cleanUpdFaithful

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut
