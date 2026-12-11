/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Rep.RcOwned
public import LeanQbe.T.Std.Alloc.Growable.Src.RcObj
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.RcObj
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# WP Soundness Proofs for `c0_rc_*` & `RcOwned` Bridge (`Growable/Proofs/RcObjProofs.lean`)

1. `Γ`-parametric FrameCalc WP proofs (`framecalc.check true`, `<= std3`) for all `5` RC header
   primitives: `c0_rc_alloc_ctor`, `c0_rc_inc`, `c0_rc_is_exclusive`, `c0_rc_free_leaf`,
   `c0_rc_dec`.
2. Direct separation-logic bridge to `LeanQbe.T.Rep.RcOwned`:
   - `c0_rc_inc_satisfies_incValSpec` (`(multiRcOwnedRep R mh).incValSpec` on the nose!)
   - `c0_rc_is_exclusive_matches_isExcl` (`1#32 ↔ (multiRcOwnedRep R mh).isExcl H p`)
   - `c0_rc_dec_advances_dropRel` (`MultiRcHeapInv R mh H ↦ MultiRcHeapInv R mh H'` matching
     `dropRel` / `RcObjHeap.decAt`)
   - `multiRc_alloc_ctor_extend` (inserting freshly allocated exclusive ctor into `MultiRcHeapInv`)
   - `multiRc_cow_update_in_place` (FBIP / COW exclusive mutation `H ↦ H.setVal p v'`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Alloc.Growable.Proofs.RcObj

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.RcObj
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.RcObj
open scoped LeanQbe.T.FC

/-! ## 1. Pure `LeanObjHdr` Bit-Packing & Region-Splitting Helpers -/

private theorem leanObjHdr_toWord_low32 (h : LeanObjHdr) :
    h.toWord &&& 0xFFFFFFFF#64 = h.rc.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · have hmask : (0xFFFFFFFF#64 : BitVec 64).getLsbD i = true := by
      have hall : ∀ k : Fin 32, (0xFFFFFFFF#64 : BitVec 64).getLsbD k.val = true := by decide
      exact hall ⟨i, h32⟩
    have h48 : i < 48 := by omega
    have h56 : i < 56 := by omega
    simp [LeanObjHdr.toWord, hi, h32, h48, h56, hmask]
  · have hmask : (0xFFFFFFFF#64 : BitVec 64).getLsbD i = false := by
      have hall : ∀ k : Fin 32, (0xFFFFFFFF#64 : BitVec 64).getLsbD (32 + k.val) = false := by
        decide
      have hlt : i - 32 < 32 := by omega
      simpa [show 32 + (i - 32) = i by omega] using hall ⟨i - 32, hlt⟩
    have hrc : h.rc.getLsbD i = false := BitVec.getLsbD_of_ge h.rc i (by omega)
    rw [hmask, Bool.and_false, hrc, Bool.and_false]

private theorem leanObjHdr_withRc_toWord (h : LeanObjHdr) (rc' : BitVec 32) :
    (h.toWord &&& 0xFFFFFFFF00000000#64) ||| rc'.setWidth 64 =
      ({ h with rc := rc' } : LeanObjHdr).toWord := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · have hmask : (0xFFFFFFFF00000000#64 : BitVec 64).getLsbD i = false := by
      have hall : ∀ k : Fin 32, (0xFFFFFFFF00000000#64 : BitVec 64).getLsbD k.val = false := by
        decide
      exact hall ⟨i, h32⟩
    have h48 : i < 48 := by omega
    have h56 : i < 56 := by omega
    rw [hmask, Bool.and_false, Bool.false_or]
    simp [LeanObjHdr.toWord, hi, h32, h48, h56]
  · have hmask : (0xFFFFFFFF00000000#64 : BitVec 64).getLsbD i = true := by
      have hall : ∀ k : Fin 32,
          (0xFFFFFFFF00000000#64 : BitVec 64).getLsbD (32 + k.val) = true := by decide
      have hlt : i - 32 < 32 := by omega
      simpa [show 32 + (i - 32) = i by omega] using hall ⟨i - 32, hlt⟩
    have hrc1 : h.rc.getLsbD i = false := BitVec.getLsbD_of_ge h.rc i (by omega)
    have hrc2 : rc'.getLsbD i = false := BitVec.getLsbD_of_ge rc' i (by omega)
    rw [hmask, Bool.and_true, hrc2, Bool.and_false, Bool.or_false]
    simp [LeanObjHdr.toWord, hi, hrc1, hrc2]

private theorem bv32_setWidth64_eq_zero_iff (x : BitVec 32) :
    x.setWidth 64 = 0#64 ↔ x = 0#32 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, show (0#64 : BitVec 64).toNat = 0 from rfl,
      show (0#32 : BitVec 32).toNat = 0 from rfl] at this ⊢
    have hx := x.isLt
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact this
  · rintro rfl; decide

private theorem bv32_setWidth64_eq_one_iff (x : BitVec 32) :
    x.setWidth 64 = 1#64 ↔ x = 1#32 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (1#32 : BitVec 32).toNat = 1 from rfl] at this ⊢
    have hx := x.isLt
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact this
  · rintro rfl; decide

private theorem bv32_add1_setWidth64 (x : BitVec 32) :
    ((x.setWidth 64 + 1#64) &&& 0xFFFFFFFF#64) = (x + 1#32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (1#32 : BitVec 32).toNat = 1 from rfl,
    show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : x.toNat + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (x.toNat + 1) % 2 ^ 32 < 2 ^ 64)]

private theorem bv32_sub1_setWidth64 (x : BitVec 32) (hne : x ≠ 0#32) :
    ((x.setWidth 64 - 1#64) &&& 0xFFFFFFFF#64) = (x - 1#32).setWidth 64 := by
  have hxpos : 1 ≤ x.toNat := by
    have : x.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
    omega
  have hx := x.isLt
  apply BitVec.eq_of_toNat_eq
  have hsub64 : (x.setWidth 64 - 1#64).toNat = x.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_setWidth, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; exact hxpos)]
    rw [BitVec.toNat_setWidth, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hsub32 : (x - 1#32).toNat = x.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, show (1#32 : BitVec 32).toNat = 1 from rfl]; exact hxpos)]
    rw [show (1#32 : BitVec 32).toNat = 1 from rfl]
  rw [BitVec.toNat_and, hsub64, BitVec.toNat_setWidth, hsub32,
    show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega : x.toNat - 1 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : x.toNat - 1 < 2 ^ 64)]

private theorem mkCtorHdr_toWord_eq (tag numObjs scalarSz : BitVec 32) :
    let total : BitVec 64 :=
      (8 : BitVec 64) + (numObjs.setWidth 64 * (8 : BitVec 64) + scalarSz.setWidth 64)
    let cs : BitVec 64 := if total.toNat < 65536 then total else 0#64
    (1#64 ||| (cs <<< (32 : Nat)) ||| ((numObjs &&& 255#32).setWidth 64 <<< (48 : Nat)) |||
      ((tag &&& 255#32).setWidth 64 <<< (56 : Nat))) =
      (mkCtorHdr tag numObjs scalarSz).toWord := by
  dsimp only
  have hno := numObjs.isLt
  have hsc := scalarSz.isLt
  have htot :
      ((8 : BitVec 64) +
        (numObjs.setWidth 64 * (8 : BitVec 64) + scalarSz.setWidth 64)).toNat =
      8 + numObjs.toNat * 8 + scalarSz.toNat := by
    have h1 : (numObjs.setWidth 64).toNat = numObjs.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have h2 : (scalarSz.setWidth 64).toNat = scalarSz.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, h1, h2,
      show ((8 : BitVec 64) : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : numObjs.toNat * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : numObjs.toNat * 8 + scalarSz.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 + (numObjs.toNat * 8 + scalarSz.toNat) < 2 ^ 64)]
    omega
  have hcs_eq :
      (if ((8 : BitVec 64) +
          (numObjs.setWidth 64 * (8 : BitVec 64) + scalarSz.setWidth 64)).toNat < 65536
       then (8 : BitVec 64) +
         (numObjs.setWidth 64 * (8 : BitVec 64) + scalarSz.setWidth 64)
       else 0#64) =
      (BitVec.ofNat 16 (if 8 + numObjs.toNat * 8 + scalarSz.toNat < 65536
        then 8 + numObjs.toNat * 8 + scalarSz.toNat else 0)).setWidth 64 := by
    rw [htot]
    by_cases hlt : 8 + numObjs.toNat * 8 + scalarSz.toNat < 65536
    · simp only [hlt, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [htot, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 8 + numObjs.toNat * 8 + scalarSz.toNat < 2 ^ 16),
        Nat.mod_eq_of_lt (by omega : 8 + numObjs.toNat * 8 + scalarSz.toNat < 2 ^ 64)]
    · simp only [hlt, ↓reduceIte]; decide
  have hmask8 : ∀ x : BitVec 32, (x &&& 255#32).setWidth 64 = (x.setWidth 8).setWidth 64 := by
    intro x
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_and,
      show (255#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat % 2 ^ 8 < 2 ^ 64)]
  unfold LeanObjHdr.toWord mkCtorHdr
  dsimp only
  rw [hcs_eq, hmask8 numObjs, hmask8 tag]
  have h1 : (1#32 : BitVec 32).setWidth 64 = 1#64 := by decide
  rw [h1]

private theorem region_split_hdr8 {p : BitVec 64} {cap : Nat}
    (hge : 8 ≤ cap) (hfit : cap ≤ 2 ^ 64) :
    region p cap = (region p 8 ⋆ region (p + 8#64) (cap - 8)) :=
  (region_merge_eq (by omega : 8 + (cap - 8) = cap) hfit).symm

private theorem isTaggedScalar_iff_and1_ne (p : BitVec 64) :
    isTaggedScalar p = true ↔ (p &&& 1#64) ≠ 0#64 := by
  unfold isTaggedScalar
  simp [bne_iff_ne]

private theorem isTaggedScalar_false_iff_and1_eq (p : BitVec 64) :
    isTaggedScalar p = false ↔ (p &&& 1#64) = 0#64 := by
  unfold isTaggedScalar
  simp [bne_eq_false_iff_eq]

private theorem isTaggedScalar_of_align16 {p : BitVec 64} (h : p.toNat % 16 = 0) :
    isTaggedScalar p = false :=
  isTaggedScalar_of_aligned8 (by unfold aligned; omega)

/-! ## 2. `Γ`-Parametric FrameCalc WP Proofs for All `5` `c0_rc_*` Functions -/

public section

/-- WP soundness proof for `c0_rc_alloc_ctor` against `c0RcAllocCtorSpec`. -/
theorem c0_rc_alloc_ctor_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec) :
    ∀ (xs : Tup Val c0_rc_alloc_ctor.as) (m : Mem 64) (Q : Post c0_rc_alloc_ctor.rs) (X : XPost),
    c0RcAllocCtorSpec xs m Q X → Func.wp Γ c0_rc_alloc_ctor.body xs m Q X := by
  dsimp [c0_rc_alloc_ctor]
  rintro ⟨mh, tag, numObjs, scalarSz, ⟨⟩⟩ m Q X ⟨regs, live, R, hm, hQ⟩
  unfold Func.wp c0_rc_alloc_ctor_body
  have hno := numObjs.isLt
  have hsc := scalarSz.isLt
  have htot_eq :
      ((8 : BitVec 64) +
        (numObjs.setWidth 64 * (8 : BitVec 64) + scalarSz.setWidth 64)).toNat =
      8 + numObjs.toNat * 8 + scalarSz.toNat := by
    have h1 : (numObjs.setWidth 64).toNat = numObjs.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have h2 : (scalarSz.setWidth 64).toNat = scalarSz.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, h1, h2,
      show ((8 : BitVec 64) : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : numObjs.toNat * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : numObjs.toNat * 8 + scalarSz.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 + (numObjs.toNat * 8 + scalarSz.toNat) < 2 ^ 64)]
    omega
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
      refine ⟨regs, live, R, hm, ?_⟩
      intro p m1 hres
      rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs', cap, hgeom, hp_ne, hp_al, hsz_le, hcap_ac, hcap16, hcap_al, hp_fit, hnone, hm1⟩
      · sym =>
          fsteps
          tactic =>
            left
            refine ⟨rfl, ?_, hm1⟩
            rwa [htot_eq] at hoom
      · have hm1_reg :
            (region p cap ⋆ (MultiHeapInv mh regs' (AllocMap.insert live p cap) ⋆ R)) m1 :=
          sep_cast hm1 (by ac_rfl)
        rw [region_split_hdr8 (by omega) (by omega)] at hm1_reg
        have hm1_r8 :
            (region p 8 ⋆ (region (p + 8#64) (cap - 8) ⋆
              MultiHeapInv mh regs' (AllocMap.insert live p cap) ⋆ R)) m1 :=
          sep_cast hm1_reg (by ac_rfl)
        have hm1_c := sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) hm1_r8
        rw [sep_ex_l] at hm1_c
        obtain ⟨w0, hm1_cell⟩ := hm1_c
        clear hm1 hm1_reg hm1_r8
        by_cases hlt : 8 + numObjs.toNat * 8 + scalarSz.toNat < 65536
        · have hult : ((8 : BitVec 64) + (numObjs.setWidth 64 * (8 : BitVec 64) +
              scalarSz.setWidth 64)).ult 65536#64 = true := by
            unfold BitVec.ult; rw [htot_eq]; simp [hlt]
          sym =>
            fsteps
            tactic =>
              rename_i hm2
              right
              refine ⟨regs', cap, hgeom, hp_ne, hp_al, isTaggedScalar_of_align16 hp_al,
                by rwa [htot_eq] at hsz_le, by rwa [htot_eq] at hcap_ac, hcap16, hcap_al,
                hp_fit, hnone, ?_⟩
              have hwd := mkCtorHdr_toWord_eq tag numObjs scalarSz
              dsimp only at hwd
              rw [htot_eq, ite_eq_left hlt] at hwd
              change (MultiHeapInv mh regs' (AllocMap.insert live p cap) ⋆
                cell64 p (mkCtorHdr tag numObjs scalarSz).toWord ⋆
                region (p + 8#64) (cap - 8) ⋆ R) _
              rw [← hwd]
              framecalc using hm2
        · have hult : ((8 : BitVec 64) + (numObjs.setWidth 64 * (8 : BitVec 64) +
              scalarSz.setWidth 64)).ult 65536#64 = false := by
            unfold BitVec.ult; rw [htot_eq]; simp [hlt]
          sym =>
            fsteps
            tactic =>
              rename_i hm2
              right
              refine ⟨regs', cap, hgeom, hp_ne, hp_al, isTaggedScalar_of_align16 hp_al,
                by rwa [htot_eq] at hsz_le, by rwa [htot_eq] at hcap_ac, hcap16, hcap_al,
                hp_fit, hnone, ?_⟩
              have hwd := mkCtorHdr_toWord_eq tag numObjs scalarSz
              dsimp only at hwd
              rw [htot_eq, ite_eq_right hlt] at hwd
              change (MultiHeapInv mh regs' (AllocMap.insert live p cap) ⋆
                cell64 p (mkCtorHdr tag numObjs scalarSz).toWord ⋆
                region (p + 8#64) (cap - 8) ⋆ R) _
              rw [← hwd]
              framecalc using hm2

/-- WP soundness proof for `c0_rc_inc` against `c0RcIncSpec`. -/
theorem c0_rc_inc_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_rc_inc.as) (m : Mem 64) (Q : Post c0_rc_inc.rs) (X : XPost),
    c0RcIncSpec xs m Q X → Func.wp Γ c0_rc_inc.body xs m Q X := by
  dsimp [c0_rc_inc]
  rintro ⟨p, ⟨⟩⟩ m Q X hspec
  dsimp only [c0RcIncSpec] at hspec
  unfold Func.wp c0_rc_inc_body
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip] at hspec
    rcases hskip with rfl | hsc
    · sym => fsteps
    · have hand : (p &&& 1#64) ≠ 0#64 := (isTaggedScalar_iff_and1_ne p).mp hsc
      by_cases hp0 : p = 0#64
      · subst hp0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hskip] at hspec
    have ⟨hp0, hsc_ne⟩ : p ≠ 0#64 ∧ isTaggedScalar p ≠ true := not_or.mp hskip
    have hsc_f : isTaggedScalar p = false := Bool.eq_false_iff.mpr hsc_ne
    have hand0 : (p &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq p).mp hsc_f
    rcases hspec with ⟨hdr, R, hno, hm, hQ⟩
    change (cell64 p hdr.toWord ⋆ R) m at hm
    have hlow := leanObjHdr_toWord_low32 hdr
    by_cases hrc0 : hdr.rc = 0#32
    · have hrc64 : hdr.rc.setWidth 64 = 0#64 := (bv32_setWidth64_eq_zero_iff hdr.rc).mpr hrc0
      have hpers : hdr.incRc = hdr :=
        LeanObjHdr.incRc_of_persistent (by simp [LeanObjHdr.isPersistent, hrc0])
      sym =>
        fsteps
        tactic =>
          rw [hpers]
          exact hm
    · have hrc64 : hdr.rc.setWidth 64 ≠ 0#64 := fun hz =>
        hrc0 ((bv32_setWidth64_eq_zero_iff hdr.rc).mp hz)
      have hinc : hdr.incRc = { hdr with rc := hdr.rc + 1#32 } := by
        unfold LeanObjHdr.incRc
        simp [beq_false_of_ne hrc0, hno]
      sym =>
        fsteps
        tactic =>
          rename_i hm'
          change (cell64 p hdr.incRc.toWord ⋆ R) _
          rw [hinc, ← leanObjHdr_withRc_toWord hdr (hdr.rc + 1#32), ← bv32_add1_setWidth64 hdr.rc,
            ← hlow]
          framecalc using hm'

/-- WP soundness proof for `c0_rc_is_exclusive` against `c0RcIsExclusiveSpec`. -/
theorem c0_rc_is_exclusive_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_rc_is_exclusive.as) (m : Mem 64) (Q : Post c0_rc_is_exclusive.rs)
      (X : XPost),
    c0RcIsExclusiveSpec xs m Q X → Func.wp Γ c0_rc_is_exclusive.body xs m Q X := by
  dsimp [c0_rc_is_exclusive]
  rintro ⟨p, ⟨⟩⟩ m Q X hspec
  dsimp only [c0RcIsExclusiveSpec] at hspec
  unfold Func.wp c0_rc_is_exclusive_body
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip] at hspec
    rcases hskip with rfl | hsc
    · sym => fsteps
    · have hand : (p &&& 1#64) ≠ 0#64 := (isTaggedScalar_iff_and1_ne p).mp hsc
      by_cases hp0 : p = 0#64
      · subst hp0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hskip] at hspec
    have ⟨hp0, hsc_ne⟩ : p ≠ 0#64 ∧ isTaggedScalar p ≠ true := not_or.mp hskip
    have hsc_f : isTaggedScalar p = false := Bool.eq_false_iff.mpr hsc_ne
    have hand0 : (p &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq p).mp hsc_f
    rcases hspec with ⟨hdr, R, hm, hQ⟩
    change (cell64 p hdr.toWord ⋆ R) m at hm
    have hlow := leanObjHdr_toWord_low32 hdr
    by_cases hrc1 : hdr.rc = 1#32
    · have hrc64 : hdr.rc.setWidth 64 = 1#64 := (bv32_setWidth64_eq_one_iff hdr.rc).mpr hrc1
      have hexcl : hdr.isExcl = true := by simp [LeanObjHdr.isExcl, hrc1]
      rw [hexcl] at hQ
      sym => fsteps
    · have hrc64 : hdr.rc.setWidth 64 ≠ 1#64 := fun h1 =>
        hrc1 ((bv32_setWidth64_eq_one_iff hdr.rc).mp h1)
      have hexcl : hdr.isExcl = false := by simp [LeanObjHdr.isExcl, beq_false_of_ne hrc1]
      rw [hexcl] at hQ
      sym => fsteps

/-- WP soundness proof for `c0_rc_free_leaf` against `c0RcFreeLeafSpec`. -/
theorem c0_rc_free_leaf_wp (Γ : Env)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ (xs : Tup Val c0_rc_free_leaf.as) (m : Mem 64) (Q : Post c0_rc_free_leaf.rs) (X : XPost),
    c0RcFreeLeafSpec xs m Q X → Func.wp Γ c0_rc_free_leaf.body xs m Q X := by
  dsimp [c0_rc_free_leaf]
  rintro ⟨mh, p, ⟨⟩⟩ m Q X hspec
  dsimp only [c0RcFreeLeafSpec] at hspec
  unfold Func.wp c0_rc_free_leaf_body
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip] at hspec
    rcases hskip with rfl | hsc
    · sym => fsteps
    · have hand : (p &&& 1#64) ≠ 0#64 := (isTaggedScalar_iff_and1_ne p).mp hsc
      by_cases hp0 : p = 0#64
      · subst hp0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hskip] at hspec
    have ⟨hp0, hsc_ne⟩ : p ≠ 0#64 ∧ isTaggedScalar p ≠ true := not_or.mp hskip
    have hsc_f : isTaggedScalar p = false := Bool.eq_false_iff.mpr hsc_ne
    have hand0 : (p &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq p).mp hsc_f
    rcases hspec with ⟨regs, live, cap, hdr, R, hlive, hcap8, hcap64, hm, hQ⟩
    have hm_c : (cell64 p hdr.toWord ⋆
        (MultiHeapInv mh regs live ⋆ region (p + 8#64) (cap - 8) ⋆ R)) m := by
      change (MultiHeapInv mh regs live ⋆ cell64 p hdr.toWord ⋆
        region (p + 8#64) (cap - 8) ⋆ R) m at hm
      framecalc using hm
    clear hm
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i m1 hm1
        have hm1_r8 : (region p 8 ⋆
            (region (p + 8#64) (cap - 8) ⋆ MultiHeapInv mh regs live ⋆ R)) m1 := by
          have h0 : (cell64 p 0#64 ⋆
              (region (p + 8#64) (cap - 8) ⋆ MultiHeapInv mh regs live ⋆ R)) m1 := by
            framecalc using hm1
          exact sep_mono (fun _ hx => by
            have hr := bytes_to_region hx
            simpa [Int.toBytes_length] using hr) h0
        have hm1_cap : (MultiHeapInv mh regs live ⋆ region p cap ⋆ R) m1 := by
          have h1 : ((region p 8 ⋆ region (p + 8#64) (cap - 8)) ⋆
              (MultiHeapInv mh regs live ⋆ R)) m1 := sep_cast hm1_r8 (by ac_rfl)
          rw [← region_split_hdr8 hcap8 hcap64] at h1
          exact sep_cast h1 (by ac_rfl)
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        refine ⟨regs, live, R, ?_⟩
        rw [ite_eq_right hp0]
        exact ⟨cap, hlive, hm1_cap, hQ⟩

/-- WP soundness proof for `c0_rc_dec` against `c0RcDecSpec`. -/
theorem c0_rc_dec_wp (Γ : Env)
    (hFreeLeaf : Γ.Has "c0_rc_free_leaf" c0RcFreeLeafSpec) :
    ∀ (xs : Tup Val c0_rc_dec.as) (m : Mem 64) (Q : Post c0_rc_dec.rs) (X : XPost),
    c0RcDecSpec xs m Q X → Func.wp Γ c0_rc_dec.body xs m Q X := by
  dsimp [c0_rc_dec]
  rintro ⟨mh, p, ⟨⟩⟩ m Q X hspec
  dsimp only [c0RcDecSpec] at hspec
  unfold Func.wp c0_rc_dec_body
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip] at hspec
    rcases hskip with rfl | hsc
    · sym => fsteps
    · have hand : (p &&& 1#64) ≠ 0#64 := (isTaggedScalar_iff_and1_ne p).mp hsc
      by_cases hp0 : p = 0#64
      · subst hp0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hskip] at hspec
    have ⟨hp0, hsc_ne⟩ : p ≠ 0#64 ∧ isTaggedScalar p ≠ true := not_or.mp hskip
    have hsc_f : isTaggedScalar p = false := Bool.eq_false_iff.mpr hsc_ne
    have hand0 : (p &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq p).mp hsc_f
    rcases hspec with ⟨hdr, R, hbranch⟩
    have hlow := leanObjHdr_toWord_low32 hdr
    by_cases hrc0 : hdr.rc = 0#32
    · have hrc64 : hdr.rc.setWidth 64 = 0#64 := (bv32_setWidth64_eq_zero_iff hdr.rc).mpr hrc0
      have hpers : hdr.isPersistent = true := by simp [LeanObjHdr.isPersistent, hrc0]
      rw [hpers] at hbranch
      rcases hbranch with ⟨hm, hQ⟩
      change (cell64 p hdr.toWord ⋆ R) m at hm
      sym => fsteps
    · have hrc64_ne0 : hdr.rc.setWidth 64 ≠ 0#64 := fun hz =>
        hrc0 ((bv32_setWidth64_eq_zero_iff hdr.rc).mp hz)
      have hnpers : hdr.isPersistent = false := by
        simp [LeanObjHdr.isPersistent, beq_false_of_ne hrc0]
      rw [hnpers] at hbranch
      by_cases hrc1 : hdr.rc = 1#32
      · have hrc64_1 : hdr.rc.setWidth 64 = 1#64 := (bv32_setWidth64_eq_one_iff hdr.rc).mpr hrc1
        have hexcl : hdr.isExcl = true := by simp [LeanObjHdr.isExcl, hrc1]
        rw [hexcl] at hbranch
        rcases hbranch with ⟨regs, live, cap, hlive, hcap8, hcap64, hm, hQ⟩
        have hm_c : (cell64 p hdr.toWord ⋆
            (MultiHeapInv mh regs live ⋆ region (p + 8#64) (cap - 8) ⋆ R)) m := by
          change (MultiHeapInv mh regs live ⋆ cell64 p hdr.toWord ⋆
            region (p + 8#64) (cap - 8) ⋆ R) m at hm
          framecalc using hm
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hFreeLeaf; dsimp only [vals, Arg.val, c0RcFreeLeafSpec]
            rw [ite_eq_right (by simp [hp0, hsc_f])]
            refine ⟨regs, live, cap, hdr, R, hlive, hcap8, hcap64, hm,
              fun regs' m1 hgeom hm1 => ?_⟩
            sym => fsteps; tactic => exact hQ regs' m1 hgeom hm1
      · have hrc64_ne1 : hdr.rc.setWidth 64 ≠ 1#64 := fun h1 =>
          hrc1 ((bv32_setWidth64_eq_one_iff hdr.rc).mp h1)
        have hnexcl : hdr.isExcl = false := by simp [LeanObjHdr.isExcl, beq_false_of_ne hrc1]
        rw [hnexcl] at hbranch
        rcases hbranch with ⟨hlt, hm, hQ⟩
        change (cell64 p hdr.toWord ⋆ R) m at hm
        have hdec : hdr.decRc = { hdr with rc := hdr.rc - 1#32 } := by
          unfold LeanObjHdr.decRc
          simp [beq_false_of_ne hrc0, hlt]
        sym =>
          fsteps
          tactic =>
            rename_i hm1
            change (cell64 p hdr.decRc.toWord ⋆ R) _
            rw [hdec, ← leanObjHdr_withRc_toWord hdr (hdr.rc - 1#32),
              ← bv32_sub1_setWidth64 hdr.rc hrc0, ← hlow]
            framecalc using hm1

end

/-! ## 3. Direct Separation-Logic Bridge to `LeanQbe.T.Rep.RcOwned` (`multiRcOwnedRep`) -/

private theorem rcObjsMem_congr {β : Type} (R : BytesRep β) {live1 live2 : AllocMap}
    {H1 H2 : RcObjHeap β} :
    ∀ (ps : List (BitVec 64)),
      (∀ q ∈ ps, live1 q = live2 q ∧ H1 q = H2 q) →
      rcObjsMem R live1 H1 ps = rcObjsMem R live2 H2 ps
  | [], _ => rfl
  | q :: qs, h => by
      have hq := h q List.mem_cons_self
      have hqs := rcObjsMem_congr R qs (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [rcObjsMem, hq.1, hq.2, hqs]

private theorem ne_of_mem_erase_nodup {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {p q : α} (hnd : xs.Nodup) (hm : q ∈ xs.erase p) : q ≠ p := by
  intro heq
  subst heq
  exact List.Nodup.not_mem_erase hnd hm

private theorem rcObjsMem_split_mem {β : Type} (R : BytesRep β) (live : AllocMap)
    (H : RcObjHeap β) {p : BitVec 64} {cap : Nat} {e : RcObjEntry β} :
    ∀ {ps : List (BitVec 64)},
      ps.Nodup → p ∈ ps → live p = some cap → H p = some e →
      rcObjsMem R live H ps = (RcLiveCell R p cap e ⋆ rcObjsMem R live H (ps.erase p))
  | [], _, hmem, _, _ => nomatch hmem
  | q :: qs, hnd, hmem, hlive, hH => by
      rw [List.nodup_cons] at hnd
      by_cases hqp : q = p
      · subst hqp
        simp only [rcObjsMem, hlive, hH, List.erase_cons_head]
      · have hpqs : p ∈ qs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hqp)
        have hbeq : (q == p) = false := beq_false_of_ne hqp
        have ih := rcObjsMem_split_mem R live H hnd.2 hpqs hlive hH
        have herase : (q :: qs).erase p = q :: qs.erase p := by
          simp [hbeq]
        rw [herase]
        simp only [rcObjsMem, ih]
        funext m
        exact propext ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩

private theorem rcLiveCell_to_hdr_region {β : Type} (R : BytesRep β) {p : BitVec 64} {cap : Nat}
    {e : RcObjEntry β} {m : Mem 64}
    (hge : rcObjPayOff R + R.size ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : RcLiveCell R p cap e m) :
    (LeanObjHdr.bytesRep.atPtr p e.hdr ⋆ region (p + 8#64) (cap - 8)) m := by
  have hle8 : 8 ≤ rcObjPayOff R := le_alignUp 8 R.align_pos
  unfold RcLiveCell RcObjCellAt at hm
  dsimp only at hm
  have hA : (R.atPtr (p + BitVec.ofNat 64 (rcObjPayOff R)) e.val ⋆
      (LeanObjHdr.bytesRep.atPtr p e.hdr ⋆ region (p + 8#64) (rcObjPayOff R - 8) ⋆
        region (p + BitVec.ofNat 64 (rcObjPayOff R + R.size))
          (cap - (rcObjPayOff R + R.size)))) m :=
    sep_cast hm (by ac_rfl)
  have hB : (region (p + BitVec.ofNat 64 (rcObjPayOff R)) R.size ⋆
      (LeanObjHdr.bytesRep.atPtr p e.hdr ⋆ region (p + 8#64) (rcObjPayOff R - 8) ⋆
        region (p + BitVec.ofNat 64 (rcObjPayOff R + R.size))
          (cap - (rcObjPayOff R + R.size)))) m :=
    sep_mono (P' := region (p + BitVec.ofNat 64 (rcObjPayOff R)) R.size)
      (fun _ hx => R.atPtr_to_region hx) hA
  have h1 : (LeanObjHdr.bytesRep.atPtr p e.hdr ⋆
      ((region (p + 8#64) (rcObjPayOff R - 8) ⋆
          region (p + BitVec.ofNat 64 (rcObjPayOff R)) R.size) ⋆
        region (p + BitVec.ofNat 64 (rcObjPayOff R + R.size))
          (cap - (rcObjPayOff R + R.size)))) m :=
    sep_cast hB (by ac_rfl)
  have hadd1 : p + 8#64 + BitVec.ofNat 64 (rcObjPayOff R - 8) =
      p + BitVec.ofNat 64 (rcObjPayOff R) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hle8]
  have hm1 : (region (p + 8#64) (rcObjPayOff R - 8) ⋆
      region (p + BitVec.ofNat 64 (rcObjPayOff R)) R.size) =
      region (p + 8#64) (rcObjPayOff R - 8 + R.size) := by
    rw [← hadd1]
    exact region_merge_eq (by omega) (by omega)
  rw [hm1] at h1
  have hadd2 : p + 8#64 + BitVec.ofNat 64 (rcObjPayOff R - 8 + R.size) =
      p + BitVec.ofNat 64 (rcObjPayOff R + R.size) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  have hm2 : (region (p + 8#64) (rcObjPayOff R - 8 + R.size) ⋆
      region (p + BitVec.ofNat 64 (rcObjPayOff R + R.size))
        (cap - (rcObjPayOff R + R.size))) =
      region (p + 8#64) (cap - 8) := by
    rw [← hadd2]
    exact region_merge_eq (by omega) (by omega)
  rwa [hm2] at h1

public section

/-- Direct `Logic.Rep.RcOwned` bridge: `c0_rc_inc` satisfies `(multiRcOwnedRep R mh).incValSpec`
verbatim (`<= std3`)! -/
theorem c0_rc_inc_satisfies_incValSpec {β : Type} (R : BytesRep β) (mh : BitVec 64) (Γ : Env) :
    ∀ (xs : Tup Val (multiRcOwnedRep R mh).rep.abi.valTys) (m : Mem 64)
      (Q : Post []) (X : XPost),
    (multiRcOwnedRep R mh).incValSpec xs m Q X →
      Func.wp Γ c0_rc_inc.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨H, a, Rfr, hwf, hshareWf, hm, hQ⟩
  dsimp only [multiRcOwnedRep, rcObjRefOwnedRep] at hwf hshareWf hm hQ ⊢
  have hpa : p = a :=
    rcObjRefArgPred_eq (F := MultiRcHeapInv R mh H ⋆ Rfr) (sep_cast hm (by ac_rfl))
  subst hpa
  apply c0_rc_inc_wp Γ
  dsimp only [c0RcIncSpec]
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip]
    apply hQ H m
    · rw [ite_eq_left hskip]
    · exact hwf
    · exact hm
  · rw [ite_eq_right hskip]
    have ⟨hp0, hsc_ne⟩ : p ≠ 0#64 ∧ isTaggedScalar p ≠ true := not_or.mp hskip
    have hsc_f : isTaggedScalar p = false := Bool.eq_false_iff.mpr hsc_ne
    rcases hwf with rfl | hsc | ⟨e, hHp, hno⟩
    · exact absurd rfl hp0
    · exact absurd hsc hsc_ne
    · have hm_inv : (MultiRcHeapInv R mh H ⋆ (rcObjRefArgPred (p, ()) p ⋆ Rfr)) m :=
        sep_cast hm (by ac_rfl)
      rcases sep_ex_l.mp hm_inv with ⟨regs, hm1⟩
      rcases sep_ex_l.mp hm1 with ⟨live, hm1⟩
      rcases sep_ex_l.mp hm1 with ⟨addrs, hm1⟩
      rcases sep_pure_l.mp hm1 with ⟨hnd, hm1⟩
      rcases sep_pure_l.mp hm1 with ⟨hdomH, hm1⟩
      rcases sep_pure_l.mp hm1 with ⟨hdomL, hm1⟩
      rcases sep_pure_l.mp hm1 with ⟨hbnd, hm1⟩
      have hp_mem : p ∈ addrs := (hdomH p).mp ⟨e, hHp⟩
      obtain ⟨cap, hLp⟩ := (hdomL p).mpr hp_mem
      have hsplit := rcObjsMem_split_mem R live H hnd hp_mem hLp hHp
      rw [hsplit] at hm1
      unfold RcLiveCell RcObjCellAt at hm1
      dsimp only at hm1
      refine ⟨e.hdr,
        region (p + 8#64) (rcObjPayOff R - 8) ⋆
        R.atPtr (p + BitVec.ofNat 64 (rcObjPayOff R)) e.val ⋆
        region (p + BitVec.ofNat 64 (rcObjPayOff R + R.size))
          (cap - (rcObjPayOff R + R.size)) ⋆
        MultiHeapInv mh regs live ⋆
        rcObjsMem R live H (addrs.erase p) ⋆
        rcObjRefArgPred (p, ()) p ⋆ Rfr,
        hno, sep_cast hm1 (by ac_rfl), ?_⟩
      intro m' hm'
      let H' := H.incAt p
      have hH'_eq : H' = H.insert p { e with hdr := e.hdr.incRc } := by
        dsimp only [H', RcObjHeap.incAt]; rw [hHp]
      have hH'_p : H' p = some { e with hdr := e.hdr.incRc } := by
        rw [hH'_eq, RcObjHeap.insert_self]
      have hshare : (multiRcOwnedRep R mh).shareRel H p H' := by
        dsimp only [multiRcOwnedRep, rcObjRefOwnedRep]
        rw [ite_eq_right (by simp [hp0, hsc_f])]
      have hcongr : rcObjsMem R live H (addrs.erase p) = rcObjsMem R live H' (addrs.erase p) :=
        rcObjsMem_congr R (addrs.erase p) fun q hq => by
          have hqp : q ≠ p := ne_of_mem_erase_nodup hnd hq
          exact ⟨rfl, by rw [hH'_eq, RcObjHeap.insert_ne _ hqp]⟩
      have hdomH' : ∀ q, (∃ e', H' q = some e') ↔ q ∈ addrs := fun q => by
        by_cases hqp : q = p
        · subst hqp; exact ⟨fun _ => hp_mem, fun _ => ⟨_, hH'_p⟩⟩
        · rw [hH'_eq, RcObjHeap.insert_ne _ hqp]; exact hdomH q
      have hsplit' := rcObjsMem_split_mem R live H' hnd hp_mem hLp hH'_p
      have hm'_rc : (MultiRcHeapInv R mh H' ⋆ (rcObjRefArgPred (p, ()) p ⋆ Rfr)) m' := by
        refine sep_ex_l.mpr ⟨regs, sep_ex_l.mpr ⟨live, sep_ex_l.mpr ⟨addrs,
          sep_pure_l.mpr ⟨hnd, sep_pure_l.mpr ⟨hdomH', sep_pure_l.mpr ⟨hdomL,
          sep_pure_l.mpr ⟨hbnd, ?_⟩⟩⟩⟩⟩⟩⟩
        rw [hsplit']
        unfold RcLiveCell RcObjCellAt
        dsimp only
        rw [← hcongr]
        exact sep_cast hm' (by ac_rfl)
      exact hQ H' m' hshare (hshareWf H' hshare) (sep_cast hm'_rc (by ac_rfl))

/-- Direct `Logic.Rep.RcOwned` bridge: `c0_rc_is_exclusive` matches `(multiRcOwnedRep R mh).isExcl`
on `MultiRcHeapInv R mh H`. -/
theorem c0_rc_is_exclusive_matches_isExcl {β : Type} (R : BytesRep β) (mh p : BitVec 64)
    (H : RcObjHeap β) (F : Mem 64 → Prop) (Γ : Env) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hwf : RcObjRefWf H p)
    (hm : (MultiRcHeapInv R mh H ⋆ F) m)
    (hQ : ∀ rc : BitVec 32,
      (rc = 1#32 ↔ (multiRcOwnedRep R mh).isExcl H p) →
      (rc = 0#32 ∨ rc = 1#32) →
      Q (rc, ()) m) :
    Func.wp Γ c0_rc_is_exclusive.body (p, ()) m Q X := by
  apply c0_rc_is_exclusive_wp Γ
  dsimp only [c0RcIsExclusiveSpec]
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip]
    refine hQ 0#32 ?_ (Or.inl rfl)
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨hp0, hsc, _⟩
      rcases hskip with rfl | ht
      · exact absurd rfl hp0
      · rw [ht] at hsc; exact Bool.noConfusion hsc
  · rw [ite_eq_right hskip]
    have ⟨hp0, hsc_ne⟩ : p ≠ 0#64 ∧ isTaggedScalar p ≠ true := not_or.mp hskip
    have hsc_f : isTaggedScalar p = false := Bool.eq_false_iff.mpr hsc_ne
    rcases hwf with rfl | hsc | ⟨e, hHp, _⟩
    · exact absurd rfl hp0
    · exact absurd hsc hsc_ne
    · rcases sep_ex_l.mp hm with ⟨regs, hm1⟩
      rcases sep_ex_l.mp hm1 with ⟨live, hm1⟩
      rcases sep_ex_l.mp hm1 with ⟨addrs, hm1⟩
      rcases sep_pure_l.mp hm1 with ⟨hnd, hm1⟩
      rcases sep_pure_l.mp hm1 with ⟨hdomH, hm1⟩
      rcases sep_pure_l.mp hm1 with ⟨hdomL, hm1⟩
      rcases sep_pure_l.mp hm1 with ⟨_, hm1⟩
      have hp_mem : p ∈ addrs := (hdomH p).mp ⟨e, hHp⟩
      obtain ⟨cap, hLp⟩ := (hdomL p).mpr hp_mem
      rw [rcObjsMem_split_mem R live H hnd hp_mem hLp hHp] at hm1
      unfold RcLiveCell RcObjCellAt at hm1
      dsimp only at hm1
      refine ⟨e.hdr,
        region (p + 8#64) (rcObjPayOff R - 8) ⋆
        R.atPtr (p + BitVec.ofNat 64 (rcObjPayOff R)) e.val ⋆
        region (p + BitVec.ofNat 64 (rcObjPayOff R + R.size))
          (cap - (rcObjPayOff R + R.size)) ⋆
        MultiHeapInv mh regs live ⋆
        rcObjsMem R live H (addrs.erase p) ⋆ F,
        sep_cast hm1 (by ac_rfl), ?_⟩
      cases hex : e.hdr.isExcl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine hQ 0#32 ?_ (Or.inl rfl)
        constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨_, _, e', hHp', hex'⟩
          rw [hHp, Option.some.injEq] at hHp'; subst hHp'
          rw [hex] at hex'; exact Bool.noConfusion hex'
      · simp only [↓reduceIte]
        refine hQ 1#32 ?_ (Or.inr rfl)
        exact ⟨fun _ => ⟨hp0, hsc_f, e, hHp, hex⟩, fun _ => rfl⟩

/-- Direct `Logic.Rep.RcOwned` bridge: `c0_rc_dec` advances `MultiRcHeapInv R mh H` to
`MultiRcHeapInv R mh H'` matching `(multiRcOwnedRep R mh).dropRel H p H'` (`RcObjHeap.decAt`)! -/
theorem c0_rc_dec_advances_dropRel {β : Type} (R : BytesRep β) (mh p : BitVec 64)
    (H : RcObjHeap β) (F : Mem 64 → Prop) (Γ : Env)
    (hFreeLeaf : Γ.Has "c0_rc_free_leaf" c0RcFreeLeafSpec)
    (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hwf : RcObjRefWf H p)
    (hm : (MultiRcHeapInv R mh H ⋆ F) m)
    (hQ : ∀ (freed : BitVec 32) (H' : RcObjHeap β) (m' : Mem 64),
      (multiRcOwnedRep R mh).dropRel H p H' →
      (freed = 1#32 ↔ (multiRcOwnedRep R mh).isExcl H p) →
      (MultiRcHeapInv R mh H' ⋆ F) m' →
      Q (freed, ()) m') :
    Func.wp Γ c0_rc_dec.body (mh, p, ()) m Q X := by
  apply c0_rc_dec_wp Γ hFreeLeaf
  dsimp only [c0RcDecSpec]
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip]
    refine hQ 0#32 H m ?_ ?_ hm
    · dsimp only [multiRcOwnedRep, rcObjRefOwnedRep]; rw [ite_eq_left hskip]
    · constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨hp0, hsc, _⟩
        rcases hskip with rfl | ht
        · exact absurd rfl hp0
        · rw [ht] at hsc; exact Bool.noConfusion hsc
  · rw [ite_eq_right hskip]
    have ⟨hp0, hsc_ne⟩ : p ≠ 0#64 ∧ isTaggedScalar p ≠ true := not_or.mp hskip
    have hsc_f : isTaggedScalar p = false := Bool.eq_false_iff.mpr hsc_ne
    rcases hwf with rfl | hsc | ⟨e, hHp, hno⟩
    · exact absurd rfl hp0
    · exact absurd hsc hsc_ne
    · have hle8 : 8 ≤ rcObjPayOff R := le_alignUp 8 R.align_pos
      rcases sep_ex_l.mp hm with ⟨regs, hm1⟩
      rcases sep_ex_l.mp hm1 with ⟨live, hm1⟩
      rcases sep_ex_l.mp hm1 with ⟨addrs, hm1⟩
      rcases sep_pure_l.mp hm1 with ⟨hnd, hm1⟩
      rcases sep_pure_l.mp hm1 with ⟨hdomH, hm1⟩
      rcases sep_pure_l.mp hm1 with ⟨hdomL, hm1⟩
      rcases sep_pure_l.mp hm1 with ⟨hbnd, hm1⟩
      have hp_mem : p ∈ addrs := (hdomH p).mp ⟨e, hHp⟩
      obtain ⟨cap, hLp⟩ := (hdomL p).mpr hp_mem
      have ⟨_, _, hcap_ge, hcap64, _⟩ := hbnd p cap hLp
      have hsplit := rcObjsMem_split_mem R live H hnd hp_mem hLp hHp
      rw [hsplit] at hm1
      cases hpers : e.hdr.isPersistent
      · cases hex : e.hdr.isExcl
        · -- Shared (`rc > 1`): header decremented in place, typed `R.atPtr` & `live` unchanged!
          unfold RcLiveCell RcObjCellAt at hm1
          dsimp only at hm1
          refine ⟨e.hdr,
            region (p + 8#64) (rcObjPayOff R - 8) ⋆
            R.atPtr (p + BitVec.ofNat 64 (rcObjPayOff R)) e.val ⋆
            region (p + BitVec.ofNat 64 (rcObjPayOff R + R.size))
              (cap - (rcObjPayOff R + R.size)) ⋆
            MultiHeapInv mh regs live ⋆
            rcObjsMem R live H (addrs.erase p) ⋆ F, ?_⟩
          simp only [hpers, hex, Bool.false_eq_true, ↓reduceIte]
          have hlt31 : e.hdr.rc.toNat < 2 ^ 31 := by omega
          refine ⟨hlt31, sep_cast hm1 (by ac_rfl), fun m' hm' => ?_⟩
          let H' := H.insert p { e with hdr := e.hdr.decRc }
          have hdrop : (multiRcOwnedRep R mh).dropRel H p H' := by
            dsimp only [multiRcOwnedRep, rcObjRefOwnedRep]
            rw [ite_eq_right (by simp [hp0, hsc_f])]
            dsimp only [RcObjHeap.decAt]
            rw [hHp]; simp [hpers, hex, hlt31, H']
          have hH'_p : H' p = some { e with hdr := e.hdr.decRc } := RcObjHeap.insert_self H p _
          have hcongr : rcObjsMem R live H (addrs.erase p) =
              rcObjsMem R live H' (addrs.erase p) :=
            rcObjsMem_congr R (addrs.erase p) fun q hq => by
              have hqp : q ≠ p := ne_of_mem_erase_nodup hnd hq
              exact ⟨rfl, (RcObjHeap.insert_ne H hqp _).symm⟩
          have hdomH' : ∀ q, (∃ e', H' q = some e') ↔ q ∈ addrs := fun q => by
            by_cases hqp : q = p
            · subst hqp; exact ⟨fun _ => hp_mem, fun _ => ⟨_, hH'_p⟩⟩
            · simp only [H', RcObjHeap.insert_ne _ hqp]; exact hdomH q
          have hm'_rc : (MultiRcHeapInv R mh H' ⋆ F) m' := by
            refine sep_ex_l.mpr ⟨regs, sep_ex_l.mpr ⟨live, sep_ex_l.mpr ⟨addrs,
              sep_pure_l.mpr ⟨hnd, sep_pure_l.mpr ⟨hdomH', sep_pure_l.mpr ⟨hdomL,
              sep_pure_l.mpr ⟨hbnd, ?_⟩⟩⟩⟩⟩⟩⟩
            rw [rcObjsMem_split_mem R live H' hnd hp_mem hLp hH'_p]
            unfold RcLiveCell RcObjCellAt
            dsimp only
            rw [← hcongr]
            exact sep_cast hm' (by ac_rfl)
          refine hQ 0#32 H' m' hdrop ?_ hm'_rc
          constructor
          · intro h; exact absurd h (by decide)
          · rintro ⟨_, _, e', hHp', hex'⟩
            rw [hHp, Option.some.injEq] at hHp'; subst hHp'
            rw [hex] at hex'; exact Bool.noConfusion hex'
        · -- Exclusive (`rc = 1`): `c0_rc_free_leaf` reclaims `(p, cap)` and erases `p`!
          have hm1_u : (MultiHeapInv mh regs live ⋆
              LeanObjHdr.bytesRep.atPtr p e.hdr ⋆
              region (p + 8#64) (cap - 8) ⋆
              (rcObjsMem R live H (addrs.erase p) ⋆ F)) m := by
            have hA : (RcLiveCell R p cap e ⋆
                (MultiHeapInv mh regs live ⋆ rcObjsMem R live H (addrs.erase p) ⋆ F)) m :=
              sep_cast hm1 (by ac_rfl)
            have hB : ((LeanObjHdr.bytesRep.atPtr p e.hdr ⋆ region (p + 8#64) (cap - 8)) ⋆
                (MultiHeapInv mh regs live ⋆ rcObjsMem R live H (addrs.erase p) ⋆ F)) m :=
              sep_mono (P' := LeanObjHdr.bytesRep.atPtr p e.hdr ⋆ region (p + 8#64) (cap - 8))
                (fun _ hx => rcLiveCell_to_hdr_region R hcap_ge hcap64 hx) hA
            exact sep_cast hB (by ac_rfl)
          refine ⟨e.hdr, rcObjsMem R live H (addrs.erase p) ⋆ F, ?_⟩
          simp only [hpers, hex, Bool.false_eq_true, ↓reduceIte]
          refine ⟨regs, live, cap, hLp, by omega, hcap64, hm1_u, fun regs' m' _ hm' => ?_⟩
          let H' := H.erase p
          let live' := live.erase p
          let addrs' := addrs.erase p
          have hdrop : (multiRcOwnedRep R mh).dropRel H p H' := by
            dsimp only [multiRcOwnedRep, rcObjRefOwnedRep]
            rw [ite_eq_right (by simp [hp0, hsc_f])]
            dsimp only [RcObjHeap.decAt]
            rw [hHp]; simp [hpers, hex, H']
          have hcongr : rcObjsMem R live H addrs' = rcObjsMem R live' H' addrs' :=
            rcObjsMem_congr R addrs' fun q hq => by
              have hqp : q ≠ p := ne_of_mem_erase_nodup hnd hq
              exact ⟨(AllocMap.erase_ne live hqp).symm, (RcObjHeap.erase_ne H hqp).symm⟩
          have hnd' : addrs'.Nodup := List.Nodup.erase p hnd
          have hdomH' : ∀ q, (∃ e', H' q = some e') ↔ q ∈ addrs' := fun q => by
            by_cases hqp : q = p
            · subst hqp
              exact ⟨fun ⟨_, h⟩ => by simp [H'] at h,
                fun hm => absurd hm (List.Nodup.not_mem_erase hnd)⟩
            · simp only [H', RcObjHeap.erase_ne _ hqp, addrs', List.mem_erase_of_ne hqp]
              exact hdomH q
          have hdomL' : ∀ q, (∃ c, live' q = some c) ↔ q ∈ addrs' := fun q => by
            by_cases hqp : q = p
            · subst hqp
              exact ⟨fun ⟨_, h⟩ => by simp [live'] at h,
                fun hm => absurd hm (List.Nodup.not_mem_erase hnd)⟩
            · simp only [live', AllocMap.erase_ne _ hqp, addrs', List.mem_erase_of_ne hqp]
              exact hdomL q
          have hbnd' : ∀ q c, live' q = some c →
              q ≠ 0#64 ∧ q.toNat % 16 = 0 ∧ rcObjPayOff R + R.size ≤ c ∧
              c ≤ 2 ^ 64 ∧ q.toNat + c < 2 ^ 64 := by
            intro q c hq
            by_cases hqp : q = p
            · subst hqp; simp [live'] at hq
            · dsimp only [live'] at hq; rw [AllocMap.erase_ne _ hqp] at hq; exact hbnd q c hq
          have hm'_rc : (MultiRcHeapInv R mh H' ⋆ F) m' := by
            refine sep_ex_l.mpr ⟨regs', sep_ex_l.mpr ⟨live', sep_ex_l.mpr ⟨addrs',
              sep_pure_l.mpr ⟨hnd', sep_pure_l.mpr ⟨hdomH', sep_pure_l.mpr ⟨hdomL',
              sep_pure_l.mpr ⟨hbnd', ?_⟩⟩⟩⟩⟩⟩⟩
            rw [← hcongr]
            exact sep_cast hm' (by ac_rfl)
          exact hQ 1#32 H' m' hdrop ⟨fun _ => ⟨hp0, hsc_f, e, hHp, hex⟩, fun _ => rfl⟩ hm'_rc
      · -- Persistent (`rc = 0`): read-only no-op preserving typed `R.atPtr`!
        unfold RcLiveCell RcObjCellAt at hm1
        dsimp only at hm1
        refine ⟨e.hdr,
          region (p + 8#64) (rcObjPayOff R - 8) ⋆
          R.atPtr (p + BitVec.ofNat 64 (rcObjPayOff R)) e.val ⋆
          region (p + BitVec.ofNat 64 (rcObjPayOff R + R.size))
            (cap - (rcObjPayOff R + R.size)) ⋆
          MultiHeapInv mh regs live ⋆
          rcObjsMem R live H (addrs.erase p) ⋆ F, ?_⟩
        simp only [hpers, ↓reduceIte]
        have hdrop : (multiRcOwnedRep R mh).dropRel H p H := by
          dsimp only [multiRcOwnedRep, rcObjRefOwnedRep]
          rw [ite_eq_right (by simp [hp0, hsc_f])]
          exact (RcObjHeap.decAt_of_persistent hHp hpers).symm
        refine ⟨sep_cast hm1 (by ac_rfl), hQ 0#32 H m hdrop ?_ hm⟩
        constructor
        · intro h; exact absurd h (by decide)
        · rintro ⟨_, _, e', hHp', hex'⟩
          rw [hHp, Option.some.injEq] at hHp'; subst hHp'
          unfold LeanObjHdr.isPersistent at hpers
          unfold LeanObjHdr.isExcl at hex'
          simp only [beq_iff_eq] at hpers hex'
          rw [hpers] at hex'
          exact absurd hex' (by decide)

/-- Initialize an empty `MultiRcHeapInv R mh RcObjHeap.empty` from an empty `MultiHeapInv`. -/
theorem multiRcHeapInv_of_empty {β : Type} (R : BytesRep β) {mh : BitVec 64}
    {regs : List RegionEntry} {m : Mem 64}
    (hm : MultiHeapInv mh regs AllocMap.empty m) :
    MultiRcHeapInv R mh RcObjHeap.empty m := by
  refine ⟨regs, AllocMap.empty, [], List.nodup_nil,
    fun _ => ⟨fun ⟨_, h⟩ => by simp [RcObjHeap.empty] at h, fun h => nomatch h⟩,
    fun _ => ⟨fun ⟨_, h⟩ => by simp [AllocMap.empty] at h, fun h => nomatch h⟩,
    fun _ _ h => by simp [AllocMap.empty] at h, ?_⟩
  unfold rcObjsMem
  rwa [sep_emp]

/-- Insert a freshly allocated exclusive constructor object (`rc = 1`) with initialized payload
`R.atPtr (p + BitVec.ofNat 64 (rcObjPayOff R)) v` into `MultiRcHeapInv R mh H`. -/
theorem multiRcHeapInv_insert_fresh {β : Type} (R : BytesRep β) {mh p : BitVec 64}
    {regs : List RegionEntry} {live : AllocMap} {addrs : List (BitVec 64)} {H : RcObjHeap β}
    {cap : Nat} {hdr : LeanObjHdr} {v : β} {F : Mem 64 → Prop} {m : Mem 64}
    (hnd : addrs.Nodup)
    (hdomH : ∀ q, (∃ e, H q = some e) ↔ q ∈ addrs)
    (hdomL : ∀ q, (∃ c, live q = some c) ↔ q ∈ addrs)
    (hbnd : ∀ q c, live q = some c →
      q ≠ 0#64 ∧ q.toNat % 16 = 0 ∧ rcObjPayOff R + R.size ≤ c ∧
      c ≤ 2 ^ 64 ∧ q.toNat + c < 2 ^ 64)
    (hp_ne : p ≠ 0#64) (hp_al : p.toNat % 16 = 0)
    (hcap_ge : rcObjPayOff R + R.size ≤ cap) (hcap_fit : p.toNat + cap < 2 ^ 64)
    (hfresh : live p = none)
    (hm : (MultiHeapInv mh regs (live.insert p cap) ⋆
           rcObjsMem R live H addrs ⋆
           LeanObjHdr.bytesRep.atPtr p hdr ⋆
           region (p + 8#64) (rcObjPayOff R - 8) ⋆
           R.atPtr (p + BitVec.ofNat 64 (rcObjPayOff R)) v ⋆
           region (p + BitVec.ofNat 64 (rcObjPayOff R + R.size))
             (cap - (rcObjPayOff R + R.size)) ⋆ F) m) :
    (MultiRcHeapInv R mh (H.insert p { hdr := hdr, val := v }) ⋆ F) m := by
  have hp_not_mem : p ∉ addrs := fun hmem => by
    obtain ⟨c, hc⟩ := (hdomL p).mpr hmem
    rw [hfresh] at hc; nomatch hc
  let eNew : RcObjEntry β := { hdr := hdr, val := v }
  let live' := live.insert p cap
  let H' := H.insert p eNew
  have hcongr : rcObjsMem R live H addrs = rcObjsMem R live' H' addrs :=
    rcObjsMem_congr R addrs fun q hq => by
      have hqp : q ≠ p := fun heq => hp_not_mem (heq ▸ hq)
      exact ⟨(AllocMap.insert_ne live hqp cap).symm, (RcObjHeap.insert_ne H hqp eNew).symm⟩
  refine sep_ex_l.mpr ⟨regs, sep_ex_l.mpr ⟨live', sep_ex_l.mpr ⟨p :: addrs,
    sep_pure_l.mpr ⟨List.nodup_cons.mpr ⟨hp_not_mem, hnd⟩,
    sep_pure_l.mpr ⟨fun q => by
      by_cases hqp : q = p
      · subst hqp; simp [RcObjHeap.insert_self]
      · simp [hqp, hdomH q],
    sep_pure_l.mpr ⟨fun q => by
      by_cases hqp : q = p
      · subst hqp; simp [live', AllocMap.insert_self]
      · simp [live', hqp, hdomL q],
    sep_pure_l.mpr ⟨fun q c hqc => by
      by_cases hqp : q = p
      · subst hqp
        simp only [live', AllocMap.insert_self, Option.some.injEq] at hqc
        subst hqc
        exact ⟨hp_ne, hp_al, hcap_ge, by omega, hcap_fit⟩
      · dsimp only [live'] at hqc; rw [AllocMap.insert_ne _ hqp] at hqc
        exact hbnd q c hqc, ?_⟩⟩⟩⟩⟩⟩⟩
  simp only [rcObjsMem, live', AllocMap.insert_self, RcObjHeap.insert_self]
  unfold RcLiveCell RcObjCellAt
  dsimp only
  rw [← hcongr]
  exact sep_cast hm (by ac_rfl)

/-- FBIP / COW in-place exclusive payload update on `MultiRcHeapInv R mh H`:
extracts `R.atPtr (p + BitVec.ofNat 64 (rcObjPayOff R)) e.val` for an exclusive object and
re-wraps updated `v'` into `MultiRcHeapInv R mh (H.setVal p v')`! -/
theorem multiRcHeapInv_cow_update {β : Type} (R : BytesRep β) {mh p : BitVec 64}
    {H : RcObjHeap β} {e : RcObjEntry β} {F : Mem 64 → Prop} {m : Mem 64}
    (hHp : H p = some e)
    (hm : (MultiRcHeapInv R mh H ⋆ F) m) :
    ∃ (G : Mem 64 → Prop),
      (R.atPtr (p + BitVec.ofNat 64 (rcObjPayOff R)) e.val ⋆ G) m ∧
      ∀ (v' : β) (m' : Mem 64),
        (R.atPtr (p + BitVec.ofNat 64 (rcObjPayOff R)) v' ⋆ G) m' →
        (MultiRcHeapInv R mh (H.setVal p v') ⋆ F) m' := by
  rcases sep_ex_l.mp hm with ⟨regs, hm1⟩
  rcases sep_ex_l.mp hm1 with ⟨live, hm1⟩
  rcases sep_ex_l.mp hm1 with ⟨addrs, hm1⟩
  rcases sep_pure_l.mp hm1 with ⟨hnd, hm1⟩
  rcases sep_pure_l.mp hm1 with ⟨hdomH, hm1⟩
  rcases sep_pure_l.mp hm1 with ⟨hdomL, hm1⟩
  rcases sep_pure_l.mp hm1 with ⟨hbnd, hm1⟩
  have hp_mem : p ∈ addrs := (hdomH p).mp ⟨e, hHp⟩
  obtain ⟨cap, hLp⟩ := (hdomL p).mpr hp_mem
  rw [rcObjsMem_split_mem R live H hnd hp_mem hLp hHp] at hm1
  unfold RcLiveCell RcObjCellAt at hm1
  dsimp only at hm1
  refine ⟨LeanObjHdr.bytesRep.atPtr p e.hdr ⋆
    region (p + 8#64) (rcObjPayOff R - 8) ⋆
    region (p + BitVec.ofNat 64 (rcObjPayOff R + R.size))
      (cap - (rcObjPayOff R + R.size)) ⋆
    MultiHeapInv mh regs live ⋆
    rcObjsMem R live H (addrs.erase p) ⋆ F,
    sep_cast hm1 (by ac_rfl), ?_⟩
  intro v' m' hm'
  let H' := H.setVal p v'
  have hH'_eq : H' = H.insert p { e with val := v' } := by
    dsimp only [H', RcObjHeap.setVal]; rw [hHp]
  have hH'_p : H' p = some { e with val := v' } := by
    rw [hH'_eq, RcObjHeap.insert_self]
  have hcongr : rcObjsMem R live H (addrs.erase p) = rcObjsMem R live H' (addrs.erase p) :=
    rcObjsMem_congr R (addrs.erase p) fun q hq => by
      have hqp : q ≠ p := ne_of_mem_erase_nodup hnd hq
      exact ⟨rfl, by rw [hH'_eq, RcObjHeap.insert_ne _ hqp]⟩
  have hdomH' : ∀ q, (∃ e', H' q = some e') ↔ q ∈ addrs := fun q => by
    by_cases hqp : q = p
    · subst hqp; exact ⟨fun _ => hp_mem, fun _ => ⟨_, hH'_p⟩⟩
    · rw [hH'_eq, RcObjHeap.insert_ne _ hqp]; exact hdomH q
  refine sep_ex_l.mpr ⟨regs, sep_ex_l.mpr ⟨live, sep_ex_l.mpr ⟨addrs,
    sep_pure_l.mpr ⟨hnd, sep_pure_l.mpr ⟨hdomH', sep_pure_l.mpr ⟨hdomL,
    sep_pure_l.mpr ⟨hbnd, ?_⟩⟩⟩⟩⟩⟩⟩
  rw [rcObjsMem_split_mem R live H' hnd hp_mem hLp hH'_p]
  unfold RcLiveCell RcObjCellAt
  dsimp only
  rw [← hcongr]
  exact sep_cast hm' (by ac_rfl)

end

end LeanQbe.T.Std.Alloc.Growable.Proofs.RcObj
