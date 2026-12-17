/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Logic.FrameCalc

/-!
# Shared FrameCalc & Domain Helpers for Sweep Simulation & Cone (`Proofs.Sweep.SimHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

/-! ## 1. Local Kitten Sub-Array Pointer Lemmas & `kittenMem` Views -/

private theorem sim_scrLen_eq (L : KittenLayout) : L.scrLen = L.k6Base + L.slabLen :=
  Nat.add_assoc L.k6Base L.k6Fixed L.acap

private theorem sim_k6Base_split (L : KittenLayout) : L.k6Base = 1280 + L.maxV + L.maxV := by
  unfold KittenLayout.k6Base; rw [Nat.two_mul, Nat.add_assoc]

public theorem swp_ptr_flags (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (6 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oFlags) :=
  k1_ptr_flags kPtr hE

public theorem swp_ptr_vals (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oVals) :=
  k1_ptr_vals kPtr hE

public theorem swp_ptr_clOff (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64
      ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> (1 : Nat)) +
        (E.mc32 <<< (2 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have hb := (kittenSub_effV_bounds hE).2.1
  have hm := (kittenSub_maxCl_bounds hE).2
  have hmv := kittenSub_mv32_toNat hE; have hmc := kittenSub_mc32_toNat hE
  have h12_le : 12 * E.effV ≤ 12 * 8192 := Nat.mul_le_mul_left 12 hb
  have h12 : ((12 : BitVec 32) * E.mv32).toNat = 12 * E.effV := by
    rw [BitVec.toNat_mul, hmv, show (12 : BitVec 32).toNat = 12 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h12_le (by decide))]
  have ha1_le : 32 + 12 * E.effV ≤ 32 + 12 * 8192 := Nat.add_le_add_left h12_le 32
  have ha1 : ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32).toNat = 32 + 12 * E.effV := by
    rw [BitVec.toNat_add, h12, show (32 : BitVec 32).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ha1_le (by decide))]
  have hsh1 : (E.mv32 >>> (1 : Nat)).toNat = E.effV / 2 := by
    rw [BitVec.toNat_ushiftRight, hmv, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hwl_le : E.oWLink ≤ 32 + 12 * 8192 + 8192 :=
    Nat.add_le_add ha1_le (Nat.le_trans (Nat.div_le_self E.effV 2) hb)
  have ha2 : ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> (1 : Nat))).toNat =
      E.oWLink := by
    rw [BitVec.toNat_add, ha1, hsh1]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hwl_le (by decide))
  have hmc4_le : 4 * E.maxCl ≤ 4 * 32768 := Nat.mul_le_mul_left 4 hm
  have hsh2 : (E.mc32 <<< (2 : Nat)).toNat = 4 * E.maxCl := by
    rw [BitVec.toNat_shiftLeft, hmc, Nat.shiftLeft_eq, show 2 ^ 2 = 4 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hmc4_le (by decide))]
  have ha3 : ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> (1 : Nat)) +
      (E.mc32 <<< (2 : Nat))).toNat = E.oClOff := by
    rw [BitVec.toNat_add, ha2, hsh2]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hwl_le hmc4_le) (by decide))
  exact sweep_addr_u32 kPtr _ ha3

public theorem swp_ptr_clSz_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClSz) :=
  k1_ptr_clsz_step kPtr hE

public theorem swp_ptr_arena_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) + BitVec.setWidth 64 E.mc32 * 4 +
      BitVec.setWidth 64 ((3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) :=
  k1_ptr_arena_step kPtr hE

@[expose] public def kittenSimRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
    (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena

public theorem kittenMem_eq_sim (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    kittenMem E kPtr ks =
      (array (t := i32) kPtr (kittenHdrWords ks) ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
       array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
       kittenSimRest E kPtr ks) := by
  fperm [kittenMem, kittenSimRest]

public theorem kittenTailEq_trans {L : KittenLayout} {ks0 ks1 ks2 : KittenState}
    (h01 : kittenTailEq L ks0 ks1) (h12 : kittenTailEq L ks1 ks2) :
    kittenTailEq L ks0 ks2 :=
  ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, fun v hv1 hv2 => by
    have a := h01.2.2 v hv1 hv2
    have b := h12.2.2 v (h01.1 ▸ hv1) (h01.2.1 ▸ hv2)
    exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
      b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1,
      b.2.2.2.2.2.1.trans a.2.2.2.2.2.1, b.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.1,
      b.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.trans a.2.2.2.2.2.2.2.2⟩⟩

@[expose] public def kittenCoreRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
  array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
    (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units

public theorem kittenMem_eq_core (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    kittenMem E kPtr ks =
      (array (t := i32) kPtr (kittenHdrWords ks) ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
       kittenCoreRest E kPtr ks) := by
  fperm [kittenMem, kittenCoreRest]

public theorem sim_join_scratch {h : FullHdr} {L : KittenLayout} {E : KittenSub}
    {scr : List (BitVec 32)} {ks' : KittenState} {R0 : Mem 64 → Prop} {m : Mem 64}
    (hL_scr : L.scrLen = h.scratch_cap.toNat)
    (hscr_len : scr.length = h.scratch_cap.toNat)
    (hE : E.Valid) (hEc : E.cap = L) (hsh' : ks'.ShapesOk E) (hmv' : ks'.max_v = E.mv32)
    (hm : (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
      kittenMem E (L.kPtr h.scratch_buf) ks' ⋆ R0) m) :
    let scr' := scr.take L.k6Base ++ kittenToSlab ks'
    scr'.length = h.scratch_cap.toNat ∧
    (∀ i < L.k6Base, scr'[i]? = scr[i]?) ∧
    kittenStateOfScratch L scr' = ks' ∧
    (array (t := i32) h.scratch_buf scr' ⋆ R0) m := by
  intro scr'
  have hscr_L : scr.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hkb_le : L.k6Base ≤ scr.length := by
    rw [hscr_L, sim_scrLen_eq]; exact Nat.le_add_right _ _
  have htk_len : (scr.take L.k6Base).length = L.k6Base := List.length_take_of_le hkb_le
  have hscr'_len : scr'.length = h.scratch_cap.toNat := by
    dsimp only [scr']
    rw [List.length_append, htk_len, kittenToSlab_length hE hsh', hEc, ← sim_scrLen_eq, hL_scr]
  have hpre : ∀ i < L.k6Base, scr'[i]? = scr[i]? := fun i hi => by
    rw [List.getElem?_append_left (htk_len.symm ▸ hi), List.getElem?_take_of_lt hi]
  have hof : kittenStateOfScratch L scr' = ks' := by
    unfold kittenStateOfScratch scr'
    rw [List.drop_append_of_le_length (by rw [htk_len]; exact Nat.le_refl _)]
    simp [← hEc, kittenOfSlab_toSlab hE hsh' hmv']
  have hm_arr : (array (t := i32) h.scratch_buf scr' ⋆ R0) m := by
    have hjoin := kitten_append_eq_array_scratch hE (p := h.scratch_buf) (hEc ▸ htk_len) hsh'
    rw [hEc] at hjoin; rwa [hjoin] at hm
  exact ⟨hscr'_len, hpre, hof, hm_arr⟩

/-! ## 2. Pointer & BitVec Arithmetic Helpers -/

public theorem sim_minScr_of_kInv {h : FullHdr} {P : (Nat → Bool) → Prop} {scr : List (BitVec 32)}
    (hK : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)) :
    kittenMinScr ≤ h.scratch_cap.toNat :=
  (kittenMaxVars_pos_bounds
    (Nat.lt_of_lt_of_le (by decide : 0 < 256) (Nat.le_trans hK.heff.1 hK.heff.2.1))).1

public theorem sim_mv32_eq {cap : Nat} (hge : kittenMinScr ≤ cap) :
    (BitVec.ofNat 64 (kittenMaxVars cap)).setWidth 32 = (kittenLayoutOfCap cap).mv32 := by
  have hb := (kittenMaxVars_bounds hge).2.1
  apply BitVec.eq_of_toNat_eq; dsimp only [kittenLayoutOfCap]
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, KittenLayout.mv32, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb (by decide))]

private theorem sim_bv32_shl1_toNat {a : BitVec 32} (h : 2 * a.toNat < 2 ^ 32) :
    (a <<< (1 : Nat)).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem sim_zext64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem sim_kPtr_eq (L : KittenLayout) (hL : L.Valid) (pScr : BitVec 64) :
    pScr + BitVec.setWidth 64 ((1280 : BitVec 32) + (L.mv32 <<< (1 : Nat))) * 4 = L.kPtr pScr := by
  have hmv := kittenLayout_mv32_toNat hL
  have h2le : 2 * L.maxV ≤ 2 * 8192 := Nat.mul_le_mul_left 2 hL.2.1
  have hsh : (L.mv32 <<< (1 : Nat)).toNat = 2 * L.maxV := by
    rw [sim_bv32_shl1_toNat (by rw [hmv]; exact Nat.lt_of_le_of_lt h2le (by decide)), hmv]
  have ha : ((1280 : BitVec 32) + (L.mv32 <<< (1 : Nat))).toNat = L.k6Base := by
    rw [BitVec.toNat_add, hsh, show (1280 : BitVec 32).toNat = 1280 from rfl]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left h2le 1280) (by decide))
  exact sweep_addr_u32 pScr _ ha

public theorem sim_hdr_set_phase (ks : KittenState) (ph : BitVec 32) :
    (kittenHdrWords ks).set (76 / 4) ph = kittenHdrWords { ks with phase := ph } := rfl

public theorem sim_hdr_set_nassump (ks : KittenState) (na : BitVec 32) :
    (kittenHdrWords ks).set (60 / 4) na = kittenHdrWords { ks with nassump := na } := rfl

/-! ## 3. `KittenInv`, `kittenTailEq`, `SweepConeOk`, & `SweepHwmOk` Preservation -/

private theorem sim_fl_bit0_and2 (fl b : BitVec 32) (h : (fl &&& 2#32) = 0#32) :
    (((fl &&& ~~~1#32) ||| (b &&& 1#32)) &&& 2#32) = 0#32 := by
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc, BitVec.and_assoc,
    show (~~~1#32 &&& 2#32 : BitVec 32) = 2#32 from rfl,
    show (1#32 &&& 2#32 : BitVec 32) = 0#32 from rfl, h, BitVec.and_zero, BitVec.or_zero]

public theorem kittenInv_set_flags_bit0 {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {i : Nat} (hi : i < ks.max_v.toNat) (b : BitVec 32)
    (hinv : KittenInv L P ks) :
    let v := (ks.flags[i]?.getD 0#32 &&& ~~~1#32) ||| (b &&& 1#32)
    KittenInv L P { ks with flags := ks.flags.set i v } := by
  intro v
  have hcl := hinv.clauses; have hsh := hinv.shapes
  have hi_eff : i < (kittenSubOf L ks.max_v.toNat).effV := by
    rw [kittenSubOf_effV hinv.heff]; exact hi
  refine ⟨hinv.heff, { hsh with flags_len := by simp [hsh.flags_len] },
    kittenClausesOk_cast hcl (h_fl := Or.inr fun u hu => by
      by_cases hui : u = i
      · subst hui
        rw [List.getElem?_set_self (hsh.flags_len.symm ▸ hi_eff), Option.getD_some]
        exact sim_fl_bit0_and2 _ _ (hcl.flags_clean u hu)
      · rw [List.getElem?_set_ne (Ne.symm hui)]; exact hcl.flags_clean u hu),
    hinv.watches, kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩

public theorem kittenTailEq_set_flags {L : KittenLayout} {ks : KittenState}
    {i : Nat} (hi : i < ks.nv.toNat) (val : BitVec 32) :
    kittenTailEq L ks { ks with flags := ks.flags.set i val } :=
  ⟨rfl, rfl, fun _ hv _ =>
    ⟨rfl, rfl, List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hv)),
      rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

public theorem kittenInv_set_hdrTail0 {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (v : BitVec 32) (hinv : KittenInv L P ks) :
    KittenInv L P { ks with hdrTail := ks.hdrTail.set 0 v } :=
  ⟨hinv.heff, { hinv.shapes with hdrTail_len := by simp [hinv.shapes.hdrTail_len] },
    { hinv.clauses with
      nunits_le := by
        simpa [List.getElem?_set_ne (by decide : 0 ≠ 4)] using hinv.clauses.nunits_le
      units_ok := fun i hi => by
        simp only [List.getElem?_set_ne (by decide : 0 ≠ 4)] at hi
        exact hinv.clauses.units_ok i hi
      fail_cid_ok := by
        simpa [List.getElem?_set_ne (by decide : 0 ≠ 1)] using hinv.clauses.fail_cid_ok },
    hinv.watches, kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩

public theorem kittenInv_set_phase {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (v : BitVec 32) (hinv : KittenInv L P ks) :
    KittenInv L P { ks with phase := v } :=
  kittenInv_cast hinv { hinv.shapes with }

public theorem kittenTailEq_set_phase {L : KittenLayout} (ks : KittenState) (v : BitVec 32) :
    kittenTailEq L ks { ks with phase := v } :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

public theorem kittenInv_set_nassump0 {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) :
    KittenInv L P { ks with nassump := 0#32 } :=
  ⟨hinv.heff, { hinv.shapes with },
    { hinv.clauses with
      nassump_le := by simp
      assump_ok := fun _ hi => by simp at hi },
    hinv.watches, kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩

public theorem kittenTailEq_set_nassump {L : KittenLayout} (ks : KittenState) (v : BitVec 32) :
    kittenTailEq L ks { ks with nassump := v } :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

public theorem sweepKExt_eq_of_prefix {L : KittenLayout} {scr scr' : List (BitVec 32)}
    (hlen : L.k6Base ≤ scr.length) (hlen' : L.k6Base ≤ scr'.length)
    (hpre : ∀ i < L.k6Base, scr'[i]? = scr[i]?) :
    sweepKExt L scr' = sweepKExt L scr := by
  have _ := hlen; have _ := hlen'
  refine List.ext_getElem? fun i => ?_
  unfold sweepKExt
  by_cases hi : i < L.maxV
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi,
      List.getElem?_drop, List.getElem?_drop]
    exact hpre _ (sim_k6Base_split L ▸ Nat.add_lt_add_left hi (1280 + L.maxV))
  · have hge := Nat.le_of_not_lt hi
    rw [List.getElem?_eq_none (Nat.le_trans (List.length_take_le _ _) hge),
      List.getElem?_eq_none (Nat.le_trans (List.length_take_le _ _) hge)]

public theorem sweepConeOk_of_sim {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {nv : Nat} (hc : SweepConeOk F_cur h vs nv)
    (fuel' : BitVec 64) (sig' : List (BitVec 64)) (gu' scr' : List (BitVec 32))
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hscr'_len : scr'.length = h.scratch_cap.toNat)
    (hpre : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = vs.scratch_buf[i]?)
    (hinv' : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
      (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'))
    (hnv' : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv) :
    SweepConeOk F_cur (h.set_fuel fuel')
      { vs with sim_sig := sig', glue_used := gu', scratch_buf := scr' } nv := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hkb_le : L.k6Base ≤ h.scratch_cap.toNat := by
    rw [← kittenLayoutOfCap_scrLen hc.scr_ge, sim_scrLen_eq]; exact Nat.le_add_right _ _
  have hkext_eq : sweepKExt L scr' = sweepKExt L vs.scratch_buf :=
    sweepKExt_eq_of_prefix (hscr_len.symm ▸ hkb_le) (hscr'_len.symm ▸ hkb_le) hpre
  have hks_nv_le :
      (kittenStateOfScratch L vs.scratch_buf).nv.toNat ≤ kittenMaxVars h.scratch_cap.toNat := by
    have h1 := hc.inv.clauses.nv_le
    change (kittenStateOfScratch L vs.scratch_buf).nv.toNat ≤ _ at h1
    rw [kittenSubOf_effV hc.inv.heff] at h1
    exact Nat.le_trans h1 hc.inv.heff.2.1
  have hk_ext_lt : ∀ k < (kittenStateOfScratch L vs.scratch_buf).nv.toNat,
      1280 + kittenMaxVars h.scratch_cap.toNat + k < L.k6Base := fun k hk =>
    sweep_k6_sub_add_lt (Nat.lt_of_lt_of_le hk hks_nv_le) (Nat.le_refl L.k6Base)
  refine
    { nv_pos := hc.nv_pos
      nv_le_maxV := hc.nv_le_maxV
      nv_le_cv := hc.nv_le_cv
      ks_nv_le_cv := by
        change (kittenStateOfScratch L scr').nv.toNat ≤ _; rw [hnv']; exact hc.ks_nv_le_cv
      cone_lt := hc.cone_lt
      cone_nodup := hc.cone_nodup
      kimp_ok := fun i hi => by
        have hi_b : 1280 + i < L.k6Base :=
          Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hi hc.nv_le_maxV) 1280)
            (sim_k6Base_split L ▸ Nat.le_add_right _ _)
        change (let ki := scr'[1280 + i]?.getD 0xFFFFFFFF#32;
          ki = 0xFFFFFFFF#32 ∨ (ki.toNat < (kittenStateOfScratch L scr').nv.toNat ∧
            scr'[1280 + kittenMaxVars h.scratch_cap.toNat + ki.toNat]? = vs.work_stk1[i]?))
        rw [hpre (1280 + i) hi_b, hnv']
        rcases hc.kimp_ok i hi with hff | ⟨hlt, heq⟩
        · exact Or.inl hff
        · exact Or.inr ⟨hlt, by rw [hpre _ (hk_ext_lt _ hlt)]; exact heq⟩
      kext_lt := fun ki hki => by
        change ki < (kittenStateOfScratch L scr').nv.toNat at hki; rw [hnv'] at hki
        change (scr'[1280 + kittenMaxVars h.scratch_cap.toNat + ki]?.getD 0#32).toNat < _
        rw [hpre _ (hk_ext_lt ki hki)]; exact hc.kext_lt ki hki
      kext_nodup := fun a ha b hb hab => by
        change a < (kittenStateOfScratch L scr').nv.toNat at ha
        change b < (kittenStateOfScratch L scr').nv.toNat at hb
        rw [hnv'] at ha hb
        change scr'[1280 + kittenMaxVars h.scratch_cap.toNat + a]? ≠
          scr'[1280 + kittenMaxVars h.scratch_cap.toNat + b]?
        rw [hpre _ (hk_ext_lt a ha), hpre _ (hk_ext_lt b hb)]
        exact hc.kext_nodup a ha b hb hab
      scr_ge := hc.scr_ge
      inv := by
        change KittenInv L (ConeModelSet F_cur (sweepKExt L scr')
          (kittenStateOfScratch L scr').nv.toNat) (kittenStateOfScratch L scr')
        rw [hkext_eq, hnv']; exact hinv' }

public theorem sweepHwmOk_setFuel_of_tailEq {h : FullHdr} {gu scr scr' : List (BitVec 32)}
    (hhw : SweepHwmOk h gu scr)
    (htl : kittenTailEq (kittenLayoutOfCap h.scratch_cap.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'))
    (fuel' : BitVec 64) :
    SweepHwmOk (h.set_fuel fuel') gu scr' := by
  dsimp only [SweepHwmOk] at hhw ⊢
  rcases hhw with ⟨hc, hge⟩
  have hc' : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') := by
    rcases hge with hff | hnv_le
    · left; simp [hff]
    · rcases hc with hff | ⟨hlo, hhi, hev, hle, hcl⟩
      · exact Or.inl hff
      · refine Or.inr ⟨htl.2.1 ▸ hlo, htl.2.1 ▸ hhi, htl.2.1 ▸ hev,
          htl.2.1 ▸ hle, fun v h1 h2 => ?_⟩
        have h2' : v <
            (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).max_v.toNat :=
          htl.2.1 ▸ h2
        have heq := htl.2.2 v (Nat.le_trans hnv_le h1) h2'
        have h0 := hcl v h1 h2'
        rw [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1,
          heq.2.2.2.2.2.1, heq.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.2]
        exact h0
  have hge' : gu[swpGuHwm]? = some 0xFFFFFFFF#32 ∨
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv.toNat ≤
        (gu[swpGuHwm]?.getD 0#32).toNat := by
    rw [htl.1]; exact hge
  exact ⟨hc', hge'⟩

public theorem sim_unsat_empty_assump {F_cur : List (List Nat)} {ws : List (BitVec 32)}
    {nv : Nat} {L : KittenLayout} {scr : List (BitVec 32)}
    (hna : (kittenStateOfScratch L scr).nassump = 0#32)
    (hunsat : ∀ β, ConeModelSet F_cur ws nv β →
      ¬ (unitsCnf (kittenAssumpLits (kittenStateOfScratch L scr))).Sat β) :
    (cnfOfClauses F_cur).Unsat := by
  rw [CNF.unsat_iff_not_sat]
  intro α hα
  have hnil : kittenAssumpLits (kittenStateOfScratch L scr) = [] := by
    unfold kittenAssumpLits; rw [hna]; simp
  apply hunsat (fun i => α (ws[i]?.getD 0#32).toNat) ⟨α, hα, fun _ _ => rfl⟩
  rw [hnil, sat_unitsCnf_iff]
  intro _ hl; cases hl

/-! ## 4. Pure Cone Arithmetic, `Nodup`, & Scratchpad Exit Lemmas -/

/-- Map a local Kitten literal back to a global literal through a variable map `ws`. -/
@[expose] public noncomputable def coneLift (ws : List (BitVec 32)) (l : Nat) : Nat :=
  2 * (ws[l / 2]?.getD 0#32).toNat + l % 2

private theorem cone_nodup_not_mem_erase {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {m : α}, xs.Nodup → m ∉ xs.erase m
  | [], _, _ => by simp
  | x :: xs, m, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.erase_cons]; split
    · next he => have : x = m := beq_iff_eq.mp he; subst this; exact hnd.1
    · next hne =>
      rw [List.mem_cons]; rintro (rfl | hm)
      · simp at hne
      · exact cone_nodup_not_mem_erase hnd.2 hm

public theorem cone_nodup_subset_length {n : Nat} :
    ∀ {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n := by
  induction n with
  | zero =>
    intro xs _ hlt; cases xs with
    | nil => exact Nat.zero_le 0
    | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero x)
  | succ m ih =>
    intro xs hnd hlt
    by_cases hm : m ∈ xs
    · have hlt' : ∀ x ∈ xs.erase m, x < m := fun x hx =>
        sweep_lt_of_lt_succ_ne (hlt x (List.mem_of_mem_erase hx))
          fun heq => cone_nodup_not_mem_erase hnd (heq ▸ hx)
      have hlen := ih (hnd.erase m) hlt'
      rw [← Nat.sub_add_cancel (List.length_pos_of_mem hm), ← List.length_erase_of_mem hm]
      exact Nat.add_le_add_right hlen 1
    · exact Nat.le_trans
        (ih hnd fun x hx => sweep_lt_of_lt_succ_ne (hlt x hx) fun heq => hm (heq ▸ hx))
        (Nat.le_succ m)

public theorem cone_inj_lt_of_missing (f : Nat → Nat) {m n : Nat}
    (hinj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (hlt : ∀ i, i < m → f i < n) {y : Nat} (hy : y < n) (hmiss : ∀ i, i < m → f i ≠ y) :
    m < n :=
  Nat.lt_of_not_ge fun hle => by
    have hnd : ((List.range m).map f).Nodup := List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      simp only [List.length_map, List.length_range] at hi hj
      simp only [List.getElem_map, List.getElem_range]
      exact fun heq => Nat.ne_of_lt hij (hinj i j hi hj heq)
    have hmem := k1_nodup_mem_of_length_ge hnd
      (fun x hx => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact hlt i (by simpa using hi))
      (by simpa using hle) hy
    obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmem
    exact hmiss i (by simpa using hi) heq

private theorem cone_list_drop_set_lt {α : Type} (xs : List α) {i k : Nat} (v : α)
    (hik : i < k) : (xs.set i v).drop k = xs.drop k :=
  List.ext_getElem? fun j => by
    rw [List.getElem?_drop, List.getElem?_drop,
      List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hik (Nat.le_add_right k j)))]

private theorem cone_list_drop_set_le {α : Type} (xs : List α) {i k : Nat} (v : α)
    (hki : k ≤ i) : (xs.set i v).drop k = (xs.drop k).set (i - k) v :=
  List.ext_getElem? fun j => by
    rw [List.getElem?_drop]
    by_cases hje : i - k = j
    · subst hje; rw [Nat.add_sub_cancel' hki]
      by_cases hi : i < xs.length
      · rw [List.getElem?_set_self hi,
          List.getElem?_set_self (by rw [List.length_drop]; exact Nat.sub_lt_sub_right hki hi)]
      · have hi' := Nat.le_of_not_lt hi
        rw [List.set_eq_of_length_le hi', List.set_eq_of_length_le
          (by rw [List.length_drop]; exact Nat.sub_le_sub_right hi' k), List.getElem?_drop,
          Nat.add_sub_cancel' hki]
    · rw [List.getElem?_set_ne fun h => hje (by subst h; exact Nat.add_sub_cancel_left k j),
        List.getElem?_set_ne hje, List.getElem?_drop]

private theorem cone_list_take_drop_set {α : Type} (xs : List α) {off len j : Nat} (v : α)
    (hj : j < len) (hbd : off + len ≤ xs.length) :
    (((xs.set (off + j) v).drop off).take len) = ((xs.drop off).take len).set j v := by
  rw [cone_list_drop_set_le xs v (Nat.le_add_right off j), Nat.add_sub_cancel_left]
  have hj_d : j < (xs.drop off).length :=
    Nat.lt_of_lt_of_le hj (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hbd)
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < len
  · rw [List.getElem?_take_of_lt hk]
    by_cases hjk : j = k
    · subst hjk
      rw [List.getElem?_set_self hj_d,
        List.getElem?_set_self (by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hk, hj_d⟩)]
    · rw [List.getElem?_set_ne hjk, List.getElem?_set_ne hjk, List.getElem?_take_of_lt hk]
  · have hge := Nat.le_of_not_lt hk
    rw [List.getElem?_eq_none (Nat.le_trans (List.length_take_le _ _) hge),
      List.getElem?_eq_none
        (by rw [List.length_set]; exact Nat.le_trans (List.length_take_le _ _) hge)]

private theorem cone_list_take_drop_set_ge {α : Type} (xs : List α) {off len idx : Nat} (v : α)
    (hge : off + len ≤ idx) : (((xs.set idx v).drop off).take len) = (xs.drop off).take len := by
  rw [cone_list_drop_set_le xs v (Nat.le_trans (Nat.le_add_right off len) hge)]
  refine List.ext_getElem? fun j => ?_
  by_cases hj : j < len
  · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj,
      List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj (Nat.le_sub_of_add_le' hge)))]
  · have hj' := Nat.le_of_not_lt hj
    rw [List.getElem?_eq_none (Nat.le_trans (List.length_take_le _ _) hj'),
      List.getElem?_eq_none (Nat.le_trans (List.length_take_le _ _) hj')]

private theorem sim_drop_eq_of_drop {α : Type} {xs xs' : List α} {b : Nat}
    (hd : xs'.drop b = xs.drop b) {o : Nat} (ho : b ≤ o) : xs'.drop o = xs.drop o := by
  rw [← Nat.add_sub_cancel' ho, ← List.drop_drop, hd, List.drop_drop]

private theorem sim_getElem?_set {α : Type} (xs : List α) {k j : Nat} (v : α)
    (hk : k < xs.length) : (xs.set k v)[j]? = if k = j then some v else xs[j]? := by
  by_cases h : k = j
  · subst h; rw [ite_eq_left rfl, List.getElem?_set_self hk]
  · rw [ite_eq_right h, List.getElem?_set_ne h]

private theorem sim_getElem?_set32 {α : Type} {xs : List α} (h32 : 32 ≤ xs.length)
    (k : Nat) (hk : k < 32) (v : α) (j : Nat) :
    (xs.set k v)[j]? = if k = j then some v else xs[j]? :=
  sim_getElem?_set xs v (Nat.lt_of_lt_of_le hk h32)

private theorem sim_sub_ge32 (E : KittenSub) :
    32 ≤ E.oLvl ∧ 32 ≤ E.oRsn ∧ 32 ≤ E.oQPrev ∧ 32 ≤ E.oQNext ∧ 32 ≤ E.oQStamp ∧
    32 ≤ E.oTrl ∧ 32 ≤ E.oFlags ∧ 32 ≤ E.oAna ∧ 32 ≤ E.oKl ∧ 32 ≤ E.oAssump ∧
    32 ≤ E.oVals ∧ 32 ≤ E.oWHead ∧ 32 ≤ E.oWLink ∧ 32 ≤ E.oClOff ∧ 32 ≤ E.oClSz ∧
    32 ≤ E.oWTail ∧ 32 ≤ E.oUnits ∧ 32 ≤ E.oArena := by
  simp only [KittenSub.oArena, KittenSub.oUnits, KittenSub.oWTail, KittenSub.oClSz,
    KittenSub.oClOff, KittenSub.oWLink, KittenSub.oWHead, KittenSub.oVals, KittenSub.oAssump,
    KittenSub.oKl, KittenSub.oAna, KittenSub.oFlags, KittenSub.oTrl, KittenSub.oQStamp,
    KittenSub.oQNext, KittenSub.oQPrev, KittenSub.oRsn, KittenSub.oLvl, Nat.add_assoc]
  exact ⟨Nat.le_refl 32, Nat.le_add_right 32 _, Nat.le_add_right 32 _, Nat.le_add_right 32 _,
    Nat.le_add_right 32 _, Nat.le_add_right 32 _, Nat.le_add_right 32 _, Nat.le_add_right 32 _,
    Nat.le_add_right 32 _, Nat.le_add_right 32 _, Nat.le_add_right 32 _, Nat.le_add_right 32 _,
    Nat.le_add_right 32 _, Nat.le_add_right 32 _, Nat.le_add_right 32 _, Nat.le_add_right 32 _,
    Nat.le_add_right 32 _, Nat.le_add_right 32 _⟩

private theorem sim_ofSlab_hdr_eq {L : KittenLayout} {xs xs' : List (BitVec 32)}
    (h21 : xs'[21]? = xs[21]?) (hd32 : xs'.drop 32 = xs.drop 32) :
    KittenState.ofSlab L xs' =
      { KittenState.ofSlab L xs with
        nv := xs'[0]?.getD 0#32, nc := xs'[1]?.getD 0#32, lvl := xs'[2]?.getD 0#32,
        prop := xs'[3]?.getD 0#32, trl_end := xs'[4]?.getD 0#32, unass := xs'[5]?.getD 0#32,
        incons := xs'[6]?.getD 0#32, qfirst := xs'[7]?.getD 0#32, qlast := xs'[8]?.getD 0#32,
        qsearch := xs'[9]?.getD 0#32, qstamp := xs'[10]?.getD 0#32, ticks := xs'[11]?.getD 0#32,
        tick_lim := xs'[12]?.getD 0#32, alen := xs'[13]?.getD 0#32, acap := xs'[14]?.getD 0#32,
        nassump := xs'[15]?.getD 0#32, nkl := xs'[16]?.getD 0#32, nana := xs'[17]?.getD 0#32,
        status := xs'[18]?.getD 0#32, phase := xs'[19]?.getD 0#32, openCnt := xs'[20]?.getD 0#32,
        max_v := xs'[21]?.getD 0#32, max_orig := xs'[22]?.getD 0#32, max_cl := xs'[23]?.getD 0#32,
        neq := xs'[24]?.getD 0#32, hdrTail := (xs'.drop 25).take 7 } := by
  have hsub : kittenSubOfSlab L xs' = kittenSubOfSlab L xs := by
    unfold kittenSubOfSlab; rw [h21]
  unfold KittenState.ofSlab KittenState.ofSlabAt; rw [hsub]
  have ho := sim_sub_ge32 (kittenSubOfSlab L xs)
  rw [sim_drop_eq_of_drop hd32 ho.1, sim_drop_eq_of_drop hd32 ho.2.1,
    sim_drop_eq_of_drop hd32 ho.2.2.1, sim_drop_eq_of_drop hd32 ho.2.2.2.1,
    sim_drop_eq_of_drop hd32 ho.2.2.2.2.1, sim_drop_eq_of_drop hd32 ho.2.2.2.2.2.1,
    sim_drop_eq_of_drop hd32 ho.2.2.2.2.2.2.1, sim_drop_eq_of_drop hd32 ho.2.2.2.2.2.2.2.1,
    sim_drop_eq_of_drop hd32 ho.2.2.2.2.2.2.2.2.1,
    sim_drop_eq_of_drop hd32 ho.2.2.2.2.2.2.2.2.2.1,
    sim_drop_eq_of_drop hd32 ho.2.2.2.2.2.2.2.2.2.2.1,
    sim_drop_eq_of_drop hd32 ho.2.2.2.2.2.2.2.2.2.2.2.1,
    sim_drop_eq_of_drop hd32 ho.2.2.2.2.2.2.2.2.2.2.2.2.1,
    sim_drop_eq_of_drop hd32 ho.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    sim_drop_eq_of_drop hd32 ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    sim_drop_eq_of_drop hd32 ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    sim_drop_eq_of_drop hd32 ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    sim_drop_eq_of_drop hd32 ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

private theorem sim_slabLen_ge32 (L : KittenLayout) : 32 ≤ L.slabLen :=
  Nat.le_trans (Nat.le_add_right 32 (40 * L.maxV)) (Nat.le_add_right L.k6Fixed L.acap)

private theorem sim_drop_k6Base_len {L : KittenLayout} {scr : List (BitVec 32)}
    (hsl : scr.length = L.scrLen) : (scr.drop L.k6Base).length = L.slabLen := by
  rw [List.length_drop, hsl, sim_scrLen_eq, Nat.add_sub_cancel_left]

public theorem cone_scr_get_hdr {L : KittenLayout} {scr : List (BitVec 32)}
    (hL : L.Valid) (hsl : scr.length = L.scrLen) {idx : Nat} (hidx : idx < 25) :
    L.k6Base + idx < scr.length ∧
    scr[L.k6Base + idx]'(by
      rw [hsl]
      exact Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (Nat.lt_of_lt_of_le
          (Nat.lt_trans hidx (by decide : 25 < 32)) (Nat.le_add_right 32 _)) _)
        (Nat.le_add_right _ _)) =
      (scr.drop L.k6Base)[idx]?.getD 0#32 := by
  have _ := hL
  have hlt : L.k6Base + idx < scr.length :=
    hsl ▸ Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.lt_of_lt_of_le
        (Nat.lt_trans hidx (by decide : 25 < 32)) (Nat.le_add_right 32 _)) _)
      (Nat.le_add_right _ _)
  refine ⟨hlt, ?_⟩
  rw [List.getElem?_drop, List.getElem?_eq_getElem hlt, Option.getD_some]

public theorem cone_scr_set_25 {L : KittenLayout} {scr : List (BitVec 32)}
    (hL : L.Valid) (hsl : scr.length = L.scrLen) (v : BitVec 32) :
    let ks := kittenStateOfScratch L scr
    let scr' := scr.set (L.k6Base + 25) v
    L.k6Base + 25 < scr.length ∧
    scr'.length = scr.length ∧
    kittenStateOfScratch L scr' = { ks with hdrTail := ks.hdrTail.set 0 v } := by
  have _ := hL
  intro ks scr'
  have h25 : L.k6Base + 25 < scr.length :=
    hsl ▸ Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 25 < 32) (Nat.le_add_right 32 _)) _)
      (Nat.le_add_right _ _)
  refine ⟨h25, List.length_set, ?_⟩
  have hslab := sim_drop_k6Base_len hsl
  have h32 : 32 ≤ (scr.drop L.k6Base).length := hslab ▸ sim_slabLen_ge32 L
  have hd : scr'.drop L.k6Base = (scr.drop L.k6Base).set 25 v := by
    dsimp only [scr']
    simpa only [Nat.add_sub_cancel_left] using cone_list_drop_set_le scr v (Nat.le_add_right _ _)
  unfold kittenStateOfScratch; rw [hd]
  rw [sim_ofSlab_hdr_eq (List.getElem?_set_ne (by decide))
      (cone_list_drop_set_lt _ v (by decide : 25 < 32)),
    cone_list_take_drop_set (scr.drop L.k6Base) (off := 25) (len := 7) (j := 0) v (by decide) h32]
  simp only [sim_getElem?_set32 h32 25 (by decide) v]
  rfl

private theorem sim_ofSlab_set_qnext {L : KittenLayout} {xs : List (BitVec 32)}
    (hslab : xs.length = L.slabLen) (hE_le : (kittenSubOfSlab L xs).effV ≤ L.maxV)
    {j : Nat} (hj : j < (kittenSubOfSlab L xs).effV) (v : BitVec 32) :
    KittenState.ofSlab L (xs.set ((kittenSubOfSlab L xs).oQNext + j) v) =
      { KittenState.ofSlab L xs with qnext := (KittenState.ofSlab L xs).qnext.set j v } := by
  let E := kittenSubOfSlab L xs
  let qnIdx := E.oQNext + j
  have h32_qn : 32 ≤ qnIdx :=
    Nat.le_trans (Nat.le_add_right 32 (3 * E.effV)) (Nat.le_add_right E.oQNext j)
  have hsub : kittenSubOfSlab L (xs.set qnIdx v) = E := by
    unfold kittenSubOfSlab
    rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 21 < 32) h32_qn))]
    rfl
  have hf : ∀ i < 25, (xs.set qnIdx v)[i]? = xs[i]? := fun i hi =>
    List.getElem?_set_ne
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans hi (by decide : 25 < 32)) h32_qn))
  have hht : ((xs.set qnIdx v).drop 25).take 7 = (xs.drop 25).take 7 :=
    cone_list_take_drop_set_ge xs v h32_qn
  have hpre : ∀ k, k + 1 ≤ 3 →
      ((xs.set qnIdx v).drop (32 + k * E.effV)).take E.effV =
        (xs.drop (32 + k * E.effV)).take E.effV := fun k hk =>
    cone_list_take_drop_set_ge xs v (by
      rw [Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right E.effV hk) 32)
        (Nat.le_add_right E.oQNext j))
  have hqn_bd : E.oQNext + E.effV ≤ xs.length := by
    rw [hslab]
    have h4 : 32 + 4 * E.effV ≤ L.k6Fixed :=
      Nat.add_le_add_left
        (Nat.le_trans (Nat.mul_le_mul_left 4 hE_le) (Nat.mul_le_mul_right L.maxV (by decide))) 32
    have heq : E.oQNext + E.effV = 32 + 4 * E.effV := by
      unfold KittenSub.oQNext; rw [Nat.add_assoc, ← Nat.succ_mul]
    exact heq ▸ Nat.le_trans h4 (Nat.le_add_right L.k6Fixed L.acap)
  have hqn : ((xs.set qnIdx v).drop E.oQNext).take E.effV =
      ((xs.drop E.oQNext).take E.effV).set j v :=
    cone_list_take_drop_set xs v hj hqn_bd
  have hd_qs : (xs.set qnIdx v).drop E.oQStamp = xs.drop E.oQStamp :=
    cone_list_drop_set_lt xs v (by
      have heq : E.oQNext + E.effV = E.oQStamp := by
        unfold KittenSub.oQNext KittenSub.oQStamp; rw [Nat.add_assoc, ← Nat.succ_mul]
      exact heq ▸ Nat.add_lt_add_left hj E.oQNext)
  have hpost : ∀ k, 4 ≤ k → ∀ r, (xs.set qnIdx v).drop (32 + (k * E.effV + r)) =
      xs.drop (32 + (k * E.effV + r)) := fun k hk r =>
    sim_drop_eq_of_drop hd_qs (Nat.add_le_add_left
      (Nat.le_trans (Nat.mul_le_mul_right E.effV hk) (Nat.le_add_right _ r)) 32)
  have hpost0 : ∀ k, 4 ≤ k → (xs.set qnIdx v).drop (32 + k * E.effV) =
      xs.drop (32 + k * E.effV) := fun k hk => by
    simpa only [Nat.add_zero] using hpost k hk 0
  unfold KittenState.ofSlab
  change KittenState.ofSlabAt (kittenSubOfSlab L (xs.set qnIdx v)) (xs.set qnIdx v) = _
  rw [hsub]; unfold KittenState.ofSlabAt
  dsimp only [KittenSub.oQPrev, KittenSub.oQStamp, KittenSub.oTrl, KittenSub.oFlags,
    KittenSub.oAna, KittenSub.oKl, KittenSub.oAssump, KittenSub.oVals]
  rw [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide),
    hf 4 (by decide), hf 5 (by decide), hf 6 (by decide), hf 7 (by decide), hf 8 (by decide),
    hf 9 (by decide), hf 10 (by decide), hf 11 (by decide), hf 12 (by decide), hf 13 (by decide),
    hf 14 (by decide), hf 15 (by decide), hf 16 (by decide), hf 17 (by decide), hf 18 (by decide),
    hf 19 (by decide), hf 20 (by decide), hf 21 (by decide), hf 22 (by decide), hf 23 (by decide),
    hf 24 (by decide), hht, hqn,
    show E.oLvl = 32 + 0 * E.effV by unfold KittenSub.oLvl; simp, hpre 0 (by decide),
    show E.oRsn = 32 + 1 * E.effV by unfold KittenSub.oRsn; simp, hpre 1 (by decide),
    hpre 2 (by decide),
    hpost0 4 (by decide), hpost0 5 (by decide), hpost0 6 (by decide), hpost0 7 (by decide),
    hpost0 8 (by decide), hpost0 9 (by decide), hpost0 10 (by decide),
    show E.oWHead = 32 + (10 * E.effV + E.effV / 2) from Nat.add_assoc _ _ _, hpost 10 (by decide),
    show E.oUnits = 32 + (12 * E.effV + (E.effV / 2 + (4 * E.maxCl + (E.maxCl + (E.maxCl +
      2 * E.effV))))) by
      simp only [KittenSub.oUnits, KittenSub.oWTail, KittenSub.oClSz, KittenSub.oClOff,
        KittenSub.oWLink, Nat.add_assoc], hpost 12 (by decide),
    show E.oArena = 32 + (12 * E.effV + (E.effV / 2 + (4 * E.maxCl + (E.maxCl + (E.maxCl +
      3 * E.effV))))) by
      simp only [KittenSub.oArena, KittenSub.oClSz, KittenSub.oClOff, KittenSub.oWLink,
        Nat.add_assoc], hpost 12 (by decide),
    show E.oWTail = 32 + (12 * E.effV + (E.effV / 2 + (4 * E.maxCl + (E.maxCl + E.maxCl)))) by
      simp only [KittenSub.oWTail, KittenSub.oClSz, KittenSub.oClOff, KittenSub.oWLink,
        Nat.add_assoc], hpost 12 (by decide),
    show E.oClSz = 32 + (12 * E.effV + (E.effV / 2 + (4 * E.maxCl + E.maxCl))) by
      simp only [KittenSub.oClSz, KittenSub.oClOff, KittenSub.oWLink, Nat.add_assoc],
    hpost 12 (by decide),
    show E.oClOff = 32 + (12 * E.effV + (E.effV / 2 + 4 * E.maxCl)) by
      simp only [KittenSub.oClOff, KittenSub.oWLink, Nat.add_assoc], hpost 12 (by decide),
    show E.oWLink = 32 + (12 * E.effV + E.effV / 2) from Nat.add_assoc _ _ _, hpost 12 (by decide),
    Nat.zero_mul, Nat.add_zero, Nat.one_mul]

public theorem cone_scr_shrink_exit {L : KittenLayout} {scr : List (BitVec 32)}
    (hL : L.Valid) (hsl : scr.length = L.scrLen) {nv : BitVec 32}
    (hinv : ∃ P, KittenInv L P (kittenStateOfScratch L scr))
    (hnv1 : 1 ≤ nv.toNat)
    (hnv_le : nv.toNat ≤ (kittenStateOfScratch L scr).nv.toNat) :
    let ks := kittenStateOfScratch L scr
    let te := ks.trl_end
    let E := kittenSubOf L ks.max_v.toNat
    let scr1 := ((((scr.set (L.k6Base + 0) nv).set (L.k6Base + 5) (nv - te)).set
      (L.k6Base + 8) (nv - 1#32)).set (L.k6Base + 9) (nv - 1#32)).set (L.k6Base + 10) nv
    let scr2 := scr1.set (L.k6Base + E.oQNext + (nv.toNat - 1)) 0xFFFFFFFF#32
    L.k6Base + E.oQNext + (nv.toNat - 1) < scr.length ∧
    scr2.length = scr.length ∧
    kittenStateOfScratch L scr2 =
      { ks with
        nv := nv, unass := nv - te, qlast := nv - 1#32, qsearch := nv - 1#32,
        qstamp := nv, qnext := ks.qnext.set (nv.toNat - 1) 0xFFFFFFFF#32 } := by
  intro ks te E scr1 scr2
  obtain ⟨P, hK⟩ := hinv
  have hE : E.Valid := kittenSubOf_valid hL _
  have hE_le : E.effV ≤ L.maxV := (kittenSubOf_cap L ks.max_v.toNat) ▸ hE.2.2.1
  have hnv_m1_lt : nv.toNat - 1 < E.effV :=
    Nat.lt_of_lt_of_le (Nat.sub_lt hnv1 Nat.zero_lt_one)
      (Nat.le_trans hnv_le hK.clauses.nv_le)
  have hslab := sim_drop_k6Base_len hsl
  have h32 : 32 ≤ (scr.drop L.k6Base).length := hslab ▸ sim_slabLen_ge32 L
  have hqn_slab : E.oQNext + (nv.toNat - 1) < L.slabLen := by
    have h1 : E.oQNext + (nv.toNat - 1) < 32 + 4 * E.effV := by
      have heq : E.oQNext + E.effV = 32 + 4 * E.effV := by
        unfold KittenSub.oQNext; rw [Nat.add_assoc, ← Nat.succ_mul]
      exact heq ▸ Nat.add_lt_add_left hnv_m1_lt E.oQNext
    have h2 : 32 + 4 * E.effV ≤ L.k6Fixed :=
      Nat.add_le_add_left
        (Nat.le_trans (Nat.mul_le_mul_left 4 hE_le) (Nat.mul_le_mul_right L.maxV (by decide))) 32
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_add_right L.k6Fixed L.acap))
  have hqn_idx : L.k6Base + E.oQNext + (nv.toNat - 1) < scr.length := by
    rw [hsl, sim_scrLen_eq, Nat.add_assoc]; exact Nat.add_lt_add_left hqn_slab L.k6Base
  refine ⟨hqn_idx, by simp [scr2, scr1], ?_⟩
  let xs := scr.drop L.k6Base
  let xs1 := ((((xs.set 0 nv).set 5 (nv - te)).set 8 (nv - 1#32)).set 9 (nv - 1#32)).set 10 nv
  have hxs1_drop : scr1.drop L.k6Base = xs1 := by
    dsimp only [scr1, xs1, xs]
    simp only [cone_list_drop_set_le _ _ (Nat.le_add_right L.k6Base _), Nat.add_sub_cancel_left]
  have hxs2_drop : scr2.drop L.k6Base = xs1.set (E.oQNext + (nv.toNat - 1)) 0xFFFFFFFF#32 := by
    dsimp only [scr2]
    rw [Nat.add_assoc, cone_list_drop_set_le _ _ (Nat.le_add_right L.k6Base _),
      Nat.add_sub_cancel_left, hxs1_drop]
  have hd25 : xs1.drop 25 = xs.drop 25 := by
    dsimp only [xs1]
    rw [cone_list_drop_set_lt _ _ (by decide : 10 < 25),
      cone_list_drop_set_lt _ _ (by decide : 9 < 25),
      cone_list_drop_set_lt _ _ (by decide : 8 < 25),
      cone_list_drop_set_lt _ _ (by decide : 5 < 25),
      cone_list_drop_set_lt _ _ (by decide : 0 < 25)]
  have hxs1_get : ∀ j, xs1[j]? =
      if 10 = j then some nv else if 9 = j then some (nv - 1#32) else
      if 8 = j then some (nv - 1#32) else if 5 = j then some (nv - te) else
      if 0 = j then some nv else xs[j]? := fun j => by
    dsimp only [xs1]
    rw [sim_getElem?_set32 (by simp only [List.length_set]; exact h32) 10 (by decide),
      sim_getElem?_set32 (by simp only [List.length_set]; exact h32) 9 (by decide),
      sim_getElem?_set32 (by simp only [List.length_set]; exact h32) 8 (by decide),
      sim_getElem?_set32 (by simp only [List.length_set]; exact h32) 5 (by decide),
      sim_getElem?_set32 h32 0 (by decide)]
  have hxs1_21 : xs1[21]? = xs[21]? := hxs1_get 21
  have hsub1 : kittenSubOfSlab L xs1 = E := by
    unfold kittenSubOfSlab; rw [hxs1_21]; rfl
  have hks1 : KittenState.ofSlab L xs1 =
      { ks with nv := nv, unass := nv - te, qlast := nv - 1#32, qsearch := nv - 1#32,
                qstamp := nv } := by
    rw [sim_ofSlab_hdr_eq hxs1_21 (sim_drop_eq_of_drop hd25 (by decide : 25 ≤ 32)), hd25]
    simp only [hxs1_get]; rfl
  have hlen1 : xs1.length = L.slabLen := by simp [xs1, xs, hslab]
  unfold kittenStateOfScratch; rw [hxs2_drop, ← hsub1]
  rw [sim_ofSlab_set_qnext hlen1 (hsub1.symm ▸ hE_le) (hsub1.symm ▸ hnv_m1_lt), hks1]

public theorem cone_scr_shrink_exit0 {L : KittenLayout} {scr : List (BitVec 32)}
    (_hL : L.Valid) (hsl : scr.length = L.scrLen) :
    let ks := kittenStateOfScratch L scr
    let scr1 := (((((scr.set (L.k6Base + 0) 0#32).set (L.k6Base + 5) 0#32).set
      (L.k6Base + 7) 0xFFFFFFFF#32).set (L.k6Base + 8) 0xFFFFFFFF#32).set
      (L.k6Base + 9) 0xFFFFFFFF#32).set (L.k6Base + 10) 0#32
    scr1.length = scr.length ∧
    kittenStateOfScratch L scr1 =
      { ks with
        nv := 0#32, unass := 0#32, qfirst := 0xFFFFFFFF#32, qlast := 0xFFFFFFFF#32,
        qsearch := 0xFFFFFFFF#32, qstamp := 0#32 } := by
  intro ks scr1
  refine ⟨by simp [scr1], ?_⟩
  have h32 : 32 ≤ (scr.drop L.k6Base).length := sim_drop_k6Base_len hsl ▸ sim_slabLen_ge32 L
  let xs := scr.drop L.k6Base
  let xs1 := (((((xs.set 0 0#32).set 5 0#32).set 7 0xFFFFFFFF#32).set
    8 0xFFFFFFFF#32).set 9 0xFFFFFFFF#32).set 10 0#32
  have hxs : scr1.drop L.k6Base = xs1 := by
    dsimp only [scr1, xs1, xs]
    simp only [cone_list_drop_set_le _ _ (Nat.le_add_right L.k6Base _), Nat.add_sub_cancel_left]
  have hd25 : xs1.drop 25 = xs.drop 25 := by
    dsimp only [xs1]
    rw [cone_list_drop_set_lt _ _ (by decide : 10 < 25),
      cone_list_drop_set_lt _ _ (by decide : 9 < 25),
      cone_list_drop_set_lt _ _ (by decide : 8 < 25),
      cone_list_drop_set_lt _ _ (by decide : 7 < 25),
      cone_list_drop_set_lt _ _ (by decide : 5 < 25),
      cone_list_drop_set_lt _ _ (by decide : 0 < 25)]
  have hxs1_get : ∀ j, xs1[j]? =
      if 10 = j then some 0#32 else if 9 = j then some 0xFFFFFFFF#32 else
      if 8 = j then some 0xFFFFFFFF#32 else if 7 = j then some 0xFFFFFFFF#32 else
      if 5 = j then some 0#32 else if 0 = j then some 0#32 else xs[j]? := fun j => by
    dsimp only [xs1]
    rw [sim_getElem?_set32 (by simp only [List.length_set]; exact h32) 10 (by decide),
      sim_getElem?_set32 (by simp only [List.length_set]; exact h32) 9 (by decide),
      sim_getElem?_set32 (by simp only [List.length_set]; exact h32) 8 (by decide),
      sim_getElem?_set32 (by simp only [List.length_set]; exact h32) 7 (by decide),
      sim_getElem?_set32 (by simp only [List.length_set]; exact h32) 5 (by decide),
      sim_getElem?_set32 h32 0 (by decide)]
  unfold kittenStateOfScratch; rw [hxs]
  rw [sim_ofSlab_hdr_eq (hxs1_get 21) (sim_drop_eq_of_drop hd25 (by decide : 25 ≤ 32)), hd25]
  simp only [hxs1_get]; rfl

public theorem cone_shrink_nv_preserves_inv {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {mvC nv : BitVec 32}
    (hinv : KittenInv L P ks) (hsync : KittenTrailSynced ks)
    (_hnv1 : 1 ≤ nv.toNat) (hnv_le : nv.toNat ≤ mvC.toNat) (_hmvC : mvC.toNat ≤ L.maxV)
    (hknv : ks.nv = mvC) (_hklvl : ks.lvl = 0#32) (hkna : ks.nassump = 0#32)
    (hbdd : KittenLitsBounded nv.toNat ks)
    (htrl_bdd : ∀ l ∈ kittenTrailLits ks, l < 2 * nv.toNat) :
    let ks' : KittenState :=
      { ks with
        nv := nv, unass := nv - ks.trl_end, qlast := nv - 1#32, qsearch := nv - 1#32,
        qstamp := nv, qnext := ks.qnext.set (nv.toNat - 1) 0xFFFFFFFF#32 }
    KittenInv L P ks' ∧ KittenTrailSynced ks' ∧ ks'.nv = nv := by
  intro ks'
  have hnv_ks : nv.toNat ≤ ks.nv.toNat := hknv ▸ hnv_le
  have h2nv_ks : 2 * nv.toNat ≤ 2 * ks.nv.toNat := Nat.mul_le_mul_left 2 hnv_ks
  have hte_le : ks.trl_end.toNat ≤ nv.toNat := by
    have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
      rw [hinv.shapes.trl_len]; exact Nat.le_trans hinv.assign.trl_end_le hinv.clauses.nv_le
    have hlt_map : ∀ v ∈ (kittenTrailLits ks).map (· / 2), v < nv.toNat := fun v hv => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv; exact sweep_div2_lt (htrl_bdd l hl)
    have hle := cone_nodup_subset_length hinv.assign.trl_nodup hlt_map
    simpa [kittenTrailLits, List.length_take, htrl_len] using hle
  have hunass_eq : (nv - ks.trl_end).toNat + ks.trl_end.toNat = nv.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hte_le)]; exact Nat.sub_add_cancel hte_le
  have hsh' : ks'.ShapesOk (kittenSubOf L ks.max_v.toNat) :=
    { hinv.shapes with qnext_len := by simp [ks', hinv.shapes.qnext_len] }
  have hcl' : KittenClausesOk (kittenSubOf L ks.max_v.toNat) P ks' :=
    { hinv.clauses with
      nv_le := Nat.le_trans hnv_ks hinv.clauses.nv_le
      cl_wf := fun cid hc =>
        let w := hinv.clauses.cl_wf cid hc
        ⟨w.1, fun l hl => hbdd.1 cid hc l hl, w.2.2⟩
      assump_ok := fun _ hi => by simp [ks', hkna] at hi
      flags_clean := fun v hv => hinv.clauses.flags_clean v (Nat.lt_of_lt_of_le hv hnv_ks) }
  have hw' : KittenWatchesOk ks' := by
    obtain ⟨ch, wslot, hch_len, hch_nd, hch_slot, hch_c, hch_ok⟩ := hinv.watches
    refine ⟨ch.take (2 * nv.toNat), wslot,
      by rw [List.length_take, hch_len, Nat.min_eq_left h2nv_ks], ?_, hch_slot, ?_, ?_⟩
    · have hflat : ch.flatten =
          (ch.take (2 * nv.toNat)).flatten ++ (ch.drop (2 * nv.toNat)).flatten := by
        simpa only [List.flatten_append] using
          congrArg List.flatten (List.take_append_drop (2 * nv.toNat) ch).symm
      exact hch_nd.sublist (hflat ▸ List.sublist_append_left _ _)
    · intro l hl
      have hl_nv : l < 2 * nv.toNat := hl
      simpa [ks', List.getElem?_take_of_lt hl_nv] using hch_c l (Nat.lt_of_lt_of_le hl_nv h2nv_ks)
    · intro l hl w hw
      have hl_nv : l < 2 * nv.toNat := hl
      rw [List.getElem?_take_of_lt hl_nv] at hw
      obtain ⟨w1, w2, w3, _, w5, w6, w7⟩ := hch_ok l (Nat.lt_of_lt_of_le hl_nv h2nv_ks) w hw
      exact ⟨w1, w2, w3, hbdd.2 w w1 w2, w5, w6, w7⟩
  have hba' : KittenBaseAssignOk P ks' :=
    { trl_end_le := hte_le
      prop_le := hinv.assign.prop_le
      unass_eq := hunass_eq
      vals_dom := fun l hl => hinv.assign.vals_dom l (Nat.lt_of_lt_of_le hl h2nv_ks)
      vals_neg_iff := fun l hl => hinv.assign.vals_neg_iff l (Nat.lt_of_lt_of_le hl h2nv_ks)
      vals_nz_iff_trl := fun l hl => hinv.assign.vals_nz_iff_trl l (Nat.lt_of_lt_of_le hl h2nv_ks)
      trl_nodup := hinv.assign.trl_nodup
      trl_lt := fun l hl => htrl_bdd l hl
      trl_lvl_le := fun v hv => hinv.assign.trl_lvl_le v (Nat.lt_of_lt_of_le hv hnv_ks)
      unass_lvl_zero := fun v hv => hinv.assign.unass_lvl_zero v (Nat.lt_of_lt_of_le hv hnv_ks)
      trl_lvl_mono := hinv.assign.trl_lvl_mono
      dec_earliest := hinv.assign.dec_earliest
      lvl0_ok := hinv.assign.lvl0_ok }
  exact ⟨⟨hinv.heff, hsh', hcl', hw', hba', hinv.reasons⟩, hsync, rfl⟩

public theorem cone_shrink_nv0_preserves_inv {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState}
    (hinv : KittenInv L P ks) (hsync : KittenTrailSynced ks)
    (hkna : ks.nassump = 0#32)
    (hbdd : KittenLitsBounded 0 ks)
    (htrl_bdd : ∀ l ∈ kittenTrailLits ks, l < 0) :
    let ks' : KittenState :=
      { ks with
        nv := 0#32, unass := 0#32, qfirst := 0xFFFFFFFF#32, qlast := 0xFFFFFFFF#32,
        qsearch := 0xFFFFFFFF#32, qstamp := 0#32 }
    ks.trl_end = 0#32 ∧ KittenInv L P ks' ∧ KittenTrailSynced ks' ∧ ks'.nv = 0#32 := by
  intro ks'
  have hte0 : ks.trl_end = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    change ks.trl_end.toNat = 0
    have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
      rw [hinv.shapes.trl_len]; exact Nat.le_trans hinv.assign.trl_end_le hinv.clauses.nv_le
    cases h0 : ks.trl_end.toNat with
    | zero => rfl
    | succ k =>
      have hpos : 0 < ks.trl_end.toNat := h0 ▸ Nat.zero_lt_succ k
      have h0_trl : 0 < ks.trl.length := Nat.lt_of_lt_of_le hpos htrl_len
      have hl_mem : (ks.trl[0]'h0_trl).toNat ∈ kittenTrailLits ks := by
        have hm := kitten_mem_trailLits_of_lt (i := 0) hpos htrl_len
        rwa [List.getElem?_eq_getElem h0_trl, Option.getD_some] at hm
      exact absurd (htrl_bdd _ hl_mem) (Nat.not_lt_zero _)
  have hcl' : KittenClausesOk (kittenSubOf L ks.max_v.toNat) P ks' :=
    { hinv.clauses with
      nv_le := by simp [ks']
      cl_wf := fun cid hc =>
        let w := hinv.clauses.cl_wf cid hc
        ⟨w.1, fun l hl => hbdd.1 cid hc l hl, w.2.2⟩
      assump_ok := fun _ hi => by simp [ks', hkna] at hi
      flags_clean := fun _ hv => by simp [ks'] at hv }
  have hw' : KittenWatchesOk ks' :=
    .ofPositional ⟨[], by simp [ks'], List.nodup_nil, fun _ hl => by simp [ks'] at hl,
      fun _ hl => by simp [ks'] at hl⟩
  have hba' : KittenBaseAssignOk P ks' :=
    { trl_end_le := by simp [ks', hte0]
      prop_le := hinv.assign.prop_le
      unass_eq := by simp [ks', hte0]
      vals_dom := fun _ hl => by simp [ks'] at hl
      vals_neg_iff := fun _ hl => by simp [ks'] at hl
      vals_nz_iff_trl := fun _ hl => by simp [ks'] at hl
      trl_nodup := hinv.assign.trl_nodup
      trl_lt := fun l hl => absurd (htrl_bdd l hl) (Nat.not_lt_zero _)
      trl_lvl_le := fun _ hv => by simp [ks'] at hv
      unass_lvl_zero := fun _ hv => by simp [ks'] at hv
      trl_lvl_mono := hinv.assign.trl_lvl_mono
      dec_earliest := hinv.assign.dec_earliest
      lvl0_ok := hinv.assign.lvl0_ok }
  exact ⟨hte0, ⟨hinv.heff, { hinv.shapes with }, hcl', hw', hba', hinv.reasons⟩, hsync, rfl⟩

/-! ## 5. Pure Cone Model-Set & BitVec Helpers -/

public theorem cone_getElem_congr {α : Type} {xs : List α} {i j : Nat}
    (h : i = j) (hi : i < xs.length) (hj : j < xs.length) : xs[i]'hi = xs[j]'hj := by
  subst h; rfl

public theorem cone_bv32_shl1_or_and1 (a b : BitVec 32) (ha : a.toNat < 2 ^ 31) :
    ((a <<< 1) ||| (b &&& 1#32)).toNat = 2 * a.toNat + b.toNat % 2 := by
  have h1 : (b &&& 1#32).toNat = b.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hsh : (a <<< 1).toNat = 2 * a.toNat :=
    sim_bv32_shl1_toNat (Nat.lt_of_succ_lt (sweep_2mul_lt_of_lt ha 1 (by decide)))
  rw [BitVec.toNat_or, hsh, h1]
  rcases Nat.mod_two_eq_zero_or_one b.toNat with h0 | h1m
  · rw [h0, Nat.or_zero, Nat.add_zero]
  · rw [h1m]
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_or]
    cases k with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      simp [Nat.testBit_succ, Nat.mul_add_div Nat.zero_lt_two,
        Nat.mul_div_right _ Nat.zero_lt_two]

public theorem cone_bv32_shl1_or_pol (a p : BitVec 32) (ha : a.toNat < 2 ^ 31)
    (hp : p.toNat < 2) : ((a <<< 1) ||| p).toNat = 2 * a.toNat + p.toNat := by
  have hp1 : p &&& 1#32 = p := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.and_one_is_mod, Nat.mod_eq_of_lt hp]
  have h1 := cone_bv32_shl1_or_and1 a p ha
  rw [hp1, Nat.mod_eq_of_lt hp] at h1; exact h1

public theorem cone_neg_lt_not_one {b : BitVec 8}
    (hne0 : b.signExtend 32 ≠ 0#32)
    (hnp : ¬ (0#32 : BitVec 32).slt (b.signExtend 32) = true)
    (hdom : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) : b = 0xFF#8 := by
  rcases hdom with rfl | rfl | rfl
  · exact absurd rfl hne0
  · exact absurd (by decide) hnp
  · rfl

public theorem cone_vals_slt_neg {b : BitVec 8} (hdom : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8)
    (hslt : (b.signExtend 32).slt 0#32 = true) : b = 0xFF#8 := by
  rcases hdom with rfl | rfl | rfl <;> first | revert hslt; decide | rfl

public theorem cone_entails_singleton_of_dup {F : CNF Nat} {l : Nat}
    (h : F.EntailsClause (cnfClause [l, l])) : F.EntailsClause (cnfClause [l]) := by
  rw [CNF.entails_clause_def] at h ⊢; intro α hα
  have hs := (clauseEvalVal_iff α _).mpr (h α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false, Bool.or_self] at hs ⊢
  exact hs

public theorem cone_mem_arenaClauseLits_iff {ar : List (BitVec 32)} {cr sz : Nat}
    (hsz : sz = arenaClauseSize ar cr) (hbd : cr + 3 + sz ≤ ar.length) (l : Nat) :
    l ∈ arenaClauseLits ar cr ↔
      ∃ i < sz, (ar[cr + 3 + i]?.getD 0#32).toNat = l := by
  unfold arenaClauseLits; rw [← hsz, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_sz : i < sz := Nat.lt_of_lt_of_le hi (List.length_take_le _ _)
    have hbi : cr + 3 + i < ar.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_sz (cr + 3)) hbd
    refine ⟨i, hi_sz, ?_⟩
    rw [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem hbi, Option.getD_some]
  · rintro ⟨i, hi, rfl⟩
    have hbi : cr + 3 + i < ar.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (cr + 3)) hbd
    refine ⟨ar[cr + 3 + i]'hbi, ?_, ?_⟩
    · have hlen_tk : ((ar.drop (cr + 3)).take sz).length = sz :=
        List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hbd)
      have hg : ((ar.drop (cr + 3)).take sz)[i]'(hlen_tk.symm ▸ hi) = ar[cr + 3 + i]'hbi := by
        rw [List.getElem_take, List.getElem_drop]
      rw [← hg]; exact List.getElem_mem _
    · rw [List.getElem?_eq_getElem hbi, Option.getD_some]

public theorem cone_wvec_facts {h : FullHdr} {F_cur : List (List Nat)} {vs : ArrVals}
    {lit : BitVec 32} (hb : SweepHdrBounds h) (hlen : ArrLensOk h sweepConeArrs vs)
    (hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk) (hlit : lit.toNat < 2 * h.cur_vars.toNat) :
    have _hcv := hb.dense.cur_vars_le; have _hdb := hb.dense.max_vars_lt
    have _hv0 : 2 * lit.toNat = (BitVec.setWidth 64 lit <<< 1).toNat :=
      (sweep_bv64_shl1_32 lit).symm
    have _hv1 : 2 * lit.toNat + 1 = (BitVec.setWidth 64 lit <<< 1 + 1#64).toNat :=
      (sweep_bv64_shl1_32_add1 lit).symm
    let wOff := BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]?.getD 0#32)
    let wSz := BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]?.getD 0#32)
    let wEnd := wOff + wSz
    wOff.toNat = (vs.watch_vec[2 * lit.toNat]?.getD 0#32).toNat ∧
    wSz.toNat = (vs.watch_vec[2 * lit.toNat + 1]?.getD 0#32).toNat ∧
    wEnd.toNat = (vs.watch_vec[2 * lit.toNat]?.getD 0#32).toNat +
      (vs.watch_vec[2 * lit.toNat + 1]?.getD 0#32).toNat ∧
    wOff.toNat ≤ wEnd.toNat ∧
    wEnd.toNat - wOff.toNat = (vs.watch_vec[2 * lit.toNat + 1]?.getD 0#32).toNat ∧
    wEnd.toNat ≤ vs.watch_stk.length ∧
    2 * lit.toNat = (BitVec.setWidth 64 lit <<< 1).toNat ∧
    2 * lit.toNat + 1 = (BitVec.setWidth 64 lit <<< 1 + 1#64).toNat := by
  have hv0 : 2 * lit.toNat = (BitVec.setWidth 64 lit <<< 1).toNat := (sweep_bv64_shl1_32 lit).symm
  have hv1 : 2 * lit.toNat + 1 = (BitVec.setWidth 64 lit <<< 1 + 1#64).toNat :=
    (sweep_bv64_shl1_32_add1 lit).symm
  have hw0 := sim_zext64_toNat (vs.watch_vec[2 * lit.toNat]?.getD 0#32)
  have hw1 := sim_zext64_toNat (vs.watch_vec[2 * lit.toNat + 1]?.getD 0#32)
  have hend : (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]?.getD 0#32) +
      BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]?.getD 0#32)).toNat =
      (vs.watch_vec[2 * lit.toNat]?.getD 0#32).toNat +
      (vs.watch_vec[2 * lit.toNat + 1]?.getD 0#32).toNat := by
    rw [BitVec.toNat_add, hw0, hw1,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add (BitVec.isLt _) (BitVec.isLt _)) (by decide))]
  have hws : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  exact ⟨hw0, hw1, hend, hend ▸ hw0 ▸ Nat.le_add_right _ _,
    by rw [hend, hw0, Nat.add_sub_cancel_left],
    by rw [hws, hend]; exact Nat.le_trans (hdw.layout.bounds lit.toNat hlit) hb.dense.wlen_le,
    hv0, hv1⟩

public theorem cone_cnt_le_nv {tmp : List (BitVec 32)} {cnt nv : Nat}
    (hlts : ∀ j < cnt, (tmp[j]?.getD 0#32).toNat < 2 * nv)
    (hnd : ∀ j1 j2, j1 < cnt → j2 < cnt → j1 ≠ j2 →
      (tmp[j1]?.getD 0#32).toNat / 2 ≠ (tmp[j2]?.getD 0#32).toNat / 2) :
    cnt ≤ nv := by
  let xs := (List.range cnt).map fun j => (tmp[j]?.getD 0#32).toNat / 2
  have hnd_xs : xs.Nodup := List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
    simp only [xs, List.length_map, List.length_range] at hi hj
    simp only [xs, List.getElem_map, List.getElem_range]; exact hnd i j hi hj (Nat.ne_of_lt hij)
  have hle := cone_nodup_subset_length (n := nv) hnd_xs fun v hv => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact sweep_div2_lt (hlts j (List.mem_range.mp hj))
  simpa [xs] using hle

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
