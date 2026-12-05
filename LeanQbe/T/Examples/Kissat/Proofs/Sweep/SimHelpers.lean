/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared FrameCalc & Domain Helpers for Sweep Simulation & Cone (`Proofs.Sweep.SimHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat Std.ExtHashMap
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

attribute [local grind =] KittenSub.oLvl KittenSub.oRsn KittenSub.oQPrev KittenSub.oQNext
  KittenSub.oQStamp KittenSub.oTrl KittenSub.oFlags KittenSub.oAna KittenSub.oKl
  KittenSub.oAssump KittenSub.oVals KittenSub.oWHead KittenSub.oWLink KittenSub.oClOff
  KittenSub.oClSz KittenSub.oWTail KittenSub.oUnits KittenSub.oArena

public theorem swp_ptr_qnext (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oQNext) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem swp_ptr_flags (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (6 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oFlags) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem swp_ptr_vals (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oVals) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem swp_ptr_clOff (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64
      ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> (1 : Nat)) +
        (E.mc32 <<< (2 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  grind [kittenSub_effV_bounds, kittenSub_maxCl_bounds, kittenSub_mv32_toNat, kittenSub_mc32_toNat]

public theorem swp_ptr_clSz_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClSz) := by
  grind [kittenSub_effV_bounds, kittenSub_maxCl_bounds, kittenSub_mc32_toNat]

public theorem swp_ptr_arena_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) + BitVec.setWidth 64 E.mc32 * 4 +
      BitVec.setWidth 64 ((3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) := by
  grind [kittenSub_effV_bounds, kittenSub_maxCl_bounds, kittenSub_mv32_toNat, kittenSub_mc32_toNat]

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
  unfold kittenMem kittenSimRest
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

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
  unfold kittenMem kittenCoreRest
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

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
  have hkb_le : L.k6Base ≤ scr.length := by rw [hscr_L]; unfold KittenLayout.scrLen; omega
  have htk_len : (scr.take L.k6Base).length = L.k6Base := List.length_take_of_le hkb_le
  have hscr'_len : scr'.length = h.scratch_cap.toNat := by
    dsimp only [scr']
    rw [List.length_append, htk_len, kittenToSlab_length hE hsh', hEc]
    unfold KittenLayout.scrLen at hL_scr; unfold KittenLayout.slabLen; omega
  have hpre : ∀ i < L.k6Base, scr'[i]? = scr[i]? := fun i hi => by
    rw [List.getElem?_append_left (by rw [htk_len]; exact hi), List.getElem?_take_of_lt hi]
  have hof : kittenStateOfScratch L scr' = ks' := by
    unfold kittenStateOfScratch scr'
    have hdrop_eq : (scr.take L.k6Base ++ kittenToSlab ks').drop L.k6Base = kittenToSlab ks' := by
      rw [List.drop_append_of_le_length (by rw [htk_len]; exact Nat.le_refl _)]
      simp
    rw [hdrop_eq, ← hEc]
    exact kittenOfSlab_toSlab hE hsh' hmv'
  have hm_arr : (array (t := i32) h.scratch_buf scr' ⋆ R0) m := by
    have hjoin := kitten_append_eq_array_scratch hE (p := h.scratch_buf)
      (by rw [hEc]; exact htk_len) hsh'
    rw [hEc] at hjoin
    rw [hjoin] at hm
    exact hm
  exact ⟨hscr'_len, hpre, hof, hm_arr⟩

/-! ## 2. Pointer & BitVec Arithmetic Helpers -/

public def xorshift32Step (rs : BitVec 32) : BitVec 32 :=
  let rs1 := rs ^^^ (rs <<< (13 : Nat))
  let rs2 := rs1 ^^^ (rs1 >>> (17 : Nat))
  rs2 ^^^ (rs2 <<< (5 : Nat))

public theorem sim_minScr_of_kInv {h : FullHdr} {P : (Nat → Bool) → Prop} {scr : List (BitVec 32)}
    (hK : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)) :
    kittenMinScr ≤ h.scratch_cap.toNat := by
  have hpos : 0 < kittenMaxVars h.scratch_cap.toNat := by
    have := hK.heff
    change 256 ≤ _ ∧ _ ≤ kittenMaxVars h.scratch_cap.toNat ∧ _ at this
    omega
  exact (kittenMaxVars_pos_bounds hpos).1

public theorem sim_mv32_eq {cap : Nat} (hge : kittenMinScr ≤ cap) :
    (BitVec.ofNat 64 (kittenMaxVars cap)).setWidth 32 = (kittenLayoutOfCap cap).mv32 := by
  have hb := (kittenMaxVars_bounds hge).2.1
  unfold KittenLayout.mv32 kittenLayoutOfCap; grind

public theorem sim_kPtr_eq (L : KittenLayout) (hL : L.Valid) (pScr : BitVec 64) :
    pScr + BitVec.setWidth 64 ((1280 : BitVec 32) + (L.mv32 <<< (1 : Nat))) * 4 = L.kPtr pScr := by
  have := kittenLayout_mv32_toNat hL
  have := hL.2.1; have := kittenLayout_scr_lt hL
  unfold KittenLayout.kPtr dimacsBound KittenLayout.scrLen KittenLayout.k6Base
    KittenLayout.k6Fixed at *
  grind

public theorem sim_hdr_max_v (ks : KittenState) :
    (kittenHdrWords ks)[84 / 4]? = some ks.max_v := rfl

public theorem sim_hdr_rs (ks : KittenState) {hht : ks.hdrTail.length = 7} :
    (kittenHdrWords ks)[100 / 4]? = some (ks.hdrTail[0]'(by omega)) := by
  unfold kittenHdrWords
  simp [List.getElem?_eq_getElem (by omega : 0 < ks.hdrTail.length)]

public theorem sim_hdr_set_rs (ks : KittenState) (rs : BitVec 32) :
    (kittenHdrWords ks).set (100 / 4) rs =
      kittenHdrWords { ks with hdrTail := ks.hdrTail.set 0 rs } := rfl

public theorem sim_hdr_phase (ks : KittenState) :
    (kittenHdrWords ks)[76 / 4]? = some ks.phase := rfl

public theorem sim_hdr_set_phase (ks : KittenState) (ph : BitVec 32) :
    (kittenHdrWords ks).set (76 / 4) ph = kittenHdrWords { ks with phase := ph } := rfl

public theorem sim_hdr_set_nassump (ks : KittenState) (na : BitVec 32) :
    (kittenHdrWords ks).set (60 / 4) na = kittenHdrWords { ks with nassump := na } := rfl

/-! ## 3. `KittenInv`, `kittenTailEq`, `SweepConeOk`, & `SweepHwmOk` Preservation -/

private theorem sim_fl_bit0_and2 (fl b : BitVec 32) (h : (fl &&& 2#32) = 0#32) :
    (((fl &&& ~~~1#32) ||| (b &&& 1#32)) &&& 2#32) = 0#32 := by
  grind

public theorem kittenInv_set_flags_bit0 {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {i : Nat} (hi : i < ks.max_v.toNat) (b : BitVec 32)
    (hinv : KittenInv L P ks) :
    let v := (ks.flags[i]?.getD 0#32 &&& ~~~1#32) ||| (b &&& 1#32)
    KittenInv L P { ks with flags := ks.flags.set i v } := by
  intro v
  have hcl := hinv.clauses
  have hsh := hinv.shapes
  have hi_eff : i < (kittenSubOf L ks.max_v.toNat).effV := by
    rw [kittenSubOf_effV hinv.heff]; exact hi
  refine ⟨hinv.heff, { hsh with flags_len := by simp [hsh.flags_len] },
    kittenClausesOk_cast hcl (h_fl := Or.inr fun u hu => by
      by_cases hui : u = i
      · subst hui
        rw [List.getElem?_set_self (by rw [hsh.flags_len]; exact hi_eff), Option.getD_some]
        exact sim_fl_bit0_and2 _ _ (hcl.flags_clean u hu)
      · rw [List.getElem?_set_ne (Ne.symm hui)]; exact hcl.flags_clean u hu),
    hinv.watches, kittenBaseAssignOk_cast hinv.assign, hinv.reasons⟩

public theorem kittenTailEq_set_flags {L : KittenLayout} {ks : KittenState}
    {i : Nat} (hi : i < ks.nv.toNat) (val : BitVec 32) :
    kittenTailEq L ks { ks with flags := ks.flags.set i val } :=
  ⟨rfl, rfl, fun v hv _ =>
    ⟨rfl, rfl, List.getElem?_set_ne (by omega), rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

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

public theorem kittenTailEq_set_hdrTail0 {L : KittenLayout} (ks : KittenState) (v : BitVec 32) :
    kittenTailEq L ks { ks with hdrTail := ks.hdrTail.set 0 v } :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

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
  unfold sweepKExt
  have h1 : ((scr'.drop (1280 + L.maxV)).take L.maxV).length = L.maxV := by
    rw [List.length_take, List.length_drop]; unfold KittenLayout.k6Base at hlen'; omega
  have h2 : ((scr.drop (1280 + L.maxV)).take L.maxV).length = L.maxV := by
    rw [List.length_take, List.length_drop]; unfold KittenLayout.k6Base at hlen; omega
  apply List.ext_getElem (h1.trans h2.symm)
  intro i hi1 hi2
  have hi : i < L.maxV := by omega
  have hi_base : 1280 + L.maxV + i < L.k6Base := by unfold KittenLayout.k6Base; omega
  have hget := hpre (1280 + L.maxV + i) hi_base
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
  simp only [List.getElem_take, List.getElem_drop]
  exact Option.some.inj hget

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
    have hscr := kittenLayoutOfCap_scrLen hc.scr_ge
    unfold KittenLayout.scrLen at hscr; dsimp only [L]; omega
  have hkext_eq : sweepKExt L scr' = sweepKExt L vs.scratch_buf :=
    sweepKExt_eq_of_prefix (by omega) (by omega) hpre
  have hmaxV_eq : L.maxV = kittenMaxVars h.scratch_cap.toNat := rfl
  have hks_nv_le :
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat ≤
        kittenMaxVars h.scratch_cap.toNat := by
    have h1 := hc.inv.clauses.nv_le
    have h2 := kittenSubOf_effV hc.inv.heff
    have h3 := hc.inv.heff.2.1
    change (kittenStateOfScratch L vs.scratch_buf).nv.toNat ≤ _ at h1
    rw [h2] at h1
    exact Nat.le_trans h1 h3
  have hk6_eq : L.k6Base = 1280 + 2 * kittenMaxVars h.scratch_cap.toNat := rfl
  refine
    { nv_pos := hc.nv_pos
      nv_le_maxV := hc.nv_le_maxV
      nv_le_cv := hc.nv_le_cv
      ks_nv_le_cv := by
        change (kittenStateOfScratch L scr').nv.toNat ≤ _; rw [hnv']; exact hc.ks_nv_le_cv
      cone_lt := hc.cone_lt
      cone_nodup := hc.cone_nodup
      kimp_ok := fun i hi => by
        have hi_b : 1280 + i < L.k6Base := by
          rw [hk6_eq]; have := hc.nv_le_maxV; omega
        change (let ki := scr'[1280 + i]?.getD 0xFFFFFFFF#32;
          ki = 0xFFFFFFFF#32 ∨ (ki.toNat < (kittenStateOfScratch L scr').nv.toNat ∧
            scr'[1280 + kittenMaxVars h.scratch_cap.toNat + ki.toNat]? = vs.work_stk1[i]?))
        rw [hpre (1280 + i) hi_b, hnv']
        rcases hc.kimp_ok i hi with hff | ⟨hlt, heq⟩
        · exact Or.inl hff
        · right; refine ⟨hlt, ?_⟩
          have hki_b : 1280 + kittenMaxVars h.scratch_cap.toNat +
              (vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32).toNat < L.k6Base := by
            rw [hk6_eq]; omega
          rw [hpre _ hki_b]; exact heq
      kext_lt := fun ki hki => by
        change ki < (kittenStateOfScratch L scr').nv.toNat at hki
        rw [hnv'] at hki
        have hki_b : 1280 + kittenMaxVars h.scratch_cap.toNat + ki < L.k6Base := by
          rw [hk6_eq]; omega
        change (scr'[1280 + kittenMaxVars h.scratch_cap.toNat + ki]?.getD 0#32).toNat < _
        rw [hpre _ hki_b]; exact hc.kext_lt ki hki
      kext_nodup := fun a ha b hb hab => by
        change a < (kittenStateOfScratch L scr').nv.toNat at ha
        change b < (kittenStateOfScratch L scr').nv.toNat at hb
        rw [hnv'] at ha hb
        have ha_b : 1280 + kittenMaxVars h.scratch_cap.toNat + a < L.k6Base := by
          rw [hk6_eq]; omega
        have hb_b : 1280 + kittenMaxVars h.scratch_cap.toNat + b < L.k6Base := by
          rw [hk6_eq]; omega
        change scr'[1280 + kittenMaxVars h.scratch_cap.toNat + a]? ≠
          scr'[1280 + kittenMaxVars h.scratch_cap.toNat + b]?
        rw [hpre _ ha_b, hpre _ hb_b]; exact hc.kext_nodup a ha b hb hab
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
@[expose] public def coneLift (ws : List (BitVec 32)) (l : Nat) : Nat :=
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
    | cons x _ => exfalso; exact Nat.not_lt_zero x (hlt x List.mem_cons_self)
  | succ m ih =>
    intro xs hnd hlt
    by_cases hm : m ∈ xs
    · have hlt' : ∀ x ∈ xs.erase m, x < m := fun x hx => by
        have hne : x ≠ m := fun heq => by subst heq; exact cone_nodup_not_mem_erase hnd hx
        have hxm := hlt x (List.mem_of_mem_erase hx)
        omega
      have hlen := ih (hnd.erase m) hlt'
      have hle : xs.length ≤ (xs.erase m).length + 1 := by
        rw [List.length_erase_of_mem hm]; cases xs <;> simp_all <;> omega
      omega
    · exact Nat.le_trans (ih hnd fun x hx => by
        have h1 := hlt x hx; have hne : x ≠ m := fun heq => hm (heq ▸ hx); omega) (Nat.le_succ m)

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
    (hik : i < k) : (xs.set i v).drop k = xs.drop k := by
  refine List.ext_getElem (by simp) fun j _ h2 => ?_
  simp only [List.length_drop] at h2
  rw [List.getElem_drop, List.getElem_drop, List.getElem_set_ne (by omega)]

public theorem cone_list_drop_set_le {α : Type} (xs : List α) {i k : Nat} (v : α)
    (hki : k ≤ i) : (xs.set i v).drop k = (xs.drop k).set (i - k) v := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.length_drop, List.length_set] at h1 h2
  rw [List.getElem_drop]
  by_cases hje : j = i - k
  · subst hje
    have hke : k + (i - k) = i := Nat.add_sub_cancel' hki
    have hL : (xs.set i v)[k + (i - k)]'(by simp only [List.length_set]; omega) = v := by
      simp [hke]
    have hR : ((xs.drop k).set (i - k) v)[i - k]'(by simp; omega) = v :=
      List.getElem_set_self (by simp; omega)
    exact hL.trans hR.symm
  · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (Ne.symm hje), List.getElem_drop]

private theorem cone_list_take_drop_set {α : Type} (xs : List α) {off len j : Nat} (v : α)
    (hj : j < len) (hbd : off + len ≤ xs.length) :
    (((xs.set (off + j) v).drop off).take len) = ((xs.drop off).take len).set j v := by
  rw [cone_list_drop_set_le xs v (Nat.le_add_right off j), Nat.add_sub_cancel_left]
  refine List.ext_getElem (by simp) fun k hk1 _ => ?_
  have hk : k < len := by simp at hk1; omega
  rw [List.getElem_take]
  by_cases hjk : k = j
  · subst hjk
    rw [List.getElem_set_self (by simp; omega)]
    exact (List.getElem_set_self (by simp; omega)).symm
  · rw [List.getElem_set_ne (Ne.symm hjk), List.getElem_set_ne (Ne.symm hjk), List.getElem_take]

private theorem cone_list_take_drop_set_ge {α : Type} (xs : List α) {off len idx : Nat} (v : α)
    (hge : off + len ≤ idx) : (((xs.set idx v).drop off).take len) = (xs.drop off).take len := by
  rw [cone_list_drop_set_le xs v (by omega)]
  refine List.ext_getElem (by simp) fun j h1 _ => ?_
  simp only [List.length_take, List.length_drop, List.length_set] at h1
  rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by omega)]

public theorem cone_scr_get_hdr {L : KittenLayout} {scr : List (BitVec 32)}
    (hL : L.Valid) (hsl : scr.length = L.scrLen) {idx : Nat} (hidx : idx < 25) :
    L.k6Base + idx < scr.length ∧
    scr[L.k6Base + idx]'(by
      rw [hsl]; have := hL.1; unfold KittenLayout.scrLen KittenLayout.k6Fixed; omega) =
      (scr.drop L.k6Base)[idx]?.getD 0#32 := by
  have hlt : L.k6Base + idx < scr.length := by
    rw [hsl]; have := hL.1; unfold KittenLayout.scrLen KittenLayout.k6Fixed; omega
  refine ⟨hlt, ?_⟩
  rw [List.getElem?_drop, List.getElem?_eq_getElem hlt, Option.getD_some]

public theorem cone_scr_set_25 {L : KittenLayout} {scr : List (BitVec 32)}
    (hL : L.Valid) (hsl : scr.length = L.scrLen) (v : BitVec 32) :
    let ks := kittenStateOfScratch L scr
    let scr' := scr.set (L.k6Base + 25) v
    L.k6Base + 25 < scr.length ∧
    scr'.length = scr.length ∧
    kittenStateOfScratch L scr' = { ks with hdrTail := ks.hdrTail.set 0 v } := by
  intro ks scr'
  have h25 : L.k6Base + 25 < scr.length := by
    rw [hsl]; have := hL.1; unfold KittenLayout.scrLen KittenLayout.k6Fixed; omega
  refine ⟨h25, List.length_set, ?_⟩
  have hd : scr'.drop L.k6Base = (scr.drop L.k6Base).set 25 v := by
    dsimp only [scr']
    simpa only [Nat.add_sub_cancel_left] using cone_list_drop_set_le scr v (Nat.le_add_right _ _)
  have hsub : kittenSubOfSlab L (scr'.drop L.k6Base) = kittenSubOfSlab L (scr.drop L.k6Base) := by
    unfold kittenSubOfSlab; rw [hd, List.getElem?_set_ne (by decide)]
  unfold kittenStateOfScratch KittenState.ofSlab
  rw [hsub]
  let E := kittenSubOfSlab L (scr.drop L.k6Base)
  have hslab : (scr.drop L.k6Base).length = L.slabLen := by
    rw [List.length_drop, hsl]; unfold KittenLayout.scrLen KittenLayout.slabLen; omega
  have hht_eq : ((scr'.drop L.k6Base).drop 25).take 7 =
      (((scr.drop L.k6Base).drop 25).take 7).set 0 v := by
    rw [hd]; exact cone_list_take_drop_set (scr.drop L.k6Base) (off := 25) (len := 7) (j := 0) v
      (by decide) (by rw [hslab]; unfold KittenLayout.slabLen KittenLayout.k6Fixed; omega)
  have hf : ∀ i < 25, (scr'.drop L.k6Base)[i]? = (scr.drop L.k6Base)[i]? := fun i hi => by
    rw [hd]; exact List.getElem?_set_ne (by omega)
  have hg : ∀ o, 32 ≤ o → (scr'.drop L.k6Base).drop o = (scr.drop L.k6Base).drop o := fun o ho => by
    rw [hd]; exact cone_list_drop_set_lt (scr.drop L.k6Base) v (by omega)
  have ho_ge : 32 ≤ E.oLvl ∧ 32 ≤ E.oRsn ∧ 32 ≤ E.oQPrev ∧ 32 ≤ E.oQNext ∧ 32 ≤ E.oQStamp ∧
      32 ≤ E.oTrl ∧ 32 ≤ E.oFlags ∧ 32 ≤ E.oAna ∧ 32 ≤ E.oKl ∧ 32 ≤ E.oAssump ∧ 32 ≤ E.oVals ∧
      32 ≤ E.oWHead ∧ 32 ≤ E.oWLink ∧ 32 ≤ E.oClOff ∧ 32 ≤ E.oClSz ∧ 32 ≤ E.oWTail ∧
      32 ≤ E.oUnits ∧ 32 ≤ E.oArena := by
    simp only [KittenSub.oLvl, KittenSub.oRsn, KittenSub.oQPrev, KittenSub.oQNext,
      KittenSub.oQStamp, KittenSub.oTrl, KittenSub.oFlags, KittenSub.oAna, KittenSub.oKl,
      KittenSub.oAssump, KittenSub.oVals, KittenSub.oWHead, KittenSub.oWLink,
      KittenSub.oClOff, KittenSub.oClSz, KittenSub.oWTail, KittenSub.oUnits, KittenSub.oArena]
    omega
  unfold KittenState.ofSlabAt
  rw [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide), hf 4 (by decide),
    hf 5 (by decide), hf 6 (by decide), hf 7 (by decide), hf 8 (by decide), hf 9 (by decide),
    hf 10 (by decide), hf 11 (by decide), hf 12 (by decide), hf 13 (by decide), hf 14 (by decide),
    hf 15 (by decide), hf 16 (by decide), hf 17 (by decide), hf 18 (by decide), hf 19 (by decide),
    hf 20 (by decide), hf 21 (by decide), hf 22 (by decide), hf 23 (by decide), hf 24 (by decide),
    hht_eq, hg E.oLvl ho_ge.1, hg E.oRsn ho_ge.2.1, hg E.oQPrev ho_ge.2.2.1,
    hg E.oQNext ho_ge.2.2.2.1, hg E.oQStamp ho_ge.2.2.2.2.1, hg E.oTrl ho_ge.2.2.2.2.2.1,
    hg E.oFlags ho_ge.2.2.2.2.2.2.1, hg E.oAna ho_ge.2.2.2.2.2.2.2.1,
    hg E.oKl ho_ge.2.2.2.2.2.2.2.2.1, hg E.oAssump ho_ge.2.2.2.2.2.2.2.2.2.1,
    hg E.oVals ho_ge.2.2.2.2.2.2.2.2.2.2.1, hg E.oWHead ho_ge.2.2.2.2.2.2.2.2.2.2.2.1,
    hg E.oWLink ho_ge.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hg E.oClOff ho_ge.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hg E.oClSz ho_ge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hg E.oWTail ho_ge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hg E.oUnits ho_ge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hg E.oArena ho_ge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  rfl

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
  have hsub_eq : kittenSubOfSlab L (scr.drop L.k6Base) = E := rfl
  have hE : E.Valid := kittenSubOf_valid hL _
  have hE_cap : E.cap = L := by dsimp only [E, kittenSubOf]; split <;> rfl
  have hE_le : E.effV ≤ L.maxV := by rw [← hE_cap]; exact hE.2.2.1
  have heff_mv : E.effV = ks.max_v.toNat := kittenSubOf_effV hK.heff
  have hnv_eff : nv.toNat ≤ E.effV := by
    have := hK.clauses.nv_le; rw [heff_mv] at ⊢
    exact Nat.le_trans hnv_le (by rw [← heff_mv]; exact this)
  have hslab : (scr.drop L.k6Base).length = L.slabLen := by
    rw [List.length_drop, hsl]; unfold KittenLayout.scrLen KittenLayout.slabLen; omega
  have hqnext_bd : E.oQNext + E.effV ≤ L.slabLen := by
    have := hE_le; unfold KittenSub.oQNext KittenLayout.slabLen KittenLayout.k6Fixed; omega
  have hqn_idx : L.k6Base + E.oQNext + (nv.toNat - 1) < scr.length := by
    have := hE_le; have := hnv_eff
    rw [hsl]; unfold KittenSub.oQNext KittenLayout.scrLen KittenLayout.k6Fixed; omega
  refine ⟨hqn_idx, by simp [scr2, scr1], ?_⟩
  let qnIdx := E.oQNext + (nv.toNat - 1)
  have hqn_ge32 : 32 ≤ qnIdx := by dsimp only [qnIdx]; unfold KittenSub.oQNext; omega
  have hxs : scr2.drop L.k6Base =
      ((((((scr.drop L.k6Base).set 0 nv).set 5 (nv - te)).set 8 (nv - 1#32)).set
        9 (nv - 1#32)).set 10 nv).set qnIdx 0xFFFFFFFF#32 := by
    dsimp only [scr2, scr1, qnIdx]
    simp only [Nat.add_assoc, cone_list_drop_set_le _ _ (Nat.le_add_right L.k6Base _),
      Nat.add_sub_cancel_left]
  have hlen_xs : (scr.drop L.k6Base).length = L.slabLen := hslab
  have hsub2 : kittenSubOfSlab L (scr2.drop L.k6Base) = E := by
    unfold kittenSubOfSlab; rw [hxs]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
    exact hsub_eq
  unfold kittenStateOfScratch KittenState.ofSlab
  rw [hsub2]
  have hf_ne : ∀ j ∉ ([0, 5, 8, 9, 10] : List Nat), j < 25 →
      (scr2.drop L.k6Base)[j]? = (scr.drop L.k6Base)[j]? := fun j hmem hj => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hmem
    rw [hxs, List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hmem.2.2.2.2),
      List.getElem?_set_ne (Ne.symm hmem.2.2.2.1), List.getElem?_set_ne (Ne.symm hmem.2.2.1),
      List.getElem?_set_ne (Ne.symm hmem.2.1), List.getElem?_set_ne (Ne.symm hmem.1)]
  have hslab_gt : 10 < L.slabLen := by unfold KittenLayout.slabLen KittenLayout.k6Fixed; omega
  have hf_0 : (scr2.drop L.k6Base)[0]? = some nv := by
    rw [hxs, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_self (by omega)]
  have hf_5 : (scr2.drop L.k6Base)[5]? = some (nv - te) := by
    rw [hxs, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by simp only [List.length_set, hlen_xs]; omega)]
  have hf_8 : (scr2.drop L.k6Base)[8]? = some (nv - 1#32) := by
    rw [hxs, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by simp only [List.length_set, hlen_xs]; omega)]
  have hf_9 : (scr2.drop L.k6Base)[9]? = some (nv - 1#32) := by
    rw [hxs, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by simp only [List.length_set, hlen_xs]; omega)]
  have hf_10 : (scr2.drop L.k6Base)[10]? = some nv := by
    rw [hxs, List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp only [List.length_set, hlen_xs]; omega)]
  have hht_eq : ((scr2.drop L.k6Base).drop 25).take 7 = ((scr.drop L.k6Base).drop 25).take 7 := by
    rw [hxs, cone_list_take_drop_set_ge _ _ (by omega : 25 + 7 ≤ qnIdx),
      cone_list_drop_set_lt _ _ (by decide : 10 < 25),
      cone_list_drop_set_lt _ _ (by decide : 9 < 25),
      cone_list_drop_set_lt _ _ (by decide : 8 < 25),
      cone_list_drop_set_lt _ _ (by decide : 5 < 25),
      cone_list_drop_set_lt _ _ (by decide : 0 < 25)]
  have hdrop_hdr : ∀ o, 32 ≤ o →
      ((((((scr.drop L.k6Base).set 0 nv).set 5 (nv - te)).set 8 (nv - 1#32)).set
        9 (nv - 1#32)).set 10 nv).drop o = (scr.drop L.k6Base).drop o := fun o ho => by
    rw [cone_list_drop_set_lt _ _ (by omega : 10 < o),
      cone_list_drop_set_lt _ _ (by omega : 9 < o),
      cone_list_drop_set_lt _ _ (by omega : 8 < o),
      cone_list_drop_set_lt _ _ (by omega : 5 < o),
      cone_list_drop_set_lt _ _ (by omega : 0 < o)]
  have hpre_take : ∀ o len, 32 ≤ o → o + len ≤ qnIdx →
      ((scr2.drop L.k6Base).drop o).take len = ((scr.drop L.k6Base).drop o).take len := by
    intro o len ho hbd
    rw [hxs, cone_list_take_drop_set_ge _ _ hbd, hdrop_hdr o ho]
  have hpost_drop : ∀ o, qnIdx < o →
      (scr2.drop L.k6Base).drop o = (scr.drop L.k6Base).drop o := fun o ho => by
    rw [hxs, cone_list_drop_set_lt _ _ ho, hdrop_hdr o (by omega)]
  have hqn_take : ((scr2.drop L.k6Base).drop E.oQNext).take E.effV =
      (((scr.drop L.k6Base).drop E.oQNext).take E.effV).set (nv.toNat - 1) 0xFFFFFFFF#32 := by
    rw [hxs]
    have h1 := cone_list_take_drop_set
      (((((scr.drop L.k6Base).set 0 nv).set 5 (nv - te)).set 8 (nv - 1#32)).set
        9 (nv - 1#32) |>.set 10 nv)
      (off := E.oQNext) (len := E.effV) (j := nv.toNat - 1) 0xFFFFFFFF#32
      (by omega) (by simp [hlen_xs]; exact hqnext_bd)
    simpa only [qnIdx, hdrop_hdr E.oQNext (by unfold KittenSub.oQNext; omega)] using h1
  unfold KittenState.ofSlabAt
  rw [hf_0, hf_ne 1 (by decide) (by decide), hf_ne 2 (by decide) (by decide),
    hf_ne 3 (by decide) (by decide), hf_ne 4 (by decide) (by decide), hf_5,
    hf_ne 6 (by decide) (by decide), hf_ne 7 (by decide) (by decide), hf_8, hf_9, hf_10,
    hf_ne 11 (by decide) (by decide), hf_ne 12 (by decide) (by decide),
    hf_ne 13 (by decide) (by decide), hf_ne 14 (by decide) (by decide),
    hf_ne 15 (by decide) (by decide), hf_ne 16 (by decide) (by decide),
    hf_ne 17 (by decide) (by decide), hf_ne 18 (by decide) (by decide),
    hf_ne 19 (by decide) (by decide), hf_ne 20 (by decide) (by decide),
    hf_ne 21 (by decide) (by decide), hf_ne 22 (by decide) (by decide),
    hf_ne 23 (by decide) (by decide), hf_ne 24 (by decide) (by decide),
    hht_eq, hqn_take,
    hpre_take E.oLvl E.effV (by simp only [KittenSub.oLvl]; omega)
      (by simp only [KittenSub.oLvl, KittenSub.oQNext, qnIdx]; omega),
    hpre_take E.oRsn E.effV (by simp only [KittenSub.oRsn]; omega)
      (by simp only [KittenSub.oRsn, KittenSub.oQNext, qnIdx]; omega),
    hpre_take E.oQPrev E.effV (by simp only [KittenSub.oQPrev]; omega)
      (by simp only [KittenSub.oQPrev, KittenSub.oQNext, qnIdx]; omega),
    hpost_drop E.oQStamp (by simp only [KittenSub.oQStamp, KittenSub.oQNext, qnIdx]; omega),
    hpost_drop E.oTrl (by simp only [KittenSub.oTrl, KittenSub.oQNext, qnIdx]; omega),
    hpost_drop E.oFlags (by simp only [KittenSub.oFlags, KittenSub.oQNext, qnIdx]; omega),
    hpost_drop E.oAna (by simp only [KittenSub.oAna, KittenSub.oQNext, qnIdx]; omega),
    hpost_drop E.oKl (by simp only [KittenSub.oKl, KittenSub.oQNext, qnIdx]; omega),
    hpost_drop E.oAssump (by simp only [KittenSub.oAssump, KittenSub.oQNext, qnIdx]; omega),
    hpost_drop E.oVals (by simp only [KittenSub.oVals, KittenSub.oQNext, qnIdx]; omega),
    hpost_drop E.oWHead (by simp only [KittenSub.oWHead, KittenSub.oQNext, qnIdx]; omega),
    hpost_drop E.oWLink (by simp only [KittenSub.oWLink, KittenSub.oQNext, qnIdx]; omega),
    hpost_drop E.oClOff
      (by simp only [KittenSub.oClOff, KittenSub.oWLink, KittenSub.oQNext, qnIdx]; omega),
    hpost_drop E.oClSz
      (by simp only [KittenSub.oClSz, KittenSub.oClOff,
        KittenSub.oWLink, KittenSub.oQNext, qnIdx]; omega),
    hpost_drop E.oWTail
      (by simp only [KittenSub.oWTail, KittenSub.oClSz, KittenSub.oClOff,
        KittenSub.oWLink, KittenSub.oQNext, qnIdx]; omega),
    hpost_drop E.oUnits
      (by simp only [KittenSub.oUnits, KittenSub.oWTail, KittenSub.oClSz, KittenSub.oClOff,
        KittenSub.oWLink, KittenSub.oQNext, qnIdx]; omega),
    hpost_drop E.oArena
      (by simp only [KittenSub.oArena, KittenSub.oClSz, KittenSub.oClOff,
        KittenSub.oWLink, KittenSub.oQNext, qnIdx]; omega)]
  rfl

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
  have hxs : scr1.drop L.k6Base =
      ((((((scr.drop L.k6Base).set 0 0#32).set 5 0#32).set 7 0xFFFFFFFF#32).set
        8 0xFFFFFFFF#32).set 9 0xFFFFFFFF#32).set 10 0#32 := by
    dsimp only [scr1]
    simp only [cone_list_drop_set_le _ _ (Nat.le_add_right L.k6Base _), Nat.add_sub_cancel_left]
  have hlen_xs : (scr.drop L.k6Base).length = L.slabLen := by
    rw [List.length_drop, hsl]; unfold KittenLayout.scrLen KittenLayout.slabLen; omega
  have hslab_gt : 10 < L.slabLen := by unfold KittenLayout.slabLen KittenLayout.k6Fixed; omega
  have hsub2 : kittenSubOfSlab L (scr1.drop L.k6Base) = kittenSubOfSlab L (scr.drop L.k6Base) := by
    unfold kittenSubOfSlab; rw [hxs]
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
  unfold kittenStateOfScratch KittenState.ofSlab
  rw [hsub2]
  let E := kittenSubOfSlab L (scr.drop L.k6Base)
  have hf_ne : ∀ j ∉ ([0, 5, 7, 8, 9, 10] : List Nat), j < 25 →
      (scr1.drop L.k6Base)[j]? = (scr.drop L.k6Base)[j]? := fun j hmem hj => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hmem
    rw [hxs, List.getElem?_set_ne (Ne.symm hmem.2.2.2.2.2),
      List.getElem?_set_ne (Ne.symm hmem.2.2.2.2.1),
      List.getElem?_set_ne (Ne.symm hmem.2.2.2.1), List.getElem?_set_ne (Ne.symm hmem.2.2.1),
      List.getElem?_set_ne (Ne.symm hmem.2.1), List.getElem?_set_ne (Ne.symm hmem.1)]
  have hf_0 : (scr1.drop L.k6Base)[0]? = some 0#32 := by
    rw [hxs, List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_self (by omega)]
  have hf_5 : (scr1.drop L.k6Base)[5]? = some 0#32 := by
    rw [hxs, List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by simp only [List.length_set, hlen_xs]; omega)]
  have hf_7 : (scr1.drop L.k6Base)[7]? = some 0xFFFFFFFF#32 := by
    rw [hxs, List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by simp only [List.length_set, hlen_xs]; omega)]
  have hf_8 : (scr1.drop L.k6Base)[8]? = some 0xFFFFFFFF#32 := by
    rw [hxs, List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by simp only [List.length_set, hlen_xs]; omega)]
  have hf_9 : (scr1.drop L.k6Base)[9]? = some 0xFFFFFFFF#32 := by
    rw [hxs, List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by simp only [List.length_set, hlen_xs]; omega)]
  have hf_10 : (scr1.drop L.k6Base)[10]? = some 0#32 := by
    rw [hxs, List.getElem?_set_self (by simp only [List.length_set, hlen_xs]; omega)]
  have hg : ∀ o, 25 ≤ o → (scr1.drop L.k6Base).drop o = (scr.drop L.k6Base).drop o := fun o ho => by
    rw [hxs, cone_list_drop_set_lt _ _ (by omega : 10 < o),
      cone_list_drop_set_lt _ _ (by omega : 9 < o),
      cone_list_drop_set_lt _ _ (by omega : 8 < o),
      cone_list_drop_set_lt _ _ (by omega : 7 < o),
      cone_list_drop_set_lt _ _ (by omega : 5 < o),
      cone_list_drop_set_lt _ _ (by omega : 0 < o)]
  have ho_ge : 25 ≤ E.oLvl ∧ 25 ≤ E.oRsn ∧ 25 ≤ E.oQPrev ∧ 25 ≤ E.oQNext ∧ 25 ≤ E.oQStamp ∧
      25 ≤ E.oTrl ∧ 25 ≤ E.oFlags ∧ 25 ≤ E.oAna ∧ 25 ≤ E.oKl ∧ 25 ≤ E.oAssump ∧ 25 ≤ E.oVals ∧
      25 ≤ E.oWHead ∧ 25 ≤ E.oWLink ∧ 25 ≤ E.oClOff ∧ 25 ≤ E.oClSz ∧ 25 ≤ E.oWTail ∧
      25 ≤ E.oUnits ∧ 25 ≤ E.oArena := by
    simp only [KittenSub.oLvl, KittenSub.oRsn, KittenSub.oQPrev, KittenSub.oQNext,
      KittenSub.oQStamp, KittenSub.oTrl, KittenSub.oFlags, KittenSub.oAna, KittenSub.oKl,
      KittenSub.oAssump, KittenSub.oVals, KittenSub.oWHead, KittenSub.oWLink,
      KittenSub.oClOff, KittenSub.oClSz, KittenSub.oWTail, KittenSub.oUnits, KittenSub.oArena]
    omega
  unfold KittenState.ofSlabAt
  rw [hf_0, hf_ne 1 (by decide) (by decide), hf_ne 2 (by decide) (by decide),
    hf_ne 3 (by decide) (by decide), hf_ne 4 (by decide) (by decide), hf_5,
    hf_ne 6 (by decide) (by decide), hf_7, hf_8, hf_9, hf_10,
    hf_ne 11 (by decide) (by decide), hf_ne 12 (by decide) (by decide),
    hf_ne 13 (by decide) (by decide), hf_ne 14 (by decide) (by decide),
    hf_ne 15 (by decide) (by decide), hf_ne 16 (by decide) (by decide),
    hf_ne 17 (by decide) (by decide), hf_ne 18 (by decide) (by decide),
    hf_ne 19 (by decide) (by decide), hf_ne 20 (by decide) (by decide),
    hf_ne 21 (by decide) (by decide), hf_ne 22 (by decide) (by decide),
    hf_ne 23 (by decide) (by decide), hf_ne 24 (by decide) (by decide),
    hg 25 (by omega), hg E.oLvl ho_ge.1, hg E.oRsn ho_ge.2.1, hg E.oQPrev ho_ge.2.2.1,
    hg E.oQNext ho_ge.2.2.2.1, hg E.oQStamp ho_ge.2.2.2.2.1, hg E.oTrl ho_ge.2.2.2.2.2.1,
    hg E.oFlags ho_ge.2.2.2.2.2.2.1, hg E.oAna ho_ge.2.2.2.2.2.2.2.1,
    hg E.oKl ho_ge.2.2.2.2.2.2.2.2.1, hg E.oAssump ho_ge.2.2.2.2.2.2.2.2.2.1,
    hg E.oVals ho_ge.2.2.2.2.2.2.2.2.2.2.1, hg E.oWHead ho_ge.2.2.2.2.2.2.2.2.2.2.2.1,
    hg E.oWLink ho_ge.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hg E.oClOff ho_ge.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hg E.oClSz ho_ge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hg E.oWTail ho_ge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hg E.oUnits ho_ge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hg E.oArena ho_ge.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  rfl

public theorem cone_shrink_nv_preserves_inv {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {mvC nv : BitVec 32}
    (hinv : KittenInv L P ks) (hsync : KittenTrailSynced ks)
    (hnv1 : 1 ≤ nv.toNat) (hnv_le : nv.toNat ≤ mvC.toNat) (_hmvC : mvC.toNat ≤ L.maxV)
    (hknv : ks.nv = mvC) (_hklvl : ks.lvl = 0#32) (hkna : ks.nassump = 0#32)
    (hbdd : KittenLitsBounded nv.toNat ks)
    (htrl_bdd : ∀ l ∈ kittenTrailLits ks, l < 2 * nv.toNat) :
    let ks' : KittenState :=
      { ks with
        nv := nv, unass := nv - ks.trl_end, qlast := nv - 1#32, qsearch := nv - 1#32,
        qstamp := nv, qnext := ks.qnext.set (nv.toNat - 1) 0xFFFFFFFF#32 }
    KittenInv L P ks' ∧ KittenTrailSynced ks' ∧ ks'.nv = nv := by
  intro ks'
  have hknv_to : ks.nv.toNat = mvC.toNat := congrArg BitVec.toNat hknv
  have hte_le : ks.trl_end.toNat ≤ nv.toNat := by
    have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
      rw [hinv.shapes.trl_len]; have := hinv.assign.trl_end_le; have := hinv.clauses.nv_le; omega
    have hlt_map : ∀ v ∈ (kittenTrailLits ks).map (· / 2), v < nv.toNat := fun v hv => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv; exact Nat.div_lt_of_lt_mul (htrl_bdd l hl)
    have hle := cone_nodup_subset_length hinv.assign.trl_nodup hlt_map
    simpa [kittenTrailLits, List.length_take, htrl_len] using hle
  have hunass_eq : (nv - ks.trl_end).toNat + ks.trl_end.toNat = nv.toNat := by bv_omega
  have hsh' : ks'.ShapesOk (kittenSubOf L ks.max_v.toNat) :=
    { hinv.shapes with qnext_len := by simp [ks', hinv.shapes.qnext_len] }
  have hcl' : KittenClausesOk (kittenSubOf L ks.max_v.toNat) P ks' :=
    { hinv.clauses with
      nv_le := by change nv.toNat ≤ _; have := hinv.clauses.nv_le; omega
      cl_wf := fun cid hc =>
        let w := hinv.clauses.cl_wf cid hc
        ⟨w.1, fun l hl => hbdd.1 cid hc l hl, w.2.2⟩
      assump_ok := fun _ hi => by simp [ks', hkna] at hi
      flags_clean := fun v hv => hinv.clauses.flags_clean v (by change v < nv.toNat at hv; omega) }
  have hw' : KittenWatchesOk ks' := by
    obtain ⟨ch, wslot, hch_len, hch_nd, hch_slot, hch_c, hch_ok⟩ := hinv.watches
    refine ⟨ch.take (2 * nv.toNat), wslot,
      by rw [List.length_take, hch_len, hknv_to, Nat.min_eq_left (by omega)], ?_, hch_slot, ?_, ?_⟩
    · have hflat : ch.flatten =
          (ch.take (2 * nv.toNat)).flatten ++ (ch.drop (2 * nv.toNat)).flatten := by
        simpa only [List.flatten_append] using
          congrArg List.flatten (List.take_append_drop (2 * nv.toNat) ch).symm
      exact hch_nd.sublist (hflat ▸ List.sublist_append_left _ _)
    · intro l hl
      have hl' : l < 2 * ks.nv.toNat := by change l < 2 * nv.toNat at hl; omega
      simpa [ks', List.getElem?_take_of_lt hl] using hch_c l hl'
    · intro l hl w hw
      have hl' : l < 2 * ks.nv.toNat := by change l < 2 * nv.toNat at hl; omega
      have hl_nv : l < 2 * nv.toNat := hl
      have hw1 : w ∈ ch[l]?.getD [] := by
        rw [List.getElem?_take_of_lt hl_nv] at hw; exact hw
      obtain ⟨w1, w2, w3, _, w5, w6, w7⟩ := hch_ok l hl' w hw1
      exact ⟨w1, w2, w3, hbdd.2 w w1 w2, w5, w6, w7⟩
  have hba' : KittenBaseAssignOk P ks' :=
    { trl_end_le := hte_le
      prop_le := hinv.assign.prop_le
      unass_eq := hunass_eq
      vals_dom := fun l hl => hinv.assign.vals_dom l (by change l < 2 * nv.toNat at hl; omega)
      vals_neg_iff := fun l hl =>
        hinv.assign.vals_neg_iff l (by change l < 2 * nv.toNat at hl; omega)
      vals_nz_iff_trl := fun l hl =>
        hinv.assign.vals_nz_iff_trl l (by change l < 2 * nv.toNat at hl; omega)
      trl_nodup := hinv.assign.trl_nodup
      trl_lt := fun l hl => htrl_bdd l hl
      trl_lvl_le := fun v hv => hinv.assign.trl_lvl_le v (by change v < nv.toNat at hv; omega)
      unass_lvl_zero := fun v hv =>
        hinv.assign.unass_lvl_zero v (by change v < nv.toNat at hv; omega)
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
      rw [hinv.shapes.trl_len]; have := hinv.assign.trl_end_le; have := hinv.clauses.nv_le; omega
    by_cases h0 : ks.trl_end.toNat = 0
    · exact h0
    · exfalso
      have hl_mem : (ks.trl[0]'(by omega)).toNat ∈ kittenTrailLits ks := by
        have := kitten_mem_trailLits_of_lt (i := 0) (by omega) htrl_len
        rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at this
      exact Nat.not_lt_zero _ (htrl_bdd _ hl_mem)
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
      trl_lt := fun l hl => by simp [ks']; exact absurd (htrl_bdd l hl) (Nat.not_lt_zero _)
      trl_lvl_le := fun _ hv => by simp [ks'] at hv
      unass_lvl_zero := fun _ hv => by simp [ks'] at hv
      trl_lvl_mono := hinv.assign.trl_lvl_mono
      dec_earliest := hinv.assign.dec_earliest
      lvl0_ok := hinv.assign.lvl0_ok }
  exact ⟨hte0, ⟨hinv.heff, { hinv.shapes with }, hcl', hw', hba', hinv.reasons⟩, hsync, rfl⟩

/-! ## 5. Pure Cone Model-Set & BitVec Helpers -/

public theorem coneModelSet_push_var {F_cur : List (List Nat)} {ws : List (BitVec 32)}
    {nv : Nat} {v : BitVec 32} {β : Nat → Bool}
    (h : ConeModelSet F_cur (ws.set nv v) (nv + 1) β) :
    ConeModelSet F_cur ws nv β := by
  rcases h with ⟨α, hα, hβ⟩
  exact ⟨α, hα, fun i hi => by
    have h1 := hβ i (by omega); rwa [List.getElem?_set_ne (by omega)] at h1⟩

private theorem cone_cnfClause_sat_congr {cl : List Nat} {β β' : Nat → Bool} {nv : Nat}
    (hlt : ∀ l ∈ cl, l < 2 * nv) (hag : ∀ i < nv, β i = β' i) :
    (cnfClause cl).Sat β ↔ (cnfClause cl).Sat β' := by
  simp only [clause_sat_cnfClause_iff]
  constructor
  · rintro ⟨l, hl, hs⟩; refine ⟨l, hl, ?_⟩
    have := hlt l hl; rw [show litVar l = l / 2 from rfl, ← hag (l / 2) (by omega)]; exact hs
  · rintro ⟨l, hl, hs⟩; refine ⟨l, hl, ?_⟩
    have := hlt l hl; rw [show litVar l = l / 2 from rfl, hag (l / 2) (by omega)]; exact hs

public theorem cone_kInv_restrict_nv {F_cur : List (List Nat)} {L : KittenLayout}
    {ws : List (BitVec 32)} {ks : KittenState} {nv_r nv' : Nat}
    (hinv : KittenInv L (ConeModelSet F_cur ws nv_r) ks)
    (hbdd : KittenLitsBounded nv' ks) (htrl : ∀ l ∈ kittenTrailLits ks, l < 2 * nv') :
    KittenInv L (ConeModelSet F_cur ws nv') ks := by
  have hlift : ∀ β, ConeModelSet F_cur ws nv' β →
      ∃ β', ConeModelSet F_cur ws nv_r β' ∧ ∀ i < nv', β i = β' i := by
    rintro β ⟨α, hα, hagree⟩
    exact ⟨fun i => α (ws[i]?.getD 0#32).toNat, ⟨α, hα, fun _ _ => rfl⟩, hagree⟩
  exact
    { heff := hinv.heff
      shapes := hinv.shapes
      clauses :=
        { hinv.clauses with
          cl_wf := fun cid hc =>
            let w := hinv.clauses.cl_wf cid hc
            ⟨w.1, w.2.1, fun β hβ =>
              let ⟨β', hβ', hag⟩ := hlift β hβ
              (cone_cnfClause_sat_congr (fun l hl => hbdd.1 cid hc l hl) hag).mpr
                (w.2.2.1 β' hβ'),
              w.2.2.2⟩
          incons_ok := fun hi β hβ =>
            let ⟨β', hβ', _⟩ := hlift β hβ
            hinv.clauses.incons_ok hi β' hβ' }
      watches := hinv.watches
      assign :=
        { hinv.assign with
          lvl0_ok := fun i hi hl0 =>
            let w := hinv.assign.lvl0_ok i hi hl0
            ⟨w.1, w.2.1, fun β hβ =>
              let ⟨β', hβ', hag⟩ := hlift β hβ
              have hte : ks.trl_end.toNat ≤ ks.trl.length := by
                rw [hinv.shapes.trl_len]
                exact Nat.le_trans hinv.assign.trl_end_le hinv.clauses.nv_le
              (cone_cnfClause_sat_congr
                (fun l hl => by
                  simp only [List.mem_singleton] at hl; subst hl
                  exact htrl _ (kitten_mem_trailLits_of_lt hi hte))
                hag).mpr (w.2.2 β' hβ')⟩ }
      reasons := hinv.reasons }

public theorem cone_semEntails_coneLift {F_cur : List (List Nat)} {ws : List (BitVec 32)}
    {nv : Nat} {xs : List (BitVec 32)}
    (hlts : ∀ x ∈ xs, x.toNat < 2 * nv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (xs.map (fun x => coneLift ws x.toNat)))) :
    kittenSemEntails (ConeModelSet F_cur ws nv) (xs.map BitVec.toNat) := by
  intro β ⟨α, hα, hagree⟩
  rw [CNF.entails_clause_def] at hent
  have hs := (clauseEvalVal_iff α _).mpr (hent α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_map] at hs ⊢
  rw [List.any_eq_true] at hs ⊢
  obtain ⟨x, hx, hsx⟩ := hs
  refine ⟨x, hx, ?_⟩
  have hlt := hlts x hx
  have ha := hagree (x.toNat / 2) (by omega)
  simp only [Function.comp_def, coneLift, evalLitVal, litVar, litSign] at hsx ⊢
  have hd : (2 * (ws[x.toNat / 2]?.getD 0#32).toNat + x.toNat % 2) / 2 =
      (ws[x.toNat / 2]?.getD 0#32).toNat := by omega
  have hm : (2 * (ws[x.toNat / 2]?.getD 0#32).toNat + x.toNat % 2) % 2 = x.toNat % 2 := by omega
  rw [hd, hm] at hsx
  rwa [ha]

public theorem cone_getElem_congr {α : Type} {xs : List α} {i j : Nat}
    (h : i = j) (hi : i < xs.length) (hj : j < xs.length) : xs[i]'hi = xs[j]'hj := by
  subst h; rfl

public theorem cone_bv32_shl1_or_and1 (a b : BitVec 32) (ha : a.toNat < 2 ^ 31) :
    ((a <<< 1) ||| (b &&& 1#32)).toNat = 2 * a.toNat + b.toNat % 2 := by
  have h1 : (b &&& 1#32).toNat = b.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hsh : (a <<< 1).toNat = 2 * a.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rcases Nat.mod_two_eq_zero_or_one b.toNat with h0 | h1m
  · have hb0 : b &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h1, h0]; rfl)
    rw [hb0, BitVec.or_zero, hsh, h0, Nat.add_zero]
  · have hb1 : b &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq (by rw [h1, h1m]; rfl)
    rw [hb1, h1m]
    let z := (a <<< 1) ||| 1#32
    have hz_and : z &&& 1#32 = 1#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [z, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      cases i with
      | zero => simp
      | succ j =>
        have h1j : (1#32 : BitVec 32).getLsbD (j + 1) = false := by
          change (1#32 : BitVec 32).toNat.testBit (j + 1) = false
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ]
          have hdiv : (1#32 : BitVec 32).toNat / (2 ^ j * 2) = 0 :=
            Nat.div_eq_of_lt (by
              rw [show (1#32 : BitVec 32).toNat = 1 from rfl]
              have := Nat.two_pow_pos j; omega)
          rw [hdiv]; rfl
        simp [h1j]
    have hz_shr : z >>> 1 = a := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [z, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      by_cases hsum : 1 + i < 32
      · simp [hsum, show 1 + i - 1 = i by omega, show ¬ (1 + i < 1) by omega]
      · have ha31 : a.getLsbD i = false := by
          change a.toNat.testBit i = false
          have h2p : 2 ^ 31 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha h2p)]; rfl
        simp [hsum, ha31]
    have hand_n : z.toNat % 2 = 1 := by
      have h := congrArg BitVec.toNat hz_and
      rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod] at h
      exact h
    have hshr_n : z.toNat / 2 = a.toNat := by
      have h := congrArg BitVec.toNat hz_shr
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h; simpa using h
    dsimp only [z] at hand_n hshr_n ⊢; omega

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

public theorem cone_mc_clamp_le {cap : Nat} {comp : BitVec 32}
    (hmo : (((BitVec.ofNat 64 (kittenMaxVars cap)).setWidth 32) * 3#32).toNat =
      3 * kittenMaxVars cap)
    (h : ¬ ((BitVec.ofNat 64 (kittenMaxVars cap)).setWidth 32).toNat * 3 % 2 ^ 32 <
      1024 * 2 ^ (comp.toNat % 32) % 2 ^ 32) :
    ((1024#32 : BitVec 32) <<< (comp.toNat % 32)).toNat ≤ 3 * kittenMaxVars cap := by
  have h1 : ¬ (((BitVec.ofNat 64 (kittenMaxVars cap)).setWidth 32) * 3#32).toNat <
      ((1024#32 : BitVec 32) <<< (comp.toNat % 32)).toNat := by
    simpa only [BitVec.toNat_mul, show (3#32 : BitVec 32).toNat = 3 from rfl,
      BitVec.toNat_shiftLeft, show (1024#32 : BitVec 32).toNat = 1024 from rfl,
      Nat.shiftLeft_eq] using h
  have := Nat.le_of_not_lt h1; omega

public theorem cone_mv_clamp_le {cap : Nat} {comp : BitVec 32}
    (h : ¬ kittenMaxVars cap % 2 ^ 64 % 2 ^ 32 < 256 * 2 ^ (comp.toNat % 32) % 2 ^ 32) :
    ((256#32 : BitVec 32) <<< (comp.toNat % 32)).toNat ≤
      ((BitVec.ofNat 64 (kittenMaxVars cap)).setWidth 32).toNat := by
  have h1 : ¬ ((BitVec.ofNat 64 (kittenMaxVars cap)).setWidth 32).toNat <
      ((256#32 : BitVec 32) <<< (comp.toNat % 32)).toNat := by
    simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq] using h
  exact Nat.le_of_not_lt h1

public theorem cone_mv_clamp_ge {comp : BitVec 32} (hc : comp.toNat ≤ 5) :
    256 ≤ ((256#32 : BitVec 32) <<< (comp.toNat % 32)).toNat := by
  rw [BitVec.toNat_shiftLeft, show (256#32 : BitVec 32).toNat = 256 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : comp.toNat < 32)]
  have h1 : 1 ≤ 2 ^ comp.toNat := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ^ comp.toNat ≤ 32 := Nat.pow_le_pow_right (by decide) hc
  rw [Nat.mod_eq_of_lt (by omega)]; omega

public theorem cone_mem_arenaClauseLits_iff {ar : List (BitVec 32)} {cr sz : Nat}
    (hsz : sz = arenaClauseSize ar cr) (hbd : cr + 3 + sz ≤ ar.length) (l : Nat) :
    l ∈ arenaClauseLits ar cr ↔
      ∃ i < sz, (ar[cr + 3 + i]?.getD 0#32).toNat = l := by
  unfold arenaClauseLits; rw [← hsz, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_sz : i < sz := by simp only [List.length_take, List.length_drop] at hi; omega
    have hbi : cr + 3 + i < ar.length := by omega
    refine ⟨i, hi_sz, ?_⟩
    rw [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem hbi, Option.getD_some]
  · rintro ⟨i, hi, rfl⟩
    have hbi : cr + 3 + i < ar.length := by omega
    refine ⟨ar[cr + 3 + i]'hbi, ?_, ?_⟩
    · have hlen_tk : ((ar.drop (cr + 3)).take sz).length = sz := by
        rw [List.length_take, List.length_drop]; omega
      have hg : ((ar.drop (cr + 3)).take sz)[i]'(by rw [hlen_tk]; exact hi) =
          ar[cr + 3 + i]'hbi := by
        rw [List.getElem_take, List.getElem_drop]
      rw [← hg]; exact List.getElem_mem _
    · rw [List.getElem?_eq_getElem hbi, Option.getD_some]

public theorem cone_wvec_facts {h : FullHdr} {F_cur : List (List Nat)} {vs : ArrVals}
    {lit : BitVec 32} (hb : SweepHdrBounds h) (hlen : ArrLensOk h sweepConeArrs vs)
    (hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk) (hlit : lit.toNat < 2 * h.cur_vars.toNat) :
    have _hcv := hb.dense.cur_vars_le; have hdb := hb.dense.max_vars_lt
    have hv0 : 2 * lit.toNat = (BitVec.setWidth 64 lit <<< 1).toNat := by
      have : 2 * lit.toNat < 2 ^ 64 := by unfold dimacsBound at hdb; omega
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : lit.toNat * 2 < 2 ^ 64)]; omega
    have _hv1 : 2 * lit.toNat + 1 = (BitVec.setWidth 64 lit <<< 1 + 1#64).toNat := by
      have _hbd : 2 * lit.toNat + 1 < 2 ^ 64 := by unfold dimacsBound at hdb; omega
      simp [BitVec.toNat_add, ← hv0, Nat.mod_eq_of_lt _hbd]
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
  have hcv := hb.dense.cur_vars_le; have hdb := hb.dense.max_vars_lt
  have hv0 : 2 * lit.toNat = (BitVec.setWidth 64 lit <<< 1).toNat := by
    have hbd : 2 * lit.toNat < 2 ^ 64 := by unfold dimacsBound at hdb; omega
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : lit.toNat * 2 < 2 ^ 64)]; omega
  have hv1 : 2 * lit.toNat + 1 = (BitVec.setWidth 64 lit <<< 1 + 1#64).toNat := by
    have hbd : 2 * lit.toNat + 1 < 2 ^ 64 := by unfold dimacsBound at hdb; omega
    simp [BitVec.toNat_add, ← hv0, Nat.mod_eq_of_lt hbd]
  have hw0 : (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]?.getD 0#32)).toNat =
      (vs.watch_vec[2 * lit.toNat]?.getD 0#32).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  have hw1 : (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]?.getD 0#32)).toNat =
      (vs.watch_vec[2 * lit.toNat + 1]?.getD 0#32).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  have hend : (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]?.getD 0#32) +
      BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]?.getD 0#32)).toNat =
      (vs.watch_vec[2 * lit.toNat]?.getD 0#32).toNat +
      (vs.watch_vec[2 * lit.toNat + 1]?.getD 0#32).toNat := by
    have h0_32 : (vs.watch_vec[2 * lit.toNat]?.getD 0#32).toNat < 2 ^ 32 := BitVec.isLt _
    have h1_32 : (vs.watch_vec[2 * lit.toNat + 1]?.getD 0#32).toNat < 2 ^ 32 := BitVec.isLt _
    rw [BitVec.toNat_add, hw0, hw1, Nat.mod_eq_of_lt (by omega)]
  have hbd_layout := hdw.layout.bounds lit.toNat hlit
  have hwl := hb.dense.wlen_le; have hws : vs.watch_stk.length = h.wcap.toNat :=
    hlen .watch_stk (by decide)
  dsimp only [watchOff, watchSize] at hbd_layout
  refine ⟨hw0, hw1, hend, by omega, by omega, by rw [hws]; omega, hv0, hv1⟩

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
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; rw [List.mem_range] at hj; have := hlts j hj; omega
  simpa [xs] using hle

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
