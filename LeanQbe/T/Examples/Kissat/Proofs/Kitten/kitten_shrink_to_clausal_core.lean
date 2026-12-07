/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_shrink_to_clausal_core
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_watch_clause
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1FlipHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Init
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K3Shrink
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_add_clause
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kitten_shrink_to_clausal_core`
  (`Proofs.Kitten.kitten_shrink_to_clausal_core`)

Proves `Func.wp Γ kitten_shrink_to_clausal_core_body` against `kittenShrinkToClausalCoreSpec`
under canonical `set_option framecalc.check true` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Src.Kitten

/-! ## 1. Compact Memory View & Postcondition Assembly -/

@[expose] public def k3ShrinkRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
    (kittenInterleave ks.wnext ks.wblit)

@[expose, reducible] public def K3ShrinkMem (E : KittenSub) (kPtr : BitVec 64)
    (ks : KittenState) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
        (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                      (k3ShrinkRest E kPtr ks ⋆ R))))))))))

private theorem kittenMem_eq_k3ShrinkMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) :
    (kittenMem E kPtr ks ⋆ R) = K3ShrinkMem E kPtr ks R := by
  unfold kittenMem K3ShrinkMem k3ShrinkRest
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

/-! ## 2. Memory Packing & Postcondition Helpers -/

private theorem k3s_mem_in {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {top_off core_cnt : BitVec 32}
    (hpre : KittenShrinkPre P h scr top_off core_cnt)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks0 := kittenStateOfScratch L scr
    let E := kittenSubOf L ks0.max_v.toNat
    K3ShrinkMem E (L.kPtr h.scratch_buf) ks0
      (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) m := by
  intro L ks0 E
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scratch_cap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hpre.scr_ge
  have hscr_len' : scr.length = L.scrLen := hpre.scr_len.trans hL_scr.symm
  rw [array_scratch_eq_kitten hL hscr_len'] at hm
  rw [k1_flip_post_sep_in] at hm
  rw [show (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R)) =
      (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) from k1f_pull1,
    kittenMem_eq_k3ShrinkMem] at hm
  exact hm

private theorem k3s_post_finish {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i32]}
    {top_off core_cnt : BitVec 32}
    (hpre : KittenShrinkPre P h scr top_off core_cnt)
    (hQ : ∀ (new_nc : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
      KittenShrinkPost P h scr scr' new_nc →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (new_nc, ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks0 := kittenStateOfScratch L scr
    let E := kittenSubOf L ks0.max_v.toNat
    ∀ (new_nc : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → ks'.nassump = 0#32 →
      ks'.nc = new_nc → ks'.nv = ks0.nv → ks'.acap = ks0.acap →
      K3ShrinkMem E (L.kPtr h.scratch_buf) ks'
        (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) m' →
      Q (new_nc, ()) m' := by
  intro L ks0 E new_nc ks' m' hinv' hmv' hnass' hnc' hnv' hacap' hm'
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scratch_cap_lt
  have hE : E.Valid := kittenSubOf_valid hL ks0.max_v.toNat
  have hEcap : E.cap = L := kittenSubOf_cap L ks0.max_v.toNat
  have hsh' : ks'.ShapesOk E := kittenInv_shapes_at hE hinv' hmv'
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hpre.scr_ge
  have hkb_le : L.k6Base ≤ scr.length := by
    rw [hpre.scr_len, ← hL_scr]; unfold KittenLayout.scrLen; omega
  have htk_len : (scr.take L.k6Base).length = L.k6Base := List.length_take_of_le hkb_le
  let scr' := scr.take L.k6Base ++ kittenToSlab ks'
  have hscr'_len : scr'.length = h.scratch_cap.toNat := by
    dsimp only [scr']
    rw [List.length_append, htk_len, kittenToSlab_length hE hsh', hEcap]
    unfold KittenLayout.scrLen at hL_scr; unfold KittenLayout.slabLen; omega
  have hpre_eq : ∀ i < L.k6Base, scr'[i]? = scr[i]? := fun i hi => by
    rw [List.getElem?_append_left (by rw [htk_len]; exact hi), List.getElem?_take_of_lt hi]
  have hof : kittenStateOfScratch L scr' = ks' := by
    unfold kittenStateOfScratch scr'
    have hdrop_eq : (scr.take L.k6Base ++ kittenToSlab ks').drop L.k6Base = kittenToSlab ks' := by
      rw [List.drop_append_of_le_length (by rw [htk_len]; exact Nat.le_refl _)]; simp
    rw [hdrop_eq, ← hEcap]
    exact kittenOfSlab_toSlab hE hsh' hmv'
  rw [← kittenMem_eq_k3ShrinkMem] at hm'
  have hm1 : (kittenMem E (L.kPtr h.scratch_buf) ks' ⋆
      (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R))) m' := by
    rwa [show (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) =
      (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R)) from k1f_pull1]
      at hm'
  rw [k1_flip_post_sep_out] at hm1
  have happ : array (t := i32) h.scratch_buf scr' =
      (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
        kittenMem E (L.kPtr h.scratch_buf) ks') := by
    have happ0 := kitten_append_eq_array_scratch (p := h.scratch_buf) hE
      (by rw [hEcap]; exact htk_len) hsh'
    rw [hEcap] at happ0
    exact happ0.symm
  rw [← happ] at hm1
  have hmv0 : ks0.max_v = E.mv32 := by
    apply BitVec.eq_of_toNat_eq; rw [kittenSub_mv32_toNat hE]
    exact (kittenSubOf_effV hpre.inv.heff).symm
  exact hQ new_nc scr' m'
    ⟨hscr'_len, hpre_eq,
     by change KittenInv L P (kittenStateOfScratch L scr'); rw [hof, ← hEcap]; exact hinv',
     by rw [hof]; exact hnass',
     by rw [hof]; exact hnc',
     by rw [hof]; exact hnv',
     by rw [hof]; exact hacap',
     by rw [hof, hmv', ← hmv0]⟩
    hm1

/-! ## 2b. Pointer Normalization & Loop Phase Helpers -/

private theorem k3s_ptr_lvl (kPtr : BitVec 64) {E : KittenSub} :
    kPtr + BitVec.ofNat 64 32 * 4 = kPtr + BitVec.ofNat 64 (4 * E.oLvl) :=
  k1_ptr_lvl kPtr

private theorem k3s_ptr_cloff (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64
        ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> (1 : Nat)) +
          (E.mc32 <<< (2 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have := kittenSub_mv32_toNat hE; have := kittenSub_mc32_toNat hE
  dsimp only [KittenSub.oClOff, KittenSub.oWLink, KittenSub.oWHead, KittenSub.oVals]
  grind

private theorem k3s_ptr_clsz (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.setWidth 64
        ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> (1 : Nat)) +
          (E.mc32 <<< (2 : Nat))) * 4) +
        BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClSz) := by
  rw [k3s_ptr_cloff kPtr hE]; exact k1_ptr_clsz_step kPtr hE

private theorem k3s_ptr_wtail (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    ((kPtr + BitVec.setWidth 64
        ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> (1 : Nat)) +
          (E.mc32 <<< (2 : Nat))) * 4) +
        BitVec.setWidth 64 E.mc32 * 4) +
        BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWTail) := by
  rw [k3s_ptr_clsz kPtr hE]; exact k1_ptr_wtail_step kPtr hE

private theorem k3s_ptr_units (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    ((kPtr + BitVec.setWidth 64
        ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> (1 : Nat)) +
          (E.mc32 <<< (2 : Nat))) * 4) +
        BitVec.setWidth 64 E.mc32 * 4) +
        BitVec.setWidth 64 E.mc32 * 4 +
        BitVec.setWidth 64 (E.mv32 <<< (1 : Nat)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oUnits) := by
  rw [k3s_ptr_cloff kPtr hE, k1_ptr_clsz_step kPtr hE]
  exact k1_ptr_units_step kPtr hE

private theorem k3s_ptr_arena (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    ((kPtr + BitVec.setWidth 64
        ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> (1 : Nat)) +
          (E.mc32 <<< (2 : Nat))) * 4) +
        BitVec.setWidth 64 E.mc32 * 4) +
        BitVec.setWidth 64 E.mc32 * 4 +
        BitVec.setWidth 64 ((3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) := by
  rw [k3s_ptr_cloff kPtr hE, k1_ptr_clsz_step kPtr hE]
  exact k1_ptr_arena_step kPtr hE

private theorem k3s_pull5 {A0 A1 A2 A3 A4 A5 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R)))))) =
      (A5 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R)))))) := by
  rw [k1f_pull4 (A0 := A1), k1f_pull1]

private theorem k3s_pull6 {A0 A1 A2 A3 A4 A5 A6 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R))))))) =
      (A6 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R))))))) := by
  rw [k3s_pull5 (A0 := A1), k1f_pull1]

private theorem k3s_pull7 {A0 A1 A2 A3 A4 A5 A6 A7 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R)))))))) =
      (A7 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R)))))))) := by
  rw [k3s_pull6 (A0 := A1), k1f_pull1]

private theorem k3s_pull8 {A0 A1 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A8 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R))))))))) := by
  rw [k3s_pull7 (A0 := A1), k1f_pull1]

private theorem k3s_pull9 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ R)))))))))) =
      (A9 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R)))))))))) := by
  rw [k3s_pull8 (A0 := A1), k1f_pull1]

private theorem k3s_sep_mark_in (A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 R : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ R)))))))))) =
      (A6 ⋆ (A9 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A7 ⋆ (A8 ⋆ R)))))))))) := by
  rw [k3s_pull9 (A0 := A0), k3s_pull7 (A0 := A9)]

private theorem k3s_sep_mark_to_lr (A6 A9 A0 A1 A2 A3 A4 A5 A7 A8 R : Mem 64 → Prop) :
    (A6 ⋆ (A9 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A7 ⋆ (A8 ⋆ R)))))))))) =
      (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A7 ⋆ (A0 ⋆ (A5 ⋆ (A6 ⋆ (A8 ⋆ (A9 ⋆ R)))))))))) := by
  rw [k1f_pull3]; congr 1
  rw [k1f_pull3]; congr 1
  rw [k1f_pull3]; congr 1
  rw [k1f_pull3]; congr 1
  rw [k1f_pull4]; congr 1
  rw [k1f_pull2]; congr 1
  rw [k1f_pull2]; congr 1
  congr 1; exact k1f_pull1

private theorem k3s_sep_lr_to_vwh (A1 A2 A3 A4 A7 R : Mem 64 → Prop) :
    (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A7 ⋆ R))))) = (A3 ⋆ (A4 ⋆ (A7 ⋆ (A1 ⋆ (A2 ⋆ R))))) := by
  rw [k1f_pull2]; congr 1
  rw [k1f_pull2]; congr 1
  exact k1f_pull2

private theorem k3s_sep_reset_out (A7 A4 A3 A1 A2 A0 A5 A6 A8 A9 R : Mem 64 → Prop) :
    (A0 ⋆ (A7 ⋆ (A4 ⋆ (A3 ⋆ (A1 ⋆ (A2 ⋆ (A5 ⋆ (A6 ⋆ (A8 ⋆ (A9 ⋆ R)))))))))) =
      (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ R)))))))))) := by
  congr 1
  rw [k1f_pull3]; congr 1
  rw [k1f_pull3]; congr 1
  rw [k1f_pull2]; congr 1
  rw [k1f_pull1]; congr 1
  rw [k1f_pull1]; congr 1
  exact k1f_pull1

private theorem k3s_mark_core_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {n_orig top_off core_cnt : BitVec 32}
    {clSz0 arena : List (BitVec 32)} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont [i32]}
    (hE : E.Valid) (hn_mc : n_orig.toNat ≤ E.maxCl)
    (hcs_len : clSz0.length = E.maxCl) (har_len : arena.length = E.acap)
    (hfit : top_off.toNat + core_cnt.toNat ≤ E.acap)
    (hm : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) clSz0 ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) arena ⋆ (R1 ⋆ R2))) m)
    (hcont : ∀ (clSzM : List (BitVec 32)) (m' : Mem 64),
      clSzM.length = E.maxCl →
      (∀ c < E.maxCl, (clSzM[c]?.getD 0#32 &&& 0x3FFF#32) = (clSz0[c]?.getD 0#32 &&& 0x3FFF#32)) →
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) clSzM ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) arena ⋆ (R1 ⋆ R2))) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun Js =>
          Blocks.cons
            (fun p_1 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p_1.fst, Arg.var core_cnt, ()) }
                fun p_2 =>
                Expr.jnz (Arg.var p_2.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var top_off, Arg.var p_1.fst, ()) }
                    fun p_3 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_3.fst, ()) }
                      fun p_4 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_4.fst, Arg.imm 4, ()) }
                        fun p_5 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                              Arg.var p_5.fst, ()) }
                          fun p_6 =>
                          Expr.load i32 (Arg.var p_6.fst) fun ld =>
                            Expr.group (sig := [[]])
                              (fun _Js_1 =>
                                Blocks.cons
                                  (fun _ =>
                                    Expr.let_
                                      { sig := [i32, i32], code := OpCode.add i32,
                                        args := (Arg.var p_1.fst, Arg.imm 1, ()) }
                                      fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
                                  Blocks.nil)
                              (fun Js_1 =>
                                Expr.let_
                                  { sig := [i32, i32],
                                    code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                                    args := (Arg.var ld, Arg.var n_orig, ()) }
                                  fun p =>
                                  Expr.jnz (Arg.var p.fst)
                                    (Expr.let_
                                      { sig := [i32], code := OpCode.zext 32 64,
                                        args := (Arg.var ld, ()) }
                                      fun p =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var p.fst, Arg.imm 4, ()) }
                                        fun p =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args :=
                                              (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)),
                                                Arg.var p.fst, ()) }
                                          fun p =>
                                          Expr.let_
                                            { sig := [i32], code := OpCode.zext 32 64,
                                              args := (Arg.var ld, ()) }
                                            fun p_7 =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.mul i64,
                                                args := (Arg.var p_7.fst, Arg.imm 4, ()) }
                                              fun p_8 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.add i64,
                                                  args :=
                                                    (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)),
                                                      Arg.var p_8.fst, ()) }
                                                fun p_9 =>
                                                Expr.load i32 (Arg.var p_9.fst) fun ld =>
                                                  Expr.let_
                                                    { sig := [i32, i32], code := OpCode.or i32,
                                                      args := (Arg.var ld, Arg.imm 32768, ()) }
                                                    fun p_10 =>
                                                    Expr.store (t := i32) (Arg.var p_10.fst)
                                                      (Arg.var p.fst)
                                                      (Expr.jump Js_1.fst ()))
                                    (Expr.jump Js_1.fst ())))
                  cont)
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  have hac := kittenSub_acap_bounds hE
  refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32))
    (fun st => (BitVec.ofNat 32 st.1, ())) (fun st => core_cnt.toNat - st.1)
    (fun st m' => st.1 ≤ core_cnt.toNat ∧ st.2.length = E.maxCl ∧
      (∀ c < E.maxCl, (st.2[c]?.getD 0#32 &&& 0x3FFF#32) = (clSz0[c]?.getD 0#32 &&& 0x3FFF#32)) ∧
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) st.2 ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) arena ⋆ (R1 ⋆ R2))) m') ?_ ?_
  · intro J hJ
    exact wp_jump_state (proj := fun st : Nat × List (BitVec 32) => (BitVec.ofNat 32 st.1, ()))
      (0, clSz0) rfl (hJ (0, clSz0) m ⟨Nat.zero_le _, hcs_len, fun _ _ => rfl, hm⟩)
  · rintro J ⟨ci, cs⟩ m' ⟨hci_le, hlen, hmask, hm'⟩ ih
    dsimp only at hci_le hlen hmask hm' ih ⊢
    rw [Blocks.get_here]
    have hci_b : ci < 2 ^ 32 := by have := core_cnt.isLt; omega
    have hbi : (BitVec.ofNat 32 ci).toNat = ci := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hci_b]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hci_lt : ci < core_cnt.toNat := by
            have hc : (BitVec.ofNat 32 ci).toNat < core_cnt.toNat := by assumption
            rwa [hbi] at hc
          have hidx_bv : (top_off + BitVec.ofNat 32 ci).toNat = top_off.toNat + ci := by
            unfold dimacsBound at hac; bv_omega
          have hidx_lt : (top_off + BitVec.ofNat 32 ci).toNat < arena.length := by
            rw [har_len, hidx_bv]; omega
          have hm'_ar := sep_cast hm' (k1f_pull1 (A0 := array (t := i32)
            (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) cs))
          clear hm'
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join0
                (fun m1 => ∃ cs1 : List (BitVec 32), cs1.length = E.maxCl ∧
                  (∀ c < E.maxCl,
                    (cs1[c]?.getD 0#32 &&& 0x3FFF#32) = (clSz0[c]?.getD 0#32 &&& 0x3FFF#32)) ∧
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) cs1 ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) arena ⋆ (R1 ⋆ R2)))
                    m1)
                (fun _J1 m1 ⟨cs1, hlen1, hmask1, hm1⟩ => by
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [show (BitVec.ofNat 32 ci + 1 : BitVec 32) = BitVec.ofNat 32 (ci + 1) from
                        k2i_bv_succ ci (by have := core_cnt.isLt; omega)]
                      exact ih (ci + 1, cs1) _ (by omega)
                        ⟨by omega, hlen1, hmask1, hm1⟩)
                (fun _J1 hJ1 => by
                  have hm'_cs := sep_cast hm'_ar (k1f_pull1 (A0 := array (t := i32)
                    (kPtr + BitVec.ofNat 64 (4 * E.oArena)) arena))
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hmod : (top_off.toNat + ci) % 2 ^ 32 = top_off.toNat + ci :=
                          Nat.mod_eq_of_lt (by unfold dimacsBound at hac; omega)
                        have hlt_mod : (arena[(top_off.toNat + ci) % 2 ^ 32]'(by
                            rw [har_len, hmod]; omega)).toNat < n_orig.toNat := by
                          assumption
                        let dc := arena[(top_off + BitVec.ofNat 32 ci).toNat]'hidx_lt
                        have hlt_n : dc.toNat < n_orig.toNat := by
                          dsimp only [dc]
                          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hci_b]
                          exact hlt_mod
                        have hdc_lt : dc.toNat < E.maxCl := Nat.lt_of_lt_of_le hlt_n hn_mc
                        have hdc_len : dc.toNat < cs.length := by rw [hlen]; exact hdc_lt
                        clear hm'_ar
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine ⟨cs.set dc.toNat (cs[dc.toNat] ||| 32768#32),
                              by simp [hlen], fun c hc => ?_, ?_⟩
                            · by_cases hcd : c = dc.toNat
                              · subst hcd
                                rw [List.getElem?_set_self (by omega), Option.getD_some,
                                  k3_or_core_and_mask, ← hmask dc.toNat hdc_lt,
                                  List.getElem?_eq_getElem hdc_len, Option.getD_some]
                              · rw [List.getElem?_set_ne (Ne.symm hcd)]; exact hmask c hc
                            · clear hm'_cs
                              rename_i _ pk pk_h _ hm_st
                              rw [pk_h] at hm_st
                              exact hm_st
                    · ftactic => exact ⟨cs, hlen, hmask, hm'_cs⟩)
      · ftactic =>
          have hci_eq : ci = core_cnt.toNat := by
            have hc : ¬ (BitVec.ofNat 32 ci).toNat < core_cnt.toNat := by assumption
            rw [hbi] at hc; omega
          exact hcont cs m' hlen hmask hm'

private theorem k3s_reset_lvl_rsn_loop {Γ : Env} {Q : Post [i32]} {X : XPost}
    {ptrA ptrB : BitVec 64} {xsA xsB : List (BitVec 32)} {lim : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Tup Val [i32] → Expr Val Cont [i32]}
    (hlimA : lim.toNat ≤ xsA.length) (hlimB : lim.toNat ≤ xsB.length)
    (hlim_b : lim.toNat < 2 ^ 31)
    (hm : (array (t := i32) ptrA xsA ⋆ (array (t := i32) ptrB xsB ⋆ R)) m)
    (hcont : ∀ (xsA' xsB' : List (BitVec 32)) (m' : Mem 64),
      xsA'.length = xsA.length → xsB'.length = xsB.length →
      (∀ j < lim.toNat, xsA'[j]? = some 0#32) →
      (∀ j, lim.toNat ≤ j → j < xsA.length → xsA'[j]? = xsA[j]?) →
      (∀ j < lim.toNat, xsB'[j]? = some 0xFFFFFFFF#32) →
      (∀ j, lim.toNat ≤ j → j < xsB.length → xsB'[j]? = xsB[j]?) →
      (array (t := i32) ptrA xsA' ⋆ (array (t := i32) ptrB xsB' ⋆ R)) m' →
      wp Γ Q X (cont (lim, ())) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p.fst, Arg.var lim, ()) }
                fun c =>
                Expr.jnz (Arg.var c.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                    fun e =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var e.fst, Arg.imm 4, ()) }
                      fun o =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var ptrA, Arg.var o.fst, ()) }
                        fun a =>
                        Expr.store (t := i32) (Arg.imm 0) (Arg.var a.fst)
                          (Expr.let_
                            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                            fun e2 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var e2.fst, Arg.imm 4, ()) }
                              fun o2 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var ptrB, Arg.var o2.fst, ()) }
                                fun b =>
                                Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var b.fst)
                                  (Expr.let_
                                    { sig := [i32, i32], code := OpCode.add i32,
                                      args := (Arg.var p.fst, Arg.imm 1, ()) }
                                    fun n =>
                                    Expr.jump Js.fst (Arg.var n.fst, ()))))
                  (cont p))
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32) × List (BitVec 32))
    (fun st => (BitVec.ofNat 32 st.1, ())) (fun st => lim.toNat - st.1)
    (fun st m' => st.1 ≤ lim.toNat ∧ st.2.1.length = xsA.length ∧ st.2.2.length = xsB.length ∧
      (∀ j < st.1, st.2.1[j]? = some 0#32) ∧
      (∀ j, st.1 ≤ j → j < xsA.length → st.2.1[j]? = xsA[j]?) ∧
      (∀ j < st.1, st.2.2[j]? = some 0xFFFFFFFF#32) ∧
      (∀ j, st.1 ≤ j → j < xsB.length → st.2.2[j]? = xsB[j]?) ∧
      (array (t := i32) ptrA st.2.1 ⋆ (array (t := i32) ptrB st.2.2 ⋆ R)) m') ?_ ?_
  · intro J hJ
    exact wp_jump_state
      (proj := fun st : Nat × List (BitVec 32) × List (BitVec 32) => (BitVec.ofNat 32 st.1, ()))
      (0, xsA, xsB) rfl
      (hJ (0, xsA, xsB) m ⟨Nat.zero_le _, rfl, rfl,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, hm⟩)
  · rintro J ⟨i, a, b⟩ m' ⟨hi_le, hlenA, hlenB, hprefA, htailA, hprefB, htailB, hm'⟩ ih
    dsimp only at hi_le hlenA hlenB hprefA htailA hprefB htailB hm' ih ⊢
    rw [Blocks.get_here]
    have hbi : (BitVec.ofNat 32 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i < lim.toNat := by
            have hc : (BitVec.ofNat 32 i).toNat < lim.toNat := by assumption
            rwa [hbi] at hc
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i _ pa pa_h _ _ _ pb pb_h _ hm2
              rw [pb_h, pa_h, hbi] at hm2
              rw [show (BitVec.ofNat 32 i + 1 : BitVec 32) = BitVec.ofNat 32 (i + 1) from
                k2i_bv_succ i (by omega)]
              exact ih (i + 1, a.set i 0#32, b.set i 0xFFFFFFFF#32) _ (by omega)
                ⟨by omega, by rw [List.length_set, hlenA], by rw [List.length_set, hlenB],
                  k2i_arr_step a hlenA i (by omega) 0#32 hprefA,
                  fun j hj1 hj2 => by
                    rw [List.getElem?_set_ne (by omega)]; exact htailA j (by omega) hj2,
                  k2i_arr_step b hlenB i (by omega) 0xFFFFFFFF#32 hprefB,
                  fun j hj1 hj2 => by
                    rw [List.getElem?_set_ne (by omega)]; exact htailB j (by omega) hj2,
                  hm2⟩
      · ftactic =>
          have hi_eq : i = lim.toNat := by
            have hc : ¬ (BitVec.ofNat 32 i).toNat < lim.toNat := by assumption
            rw [hbi] at hc; omega
          subst hi_eq
          rw [show BitVec.ofNat 32 lim.toNat = lim from BitVec.eq_of_toNat_eq (by simp)]
          exact hcont a b m' hlenA hlenB hprefA htailA hprefB htailB hm'

private theorem k3s_fill_i8_zero_loop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr : BitVec 64} {xs : List (BitVec 8)} {lim : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Tup Val [i32] → Expr Val Cont rs}
    (hlim : lim.toNat ≤ xs.length) (hlim_b : lim.toNat < 2 ^ 31)
    (hm : (array (t := i8) ptr xs ⋆ R) m)
    (hcont : ∀ (xs' : List (BitVec 8)) (m' : Mem 64),
      xs'.length = xs.length →
      (∀ j < lim.toNat, xs'[j]? = some 0#8) →
      (∀ j, lim.toNat ≤ j → j < xs.length → xs'[j]? = xs[j]?) →
      (array (t := i8) ptr xs' ⋆ R) m' →
      wp Γ Q X (cont (lim, ())) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p.fst, Arg.var lim, ()) }
                fun c =>
                Expr.jnz (Arg.var c.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                    fun e =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var ptr, Arg.var e.fst, ()) }
                      fun a =>
                      Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                        fun v =>
                        Expr.store (t := i8) (Arg.var v.fst) (Arg.var a.fst)
                          (Expr.let_
                            { sig := [i32, i32], code := OpCode.add i32,
                              args := (Arg.var p.fst, Arg.imm 1, ()) }
                            fun n =>
                            Expr.jump Js.fst (Arg.var n.fst, ())))
                  (cont p))
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 8))
    (fun st => (BitVec.ofNat 32 st.1, ())) (fun st => lim.toNat - st.1)
    (fun st m' => st.1 ≤ lim.toNat ∧ st.2.length = xs.length ∧
      (∀ j < st.1, st.2[j]? = some 0#8) ∧
      (∀ j, st.1 ≤ j → j < xs.length → st.2[j]? = xs[j]?) ∧
      (array (t := i8) ptr st.2 ⋆ R) m') ?_ ?_
  · intro J hJ
    exact wp_jump_state (proj := fun st : Nat × List (BitVec 8) => (BitVec.ofNat 32 st.1, ()))
      (0, xs) rfl (hJ (0, xs) m ⟨Nat.zero_le _, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ _ => rfl, hm⟩)
  · rintro J ⟨i, arr⟩ m' ⟨hi_le, hlen, hpref, htail, hm'⟩ ih
    dsimp only at hi_le hlen hpref htail hm' ih ⊢
    rw [Blocks.get_here]
    have hbi : (BitVec.ofNat 32 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i < lim.toNat := by
            have hc : (BitVec.ofNat 32 i).toNat < lim.toNat := by assumption
            rwa [hbi] at hc
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i _ pa pa_h _ hm1
              rw [pa_h, hbi] at hm1
              rw [show (BitVec.ofNat 32 i + 1 : BitVec 32) = BitVec.ofNat 32 (i + 1) from
                k2i_bv_succ i (by omega)]
              exact ih (i + 1, arr.set i 0#8) _ (by omega)
                ⟨by omega, by rw [List.length_set, hlen],
                  k2i_arr_step arr hlen i (by omega) 0#8 hpref,
                  fun j hj1 hj2 => by
                    rw [List.getElem?_set_ne (by omega)]; exact htail j (by omega) hj2,
                  hm1⟩
      · ftactic =>
          have hi_eq : i = lim.toNat := by
            have hc : ¬ (BitVec.ofNat 32 i).toNat < lim.toNat := by assumption
            rw [hbi] at hc; omega
          subst hi_eq
          rw [show BitVec.ofNat 32 lim.toNat = lim from BitVec.eq_of_toNat_eq (by simp)]
          exact hcont arr m' hlen hpref htail hm'

private theorem k3s_fill_i32_ff_loop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr : BitVec 64} {xs : List (BitVec 32)} {lim : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Tup Val [i32] → Expr Val Cont rs}
    (hlim : lim.toNat ≤ xs.length) (hlim_b : lim.toNat < 2 ^ 31)
    (hm : (array (t := i32) ptr xs ⋆ R) m)
    (hcont : ∀ (xs' : List (BitVec 32)) (m' : Mem 64),
      xs'.length = xs.length →
      (∀ j < lim.toNat, xs'[j]? = some 4294967295#32) →
      (∀ j, lim.toNat ≤ j → j < xs.length → xs'[j]? = xs[j]?) →
      (array (t := i32) ptr xs' ⋆ R) m' →
      wp Γ Q X (cont (lim, ())) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p.fst, Arg.var lim, ()) }
                fun c =>
                Expr.jnz (Arg.var c.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                    fun e =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var e.fst, Arg.imm 4, ()) }
                      fun o =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var ptr, Arg.var o.fst, ()) }
                        fun a =>
                        Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var a.fst)
                          (Expr.let_
                            { sig := [i32, i32], code := OpCode.add i32,
                              args := (Arg.var p.fst, Arg.imm 1, ()) }
                            fun n =>
                            Expr.jump Js.fst (Arg.var n.fst, ())))
                  (cont p))
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32))
    (fun st => (BitVec.ofNat 32 st.1, ())) (fun st => lim.toNat - st.1)
    (fun st m' => st.1 ≤ lim.toNat ∧ st.2.length = xs.length ∧
      (∀ j < st.1, st.2[j]? = some 4294967295#32) ∧
      (∀ j, st.1 ≤ j → j < xs.length → st.2[j]? = xs[j]?) ∧
      (array (t := i32) ptr st.2 ⋆ R) m') ?_ ?_
  · intro J hJ
    exact wp_jump_state (proj := fun st : Nat × List (BitVec 32) => (BitVec.ofNat 32 st.1, ()))
      (0, xs) rfl (hJ (0, xs) m ⟨Nat.zero_le _, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ _ => rfl, hm⟩)
  · rintro J ⟨i, arr⟩ m' ⟨hi_le, hlen, hpref, htail, hm'⟩ ih
    dsimp only at hi_le hlen hpref htail hm' ih ⊢
    rw [Blocks.get_here]
    have hbi : (BitVec.ofNat 32 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i < lim.toNat := by
            have hc : (BitVec.ofNat 32 i).toNat < lim.toNat := by assumption
            rwa [hbi] at hc
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i _ pa pa_h _ hm1
              rw [pa_h, hbi] at hm1
              rw [show (BitVec.ofNat 32 i + 1 : BitVec 32) = BitVec.ofNat 32 (i + 1) from
                k2i_bv_succ i (by omega)]
              exact ih (i + 1, arr.set i 4294967295#32) _ (by omega)
                ⟨by omega, by rw [List.length_set, hlen],
                  k2i_arr_step arr hlen i (by omega) 4294967295#32 hpref,
                  fun j hj1 hj2 => by
                    rw [List.getElem?_set_ne (by omega)]; exact htail j (by omega) hj2,
                  hm1⟩
      · ftactic =>
          have hi_eq : i = lim.toNat := by
            have hc : ¬ (BitVec.ofNat 32 i).toNat < lim.toNat := by assumption
            rw [hbi] at hc; omega
          subst hi_eq
          rw [show BitVec.ofNat 32 lim.toNat = lim from BitVec.eq_of_toNat_eq (by simp)]
          exact hcont arr m' hlen hpref htail hm'

/-! ## 2c. Header Reset Equality & Compaction Copy Loop -/

private theorem k3s_hdr8_eq (ks : KittenState) :
    (((((kittenHdrWords ks).set 2 0#32).set 3 0#32).set 4 0#32).set 5 ks.nv)[8]'(by
      simp [kittenHdrWords]) = ks.qlast := by
  rfl

private theorem k3s_hdr_reset_eq (ks : KittenState) (clSzM lvl' rsn' : List (BitVec 32))
    (vals' : List (BitVec 8)) (wh' wt' : List (BitVec 32))
    (hlen_ht : ks.hdrTail.length = 7) :
    let hdr0 := kittenHdrWords ks
    let hdr1 := ((((((((((((hdr0.set 2 0#32).set 3 0#32).set 4 0#32).set 5 ks.nv).set 9
      ks.qlast).set 6 0#32).set 26
      4294967295#32).set 18 0#32).set 16 0#32).set 17 0#32).set 29 0#32).set 1 0#32).set 13 0#32
    let st0 : KittenState :=
      { ks with
        clSz := clSzM, lvlArr := lvl', rsn := rsn', vals := vals', whead := wh', wtail := wt',
        lvl := 0#32, prop := 0#32, trl_end := 0#32, unass := ks.nv, qsearch := ks.qlast,
        incons := 0#32, status := 0#32, nkl := 0#32, nana := 0#32, nc := 0#32, alen := 0#32,
        hdrTail := (ks.hdrTail.set 1 4294967295#32).set 4 0#32 }
    hdr1 = kittenHdrWords st0 := by
  intro hdr0 hdr1 st0
  rcases ks with ⟨nv, nc, lvl, prop, te, un, inc, qf, ql, qs, qst, tk, tl, al, ac, na, nkl,
    nana, st, ph, op, mv, mo, mc, neq, ht, la, rs, qp, qn, qsa, tr, fl, an, kl, as, vl, wh,
    wn, wb, co, cs, wt, un_, ar⟩
  rcases ht with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [hdr0, hdr1, st0, kittenHdrWords]

private theorem k3s_compact_copy_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {arenaPtr : BitVec 64} {dst src sz : BitVec 32} {ar arSrc : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont [i32]}
    (hlt : dst.toNat < src.toNat) (har_ub : ar.length < 2 ^ 32)
    (hsrc_fit : src.toNat + sz.toNat ≤ ar.length) (hsz_b : sz.toNat < 2 ^ 31)
    (hagree : ∀ j, src.toNat ≤ j → j < src.toNat + sz.toNat → ar[j]? = arSrc[j]?)
    (hm : (array (t := i32) arenaPtr ar ⋆ R) m)
    (hcont : ∀ (ar' : List (BitVec 32)) (m' : Mem 64),
      ar'.length = ar.length →
      (∀ j < dst.toNat, ar'[j]? = ar[j]?) →
      (∀ j < sz.toNat, ar'[dst.toNat + j]? = arSrc[src.toNat + j]?) →
      (∀ j, dst.toNat + sz.toNat ≤ j → j < ar.length → ar'[j]? = ar[j]?) →
      (array (t := i32) arenaPtr ar' ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p.fst, Arg.var sz, ()) }
                fun c =>
                Expr.jnz (Arg.var c.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var dst, Arg.var p.fst, ()) }
                    fun d1 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var d1.fst, ()) }
                      fun d2 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var d2.fst, Arg.imm 4, ()) }
                        fun d3 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var arenaPtr, Arg.var d3.fst, ()) }
                          fun da =>
                          Expr.let_
                            { sig := [i32, i32], code := OpCode.add i32,
                              args := (Arg.var src, Arg.var p.fst, ()) }
                            fun s1 =>
                            Expr.let_
                              { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var s1.fst, ()) }
                              fun s2 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var s2.fst, Arg.imm 4, ()) }
                                fun s3 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var arenaPtr, Arg.var s3.fst, ()) }
                                  fun sa =>
                                  Expr.load i32 (Arg.var sa.fst) fun ld =>
                                    Expr.store (t := i32) (Arg.var ld) (Arg.var da.fst)
                                      (Expr.let_
                                        { sig := [i32, i32], code := OpCode.add i32,
                                          args := (Arg.var p.fst, Arg.imm 1, ()) }
                                        fun n => Expr.jump Js.fst (Arg.var n.fst, ())))
                  cont)
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32))
    (fun st => (BitVec.ofNat 32 st.1, ())) (fun st => sz.toNat - st.1)
    (fun st m' => st.1 ≤ sz.toNat ∧ st.2.length = ar.length ∧
      (∀ j < dst.toNat, st.2[j]? = ar[j]?) ∧
      (∀ j < st.1, st.2[dst.toNat + j]? = arSrc[src.toNat + j]?) ∧
      (∀ j, dst.toNat + st.1 ≤ j → j < ar.length → st.2[j]? = ar[j]?) ∧
      (array (t := i32) arenaPtr st.2 ⋆ R) m') ?_ ?_
  · intro J hJ
    exact wp_jump_state (proj := fun st : Nat × List (BitVec 32) => (BitVec.ofNat 32 st.1, ()))
      (0, ar) rfl (hJ (0, ar) m ⟨Nat.zero_le _, rfl, fun _ _ => rfl,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, hm⟩)
  · rintro J ⟨k, arCur⟩ m' ⟨hk_le, hlen, hlow, hmid, hhigh, hm'⟩ ih
    dsimp only at hk_le hlen hlow hmid hhigh hm' ih ⊢
    rw [Blocks.get_here]
    have hbk : (BitVec.ofNat 32 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k < sz.toNat := by
            have hc : (BitVec.ofNat 32 k).toNat < sz.toNat := by assumption
            rwa [hbk] at hc
          have hdst_bv : (dst + BitVec.ofNat 32 k).toNat = dst.toNat + k := by
            rw [BitVec.toNat_add, hbk, Nat.mod_eq_of_lt (by omega)]
          have hsrc_bv : (src + BitVec.ofNat 32 k).toNat = src.toNat + k := by
            rw [BitVec.toNat_add, hbk, Nat.mod_eq_of_lt (by omega)]
          have hdst_lt : (dst + BitVec.ofNat 32 k).toNat < arCur.length := by
            rw [hlen, hdst_bv]; omega
          have hsrc_lt : (src + BitVec.ofNat 32 k).toNat < arCur.length := by
            rw [hlen, hsrc_bv]; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i _ pa pa_h _ hm1
              have hsrc_get : arCur[(src + BitVec.ofNat 32 k).toNat]'hsrc_lt =
                  arCur[src.toNat + k]'(by rw [hlen]; omega) := by simp only [hsrc_bv]
              rw [pa_h, hdst_bv, hsrc_get] at hm1
              rw [show (BitVec.ofNat 32 k + 1 : BitVec 32) = BitVec.ofNat 32 (k + 1) from
                k2i_bv_succ k (by omega)]
              have hs_eq : some (arCur[src.toNat + k]'(by rw [hlen]; omega)) =
                  arSrc[src.toNat + k]? := by
                rw [← List.getElem?_eq_getElem (by rw [hlen]; omega),
                  hhigh (src.toNat + k) (by omega) (by omega)]
                exact hagree (src.toNat + k) (by omega) (by omega)
              refine ih (k + 1,
                arCur.set (dst.toNat + k) (arCur[src.toNat + k]'(by rw [hlen]; omega)))
                _ (by omega)
                ⟨by omega, by simp [hlen],
                  fun j hj => by rw [List.getElem?_set_ne (by omega)]; exact hlow j hj,
                  fun j hj => by
                    by_cases hjk : j = k
                    · subst hjk
                      rw [List.getElem?_set_self (by rw [hlen]; omega)]
                      exact hs_eq
                    · rw [List.getElem?_set_ne (by omega)]; exact hmid j (by omega),
                  fun j hj1 hj2 => by
                    rw [List.getElem?_set_ne (by omega)]; exact hhigh j (by omega) hj2,
                  hm1⟩
      · ftactic =>
          have hk_eq : k = sz.toNat := by
            have hc : ¬ (BitVec.ofNat 32 k).toNat < sz.toNat := by assumption
            rw [hbk] at hc; omega
          subst hk_eq
          exact hcont arCur m' hlen hlow hmid hhigh hm'

private theorem k3s_sep_arena_out (A9 A0 A1 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop) :
    (A9 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R)))))))))) =
      (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ R)))))))))) :=
  (k3s_pull9 (A0 := A0)).symm

private theorem k3s_curOff_step {P : (Nat → Bool) → Prop} {ks0 : KittenState} {E : KittenSub}
    (hcl : KittenClausesOk E P ks0) {cid : Nat} (hcid : cid < ks0.nc.toNat) :
    kittenClauseOff ks0 cid + kittenClauseSize ks0 cid ≤
      if cid + 1 < ks0.nc.toNat then kittenClauseOff ks0 (cid + 1) else ks0.alen.toNat := by
  split
  · rename_i hlt; exact hcl.cl_mono cid (cid + 1) (by omega) hlt
  · exact (hcl.cl_wf cid hcid).1

private theorem k3s_hdr_reset_post {P : (Nat → Bool) → Prop} {E : KittenSub}
    {ks0 : KittenState} {clSzM lvl' rsn' : List (BitVec 32)}
    {vals' : List (BitVec 8)} {wh' wt' : List (BitVec 32)}
    (hE : E.Valid) (hsh : ks0.ShapesOk E) (hcl : KittenClausesOk E P ks0) (hmv : ks0.max_v = E.mv32)
    (hnass : ks0.nassump = 0#32)
    (hcsM_len : clSzM.length = E.maxCl) (hll : lvl'.length = ks0.lvlArr.length)
    (hrl : rsn'.length = ks0.rsn.length) (hvl : vals'.length = ks0.vals.length)
    (hwl : wh'.length = ks0.whead.length) (hwtl : wt'.length = ks0.wtail.length)
    (hl_p : ∀ j < ks0.nv.toNat, lvl'[j]? = some 0#32)
    (hr_p : ∀ j < ks0.nv.toNat, rsn'[j]? = some 0xFFFFFFFF#32)
    (hvp : ∀ j < 2 * ks0.nv.toNat, vals'[j]? = some 0#8)
    (hwhp : ∀ j < 2 * ks0.nv.toNat, wh'[j]? = some 0xFFFFFFFF#32)
    (hwtp : ∀ j < 2 * ks0.nv.toNat, wt'[j]? = some 0xFFFFFFFF#32) :
    let st0 : KittenState :=
      { ks0 with
        clSz := clSzM, lvlArr := lvl', rsn := rsn', vals := vals',
        whead := wh', wtail := wt', lvl := 0#32, prop := 0#32,
        trl_end := 0#32, unass := ks0.nv, qsearch := ks0.qlast,
        incons := 0#32, status := 0#32, nkl := 0#32, nana := 0#32,
        nc := 0#32, alen := 0#32,
        hdrTail := (ks0.hdrTail.set 1 4294967295#32).set 4 0#32 }
    (∀ P', KittenInv E.cap P' st0) ∧ KittenTrailSynced st0 := by
  intro st0
  have hst0_sh : st0.ShapesOk E :=
    { hsh with
      hdrTail_len := by simp [st0, hsh.hdrTail_len]
      lvlArr_len := hll.trans hsh.lvlArr_len
      rsn_len := hrl.trans hsh.rsn_len
      vals_len := hvl.trans hsh.vals_len
      whead_len := hwl.trans hsh.whead_len
      wtail_len := hwtl.trans hsh.wtail_len
      clSz_len := hcsM_len }
  exact kittenShrinkReset_inv hE hst0_sh hcl.nv_le
    rfl rfl rfl rfl rfl rfl hcl.acap_eq hmv hcl.max_orig_eq
    hcl.max_cl_eq rfl rfl hnass rfl rfl
    (by dsimp only [st0]
        rw [List.getElem?_set_ne (by decide),
          List.getElem?_set_self (by rw [hsh.hdrTail_len]; decide)]
        decide)
    (by dsimp only [st0]
        rw [List.getElem?_set_self (by rw [List.length_set, hsh.hdrTail_len]; decide)]
        decide)
    (fun v hv => ⟨hl_p v hv, hr_p v hv, hcl.flags_clean v hv⟩)
    (fun l hl => ⟨hvp l hl, hwhp l hl, hwtp l hl⟩)

@[reducible] private def k3sCompactTailExpr (E : KittenSub) (kPtr : BitVec 64)
    (new_nc dst nu mv sz : Val i32) (Jmid : Cont [i32, i32, i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var new_nc, ()) } fun p91 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p91.fst, Arg.imm 4, ()) }
    fun p92 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)), Arg.var p92.fst, ()) } fun p93 =>
  Expr.store (t := i32) (Arg.var dst) (Arg.var p93.fst) (
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var new_nc, ()) } fun p94 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p94.fst, Arg.imm 4, ()) }
    fun p95 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p95.fst, ()) } fun p96 =>
  Expr.store (t := i32) (Arg.var sz) (Arg.var p96.fst) (
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 13, ()) } fun p97 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p97.fst, Arg.imm 4, ()) }
    fun p98 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var kPtr, Arg.var p98.fst, ()) } fun p99 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.add i32,
      args := (Arg.var dst, Arg.var sz, ()) } fun p100 =>
  Expr.store (t := i32) (Arg.var p100.fst) (Arg.var p99.fst) (
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 1, ()) } fun p101 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p101.fst, Arg.imm 4, ()) }
    fun p102 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var kPtr, Arg.var p102.fst, ()) } fun p103 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.add i32,
      args := (Arg.var new_nc, Arg.imm 1, ()) } fun p104 =>
  Expr.store (t := i32) (Arg.var p104.fst) (Arg.var p103.fst) (
  Expr.group (sig := [[i32]])
    (fun _Js =>
      Blocks.cons
        (fun p105 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.add i32,
              args := (Arg.var new_nc, Arg.imm 1, ()) } fun p106 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.add i32,
              args := (Arg.var dst, Arg.var sz, ()) } fun p107 =>
          Expr.jump Jmid (Arg.var p106.fst, Arg.var p107.fst, Arg.var p105.fst, ()))
        Blocks.nil)
    (fun Js =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
          args := (Arg.var sz, Arg.imm 1, ()) } fun p105 =>
      Expr.jnz (Arg.var p105.fst)
        (Expr.group (sig := [[i32]])
          (fun _Js2 =>
            Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
          (fun Js2 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                args := (Arg.var nu, Arg.var mv, ()) } fun p106 =>
            Expr.jnz (Arg.var p106.fst)
              (Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nu, ()) } fun p107 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p107.fst, Arg.imm 4, ()) } fun p108 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oUnits)),
                    Arg.var p108.fst, ()) } fun p109 =>
              Expr.store (t := i32) (Arg.var new_nc) (Arg.var p109.fst) (
              Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var nu, Arg.imm 1, ()) } fun p =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) }
                fun p110 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p110.fst, Arg.imm 4, ()) } fun p111 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var kPtr, Arg.var p111.fst, ()) } fun p112 =>
              Expr.store (t := i32) (Arg.var p.fst) (Arg.var p112.fst) (
              Expr.jump Js2.fst (Arg.var p.fst, ()))))
              (Expr.jump Js2.fst (Arg.var nu, ()))))
        (Expr.group (sig := [[]])
          (fun _Js2 =>
            Blocks.cons (fun _ => Expr.jump Js.fst (Arg.var nu, ())) Blocks.nil)
          (fun Js2 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool rfl,
                args := (Arg.var sz, Arg.imm 2, ()) } fun p106 =>
            Expr.jnz (Arg.var p106.fst)
              (Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var dst, ()) } fun p107 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p107.fst, Arg.imm 4, ()) } fun p108 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                    Arg.var p108.fst, ()) } fun p109 =>
              Expr.load i32 (Arg.var p109.fst) fun ld0 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var dst, Arg.imm 1, ()) } fun p110 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var p110.fst, ()) } fun p111 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p111.fst, Arg.imm 4, ()) } fun p112 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                    Arg.var p112.fst, ()) } fun p113 =>
              Expr.load i32 (Arg.var p113.fst) fun ld1 =>
              Expr.call (as := [i64, i32, i32, i32]) (bs := []) "kitten_watch_clause"
                (Arg.var kPtr, Arg.var new_nc, Arg.var ld0, Arg.var ld1, ()) fun _ =>
              Expr.jump Js2.fst ())
              (Expr.jump Js2.fst ()))))))))

private theorem k3s_hdr_set_alen_nc (ks : KittenState) (al' nc' : BitVec 32)
    {pk1 pk2 : List (BitVec 32)}
    (h1 : pk1 = (kittenHdrWords ks).set 13 al')
    (h2 : pk2 = pk1.set 1 nc') :
    pk2 = kittenHdrWords { ks with alen := al', nc := nc' } := by
  subst h2 h1; rfl

private theorem k3s_hdr_set_nunits (ks : KittenState) (nu' : BitVec 32)
    (hlen : ks.hdrTail.length = 7) {pk : List (BitVec 32)}
    (h1 : pk = (kittenHdrWords ks).set 29 nu') :
    pk = kittenHdrWords { ks with hdrTail := ks.hdrTail.set 4 nu' } := by
  subst h1
  rcases ks with ⟨nv, nc, lvl, prop, te, un, inc, qf, ql, qs, qst, tk, tl, al, ac, na, nkl,
    nana, st, ph, op, mv, mo, mc, neq, ht, la, rs, qp, qn, qsa, tr, fl, an, kl, as, vl, wh,
    wn, wb, co, cs, wt, un_, ar⟩
  rcases ht with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [kittenHdrWords]

private theorem k3s_compact_kept_tail_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    {P : (Nat → Bool) → Prop} {E : KittenSub} {kPtr : BitVec 64}
    {st : KittenState} {ar' lits : List (BitVec 32)} {sz : BitVec 32}
    {Rtail : Mem 64 → Prop} {m : Mem 64} {Jmid : Cont [i32, i32, i32]}
    (hE : E.Valid) (hst_inv : KittenInv E.cap P st) (hst_sync : KittenTrailSynced st)
    (hmv : st.max_v = E.mv32) (hnv : st.nv = st.nv)
    (hna : st.nassump = 0#32) (hnc_lt : st.nc.toNat < E.maxCl)
    (hsz_max : sz.toNat ≤ 16383) (hfit : st.alen.toNat + sz.toNat ≤ E.acap)
    (hlen_lits : lits.length = sz.toNat) (har_len : ar'.length = E.acap)
    (har_old : ∀ j < st.alen.toNat, ar'[j]? = st.arena[j]?)
    (har_new : ∀ j < sz.toNat, ar'[st.alen.toNat + j]? = lits[j]?)
    (hsz0_ar : sz = 0#32 → ar' = st.arena)
    (hlits : ∀ j < sz.toNat, (lits[j]?.getD 0#32).toNat < 2 * st.nv.toNat)
    (hent : kittenSemEntails P (lits.map BitVec.toNat))
    (hm : K3ShrinkMem E kPtr { st with arena := ar' } Rtail m)
    (hJmid : ∀ (stF : KittenState) (mF : Mem 64),
      (KittenInv E.cap P stF ∧ KittenTrailSynced stF ∧
       stF.nc = st.nc + 1#32 ∧ stF.alen = st.alen + sz ∧
       stF.max_v = E.mv32 ∧ stF.nv = st.nv ∧ stF.nassump = 0#32 ∧ stF.acap = st.acap ∧
       (∀ c, st.nc.toNat < c → c < E.maxCl →
         stF.clOff[c]? = st.clOff[c]? ∧ stF.clSz[c]? = st.clSz[c]?) ∧
       stF.arena = ar' ∧ K3ShrinkMem E kPtr stF Rtail mF) →
      Jmid (st.nc + 1#32, st.alen + sz, stF.hdrTail[4]?.getD 0#32, ()) mF) :
    wp Γ Q X
      (k3sCompactTailExpr E kPtr st.nc st.alen (st.hdrTail[4]?.getD 0#32) E.mv32 sz Jmid) m := by
  have hsh := kittenInv_shapes_at hE hst_inv hmv
  have hcl := kittenInv_clauses_at hE hst_inv hmv
  have hac := kittenSub_acap_bounds hE
  have heff := kittenSub_effV_bounds hE
  have hmv_nat := kittenSub_mv32_toNat hE
  have hmc_nat := kittenSub_mc32_toNat hE
  have hkh : (kittenHdrWords { st with arena := ar' }).length = 32 :=
    kittenHdrWords_length hsh.hdrTail_len
  have hco_lt : st.nc.toNat < st.clOff.length := by rw [hsh.clOff_len]; exact hnc_lt
  have hcs_lt : st.nc.toNat < st.clSz.length := by rw [hsh.clSz_len]; exact hnc_lt
  dsimp only [k3sCompactTailExpr, K3ShrinkMem] at hm ⊢
  generalize hhdr_eq : kittenHdrWords { st with arena := ar' } = hdr0 at hm hkh
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ pco pco_h _ _ _ pcs pcs_h _ _ _ ph0 ph0_h _ _ _ ph1 ph1_h _ hmM
      let stM : KittenState :=
        { st with
          arena := ar', alen := st.alen + sz,
          clOff := st.clOff.set st.nc.toNat st.alen,
          clSz := st.clSz.set st.nc.toNat sz, nc := st.nc + 1#32 }
      have hhdrM_eq : ph1 = kittenHdrWords stM := by
        rw [ph1_h, ph0_h, ← hhdr_eq]
        exact k3s_hdr_set_alen_nc { st with arena := ar' } (st.alen + sz) (st.nc + 1#32) rfl rfl
      rw [pco_h, pcs_h, hhdrM_eq] at hmM
      have hstM_sh : stM.ShapesOk E :=
        { hsh with
          clOff_len := by simp [stM, hsh.clOff_len]
          clSz_len := by simp [stM, hsh.clSz_len]
          arena_len := har_len }
      have hstM_kh : (kittenHdrWords stM).length = 32 :=
        kittenHdrWords_length hstM_sh.hdrTail_len
      clear hm
      refine wp_join_state (ts := [i32]) (α := KittenState)
        (fun s => (s.hdrTail[4]?.getD 0#32, ()))
        (fun s ms => KittenInv E.cap P s ∧ KittenTrailSynced s ∧
          s.nc = st.nc + 1#32 ∧ s.alen = st.alen + sz ∧
          s.max_v = E.mv32 ∧ s.nv = st.nv ∧ s.nassump = 0#32 ∧ s.acap = st.acap ∧
          (∀ c, st.nc.toNat < c → c < E.maxCl →
            s.clOff[c]? = st.clOff[c]? ∧ s.clSz[c]? = st.clSz[c]?) ∧
          s.arena = ar' ∧ K3ShrinkMem E kPtr s Rtail ms) ?_ ?_
      · intro _Js s ms ⟨hi, hsy, hnc, hal, hmv', hnv', hna', hac', hrem, har', hms⟩
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ⟨hi, hsy, hnc, hal, hmv', hnv', hna', hac', hrem, har', hms⟩
      · intro Js_k hJs_k
        rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
        simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
        refine ⟨fun hsz1 => ?_, fun hsz_ne1 => ?_⟩
        · have hsz1 : sz = 1#32 := beq_iff_eq.mp hsz1
          refine wp_join_state (ts := [i32]) (α := KittenState)
                (fun s => (s.hdrTail[4]?.getD 0#32, ()))
                (fun s ms => KittenInv E.cap P s ∧ KittenTrailSynced s ∧
                  s.nc = st.nc + 1#32 ∧ s.alen = st.alen + sz ∧
                  s.max_v = E.mv32 ∧ s.nv = st.nv ∧ s.nassump = 0#32 ∧ s.acap = st.acap ∧
                  (∀ c, st.nc.toNat < c → c < E.maxCl →
                    s.clOff[c]? = st.clOff[c]? ∧ s.clSz[c]? = st.clSz[c]?) ∧
                  s.arena = ar' ∧ K3ShrinkMem E kPtr s Rtail ms) ?_ ?_
          · intro _J1 s ms ⟨hi, hsy, hnc, hal, hmv', hnv', hna', hac', hrem, har', hms⟩
            rw [Blocks.get_here]; dsimp only
            exact hJs_k s ms ⟨hi, hsy, hnc, hal, hmv', hnv', hna', hac', hrem, har', hms⟩
          · intro J1 hJ1
            have hlit0_nv : (lits[0]?.getD 0#32).toNat < 2 * st.nv.toNat := by
              have h := hlits 0 (by rw [hsz1]; decide); exact h
            have har_lit0 : ar'[st.alen.toNat]? = lits[0]? := by
              have h := har_new 0 (by rw [hsz1]; decide); simpa using h
            obtain ⟨hlit0_e, hlit0_eq⟩ : ∃ lit0, lits[0]? = some lit0 ∧
                lit0.toNat < 2 * st.nv.toNat := by
              rw [List.getElem?_eq_getElem (by rw [hlen_lits, hsz1]; decide)] at hlit0_nv ⊢
              exact ⟨lits[0]'(by rw [hlen_lits, hsz1]; decide), rfl, hlit0_nv⟩
            have hent1 : kittenSemEntails P [hlit0_e.toNat] := by
              have hle1 : lits = [hlit0_e] := by
                apply List.ext_getElem (by rw [hlen_lits, hsz1]; rfl)
                intro i hi1 hi2
                have hi0 : i = 0 := by simp at hi2; omega
                subst hi0
                rw [← Option.some_inj, ← List.getElem?_eq_getElem (by rw [hlen_lits, hsz1]; decide)]
                exact hlit0_eq.1
              rw [hle1, List.map_singleton] at hent; exact hent
            have hstep1 := kittenShrinkStep_sz1 hE hst_inv hmv hst_sync hnc_lt
              (by rw [hsz1] at hfit; exact hfit) har_len har_old (har_lit0.trans hlit0_eq.1)
              hlit0_eq.2 hent1
            rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
            simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
            refine ⟨fun hnu_lt => ?_, fun hnu_nlt => ?_⟩
            · have hnu_lt' : (st.hdrTail[4]?.getD 0#32).toNat < E.effV := by
                rw [BitVec.ult_iff_toNat_lt] at hnu_lt
                rwa [← hmv_nat]
              have hnu_ul : (st.hdrTail[4]?.getD 0#32).toNat < stM.units.length := by
                rw [hstM_sh.units_len]; exact hnu_lt'
              have hht_len : stM.hdrTail.length = 7 := hstM_sh.hdrTail_len
              let stF : KittenState :=
                { stM with
                  units := stM.units.set (st.hdrTail[4]?.getD 0#32).toNat st.nc
                  hdrTail := stM.hdrTail.set 4 ((st.hdrTail[4]?.getD 0#32) + 1#32) }
              have hstF_inv : KittenInv E.cap P stF ∧ KittenTrailSynced stF := by
                dsimp only [stF, stM]
                subst hsz1
                dsimp only at hstep1
                split at hstep1
                · exact hstep1
                · contradiction
              have hj1_hold : Unit → _ := fun () => hJ1
              clear hJ1
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i pkco pkco_h _ pkcs pkcs_h _ pun pun_h _ _ _ ph2 ph2_h _ hmF
                  have hJ1 := hj1_hold ()
                  have hhdrF_eq : ph2 = kittenHdrWords stF := by
                    rw [ph2_h]
                    exact k3s_hdr_set_nunits stM ((st.hdrTail[4]?.getD 0#32) + 1#32)
                      hstM_sh.hdrTail_len rfl
                  rw [pkco_h, pkcs_h, pun_h, hhdrF_eq] at hmF
                  have hrestF :
                      k3ShrinkRest E kPtr { st with arena := ar' } = k3ShrinkRest E kPtr stF :=
                    rfl
                  rw [hrestF] at hmF
                  have hnuF :
                      stF.hdrTail[4]?.getD 0#32 = (st.hdrTail[4]?.getD 0#32) + 1#32 := by
                    dsimp only [stF, stM]
                    rw [List.getElem?_set_self (by rw [hht_len]; decide), Option.getD_some]
                  rw [show (st.hdrTail[4]?.getD 0#32) + 1 = stF.hdrTail[4]?.getD 0#32 from
                    hnuF.symm]
                  refine hJ1 stF _ ⟨hstF_inv.1, hstF_inv.2, rfl, rfl, hmv, hnv,
                    hna, rfl, fun c hc1 hc2 => ?_, rfl, ?_⟩
                  · refine ⟨by dsimp only [stF, stM]; rw [List.getElem?_set_ne (by omega)],
                      by dsimp only [stF, stM]; rw [List.getElem?_set_ne (by omega)]⟩
                  · dsimp only [stF, stM, K3ShrinkMem] at hmF ⊢; exact hmF
            · have hnu_ge : ¬ (st.hdrTail[4]?.getD 0#32).toNat < E.effV := by
                rw [← Bool.not_eq_true, BitVec.ult_iff_toNat_lt] at hnu_nlt
                rwa [← hmv_nat]
              have hstM_inv : KittenInv E.cap P stM ∧ KittenTrailSynced stM := by
                dsimp only [stM]
                subst hsz1
                dsimp only at hstep1
                split at hstep1
                · contradiction
                · exact hstep1
              have hrestM :
                  k3ShrinkRest E kPtr { st with arena := ar' } = k3ShrinkRest E kPtr stM :=
                rfl
              change J1 (stM.hdrTail[4]?.getD 0#32, ()) _
              refine hJ1 stM _ ⟨hstM_inv.1, hstM_inv.2, rfl, rfl, hmv, hnv,
                hna, rfl, fun c hc1 hc2 => ⟨?_, ?_⟩, rfl, ?_⟩
              · dsimp only [stM]; rw [List.getElem?_set_ne (by omega)]
              · dsimp only [stM]; rw [List.getElem?_set_ne (by omega)]
              · dsimp only [K3ShrinkMem]; rw [← hrestM]; exact hmM
        · have hsz_ne1 : sz ≠ 1#32 := by
            intro h; exact Bool.false_ne_true (hsz_ne1.symm.trans (beq_iff_eq.mpr h))
          refine wp_join0
                (fun ms => ∃ stF : KittenState, KittenInv E.cap P stF ∧ KittenTrailSynced stF ∧
                  stF.nc = st.nc + 1#32 ∧ stF.alen = st.alen + sz ∧
                  stF.max_v = E.mv32 ∧ stF.nv = st.nv ∧ stF.nassump = 0#32 ∧ stF.acap = st.acap ∧
                  (∀ c, st.nc.toNat < c → c < E.maxCl →
                    stF.clOff[c]? = st.clOff[c]? ∧ stF.clSz[c]? = st.clSz[c]?) ∧
                  stF.arena = ar' ∧ K3ShrinkMem E kPtr stF Rtail ms ∧
                  stF.hdrTail[4]?.getD 0#32 = st.hdrTail[4]?.getD 0#32) ?_ ?_
          · intro _J2 ms ⟨stF, hi, hsy, hnc, hal, hmv', hnv', hna', hac', hrem, har', hms, hnu_eq⟩
            rw [Blocks.get_here, ← hnu_eq]
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ⟨hi, hsy, hnc, hal, hmv', hnv', hna', hac', hrem, har', hms⟩
          · intro J2 hJ2
            rw [wp_let_cmp_eq (hm := rfl), wp_jnz]
            simp only [cast_eq, Arg.val, liftCmp, CmpOp.evalBits, Ty.hasFloat]
            refine ⟨fun hsz_not_lt => ?_, fun hsz_lt2 => ?_⟩
            ·
                  have hsz2 : 2 ≤ sz.toNat := by
                    change decide ((2#32).toNat ≤ sz.toNat) = true at hsz_not_lt
                    exact of_decide_eq_true hsz_not_lt
                  have hal0 : st.alen.toNat < ar'.length := by rw [har_len]; omega
                  have hal1_bv : (st.alen + 1#32).toNat = st.alen.toNat + 1 := by
                    unfold dimacsBound at hac; have := hcl.alen_le; bv_omega
                  have hal1 : (st.alen + 1#32).toNat < ar'.length := by
                    rw [har_len, hal1_bv]; omega
                  have hstep2 := kittenShrinkStep_ge2 hE hst_inv hmv hst_sync hnc_lt hsz2
                    hsz_max hlen_lits hfit har_len har_old har_new hlits hent
                  have hnew0 := har_new 0 (by omega)
                  have hnew1 := har_new 1 (by omega)
                  rw [Nat.add_zero, List.getElem?_eq_getElem hal0,
                    List.getElem?_eq_getElem (by omega)] at hnew0
                  have hnew1' : ar'[(st.alen + 1#32).toNat]? = lits[1]? := by
                    rw [hal1_bv]; exact hnew1
                  rw [List.getElem?_eq_getElem hal1,
                    List.getElem?_eq_getElem (by omega)] at hnew1'
                  have hl0_eq : ar'[st.alen.toNat]'hal0 = lits[0]'(by omega) :=
                    Option.some.inj hnew0
                  have hl1_eq : ar'[(st.alen + 1#32).toNat]'hal1 = lits[1]'(by omega) :=
                    Option.some.inj hnew1'
                  have hl0_nv : (lits[0]'(by omega)).toNat < 2 * st.nv.toNat := by
                    have h := hlits 0 (by omega)
                    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
                  have hl1_nv : (lits[1]'(by omega)).toNat < 2 * st.nv.toNat := by
                    have h := hlits 1 (by omega)
                    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
                  have hl0_e : (lits[0]'(by omega)).toNat < 2 * E.effV := by
                    have := hcl.nv_le; omega
                  have hl1_e : (lits[1]'(by omega)).toNat < 2 * E.effV := by
                    have := hcl.nv_le; omega
                  have hwt0 := (kittenWatches_wtail_pre hE hst_inv hnc_lt hl0_nv).1
                  have hwt1 := (kittenWatches_wtail_pre hE hst_inv hnc_lt hl1_nv).2
                  have hmM_ar := sep_cast hmM
                    (k3s_pull9 (A0 := array (t := i32) kPtr (kittenHdrWords stM)))
                  clear hmM
                  have hwatch_hold : Unit → _ := fun () => hWatch
                  clear hWatch
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hWatch := hwatch_hold ()
                      have hmM_rest := sep_cast hmM_ar (k3s_sep_arena_out _ _ _ _ _ _ _ _ _ _ _)
                      have hrestM :
                          k3ShrinkRest E kPtr { st with arena := ar' } = k3ShrinkRest E kPtr stM :=
                        rfl
                      rw [hl0_eq, hl1_eq]
                      apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hWatch
                      refine ⟨E, stM, Rtail, hE, hstM_sh, hmv, hcl.max_cl_eq, hnc_lt,
                        hl0_e, hl1_e, hwt0, hwt1, ?_, fun m4 hm4 => ?_⟩
                      · rw [kittenMem_eq_k3ShrinkMem]; dsimp only [K3ShrinkMem]; rw [← hrestM]
                        exact hmM_rest
                      · rw [kittenMem_eq_k3ShrinkMem] at hm4
                        let stF := kittenWatchStep stM st.nc (lits[0]'(by omega))
                          (lits[1]'(by omega))
                        change J2 () m4
                        exact hJ2 m4 ⟨stF, hstep2.1, hstep2.2.1, rfl, rfl, hmv,
                          hstep2.2.2.2.1, hstep2.2.2.2.2.trans hna, rfl, fun c hc1 hc2 =>
                            ⟨by rw [show stF.clOff = st.clOff.set st.nc.toNat st.alen from rfl,
                                  List.getElem?_set_ne (by omega)],
                             by rw [show stF.clSz = st.clSz.set st.nc.toNat sz from rfl,
                                  List.getElem?_set_ne (by omega)]⟩,
                          rfl, hm4, rfl⟩
            ·
                  have hsz2_not : ¬ (2 ≤ sz.toNat) := by
                    change decide ((2#32).toNat ≤ sz.toNat) = false at hsz_lt2
                    exact fun h => Bool.false_ne_true (hsz_lt2.symm.trans (decide_eq_true h))
                  have hsz0 : sz = 0#32 := by bv_omega
                  have har_eq0 : ar' = st.arena := hsz0_ar hsz0
                  have hlits_nil : lits = [] :=
                    List.eq_nil_of_length_eq_zero (by rw [hlen_lits, hsz0]; rfl)
                  rw [hlits_nil, List.map_nil] at hent
                  have hstep0 := kittenShrinkStep_sz0 hE hst_inv hmv hst_sync hnc_lt hent
                  let stF : KittenState :=
                    { st with
                      clOff := st.clOff.set st.nc.toNat st.alen
                      clSz := st.clSz.set st.nc.toNat 0#32
                      nc := st.nc + 1#32 }
                  have hstF_eq : stF = stM := by
                    dsimp only [stF, stM]; rw [har_eq0, hsz0, BitVec.add_zero]
                  have hrestF :
                      k3ShrinkRest E kPtr { st with arena := ar' } = k3ShrinkRest E kPtr stF :=
                    rfl
                  change J2 () _
                  refine hJ2 _ ⟨stF, hstep0.1, hstep0.2, rfl,
                    by simp [stF, hsz0], hmv, rfl, hna, rfl, fun c hc1 hc2 =>
                      ⟨by simp [stF]; rw [List.getElem?_set_ne (by omega)],
                       by simp [stF]; rw [List.getElem?_set_ne (by omega)]⟩,
                    har_eq0.symm, ?_, rfl⟩
                  · dsimp only [K3ShrinkMem]; rw [hrestF] at hmM
                    rw [show stF.clOff = stM.clOff from congrArg KittenState.clOff hstF_eq,
                      show stF.clSz = stM.clSz from congrArg KittenState.clSz hstF_eq,
                      show kittenHdrWords stF = kittenHdrWords stM from
                        congrArg kittenHdrWords hstF_eq,
                      show stF.arena = ar' from har_eq0.symm]
                    exact hmM

@[reducible] private def k3sCompactLoopExpr (E : KittenSub) (kPtr : BitVec 64)
    (n_orig' mv : Val i32) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i32, i32, i32]])
    (fun Js =>
      Blocks.cons
        (fun (p : Tup Val [i32, i32, i32, i32]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var p.snd.snd.snd.fst, Arg.var n_orig', ()) } fun p80 =>
          Expr.jnz (Arg.var p80.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var p.snd.snd.snd.fst, ()) } fun p81 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p81.fst, Arg.imm 4, ()) } fun p82 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p82.fst, ()) }
              fun p83 =>
            Expr.load i32 (Arg.var p83.fst) fun ld4 =>
            Expr.group (sig := [[i32, i32, i32]])
              (fun _Js1 =>
                Blocks.cons
                  (fun (p84 : Tup Val [i32, i32, i32]) =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p.snd.snd.snd.fst, Arg.imm 1, ()) } fun p1 =>
                    Expr.jump Js.fst
                      (Arg.var p84.fst, Arg.var p84.snd.fst, Arg.var p84.snd.snd.fst,
                        Arg.var p1.fst, ()))
                  Blocks.nil)
              (fun Js1 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.and i32,
                    args := (Arg.var ld4, Arg.imm 32768, ()) } fun p84 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var p84.fst, Arg.imm 0, ()) } fun p85 =>
                Expr.jnz (Arg.var p85.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.and i32,
                      args := (Arg.var ld4, Arg.imm 16383, ()) } fun p86 =>
                  Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p.snd.snd.snd.fst, ()) } fun p87 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p87.fst, Arg.imm 4, ()) } fun p88 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)),
                        Arg.var p88.fst, ()) } fun p89 =>
                  Expr.load i32 (Arg.var p89.fst) fun ld5 =>
                  Expr.group (sig := [[]])
                    (fun _Js2 =>
                      Blocks.cons
                        (fun _ => k3sCompactTailExpr E kPtr p.fst p.snd.fst p.snd.snd.fst
                          mv p86.fst Js1.fst)
                        Blocks.nil)
                    (fun Js2 =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                          args := (Arg.var p.snd.fst, Arg.var ld5, ()) } fun p90 =>
                      Expr.jnz (Arg.var p90.fst)
                        (Expr.group (sig := [[i32]])
                          (fun Js3 =>
                            Blocks.cons
                              (fun (p91 : Tup Val [i32]) =>
                                Expr.let_
                                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                                    args := (Arg.var p91.fst, Arg.var p86.fst, ()) } fun p92 =>
                                Expr.jnz (Arg.var p92.fst)
                                  (Expr.let_
                                    { sig := [i32, i32], code := OpCode.add i32,
                                      args := (Arg.var p.snd.fst, Arg.var p91.fst, ()) } fun q1 =>
                                  Expr.let_
                                    { sig := [i32], code := OpCode.zext 32 64,
                                      args := (Arg.var q1.fst, ()) } fun q2 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.mul i64,
                                      args := (Arg.var q2.fst, Arg.imm 4, ()) } fun q3 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                                        Arg.var q3.fst, ()) } fun q4 =>
                                  Expr.let_
                                    { sig := [i32, i32], code := OpCode.add i32,
                                      args := (Arg.var ld5, Arg.var p91.fst, ()) } fun p93 =>
                                  Expr.let_
                                    { sig := [i32], code := OpCode.zext 32 64,
                                      args := (Arg.var p93.fst, ()) } fun p94 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.mul i64,
                                      args := (Arg.var p94.fst, Arg.imm 4, ()) } fun p95 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                                        Arg.var p95.fst, ()) } fun p96 =>
                                  Expr.load i32 (Arg.var p96.fst) fun ld =>
                                  Expr.store (t := i32) (Arg.var ld) (Arg.var q4.fst) (
                                  Expr.let_
                                    { sig := [i32, i32], code := OpCode.add i32,
                                      args := (Arg.var p91.fst, Arg.imm 1, ()) } fun r =>
                                  Expr.jump Js3.fst (Arg.var r.fst, ())))
                                  (Expr.jump Js2.fst ()))
                              Blocks.nil)
                          (fun Js3 => Expr.jump Js3.fst (Arg.imm 0, ())))
                        (Expr.jump Js2.fst ())))
                  (Expr.jump Js1.fst
                    (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ()))))
            (Expr.ret (Arg.var p.fst, ())))
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))

private theorem k3s_compact_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    {P : (Nat → Bool) → Prop} {E : KittenSub} {kPtr : BitVec 64}
    {ks0 st0 : KittenState} {n_orig' : BitVec 32} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hn_le : n_orig'.toNat ≤ ks0.nc.toNat)
    (hst0_inv : KittenInv E.cap P st0) (hst0_sync : KittenTrailSynced st0)
    (hst0_mv : st0.max_v = E.mv32) (hst0_nv : st0.nv = ks0.nv)
    (hst0_na : st0.nassump = 0#32) (hst0_ac : st0.acap = ks0.acap)
    (hst0_nc : st0.nc = 0#32) (hst0_al : st0.alen = 0#32)
    (hst0_nu : st0.hdrTail[4]?.getD 0#32 = 0#32)
    (hco0 : st0.clOff = ks0.clOff) (har0 : st0.arena = ks0.arena)
    (hmask0 : ∀ c < E.maxCl,
      (st0.clSz[c]?.getD 0#32 &&& 0x3FFF#32) = (ks0.clSz[c]?.getD 0#32 &&& 0x3FFF#32))
    (hm_st0 : K3ShrinkMem E kPtr st0 Rtail m0)
    (hcont : ∀ (new_nc : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → ks'.nassump = 0#32 →
      ks'.nc = new_nc → ks'.nv = ks0.nv → ks'.acap = ks0.acap →
      K3ShrinkMem E kPtr ks' Rtail m' → Q (new_nc, ()) m') :
    wp Γ Q X (k3sCompactLoopExpr E kPtr n_orig' E.mv32) m0 := by
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  have hac := kittenSub_acap_bounds hE
  let curOff := fun cid : Nat =>
    if cid < ks0.nc.toNat then kittenClauseOff ks0 cid else ks0.alen.toNat
  refine wp_while_state (ts := [i32, i32, i32, i32]) (α := Nat × KittenState)
    (fun p => (p.2.nc, p.2.alen, p.2.hdrTail[4]?.getD 0#32, BitVec.ofNat 32 p.1, ()))
    (fun p => n_orig'.toNat - p.1)
    (fun p mp => p.1 ≤ n_orig'.toNat ∧ p.2.nc.toNat ≤ p.1 ∧
      KittenInv E.cap P p.2 ∧ KittenTrailSynced p.2 ∧
      p.2.max_v = E.mv32 ∧ p.2.nv = ks0.nv ∧ p.2.nassump = 0#32 ∧ p.2.acap = ks0.acap ∧
      p.2.alen.toNat ≤ curOff p.1 ∧
      (∀ c, p.1 ≤ c → c < n_orig'.toNat →
        p.2.clOff[c]? = ks0.clOff[c]? ∧
        (p.2.clSz[c]?.getD 0#32 &&& 0x3FFF#32) = (ks0.clSz[c]?.getD 0#32 &&& 0x3FFF#32)) ∧
      (∀ j, curOff p.1 ≤ j → j < ks0.alen.toNat → p.2.arena[j]? = ks0.arena[j]?) ∧
      K3ShrinkMem E kPtr p.2 Rtail mp) ?_ ?_
  · intro Jc hJc
    exact wp_jump_state
      (proj := fun p : Nat × KittenState =>
        (p.2.nc, p.2.alen, p.2.hdrTail[4]?.getD 0#32, BitVec.ofNat 32 p.1, ()))
      (0, st0) (by simp [hst0_nc, hst0_al, hst0_nu])
      (hJc (0, st0) m0 ⟨Nat.zero_le _, by simp [hst0_nc], hst0_inv, hst0_sync, hst0_mv,
        hst0_nv, hst0_na, hst0_ac, by simp [hst0_al],
        fun c _ hc =>
          ⟨by rw [hco0], hmask0 c (Nat.lt_of_lt_of_le hc (Nat.le_trans hn_le hcl0.nc_le))⟩,
        fun _ _ _ => by rw [har0], hm_st0⟩)
  · rintro Jc ⟨cid, st⟩ mc ⟨hcid_le, hnc_le, hst_inv, hst_sync, hst_mv, hst_nv, hst_na,
        hst_ac, hdst_le, hrem_cl, hrem_ar, hmc⟩ ihc
    dsimp only at hcid_le hnc_le hdst_le hrem_cl hrem_ar hmc ihc ⊢
    rw [Blocks.get_here]
    have hcid_b : cid < 2 ^ 32 := by have := n_orig'.isLt; omega
    have hbc : (BitVec.ofNat 32 cid).toNat = cid := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcid_b]
    have hst_sh := kittenInv_shapes_at hE hst_inv hst_mv
    have hst_cl := kittenInv_clauses_at hE hst_inv hst_mv
    dsimp only [K3ShrinkMem] at hmc
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hcid_lt : cid < n_orig'.toNat := by
            have hc : (BitVec.ofNat 32 cid).toNat < n_orig'.toNat := by assumption
            rwa [hbc] at hc
          have hcid_ks : cid < ks0.nc.toNat := Nat.lt_of_lt_of_le hcid_lt hn_le
          have hcid_mc : cid < E.maxCl := Nat.lt_of_lt_of_le hcid_ks hcl0.nc_le
          have hcid_cs : cid < st.clSz.length := by rw [hst_sh.clSz_len]; exact hcid_mc
          have hcid_co : cid < st.clOff.length := by rw [hst_sh.clOff_len]; exact hcid_mc
          have hstep_off : curOff cid ≤ curOff (cid + 1) := by
            dsimp only [curOff]; simp only [hcid_ks, ↓reduceIte]
            have := k3s_curOff_step hcl0 hcid_ks; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state (ts := [i32, i32, i32]) (α := KittenState)
                (fun s => (s.nc, s.alen, s.hdrTail[4]?.getD 0#32, ()))
                (fun s ms => s.nc.toNat ≤ cid + 1 ∧ KittenInv E.cap P s ∧ KittenTrailSynced s ∧
                  s.max_v = E.mv32 ∧ s.nv = ks0.nv ∧ s.nassump = 0#32 ∧ s.acap = ks0.acap ∧
                  s.alen.toNat ≤ curOff (cid + 1) ∧
                  (∀ c, cid + 1 ≤ c → c < n_orig'.toNat →
                    s.clOff[c]? = ks0.clOff[c]? ∧
                    (s.clSz[c]?.getD 0#32 &&& 0x3FFF#32) = (ks0.clSz[c]?.getD 0#32 &&& 0x3FFF#32)) ∧
                  (∀ j, curOff (cid + 1) ≤ j → j < ks0.alen.toNat →
                    s.arena[j]? = ks0.arena[j]?) ∧
                  K3ShrinkMem E kPtr s Rtail ms) ?_ ?_
              · intro _J1 s ms ⟨hs_nc, hs_i, hs_s, hs_mv, hs_nv, hs_na, hs_ac, hs_al, hs_cl,
                    hs_ar, hms⟩
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rw [show BitVec.ofNat 32 cid + 1 = BitVec.ofNat 32 (cid + 1) from
                      k2i_bv_succ cid (by have := ks0.nc.isLt; omega)]
                    exact ihc (cid + 1, s) ms (by omega) ⟨by omega, hs_nc, hs_i, hs_s, hs_mv,
                      hs_nv, hs_na, hs_ac, hs_al, hs_cl, hs_ar, hms⟩
              · intro J1 hJ1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let raw := st.clSz[cid]'hcid_cs
                      let sz := raw &&& 16383#32
                      let src := st.clOff[cid]'hcid_co
                      have hrem_c := hrem_cl cid (Nat.le_refl _) hcid_lt
                      have hsz_eq : sz = (ks0.clSz[cid]?.getD 0#32 &&& 0x3FFF#32) := by
                        dsimp only [sz, raw]
                        rw [← Option.getD_some (a := st.clSz[cid]'hcid_cs) (b := 0#32),
                          ← List.getElem?_eq_getElem hcid_cs]
                        exact hrem_c.2
                      have hsz_nat : sz.toNat = kittenClauseSize ks0 cid := by
                        rw [hsz_eq]; rfl
                      have hsz_max : sz.toNat ≤ 16383 := by
                        dsimp only [sz]; simp only [BitVec.toNat_and]
                        exact Nat.le_trans Nat.and_le_right (by decide)
                      have hsrc_eq : src.toNat = kittenClauseOff ks0 cid := by
                        unfold kittenClauseOff
                        rw [← hrem_c.1, List.getElem?_eq_getElem hcid_co, Option.getD_some]
                      have hwf0 := hcl0.cl_wf cid hcid_ks
                      have hcur_eq : curOff cid = src.toNat := by
                        dsimp only [curOff]; simp only [hcid_ks, ↓reduceIte, hsrc_eq]
                      have hdst_le_src : st.alen.toNat ≤ src.toNat := by rwa [← hcur_eq]
                      have hcur1_ge : src.toNat + sz.toNat ≤ curOff (cid + 1) := by
                        dsimp only [curOff]; rw [hsrc_eq, hsz_nat]
                        exact k3s_curOff_step hcl0 hcid_ks
                      have hdst_next : (st.alen + sz).toNat ≤ curOff (cid + 1) := by
                        have hco_le : curOff (cid + 1) ≤ ks0.alen.toNat := by
                          dsimp only [curOff]; split
                          · rename_i h1; have := (hcl0.cl_wf (cid + 1) h1).1; omega
                          · exact Nat.le_refl _
                        have := hcl0.alen_le; unfold dimacsBound at hac
                        have hal_add :
                            (st.alen + sz).toNat = st.alen.toNat + sz.toNat := by bv_omega
                        omega
                      have hdst_sum_le : st.alen.toNat + sz.toNat ≤ curOff (cid + 1) := by
                        have := hcl0.alen_le; unfold dimacsBound at hac
                        have hal_add :
                            (st.alen + sz).toNat = st.alen.toNat + sz.toNat := by bv_omega
                        omega
                      have hsrc_fit : src.toNat + sz.toNat ≤ st.arena.length := by
                        rw [hst_sh.arena_len]; have := hcl0.alen_le; omega
                      let lits := (ks0.arena.drop (kittenClauseOff ks0 cid)).take
                        (kittenClauseSize ks0 cid)
                      have hlits_len : lits.length = sz.toNat := by
                        dsimp only [lits]
                        rw [List.length_take, List.length_drop, hsz_nat]
                        have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
                        rw [hsh0.arena_len]; have := hcl0.alen_le; omega
                      have hlits_bnd : ∀ j < sz.toNat,
                          (lits[j]?.getD 0#32).toNat < 2 * st.nv.toNat := fun j hj => by
                        rw [hst_nv]
                        rw [List.getElem?_eq_getElem (by rw [hlits_len]; exact hj),
                          Option.getD_some]
                        exact hwf0.2.1 _ (List.mem_map_of_mem
                          (List.getElem_mem (by rw [hlits_len]; exact hj)))
                      have hent : kittenSemEntails P (lits.map BitVec.toNat) := hwf0.2.2.1
                      have hnc_next : (st.nc + 1#32).toNat ≤ cid + 1 := by
                        have : st.nc.toNat < E.maxCl := by omega
                        have := kittenSub_maxCl_bounds hE; bv_omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hsz_c0 : (st.clSz[(BitVec.ofNat 32 cid).toNat] &&& 16383) = sz := by
                            simp only [hbc]; rfl
                          have hsrc_c0 : st.clOff[(BitVec.ofNat 32 cid).toNat] = src := by
                            simp only [hbc]; rfl
                          rw [hsz_c0, hsrc_c0]
                          dsimp only
                          refine wp_join0
                            (fun m2 => ∃ ar' : List (BitVec 32), ar'.length = E.acap ∧
                              (∀ j < st.alen.toNat, ar'[j]? = st.arena[j]?) ∧
                              (∀ j < sz.toNat, ar'[st.alen.toNat + j]? = lits[j]?) ∧
                              (sz = 0#32 → ar' = st.arena) ∧
                              (∀ j, curOff (cid + 1) ≤ j → j < ks0.alen.toNat →
                                ar'[j]? = ks0.arena[j]?) ∧
                              K3ShrinkMem E kPtr { st with arena := ar' } Rtail m2) ?_ ?_
                          · intro _J2 m2 ⟨ar', har'_len, har_old, har_new, hsz0_ar, har_hi, hm2⟩
                            rw [Blocks.get_here]
                            have hfit : st.alen.toNat + sz.toNat ≤ E.acap := by
                              have := hcl0.alen_le; omega
                            refine k3s_compact_kept_tail_wp hWatch hE hst_inv hst_sync hst_mv
                              rfl hst_na (by omega) hsz_max hfit hlits_len har'_len har_old
                              har_new hsz0_ar hlits_bnd hent hm2
                              (fun stF mF ⟨hiF, hsyF, hncF, halF, hmvF, hnvF, hnaF, hacF, hremF,
                                  harF, hmF⟩ => by
                                rw [← hncF, ← halF]
                                refine hJ1 stF mF ⟨by rwa [hncF], hiF, hsyF, hmvF,
                                  hnvF.trans hst_nv,
                                  hnaF, hacF.trans hst_ac, by rwa [halF], fun c hc1 hc2 => ?_,
                                  fun j hj1 hj2 => by rw [harF]; exact har_hi j hj1 hj2, hmF⟩
                                have hrc := hremF c (by omega)
                                  (Nat.lt_of_lt_of_le hc2 (Nat.le_trans hn_le hcl0.nc_le))
                                have hcc := hrem_cl c (by omega) hc2
                                exact ⟨hrc.1.trans hcc.1, by rw [hrc.2]; exact hcc.2⟩)
                          · intro J2 hJ2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hne : st.alen ≠ src := by assumption
                                  have hlt_ds : st.alen.toNat < src.toNat := by
                                    have : st.alen.toNat ≠ src.toNat := fun he =>
                                      hne (BitVec.eq_of_toNat_eq he)
                                    omega
                                  have hmar := sep_cast (by assumption)
                                    (k3s_pull9 (A0 := array (t := i32) kPtr (kittenHdrWords st)))
                                  refine k3s_compact_copy_loop_wp hlt_ds
                                    (by rw [hst_sh.arena_len]; unfold dimacsBound at hac; omega)
                                    hsrc_fit (by omega)
                                    (fun j hj1 hj2 => hrem_ar j (by rw [hcur_eq]; exact hj1)
                                      (by have := hwf0.1; rw [hsrc_eq, hsz_nat] at hj2; omega))
                                    hmar fun ar' m_cp hcp_len hlow hmid hhigh hm_cp => ?_
                                  have hm_restored :
                                      K3ShrinkMem E kPtr { st with arena := ar' } Rtail m_cp :=
                                    sep_cast hm_cp (k3s_sep_arena_out _ _ _ _ _ _ _ _ _ _ _)
                                  refine hJ2 m_cp ⟨ar', hcp_len.trans hst_sh.arena_len, hlow,
                                    fun j hj => by
                                      rw [hmid j hj]
                                      dsimp only [lits]
                                      rw [List.getElem?_take_of_lt (by rw [← hsz_nat]; exact hj),
                                        List.getElem?_drop, hsrc_eq],
                                    fun hsz0 => by
                                      apply List.ext_getElem (hcp_len)
                                      intro j hj1 hj2
                                      rw [← Option.some_inj, ← List.getElem?_eq_getElem hj1,
                                        ← List.getElem?_eq_getElem hj2]
                                      by_cases hjd : j < st.alen.toNat
                                      · exact hlow j hjd
                                      · exact hhigh j (by rw [hsz0, BitVec.toNat_ofNat]; omega) hj2,
                                    fun j hj1 hj2 => by
                                      rw [hhigh j (Nat.le_trans hdst_sum_le hj1)
                                        (by rw [hst_sh.arena_len]; have := hcl0.alen_le; omega)]
                                      exact hrem_ar j (by omega) hj2,
                                    hm_restored⟩
                              · ftactic =>
                                  have heq_ds : st.alen = src := by grind
                                  have hmar : K3ShrinkMem E kPtr { st with arena := st.arena }
                                      Rtail mc := hmc
                                  exact ⟨st.arena, hst_sh.arena_len, fun _ _ => rfl,
                                    fun j hj => by
                                      rw [heq_ds, hrem_ar (src.toNat + j) (by rw [hcur_eq]; omega)
                                        (by
                                          have := hwf0.1; rw [hsz_nat] at hj
                                          rw [hsrc_eq]; omega)]
                                      dsimp only [lits]
                                      rw [List.getElem?_take_of_lt (by rw [← hsz_nat]; exact hj),
                                        List.getElem?_drop, hsrc_eq],
                                    fun _ => rfl,
                                    fun j hj1 hj2 => hrem_ar j (by omega) hj2, hmar⟩
                  · ftactic =>
                      exact ⟨by omega, hst_inv, hst_sync, hst_mv, hst_nv, hst_na, hst_ac,
                        by omega, fun c hc1 hc2 => hrem_cl c (by omega) hc2,
                        fun j hj1 hj2 => hrem_ar j (by omega) hj2, hmc⟩
      · ftactic =>
          have hcid_eq : cid = n_orig'.toNat := by
            have hc : ¬ (BitVec.ofNat 32 cid).toNat < n_orig'.toNat := by assumption
            rw [hbc] at hc; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hcont st.nc st mc hst_inv hst_mv hst_na rfl hst_nv hst_ac hmc

/-! ## 3. Top-Level WP Theorem -/

public theorem kitten_shrink_to_clausal_core_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec) :
    ∀ args m Q X, kittenShrinkToClausalCoreSpec args m Q X →
      Func.wp Γ kitten_shrink_to_clausal_core_body args m Q X := by
  rintro ⟨hp, n_orig, top_off, core_cnt, ⟨⟩⟩ m0 Q X ⟨P, h, scr, R, hpre, hm0, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks0 := kittenStateOfScratch L scr
  let E := kittenSubOf L ks0.max_v.toNat
  let kPtr := L.kPtr h.scratch_buf
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scratch_cap_lt
  have hE : E.Valid := kittenSubOf_valid hL ks0.max_v.toNat
  have hEcap : E.cap = L := kittenSubOf_cap L ks0.max_v.toNat
  have hinv : KittenInv E.cap P ks0 := by rw [hEcap]; exact hpre.inv
  have hmv : ks0.max_v = E.mv32 := by
    apply BitVec.eq_of_toNat_eq; rw [kittenSub_mv32_toNat hE]
    exact (kittenSubOf_effV hpre.inv.heff).symm
  have hmv_eq : BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) =
      L.mv32 := kittenHdr_mv32_eq hpre.scr_ge
  let Rtail := Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)
  have hm1 : K3ShrinkMem E kPtr ks0 Rtail m0 := k3s_mem_in hpre hm0
  dsimp only [Func.wp, kitten_shrink_to_clausal_core_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hMaxV
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hz : BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) =
                0#32 := by assumption
            rw [hmv_eq] at hz
            have h0 := congrArg BitVec.toNat hz
            rw [kittenLayout_mv32_toNat hL, show (0#32 : BitVec 32).toNat = 0 from rfl] at h0
            have := hL.1; omega
        · ftactic =>
            rw [hmv_eq]
            sym =>
              ftactic =>
                rw [k1_flip_kPtr_eq_c0 L hL h.scratch_buf]
                rw [show L.kPtr h.scratch_buf = kPtr from rfl]
                clear hm0
                have hsh := kittenInv_shapes_at hE hinv hmv
                have hcl := kittenInv_clauses_at hE hinv hmv
                have hkh0 : (kittenHdrWords ks0).length = 32 :=
                  kittenHdrWords_length hsh.hdrTail_len
                have h21 : (kittenHdrWords ks0)[84 / 4] = E.mv32 := by rw [← hmv]; rfl
                have h23 : (kittenHdrWords ks0)[92 / 4] = E.mc32 := hcl.max_cl_eq
                have h0 : (kittenHdrWords ks0)[0 / 4] = ks0.nv := rfl
                have h1 : (kittenHdrWords ks0)[1] = ks0.nc := rfl
                dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
                      (fun nu m' => nu.toNat ≤ ks0.nc.toNat ∧ m' = m0) ?_ ?_
                    · rintro _Jnu n_orig' _ ⟨hn_le, rfl⟩
                      rw [Blocks.get_here]; dsimp only
                      rw [h21, h23, h0, k3s_ptr_lvl kPtr (E := E), k1_ptr_rsn kPtr hE,
                        k1_ptr_vals kPtr hE, k1_ptr_whead kPtr hE, k3s_ptr_arena kPtr hE,
                        k3s_ptr_units kPtr hE, k3s_ptr_wtail kPtr hE, k3s_ptr_clsz kPtr hE,
                        k3s_ptr_cloff kPtr hE]
                      have hac := kittenSub_acap_bounds hE
                      have hpre_list : top_off.toNat + core_cnt.toNat ≤ E.acap := by
                        have h1' : top_off.toNat + core_cnt.toNat ≤ ks0.acap.toNat := hpre.list_le
                        have h2' := congrArg BitVec.toNat hcl.acap_eq
                        unfold dimacsBound at hac
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2'
                        omega
                      have hn_mc : n_orig'.toNat ≤ E.maxCl := Nat.le_trans hn_le hcl.nc_le
                      have hnv_le : ks0.nv.toNat ≤ E.effV := hcl.nv_le
                      have := kittenSub_effV_bounds hE
                      have hnl_eq : (ks0.nv <<< (1 : Nat)).toNat = 2 * ks0.nv.toNat :=
                        k2i_shl1_toNat ks0.nv (by omega)
                      have hm_mark := sep_cast hm1 (k3s_sep_mark_in _ _ _ _ _ _ _ _ _ _ _)
                      refine k3s_mark_core_loop_wp hE hn_mc hsh.clSz_len hsh.arena_len hpre_list
                        hm_mark fun clSzM m_mk hcsM_len hcsM_mask hm_mk => ?_
                      have hm_lr := sep_cast hm_mk (k3s_sep_mark_to_lr _ _ _ _ _ _ _ _ _ _ _)
                      refine k3s_reset_lvl_rsn_loop (by rw [hsh.lvlArr_len]; exact hnv_le)
                        (by rw [hsh.rsn_len]; exact hnv_le) (by omega) hm_lr
                        fun lvl' rsn' m_lr hll hrl hl_p hl_t hr_p hr_t hm_lr2 => ?_
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hm_v := sep_cast hm_lr2 (k3s_sep_lr_to_vwh _ _ _ _ _ _)
                          refine k3s_fill_i8_zero_loop
                            (by dsimp only; rw [hnl_eq, hsh.vals_len]; omega)
                            (by dsimp only; rw [hnl_eq]; omega) hm_v
                            fun vals' m_va hvl hvp hvt hm_va => ?_
                          have hm_wh := sep_cast hm_va (k1f_pull1)
                          refine k3s_fill_i32_ff_loop
                            (by dsimp only; rw [hnl_eq, hsh.whead_len]; omega)
                            (by dsimp only; rw [hnl_eq]; omega) hm_wh
                            fun wh' m_wh hwl hwhp hwht hm_wh2 => ?_
                          have hm_wt := sep_cast hm_wh2 (k1f_pull2 (A0 :=
                            array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) wh'))
                          refine k3s_fill_i32_ff_loop
                            (by dsimp only; rw [hnl_eq, hsh.wtail_len]; omega)
                            (by dsimp only; rw [hnl_eq]; omega) hm_wt
                            fun wt' m_wt hwtl hwtp hwtt hm_wt2 => ?_
                          have hm_hdr := sep_cast hm_wt2 (k3s_pull5 (A0 :=
                            array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) wt'))
                          clear hm1 hm_mark hm_lr hm_lr2 hm_v hm_va hm_wh hm_wh2 hm_wt hm_wt2
                            h21 h23 h0 h1
                          generalize hhdr_eq : kittenHdrWords ks0 = hdr0 at hm_hdr hkh0
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i
                                _ pk12 pk12_h _ _
                                _ pk11 pk11_h _ _
                                _ pk10 pk10_h _ _
                                _ pk9 pk9_h _ _
                                _ pk8 pk8_h _ _
                                _ pk7 pk7_h _ _
                                _ pk6 pk6_h _ _
                                _ pk5 pk5_h _ _
                                _ pk4 pk4_h _ _
                                _ pk3 pk3_h _ _
                                _ pk2 pk2_h _ _
                                _ pk1 pk1_h _ _
                                _ pk0 pk0_h _ hm_rst
                              have hq8 : (pk9[8]'(by
                                  simp [pk9_h, pk10_h, pk11_h, pk12_h, hkh0])) = ks0.qlast := by
                                simp only [pk9_h, pk10_h, pk11_h, pk12_h, ← hhdr_eq]
                                exact k3s_hdr8_eq ks0
                              rw [pk0_h, pk1_h, pk2_h, pk3_h, pk4_h, pk5_h, pk6_h, pk7_h, pk8_h,
                                hq8, pk9_h, pk10_h, pk11_h, pk12_h, ← hhdr_eq,
                                k3s_hdr_reset_eq ks0 clSzM lvl' rsn' vals' wh' wt' hsh.hdrTail_len]
                                at hm_rst
                              have hm_st0 :=
                                sep_cast hm_rst (k3s_sep_reset_out _ _ _ _ _ _ _ _ _ _ _)
                              have hst0_reset := k3s_hdr_reset_post hE hsh hcl hmv hpre.nassump_zero
                                hcsM_len hll hrl hvl hwl hwtl hl_p hr_p
                                (fun l hl => hvp l (by rw [hnl_eq]; exact hl))
                                (fun l hl => hwhp l (by rw [hnl_eq]; exact hl))
                                (fun l hl => hwtp l (by rw [hnl_eq]; exact hl))
                              exact k3s_compact_loop_wp hWatch hE hinv hmv hn_le
                                (hst0_reset.1 P) hst0_reset.2 hmv rfl hpre.nassump_zero
                                rfl rfl rfl
                                (by rw [List.getElem?_set_self
                                  (by rw [List.length_set, hsh.hdrTail_len]; decide)]; decide)
                                rfl rfl hcsM_mask hm_st0 (k3s_post_finish hpre hQ)
                    · intro Jnu hJnu
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rw [h1] at *
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rw [h1]
                                exact ⟨Nat.le_refl _, rfl⟩
                        · ftactic =>
                            rw [h1] at *
                            have hle : n_orig.toNat ≤ ks0.nc.toNat := by
                              have hc : ¬ n_orig > ks0.nc := by assumption
                              bv_omega
                            exact ⟨hle, rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
