/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Base
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Shared FrameCalc View, Loop, & Postcondition Helpers for `kitten_init` (`Proofs.Kitten.K2Init`)

Provides:
1. `kittenInitRest` / `kittenMem_eq_init` separating the 9 arrays written by `kitten_init`.
2. Scratchpad split/join at an arbitrary target `E : KittenSub` (`array_scratch_eq_kittenAt`).
3. Pure bounds, bitvector clamping, `acap` arithmetic, and `KittenInitFullPost` assembly.
4. Reusable FrameCalc loop lemmas for `i32`/`i8` array initialization loops.

Zero `Proof.*` imports; zero `public section`; `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. `kitten_init` Slab View & Arbitrary-`E` Scratchpad Split -/

public theorem k2i_pull1 {A0 A1 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ R)) = (A1 ⋆ (A0 ⋆ R)) := by
  rw [← sep_assoc, sep_comm A0 A1, sep_assoc]

public theorem k2i_pull2 {A0 A1 A2 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ R))) = (A2 ⋆ (A0 ⋆ (A1 ⋆ R))) := by
  rw [k2i_pull1 (A0 := A1), k2i_pull1]

public theorem k2i_pull3 {A0 A1 A2 A3 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R)))) = (A3 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ R)))) := by
  rw [k2i_pull2 (A0 := A1), k2i_pull1]

public theorem k2i_pull4 {A0 A1 A2 A3 A4 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) = (A4 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R))))) := by
  rw [k2i_pull3 (A0 := A1), k2i_pull1]

public theorem k2i_pull5 {A0 A1 A2 A3 A4 A5 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R)))))) =
      (A5 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R)))))) := by
  rw [k2i_pull4 (A0 := A1), k2i_pull1]

public theorem k2i_pull6 {A0 A1 A2 A3 A4 A5 A6 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R))))))) =
      (A6 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R))))))) := by
  rw [k2i_pull5 (A0 := A1), k2i_pull1]

public theorem k2i_pull7 {A0 A1 A2 A3 A4 A5 A6 A7 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R)))))))) =
      (A7 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R)))))))) := by
  rw [k2i_pull6 (A0 := A1), k2i_pull1]

public theorem k2i_pull8 {A0 A1 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A8 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R))))))))) := by
  rw [k2i_pull7 (A0 := A1), k2i_pull1]

public theorem k2i_pull9 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ R)))))))))) =
      (A9 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R)))))))))) := by
  rw [k2i_pull8 (A0 := A1), k2i_pull1]

/-- Arrays of `kittenMem` untouched by `kitten_init` (`trl`, `ana`, `kl`, `assump`, `wlink`,
`clOff`, `clSz`, `units`, `arena`). -/
@[expose] public def kittenInitRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
    (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena

public theorem k2i_ptr_wtail_of_whead (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    ((((kPtr + BitVec.ofNat 64 (4 * E.oWHead)) +
        BitVec.setWidth 64 (E.mv32 <<< (1 : Nat)) * 4) +
        BitVec.setWidth 64 (E.mc32 <<< (2 : Nat)) * 4) +
        BitVec.setWidth 64 E.mc32 * 4) +
        BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWTail) := by
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have := kittenSub_mv32_toNat hE; have := kittenSub_mc32_toNat hE
  unfold KittenSub.oWTail KittenSub.oClSz KittenSub.oClOff KittenSub.oWLink KittenSub.oWHead
  grind

public theorem kittenMem_eq_init (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    kittenMem E kPtr ks =
      (array (t := i32) kPtr (kittenHdrWords ks) ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
       array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
       kittenInitRest E kPtr ks) := by
  unfold kittenMem kittenInitRest
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

/-- Split `array (t := i32) p scr` at an arbitrary valid target sub-layout `E` (`E.cap = L`),
even when the previous header's `max_v` differs from `E.effV`. -/
public theorem array_scratch_eq_kittenAt {E : KittenSub} {p : BitVec 64}
    {scr : List (BitVec 32)} (hE : E.Valid) (hlen : scr.length = E.cap.scrLen) :
    array (t := i32) p scr =
      (array (t := i32) p (scr.take E.cap.k6Base) ⋆
        kittenMem E (E.cap.kPtr p) (KittenState.ofSlabAt E (scr.drop E.cap.k6Base))) := by
  have hkb : E.cap.k6Base ≤ scr.length := by rw [hlen]; unfold KittenLayout.scrLen; omega
  have hdrop : (scr.drop E.cap.k6Base).length = E.cap.slabLen := by
    rw [List.length_drop, hlen]; unfold KittenLayout.scrLen KittenLayout.slabLen; omega
  have hsh : (KittenState.ofSlabAt E (scr.drop E.cap.k6Base)).ShapesOk E :=
    kittenShapesOk_ofSlabAt_eq hE hdrop
  have htk_len : (scr.take E.cap.k6Base).length = E.cap.k6Base := List.length_take_of_le hkb
  have hge : E.effFixed ≤ (scr.drop E.cap.k6Base).length := by
    rw [hdrop, ← kittenSub_slabLen_eq hE]; omega
  conv => lhs; rw [← List.take_append_drop E.cap.k6Base scr]
  rw [array_append, show (i32 : Ty).bytes = 4 from rfl, htk_len]
  change (array (t := i32) p (scr.take E.cap.k6Base) ⋆
    array (t := i32) (E.cap.kPtr p) (scr.drop E.cap.k6Base)) = _
  rw [← kittenToSlab_ofSlabAt hE hge, array_toSlab_eq_kittenMem hE hsh,
    kittenToSlab_ofSlabAt hE hge]

/-! ## 2. Pure Arithmetic & Clamping Helpers -/

public theorem k2i_minScr_of_maxV_pos {cap : Nat} (hpos : kittenMaxVars cap ≠ 0) :
    kittenMinScr ≤ cap := by
  unfold kittenMaxVars kittenMinScr at *; split at hpos <;> simp_all

public theorem k2i_maxV_pos {cap : Nat} (hge : kittenMinScr ≤ cap) :
    0 < kittenMaxVars cap := by
  have := (kittenMaxVars_bounds hge).1; omega

public theorem k2i_maxV_le (cap : Nat) : kittenMaxVars cap ≤ 8192 := by
  unfold kittenMaxVars kittenMaxVCap
  split
  · omega
  · split
    · decide
    · dsimp only; exact Nat.max_le.mpr ⟨by decide, Nat.min_le_left 8192 _⟩

public theorem k2i_shl1_toNat (x : BitVec 32) (hx : x.toNat < 2 ^ 31) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  grind

public theorem k2i_shl1_bv32 (x : BitVec 32) (hx : x.toNat < 2 ^ 31) :
    (x <<< (1#32 : BitVec 32)).toNat = 2 * x.toNat := by
  grind

public theorem k2i_max_orig_eq {E : KittenSub} (hE : E.Valid) :
    E.cap.mv32 * 3#32 = BitVec.ofNat 32 E.maxOrig := by
  have hm := hE.1.2.1; have := kittenLayout_mv32_toNat hE.1
  unfold KittenSub.maxOrig KittenLayout.maxOrig; grind

public theorem k2i_mc_clamp_gt {E : KittenSub} (hE : E.Valid)
    (hgt : (E.cap.mv32 <<< (2 : Nat)).toNat < (E.mv32 <<< (3 : Nat)).toNat) :
    E.cap.mv32 <<< (2 : Nat) = E.mc32 := by
  have := kittenSub_effV_bounds hE; have := hE.1.2.1
  have := kittenSub_mv32_toNat hE; have := kittenLayout_mv32_toNat hE.1
  have := kittenSub_mc32_toNat hE; unfold KittenSub.maxCl at *; grind

public theorem k2i_mc_clamp_le {E : KittenSub} (hE : E.Valid)
    (hle : ¬ (E.cap.mv32 <<< (2 : Nat)).toNat < (E.mv32 <<< (3 : Nat)).toNat) :
    E.mv32 <<< (3 : Nat) = E.mc32 := by
  have := kittenSub_effV_bounds hE; have := hE.1.2.1
  have := kittenSub_mv32_toNat hE; have := kittenLayout_mv32_toNat hE.1
  have := kittenSub_mc32_toNat hE; unfold KittenSub.maxCl at *; grind

public theorem k2i_acap_eq {E : KittenSub} (hE : E.Valid) {cap : BitVec 64}
    (hlen : E.cap.scrLen = cap.toNat) :
    ((cap -
      ((((((1280#32 + (E.cap.mv32 <<< (1#32 : BitVec 32))) + 32#32) + 15#32 * E.mv32) +
        (E.mv32 >>> (1#32 : BitVec 32))) + 6#32 * E.mc32).setWidth 64)).setWidth 32) =
      BitVec.ofNat 32 E.acap := by
  have := hE.1.2.1; have := kittenSub_effV_bounds hE
  have := kittenSub_maxCl_bounds hE; have := kittenSub_acap_bounds hE
  have := kittenSub_slabLen_eq hE; have := kittenLayout_mv32_toNat hE.1
  have := kittenSub_mv32_toNat hE; have := kittenSub_mc32_toNat hE
  unfold KittenLayout.scrLen KittenLayout.slabLen KittenLayout.k6Base KittenSub.effFixed
    dimacsBound at *
  grind

public theorem k2i_bv_succ (i : Nat) (h : i + 1 < 2 ^ 32) :
    (BitVec.ofNat 32 i + 1#32 : BitVec 32) = BitVec.ofNat 32 (i + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt h]

public theorem k2i_arr_step {α : Type} (arr : List α) {n : Nat} (hlen : arr.length = n)
    (i : Nat) (hi : i < n) (v : α) (hv : ∀ j < i, arr[j]? = some v) :
    ∀ j < i + 1, (arr.set i v)[j]? = some v := fun j hj => by
  by_cases hji : j = i
  · subst hji; rw [List.getElem?_set_self (by omega)]
  · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hv j (by omega)

/-! ## 3. Pure `KittenInitFullPost` Assembly -/

private theorem k2i_getD_some {α : Type} {xs : List α} {i : Nat} {d x : α}
    (hi : i < xs.length) (h : xs[i]?.getD d = x) : xs[i]? = some x := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [List.getElem?_eq_getElem hi, h]

public theorem k2i_finish_inv_hwm {E : KittenSub} (hE : E.Valid)
    {ks0_raw ks0 ks' : KittenState} {prev_mv hw nv lim : BitVec 32}
    (hsh0 : ks0.ShapesOk E) (hsh' : ks'.ShapesOk E)
    (hprev_raw : ks0_raw.max_v = prev_mv)
    (hprev_eq : prev_mv = E.mv32 → ks0 = ks0_raw)
    (hnv_le : nv.toNat ≤ E.effV)
    (hlim_eq : lim = if nv = E.mv32 ∧ prev_mv = E.mv32 ∧ hw.ult E.mv32 then hw else nv)
    (hhwm0 : KittenHwmClean E.cap hw ks0_raw)
    (e_nv : ks'.nv = nv) (e_nc : ks'.nc = 0#32) (e_lvl : ks'.lvl = 0#32)
    (e_prop : ks'.prop = 0#32) (e_te : ks'.trl_end = 0#32) (e_un : ks'.unass = nv)
    (e_ac : ks'.acap = BitVec.ofNat 32 E.acap) (e_mv : ks'.max_v = E.mv32)
    (e_mo : ks'.max_orig = BitVec.ofNat 32 E.maxOrig) (e_mc : ks'.max_cl = E.mc32)
    (e_al : ks'.alen = 0#32) (e_in : ks'.incons = 0#32) (e_na : ks'.nassump = 0#32)
    (e_nk : ks'.nkl = 0#32) (e_nn : ks'.nana = 0#32)
    (e_fc : ks'.hdrTail[1]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (e_nu : ks'.hdrTail[4]?.getD 0#32 = 0#32)
    (hlvl_p : ∀ v < lim.toNat, ks'.lvlArr[v]? = some 0#32)
    (hlvl_t : ∀ v, lim.toNat ≤ v → v < E.effV → ks'.lvlArr[v]? = ks0.lvlArr[v]?)
    (hrsn_p : ∀ v < lim.toNat, ks'.rsn[v]? = some 0xFFFFFFFF#32)
    (hrsn_t : ∀ v, lim.toNat ≤ v → v < E.effV → ks'.rsn[v]? = ks0.rsn[v]?)
    (hfl_p : ∀ v < lim.toNat, ks'.flags[v]? = some 0#32)
    (hfl_t : ∀ v, lim.toNat ≤ v → v < E.effV → ks'.flags[v]? = ks0.flags[v]?)
    (hval_p : ∀ l < 2 * lim.toNat, ks'.vals[l]? = some 0#8)
    (hval_t : ∀ l, 2 * lim.toNat ≤ l → l < 2 * E.effV → ks'.vals[l]? = ks0.vals[l]?)
    (hwh_p : ∀ l < 2 * lim.toNat, ks'.whead[l]? = some 0xFFFFFFFF#32)
    (hwh_t : ∀ l, 2 * lim.toNat ≤ l → l < 2 * E.effV → ks'.whead[l]? = ks0.whead[l]?)
    (hwt_p : ∀ l < 2 * lim.toNat, ks'.wtail[l]? = some 0xFFFFFFFF#32)
    (hwt_t : ∀ l, 2 * lim.toNat ≤ l → l < 2 * E.effV → ks'.wtail[l]? = ks0.wtail[l]?) :
    (∀ P, KittenInv E.cap P ks') ∧ KittenTrailSynced ks' ∧
    KittenHwmClean E.cap
      (if nv = E.mv32 then 0#32 else if prev_mv ≠ E.mv32 then 0xFFFFFFFF#32
       else if hw.ult nv then nv else hw) ks' := by
  have hm := kittenSub_effV_bounds hE
  have hmv_toNat : E.mv32.toNat = E.effV := kittenSub_mv32_toNat hE
  have hult_iff : ∀ a b : BitVec 32, a.ult b = true ↔ a.toNat < b.toNat := fun a b =>
    decide_eq_true_iff
  have hclean0 : ∀ v, lim.toNat ≤ v → v < nv.toNat →
      ks0.lvlArr[v]? = some 0#32 ∧ ks0.rsn[v]? = some 0xFFFFFFFF#32 ∧
      ks0.flags[v]? = some 0#32 ∧ ks0.vals[2 * v]? = some 0#8 ∧
      ks0.vals[2 * v + 1]?.getD 0#8 = 0#8 ∧ ks0.whead[2 * v]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      ks0.whead[2 * v + 1]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      ks0.wtail[2 * v]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      ks0.wtail[2 * v + 1]?.getD 0#32 = 0xFFFFFFFF#32 := by
    intro v hlv hvnv; rw [hlim_eq] at hlv; split at hlv
    · rename_i hc
      rcases hhwm0 with rfl | ⟨_, _, _, _, hcl⟩
      · have hult_c : (0xFFFFFFFF#32 : BitVec 32).toNat < E.mv32.toNat := (hult_iff _ _).mp hc.2.2
        change 0xFFFFFFFF < E.mv32.toNat at hult_c; omega
      · have hks0_eq := hprev_eq hc.2.1
        have hvc := hcl v hlv (by rw [hprev_raw, hc.2.1, hmv_toNat]; omega)
        rw [← hks0_eq] at hvc
        exact ⟨k2i_getD_some (by rw [hsh0.lvlArr_len]; omega) hvc.1,
          k2i_getD_some (by rw [hsh0.rsn_len]; omega) hvc.2.1,
          k2i_getD_some (by rw [hsh0.flags_len]; omega) hvc.2.2.1,
          k2i_getD_some (by rw [hsh0.vals_len]; omega) hvc.2.2.2.1,
          hvc.2.2.2.2.1, hvc.2.2.2.2.2.1, hvc.2.2.2.2.2.2.1,
          hvc.2.2.2.2.2.2.2.1, hvc.2.2.2.2.2.2.2.2⟩
    · omega
  have hvars' : ∀ v < nv.toNat, ks'.lvlArr[v]? = some 0#32 ∧ ks'.rsn[v]? = some 0xFFFFFFFF#32 ∧
      ks'.flags[v]? = some 0#32 := fun v hv => by
    by_cases hvl : v < lim.toNat
    · exact ⟨hlvl_p v hvl, hrsn_p v hvl, hfl_p v hvl⟩
    · have hc := hclean0 v (by omega) hv
      rw [hlvl_t v (by omega) (by omega), hrsn_t v (by omega) (by omega),
        hfl_t v (by omega) (by omega)]
      exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
  have hlits' : ∀ l < 2 * nv.toNat, ks'.vals[l]? = some 0#8 ∧
      ks'.whead[l]? = some 0xFFFFFFFF#32 ∧ ks'.wtail[l]? = some 0xFFFFFFFF#32 := fun l hl => by
    by_cases hll : l < 2 * lim.toNat
    · exact ⟨hval_p l hll, hwh_p l hll, hwt_p l hll⟩
    · have hc := hclean0 (l / 2) (by omega) (by omega)
      rw [hval_t l (by omega) (by omega), hwh_t l (by omega) (by omega),
        hwt_t l (by omega) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one l with hm0 | hm1
      · rw [show l = 2 * (l / 2) by omega]
        exact ⟨hc.2.2.2.1, k2i_getD_some (by rw [hsh0.whead_len]; omega) hc.2.2.2.2.2.1,
          k2i_getD_some (by rw [hsh0.wtail_len]; omega) hc.2.2.2.2.2.2.2.1⟩
      · rw [show l = 2 * (l / 2) + 1 by omega]
        exact ⟨k2i_getD_some (by rw [hsh0.vals_len]; omega) hc.2.2.2.2.1,
          k2i_getD_some (by rw [hsh0.whead_len]; omega) hc.2.2.2.2.2.2.1,
          k2i_getD_some (by rw [hsh0.wtail_len]; omega) hc.2.2.2.2.2.2.2.2⟩
  have hinv := kittenInit_finish_inv hE hsh' hnv_le e_nv e_nc e_lvl e_prop e_te e_un e_ac e_mv
    e_mo e_mc e_al e_in e_na e_nk e_nn e_fc e_nu hvars' hlits'
  refine ⟨hinv.1, hinv.2, ?_⟩
  have hvalid' : 256 ≤ ks'.max_v.toNat ∧ ks'.max_v.toNat ≤ E.cap.maxV ∧ ks'.max_v.toNat % 2 = 0 :=
    by rw [e_mv, hmv_toNat]; exact hE.2
  by_cases hmv_eq : nv = E.mv32
  · simp only [hmv_eq, ↓reduceIte]
    refine Or.inr ⟨hvalid'.1, hvalid'.2.1, hvalid'.2.2, Nat.zero_le _, fun v _ hvL => ?_⟩
    rw [e_mv, hmv_toNat] at hvL
    have hv' := hvars' v (by rw [hmv_eq, hmv_toNat]; exact hvL)
    have hl0 := hlits' (2 * v) (by rw [hmv_eq, hmv_toNat]; omega)
    have hl1 := hlits' (2 * v + 1) (by rw [hmv_eq, hmv_toNat]; omega)
    simp [hv'.1, hv'.2.1, hv'.2.2, hl0.1, hl0.2.1, hl0.2.2, hl1.1, hl1.2.1, hl1.2.2]
  · simp only [hmv_eq, ↓reduceIte]
    split
    · exact Or.inl rfl
    · rename_i hprev_ne
      have hpm : prev_mv = E.mv32 := Classical.not_not.mp hprev_ne
      have hks0_eq := hprev_eq hpm
      have hlim_nv : lim = nv := by rw [hlim_eq]; simp [hmv_eq]
      rcases hhwm0 with rfl | ⟨_, _, _, hwle, hcl⟩
      · have hno : (0xFFFFFFFF#32 : BitVec 32).ult nv = false :=
          Bool.eq_false_iff.mpr fun h => by
            have := (hult_iff _ _).mp h; change 0xFFFFFFFF < nv.toNat at this; omega
        simp only [hno, Bool.false_eq_true, ↓reduceIte]; exact Or.inl rfl
      · rw [hprev_raw, hpm, hmv_toNat] at hwle
        by_cases hult : hw.ult nv = true
        · simp only [hult, ↓reduceIte]
          refine Or.inr ⟨hvalid'.1, hvalid'.2.1, hvalid'.2.2,
            by rw [e_mv, hmv_toNat]; exact hnv_le, fun v hvL hvm => ?_⟩
          rw [e_mv, hmv_toNat] at hvm
          rw [hlvl_t v (by rw [hlim_nv]; omega) hvm,
            hrsn_t v (by rw [hlim_nv]; omega) hvm,
            hfl_t v (by rw [hlim_nv]; omega) hvm,
            hval_t (2 * v) (by rw [hlim_nv]; omega) (by omega),
            hval_t (2 * v + 1) (by rw [hlim_nv]; omega) (by omega),
            hwh_t (2 * v) (by rw [hlim_nv]; omega) (by omega),
            hwh_t (2 * v + 1) (by rw [hlim_nv]; omega) (by omega),
            hwt_t (2 * v) (by rw [hlim_nv]; omega) (by omega),
            hwt_t (2 * v + 1) (by rw [hlim_nv]; omega) (by omega), hks0_eq]
          exact hcl v (by have := (hult_iff _ _).mp hult; omega)
            (by rw [hprev_raw, hpm, hmv_toNat]; exact hvm)
        · simp only [hult, Bool.false_eq_true, ↓reduceIte]
          have hle_hw : nv.toNat ≤ hw.toNat :=
            Nat.le_of_not_lt fun h => hult ((hult_iff _ _).mpr h)
          refine Or.inr ⟨hvalid'.1, hvalid'.2.1, hvalid'.2.2,
            by rw [e_mv, hmv_toNat]; exact hwle, fun v hvL hvm => ?_⟩
          rw [e_mv, hmv_toNat] at hvm
          have hlv_le : lim.toNat ≤ v := by rw [hlim_nv]; exact Nat.le_trans hle_hw hvL
          rw [hlvl_t v hlv_le hvm, hrsn_t v hlv_le hvm, hfl_t v hlv_le hvm,
            hval_t (2 * v) (by omega) (by omega),
            hval_t (2 * v + 1) (by omega) (by omega),
            hwh_t (2 * v) (by omega) (by omega),
            hwh_t (2 * v + 1) (by omega) (by omega),
            hwt_t (2 * v) (by omega) (by omega),
            hwt_t (2 * v + 1) (by omega) (by omega), hks0_eq]
          exact hcl v hvL (by rw [hprev_raw, hpm, hmv_toNat]; exact hvm)

public theorem k2i_build_full_post {h : FullHdr} {E : KittenSub} {ks' : KittenState}
    {nv prev_mv hw : BitVec 32} {gu scr gu' : List (BitVec 32)}
    (hE : E.Valid) (hEcap : E.cap = kittenLayoutOfCap h.scratch_cap.toNat)
    (hge : kittenMinScr ≤ h.scratch_cap.toNat)
    (hscr_len : scr.length = h.scratch_cap.toNat)
    (hsh' : ks'.ShapesOk E)
    (hinvF : ∀ P, KittenInv E.cap P ks') (hsyncF : KittenTrailSynced ks')
    (hhwmF : KittenHwmClean E.cap
      (if nv = E.mv32 then 0#32 else if prev_mv ≠ E.mv32 then 0xFFFFFFFF#32
       else if hw.ult nv then nv else hw) ks')
    (e_nv : ks'.nv = nv) (e_nc : ks'.nc = 0#32) (e_lvl : ks'.lvl = 0#32)
    (e_prop : ks'.prop = 0#32) (e_te : ks'.trl_end = 0#32) (e_un : ks'.unass = nv)
    (e_in : ks'.incons = 0#32) (e_na : ks'.nassump = 0#32) (e_st : ks'.status = 0#32)
    (e_op : ks'.openCnt = 0#32) (e_mv : ks'.max_v = E.mv32) (e_nq : ks'.neq = 0#32)
    (hgu'_len : gu'.length = 64)
    (hgu_other : ∀ i < 64, i ≠ 5 → i ≠ 33 → gu'[i]? = gu[i]?)
    (hgu5_zero : gu'[5]? = some 0#32)
    (hgu33_eq : gu'[33]? = some
      (if nv = E.mv32 then 0#32 else if prev_mv ≠ E.mv32 then 0xFFFFFFFF#32
       else if hw.ult nv then nv else hw)) :
    KittenInitFullPost h nv gu scr gu' (scr.take E.cap.k6Base ++ kittenToSlab ks') := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hEcapL : E.cap = L := hEcap
  let scr' := scr.take E.cap.k6Base ++ kittenToSlab ks'
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hge
  have hkb_le : E.cap.k6Base ≤ scr.length := by
    rw [hscr_len, ← hL_scr, ← hEcapL]; unfold KittenLayout.scrLen; omega
  have htk_len : (scr.take E.cap.k6Base).length = E.cap.k6Base := List.length_take_of_le hkb_le
  have hscr'_len : scr'.length = h.scratch_cap.toNat := by
    dsimp only [scr']
    rw [List.length_append, htk_len, kittenToSlab_length hE hsh', hEcapL]
    unfold KittenLayout.scrLen at hL_scr; unfold KittenLayout.slabLen; omega
  have hpref : ∀ i < L.k6Base, scr'[i]? = scr[i]? := fun i hi => by
    rw [← hEcapL] at hi
    rw [List.getElem?_append_left (by rw [htk_len]; exact hi), List.getElem?_take_of_lt hi]
  have hof : kittenStateOfScratch L scr' = ks' := by
    unfold kittenStateOfScratch scr'
    have hdrop : (scr.take E.cap.k6Base ++ kittenToSlab ks').drop L.k6Base = kittenToSlab ks' := by
      rw [← hEcapL, List.drop_append_of_le_length (by rw [htk_len]; exact Nat.le_refl _)]; simp
    rw [hdrop, ← hEcapL]
    exact kittenOfSlab_toSlab hE hsh' e_mv
  have hgu33_mv : nv.toNat = (kittenStateOfScratch L scr').max_v.toNat →
      gu'[33]? = some 0#32 := fun h => by
    rw [hof, e_mv] at h; simpa [BitVec.eq_of_toNat_eq h] using hgu33_eq
  have hhwm_lt : nv.toNat < (kittenStateOfScratch L scr').max_v.toNat →
      gu'[33]? = some 0xFFFFFFFF#32 ∨ nv.toNat ≤ (gu'[33]?.getD 0#32).toNat := fun hlt => by
    rw [hof, e_mv] at hlt
    have hne : nv ≠ E.mv32 := fun heq => Nat.ne_of_lt hlt (by rw [heq])
    rw [hgu33_eq]; simp only [hne, ↓reduceIte]
    by_cases hpn : prev_mv ≠ E.mv32
    · left; simp [hpn]
    · simp only [hpn, ↓reduceIte]; split
      · right; simp
      · rename_i hnult
        have hle_nv : nv.toNat ≤ hw.toNat := Nat.le_of_not_lt fun h => hnult (decide_eq_true h)
        by_cases hff : hw = 0xFFFFFFFF#32
        · left; simp [hff]
        · right; simp; omega
  exact
    { gu_len := hgu'_len
      scr_len := hscr'_len
      prefix_eq := hpref
      gu_other := hgu_other
      gu5_zero := hgu5_zero
      hw_eq_max := hgu33_mv
      hw_lt_max := hhwm_lt
      hwmClean := by rw [hof, hgu33_eq, Option.getD_some, ← hEcap]; exact hhwmF
      inv := fun P => by rw [hof, ← hEcap]; exact hinvF P
      sync := by rw [hof]; exact hsyncF
      nv_eq := by rw [hof]; exact e_nv
      nc_eq := by rw [hof]; exact e_nc
      lvl_eq := by rw [hof]; exact e_lvl
      prop_eq := by rw [hof]; exact e_prop
      te_eq := by rw [hof]; exact e_te
      unass_eq := by rw [hof]; exact e_un
      incons_eq := by rw [hof]; exact e_in
      nassump_eq := by rw [hof]; exact e_na
      status_eq := by rw [hof]; exact e_st
      open_eq := by rw [hof]; exact e_op
      neq_eq := by rw [hof]; exact e_nq }

/-! ## 4. Reusable FrameCalc Loop Lemmas -/

/-- Generic `while (i < lim) { arr[i] = val; i++; }` loop on `array (t := i32) ptr xs ⋆ R`. -/
public theorem k2i_fill_i32_loop {Γ : Env} {Q : Post []} {X : XPost}
    {ptr : BitVec 64} {xs : List (BitVec 32)} {limArg valArg : Arg Val i32}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Tup Val [i32] → Expr Val Cont []}
    (hlim : (Arg.val limArg).toNat ≤ xs.length) (hlim_b : (Arg.val limArg).toNat < 2 ^ 31)
    (hm : (array (t := i32) ptr xs ⋆ R) m)
    (hcont : ∀ (xs' : List (BitVec 32)) (m' : Mem 64),
      xs'.length = xs.length →
      (∀ j < (Arg.val limArg).toNat, xs'[j]? = some (Arg.val valArg)) →
      (∀ j, (Arg.val limArg).toNat ≤ j → j < xs.length → xs'[j]? = xs[j]?) →
      (array (t := i32) ptr xs' ⋆ R) m' →
      wp Γ Q X (cont (Arg.val limArg, ())) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p.fst, limArg, ()) }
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
                        Expr.store (t := i32) valArg (Arg.var a.fst)
                          (Expr.let_
                            { sig := [i32, i32], code := OpCode.add i32,
                              args := (Arg.var p.fst, Arg.imm 1, ()) }
                            fun n =>
                            Expr.jump Js.fst (Arg.var n.fst, ())))
                  (cont p))
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  cases limArg with
  | var lim | imm lim =>
  cases valArg with
  | var val | imm val =>
  all_goals (
    dsimp only [Arg.val] at hlim hlim_b hcont
    refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32))
      (fun st => (BitVec.ofNat 32 st.1, ())) (fun st => lim.toNat - st.1)
      (fun st m' => st.1 ≤ lim.toNat ∧ st.2.length = xs.length ∧
        (∀ j < st.1, st.2[j]? = some val) ∧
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
                exact ih (i + 1, arr.set i val) _ (by omega)
                  ⟨by omega, by rw [List.length_set, hlen],
                    k2i_arr_step arr hlen i (by omega) val hpref,
                    fun j hj1 hj2 => by
                      rw [List.getElem?_set_ne (by omega)]; exact htail j (by omega) hj2,
                    hm1⟩
        · ftactic =>
            have hi_eq : i = lim.toNat := by
              have hc : ¬ (BitVec.ofNat 32 i).toNat < lim.toNat := by assumption
              rw [hbi] at hc; omega
            subst hi_eq
            rw [show BitVec.ofNat 32 lim.toNat = lim from BitVec.eq_of_toNat_eq (by simp)]
            exact hcont arr m' hlen hpref htail hm')

/-- Compact right-associated 10-array mutable heap view for `kitten_init`. -/
@[expose, reducible] public def K2InitMem (E : KittenSub) (kPtr : BitVec 64)
    (hdr lvl rsn qp qn qst fl : List (BitVec 32)) (vals : List (BitVec 8))
    (wh wt : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr hdr ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) rsn ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) qp ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) qn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) qst ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) fl ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) wh ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) wt ⋆ R)))))))))

/-- Generic `while (i < lim) { a[i] = val; b[i] = val; i++; }` loop for `whead` + `wtail`. -/
public theorem k2i_fill_pair_i32_loop {Γ : Env} {Q : Post []} {X : XPost}
    {ptrA ptrB : BitVec 64} {xsA xsB : List (BitVec 32)} {lim val : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Tup Val [i32] → Expr Val Cont []}
    (hlimA : lim.toNat ≤ xsA.length) (hlimB : lim.toNat ≤ xsB.length)
    (hlim_b : lim.toNat < 2 ^ 31)
    (hm : (array (t := i32) ptrA xsA ⋆ (array (t := i32) ptrB xsB ⋆ R)) m)
    (hcont : ∀ (xsA' xsB' : List (BitVec 32)) (m' : Mem 64),
      xsA'.length = xsA.length → xsB'.length = xsB.length →
      (∀ j < lim.toNat, xsA'[j]? = some val) →
      (∀ j, lim.toNat ≤ j → j < xsA.length → xsA'[j]? = xsA[j]?) →
      (∀ j < lim.toNat, xsB'[j]? = some val) →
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
                        Expr.store (t := i32) (Arg.imm val) (Arg.var a.fst)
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
                                Expr.store (t := i32) (Arg.imm val) (Arg.var b.fst)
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
      (∀ j < st.1, st.2.1[j]? = some val) ∧
      (∀ j, st.1 ≤ j → j < xsA.length → st.2.1[j]? = xsA[j]?) ∧
      (∀ j < st.1, st.2.2[j]? = some val) ∧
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
              exact ih (i + 1, a.set i val, b.set i val) _ (by omega)
                ⟨by omega, by rw [List.length_set, hlenA], by rw [List.length_set, hlenB],
                  k2i_arr_step a hlenA i (by omega) val hprefA,
                  fun j hj1 hj2 => by
                    rw [List.getElem?_set_ne (by omega)]; exact htailA j (by omega) hj2,
                  k2i_arr_step b hlenB i (by omega) val hprefB,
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

/-- Generic `while (i < lim) { arr[i] = (u8)0; i++; }` loop on `array (t := i8) ptr xs ⋆ R`. -/
public theorem k2i_fill_i8_zero_loop {Γ : Env} {Q : Post []} {X : XPost}
    {ptr : BitVec 64} {xs : List (BitVec 8)} {lim : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Tup Val [i32] → Expr Val Cont []}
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

/-- Generic `while (i < lim) { arr[i] = i ± rhs; i = i + 1u; }` loop preserving `arr.length`
(used for `qst[i] = i + 1u`, `qnext[i] = i + 1u`, and `qprev[i] = i - 1u`). -/
public theorem k2i_ramp_i32_loop {Γ : Env} {Q : Post []} {X : XPost}
    {ptr : BitVec 64} {xs : List (BitVec 32)} {i0 lim : BitVec 32}
    {op : OpCode [i32, i32] [i32]} {rhs : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Tup Val [i32] → Expr Val Cont []}
    (hop : op = OpCode.add i32 ∨ op = OpCode.sub i32)
    (hi0 : i0.toNat ≤ lim.toNat) (hlim : lim.toNat ≤ xs.length) (hlim_b : lim.toNat < 2 ^ 31)
    (hm : (array (t := i32) ptr xs ⋆ R) m)
    (hcont : ∀ (xs' : List (BitVec 32)) (m' : Mem 64),
      xs'.length = xs.length → (array (t := i32) ptr xs' ⋆ R) m' →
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
                        Expr.let_
                          { sig := [i32, i32], code := op,
                            args := (Arg.var p.fst, Arg.imm rhs, ()) }
                          fun v =>
                          Expr.store (t := i32) (Arg.var v.fst) (Arg.var a.fst)
                            (Expr.let_
                              { sig := [i32, i32], code := OpCode.add i32,
                                args := (Arg.var p.fst, Arg.imm 1, ()) }
                              fun n =>
                              Expr.jump Js.fst (Arg.var n.fst, ())))
                  (cont p))
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm i0, ()))) m := by
  refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32))
    (fun st => (BitVec.ofNat 32 st.1, ())) (fun st => lim.toNat - st.1)
    (fun st m' => st.1 ≤ lim.toNat ∧ st.2.length = xs.length ∧
      (array (t := i32) ptr st.2 ⋆ R) m') ?_ ?_
  · intro J hJ
    exact wp_jump_state (proj := fun st : Nat × List (BitVec 32) => (BitVec.ofNat 32 st.1, ()))
      (i0.toNat, xs) (by simp) (hJ (i0.toNat, xs) m ⟨hi0, rfl, hm⟩)
  · rintro J ⟨i, arr⟩ m' ⟨hi_le, hlen, hm'⟩ ih
    dsimp only at hi_le hlen hm' ih ⊢
    rw [Blocks.get_here]
    have hbi : (BitVec.ofNat 32 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rcases hop with rfl | rfl <;> (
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
                exact ih (i + 1, arr.set i _) _ (by omega)
                  ⟨by omega, by rw [List.length_set, hlen], hm1⟩
        · ftactic =>
            have hi_eq : i = lim.toNat := by
              have hc : ¬ (BitVec.ofNat 32 i).toNat < lim.toNat := by assumption
              rw [hbi] at hc; omega
            subst hi_eq
            rw [show BitVec.ofNat 32 lim.toNat = lim from BitVec.eq_of_toNat_eq (by simp)]
            exact hcont arr m' hlen hm')

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
