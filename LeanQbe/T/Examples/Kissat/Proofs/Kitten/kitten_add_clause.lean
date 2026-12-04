/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_watch_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1FlipHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Watch
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kitten_add_clause` (`Proofs.Kitten.kitten_add_clause`)

Proves `kitten_add_clause_full_wp` (full `FullMem`-free contract covering `glue_used[33]` HWM
tracking, prefix preservation, `KittenLitsBounded`, and `sz ≥ 2` preservation) and derives
`kitten_add_clause_wp` against `Spec.Kitten.kittenAddClauseSpec` under
`set_option framecalc.check true` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Compact `K2AddMem` View & Pure HWM / Postcondition Helpers -/

private def kittenAddRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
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
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kittenInterleave ks.wnext ks.wblit)

private def K2AddMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (Rfr : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
  (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
  (kittenAddRest E kPtr ks ⋆ Rfr)))))

private theorem kittenMem_eq_add_fr (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (Rfr : Mem 64 → Prop) :
    (kittenMem E kPtr ks ⋆ Rfr) = K2AddMem E kPtr ks Rfr := by
  unfold kittenMem K2AddMem kittenAddRest
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem k2_sep_rot8 {a b c d e f g h : Mem 64 → Prop} {m : Mem 64}
    (hm : (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ h))))))) m) :
    (g ⋆ (e ⋆ (a ⋆ (b ⋆ (c ⋆ (d ⋆ (f ⋆ h))))))) m :=
  sep_cast hm (by ac_rfl)

private theorem k2_sep_rot7_g {a b c d e f g h : Mem 64 → Prop} {m : Mem 64}
    (hm : (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ h))))))) m) :
    (g ⋆ (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ h))))))) m :=
  sep_cast hm (by ac_rfl)

private theorem k2_sep_unrot7_g {a b c d e f g h : Mem 64 → Prop} {m : Mem 64}
    (hm : (g ⋆ (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ h))))))) m) :
    (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (f ⋆ (g ⋆ h))))))) m :=
  sep_cast hm (by ac_rfl)

private theorem k2_add_unfold_mem {E : KittenSub} {kPtr lits_ptr : BitVec 64}
    {ks : KittenState} {xs : List (BitVec 32)} {Rother : Mem 64 → Prop} {m : Mem 64}
    (hm : (kittenMem E kPtr ks ⋆ (array (t := i32) lits_ptr xs ⋆ Rother)) m) :
    (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
      (kittenAddRest E kPtr ks ⋆ (array (t := i32) lits_ptr xs ⋆ Rother))))))) m :=
  Eq.mp (congrFun (kittenMem_eq_add_fr E kPtr ks (array (t := i32) lits_ptr xs ⋆ Rother)) m) hm

private theorem k2_add_ptr_clOff_c0 (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64
      ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> OfNat.ofNat 1) +
        (E.mc32 <<< OfNat.ofNat 2)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have := kittenSub_mv32_toNat hE; have := kittenSub_mc32_toNat hE
  unfold KittenSub.oClOff KittenSub.oWLink; grind

private theorem k2_hdr_set_incons (ks : KittenState) {pk : List (BitVec 32)}
    (h1 : pk = (kittenHdrWords ks).set (24 / 4) 1#32) :
    pk = kittenHdrWords { ks with incons := 1#32 } := by subst h1; rfl

private theorem k2_hdr_set_alen_nc_add (ks : KittenState) (al' nc' : BitVec 32)
    {pk1 pk2 : List (BitVec 32)}
    (h1 : pk1 = (kittenHdrWords ks).set (52 / 4) al')
    (h2 : pk2 = pk1.set (4 / 4) nc') :
    pk2 = kittenHdrWords { ks with alen := al', nc := nc' } := by subst h2 h1; rfl

private theorem k2_add_incons_cast {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {pk : List (BitVec 32)} {Rfr : Mem 64 → Prop} {m : Mem 64}
    (hpk : pk = kittenHdrWords { ks with incons := 1#32 })
    (hm : (array (t := i32) kPtr pk ⋆
      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
      (kittenAddRest E kPtr ks ⋆ Rfr)))))) m) :
    (kittenMem E kPtr { ks with incons := 1#32 } ⋆ Rfr) m := by
  rw [kittenMem_eq_add_fr]; dsimp only [K2AddMem]; rw [← hpk]; exact hm

private theorem k2_add_ge2_cast {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {ar : List (BitVec 32)} {sz : BitVec 32} {pk pco pcs : List (BitVec 32)}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (hpk : pk = kittenHdrWords { ks with alen := ks.alen + sz, nc := ks.nc + 1#32 })
    (hco : pco = ks.clOff.set ks.nc.toNat ks.alen)
    (hcs : pcs = ks.clSz.set ks.nc.toNat sz)
    (hm : (array (t := i32) kPtr pk ⋆
      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) pco ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) pcs ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆
      (kittenAddRest E kPtr ks ⋆ Rfr)))))) m) :
    (kittenMem E kPtr { ks with
      arena := ar, alen := ks.alen + sz,
      clOff := ks.clOff.set ks.nc.toNat ks.alen,
      clSz := ks.clSz.set ks.nc.toNat sz, nc := ks.nc + 1#32 } ⋆ Rfr) m := by
  rw [kittenMem_eq_add_fr]; dsimp only [K2AddMem]
  have hpk' : pk = kittenHdrWords { ks with
      arena := ar, alen := ks.alen + sz,
      clOff := ks.clOff.set ks.nc.toNat ks.alen,
      clSz := ks.clSz.set ks.nc.toNat sz, nc := ks.nc + 1#32 } := hpk
  rw [← hpk', ← hco, ← hcs]; exact hm

private theorem k2_hwm_clean_of_range {L : KittenLayout} {hw0 hw' : BitVec 32}
    {ks ks' : KittenState} (hhwm : KittenHwmClean L hw0 ks) (hmv_eq : ks'.max_v = ks.max_v)
    (hfin : hw0 = 0xFFFFFFFF#32 ∧ hw' = 0xFFFFFFFF#32 ∨
      (hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw'.toNat ∧ hw'.toNat ≤ ks.max_v.toNat ∧
        ∀ v, hw'.toNat ≤ v → v < ks.max_v.toNat →
          ks'.lvlArr[v]? = ks.lvlArr[v]? ∧ ks'.rsn[v]? = ks.rsn[v]? ∧
          ks'.flags[v]? = ks.flags[v]? ∧ ks'.vals[2 * v]? = ks.vals[2 * v]? ∧
          ks'.vals[2 * v + 1]? = ks.vals[2 * v + 1]? ∧
          ks'.whead[2 * v]? = ks.whead[2 * v]? ∧
          ks'.whead[2 * v + 1]? = ks.whead[2 * v + 1]?)) :
    KittenHwmClean L hw' ks' := by
  rcases hfin with ⟨rfl, rfl⟩ | ⟨hne, hle1, hle2, heq⟩
  · exact Or.inl rfl
  · rcases hhwm with rfl | ⟨h1, h2, h3, _, hcl⟩
    · exact absurd rfl hne
    · refine Or.inr ⟨hmv_eq ▸ h1, hmv_eq ▸ h2, hmv_eq ▸ h3, hmv_eq ▸ hle2, fun v hvw hvm => ?_⟩
      rw [hmv_eq] at hvm
      have ha := heq v hvw hvm; have hc := hcl v (Nat.le_trans hle1 hvw) hvm
      rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2]
      exact hc

private theorem k2_hwm_eq_of_ticks_watch {ks : KittenState} (tk cid l0 l1 : BitVec 32)
    {hw : Nat} (hl0 : l0.toNat / 2 < hw) (hl1 : l1.toNat / 2 < hw) :
    let st := kittenWatchStep { ks with ticks := tk } cid l0 l1
    ∀ v, hw ≤ v → v < ks.max_v.toNat →
      st.lvlArr[v]? = ks.lvlArr[v]? ∧ st.rsn[v]? = ks.rsn[v]? ∧
      st.flags[v]? = ks.flags[v]? ∧ st.vals[2 * v]? = ks.vals[2 * v]? ∧
      st.vals[2 * v + 1]? = ks.vals[2 * v + 1]? ∧ st.whead[2 * v]? = ks.whead[2 * v]? ∧
      st.whead[2 * v + 1]? = ks.whead[2 * v + 1]? := fun v hv _ => by
  dsimp only [kittenWatchStep, kittenWatchStep0]
  exact ⟨rfl, rfl, rfl, rfl, rfl,
    by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
    by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]⟩

private theorem k2_hwm_eq_of_assign {ks : KittenState} {lit rsn : BitVec 32}
    {hw : Nat} (hlit : lit.toNat / 2 < hw) :
    let st := kittenAssignStep ks lit rsn
    ∀ v, hw ≤ v → v < ks.max_v.toNat →
      st.lvlArr[v]? = ks.lvlArr[v]? ∧ st.rsn[v]? = ks.rsn[v]? ∧
      st.flags[v]? = ks.flags[v]? ∧ st.vals[2 * v]? = ks.vals[2 * v]? ∧
      st.vals[2 * v + 1]? = ks.vals[2 * v + 1]? ∧ st.whead[2 * v]? = ks.whead[2 * v]? ∧
      st.whead[2 * v + 1]? = ks.whead[2 * v + 1]? := fun v hv _ => by
  have hdiv : (lit >>> 1).toNat = lit.toNat / 2 := k1_bv32_lshr_1 lit
  dsimp only [kittenAssignStep]; rw [hdiv, show (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 from by simp]
  rcases k1_nat_xor1_cases lit.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;>
    exact ⟨List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega),
      by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
      by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)], rfl, rfl⟩

private theorem k2_add_clause_hwm_id {L : KittenLayout} {ks : KittenState} {hw0 hw' : BitVec 32}
    {gu' : List (BitVec 32)} {sz : BitVec 32} {xs : List (BitVec 32)}
    (hgu'_33 : gu'[33]? = some hw') (hhwm0' : KittenHwmClean L hw0 ks)
    (hhwm_rel : hw0 = 0xFFFFFFFF#32 ∧ hw' = 0xFFFFFFFF#32 ∨
      hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw'.toNat ∧ hw'.toNat ≤ ks.max_v.toNat ∧
        ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw'.toNat) :
    KittenHwmClean L (gu'[33]?.getD 0#32) ks := by
  rw [hgu'_33, Option.getD_some]; refine k2_hwm_clean_of_range hhwm0' rfl ?_
  rcases hhwm_rel with ⟨h0, h1⟩ | ⟨h0, h1, h2, _⟩
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1, h2, fun v _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem k2_add_clause_sz1_bnd {E : KittenSub} (hE : E.Valid) {ks : KittenState}
    {xs : List (BitVec 32)} {sz : BitVec 32} (h0_xs : 0 < xs.length) (h0_sz : 0 < sz.toNat)
    (htrl_len : ks.trl.length = E.effV) (hte_lt : ks.trl_end.toNat < ks.nv.toNat)
    (hnv_le : ks.nv.toNat ≤ E.effV) :
    ∀ M, (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * M) →
      KittenLitsBounded M ks → (∀ l ∈ kittenTrailLits ks, l < 2 * M) →
      KittenLitsBounded M (kittenAssignStep ks xs[0] 0xFFFFFFFF#32) ∧
        (∀ l ∈ kittenTrailLits (kittenAssignStep ks xs[0] 0xFFFFFFFF#32), l < 2 * M) := by
  have := kittenSub_effV_bounds hE
  intro M hM hBM hTM; refine ⟨⟨hBM.1, hBM.2⟩, fun l hl => ?_⟩
  unfold kittenTrailLits at hl; rw [List.mem_map] at hl; obtain ⟨b, hb, rfl⟩ := hl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hi' : i < (ks.trl_end + 1#32).toNat :=
    Nat.lt_of_lt_of_le hi (by dsimp only [kittenAssignStep]; exact List.length_take_le _ _)
  have hte1 : (ks.trl_end + 1#32).toNat = ks.trl_end.toNat + 1 := by bv_omega
  simp only [List.getElem_take, kittenAssignStep]
  have htrl_lt : ks.trl_end.toNat < ks.trl.length := by rw [htrl_len]; omega
  by_cases hie : i = ks.trl_end.toNat
  · subst hie; rw [List.getElem_set_self (by rw [List.length_set]; exact htrl_lt)]
    have := hM 0 h0_sz; rwa [List.getElem?_eq_getElem h0_xs, Option.getD_some] at this
  · have hte1_lt : i < ks.trl_end.toNat := by rw [hte1] at hi'; omega
    rw [List.getElem_set_ne (by omega)]
    refine hTM _ (List.mem_map.mpr ⟨ks.trl[i]'(by omega), ?_, rfl⟩)
    rw [List.mem_iff_getElem]
    exact ⟨i, by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt htrl_lt)]; exact hte1_lt,
      by simp⟩

private abbrev k2AddStM (ks : KittenState) (ar : List (BitVec 32)) (sz : BitVec 32) : KittenState :=
  { ks with
    arena := ar, alen := ks.alen + sz,
    clOff := ks.clOff.set ks.nc.toNat ks.alen,
    clSz := ks.clSz.set ks.nc.toNat sz, nc := ks.nc + 1#32 }

private theorem k2_add_clause_ge2_post {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {ar xs gu' : List (BitVec 32)} {sz tk' hw0 hw' : BitVec 32}
    (hlvl0 : ks.lvl = 0#32) (hsz2 : 2 ≤ sz.toNat) (hxs0 : 0 < xs.length) (hxs1 : 1 < xs.length)
    (hgu'_33 : gu'[33]? = some hw') (hhwm0' : KittenHwmClean L hw0 ks)
    (hhwm_rel : hw0 = 0xFFFFFFFF#32 ∧ hw' = 0xFFFFFFFF#32 ∨
      hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw'.toNat ∧ hw'.toNat ≤ ks.max_v.toNat ∧
        ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw'.toNat)
    (hpres2 : KittenInv L P (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]) ∧
      KittenTrailSynced (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]) ∧
      (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]).lvl = ks.lvl ∧
      (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]).nv = ks.nv ∧
      (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]).nassump = ks.nassump ∧
      (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]).assump = ks.assump ∧
      (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]).trl_end = ks.trl_end ∧
      (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]).unass = ks.unass ∧
      (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]).incons = ks.incons ∧
      (∀ M, (∀ j < sz.toNat, (xs[j]?.getD 0#32).toNat < 2 * M) →
        KittenLitsBounded M ks →
        KittenLitsBounded M (kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]))) :
    let ksF := kittenWatchStep { k2AddStM ks ar sz with ticks := tk' } ks.nc xs[0] xs[1]
    KittenHwmClean L (gu'[33]?.getD 0#32) ksF ∧ KittenInv L P ksF ∧ KittenTrailSynced ksF ∧
      ksF.lvl = 0#32 ∧ ksF.nv = ks.nv ∧ ksF.nassump = ks.nassump ∧ ksF.assump = ks.assump ∧
      (2 ≤ sz.toNat → ksF.trl_end = ks.trl_end ∧ ksF.prop = ks.prop ∧
        ksF.unass = ks.unass ∧ ksF.incons = ks.incons) ∧
      (∀ M, (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * M) →
        KittenLitsBounded M ks → (∀ l ∈ kittenTrailLits ks, l < 2 * M) →
        KittenLitsBounded M ksF ∧ (∀ l ∈ kittenTrailLits ksF, l < 2 * M)) := by
  let ksW := kittenWatchStep (k2AddStM ks ar sz) ks.nc xs[0] xs[1]
  let ksF := kittenWatchStep { k2AddStM ks ar sz with ticks := tk' } ks.nc xs[0] xs[1]
  have hksF_eq : ksF = { ksW with ticks := tk' } := by
    dsimp only [ksF, ksW, k2AddStM, kittenWatchStep, kittenWatchStep0]
  have hhwmF : KittenHwmClean L (gu'[33]?.getD 0#32) ksF := by
    rw [hgu'_33, Option.getD_some]; refine k2_hwm_clean_of_range hhwm0' rfl ?_
    rcases hhwm_rel with ⟨h0, h1⟩ | ⟨h0, h1, h2, hlt⟩
    · exact Or.inl ⟨h0, h1⟩
    · have hx0 := hlt 0 (by omega); have hx1 := hlt 1 (by omega)
      rw [List.getElem?_eq_getElem hxs0, Option.getD_some] at hx0
      rw [List.getElem?_eq_getElem hxs1, Option.getD_some] at hx1
      refine Or.inr ⟨h0, h1, h2, fun v hvw hvm => ?_⟩
      exact k2_hwm_eq_of_ticks_watch (ks := ks) tk' ks.nc xs[0] xs[1]
        (by omega) (by omega) v hvw hvm
  refine ⟨hhwmF,
    by change KittenInv L P ksF; rw [hksF_eq]; exact kittenAddTicks_preserves_inv hpres2.1 tk',
    by change KittenTrailSynced ksF; rw [hksF_eq]; exact hpres2.2.1,
    by change ksF.lvl = 0#32; rw [hksF_eq]; exact hpres2.2.2.1.trans hlvl0,
    by change ksF.nv = ks.nv; rw [hksF_eq]; exact hpres2.2.2.2.1,
    by change ksF.nassump = ks.nassump; rw [hksF_eq]; exact hpres2.2.2.2.2.1,
    by change ksF.assump = ks.assump; rw [hksF_eq]; exact hpres2.2.2.2.2.2.1,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun M hM hBM hTM =>
      ⟨by change KittenLitsBounded M ksF; rw [hksF_eq]
          exact hpres2.2.2.2.2.2.2.2.2.2 M hM hBM,
       by simpa [ksF, k2AddStM, kittenTrailLits, kittenWatchStep, kittenWatchStep0] using hTM⟩⟩

private theorem k2_add_finish {P : (Nat → Bool) → Prop} {hp cap pScr pGu lits_ptr : BitVec 64}
    {hdrTail : List (BitVec 64)} {gu scr xs gu' : List (BitVec 32)} {sz hw0 hw' : BitVec 32}
    {R : Mem 64 → Prop} {Q : Post [.bool]}
    (hpre : KittenAddClauseFullPre P cap pScr pGu hdrTail gu scr xs sz)
    (hgu'_len : gu'.length = 64)
    (hgu_other : ∀ i < 64, i ≠ 33 → gu'[i]? = gu[i]?)
    (hgu'_33 : gu'[33]? = some hw')
    (hhw0 : hw0 = gu[33]'(by rw [hpre.gu_len]; decide))
    (hhwm_rel : hw0 = 0xFFFFFFFF#32 ∧ hw' = 0xFFFFFFFF#32 ∨
      hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw'.toNat ∧
        hw'.toNat ≤ (kittenStateOfScratch (kittenLayoutOfCap cap.toNat) scr).max_v.toNat ∧
        ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw'.toNat)
    (hQ : ∀ (ok : Bool) (gu' scr' : List (BitVec 32)) (m' : Mem 64),
      KittenAddClauseFullPost P cap gu scr xs gu' scr' sz ok →
      (array (t := i64) (hp + 32#64) hdrTail ⋆ array (t := i32) pScr scr' ⋆
        array (t := i32) pGu gu' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' →
      Q (ok, ()) m') :
    let L := kittenLayoutOfCap cap.toNat
    let ks := kittenStateOfScratch L scr
    let E := kittenSubOf L ks.max_v.toNat
    let Rfr := array (t := i32) pScr (scr.take L.k6Base) ⋆
      (array (t := i64) (hp + 32#64) hdrTail ⋆
        (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆ R)))
    ∀ (ok : Bool) (ks' : KittenState) {m' : Mem 64},
      (kittenMem E (L.kPtr pScr) ks' ⋆ Rfr) m' →
      KittenInv L P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      ks'.lvl = 0#32 → ks'.nv = ks.nv → ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      (ok = false → ks' = ks) →
      (2 ≤ sz.toNat → ks'.trl_end = ks.trl_end ∧ ks'.prop = ks.prop ∧
        ks'.unass = ks.unass ∧ ks'.incons = ks.incons) →
      KittenHwmClean L (gu'[33]?.getD 0#32) ks' →
      (∀ M, (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * M) →
        KittenLitsBounded M ks → (∀ l ∈ kittenTrailLits ks, l < 2 * M) →
        KittenLitsBounded M ks' ∧ (∀ l ∈ kittenTrailLits ks', l < 2 * M)) →
      Q (ok, ()) m' := by
  intro L ks E Rfr ok ks' m' hm' hinv' hmv' hsync' hlvl' hnv' hna' hass' hne' hge2' hhwm_st hbnd
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scr_lt
  have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
  have hEcap : E.cap = L := kittenSubOf_cap L ks.max_v.toNat
  have hsh' : ks'.ShapesOk E := kittenInv_shapes_at hE (by rw [hEcap]; exact hinv') hmv'
  have hL_scr : L.scrLen = cap.toNat := kittenLayoutOfCap_scrLen hpre.scr_ge
  have hkb_le : L.k6Base ≤ scr.length := by
    rw [hpre.scr_len, ← hL_scr]; unfold KittenLayout.scrLen; omega
  have htk_len : (scr.take L.k6Base).length = L.k6Base := List.length_take_of_le hkb_le
  let scr' := scr.take L.k6Base ++ kittenToSlab ks'
  have hscr'_len : scr'.length = cap.toNat := by
    dsimp only [scr']
    rw [List.length_append, htk_len, kittenToSlab_length hE hsh', hEcap]
    unfold KittenLayout.scrLen at hL_scr; unfold KittenLayout.slabLen; omega
  have hpref : ∀ i < L.k6Base, scr'[i]? = scr[i]? := fun i hi => by
    rw [List.getElem?_append_left (by rw [htk_len]; exact hi), List.getElem?_take_of_lt hi]
  have hof : kittenStateOfScratch L scr' = ks' := by
    unfold kittenStateOfScratch scr'
    have hdrop : (scr.take L.k6Base ++ kittenToSlab ks').drop L.k6Base = kittenToSlab ks' := by
      rw [List.drop_append_of_le_length (by rw [htk_len]; exact Nat.le_refl _)]; simp
    rw [hdrop, ← hEcap]; exact kittenOfSlab_toSlab hE hsh' hmv'
  have hm_arr : (array (t := i64) (hp + 32#64) hdrTail ⋆ array (t := i32) pScr scr' ⋆
      array (t := i32) pGu gu' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' := by
    have hm1 : ((array (t := i32) pScr (scr.take L.k6Base) ⋆ kittenMem E (E.cap.kPtr pScr) ks') ⋆
        (array (t := i64) (hp + 32#64) hdrTail ⋆
          (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆ R)))) m' :=
      sep_cast hm' (by rw [hEcap]; dsimp only [Rfr]; ac_rfl)
    rw [kitten_append_eq_array_scratch hE (by rw [hEcap]; exact htk_len) hsh'] at hm1
    exact sep_cast hm1 (by ac_rfl)
  have hgu_len33 : 33 < gu.length := by rw [hpre.gu_len]; decide
  have hhwm_post :
      (gu[33]? = some 0xFFFFFFFF#32 ∧ gu'[33]? = some 0xFFFFFFFF#32) ∨
      (gu[33]? ≠ some 0xFFFFFFFF#32 ∧ gu'[33]? ≠ some 0xFFFFFFFF#32 ∧
        (gu[33]?.getD 0#32).toNat ≤ (gu'[33]?.getD 0#32).toNat ∧
        (gu'[33]?.getD 0#32).toNat ≤ ks.max_v.toNat ∧
        ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ (gu'[33]?.getD 0#32).toNat) := by
    have hgu33 : gu[33]? = some hw0 := by rw [hhw0, List.getElem?_eq_getElem hgu_len33]
    rcases hhwm_rel with ⟨h0, h1⟩ | ⟨h0, h1, h2, h3⟩
    · exact Or.inl ⟨by rw [hgu33, h0], by rw [hgu'_33, h1]⟩
    · have hne_g : gu[33]? ≠ some 0xFFFFFFFF#32 := fun h => by
        rw [hgu33] at h; exact h0 (Option.some.inj h)
      have hne_g' : gu'[33]? ≠ some 0xFFFFFFFF#32 := fun h => by
        rw [hgu'_33] at h
        have he : hw' = 0xFFFFFFFF#32 := Option.some.inj h
        have hlt : hw'.toNat ≤ 8192 := Nat.le_trans h2 (Nat.le_trans hpre.inv.heff.2.1 hL.2.1)
        rw [he] at hlt; simp at hlt
      refine Or.inr ⟨hne_g, hne_g', ?_, ?_, fun i hi => ?_⟩
      · rw [hgu33, hgu'_33, Option.getD_some, Option.getD_some]; exact h1
      · rw [hgu'_33, Option.getD_some]; exact h2
      · rw [hgu'_33, Option.getD_some]; exact h3 i hi
  exact hQ ok gu' scr' m'
    ⟨hgu'_len, hscr'_len, hpref, hgu_other, by rw [hof]; exact hhwm_st,
      by rw [hof]; exact hinv', by rw [hof]; exact hsync', by rw [hof]; exact hlvl',
      by rw [hof]; exact hnv', by rw [hof]; exact hna',
      by unfold kittenAssumpLits; rw [hof, hna', hass'],
      fun hok => by rw [hof, hne' hok], fun h2 => by rw [hof]; exact hge2' h2,
      fun M h1 h2 h3 => by rw [hof]; exact hbnd M h1 h2 h3, hhwm_post⟩ hm_arr

private theorem k2_hdr_tail_addr (hp : BitVec 64) :
    hp + 432#64 = (hp + 32#64) + BitVec.ofNat 64 (8 * 50) ∧
    hp + 920#64 = (hp + 32#64) + BitVec.ofNat 64 (8 * 111) ∧
    hp + 928#64 = (hp + 32#64) + BitVec.ofNat 64 (8 * 112) := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

/-! ## 2. `sz ≥ 2` Clause Insertion Loop Helper & `kitten_add_clause_full_wp` -/

private theorem k2_add_clause_ge2 {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr lits_ptr : BitVec 64}
    {ks : KittenState} {xs gu' : List (BitVec 32)} {sz hw0 hw' : BitVec 32}
    {Rother : Mem 64 → Prop} {m : Mem 64}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hmc : ks.max_cl = E.mc32) (hsync : KittenTrailSynced ks) (hlvl0 : ks.lvl = 0#32)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hsz2 : 2 ≤ sz.toNat) (hsz_max : sz.toNat < 2 ^ 28)
    (hsz_le : sz.toNat ≤ xs.length) (hfit : ks.alen.toNat + sz.toNat ≤ E.acap)
    (hxlits : ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * ks.nv.toNat)
    (hent : kittenSemEntails P ((xs.take sz.toNat).map BitVec.toNat))
    (hgu'_33 : gu'[33]? = some hw') (hhwm0' : KittenHwmClean E.cap hw0 ks)
    (hhwm_rel : hw0 = 0xFFFFFFFF#32 ∧ hw' = 0xFFFFFFFF#32 ∨
      hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw'.toNat ∧ hw'.toNat ≤ ks.max_v.toNat ∧
        ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw'.toNat)
    (hm : (kittenMem E kPtr ks ⋆ (array (t := i32) lits_ptr xs ⋆ Rother)) m)
    (hfinish : ∀ (ok : Bool) (ks' : KittenState) {m' : Mem 64},
      (kittenMem E kPtr ks' ⋆ (array (t := i32) lits_ptr xs ⋆ Rother)) m' →
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      ks'.lvl = 0#32 → ks'.nv = ks.nv → ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      (ok = false → ks' = ks) →
      (2 ≤ sz.toNat → ks'.trl_end = ks.trl_end ∧ ks'.prop = ks.prop ∧
        ks'.unass = ks.unass ∧ ks'.incons = ks.incons) →
      KittenHwmClean E.cap (gu'[33]?.getD 0#32) ks' →
      (∀ M, (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * M) →
        KittenLitsBounded M ks → (∀ l ∈ kittenTrailLits ks, l < 2 * M) →
        KittenLitsBounded M ks' ∧ (∀ l ∈ kittenTrailLits ks', l < 2 * M)) →
      Q (ok, ()) m') :
    wp Γ Q X
      (Expr.group (V := Val) (sig := [[i32]])
        (fun Js => Blocks.cons (fun arg =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var arg.fst, Arg.var sz, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var ks.alen, Arg.var arg.fst, ()) } fun p =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p.fst, ()) }
              fun p =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var arg.fst, ()) }
              fun p1 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p1.fst, Arg.imm 4, ()) } fun p1 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var lits_ptr, Arg.var p1.fst, ()) } fun p1 =>
            Expr.load i32 (Arg.var p1.fst) fun ld =>
            Expr.store (t := i32) (Arg.var ld) (Arg.var p.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var arg.fst, Arg.imm 1, ()) } fun p =>
              Expr.jump Js.fst (Arg.var p.fst, ())))
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 13, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var ks.alen, Arg.var sz, ()) } fun p1 =>
            Expr.store (t := i32) (Arg.var p1.fst) (Arg.var p.fst)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ks.nc, ()) }
                fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)), Arg.var p.fst, ()) }
                fun p =>
              Expr.store (t := i32) (Arg.var ks.alen) (Arg.var p.fst)
                (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ks.nc, ()) }
                  fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p.fst, ()) }
                  fun p =>
                Expr.store (t := i32) (Arg.var sz) (Arg.var p.fst)
                  (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 1, ()) }
                    fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var ks.nc, Arg.imm 1, ()) } fun p1 =>
                  Expr.store (t := i32) (Arg.var p1.fst) (Arg.var p.fst)
                    (Expr.call (V := Val) (as := [i64, i64]) (bs := []) "kitten_add_ticks"
                      (Arg.var kPtr, Arg.imm 1, ()) fun _ =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 0, ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var lits_ptr, Arg.var p.fst, ()) } fun p =>
                    Expr.load i32 (Arg.var p.fst) fun ld0 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 1, ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var lits_ptr, Arg.var p.fst, ()) } fun p =>
                    Expr.load i32 (Arg.var p.fst) fun ld1 =>
                    Expr.call (V := Val) (as := [i64, i32, i32, i32]) (bs := [])
                      "kitten_watch_clause"
                      (Arg.var kPtr, Arg.var ks.nc, Arg.var ld0, Arg.var ld1, ()) fun _ =>
                    Expr.ret (Arg.imm true, ()))))))) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  have hacE := kittenSub_acap_bounds hE; have hnv_le := (kittenInv_clauses_at hE hinv hmv).nv_le
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hxs0 : 0 < xs.length := by omega
  have hxs1 : 1 < xs.length := by omega
  let Rfr := array (t := i32) lits_ptr xs ⋆ Rother
  refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32))
    (fun p => (BitVec.ofNat 32 p.1, ())) (fun p => sz.toNat - p.1)
    (fun p m'' => p.1 ≤ sz.toNat ∧ p.2.length = E.acap ∧
      (∀ j < ks.alen.toNat, p.2[j]? = ks.arena[j]?) ∧
      (∀ j < p.1, p.2[ks.alen.toNat + j]? = xs[j]?) ∧
      K2AddMem E kPtr { ks with arena := p.2 } Rfr m'') ?_ ?_
  · intro _Ji hJi
    refine head_wp_jump rfl rfl (hJi (0, ks.arena) m
      ⟨Nat.zero_le _, hsh.arena_len, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _), ?_⟩)
    exact Eq.mp (congrFun (kittenMem_eq_add_fr E kPtr ks Rfr) m) hm
  · rintro _Ji ⟨i, ar⟩ m2 ⟨hi_le, har_len, hold, hnew, hm2⟩ ih
    rw [Blocks.get_here]; dsimp only
    dsimp only [K2AddMem, Rfr] at hm2
    have hkh_ar : kittenHdrWords { ks with arena := ar } = kittenHdrWords ks := rfl
    have hrest_ar : kittenAddRest E kPtr { ks with arena := ar } = kittenAddRest E kPtr ks := rfl
    rw [hkh_ar, hrest_ar] at hm2
    have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
    have hco_len : ks.nc.toNat < ks.clOff.length := by rw [hsh.clOff_len]; exact hnc_lt
    have hcs_len : ks.nc.toNat < ks.clSz.length := by rw [hsh.clSz_len]; exact hnc_lt
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i < sz.toNat := by
            have hlt : BitVec.ofNat 32 i < sz := by assumption
            bv_omega
          have hi_xs : (BitVec.ofNat 32 i).toNat < xs.length := by bv_omega
          have hidx : (ks.alen + BitVec.ofNat 32 i).toNat = ks.alen.toNat + i := by
            unfold dimacsBound at hacE; bv_omega
          have hi_ar : (ks.alen + BitVec.ofNat 32 i).toNat < ar.length := by
            rw [har_len, hidx]; omega
          have hm2' := k2_sep_rot8 hm2
          clear hm2
          sym =>
            fsteps_nogrp
            ftactic =>
              have hadd_bv : BitVec.ofNat 32 i + (1 : BitVec 32) = BitVec.ofNat 32 (i + 1) := by
                apply BitVec.eq_of_toNat_eq; bv_omega
              rw [hadd_bv]
              refine ih (i + 1, ar.set (ks.alen + BitVec.ofNat 32 i).toNat
                xs[(BitVec.ofNat 32 i).toNat]) _ (by omega)
                ⟨by omega, by simp [har_len],
                  fun j hj => by rw [hidx, List.getElem?_set_ne (by omega)]; exact hold j hj,
                  fun j hj => by
                    by_cases hji : j = i
                    · subst hji; rw [hidx, List.getElem?_set_self (by omega),
                        List.getElem?_eq_getElem (by omega)]
                      congr 2; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                    · rw [hidx, List.getElem?_set_ne (by omega)]; exact hnew j (by omega),
                  by dsimp only [K2AddMem, Rfr]
                     clear hm2'
                     have hpk : ‹_› = ar.set (ks.alen + BitVec.ofNat 32 i).toNat
                       xs[(BitVec.ofNat 32 i).toNat] := by assumption
                     rw [← hpk]; assumption⟩
      · ftactic =>
          have hi_eq : i = sz.toNat := by
            have hge : ¬ BitVec.ofNat 32 i < sz := by assumption
            bv_omega
          subst hi_eq
          let stM : KittenState := k2AddStM ks ar sz
          have hstM_sh : stM.ShapesOk E :=
            { hsh with
              clOff_len := List.length_set.trans hsh.clOff_len
              clSz_len := List.length_set.trans hsh.clSz_len
              arena_len := har_len }
          have hpres2 := kittenAddClause_ge2_preserves hE hinv hmv hsync hnc_lt hsz2 hsz_max
            hsz_le hfit har_len hold hnew hxlits hent
          sym =>
            fsteps_nogrp
            ftactic =>
              have hpk := k2_hdr_set_alen_nc_add ks (ks.alen + sz) (ks.nc + 1#32) ‹_› ‹_›
              c0_hcall hAddTicks
              refine ⟨E, stM, Rfr, hE, hstM_sh, k2_add_ge2_cast hpk ‹_› ‹_› ‹_›,
                fun tk' m3 hm3 => ?_⟩
              dsimp only
              have hm3_xs : (array (t := i32) lits_ptr xs ⋆
                  (kittenMem E kPtr { stM with ticks := tk' } ⋆ Rother)) m3 :=
                sep_cast hm3 (by dsimp only [Rfr]; ac_rfl)
              clear hm3
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hxl0 : xs[0].toNat < 2 * E.effV := by
                    have h0 := hxlits 0 (by omega)
                    rw [List.getElem?_eq_getElem hxs0, Option.getD_some] at h0; omega
                  have hxl1 : xs[1].toNat < 2 * E.effV := by
                    have h1 := hxlits 1 (by omega)
                    rw [List.getElem?_eq_getElem hxs1, Option.getD_some] at h1; omega
                  c0_hcall hWatch
                  refine ⟨E, { stM with ticks := tk' }, Rfr, hE, { hstM_sh with }, hmv, hmc,
                    hnc_lt, hxl0, hxl1, sep_cast hm3_xs (by dsimp only [Rfr]; ac_rfl),
                    fun m4 hm4 => ?_⟩
                  dsimp only
                  have hpost := k2_add_clause_ge2_post (L := E.cap) (P := P) (tk' := tk')
                    hlvl0 hsz2 hxs0 hxs1 hgu'_33 hhwm0' hhwm_rel hpres2
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hfinish true _ hm4 hpost.2.1 hmv hpost.2.2.1 hpost.2.2.2.1
                        hpost.2.2.2.2.1 hpost.2.2.2.2.2.1 hpost.2.2.2.2.2.2.1
                        (fun h => absurd h (by decide)) hpost.2.2.2.2.2.2.2.1 hpost.1
                        hpost.2.2.2.2.2.2.2.2

/-- Full-strength `FullMem`-free FrameCalc WP proof for `kitten_add_clause`. -/
public theorem kitten_add_clause_full_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec) :
    ∀ (hp lits_ptr : BitVec 64) (sz : BitVec 32) (P : (Nat → Bool) → Prop)
      (cap pScr pGu : BitVec 64) (hdrTail : List (BitVec 64))
      (gu scr xs : List (BitVec 32)) (R : Mem 64 → Prop)
      (m : Mem 64) (Q : Post [.bool]) (X : XPost),
      KittenAddClauseFullPre P cap pScr pGu hdrTail gu scr xs sz →
      (array (t := i64) (hp + 32#64) hdrTail ⋆ array (t := i32) pScr scr ⋆
        array (t := i32) pGu gu ⋆ array (t := i32) lits_ptr xs ⋆ R) m →
      (∀ (ok : Bool) (gu' scr' : List (BitVec 32)) (m' : Mem 64),
        KittenAddClauseFullPost P cap gu scr xs gu' scr' sz ok →
        (array (t := i64) (hp + 32#64) hdrTail ⋆ array (t := i32) pScr scr' ⋆
          array (t := i32) pGu gu' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' →
        Q (ok, ()) m') →
      Func.wp Γ kitten_add_clause_body (hp, lits_ptr, sz, ()) m Q X := by
  intro hp lits_ptr sz P cap pScr pGu hdrTail gu scr xs R m Q X hpre hm hQ
  obtain ⟨L, hL_def⟩ : ∃ L, L = kittenLayoutOfCap cap.toNat := ⟨_, rfl⟩
  obtain ⟨ks, hks_def⟩ : ∃ ks, ks = kittenStateOfScratch L scr := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ E, E = kittenSubOf L ks.max_v.toNat := ⟨_, rfl⟩
  have hL : L.Valid := hL_def ▸ kittenLayoutOfCap_valid hpre.scr_ge hpre.scr_lt
  have hE : E.Valid := hE_def ▸ kittenSubOf_valid hL ks.max_v.toNat
  have hEcap : E.cap = L := hE_def ▸ kittenSubOf_cap L ks.max_v.toNat
  have hev := kittenSub_effV_bounds hE; have hmc_b := kittenSub_maxCl_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  have hinvL : KittenInv L P ks := by rw [hks_def, hL_def]; exact hpre.inv
  have hinvE : KittenInv E.cap P ks := by rw [hEcap]; exact hinvL
  have hsync : KittenTrailSynced ks := by rw [hks_def, hL_def]; exact hpre.sync
  have hlvl0 : ks.lvl = 0#32 := by rw [hks_def, hL_def]; exact hpre.lvl_zero
  have hxlits : ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * ks.nv.toNat := by
    rw [hks_def, hL_def]; exact hpre.xs_lt
  have hsh : ks.ShapesOk E := hE_def ▸ hinvL.shapes
  have hcl : KittenClausesOk E P ks := hE_def ▸ hinvL.clauses
  have hmv_ks : ks.max_v = E.mv32 := hcl.max_v_eq
  have hmc_ks : ks.max_cl = E.mc32 := hcl.max_cl_eq
  have hnv_le : ks.nv.toNat ≤ E.effV := hcl.nv_le
  have hgu33_lt : 33 < gu.length := by rw [hpre.gu_len]; decide
  obtain ⟨hw0, hhw0_def⟩ : ∃ hw0, hw0 = gu[33] := ⟨_, rfl⟩
  have hhwm0' : KittenHwmClean L hw0 ks := by
    rw [hhw0_def, hks_def, hL_def]
    simpa [List.getElem?_eq_getElem hgu33_lt] using hpre.hwmClean
  have hL_scr : L.scrLen = cap.toNat := hL_def ▸ kittenLayoutOfCap_scrLen hpre.scr_ge
  have hscr_len' : scr.length = L.scrLen := hpre.scr_len.trans hL_scr.symm
  have hmv32 : (BitVec.ofNat 64 (kittenMaxVars cap.toNat)).setWidth 32 = L.mv32 :=
    hL_def ▸ kittenHdr_mv32_eq hpre.scr_ge
  have h50 : 50 < hdrTail.length := by rw [hpre.hdr_len]; decide
  have h111 : 111 < hdrTail.length := by rw [hpre.hdr_len]; decide
  have h112 : 112 < hdrTail.length := by rw [hpre.hdr_len]; decide
  have hpGu_eq : hdrTail[400 / 8] = pGu := by
    have := hpre.hdr_gu; rwa [List.getElem?_eq_getElem h50, Option.some.injEq] at this
  have hpScr_eq : hdrTail[888 / 8] = pScr := by
    have := hpre.hdr_scr; rwa [List.getElem?_eq_getElem h111, Option.some.injEq] at this
  have hcap_eq : hdrTail[896 / 8] = cap := by
    have := hpre.hdr_cap; rwa [List.getElem?_eq_getElem h112, Option.some.injEq] at this
  have hm_top : (array (t := i64) (hp + 32#64) hdrTail ⋆
      (array (t := i32) pGu gu ⋆ (array (t := i32) lits_ptr xs ⋆
        (array (t := i32) pScr scr ⋆ R)))) m := sep_cast hm (by ac_rfl)
  clear hm
  unfold Func.wp kitten_add_clause_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [hpGu_eq]
      have hgu132 : gu[132 / 4] = hw0 := hhw0_def.symm
      rw [hgu132]
      refine wp_join_state1 (α := List (BitVec 32) × BitVec 32) Prod.snd
        (fun st m1 => st.1.length = 64 ∧
          (∀ i < 64, i ≠ 33 → st.1[i]? = gu[i]?) ∧ st.1[33]? = some st.2 ∧
          (hw0 = 0xFFFFFFFF#32 ∧ st.2 = 0xFFFFFFFF#32 ∨
            hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ st.2.toNat ∧ st.2.toNat ≤ E.effV ∧
              ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ st.2.toNat) ∧
          (array (t := i64) (hp + 32#64) hdrTail ⋆
            (array (t := i32) pGu st.1 ⋆ (array (t := i32) lits_ptr xs ⋆
              (array (t := i32) pScr scr ⋆ R)))) m1) ?_ ?_
      · rintro _Jgu ⟨gu', hw'⟩ m1 ⟨hgu'_len, hgu_other, hgu'_33, hhwm_rel, hm1⟩
        clear hm_top
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [hcap_eq]
            c0_hcall hMaxV
            dsimp only [kittenMaxVarsSpec]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exfalso
                  have h0 : BitVec.setWidth 32
                      (BitVec.ofNat 64 (kittenMaxVars cap.toNat)) = 0#32 := by assumption
                  rw [hmv32] at h0
                  have h0' := congrArg BitVec.toNat h0
                  rw [kittenLayout_mv32_toNat hL,
                    show (0#32 : BitVec 32).toNat = 0 from rfl] at h0'
                  have := hL.1; omega
              · ftactic =>
                  rw [hpScr_eq, hmv32]; dsimp only
                  rw [k1_flip_kPtr_eq_c0 L hL pScr]
                  obtain ⟨kPtr, hkPtr_def⟩ : ∃ kPtr, kPtr = L.kPtr pScr := ⟨_, rfl⟩
                  rw [← hkPtr_def]
                  let Rfr := array (t := i32) pScr (scr.take L.k6Base) ⋆
                    (array (t := i64) (hp + 32#64) hdrTail ⋆
                      (array (t := i32) pGu gu' ⋆
                        (array (t := i32) lits_ptr xs ⋆ R)))
                  have hhwm_rel' : hw0 = 0xFFFFFFFF#32 ∧ hw' = 0xFFFFFFFF#32 ∨
                      hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw'.toNat ∧
                      hw'.toNat ≤ ks.max_v.toNat ∧
                      ∀ i < sz.toNat,
                        (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw'.toNat := by
                    rw [hmv_ks, kittenSub_mv32_toNat hE]; exact hhwm_rel
                  have hfinish : ∀ (ok : Bool) (ks' : KittenState) {m' : Mem 64},
                      (kittenMem E kPtr ks' ⋆ Rfr) m' →
                      KittenInv L P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
                      ks'.lvl = 0#32 → ks'.nv = ks.nv → ks'.nassump = ks.nassump →
                      ks'.assump = ks.assump → (ok = false → ks' = ks) →
                      (2 ≤ sz.toNat → ks'.trl_end = ks.trl_end ∧ ks'.prop = ks.prop ∧
                        ks'.unass = ks.unass ∧ ks'.incons = ks.incons) →
                      KittenHwmClean L (gu'[33]?.getD 0#32) ks' →
                      (∀ M, (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * M) →
                        KittenLitsBounded M ks → (∀ l ∈ kittenTrailLits ks, l < 2 * M) →
                        KittenLitsBounded M ks' ∧ (∀ l ∈ kittenTrailLits ks', l < 2 * M)) →
                      Q (ok, ()) m' := by
                    subst hkPtr_def; subst hE_def; subst hks_def; subst hL_def
                    exact k2_add_finish hpre hgu'_len hgu_other hgu'_33 hhw0_def hhwm_rel' hQ
                  have hhwm_id := k2_add_clause_hwm_id hgu'_33 hhwm0' hhwm_rel'
                  have hmK0 : (kittenMem E kPtr ks ⋆ Rfr) m1 := by
                    subst hkPtr_def; subst hE_def; subst hks_def; subst hL_def
                    have h_scr := array_scratch_eq_kitten (p := pScr) hL hscr_len'
                    have hm1' : (array (t := i32) pScr scr ⋆
                        (array (t := i64) (hp + 32#64) hdrTail ⋆
                          (array (t := i32) pGu gu' ⋆
                            (array (t := i32) lits_ptr xs ⋆ R)))) m1 :=
                      sep_cast hm1 (by ac_rfl)
                    rw [h_scr] at hm1'
                    exact sep_cast hm1' (by dsimp only [Rfr]; ac_rfl)
                  have hmK_ro : (kittenMem E kPtr ks ⋆
                      (array (t := i32) lits_ptr xs ⋆
                        (array (t := i32) pScr (scr.take L.k6Base) ⋆
                        (array (t := i64) (hp + 32#64) hdrTail ⋆
                          (array (t := i32) pGu gu' ⋆ R))))) m1 :=
                    sep_cast hmK0 (by dsimp only [Rfr]; ac_rfl)
                  have hmAdd := k2_add_unfold_mem hmK_ro
                  have mkK : Unit → (kittenMem E kPtr ks ⋆ Rfr) m1 := fun _ => hmK0
                  have hkh : (kittenHdrWords ks).length = 32 :=
                    kittenHdrWords_length hsh.hdrTail_len
                  have hmv_h : (kittenHdrWords ks)[84 / 4]'(by omega) = E.mv32 :=
                    hmv_ks
                  have hmc_h : (kittenHdrWords ks)[92 / 4]'(by omega) = E.mc32 :=
                    hmc_ks
                  clear hm1 hmK0 hmK_ro
                  generalize hRother : (array (t := i32) pScr (scr.take L.k6Base) ⋆
                    (array (t := i64) (hp + 32#64) hdrTail ⋆
                      (array (t := i32) pGu gu' ⋆ R))) = Rother at hmAdd
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hsz0 : sz.toNat = 0 := by
                          have h0 : sz = 0#32 := by assumption
                          bv_omega
                        have hunsat : ∀ β, ¬ P β :=
                          kittenSemEntails_unsat_of_nil (by
                            simpa [hsz0] using hpre.entails)
                        have hpk := k2_hdr_set_incons ks ‹_›
                        have h1 := k2_add_incons_cast hpk ‹_›
                        rw [← hRother] at h1
                        exact hfinish true _ (sep_cast h1 (by dsimp only [Rfr]; ac_rfl))
                          (kittenSetIncons_preserves_inv hinvL hunsat) hmv_ks hsync hlvl0
                          rfl rfl rfl (fun h => absurd h (by decide)) (fun h2 => by omega)
                          hhwm_id (fun _ _ hB hT => ⟨hB, hT⟩)
                    · ftactic =>
                        have hsz1 : sz.toNat = 1 := by
                          have h1 : sz = 1#32 := by assumption
                          bv_omega
                        have h0_xs : 0 < xs.length := by have := hpre.sz_le; omega
                        have hxl0 : xs[0].toNat < 2 * ks.nv.toNat := by
                          have := hxlits 0 (by omega)
                          rwa [List.getElem?_eq_getElem h0_xs, Option.getD_some] at this
                        have hxl0_vl : xs[0].toNat < ks.vals.length := by
                          rw [hsh.vals_len]; omega
                        have ht1 : xs.take sz.toNat = [xs[0]] := by
                          rw [hsz1]; cases xs with
                          | nil => simp at h0_xs
                          | cons x t => simp
                        simp only [hmv_h]
                        rw [k1_ptr_vals kPtr hE]
                        have hm_xs := k2_sep_rot7_g hmAdd
                        clear hmAdd
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_unroll_group fun J1 hJ1 => ?_
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hsome2 : ks.vals[xs[0].toNat]? = some 2#8 := by
                                    rw [List.getElem?_eq_getElem hxl0_vl]
                                    exact congrArg some (k1_u8_of_sw32 (by decide) ‹_›)
                                  have hunsat : ∀ β, ¬ P β := fun β hβ =>
                                    (sat_cnfClause_litNeg_iff β xs[0].toNat).mp
                                      ((kitten_falsified_lvl0_entails hinvL
                                        hlvl0 hxl0 hsome2).2 β hβ)
                                      (by simpa [ht1] using hpre.entails β hβ)
                                  have hpk := k2_hdr_set_incons ks ‹_›
                                  have h1 := k2_add_incons_cast hpk (k2_sep_unrot7_g ‹_›)
                                  rw [← hRother] at h1
                                  exact hfinish true _ (sep_cast h1 (by dsimp only [Rfr]; ac_rfl))
                                    (kittenSetIncons_preserves_inv hinvL hunsat) hmv_ks hsync hlvl0
                                    rfl rfl rfl (fun h => absurd h (by decide)) (fun h2 => by omega)
                                    hhwm_id (fun _ _ hB hT => ⟨hB, hT⟩)
                              · ftactic =>
                                  refine wp_unroll_group fun J2 hJ2 => ?_
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have huv0 : ks.vals[xs[0].toNat]?.getD 0#8 = 0#8 := by
                                          rw [List.getElem?_eq_getElem hxl0_vl, Option.getD_some]
                                          exact k1_u8_of_sw32 (by decide) ‹_›
                                        have hsome0 : ks.vals[xs[0].toNat]? = some 0#8 := by
                                          rw [List.getElem?_eq_getElem hxl0_vl]
                                          exact congrArg some (k1_u8_of_sw32 (by decide) ‹_›)
                                        have hte_lt := kitten_trl_end_lt_of_unassigned hsh hnv_le
                                          hinvL.assign hxl0 huv0
                                        obtain ⟨hinv1, hsync1⟩ := kittenAssignStep_preserves_inv
                                          hL hinvL hsync hxl0 hsome0
                                          (fun _ => by simpa [ht1] using hpre.entails)
                                          (fun hp => by rw [hlvl0] at hp; simp at hp) (Or.inl rfl)
                                        have hxl0_ev : xs[0].toNat < 2 * E.effV :=
                                          Nat.lt_of_lt_of_le hxl0 (Nat.mul_le_mul_left 2 hnv_le)
                                        c0_hcall hAssign
                                        refine ⟨E, ks, Rfr, hE, hsh, hmv_ks,
                                          by simpa using hxl0_ev,
                                          Nat.lt_of_lt_of_le hte_lt hnv_le, mkK (),
                                          fun m' hm' => ?_⟩
                                        dsimp only
                                        have hhwm1 : KittenHwmClean L (gu'[33]?.getD 0#32)
                                            (kittenAssignStep ks xs[0] 0xFFFFFFFF#32) := by
                                          rw [hgu'_33, Option.getD_some]
                                          refine k2_hwm_clean_of_range hhwm0' rfl ?_
                                          rcases hhwm_rel' with ⟨h0, h1⟩ | ⟨h0, h1, h2, hlt⟩
                                          · exact Or.inl ⟨h0, h1⟩
                                          · have hx0 := hlt 0 (by omega)
                                            rw [List.getElem?_eq_getElem h0_xs,
                                              Option.getD_some] at hx0
                                            exact Or.inr ⟨h0, h1, h2,
                                              k2_hwm_eq_of_assign (hw := hw'.toNat)
                                                (Nat.lt_of_succ_le hx0)⟩
                                        refine head_wp_jump rfl rfl (hJ2 () _ ?_)
                                        rw [Blocks.get_here]
                                        refine head_wp_jump rfl rfl (hJ1 () _ ?_)
                                        rw [Blocks.get_here]
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            exact hfinish true _ hm' hinv1 hmv_ks hsync1 hlvl0
                                              rfl rfl rfl (fun h => absurd h (by decide))
                                              (fun h2 => by omega) hhwm1
                                              (k2_add_clause_sz1_bnd hE (xs := xs) (sz := sz)
                                                h0_xs (by omega) hsh.trl_len hte_lt hnv_le)
                                    · ftactic =>
                                        exact hfinish true ks (mkK ()) hinvL hmv_ks hsync hlvl0
                                          rfl rfl rfl (fun h => absurd h (by decide))
                                          (fun h2 => by omega) hhwm_id (fun _ _ hB hT => ⟨hB, hT⟩)
                    · ftactic =>
                        exact hfinish false ks (mkK ()) hinvL hmv_ks hsync
                          hlvl0 rfl rfl rfl (fun _ => rfl)
                          (fun _ => ⟨rfl, rfl, rfl, rfl⟩) hhwm_id
                          (fun _ _ hB hT => ⟨hB, hT⟩)
                    · ftactic =>
                        exact hfinish false ks (mkK ()) hinvL hmv_ks hsync
                          hlvl0 rfl rfl rfl (fun _ => rfl)
                          (fun _ => ⟨rfl, rfl, rfl, rfl⟩) hhwm_id
                          (fun _ _ hB hT => ⟨hB, hT⟩)
                    · ftactic =>
                        have hsz2 : 2 ≤ sz.toNat := by
                          have h0 : sz ≠ 0#32 := by assumption
                          have h1 : sz ≠ 1#32 := by assumption
                          grind
                        have hnc_lt : ks.nc.toNat < E.maxCl := by
                          have hnl : ¬ ks.nc ≥ (kittenHdrWords ks)[92 / 4] := by
                            assumption
                          rw [hmc_h] at hnl; have := kittenSub_mc32_toNat hE; grind
                        have hca1 : ks.acap.toNat = E.acap := by
                          unfold dimacsBound at hac_b; have := hcl.acap_eq; grind
                        have hfit : ks.alen.toNat + sz.toNat ≤ E.acap := by
                          have hnot : ¬ ks.alen + sz > ks.acap := by assumption
                          have := hcl.alen_le; unfold dimacsBound at hac_b
                          have := hpre.sz_lt; grind
                        simp only [hmv_h, hmc_h]
                        rw [k2_add_ptr_clOff_c0 kPtr hE, k1_ptr_clsz_step kPtr hE,
                          k1_ptr_arena_step kPtr hE]
                        have hmK' : (kittenMem E kPtr ks ⋆
                            (array (t := i32) lits_ptr xs ⋆
                              (array (t := i32) pScr (scr.take L.k6Base) ⋆
                              (array (t := i64) (hp + 32#64) hdrTail ⋆
                                (array (t := i32) pGu gu' ⋆ R))))) m1 :=
                          sep_cast (mkK ()) (by dsimp only [Rfr]; ac_rfl)
                        exact k2_add_clause_ge2 hAddTicks hWatch hE hinvE hmv_ks
                          hmc_ks hsync hlvl0 hnc_lt hsz2 hpre.sz_lt
                          hpre.sz_le hfit hxlits hpre.entails hgu'_33
                          (by rw [hEcap]; exact hhwm0') hhwm_rel' hmK'
                          (fun ok ks' m' hm' hi' hmv' hsy' hlv' hnv' hna' has' hne' hge' hhw' =>
                            hfinish ok ks' (sep_cast hm' (by dsimp only [Rfr]; ac_rfl))
                              (hEcap ▸ hi') hmv' hsy' hlv' hnv' hna' has' hne' hge'
                              (hEcap ▸ hhw'))
      · intro _Jgu hJgu
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hne : hw0 ≠ 0xFFFFFFFF#32 := by assumption
              have hhw0_le : hw0.toNat ≤ E.effV := by
                rcases hhwm0' with hff | ⟨_, _, _, hle, _⟩
                · exact absurd hff hne
                · have heff := kittenSub_mv32_toNat hE
                  rw [← hmv_ks] at heff; omega
              refine wp_while_state (ts := [i32, i32]) (α := Nat × BitVec 32)
                (fun p => (p.2, BitVec.ofNat 32 p.1, ())) (fun p => sz.toNat - p.1)
                (fun p m' => p.1 ≤ sz.toNat ∧ hw0.toNat ≤ p.2.toNat ∧
                  p.2.toNat ≤ E.effV ∧
                  (∀ i < p.1, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ p.2.toNat) ∧
                  m' = m) ?_ ?_
              · intro _Jlp hJlp
                exact head_wp_jump rfl rfl (hJlp (0, hw0) m
                  ⟨Nat.zero_le _, Nat.le_refl _, hhw0_le,
                    fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩)
              · rintro _Jlp ⟨xi, hw⟩ m' ⟨hxi, hlo, hhi, halt, rfl⟩ ih
                rw [Blocks.get_here]; dsimp only
                have hm_xs : (array (t := i32) lits_ptr xs ⋆
                    (array (t := i64) (hp + 32#64) hdrTail ⋆
                      (array (t := i32) pGu gu ⋆
                        (array (t := i32) pScr scr ⋆ R)))) m' :=
                  sep_cast hm_top (by ac_rfl)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hxi_lt : xi < sz.toNat := by
                        have hlt : BitVec.ofNat 32 xi < sz := by assumption
                        have := hpre.sz_lt; bv_omega
                      have hxi_xs : (BitVec.ofNat 32 xi).toNat < xs.length := by
                        have := hpre.sz_le; have := hpre.sz_lt; bv_omega
                      have hxi_sw : (BitVec.setWidth 64 (BitVec.ofNat 32 xi)).toNat < xs.length :=
                        by have := hpre.sz_le; have := hpre.sz_lt; bv_omega
                      have hxi_eq : (BitVec.ofNat 32 xi).toNat = xi := by
                        have := hpre.sz_lt; bv_omega
                      have hxl := hxlits xi hxi_lt
                      have hxi_get : xs[(BitVec.ofNat 32 xi).toNat] = xs[xi]'(by omega) := by
                        congr 1
                      have hxv_eq : ((xs[(BitVec.ofNat 32 xi).toNat] >>> (1 : Nat)) +
                          (1 : BitVec 32)).toNat = (xs[xi]?.getD 0#32).toNat / 2 + 1 := by
                        rw [hxi_get, List.getElem?_eq_getElem (by omega : xi < xs.length),
                          Option.getD_some]
                        rw [List.getElem?_eq_getElem (by omega : xi < xs.length),
                          Option.getD_some] at hxl
                        bv_omega
                      have hxv_le : ((xs[(BitVec.ofNat 32 xi).toNat] >>> (1 : Nat)) +
                          (1 : BitVec 32)).toNat ≤ E.effV := by rw [hxv_eq]; omega
                      have hadd_bv : BitVec.ofNat 32 xi + (1 : BitVec 32) =
                          BitVec.ofNat 32 (xi + 1) :=
                        by have := hpre.sz_lt; apply BitVec.eq_of_toNat_eq; bv_omega
                      clear hm_top
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_unroll_group fun Jhw hJhw => ?_
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hhw_lt : hw.toNat ≤
                                    ((xs[(BitVec.ofNat 32 xi).toNat] >>> (1 : Nat)) +
                                      (1 : BitVec 32)).toNat := by
                                  have hlt : hw < (xs[(BitVec.ofNat 32 xi).toNat] >>> (1 : Nat))
                                      + (1 : BitVec 32) := by assumption
                                  bv_omega
                                rw [hadd_bv]
                                exact ih (xi + 1, (xs[(BitVec.ofNat 32 xi).toNat] >>>
                                  (1 : Nat)) + (1 : BitVec 32)) m' (by omega)
                                  ⟨by omega, Nat.le_trans hlo hhw_lt, hxv_le, fun i hi => by
                                    by_cases hii : i = xi
                                    · subst hii; dsimp only; rw [hxv_eq]; exact Nat.le_refl _
                                    · exact Nat.le_trans (halt i (by omega)) hhw_lt, rfl⟩
                            · ftactic =>
                                have hhc : (xs[xi]?.getD 0#32).toNat / 2 + 1 ≤ hw.toNat := by
                                  have hnot : ¬ hw <
                                      (xs[(BitVec.ofNat 32 xi).toNat] >>> (1 : Nat)) + 1#32 :=
                                    by assumption
                                  rw [← hxv_eq]; bv_omega
                                rw [hadd_bv]
                                exact ih (xi + 1, hw) m' (by omega)
                                  ⟨by omega, hlo, hhi, fun i hi => by
                                    by_cases hii : i = xi
                                    · subst hii; exact hhc
                                    · exact halt i (by omega), rfl⟩
                  · ftactic =>
                      have hxi_eq : xi = sz.toNat := by
                        have hnot : ¬ BitVec.ofNat 32 xi < sz := by assumption
                        have := hpre.sz_lt; bv_omega
                      subst hxi_eq
                      clear hm_xs
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          obtain ⟨pk, hm_out, hpk⟩ : ∃ pk,
                              (array (t := i64) (hp + 32#64) hdrTail ⋆
                                (array (t := i32) pGu pk ⋆ (array (t := i32) lits_ptr xs ⋆
                                  (array (t := i32) pScr scr ⋆ R)))) _ ∧
                              pk = gu.set (132 / 4) hw := ⟨_, ‹_›, ‹_›⟩
                          have hpk' : pk = gu.set 33 hw := hpk
                          subst hpk'
                          exact hJgu (gu.set 33 hw, hw) _
                            ⟨by simp [hpre.gu_len],
                              fun i _ hni => List.getElem?_set_ne (Ne.symm hni),
                              by exact List.getElem?_set_self hgu33_lt,
                              Or.inr ⟨hne, hlo, hhi, halt⟩, hm_out⟩
          · ftactic =>
              have heq : hw0 = 0xFFFFFFFF#32 := by assumption
              exact hJgu (gu, hw0) m
                ⟨hpre.gu_len, fun _ _ _ => rfl,
                  by rw [List.getElem?_eq_getElem hgu33_lt, ← hhw0_def],
                  Or.inl ⟨heq, heq⟩, hm_top⟩

/-- Public `Spec.Kitten.kittenAddClauseSpec` FrameCalc WP proof for `kitten_add_clause`. -/
public theorem kitten_add_clause_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec) :
    ∀ args m Q X, kittenAddClauseSpec args m Q X →
      Func.wp Γ kitten_add_clause_body args m Q X := by
  rintro ⟨hp, lits_ptr, sz, ⟨⟩⟩ m Q X
    ⟨h, avail, maxV, nv, P, gu, scr, xs, R, hlive, hsz_le, hsz_lt, hxs_lt, hent, hm, hQ⟩
  have hpre : KittenAddClauseFullPre P h.scratch_cap h.scratch_buf h.glue_used
      (fullHdrTailWords h) gu scr xs sz :=
    ⟨fullHdrTailWords_length h, fullHdrTailWords_glue_used h,
      fullHdrTailWords_scratch_buf h, fullHdrTailWords_scratch_cap h,
      hlive.hdrOk.scr_ge, hlive.hdrOk.scratch_cap_lt, hlive.gu_len, hlive.scr_len,
      hlive.inv, hlive.trailSynced, hlive.lvl_zero, hsz_le, hsz_lt,
      by rw [hlive.nv_eq]; intro i hi
         have hlt := hxs_lt i hi
         have hnv_b : nv < 2 ^ 32 := by
           have := hlive.nv_le; have := hlive.hdrOk.maxV_eq
           have := (kittenMaxVars_bounds hlive.hdrOk.scr_ge).2.1; omega
         rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv_b],
      hent, hlive.hwmClean⟩
  have hm' : (array (t := i64) (hp + 32#64) (fullHdrTailWords h) ⋆
      array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.glue_used gu ⋆
      array (t := i32) lits_ptr xs ⋆ (bytes hp (KissatDimacs.toBytes h.d) ⋆ R)) m := by
    rw [fullHdr_eq_d_tail h hp] at hm
    exact sep_cast hm (by ac_rfl)
  refine kitten_add_clause_full_wp Γ hMaxV hAssign hAddTicks hWatch
    hp lits_ptr sz P h.scratch_cap h.scratch_buf h.glue_used (fullHdrTailWords h)
    gu scr xs (bytes hp (KissatDimacs.toBytes h.d) ⋆ R) m Q X hpre hm'
    fun ok gu' scr' m' hpost hm_out => ?_
  have hlive' : KittenLive P h hp avail maxV nv gu' scr' :=
    ⟨hlive.hdrOk, hlive.nv_le, hpost.gu_len, hpost.scr_len, hpost.inv, hpost.sync,
      hpost.lvl_zero, hpost.nv_eq.trans hlive.nv_eq,
      hpost.nassump_eq.trans hlive.nassump_zero, hpost.hwmClean⟩
  have hm_back : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
      array (t := i32) h.scratch_buf scr' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' := by
    rw [fullHdr_eq_d_tail h hp]
    exact sep_cast hm_out (by ac_rfl)
  exact hQ ok gu' scr' m' hlive' hpost.false_eq hm_back

/-- Public `Spec.Kitten.kittenAddClauseFullSpec` FrameCalc WP proof for `kitten_add_clause`. -/
public theorem kitten_add_clause_full_wp_spec (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec) :
    ∀ args m Q X, kittenAddClauseFullSpec args m Q X →
      Func.wp Γ kitten_add_clause_body args m Q X := by
  rintro ⟨hp, lits_ptr, sz, ⟨⟩⟩ m Q X
    ⟨h, P, gu, scr, xs, R, hge, hlt, hgu, hscr, hinv, hsync, hlvl, hsz_le, hsz_lt, hxs_lt,
      hent, hhwm, hm, hQ⟩
  have hpre : KittenAddClauseFullPre P h.scratch_cap h.scratch_buf h.glue_used
      (fullHdrTailWords h) gu scr xs sz :=
    ⟨fullHdrTailWords_length h, fullHdrTailWords_glue_used h,
      fullHdrTailWords_scratch_buf h, fullHdrTailWords_scratch_cap h,
      hge, hlt, hgu, hscr, hinv, hsync, hlvl, hsz_le, hsz_lt, hxs_lt, hent, hhwm⟩
  have hm' : (array (t := i64) (hp + 32#64) (fullHdrTailWords h) ⋆
      array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.glue_used gu ⋆
      array (t := i32) lits_ptr xs ⋆ (bytes hp (KissatDimacs.toBytes h.d) ⋆ R)) m := by
    rw [fullHdr_eq_d_tail h hp] at hm
    exact sep_cast hm (by ac_rfl)
  refine kitten_add_clause_full_wp Γ hMaxV hAssign hAddTicks hWatch
    hp lits_ptr sz P h.scratch_cap h.scratch_buf h.glue_used (fullHdrTailWords h)
    gu scr xs (bytes hp (KissatDimacs.toBytes h.d) ⋆ R) m Q X hpre hm'
    fun ok gu' scr' m' hpost hm_out => ?_
  have hm_back : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
      array (t := i32) h.scratch_buf scr' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' := by
    rw [fullHdr_eq_d_tail h hp]
    exact sep_cast hm_out (by ac_rfl)
  exact hQ ok gu' scr' m' hpost hm_back

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
