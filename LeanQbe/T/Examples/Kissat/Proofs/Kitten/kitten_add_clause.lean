/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_watch_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1FlipHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Watch
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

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
open LeanQbe.T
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
  array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
    (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail

private def K2AddMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (Rfr : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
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

private theorem k2_add_unfold_mem {E : KittenSub} {kPtr lits_ptr : BitVec 64}
    {ks : KittenState} {xs : List (BitVec 32)} {Rother : Mem 64 → Prop} {m : Mem 64}
    (hm : (kittenMem E kPtr ks ⋆ (array (t := i32) lits_ptr xs ⋆ Rother)) m) :
    (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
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

private theorem k2_hdr_set_nunits (ks : KittenState) (nu' : BitVec 32)
    (hlen : ks.hdrTail.length = 7) {pk : List (BitVec 32)}
    (h1 : pk = (kittenHdrWords ks).set (116 / 4) nu') :
    pk = kittenHdrWords { ks with hdrTail := ks.hdrTail.set 4 nu' } := by
  subst h1
  rcases ks with ⟨nv, nc, lvl, prop, te, un, inc, qf, ql, qs, qst, tk, tl, al, ac, na, nkl,
    nana, st, ph, op, mv, mo, mc, neq, ht, la, rs, qp, qn, qsa, tr, fl, an, kl, as, vl, wh,
    wn, wb, co, cs, wt, un_, ar⟩
  rcases ht with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [kittenHdrWords]

private theorem k2_hdr_116 (ks : KittenState) (hlen : ks.hdrTail.length = 7)
    (hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hlen) :
    (kittenHdrWords ks)[116 / 4]'(by rw [hkh]; decide) = ks.hdrTail[4]?.getD 0#32 := by
  rcases ks with ⟨nv, nc, lvl, prop, te, un, inc, qf, ql, qs, qst, tk, tl, al, ac, na, nkl,
    nana, st, ph, op, mv, mo, mc, neq, ht, la, rs, qp, qn, qsa, tr, fl, an, kl, as, vl, wh,
    wn, wb, co, cs, wt, un_, ar⟩
  rcases ht with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [kittenHdrWords]

private theorem k2_sep_rot3 {A B C D : Mem 64 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ D))) = (B ⋆ (C ⋆ (A ⋆ D))) := by
  ac_rfl

private theorem k2_add_incons_cast {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {pk : List (BitVec 32)} {Rfr : Mem 64 → Prop} {m : Mem 64}
    (hpk : pk = kittenHdrWords { ks with incons := 1#32 })
    (hm : (array (t := i32) kPtr pk ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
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
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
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

private theorem k2_add_sz1_cast {E : KittenSub} {kPtr lits_ptr : BitVec 64} {ks : KittenState}
    {xs : List (BitVec 32)} {lit : BitVec 32} {pk1 pk2 pco pcs par : List (BitVec 32)}
    {Rother : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) lits_ptr xs ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) par ⋆
      (array (t := i32) kPtr pk2 ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) pco ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) pcs ⋆
      (kittenAddRest E kPtr ks ⋆ Rother))))))) m)
    (h1 : pk1 = (kittenHdrWords ks).set (52 / 4) (ks.alen + 1#32))
    (h2 : pk2 = pk1.set (4 / 4) (ks.nc + 1#32))
    (hco : pco = ks.clOff.set ks.nc.toNat ks.alen)
    (hcs : pcs = ks.clSz.set ks.nc.toNat 1#32)
    (har : par = ks.arena.set ks.alen.toNat lit) :
    (kittenMem E kPtr { ks with
      arena := ks.arena.set ks.alen.toNat lit, alen := ks.alen + 1#32,
      clOff := ks.clOff.set ks.nc.toNat ks.alen,
      clSz := ks.clSz.set ks.nc.toNat 1#32, nc := ks.nc + 1#32 } ⋆
      (array (t := i32) lits_ptr xs ⋆ Rother)) m := by
  have hm' : (array (t := i32) kPtr pk2 ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) pco ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) pcs ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) par ⋆
      (kittenAddRest E kPtr ks ⋆ (array (t := i32) lits_ptr xs ⋆ Rother))))))) m :=
    sep_cast hm (by ac_rfl)
  exact k2_add_ge2_cast (k2_hdr_set_alen_nc_add ks _ _ h1 h2) hco hcs (har ▸ hm')

private theorem k2_hwm_clean_of_range {L : KittenLayout} {hw0 hw' : BitVec 32}
    {ks ks' : KittenState} (hhwm : KittenHwmClean L hw0 ks) (hmv_eq : ks'.max_v = ks.max_v)
    (hfin : hw0 = 0xFFFFFFFF#32 ∧ hw' = 0xFFFFFFFF#32 ∨
      (hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw'.toNat ∧ hw'.toNat ≤ ks.max_v.toNat ∧
        ∀ v, hw'.toNat ≤ v → v < ks.max_v.toNat →
          ks'.lvlArr[v]? = ks.lvlArr[v]? ∧ ks'.rsn[v]? = ks.rsn[v]? ∧
          ks'.flags[v]? = ks.flags[v]? ∧ ks'.vals[2 * v]? = ks.vals[2 * v]? ∧
          ks'.vals[2 * v + 1]? = ks.vals[2 * v + 1]? ∧
          ks'.whead[2 * v]? = ks.whead[2 * v]? ∧
          ks'.whead[2 * v + 1]? = ks.whead[2 * v + 1]? ∧
          ks'.wtail[2 * v]? = ks.wtail[2 * v]? ∧
          ks'.wtail[2 * v + 1]? = ks.wtail[2 * v + 1]?)) :
    KittenHwmClean L hw' ks' := by
  rcases hfin with ⟨rfl, rfl⟩ | ⟨hne, hle1, hle2, heq⟩
  · exact Or.inl rfl
  · rcases hhwm with rfl | ⟨h1, h2, h3, _, hcl⟩
    · exact absurd rfl hne
    · refine Or.inr ⟨hmv_eq ▸ h1, hmv_eq ▸ h2, hmv_eq ▸ h3, hmv_eq ▸ hle2, fun v hvw hvm => ?_⟩
      rw [hmv_eq] at hvm
      have ha := heq v hvw hvm; have hc := hcl v (Nat.le_trans hle1 hvw) hvm
      rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
        ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2]
      exact hc

private theorem k2_hwm_eq_of_ticks_watch {ks : KittenState} (tk cid l0 l1 : BitVec 32)
    {hw : Nat} (hl0 : l0.toNat / 2 < hw) (hl1 : l1.toNat / 2 < hw) :
    let st := kittenWatchStep { ks with ticks := tk } cid l0 l1
    ∀ v, hw ≤ v → v < ks.max_v.toNat →
      st.lvlArr[v]? = ks.lvlArr[v]? ∧ st.rsn[v]? = ks.rsn[v]? ∧
      st.flags[v]? = ks.flags[v]? ∧ st.vals[2 * v]? = ks.vals[2 * v]? ∧
      st.vals[2 * v + 1]? = ks.vals[2 * v + 1]? ∧ st.whead[2 * v]? = ks.whead[2 * v]? ∧
      st.whead[2 * v + 1]? = ks.whead[2 * v + 1]? ∧
      st.wtail[2 * v]? = ks.wtail[2 * v]? ∧ st.wtail[2 * v + 1]? = ks.wtail[2 * v + 1]? :=
  fun v hv _ => by
    dsimp only [kittenWatchStep, kittenWatchStep0]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_,
      by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
      by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]⟩
    · by_cases h1 : ks.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 <;>
      by_cases h2 : (ks.wtail.set l0.toNat (cid <<< (1 : Nat)))[l1.toNat]?.getD 0xFFFFFFFF#32 =
        0xFFFFFFFF#32 <;>
      simp [h1, h2, List.getElem?_set_ne (show l1.toNat ≠ 2 * v by omega),
        List.getElem?_set_ne (show l0.toNat ≠ 2 * v by omega)]
    · by_cases h1 : ks.wtail[l0.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 <;>
      by_cases h2 : (ks.wtail.set l0.toNat (cid <<< (1 : Nat)))[l1.toNat]?.getD 0xFFFFFFFF#32 =
        0xFFFFFFFF#32 <;>
      simp [h1, h2, List.getElem?_set_ne (show l1.toNat ≠ 2 * v + 1 by omega),
        List.getElem?_set_ne (show l0.toNat ≠ 2 * v + 1 by omega)]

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
  · exact Or.inr ⟨h0, h1, h2, fun v _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private abbrev k2Sz1St1 (ks : KittenState) (lit tk' : BitVec 32) : KittenState :=
  { ks with
    arena := ks.arena.set ks.alen.toNat lit
    alen := ks.alen + 1#32
    clOff := ks.clOff.set ks.nc.toNat ks.alen
    clSz := ks.clSz.set ks.nc.toNat 1#32
    nc := ks.nc + 1#32
    ticks := tk' }

private abbrev k2Sz1StF (E : KittenSub) (ks : KittenState) (lit tk' : BitVec 32) : KittenState :=
  let st1 := k2Sz1St1 ks lit tk'
  let nu := ks.hdrTail[4]?.getD 0#32
  if nu.toNat < E.effV then
    { st1 with units := st1.units.set nu.toNat ks.nc,
               hdrTail := st1.hdrTail.set 4 (nu + 1#32) }
  else st1

private theorem k2_sz1_watches_assign_ok {E : KittenSub} (hE : E.Valid)
    {P : (Nat → Bool) → Prop} {ks : KittenState} {lit tk' : BitVec 32}
    (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32) (hsync : KittenTrailSynced ks)
    (hnc1 : (ks.nc + 1#32).toNat = ks.nc.toNat + 1)
    (hcl_old : ∀ c < ks.nc.toNat,
      kittenClauseOff (k2Sz1StF E ks lit tk') c = kittenClauseOff ks c ∧
      kittenClauseSize (k2Sz1StF E ks lit tk') c = kittenClauseSize ks c ∧
      kittenClauseLits (k2Sz1StF E ks lit tk') c = kittenClauseLits ks c ∧
      (k2Sz1StF E ks lit tk').clSz[c]? = ks.clSz[c]?) :
    let stF := k2Sz1StF E ks lit tk'
    KittenWatchesOk stF ∧ KittenBaseAssignOk P stF ∧ KittenTrailSynced stF := by
  intro stF
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hstF_fields :
      stF.arena = ks.arena.set ks.alen.toNat lit ∧ stF.nc = ks.nc + 1#32 ∧ stF.nv = ks.nv ∧
      stF.vals = ks.vals ∧ stF.whead = ks.whead ∧ stF.wtail = ks.wtail ∧
      stF.wnext = ks.wnext ∧ stF.wblit = ks.wblit ∧ stF.trl = ks.trl ∧
      stF.trl_end = ks.trl_end ∧ stF.prop = ks.prop ∧ stF.unass = ks.unass ∧
      stF.lvl = ks.lvl ∧ stF.lvlArr = ks.lvlArr ∧ stF.rsn = ks.rsn := by
    dsimp only [stF, k2Sz1StF]; split <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hwF : KittenWatchesOk stF := by
    obtain ⟨chains, wslot, hlen, hnd, hws_sum, hwc, hbnd⟩ := hinv.watches
    refine ⟨chains, fun w => if w / 2 < ks.nc.toNat then wslot w else w % 2,
      by rw [hstF_fields.2.2.1]; exact hlen, hnd, ?_,
      by rw [hstF_fields.2.2.1, hstF_fields.2.2.2.2.2.2.1, hstF_fields.2.2.2.2.1,
          hstF_fields.2.2.2.2.2.1]; exact hwc,
      fun l hl w hw => ?_⟩
    · intro cid hcid
      have h20 : (2 * cid) / 2 = cid := by omega
      have h21 : (2 * cid + 1) / 2 = cid := by omega
      dsimp only; rw [h20, h21]; split
      · rename_i hc; exact hws_sum cid hc
      · omega
    · rw [hstF_fields.2.2.1] at hl
      obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := hbnd l hl w hw
      have hcid : w / 2 < ks.nc.toNat := by omega
      have hws_eq : (if w / 2 < ks.nc.toNat then wslot w else w % 2) = wslot w :=
        ite_eq_left_of_eq_true _ _ (eq_true hcid)
      have hws_lt : wslot w < 2 := by
        have hs := hws_sum (w / 2) hcid
        rcases Nat.mod_two_eq_zero_or_one w with hm0 | hm1
        · rw [show 2 * (w / 2) = w by omega] at hs; omega
        · rw [show 2 * (w / 2) + 1 = w by omega] at hs; omega
      have ho := hcl_old (w / 2) hcid; have hwf := hcl.cl_wf (w / 2) hcid
      have har_get : ∀ off < 2, stF.arena[kittenClauseOff ks (w / 2) + off]? =
          ks.arena[kittenClauseOff ks (w / 2) + off]? := fun off _ => by
        rw [hstF_fields.1, List.getElem?_set_ne (by have := hwf.1; omega)]
      dsimp only; rw [hws_eq]
      refine ⟨by rw [hstF_fields.2.1, hnc1]; omega, by rw [ho.2.1]; exact hw2,
        by rw [ho.1, har_get (wslot w) hws_lt]; exact hw3,
        by rw [hstF_fields.2.2.1, hstF_fields.2.2.2.2.2.2.2.1]; exact hw4,
        by rw [hstF_fields.2.2.2.2.2.2.2.1, ho.2.2.1]; exact hw5,
        by rw [hstF_fields.2.2.2.2.2.2.2.1, ho.2.1]; exact hw6,
        fun h2 => by
          rw [ho.2.1] at h2
          rw [hstF_fields.2.2.2.2.2.2.2.1, ho.1,
            har_get (wslot w ^^^ 1) (by
              rcases (show wslot w = 0 ∨ wslot w = 1 by omega) with h | h <;> simp [h])]
          exact hw7 h2⟩
  have hbaF : KittenBaseAssignOk P stF := by
    have h := hinv.assign
    have h7 := h.trl_nodup; have h8 := h.trl_lt
    unfold kittenTrailLits at h7 h8
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [kittenTrailLits, hstF_fields.2.2.1, hstF_fields.2.2.2.1,
        hstF_fields.2.2.2.2.2.2.2.2.1, hstF_fields.2.2.2.2.2.2.2.2.2.1,
        hstF_fields.2.2.2.2.2.2.2.2.2.2.1, hstF_fields.2.2.2.2.2.2.2.2.2.2.2.1,
        hstF_fields.2.2.2.2.2.2.2.2.2.2.2.2.1, hstF_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hstF_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
    · exact h.trl_end_le
    · exact h.prop_le
    · exact h.unass_eq
    · exact h.vals_dom
    · exact h.vals_neg_iff
    · exact h.vals_nz_iff_trl
    · exact h7
    · exact h8
    · exact h.trl_lvl_le
    · exact h.unass_lvl_zero
    · exact h.trl_lvl_mono
    · exact h.dec_earliest
    · exact h.lvl0_ok
  have hsyncF : KittenTrailSynced stF := by
    intro i hi
    simp only [hstF_fields.2.2.2.1, hstF_fields.2.2.2.2.2.2.2.2.1,
      hstF_fields.2.2.2.2.2.2.2.2.2.1] at hi ⊢
    exact hsync i hi
  exact ⟨hwF, hbaF, hsyncF⟩

public theorem kittenAddClause_sz1_preserves {E : KittenSub} (hE : E.Valid)
    {P : (Nat → Bool) → Prop} {ks : KittenState} {lit tk' : BitVec 32}
    (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32) (hsync : KittenTrailSynced ks)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hfit : ks.alen.toNat + 1 ≤ E.acap)
    (hlit_nv : lit.toNat < 2 * ks.nv.toNat) (hent : kittenSemEntails P [lit.toNat]) :
    let st1 : KittenState :=
      { ks with
        arena := ks.arena.set ks.alen.toNat lit
        alen := ks.alen + 1#32
        clOff := ks.clOff.set ks.nc.toNat ks.alen
        clSz := ks.clSz.set ks.nc.toNat 1#32
        nc := ks.nc + 1#32
        ticks := tk' }
    let nu := ks.hdrTail[4]?.getD 0#32
    let stF : KittenState :=
      if nu.toNat < E.effV then
        { st1 with units := st1.units.set nu.toNat ks.nc,
                   hdrTail := st1.hdrTail.set 4 (nu + 1#32) }
      else st1
    KittenInv E.cap P stF ∧ KittenTrailSynced stF ∧
      (∀ M, lit.toNat < 2 * M → KittenLitsBounded M ks → KittenLitsBounded M stF) := by
  intro st1 nu stF
  have hm := kittenSub_effV_bounds hE; have hmc := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv; have hcl := kittenInv_clauses_at hE hinv hmv
  have hnc1 : (ks.nc + 1#32).toNat = ks.nc.toNat + 1 := by bv_omega
  have hal1 : (ks.alen + 1#32).toNat = ks.alen.toNat + 1 := by
    unfold dimacsBound at hac; bv_omega
  have hstF_fields :
      stF.arena = ks.arena.set ks.alen.toNat lit ∧ stF.alen = ks.alen + 1#32 ∧
      stF.clOff = ks.clOff.set ks.nc.toNat ks.alen ∧ stF.clSz = ks.clSz.set ks.nc.toNat 1#32 ∧
      stF.nc = ks.nc + 1#32 ∧ stF.nv = ks.nv ∧ stF.max_v = ks.max_v ∧
      stF.max_orig = ks.max_orig ∧ stF.max_cl = ks.max_cl ∧ stF.acap = ks.acap ∧
      stF.nassump = ks.nassump ∧ stF.nkl = ks.nkl ∧ stF.nana = ks.nana ∧
      stF.incons = ks.incons ∧ stF.assump = ks.assump ∧ stF.flags = ks.flags ∧
      stF.vals = ks.vals ∧ stF.whead = ks.whead ∧ stF.wtail = ks.wtail ∧
      stF.wnext = ks.wnext ∧ stF.wblit = ks.wblit ∧ stF.trl = ks.trl ∧
      stF.trl_end = ks.trl_end ∧ stF.prop = ks.prop ∧ stF.unass = ks.unass ∧
      stF.lvl = ks.lvl ∧ stF.lvlArr = ks.lvlArr ∧ stF.rsn = ks.rsn := by
    dsimp only [stF]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hshF : stF.ShapesOk E := by
    have hsh1 : st1.ShapesOk E :=
      { hsh with
        clOff_len := by simp [st1, hsh.clOff_len]
        clSz_len := by simp [st1, hsh.clSz_len]
        arena_len := by simp [st1, hsh.arena_len] }
    dsimp only [stF]; split
    · exact { hsh1 with
        hdrTail_len := by simp [hsh1.hdrTail_len]
        units_len := by simp [hsh1.units_len] }
    · exact hsh1
  have hcl_old : ∀ c < ks.nc.toNat,
      kittenClauseOff stF c = kittenClauseOff ks c ∧
      kittenClauseSize stF c = kittenClauseSize ks c ∧
      kittenClauseLits stF c = kittenClauseLits ks c ∧
      stF.clSz[c]? = ks.clSz[c]? := fun c hc => by
    have hwf := hcl.cl_wf c hc
    have hoff : kittenClauseOff stF c = kittenClauseOff ks c := by
      unfold kittenClauseOff; rw [hstF_fields.2.2.1, List.getElem?_set_ne (by omega)]
    have hcs : stF.clSz[c]? = ks.clSz[c]? := by
      rw [hstF_fields.2.2.2.1, List.getElem?_set_ne (by omega)]
    have hsz : kittenClauseSize stF c = kittenClauseSize ks c := by
      unfold kittenClauseSize; rw [hcs]
    refine ⟨hoff, hsz, ?_, hcs⟩
    unfold kittenClauseLits; rw [hoff, hsz]; congr 1
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hstF_fields.1, List.length_set]
    · intro k hk1 _
      have hk_lt : k < kittenClauseSize ks c := by simp [List.length_take] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop, hstF_fields.1]
      have hne : ks.alen.toNat ≠ kittenClauseOff ks c + k := by have := hwf.1; omega
      rw [List.getElem_set_ne hne]
  have hnew_off : kittenClauseOff stF ks.nc.toNat = ks.alen.toNat := by
    unfold kittenClauseOff
    rw [hstF_fields.2.2.1, List.getElem?_set_self (by rw [hsh.clOff_len]; exact hnc_lt),
      Option.getD_some]
  have hnew_cs : stF.clSz[ks.nc.toNat]? = some 1#32 := by
    rw [hstF_fields.2.2.2.1, List.getElem?_set_self (by rw [hsh.clSz_len]; exact hnc_lt)]
  have hnew_sz : kittenClauseSize stF ks.nc.toNat = 1 := by
    unfold kittenClauseSize; rw [hnew_cs]; decide
  have hnew_lits : kittenClauseLits stF ks.nc.toNat = [lit.toNat] := by
    unfold kittenClauseLits; rw [hnew_off, hnew_sz, hstF_fields.1]
    have har_lt : ks.alen.toNat < ks.arena.length := by rw [hsh.arena_len]; omega
    have h1 : ((ks.arena.set ks.alen.toNat lit).drop ks.alen.toNat).take 1 = [lit] := by
      apply List.ext_getElem
        (by simp only [List.length_take, List.length_drop, List.length_set,
          List.length_cons, List.length_nil]; omega)
      intro k hk1 _
      have hk0 : k = 0 := by simp [List.length_take] at hk1; omega
      subst hk0
      rw [List.getElem_cons_zero]
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
      exact List.getElem_set_self (by rw [List.length_set]; exact har_lt)
    rw [h1]; rfl
  have hclF : KittenClausesOk E P stF := by
    refine ⟨by rw [hstF_fields.2.2.2.2.2.2.2.2.2.1]; exact hcl.acap_eq,
      by rw [hstF_fields.2.2.2.2.2.2.1]; exact hcl.max_v_eq,
      by rw [hstF_fields.2.2.2.2.2.2.2.1]; exact hcl.max_orig_eq,
      by rw [hstF_fields.2.2.2.2.2.2.2.2.1]; exact hcl.max_cl_eq,
      by rw [hstF_fields.2.2.2.2.2.1]; exact hcl.nv_le,
      by rw [hstF_fields.2.2.2.2.1, hnc1]; omega,
      by rw [hstF_fields.2.1, hal1]; exact hfit,
      by rw [hstF_fields.2.2.2.2.2.2.2.2.2.2.1]; exact hcl.nassump_le,
      by rw [hstF_fields.2.2.2.2.2.2.2.2.2.2.2.1]; exact hcl.nkl_le,
      by rw [hstF_fields.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hcl.nana_le,
      ?_, ?_, ?_, ?_, ?_,
      by rw [hstF_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hcl.incons_ok,
      by rw [hstF_fields.2.2.2.2.2.2.2.2.2.2.1, hstF_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hstF_fields.2.2.2.2.2.1]; exact hcl.assump_ok,
      by rw [hstF_fields.2.2.2.2.2.1, hstF_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
         exact hcl.flags_clean⟩
    · dsimp only [stF]; split
      · rename_i hlt
        have hnu1 : (nu + 1#32).toNat = nu.toNat + 1 := by bv_omega
        change ((st1.hdrTail.set 4 (nu + 1#32))[4]?.getD 0#32).toNat ≤ E.effV
        rw [List.getElem?_set_self (by simp [st1, hsh.hdrTail_len]), Option.getD_some, hnu1]; omega
      · exact hcl.nunits_le
    · intro c hc; rw [hstF_fields.2.2.2.2.1, hnc1] at hc
      by_cases hlt : c < ks.nc.toNat
      · have ho := hcl_old c hlt; have hw := hcl.cl_wf c hlt
        refine ⟨by rw [ho.1, ho.2.1, hstF_fields.2.1, hal1]; omega,
          by rw [ho.2.2.1, hstF_fields.2.2.2.2.2.1]; exact hw.2.1,
          by rw [ho.2.2.1]; exact hw.2.2.1,
          by rw [ho.2.2.2]; exact hw.2.2.2.1,
          fun hlrn => by
            rw [ho.2.2.2] at hlrn ⊢
            obtain ⟨hle, hmono_a, hant⟩ := hw.2.2.2.2 hlrn
            refine ⟨by rw [ho.1]; exact hle,
              fun c1 hc1 => by
                rw [(hcl_old c1 (by omega)).1, (hcl_old c1 (by omega)).2.1, ho.1]
                exact hmono_a c1 hc1,
              fun j hj => ?_⟩
            have hlt_a : kittenClauseOff ks c - ((ks.clSz[c]?.getD 0#32) >>> 16).toNat + j <
                ks.alen.toNat := by have := hw.1; omega
            rw [ho.1, hstF_fields.1, List.getElem?_set_ne (by omega)]
            exact hant j hj⟩
      · have hce : c = ks.nc.toNat := by omega
        subst hce
        refine ⟨by rw [hnew_off, hnew_sz, hstF_fields.2.1, hal1]; exact Nat.le_refl _,
          fun l hl => by
            rw [hnew_lits] at hl; simp at hl; subst hl
            rw [hstF_fields.2.2.2.2.2.1]; exact hlit_nv,
          by rw [hnew_lits]; exact hent,
          by rw [hnew_cs]; decide,
          fun hlrn => by rw [hnew_cs] at hlrn; simp at hlrn⟩
    · intro c1 c2 h12 hc2; rw [hstF_fields.2.2.2.2.1, hnc1] at hc2
      have ho1 := hcl_old c1 (by omega)
      rw [ho1.1, ho1.2.1]
      by_cases h2e : c2 = ks.nc.toNat
      · subst h2e; rw [hnew_off]; exact (hcl.cl_wf c1 (by omega)).1
      · rw [(hcl_old c2 (by omega)).1]; exact hcl.cl_mono c1 c2 h12 (by omega)
    · intro i hi
      by_cases hlt : nu.toNat < E.effV
      · have hstF_u : stF.units = st1.units.set nu.toNat ks.nc := by
          dsimp only [stF]; simp only [hlt, ↓reduceIte]
        have hstF_ht : stF.hdrTail = st1.hdrTail.set 4 (nu + 1#32) := by
          dsimp only [stF]; simp only [hlt, ↓reduceIte]
        have hnu1 : (nu + 1#32).toNat = nu.toNat + 1 := by bv_omega
        have hi' : i < nu.toNat + 1 := by
          rw [hstF_ht, List.getElem?_set_self (by simp [st1, hsh.hdrTail_len]),
            Option.getD_some, hnu1] at hi
          exact hi
        rw [hstF_u]
        by_cases hie : i = nu.toNat
        · subst hie
          have hu_get : (st1.units.set nu.toNat ks.nc)[nu.toNat]?.getD 0#32 = ks.nc := by
            rw [List.getElem?_set_self (by simp [st1, hsh.units_len]; exact hlt),
              Option.getD_some]
          rw [hu_get, hstF_fields.2.2.2.2.1, hnc1, hnew_sz]
          exact ⟨by omega, rfl⟩
        · have hi_old : i < nu.toNat := by omega
          obtain ⟨hu_nc, hu_sz⟩ := hcl.units_ok i hi_old
          have hu_eq : (st1.units.set nu.toNat ks.nc)[i]? = ks.units[i]? :=
            List.getElem?_set_ne (Ne.symm hie)
          have hco := hcl_old (ks.units[i]?.getD 0#32).toNat hu_nc
          rw [hu_eq, hstF_fields.2.2.2.2.1, hnc1, hco.2.1]
          exact ⟨by omega, hu_sz⟩
      · have hstF_u : stF.units = ks.units := by
          dsimp only [stF, st1]; simp only [hlt, ↓reduceIte]
        have hstF_ht : stF.hdrTail = ks.hdrTail := by
          dsimp only [stF, st1]; simp only [hlt, ↓reduceIte]
        rw [hstF_ht] at hi
        obtain ⟨hu_nc, hu_sz⟩ := hcl.units_ok i hi
        have hco := hcl_old (ks.units[i]?.getD 0#32).toNat hu_nc
        rw [hstF_u, hstF_fields.2.2.2.2.1, hnc1, hco.2.1]
        exact ⟨by omega, hu_sz⟩
    · have hf1 : stF.hdrTail[1]? = ks.hdrTail[1]? := by
        dsimp only [stF]; split
        · exact List.getElem?_set_ne (by decide)
        · rfl
      rw [hf1, hstF_fields.2.2.2.2.1, hnc1]
      rcases hcl.fail_cid_ok with hf | hf
      · exact Or.inl hf
      · exact Or.inr (by omega)
  obtain ⟨hwF, hbaF, hsyncF⟩ := k2_sz1_watches_assign_ok hE hinv hmv hsync hnc1 hcl_old
  refine ⟨kittenInv_of_sub hE hshF hclF hwF hbaF ?_, hsyncF, fun M hM hBM => ?_⟩
  · intro i hi
    rw [hstF_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hi
    rw [hstF_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hstF_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    rcases hinv.reasons i hi with hff | ⟨hr_lt, hmem, hall⟩
    · exact Or.inl hff
    · have ho := hcl_old _ hr_lt
      exact Or.inr ⟨by rw [hstF_fields.2.2.2.2.1, hnc1]; omega,
        by rw [ho.2.2.1]; exact hmem, fun l hl hne => by
          rw [ho.2.2.1] at hl; exact hall l hl hne⟩
  · refine ⟨fun cid hcid l hl => ?_, fun w hw hsz => by
      rw [hstF_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      rw [hstF_fields.2.2.2.2.1, hnc1] at hw
      by_cases hlt : w / 2 < ks.nc.toNat
      · have hsz_ks : 2 ≤ kittenClauseSize ks (w / 2) := by
          rw [← (hcl_old (w / 2) hlt).2.1]; exact hsz
        exact hBM.2 w (by omega) hsz_ks
      · have hce : w / 2 = ks.nc.toNat := by omega
        rw [hce, hnew_sz] at hsz; omega⟩
    rw [hstF_fields.2.2.2.2.1, hnc1] at hcid
    by_cases hlt : cid < ks.nc.toNat
    · rw [(hcl_old cid hlt).2.2.1] at hl; exact hBM.1 cid hlt l hl
    · have hce : cid = ks.nc.toNat := by omega
      subst hce; rw [hnew_lits] at hl; simp at hl; subst hl; exact hM

private abbrev k2AddStM (ks : KittenState) (ar : List (BitVec 32)) (sz : BitVec 32) : KittenState :=
  { ks with
    arena := ar, alen := ks.alen + sz,
    clOff := ks.clOff.set ks.nc.toNat ks.alen,
    clSz := ks.clSz.set ks.nc.toNat sz, nc := ks.nc + 1#32 }

public theorem kittenWatches_wtail_pre {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {l : BitVec 32} (hE : E.Valid) (hinv : KittenInv E.cap P ks)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hl : l.toNat < 2 * ks.nv.toNat) :
    (ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
        ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 ≠ ks.nc <<< 1)) ∧
    (ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
        ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 ≠ (ks.nc <<< 1 ||| 1#32))) := by
  have hmc := kittenSub_maxCl_bounds hE
  obtain ⟨chains, _, _, _, _, hwc, hbnd⟩ := hinv.watches
  have hwt := (hwc l.toNat hl).2
  cases hlast : (chains[l.toNat]?.getD []).getLast? with
  | none =>
    rw [hlast] at hwt
    exact ⟨Or.inl hwt, Or.inl hwt⟩
  | some w =>
    rw [hlast] at hwt
    have hw_lt := (hbnd l.toNat hl w (List.mem_of_getLast? hlast)).1
    have hbw_eq : ks.wtail[l.toNat]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 w := hwt
    rw [hbw_eq]
    have hw_b : w < 2 ^ 32 := by omega
    have hlt2mc : (BitVec.ofNat 32 w).toNat < 2 * E.maxCl := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_b]; omega
    have hne0 : BitVec.ofNat 32 w ≠ ks.nc <<< 1 := by bv_omega
    have hne1 : BitVec.ofNat 32 w ≠ (ks.nc <<< 1 ||| 1#32) := by
      have hnc_b : ks.nc.toNat < 32768 := by omega
      have h1 := k1_bv32_cid_w1 hnc_lt (by omega)
      intro heq
      have h2 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_b, h1.1] at h2
      omega
    exact ⟨Or.inr ⟨hlt2mc, hne0⟩, Or.inr ⟨hlt2mc, hne1⟩⟩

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
    dsimp only [ksF, ksW, k2AddStM, kittenWatchStep, kittenWatchStep0]; rfl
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
    (hgu_other : ∀ i < 64, i ≠ 5 → i ≠ 33 → gu'[i]? = gu[i]?)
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
    (hnc_lt : ks.nc.toNat < E.maxCl) (hsz2 : 2 ≤ sz.toNat) (hsz_max : sz.toNat ≤ 16383)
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
    refine FC.Head.head_wp_jump rfl rfl (hJi (0, ks.arena) m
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
              apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hAddTicks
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
                  have hxl0_nv : xs[0].toNat < 2 * ks.nv.toNat := by
                    have h0 := hxlits 0 (by omega)
                    rw [List.getElem?_eq_getElem hxs0, Option.getD_some] at h0; exact h0
                  have hxl1_nv : xs[1].toNat < 2 * ks.nv.toNat := by
                    have h1 := hxlits 1 (by omega)
                    rw [List.getElem?_eq_getElem hxs1, Option.getD_some] at h1; exact h1
                  have hwt0 := (kittenWatches_wtail_pre hE hinv hnc_lt hxl0_nv).1
                  have hwt1 := (kittenWatches_wtail_pre hE hinv hnc_lt hxl1_nv).2
                  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hWatch
                  refine ⟨E, { stM with ticks := tk' }, Rfr, hE, { hstM_sh with }, hmv, hmc,
                    hnc_lt, hxl0, hxl1, hwt0, hwt1,
                    sep_cast hm3_xs (by dsimp only [Rfr]; ac_rfl),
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

private def k2AddSz1TailExpr (E : KittenSub) (kPtr : BitVec 64) (nc : BitVec 32) :
    Expr Val Cont [.bool] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
    fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld =>
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm true, ())) Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
        args := (Arg.var ld, Arg.var E.mv32, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
        fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oUnits)), Arg.var p.fst, ()) } fun p =>
      Expr.store (t := i32) (Arg.var nc) (Arg.var p.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
          fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var ld, Arg.imm 1, ()) }
          fun p_1 =>
        Expr.store (t := i32) (Arg.var p_1.fst) (Arg.var p.fst) (Expr.jump Js.fst ())))
      (Expr.jump Js.fst ())

private theorem k2_add_clause_sz1_tail {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {L : KittenLayout} {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks st1t : KittenState} {xs gu' : List (BitVec 32)} {sz hw0 hw : BitVec 32}
    {Rfr : Mem 64 → Prop} {m2 : Mem 64}
    (hE : E.Valid) (hEcap : E.cap = L) (hmv_ks : ks.max_v = E.mv32)
    (hsh1t : st1t.ShapesOk E) (hnu_same : st1t.hdrTail[4]? = ks.hdrTail[4]?)
    (hst1t_eq : st1t.max_v = ks.max_v ∧ st1t.nv = ks.nv ∧ st1t.lvl = 0#32 ∧
      st1t.nassump = ks.nassump ∧ st1t.assump = ks.assump ∧ st1t.lvlArr = ks.lvlArr ∧
      st1t.rsn = ks.rsn ∧ st1t.flags = ks.flags ∧ st1t.vals = ks.vals ∧
      st1t.whead = ks.whead ∧ st1t.wtail = ks.wtail ∧
      st1t.trl = ks.trl ∧ st1t.trl_end = ks.trl_end)
    (hsz1 : sz.toNat = 1) (h0_xs : 0 < xs.length) (hgu'_33 : gu'[33]? = some hw)
    (hhwm0' : KittenHwmClean L hw0 ks)
    (hhwm_rel' : hw0 = 0xFFFFFFFF#32 ∧ hw = 0xFFFFFFFF#32 ∨
      hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw.toNat ∧ hw.toNat ≤ ks.max_v.toNat ∧
        ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw.toNat)
    (hinvF : KittenInv E.cap P
      (if (ks.hdrTail[4]?.getD 0#32).toNat < E.effV then
        { st1t with units := st1t.units.set (ks.hdrTail[4]?.getD 0#32).toNat ks.nc,
                    hdrTail := st1t.hdrTail.set 4 ((ks.hdrTail[4]?.getD 0#32) + 1#32) }
      else st1t))
    (hsyncF : KittenTrailSynced
      (if (ks.hdrTail[4]?.getD 0#32).toNat < E.effV then
        { st1t with units := st1t.units.set (ks.hdrTail[4]?.getD 0#32).toNat ks.nc,
                    hdrTail := st1t.hdrTail.set 4 ((ks.hdrTail[4]?.getD 0#32) + 1#32) }
      else st1t))
    (hbndF : ∀ M, xs[0].toNat < 2 * M → KittenLitsBounded M ks → KittenLitsBounded M
      (if (ks.hdrTail[4]?.getD 0#32).toNat < E.effV then
        { st1t with units := st1t.units.set (ks.hdrTail[4]?.getD 0#32).toNat ks.nc,
                    hdrTail := st1t.hdrTail.set 4 ((ks.hdrTail[4]?.getD 0#32) + 1#32) }
      else st1t))
    (hm2 : (kittenMem E kPtr st1t ⋆ Rfr) m2)
    (hfinish : ∀ (ok : Bool) (ks' : KittenState) {m' : Mem 64},
      (kittenMem E kPtr ks' ⋆ Rfr) m' →
      KittenInv L P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      ks'.lvl = 0#32 → ks'.nv = ks.nv → ks'.nassump = ks.nassump → ks'.assump = ks.assump →
      (ok = false → ks' = ks) →
      (2 ≤ sz.toNat → ks'.trl_end = ks.trl_end ∧ ks'.prop = ks.prop ∧
        ks'.unass = ks.unass ∧ ks'.incons = ks.incons) →
      KittenHwmClean L (gu'[33]?.getD 0#32) ks' →
      (∀ M, (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * M) →
        KittenLitsBounded M ks → (∀ l ∈ kittenTrailLits ks, l < 2 * M) →
        KittenLitsBounded M ks' ∧ (∀ l ∈ kittenTrailLits ks', l < 2 * M)) →
      Q (ok, ()) m') :
    wp Γ Q X (k2AddSz1TailExpr E kPtr ks.nc) m2 := by
  let nu := ks.hdrTail[4]?.getD 0#32
  let stF : KittenState :=
    if nu.toNat < E.effV then
      { st1t with
        units := st1t.units.set nu.toNat ks.nc
        hdrTail := st1t.hdrTail.set 4 (nu + 1#32) }
    else st1t
  have hhwm1 : KittenHwmClean L (gu'[33]?.getD 0#32) stF := by
    have hstF_eq : stF.max_v = ks.max_v ∧ stF.lvlArr = ks.lvlArr ∧ stF.rsn = ks.rsn ∧
        stF.flags = ks.flags ∧ stF.vals = ks.vals ∧ stF.whead = ks.whead ∧
        stF.wtail = ks.wtail := by
      dsimp only [stF]; split <;> exact ⟨hst1t_eq.1, hst1t_eq.2.2.2.2.2.1,
        hst1t_eq.2.2.2.2.2.2.1, hst1t_eq.2.2.2.2.2.2.2.1, hst1t_eq.2.2.2.2.2.2.2.2.1,
        hst1t_eq.2.2.2.2.2.2.2.2.2.1, hst1t_eq.2.2.2.2.2.2.2.2.2.2.1⟩
    rw [hgu'_33, Option.getD_some]
    refine k2_hwm_clean_of_range hhwm0' hstF_eq.1 ?_
    rcases hhwm_rel' with ⟨h0, h1⟩ | ⟨h0, h1, h2, _⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1, h2, fun v _ _ => by
        rw [hstF_eq.2.1, hstF_eq.2.2.1, hstF_eq.2.2.2.1, hstF_eq.2.2.2.2.1,
          hstF_eq.2.2.2.2.2.1, hstF_eq.2.2.2.2.2.2]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hnu_eq : (kittenHdrWords st1t)[116 / 4]'(by
      rw [kittenHdrWords_length hsh1t.hdrTail_len]; decide) = nu := by
    rw [k2_hdr_116 st1t hsh1t.hdrTail_len]; dsimp only [nu]; rw [hnu_same]
  have hm2u : K2AddMem E kPtr st1t Rfr m2 :=
    Eq.mp (congrFun (kittenMem_eq_add_fr E kPtr st1t Rfr) m2) hm2
  dsimp only [k2AddSz1TailExpr]
  dsimp only [K2AddMem] at hm2u
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [hnu_eq]
      refine wp_unroll_group fun Ju hJu => ?_
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hc_lt : nu < E.mv32 := by assumption
            have hnu_lt : nu.toNat < E.effV := by
              have := kittenSub_mv32_toNat hE; bv_omega
            have hnu_un : nu.toNat < st1t.units.length := by
              rw [hsh1t.units_len]; exact hnu_lt
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i _ pUn pUn_h _ _ mF pHu pHu_h _ hmF
                have hpkF := k2_hdr_set_nunits st1t (nu + 1#32) hsh1t.hdrTail_len pHu_h
                rw [pUn_h, hpkF] at hmF
                have hstF_t : stF = { st1t with
                    units := st1t.units.set nu.toNat ks.nc
                    hdrTail := st1t.hdrTail.set 4 (nu + 1#32) } := by
                  dsimp only [stF]; split
                  · rfl
                  · exact absurd hnu_lt ‹_›
                have hmF_k : (kittenMem E kPtr stF ⋆ Rfr) mF := by
                  rw [hstF_t, kittenMem_eq_add_fr]; dsimp only [nu]; exact hmF
                exact hfinish true stF hmF_k (hEcap ▸ hinvF)
                  (by rw [hstF_t, hst1t_eq.1, hmv_ks])
                  hsyncF (by rw [hstF_t]; exact hst1t_eq.2.2.1)
                  (by rw [hstF_t]; exact hst1t_eq.2.1)
                  (by rw [hstF_t]; exact hst1t_eq.2.2.2.1)
                  (by rw [hstF_t]; exact hst1t_eq.2.2.2.2.1)
                  (fun h => absurd h (by decide)) (fun h2 => by omega) hhwm1
                  (fun M hM hBM _ =>
                    ⟨hbndF M (by
                      have h0 := hM 0 (by omega)
                      rwa [List.getElem?_eq_getElem h0_xs, Option.getD_some] at h0) hBM,
                     by rw [hstF_t]
                        change ∀ l ∈ kittenTrailLits st1t, l < 2 * M
                        rwa [show kittenTrailLits st1t = kittenTrailLits ks by
                          unfold kittenTrailLits; rw [hst1t_eq.2.2.2.2.2.2.2.2.2.2.2.1,
                            hst1t_eq.2.2.2.2.2.2.2.2.2.2.2.2]]⟩)
        · ftactic =>
            have hc_ge : ¬ nu < E.mv32 := by assumption
            have hnu_ge : ¬ nu.toNat < E.effV := by
              have := kittenSub_mv32_toNat hE; bv_omega
            have hstF_f : stF = st1t := by
              dsimp only [stF]; split
              · exact absurd ‹_› hnu_ge
              · rfl
            have hmF_k : (kittenMem E kPtr stF ⋆ Rfr) m2 := by
              rw [hstF_f]; exact hm2
            exact hfinish true stF hmF_k (hEcap ▸ hinvF)
              (by rw [hstF_f, hst1t_eq.1, hmv_ks])
              hsyncF (by rw [hstF_f]; exact hst1t_eq.2.2.1)
              (by rw [hstF_f]; exact hst1t_eq.2.1)
              (by rw [hstF_f]; exact hst1t_eq.2.2.2.1)
              (by rw [hstF_f]; exact hst1t_eq.2.2.2.2.1)
              (fun h => absurd h (by decide)) (fun h2 => by omega) hhwm1
              (fun M hM hBM _ =>
                ⟨hbndF M (by
                  have h0 := hM 0 (by omega)
                  rwa [List.getElem?_eq_getElem h0_xs, Option.getD_some] at h0) hBM,
                 by rw [hstF_f]
                    change ∀ l ∈ kittenTrailLits st1t, l < 2 * M
                    rwa [show kittenTrailLits st1t = kittenTrailLits ks by
                      unfold kittenTrailLits; rw [hst1t_eq.2.2.2.2.2.2.2.2.2.2.2.1,
                        hst1t_eq.2.2.2.2.2.2.2.2.2.2.2.2]]⟩)

private abbrev K2HwmScanRel (effV : Nat) (xs : List (BitVec 32)) (hw0 : BitVec 32)
    (xi : Nat) (hw : BitVec 32) : Prop :=
  hw0 = 0xFFFFFFFF#32 ∧ hw = 0xFFFFFFFF#32 ∨
    hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw.toNat ∧ hw.toNat ≤ effV ∧
      ∀ i < xi, (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw.toNat

private theorem k2_hwm_scan_init {effV : Nat} {xs : List (BitVec 32)} {hw0 : BitVec 32}
    (hle : hw0 ≠ 0xFFFFFFFF#32 → hw0.toNat ≤ effV) :
    K2HwmScanRel effV xs hw0 0 hw0 := by
  by_cases hff : hw0 = 0xFFFFFFFF#32
  · exact Or.inl ⟨hff, hff⟩
  · exact Or.inr ⟨hff, Nat.le_refl _, hle hff, fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem k2_hwm_scan_bounds {E : KittenSub} (hE : E.Valid) {ks : KittenState}
    {xs : List (BitVec 32)} {sz : BitVec 32} {xi : Nat}
    (hxi : xi ≤ sz.toNat)
    (hsz_lt : sz.toNat < dimacsBound) (hsz_le : sz.toNat ≤ xs.length)
    (hnv_le : ks.nv.toNat ≤ E.effV)
    (hxlits : ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * ks.nv.toNat)
    (hlt : BitVec.ofNat 32 xi < sz) :
    xi < sz.toNat ∧ (BitVec.ofNat 32 xi).toNat < xs.length ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 xi)).toNat < xs.length ∧
    BitVec.ofNat 32 xi + (1 : BitVec 32) = BitVec.ofNat 32 (xi + 1) ∧
    (∀ hxi_xs : (BitVec.ofNat 32 xi).toNat < xs.length,
      ((xs[(BitVec.ofNat 32 xi).toNat]'hxi_xs >>> (1 : Nat)) + 1#32).toNat =
        (xs[xi]?.getD 0#32).toNat / 2 + 1 ∧
      ((xs[(BitVec.ofNat 32 xi).toNat]'hxi_xs >>> (1 : Nat)) + 1#32).toNat ≤ E.effV) := by
  have hev := kittenSub_effV_bounds hE
  unfold dimacsBound at hsz_lt hev
  have hxi_lt : xi < sz.toNat := by bv_omega
  have hxi_xs0 : (BitVec.ofNat 32 xi).toNat < xs.length := by bv_omega
  have hxi_sw : (BitVec.setWidth 64 (BitVec.ofNat 32 xi)).toNat < xs.length := by bv_omega
  have hxi_eq : (BitVec.ofNat 32 xi).toNat = xi := by bv_omega
  have hadd_bv : BitVec.ofNat 32 xi + (1 : BitVec 32) = BitVec.ofNat 32 (xi + 1) := by
    apply BitVec.eq_of_toNat_eq; bv_omega
  refine ⟨hxi_lt, hxi_xs0, hxi_sw, hadd_bv, fun hxi_xs => ?_⟩
  have hxl := hxlits xi hxi_lt
  have hxi_get : xs[(BitVec.ofNat 32 xi).toNat]'hxi_xs = xs[xi]'(by omega) := by congr 1
  have hxv_eq : ((xs[(BitVec.ofNat 32 xi).toNat]'hxi_xs >>> (1 : Nat)) + 1#32).toNat =
      (xs[xi]?.getD 0#32).toNat / 2 + 1 := by
    rw [hxi_get, List.getElem?_eq_getElem (by omega : xi < xs.length), Option.getD_some]
    rw [List.getElem?_eq_getElem (by omega : xi < xs.length), Option.getD_some] at hxl
    bv_omega
  exact ⟨hxv_eq, by rw [hxv_eq]; omega⟩

private theorem k2_hwm_scan_step_lt {effV : Nat} {xs : List (BitVec 32)}
    {hw0 hw cand : BitVec 32} {xi : Nat}
    (hrel : K2HwmScanRel effV xs hw0 xi hw) (hne_hw : hw ≠ 0xFFFFFFFF#32)
    (hlt : hw < cand) (hxv_eq : cand.toNat = (xs[xi]?.getD 0#32).toNat / 2 + 1)
    (hxv_le : cand.toNat ≤ effV) :
    K2HwmScanRel effV xs hw0 (xi + 1) cand := by
  have hlt_hw : hw.toNat < cand.toNat := by bv_omega
  rcases hrel with ⟨_, hff⟩ | ⟨h0ne, hlo, _, halt⟩
  · exact absurd hff hne_hw
  · refine Or.inr ⟨h0ne, Nat.le_trans hlo (Nat.le_of_lt hlt_hw), hxv_le, fun i hi => ?_⟩
    by_cases hii : i = xi
    · subst hii; rw [hxv_eq]; exact Nat.le_refl _
    · exact Nat.le_trans (halt i (by omega)) (Nat.le_of_lt hlt_hw)

private theorem k2_hwm_scan_step_ge {effV : Nat} {xs : List (BitVec 32)}
    {hw0 hw cand : BitVec 32} {xi : Nat}
    (hrel : K2HwmScanRel effV xs hw0 xi hw) (hnot : ¬ hw < cand)
    (hxv_eq : cand.toNat = (xs[xi]?.getD 0#32).toNat / 2 + 1) :
    K2HwmScanRel effV xs hw0 (xi + 1) hw := by
  have hhc : (xs[xi]?.getD 0#32).toNat / 2 + 1 ≤ hw.toNat := by rw [← hxv_eq]; bv_omega
  rcases hrel with h1 | ⟨h0ne, hlo, hhi, halt⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h0ne, hlo, hhi, fun i hi => ?_⟩
    by_cases hii : i = xi
    · subst hii; exact hhc
    · exact halt i (by omega)

private theorem k2_hwm_scan_step_ff {E : KittenSub} (hE : E.Valid) {xs : List (BitVec 32)}
    {hw0 hw : BitVec 32} {xi : Nat}
    (hrel : K2HwmScanRel E.effV xs hw0 xi hw) (hff : hw = 0xFFFFFFFF#32) :
    K2HwmScanRel E.effV xs hw0 (xi + 1) hw := by
  have hev := kittenSub_effV_bounds hE; unfold dimacsBound at hev
  rcases hrel with h1 | ⟨_, _, hhi, _⟩
  · exact Or.inl h1
  · rw [hff] at hhi; change 0xFFFFFFFF ≤ E.effV at hhi; omega

private abbrev K2GuUpdPost (hp pGu lits_ptr pScr : BitVec 64) (hdrTail : List (BitVec 64))
    (gu xs scr : List (BitVec 32)) (hw : BitVec 32) (R : Mem 64 → Prop) (m1 : Mem 64) : Prop :=
  ∃ gu' : List (BitVec 32),
    gu'.length = 64 ∧ (∀ i < 64, i ≠ 5 → i ≠ 33 → gu'[i]? = gu[i]?) ∧
    gu'[33]? = some hw ∧
    (array (t := i64) (hp + 32#64) hdrTail ⋆
      (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆
        (array (t := i32) pScr scr ⋆ R)))) m1

private theorem k2_gu_upd_ne {hp pGu lits_ptr pScr : BitVec 64} {hdrTail : List (BitVec 64)}
    {gu xs scr : List (BitVec 32)} {miv hw : BitVec 32} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hgu_len : gu.length = 64)
    (hmGu33 : (array (t := i32) lits_ptr xs ⋆
      (array (t := i64) (hp + 32#64) hdrTail ⋆
        (array (t := i32) pGu ((gu.set (20 / 4) miv).set (132 / 4) hw) ⋆
          (array (t := i32) pScr scr ⋆ R)))) m1) :
    K2GuUpdPost hp pGu lits_ptr pScr hdrTail gu xs scr hw R m1 := by
  rw [show (20 / 4 : Nat) = 5 from rfl, show (132 / 4 : Nat) = 33 from rfl] at hmGu33
  exact ⟨(gu.set 5 miv).set 33 hw, by simp [hgu_len],
    fun i _ h5 h33 => by
      rw [List.getElem?_set_ne (Ne.symm h33), List.getElem?_set_ne (Ne.symm h5)],
    List.getElem?_set_self (by rw [List.length_set, hgu_len]; decide),
    sep_cast hmGu33 (by ac_rfl)⟩

private theorem k2_gu_upd_ff {E : KittenSub} (hE : E.Valid)
    {hp pGu lits_ptr pScr : BitVec 64} {hdrTail : List (BitVec 64)}
    {gu xs scr : List (BitVec 32)} {hw0 miv hw : BitVec 32} {sz : BitVec 32}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hgu_len : gu.length = 64) (hgu33_lt : 33 < gu.length) (hhw0_def : hw0 = gu[33])
    (hrel : K2HwmScanRel E.effV xs hw0 sz.toNat hw) (hff : hw = 0xFFFFFFFF#32)
    (hmGu5 : (array (t := i32) lits_ptr xs ⋆
      (array (t := i64) (hp + 32#64) hdrTail ⋆
        (array (t := i32) pGu (gu.set (20 / 4) miv) ⋆
          (array (t := i32) pScr scr ⋆ R)))) m1) :
    K2GuUpdPost hp pGu lits_ptr pScr hdrTail gu xs scr hw R m1 := by
  have hev := kittenSub_effV_bounds hE; unfold dimacsBound at hev
  have hhw0_ff : hw0 = 0xFFFFFFFF#32 := by
    rcases hrel with ⟨h0, _⟩ | ⟨_, _, hhi, _⟩
    · exact h0
    · rw [hff] at hhi; change 0xFFFFFFFF ≤ E.effV at hhi; omega
  rw [show (20 / 4 : Nat) = 5 from rfl] at hmGu5
  have hgu5_33 : (gu.set 5 miv)[33]? = some hw0 := by
    rw [List.getElem?_set_ne (by decide), List.getElem?_eq_getElem hgu33_lt, ← hhw0_def]
  exact ⟨gu.set 5 miv, by simp [hgu_len],
    fun i _ h5 _ => List.getElem?_set_ne (Ne.symm h5),
    by rw [hgu5_33, hhw0_ff, hff], sep_cast hmGu5 (by ac_rfl)⟩

private theorem k2_add_sz1_pre_bounds {E : KittenSub} (hE : E.Valid) {P : (Nat → Bool) → Prop}
    {ks : KittenState} {xs : List (BitVec 32)} {sz : BitVec 32}
    (hsh : ks.ShapesOk E) (hcl : KittenClausesOk E P ks) (hmc_ks : ks.max_cl = E.mc32)
    (hsz_le : sz.toNat ≤ xs.length)
    (hxlits : ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * ks.nv.toNat)
    (hsz_eq1 : sz = 1#32) (hnl : ¬ ks.nc ≥ (kittenHdrWords ks)[92 / 4]'
      (by rw [kittenHdrWords_length hsh.hdrTail_len]; decide))
    (hnot : ¬ ks.alen + 1#32 > ks.acap) :
    sz.toNat = 1 ∧ ks.nc.toNat < E.maxCl ∧ ks.alen.toNat + 1 ≤ E.acap ∧
    0 < xs.length ∧ (∀ h0 : 0 < xs.length, xs[0].toNat < 2 * ks.nv.toNat ∧
      (xs.take sz.toNat).map BitVec.toNat = [xs[0].toNat]) ∧
    ks.alen.toNat < ks.arena.length ∧ ks.nc.toNat < ks.clOff.length ∧
    ks.nc.toNat < ks.clSz.length := by
  have hac_b := kittenSub_acap_bounds hE
  have hsz1 : sz.toNat = 1 := by bv_omega
  have hmc_h : (kittenHdrWords ks)[92 / 4]'
      (by rw [kittenHdrWords_length hsh.hdrTail_len]; decide) = E.mc32 := hmc_ks
  have hnc_lt : ks.nc.toNat < E.maxCl := by
    rw [hmc_h] at hnl; have := kittenSub_mc32_toNat hE; grind
  have hca1 : ks.acap.toNat = E.acap := by
    unfold dimacsBound at hac_b; have := hcl.acap_eq; grind
  have hfit : ks.alen.toNat + 1 ≤ E.acap := by
    have := hcl.alen_le; unfold dimacsBound at hac_b; grind
  have h0_xs : 0 < xs.length := by omega
  refine ⟨hsz1, hnc_lt, hfit, h0_xs, fun _ => ⟨?_, ?_⟩,
    by rw [hsh.arena_len]; omega, by rw [hsh.clOff_len]; exact hnc_lt,
    by rw [hsh.clSz_len]; exact hnc_lt⟩
  · have := hxlits 0 (by omega)
    rwa [List.getElem?_eq_getElem h0_xs, Option.getD_some] at this
  · rw [hsz1]; cases xs with
    | nil => simp at h0_xs
    | cons x t => simp

private theorem k2_add_ge2_pre_bounds {E : KittenSub} (hE : E.Valid) {P : (Nat → Bool) → Prop}
    {ks : KittenState} {sz : BitVec 32}
    (hsh : ks.ShapesOk E) (hcl : KittenClausesOk E P ks) (hmc_ks : ks.max_cl = E.mc32)
    (_hsz_lt : sz.toNat < dimacsBound)
    (h0 : sz ≠ 0#32) (h1 : sz ≠ 1#32) (hmax : ¬ sz > 16383#32)
    (hnl : ¬ ks.nc ≥ (kittenHdrWords ks)[92 / 4]'
      (by rw [kittenHdrWords_length hsh.hdrTail_len]; decide))
    (hnot : ¬ ks.alen + sz > ks.acap) :
    2 ≤ sz.toNat ∧ sz.toNat ≤ 16383 ∧ ks.nc.toNat < E.maxCl ∧
    ks.alen.toNat + sz.toNat ≤ E.acap := by
  have hac_b := kittenSub_acap_bounds hE
  have hmc_h : (kittenHdrWords ks)[92 / 4]'
      (by rw [kittenHdrWords_length hsh.hdrTail_len]; decide) = E.mc32 := hmc_ks
  refine ⟨by grind, by bv_omega,
    by rw [hmc_h] at hnl; have := kittenSub_mc32_toNat hE; grind, ?_⟩
  have hca1 : ks.acap.toNat = E.acap := by
    unfold dimacsBound at hac_b; have := hcl.acap_eq; grind
  have := hcl.alen_le; unfold dimacsBound at hac_b _hsz_lt; grind

private theorem k2_add_scratch_mem {pScr hp pGu lits_ptr kPtr : BitVec 64}
    {L : KittenLayout} {ks : KittenState} {E : KittenSub}
    {hdrTail : List (BitVec 64)} {scr gu' xs : List (BitVec 32)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hL : L.Valid) (hscr_len' : scr.length = L.scrLen)
    (hks_def : ks = kittenStateOfScratch L scr)
    (hE_def : E = kittenSubOf L ks.max_v.toNat)
    (hkPtr_def : kPtr = L.kPtr pScr)
    (hm1 : (array (t := i64) (hp + 32#64) hdrTail ⋆
      (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆
        (array (t := i32) pScr scr ⋆ R)))) m1) :
    (kittenMem E kPtr ks ⋆
      (array (t := i32) pScr (scr.take L.k6Base) ⋆
        (array (t := i64) (hp + 32#64) hdrTail ⋆
          (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆ R))))) m1 := by
  have h_scr : array (t := i32) pScr scr =
      (array (t := i32) pScr (scr.take L.k6Base) ⋆ kittenMem E kPtr ks) := by
    rw [hkPtr_def, hE_def]; rw [hks_def]
    exact array_scratch_eq_kitten (p := pScr) hL hscr_len'
  have hm1' : (array (t := i32) pScr scr ⋆
      (array (t := i64) (hp + 32#64) hdrTail ⋆
        (array (t := i32) pGu gu' ⋆ (array (t := i32) lits_ptr xs ⋆ R)))) m1 :=
    sep_cast hm1 (by ac_rfl)
  rw [h_scr] at hm1'
  exact sep_cast hm1' (by ac_rfl)

private abbrev K2AddFinish (L : KittenLayout) (E : KittenSub) (P : (Nat → Bool) → Prop)
    (kPtr : BitVec 64) (ks : KittenState) (xs gu' : List (BitVec 32)) (sz : BitVec 32)
    (Rfr : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (ks' : KittenState) {m' : Mem 64},
    (kittenMem E kPtr ks' ⋆ Rfr) m' →
    KittenInv L P ks' → ks'.max_v = E.mv32 →
    KittenTrailSynced ks' → ks'.lvl = 0#32 → ks'.nv = ks.nv →
    ks'.nassump = ks.nassump → ks'.assump = ks.assump →
    (ok = false → ks' = ks) →
    (2 ≤ sz.toNat → ks'.trl_end = ks.trl_end ∧
      ks'.prop = ks.prop ∧ ks'.unass = ks.unass ∧
      ks'.incons = ks.incons) →
    KittenHwmClean L (gu'[33]?.getD 0#32) ks' →
    (∀ M, (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * M) →
      KittenLitsBounded M ks →
      (∀ l ∈ kittenTrailLits ks, l < 2 * M) →
      KittenLitsBounded M ks' ∧ (∀ l ∈ kittenTrailLits ks', l < 2 * M)) →
    Q (ok, ()) m'

private theorem k2_add_unpack_pre {P : (Nat → Bool) → Prop} {cap pScr pGu : BitVec 64}
    {hdrTail : List (BitVec 64)} {gu scr xs : List (BitVec 32)} {sz : BitVec 32}
    {L : KittenLayout} {ks : KittenState} {E : KittenSub}
    (hpre : KittenAddClauseFullPre P cap pScr pGu hdrTail gu scr xs sz)
    (hL_def : L = kittenLayoutOfCap cap.toNat)
    (hks_def : ks = kittenStateOfScratch L scr)
    (hE_def : E = kittenSubOf L ks.max_v.toNat) :
    L.Valid ∧ E.Valid ∧ E.cap = L ∧
    KittenInv L P ks ∧ KittenInv E.cap P ks ∧ KittenTrailSynced ks ∧ ks.lvl = 0#32 ∧
    (∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * ks.nv.toNat) ∧
    ks.ShapesOk E ∧ KittenClausesOk E P ks ∧ ks.max_v = E.mv32 ∧ ks.max_cl = E.mc32 ∧
    ks.nv.toNat ≤ E.effV ∧ 33 < gu.length ∧ 5 < gu.length ∧
    scr.length = L.scrLen ∧
    (BitVec.ofNat 64 (kittenMaxVars cap.toNat)).setWidth 32 = L.mv32 ∧
    hdrTail[400 / 8]'(by rw [hpre.hdr_len]; decide) = pGu ∧
    hdrTail[888 / 8]'(by rw [hpre.hdr_len]; decide) = pScr ∧
    hdrTail[896 / 8]'(by rw [hpre.hdr_len]; decide) = cap := by
  have hL : L.Valid := hL_def ▸ kittenLayoutOfCap_valid hpre.scr_ge hpre.scr_lt
  have hE : E.Valid := hE_def ▸ kittenSubOf_valid hL ks.max_v.toNat
  have hEcap : E.cap = L := hE_def ▸ kittenSubOf_cap L ks.max_v.toNat
  have hinvL : KittenInv L P ks := by rw [hks_def, hL_def]; exact hpre.inv
  have hsync : KittenTrailSynced ks := by rw [hks_def, hL_def]; exact hpre.sync
  have hlvl0 : ks.lvl = 0#32 := by rw [hks_def, hL_def]; exact hpre.lvl_zero
  have hxlits : ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 * ks.nv.toNat := by
    rw [hks_def, hL_def]; exact hpre.xs_lt
  have hsh : ks.ShapesOk E := hE_def ▸ hinvL.shapes
  have hcl : KittenClausesOk E P ks := hE_def ▸ hinvL.clauses
  have hL_scr : L.scrLen = cap.toNat := hL_def ▸ kittenLayoutOfCap_scrLen hpre.scr_ge
  refine ⟨hL, hE, hEcap, hinvL, hEcap ▸ hinvL, hsync, hlvl0, hxlits,
    hsh, hcl, hcl.max_v_eq, hcl.max_cl_eq, hcl.nv_le,
    by rw [hpre.gu_len]; decide, by rw [hpre.gu_len]; decide,
    hpre.scr_len.trans hL_scr.symm, hL_def ▸ kittenHdr_mv32_eq hpre.scr_ge, ?_, ?_, ?_⟩
  · have := hpre.hdr_gu
    rwa [List.getElem?_eq_getElem (by rw [hpre.hdr_len]; decide), Option.some.injEq] at this
  · have := hpre.hdr_scr
    rwa [List.getElem?_eq_getElem (by rw [hpre.hdr_len]; decide), Option.some.injEq] at this
  · have := hpre.hdr_cap
    rwa [List.getElem?_eq_getElem (by rw [hpre.hdr_len]; decide), Option.some.injEq] at this

/-- Full-strength `FullMem`-free FrameCalc WP proof for `kitten_add_clause`. -/
public theorem kitten_add_clause_full_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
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
  obtain ⟨hL, hE, hEcap, hinvL, hinvE, hsync, hlvl0, hxlits, hsh, hcl, hmv_ks, hmc_ks,
    hnv_le, hgu33_lt, hgu5_lt, hscr_len', hmv32, hpGu_eq, hpScr_eq, hcap_eq⟩ :=
    k2_add_unpack_pre hpre hL_def hks_def hE_def
  obtain ⟨hw0, hhw0_def⟩ : ∃ hw0, hw0 = gu[33] := ⟨_, rfl⟩
  obtain ⟨miv0, hmiv0_def⟩ : ∃ miv0, miv0 = gu[5] := ⟨_, rfl⟩
  have hhwm0' : KittenHwmClean L hw0 ks := by
    rw [hhw0_def, hks_def, hL_def]; simpa [List.getElem?_eq_getElem hgu33_lt] using hpre.hwmClean
  have hm_top : (array (t := i64) (hp + 32#64) hdrTail ⋆
      (array (t := i32) pGu gu ⋆ (array (t := i32) lits_ptr xs ⋆
        (array (t := i32) pScr scr ⋆ R)))) m := sep_cast hm (by ac_rfl)
  clear hm
  unfold Func.wp kitten_add_clause_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [hpGu_eq, show gu[132 / 4] = hw0 from hhw0_def.symm,
        show gu[20 / 4] = miv0 from hmiv0_def.symm]
      have hhw0_le : hw0 ≠ 0xFFFFFFFF#32 → hw0.toNat ≤ E.effV := fun hne => by
        rcases hhwm0' with hff | ⟨_, _, _, hle, _⟩
        · exact absurd hff hne
        · have heff := kittenSub_mv32_toNat hE; rw [← hmv_ks] at heff; omega
      refine wp_while_state (ts := [i32, i32, i32]) (α := Nat × BitVec 32 × BitVec 32)
        (fun p => (p.2.1, p.2.2, BitVec.ofNat 32 p.1, ())) (fun p => sz.toNat - p.1)
        (fun p m' => p.1 ≤ sz.toNat ∧ K2HwmScanRel E.effV xs hw0 p.1 p.2.1 ∧ m' = m) ?_ ?_
      · intro _Jlp hJlp
        exact FC.Head.head_wp_jump rfl rfl (hJlp (0, hw0, miv0) m
          ⟨Nat.zero_le _, k2_hwm_scan_init hhw0_le, rfl⟩)
      · rintro _Jlp ⟨xi, hw, miv⟩ m_lp ⟨hxi, hrel, hm_lp⟩ ih
        rw [Blocks.get_here]; dsimp only
        have hm_xs : (array (t := i32) lits_ptr xs ⋆
            (array (t := i64) (hp + 32#64) hdrTail ⋆
              (array (t := i32) pGu gu ⋆
                (array (t := i32) pScr scr ⋆ R)))) m_lp :=
          hm_lp.symm ▸ sep_cast hm_top (by ac_rfl)
        sym =>
          fsteps_nogrp
          · ftactic =>
              obtain ⟨hxi_lt, hxi_xs, hxi_sw, hadd_bv, hxv_b⟩ :=
                k2_hwm_scan_bounds hE hxi hpre.sz_lt hpre.sz_le hnv_le hxlits (by assumption)
              obtain ⟨hxv_eq, hxv_le⟩ := hxv_b hxi_xs
              clear hm_top
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state1 (α := BitVec 32) id (fun _ m1 => m1 = m) ?_ ?_
                  · rintro _Jm miv1 m1 hm1
                    rw [Blocks.get_here]
                    refine wp_unroll_group fun Jhw hJhw => ?_
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rw [hadd_bv]
                          exact ih (xi + 1, (xs[(BitVec.ofNat 32 xi).toNat] >>> (1 : Nat)) + 1#32,
                            miv1) m1 (by omega) ⟨by omega,
                              k2_hwm_scan_step_lt hrel (by assumption) (by assumption)
                                hxv_eq hxv_le, hm1⟩
                      · ftactic =>
                          rw [hadd_bv]
                          exact ih (xi + 1, hw, miv1) m1 (by omega) ⟨by omega,
                            k2_hwm_scan_step_ge hrel (by assumption) hxv_eq, hm1⟩
                      · ftactic =>
                          rw [hadd_bv]
                          exact ih (xi + 1, hw, miv1) m1 (by omega) ⟨by omega,
                            k2_hwm_scan_step_ff hE hrel (by assumption), hm1⟩
                  · intro _Jm hJm
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hm_lp
                      · ftactic => exact hm_lp
          · ftactic =>
              have hxi_eq : xi = sz.toNat := by
                have hnot : ¬ BitVec.ofNat 32 xi < sz := by assumption
                have := hpre.sz_lt; bv_omega
              subst hxi_eq
              clear hm_xs
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i _ pGu5 pGu5_h _ hmGu5
                  rw [pGu5_h] at hmGu5
                  refine wp_join0 (K2GuUpdPost hp pGu lits_ptr pScr hdrTail gu xs scr hw R) ?_ ?_
                  · rintro _Jgu m1 ⟨gu', hgu'_len, hgu_other, hgu'_33, hm1⟩
                    clear hmGu5 hm_top
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rw [hcap_eq]
                        apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hMaxV
                        dsimp only [kittenMaxVarsSpec]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exfalso
                              have h0 : BitVec.setWidth 32
                                  (BitVec.ofNat 64 (kittenMaxVars cap.toNat)) = 0#32 := by
                                assumption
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
                              have hhwm_rel' : hw0 = 0xFFFFFFFF#32 ∧ hw = 0xFFFFFFFF#32 ∨
                                  hw0 ≠ 0xFFFFFFFF#32 ∧ hw0.toNat ≤ hw.toNat ∧
                                  hw.toNat ≤ ks.max_v.toNat ∧
                                  ∀ i < sz.toNat,
                                    (xs[i]?.getD 0#32).toNat / 2 + 1 ≤ hw.toNat := by
                                rw [hmv_ks, kittenSub_mv32_toNat hE]; exact hrel
                              have hfinish : K2AddFinish L E P kPtr ks xs gu' sz Rfr Q := by
                                subst hkPtr_def; subst hE_def; subst hks_def; subst hL_def
                                exact k2_add_finish hpre hgu'_len hgu_other hgu'_33 hhw0_def
                                  hhwm_rel' hQ
                              have hhwm_id := k2_add_clause_hwm_id hgu'_33 hhwm0' hhwm_rel'
                              have hmK0 : (kittenMem E kPtr ks ⋆ Rfr) m1 :=
                                k2_add_scratch_mem hL hscr_len' hks_def hE_def hkPtr_def hm1
                              have hmAdd := k2_add_unfold_mem
                                (sep_cast hmK0 (by dsimp only [Rfr]; ac_rfl) :
                                  (kittenMem E kPtr ks ⋆
                                    (array (t := i32) lits_ptr xs ⋆
                                      (array (t := i32) pScr (scr.take L.k6Base) ⋆
                                      (array (t := i64) (hp + 32#64) hdrTail ⋆
                                        (array (t := i32) pGu gu' ⋆ R))))) m1)
                              have mkK : Unit → (kittenMem E kPtr ks ⋆ Rfr) m1 := fun _ => hmK0
                              have hkh : (kittenHdrWords ks).length = 32 :=
                                kittenHdrWords_length hsh.hdrTail_len
                              have hmv_h : (kittenHdrWords ks)[84 / 4]'(by omega) = E.mv32 :=
                                hmv_ks
                              have hmc_h : (kittenHdrWords ks)[92 / 4]'(by omega) = E.mc32 :=
                                hmc_ks
                              clear hm1 hmK0
                              generalize hRother : (array (t := i32) pScr (scr.take L.k6Base) ⋆
                                (array (t := i64) (hp + 32#64) hdrTail ⋆
                                  (array (t := i32) pGu gu' ⋆ R))) = Rother at hmAdd
                              have hretFalse : Q (false, ()) m1 :=
                                hfinish false ks (mkK ()) hinvL hmv_ks hsync hlvl0
                                  rfl rfl rfl (fun _ => rfl)
                                  (fun _ => ⟨rfl, rfl, rfl, rfl⟩) hhwm_id
                                  (fun _ _ hB hT => ⟨hB, hT⟩)
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hsz0 : sz.toNat = 0 := by
                                      have h0 : sz = 0#32 := by assumption
                                      bv_omega
                                    have hunsat : ∀ β, ¬ P β :=
                                      kittenSemEntails_unsat_of_nil
                                        (by simpa [hsz0] using hpre.entails)
                                    have h1 := k2_add_incons_cast (k2_hdr_set_incons ks ‹_›) ‹_›
                                    apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]
                                    apply hAddTicks
                                    refine ⟨E, { ks with incons := 1#32 },
                                      array (t := i32) lits_ptr xs ⋆ Rother, hE, { hsh with }, h1,
                                      fun tk' m2 hm2 => ?_⟩
                                    dsimp only
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        rw [← hRother] at hm2
                                        exact hfinish true { ks with incons := 1#32, ticks := tk' }
                                          (sep_cast hm2 (by dsimp only [Rfr]; ac_rfl))
                                          (kittenAddTicks_preserves_inv
                                            (kittenSetIncons_preserves_inv hinvL hunsat) tk')
                                          hmv_ks hsync hlvl0 rfl rfl rfl
                                          (fun h => absurd h (by decide)) (fun h2 => by omega)
                                          hhwm_id (fun _ _ hB hT => ⟨hB, hT⟩)
                                · ftactic => exact hretFalse
                                · ftactic => exact hretFalse
                                · ftactic =>
                                    obtain ⟨hsz1, hnc_lt, hfit, h0_xs, hxs0, hal_ar, hnc_co,
                                      hnc_cs⟩ := k2_add_sz1_pre_bounds hE hsh hcl hmc_ks
                                        hpre.sz_le hxlits ‹_› ‹_› ‹_›
                                    obtain ⟨hxl0, ht1⟩ := hxs0 h0_xs
                                    have hnc_h : (kittenHdrWords ks)[4 / 4]'(by omega) = ks.nc :=
                                      rfl
                                    have hal_h : (kittenHdrWords ks)[52 / 4]'(by omega) =
                                        ks.alen := rfl
                                    simp only [hmv_h, hmc_h, hnc_h, hal_h]
                                    rw [k2_add_ptr_clOff_c0 kPtr hE, k1_ptr_clsz_step kPtr hE,
                                      k1_ptr_units_step kPtr hE, k1_ptr_arena_step kPtr hE]
                                    have hmAdd' := k2_sep_rot8 hmAdd
                                    clear hmAdd
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        rename_i _ pH2 pH2_h _ hm1_s
                                        let st1 : KittenState :=
                                          { ks with
                                            arena := ks.arena.set ks.alen.toNat xs[0]
                                            alen := ks.alen + 1#32
                                            clOff := ks.clOff.set ks.nc.toNat ks.alen
                                            clSz := ks.clSz.set ks.nc.toNat 1#32
                                            nc := ks.nc + 1#32 }
                                        have hsh1 : st1.ShapesOk E :=
                                          { hsh with
                                            clOff_len := by simp [st1, hsh.clOff_len]
                                            clSz_len := by simp [st1, hsh.clSz_len]
                                            arena_len := by simp [st1, hsh.arena_len] }
                                        have hm1_k : (kittenMem E kPtr st1 ⋆
                                            (array (t := i32) lits_ptr xs ⋆ Rother)) _ :=
                                          k2_add_sz1_cast hm1_s ‹_› pH2_h ‹_› ‹_› ‹_›
                                        apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]
                                        apply hAddTicks
                                        refine ⟨E, st1, array (t := i32) lits_ptr xs ⋆ Rother,
                                          hE, hsh1, hm1_k, fun tk' m2 hm2 => ?_⟩
                                        dsimp only
                                        let st1t : KittenState := { st1 with ticks := tk' }
                                        clear hm1_k hm1_s hmAdd'
                                        obtain ⟨hinv1, hsync1, hbnd1⟩ :=
                                          kittenAddClause_sz1_preserves hE hinvE hmv_ks hsync hnc_lt
                                            hfit hxl0 (ht1 ▸ hpre.entails)
                                        rw [← hRother] at hm2
                                        exact k2_add_clause_sz1_tail (st1t := st1t) hE hEcap hmv_ks
                                          { hsh1 with } rfl ⟨rfl, rfl, hlvl0, rfl, rfl, rfl, rfl,
                                            rfl, rfl, rfl, rfl, rfl, rfl⟩ hsz1 h0_xs hgu'_33
                                          hhwm0' hhwm_rel' hinv1 hsync1 hbnd1
                                          (sep_cast hm2 (by dsimp only [Rfr]; ac_rfl)) hfinish
                                · ftactic => exact hretFalse
                                · ftactic => exact hretFalse
                                · ftactic => exact hretFalse
                                · ftactic =>
                                    obtain ⟨hsz2, hsz_max, hnc_lt, hfit⟩ :=
                                      k2_add_ge2_pre_bounds hE hsh hcl hmc_ks hpre.sz_lt
                                        ‹_› ‹_› ‹_› ‹_› ‹_›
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
                                      hmc_ks hsync hlvl0 hnc_lt hsz2 hsz_max
                                      hpre.sz_le hfit hxlits hpre.entails hgu'_33
                                      (by rw [hEcap]; exact hhwm0') hhwm_rel' hmK'
                                      (fun ok ks' m' hm' hi' hmv' hsy' hlv' hnv' hna' has' hne'
                                          hge' hhw' =>
                                        hfinish ok ks' (sep_cast hm' (by dsimp only [Rfr]; ac_rfl))
                                          (hEcap ▸ hi') hmv' hsy' hlv' hnv' hna' has' hne' hge'
                                          (hEcap ▸ hhw'))
                  · intro _Jgu hJgu
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i _ pGu33 pGu33_h _ hmGu33
                          rw [pGu33_h] at hmGu33
                          exact k2_gu_upd_ne hpre.gu_len hmGu33
                      · ftactic =>
                          exact k2_gu_upd_ff hE hpre.gu_len hgu33_lt hhw0_def hrel ‹_› hmGu5

/-- Public `Spec.Kitten.kittenAddClauseSpec` FrameCalc WP proof for `kitten_add_clause`. -/
public theorem kitten_add_clause_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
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
  refine kitten_add_clause_full_wp Γ hMaxV hAddTicks hWatch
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
  refine kitten_add_clause_full_wp Γ hMaxV hAddTicks hWatch
    hp lits_ptr sz P h.scratch_cap h.scratch_buf h.glue_used (fullHdrTailWords h)
    gu scr xs (bytes hp (KissatDimacs.toBytes h.d) ⋆ R) m Q X hpre hm'
    fun ok gu' scr' m' hpost hm_out => ?_
  have hm_back : (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆
      array (t := i32) h.scratch_buf scr' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' := by
    rw [fullHdr_eq_d_tail h hp]
    exact sep_cast hm_out (by ac_rfl)
  exact hQ ok gu' scr' m' hpost hm_back

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
