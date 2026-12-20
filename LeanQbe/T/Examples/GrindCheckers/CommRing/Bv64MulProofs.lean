/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnProofKit
import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnEvalStepKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# `GrindCheckers.CommRing.Bv64MulProofs`: Profile A Multiplication & Exponentiation WP Proofs

Proves `crp_bv64_mul_row_wp`, `crp_bv64_mul_slices_wp`, `crp_bv64_pow_step_wp`,
and `crp_bv64_op_pow_wp` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 0. Private Arithmetic, Workspace-Split, & WP Combinators -/

private theorem u58_mul2_lt59 {u : Nat} (h : 2048 + 8 * u < 2 ^ 58) : 2 * u < 2 ^ 59 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right u (by decide))
    (Nat.le_add_left (8 * u) 2048)) h) (by decide)

private theorem u58_mul2_lt64 {u : Nat} (h : 2048 + 8 * u < 2 ^ 58) : 2 * u < 2 ^ 64 :=
  Nat.lt_trans (u58_mul2_lt59 h) (by decide)

private theorem u58_lt64 {u : Nat} (h : 2048 + 8 * u < 2 ^ 58) : u < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left u (by decide)) (u58_mul2_lt64 h)

private theorem le_add_right_of_le {a b c : Nat} (h : a ≤ b) : a ≤ b + c :=
  Nat.le_trans h (Nat.le_add_right b c)

private theorem slot_sub1_lt2048 {c sp : Nat} (hc : c ≤ 192) (hsp : sp ≤ 64) :
    c + (sp - 1) < 2048 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add hc (Nat.le_trans (Nat.sub_le sp 1) hsp)) (by decide)

private theorem bv64_add1_of_add_lt {a b : BitVec 64} {u : Nat} (hu : u < 2 ^ 64)
    (h : a.toNat + b.toNat < u) : (b + 1#64).toNat = b.toNat + 1 :=
  bv64_add1_toNat b
    (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)) hu)

private theorem termsMonValid_polySlice {pool tm tc : List (BitVec 64)} {mtop base len : Nat}
    (hmL : base + len ≤ tm.length) (hcL : base + len ≤ tc.length)
    (hmV : ∀ u < len, MonValid pool mtop (tm.getD (base + u) 0#64).toNat) :
    TermsMonValid pool mtop (polySlice tm tc base len) := by
  intro t ht; rw [List.mem_iff_getElem] at ht; rcases ht with ⟨u, hu, rfl⟩
  have hu' : u < len := polySlice_length tm tc base len hmL hcL ▸ hu
  rw [polySlice_getElem _ _ _ _ u hu' hmL hcL,
    bv64_getElem_getD0 tm (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu' base) hmL) rfl]
  exact hmV u hu'

private theorem bv64IdealSound_of_extends {unit : Nat}
    {hdr pool tmon tcoef hdr' pool' tm' tc' : List (BitVec 64)}
    (hpL : pool.length = 2 * unit) (hp'L : pool'.length = 2 * unit)
    (htmL : tmon.length = unit) (htm'L : tm'.length = unit)
    (htcL : tcoef.length = unit) (htc'L : tc'.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tm' tc')
    (hwf' : Bv64StateWf unit hdr' pool' tm' tc')
    (hg2 : hdr'.getD 2 0#64 = hdr.getD 2 0#64) (hg3 : hdr'.getD 3 0#64 = hdr.getD 3 0#64)
    (hg4 : hdr'.getD 4 0#64 = hdr.getD 4 0#64)
    (hstk : ∀ s < (hdr.getD 2 0#64).toNat,
      hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) :
    Bv64IdealSound hdr' pool' tm' tc' := by
  intro ctx hhyps
  have hb := hideal ctx fun h hh => by
    rw [← bv64Extends_hypDen hwf hpL hp'L htmL htm'L htcL htc'L hext hwf' hh ctx]
    exact hhyps h (by rw [hg3]; exact hh)
  refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
  · rw [hg2] at hs; obtain ⟨h1, h2, h3⟩ := hstk s hs; rw [h3] at hid
    rw [bv64Extends_stkDen hwf hpL hp'L htmL htm'L htcL htc'L hext hwf' hs h1 h2 ctx]
    exact hb.1 s hs hid
  · rw [hg4] at ht
    rw [bv64Extends_stepDen hwf hpL hp'L htmL htm'L htcL htc'L hext hwf' ht ctx]; exact hb.2 t ht

private theorem bv64WorkMem_split4 {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ Bv64RpnMemWf unit.toNat ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩ ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (bv64PtrPool work) pool ⋆
       array64 (bv64PtrTmon work unit) tmon ⋆ array64 (bv64PtrTcoef work unit) tcoef ⋆ Rrest) m ∧
      ∀ (hdr' pool' tm' tc' : List (BitVec 64)) (m' : Mem 64),
        hdr'.length = 2048 → pool'.length = 2 * unit.toNat →
        tm'.length = unit.toNat → tc'.length = unit.toNat →
        (array64 work hdr' ⋆ array64 (bv64PtrPool work) pool' ⋆
         array64 (bv64PtrTmon work unit) tm' ⋆ array64 (bv64PtrTcoef work unit) tc' ⋆ Rrest) m' →
        (Bv64WorkMem work unit.toNat hdr' pool' tm' tc' tmpMon tmpCoef ix ix2 ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩ := bv64WorkMem_to_sep hm
  refine ⟨h1, ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
    array64 (bv64PtrTmpMon work unit) tmpMon ⋆ array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
    array64 (bv64PtrIx work unit) ix ⋆ array64 (bv64PtrIx2 work unit) ix2 ⋆ R,
    by fperm hsep, fun _ _ _ _ _ hh' hp' htm' htc' hm' =>
      bv64WorkMem_of_sep hh' hp' htm' htc' h5 h6 h7 h8 h9 h10 (by fperm hm')⟩

private theorem wp_ld_hdr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {work : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop} (i : Nat)
    (hi : i < hdr.length) (hm : (array64 work hdr ⋆ R) m) {k : Val i64 → Expr Val Cont rs}
    (hk : wp Γ Q X (k (hdr.getD i 0#64)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm (BitVec.ofNat 64 i), .imm 8#64, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var work, .var p.1, ())) fun q => .load i64 (.var q.1) k) m :=
  wp_mul_add (wp_load_array64 (i := i) (addr_mul8_imm work i) hi hm
    (bv64_getElem_getD0 hdr hi rfl ▸ hk))

private theorem wp_st_hdr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {work : BitVec 64} {v : Arg Val i64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop}
    (i : Nat) (hi : i < hdr.length) (hm : (array64 work hdr ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (array64 work (hdr.set i v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm (BitVec.ofNat 64 i), .imm 8#64, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var work, .var p.1, ())) fun q => .store v (.var q.1) k) m :=
  wp_mul_add (wp_store_array64 (i := i) (addr_mul8_imm work i) hi hm hk)

private theorem wp_ld_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base a b v : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hab : a.toNat + b.toNat < 2 ^ 64) (hi : a.toNat + b.toNat < xs.length)
    (hm : (array64 base xs ⋆ R) m) (hv : xs[a.toNat + b.toNat]'hi = v)
    {k : Val i64 → Expr Val Cont rs} (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .var b, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 8#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.1, ())) fun p3 => .load i64 (.var p3.1) k) m :=
  wp_add_mul_add (wp_load_array64 (addr_add_mul8 base a b hab) hi hm (hv ▸ hk))

private theorem wp_st_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base a b : BitVec 64} {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hab : a.toNat + b.toNat < 2 ^ 64) (hi : a.toNat + b.toNat < xs.length)
    (hm : (array64 base xs ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (array64 base (xs.set (a.toNat + b.toNat) v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .var b, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 8#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.1, ())) fun p3 => .store v (.var p3.1) k) m :=
  wp_add_mul_add (wp_store_array64 (addr_add_mul8 base a b hab) hi hm hk)

private theorem wp_ld_slot_sub {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {work sp : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop}
    (c : Nat) (hcLo : 1 ≤ c) (hcHi : c ≤ 192) (hsp1 : 1 ≤ sp.toNat) (hspLe : sp.toNat ≤ 64)
    (hhL : hdr.length = 2048) (hm : (array64 work hdr ⋆ R) m) {k : Val i64 → Expr Val Cont rs}
    (hk : wp Γ Q X (k (hdr.getD (c + (sp.toNat - 1)) 0#64)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.imm (BitVec.ofNat 64 c), .var sp, ())) fun p1 =>
      .let_ (Op.mk (.sub i64) (.var p1.1, .imm 1#64, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, .imm 8#64, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.var work, .var p3.1, ())) fun p4 => .load i64 (.var p4.1) k) m :=
  let hi : c + (sp.toNat - 1) < hdr.length := hhL ▸ slot_sub1_lt2048 hcHi hspLe
  wp_add_sub_mul_add (wp_load_array64
    (addr_slot_sub work c 1 sp hcLo (Nat.le_trans hcHi (by decide)) hsp1 hspLe)
    hi hm (bv64_getElem_getD0 hdr hi rfl ▸ hk))

private theorem wp_st_slot_sub {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {work sp : BitVec 64} {v : Arg Val i64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop}
    (c : Nat) (hcLo : 1 ≤ c) (hcHi : c ≤ 192) (hsp1 : 1 ≤ sp.toNat) (hspLe : sp.toNat ≤ 64)
    (hhL : hdr.length = 2048) (hm : (array64 work hdr ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (array64 work (hdr.set (c + (sp.toNat - 1)) v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.imm (BitVec.ofNat 64 c), .var sp, ())) fun p1 =>
      .let_ (Op.mk (.sub i64) (.var p1.1, .imm 1#64, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, .imm 8#64, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.var work, .var p3.1, ())) fun p4 => .store v (.var p4.1) k) m :=
  wp_add_sub_mul_add (wp_store_array64
    (addr_slot_sub work c 1 sp hcLo (Nat.le_trans hcHi (by decide)) hsp1 hspLe)
    (hhL ▸ slot_sub1_lt2048 hcHi hspLe) hm hk)

/-! ## 1. `crp_bv64_mul_row_wp` -/

private theorem bv64_mul_row_zero_den (ctx : Context (BitVec 64))
    (pool tmon tcoef : List (BitVec 64)) (ma ca : BitVec 64)
    (bbase j : Nat) (hbm : bbase + j + 1 ≤ tmon.length) (hbc : bbase + j + 1 ≤ tcoef.length)
    (hz : ca * tcoef.getD (bbase + j) 0#64 = 0#64) :
    (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
      polyDenA ctx pool (polySlice tmon tcoef bbase (j + 1)) =
    (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
      polyDenA ctx pool (polySlice tmon tcoef bbase j) := by
  rw [polySlice_succ _ _ _ _ hbm hbc, polyDenA_append, Semiring.left_distrib]
  suffices h : (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
      polyDenA ctx pool [(tmon[bbase + j]'(Nat.lt_of_succ_le hbm),
        tcoef[bbase + j]'(Nat.lt_of_succ_le hbc))] = 0#64 by rw [h, BitVec.add_zero]
  simp only [polyDenA, BitVec.add_zero]
  rw [bv64_getElem_getD0 tcoef (Nat.lt_of_succ_le hbc) rfl, Semiring.mul_assoc,
    ← Semiring.mul_assoc (monWordsDen ctx (monSlice pool ma.toNat)),
    CommSemiring.mul_comm (monWordsDen ctx (monSlice pool ma.toNat)),
    Semiring.mul_assoc, ← Semiring.mul_assoc ca, hz, BitVec.zero_mul]

private theorem bv64_mul_row_nz_den (ctx : Context (BitVec 64))
    {pool pool1 pool2 tmon tcoef tm1 tc1 tm2 tc2 : List (BitVec 64)}
    {mtop0 mtop2 ttop cnt0 cnt bbase j unit : Nat} {mtop ma ca c : BitVec 64}
    (hp1L : pool1.length = 2 * unit) (hp2L : pool2.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (hmLe1 : mtop0 ≤ mtop.toNat) (hmLe2 : mtop.toNat ≤ mtop2) (hm2U : mtop2 ≤ 2 * unit)
    (hp1Pref : pool1.take mtop0 = pool.take mtop0)
    (hp2Pref : pool2.take mtop.toNat = pool1.take mtop.toNat)
    (hfit : ttop + cnt + 1 ≤ unit) (hbb : bbase + j + 1 ≤ ttop)
    (hmaV : MonValid pool mtop0 ma.toNat)
    (hmbV : MonValid pool mtop0 (tmon.getD (bbase + j) 0#64).toNat)
    (hmV1 : ∀ k < ttop + cnt, MonValid pool1 mtop.toNat (tm1.getD k 0#64).toNat)
    (htm2 : tm2 = tm1.set (ttop + cnt) mtop) (htc2 : tc2 = tc1.set (ttop + cnt) c)
    (hcEq : c = ca * tcoef.getD (bbase + j) 0#64)
    (hmonEq : monWordsDen ctx (monSlice pool2 mtop.toNat) =
      monWordsDen ctx (monSlice pool1 ma.toNat) *
        monWordsDen ctx (monSlice pool1 (tmon.getD (bbase + j) 0#64).toNat))
    (hden1 : polyDenA ctx pool1 (polySlice tm1 tc1 ttop cnt) =
      polyDenA ctx pool (polySlice tmon tcoef ttop cnt0) +
        (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
          polyDenA ctx pool (polySlice tmon tcoef bbase j)) :
    polyDenA ctx pool2 (polySlice tm2 tc2 ttop (cnt + 1)) =
      polyDenA ctx pool (polySlice tmon tcoef ttop cnt0) +
        (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
          polyDenA ctx pool (polySlice tmon tcoef bbase (j + 1)) := by
  have htm2L : tm2.length = unit := htm2 ▸ len_set htm1L
  have htc2L : tc2.length = unit := htc2 ▸ len_set htc1L
  have htcFit : ttop + cnt ≤ unit := Nat.le_of_succ_le hfit
  have htcLt : ttop + cnt < unit := Nat.lt_of_succ_le hfit
  have hbjFit : bbase + j + 1 ≤ unit := Nat.le_trans hbb (le_of_add_le_left htcFit)
  have hbjLt : bbase + j < unit := Nat.lt_of_succ_le hbjFit
  have hm1U : mtop.toNat ≤ 2 * unit := Nat.le_trans hmLe2 hm2U
  rw [polySlice_succ _ _ _ _ (htm2L ▸ hfit) (htc2L ▸ hfit), polyDenA_append,
    polySlice_prefix (by rw [htm2, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)])
      (by rw [htc2, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)]) (Nat.le_refl _)
      (htm1L ▸ htcFit) (htm2L ▸ htcFit) (htc1L ▸ htcFit) (htc2L ▸ htcFit),
    (polyDenA_prefix ctx hp2Pref hmLe2 (hp2L ▸ hm2U)
      (termsMonValid_polySlice (htm1L ▸ htcFit) (htc1L ▸ htcFit)
        fun u hu => hmV1 _ (Nat.add_lt_add_left hu ttop))).2, hden1]
  have htmAt : tm2[ttop + cnt]'(htm2L ▸ htcLt) = mtop := by
    rw [bv64_getElem_getD0 tm2 (htm2L ▸ htcLt) rfl, htm2, bv64_getD_set_self _ _ _ (htm1L ▸ htcLt)]
  have htcAt : tc2[ttop + cnt]'(htc2L ▸ htcLt) = c := by
    rw [bv64_getElem_getD0 tc2 (htc2L ▸ htcLt) rfl, htc2, bv64_getD_set_self _ _ _ (htc1L ▸ htcLt)]
  rw [polySlice_succ _ _ _ _ (htmL ▸ hbjFit) (htcL ▸ hbjFit), polyDenA_append,
    Semiring.left_distrib, ← BitVec.add_assoc]
  congr 1
  simp only [polyDenA, htmAt, htcAt, BitVec.add_zero, hmonEq, hcEq,
    (monValid_prefix hp1Pref hmLe1 (hp1L ▸ hm1U) hmaV).2,
    (monValid_prefix hp1Pref hmLe1 (hp1L ▸ hm1U) hmbV).2]
  rw [bv64_getElem_getD0 tmon (htmL ▸ hbjLt) rfl, bv64_getElem_getD0 tcoef (htcL ▸ hbjLt) rfl,
    Semiring.mul_assoc, Semiring.mul_assoc]
  congr 1
  rw [← Semiring.mul_assoc (tcoef.getD (bbase + j) 0#64),
    CommSemiring.mul_comm (tcoef.getD (bbase + j) 0#64), Semiring.mul_assoc]

private def MulRowInv (work unit ma ca bbase blen : BitVec 64)
    (hdr pool tmon tcoef : List (BitVec 64)) (Rrest : Mem 64 → Prop)
    (mtop cnt j : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (pool1 tm1 tc1 : List (BitVec 64)),
    pool1.length = 2 * unit.toNat ∧ tm1.length = unit.toNat ∧ tc1.length = unit.toNat ∧
    (array64 work hdr ⋆ array64 (bv64PtrPool work) pool1 ⋆
     array64 (bv64PtrTmon work unit) tm1 ⋆ array64 (bv64PtrTcoef work unit) tc1 ⋆ Rrest) ml ∧
    j.toNat ≤ blen.toNat ∧ (hdr.getD 0 0#64).toNat ≤ mtop.toNat ∧ mtop.toNat ≤ 2 * unit.toNat ∧
    pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat ∧
    (hdr.getD 14 0#64).toNat ≤ cnt.toNat ∧ (hdr.getD 1 0#64).toNat + cnt.toNat ≤ unit.toNat ∧
    tm1.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) =
      tmon.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) ∧
    tc1.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) =
      tcoef.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) ∧
    (∀ k < (hdr.getD 1 0#64).toNat + cnt.toNat, MonValid pool1 mtop.toNat (tm1.getD k 0#64).toNat) ∧
    (∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm1 tc1 (hdr.getD 1 0#64).toNat cnt.toNat) =
        polyDenA ctx pool (polySlice tmon tcoef (hdr.getD 1 0#64).toNat (hdr.getD 14 0#64).toNat) +
          (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
            polyDenA ctx pool (polySlice tmon tcoef bbase.toNat j.toNat))

/-- `crp_bv64_mul_row` satisfies `bv64MulRowSpec`. -/
public theorem crp_bv64_mul_row_wp (Γ : Env) (hMonMul : Γ.Has "crp_mon_mul" monMulSpec) :
    ∀ xs m Q X, bv64MulRowSpec xs m Q X → Func.wp Γ crp_bv64_mul_row_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (ma : BitVec 64), (ca : BitVec 64),
    (bbase : BitVec 64), (blen : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm,
     hmtop1, hmtopLe, hp0, hfit0, hbbnd, hmaV, hmV0, hQ⟩
  obtain ⟨hhL, ⟨hpL, htmL, htcL, _, _, _, _, _, hu58⟩, Rrest, hsep, hre⟩ := bv64WorkMem_split4 hm
  clear hm
  have hremEq : (unit - hdr.getD 1 0#64).toNat = unit.toNat - (hdr.getD 1 0#64).toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (le_of_add_le_left hfit0))
  have hmcapEq : (2 * unit).toNat = 2 * unit.toNat := by
    rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (u58_mul2_lt64 hu58)]
  dsimp only [Func.wp, crp_bv64_mul_row_body, op1, op2]
  refine wp_mul_add <| wp_step_mul_i64 <| wp_mul_add <| wp_mul_add <| wp_step_mul_i64 <|
    wp_ld_hdr 0 (hhL ▸ by decide) (sep4_1 hsep) <| wp_ld_hdr 1 (hhL ▸ by decide) (sep4_1 hsep) <|
    wp_ld_hdr 14 (hhL ▸ by decide) (sep4_1 hsep) <| wp_step_sub_i64 ?_
  dsimp only [Arg.val]
  refine wp_loop_vars3 (fun _ _ j => blen.toNat - j.toNat)
    (MulRowInv work unit ma ca bbase blen hdr pool tmon tcoef Rrest)
    (fun J mtop cnt j ml ih hinv => ?_) (fun J hJ => ?_)
  · rcases hinv with ⟨pool1, tm1, tc1, hp1L, htm1L, htc1L, hml, hjle, hmLe, hmU,
      hp1Pref, hcntLe, hfit, htm1Pref, htc1Pref, hmV1, hden1⟩
    clear hsep; dsimp only [Blocks.get_here]
    refine wp_jnz_ult (fun hjlt => ?_) fun hjge => ?_
    · dsimp only [Arg.val] at hjlt
      have hbjLt : bbase.toNat + j.toNat < (hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt bbase.toNat) (le_add_right_of_le hbbnd)
      have hbjU : bbase.toNat + j.toNat < unit.toNat := Nat.lt_of_lt_of_le hbjLt hfit0
      have hbj64 : bbase.toNat + j.toNat < 2 ^ 64 := Nat.lt_trans hbjU unit.isLt
      have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_of_add_lt unit.isLt hbjU
      refine wp_ld_add hbj64 (htc1L ▸ hbjU) (sep4_4 hml)
        (getElem_of_take_eq htc1Pref rfl hbjLt (htc1L ▸ hbjU) (htcL ▸ hbjU)) <|
        wp_step_mul_i64 <| wp_jnz_eq (fun hc0 => ?_) fun hcnz => ?_
      · dsimp only [Arg.val] at hc0
        refine wp_step_add_i64 <| ih mtop cnt (j + 1#64) ml (bv64_dec_measure hjlt)
          ⟨pool1, tm1, tc1, hp1L, htm1L, htc1L, hml, by rw [hj1]; exact hjlt, hmLe, hmU,
           hp1Pref, hcntLe, hfit, htm1Pref, htc1Pref, hmV1, fun ctx => ?_⟩
        rw [hj1, bv64_mul_row_zero_den ctx pool tmon tcoef ma ca bbase.toNat j.toNat
          (htmL ▸ hbjU) (htcL ▸ hbjU) hc0]; exact hden1 ctx
      · refine wp_jnz_uge
          (fun _ => hQ 0#64 hdr pool1 tm1 tc1 ml
            (hre hdr pool1 tm1 tc1 ml hhL hp1L htm1L htc1L hml) (fun h => absurd rfl h))
          fun hcntLt => ?_
        dsimp only [Arg.val] at hcnz hcntLt; rw [hremEq] at hcntLt
        refine wp_ld_add hbj64 (htm1L ▸ hbjU) (sep4_3 hml)
          (getElem_of_take_eq htm1Pref rfl hbjLt (htm1L ▸ hbjU) (htmL ▸ hbjU)) ?_
        have hmbV0 := hmV0 (bbase.toNat + j.toNat) hbjLt
        refine call_step_vs hMonMul
          (bv64PtrPool work, ma, tmon.getD (bbase.toNat + j.toNat) 0#64, mtop, 2 * unit, ())
          ⟨pool1, _, sep4_2 hml, hp1L ▸ u58_mul2_lt59 hu58, by rw [hmcapEq]; exact hmU,
           by rw [hmcapEq, hp1L]; exact Nat.le_refl _,
           (monValid_prefix hp1Pref hmLe (hp1L ▸ hmU) hmaV).1,
           (monValid_prefix hp1Pref hmLe (hp1L ▸ hmU) hmbV0).1,
           fun nm pool2 m2 hp2L hm2 hp2Pref hnmPost => ?_⟩
        dsimp only
        have hp2L' : pool2.length = 2 * unit.toNat := hp2L.trans hp1L
        refine wp_jnz_eq
          (fun _ => hQ 0#64 hdr pool2 tm1 tc1 m2
            (hre hdr pool2 tm1 tc1 m2 hhL hp2L' htm1L htc1L (sep4_2_back hm2))
            (fun h => absurd rfl h))
          fun hnmNz => ?_
        dsimp only [Arg.val] at hnmNz
        obtain ⟨hnmGt, hnmLe, hnmV, hmonMulDen⟩ := hnmPost hnmNz
        have hnmU : nm.toNat ≤ 2 * unit.toNat := hmcapEq ▸ hnmLe
        have htcLtU : (hdr.getD 1 0#64).toNat + cnt.toNat < unit.toNat :=
          Nat.add_comm _ _ ▸ Nat.add_lt_of_lt_sub hcntLt
        refine wp_st_add (Nat.lt_trans htcLtU unit.isLt) (htm1L ▸ htcLtU)
          (sep4_3 (sep4_2_back hm2)) fun _ hm3 =>
          wp_st_add (Nat.lt_trans htcLtU unit.isLt) (htc1L ▸ htcLtU)
            (sep4_4 (sep4_3_back hm3)) fun m4 hm4 => wp_step_add_i64 <| wp_step_add_i64 ?_
        have hm4' := sep4_4_back hm4; dsimp only [Arg.val] at hm4'
        have hcnt1 : (cnt + 1#64).toNat = cnt.toNat + 1 := bv64_add1_of_add_lt unit.isLt htcLtU
        refine ih nm (cnt + 1#64) (j + 1#64) m4 (bv64_dec_measure hjlt)
          ⟨pool2, _, _, hp2L', len_set htm1L, len_set htc1L, hm4',
           by rw [hj1]; exact hjlt, Nat.le_trans hmLe (Nat.le_of_lt hnmGt), hnmU,
           take_prefix_trans hmLe hp1Pref hp2Pref,
           by rw [hcnt1]; exact Nat.le_succ_of_le hcntLe, by rw [hcnt1]; exact htcLtU,
           by rw [bv64_take_set_ge _ _ _ _ (Nat.add_le_add_left hcntLe _)]; exact htm1Pref,
           by rw [bv64_take_set_ge _ _ _ _ (Nat.add_le_add_left hcntLe _)]; exact htc1Pref,
           ?_, fun ctx => ?_⟩
        · intro k hk; rw [hcnt1] at hk
          by_cases hlt : k < (hdr.getD 1 0#64).toNat + cnt.toNat
          · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt hlt)]
            exact (monValid_prefix hp2Pref (Nat.le_of_lt hnmGt) (hp2L' ▸ hnmU) (hmV1 k hlt)).1
          · have hke : k = (hdr.getD 1 0#64).toNat + cnt.toNat := eq_of_lt_succ_not_lt hk hlt
            rw [hke, bv64_getD_set_self _ _ _ (htm1L ▸ htcLtU)]; exact hnmV
        · rw [hcnt1, hj1]
          exact bv64_mul_row_nz_den ctx hp1L hp2L' htmL htcL htm1L htc1L
            hmLe (Nat.le_of_lt hnmGt) hnmU hp1Pref hp2Pref htcLtU
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _) hbbnd)
            hmaV hmbV0 hmV1 rfl rfl rfl (hmonMulDen ctx) (hden1 ctx)
    · dsimp only [Arg.val] at hjge
      refine wp_st_hdr 0 (hhL ▸ by decide) (sep4_1 hml) fun _ hm2 =>
        wp_st_hdr 14 (set_lt (hhL ▸ by decide)) hm2 fun m3 hm3 => ?_
      dsimp only [Arg.val] at hm3
      have hg0 : ((hdr.set 0 mtop).set 14 cnt).getD 0 0#64 = mtop := by
        rw [bv64_getD_set_ne _ _ _ _ (by decide), bv64_getD_set_self _ _ _ (hhL ▸ by decide)]
      have hg14 : ((hdr.set 0 mtop).set 14 cnt).getD 14 0#64 = cnt :=
        bv64_getD_set_self _ _ _ (set_lt (hhL ▸ by decide))
      exact hQ 1#64 _ pool1 tm1 tc1 m3
        (hre _ pool1 tm1 tc1 m3 (len_set (len_set hhL)) hp1L htm1L htc1L (sep4_1_back hm3))
        fun _ => ⟨fun u hu0 hu14 => by
            rw [bv64_getD_set_ne _ _ _ _ hu14.symm, bv64_getD_set_ne _ _ _ _ hu0.symm],
          by rw [hg0]; exact hmLe, by rw [hg0]; exact hmU, hp1Pref,
          by rw [hg14]; exact hcntLe, by rw [hg14]; exact hfit, htm1Pref, htc1Pref,
          by rw [hg0, hg14]; exact hmV1,
          fun ctx => by rw [hg14, ← Nat.le_antisymm hjle hjge]; exact hden1 ctx⟩
  · exact hJ (hdr.getD 0 0#64) (hdr.getD 14 0#64) 0#64 mem
      ⟨pool, tmon, tcoef, hpL, htmL, htcL, hsep, Nat.zero_le _, Nat.le_refl _, hmtopLe, rfl,
       Nat.le_refl _, hfit0, rfl, rfl, hmV0, fun ctx => by
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl, polySlice_zero, polyDenA,
          BitVec.mul_zero, BitVec.add_zero]⟩

/-! ## 2. `crp_bv64_mul_slices_wp` -/

private theorem bv64_mul_slices_post {unit : Nat}
    {hdr pool tmon tcoef hdr1 pool1 tm1 tc1 hdr2 tm2 tc2 : List (BitVec 64)}
    {abase alen bbase blen ttop cnt k : BitVec 64}
    (hpL : pool.length = 2 * unit) (hp1L : pool1.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htm2L : tm2.length = unit) (htc2L : tc2.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (httEq : ttop = hdr.getD 1 0#64)
    (hmLe : (hdr.getD 0 0#64).toNat ≤ (hdr1.getD 0 0#64).toNat)
    (hmU : (hdr1.getD 0 0#64).toNat ≤ 2 * unit)
    (hp1Pref : pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (hfit : ttop.toNat + cnt.toNat ≤ unit) (hkLe : k.toNat ≤ cnt.toNat)
    (hh1Oth : ∀ u, u ≠ 0 → u ≠ 14 → hdr1.getD u 0#64 = hdr.getD u 0#64)
    (hh2Oth : ∀ u, u ≠ 14 → u ≠ 15 → hdr2.getD u 0#64 = hdr1.getD u 0#64)
    (hh2L : hdr2.length = 2048)
    (htm1Pref : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htc1Pref : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (htm2Pref : tm2.take ttop.toNat = tm1.take ttop.toNat)
    (htc2Pref : tc2.take ttop.toNat = tc1.take ttop.toNat)
    (hmV1 : ∀ u < ttop.toNat + cnt.toNat, MonValid pool1 (hdr1.getD 0 0#64).toNat
      (tm1.getD u 0#64).toNat)
    (hmV2 : ∀ u < k.toNat, MonValid pool1 (hdr1.getD 0 0#64).toNat
      (tm2.getD (ttop.toNat + u) 0#64).toNat)
    (hden1 : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm1 tc1 ttop.toNat cnt.toNat) =
        polyDenA ctx pool (polySlice tmon tcoef abase.toNat alen.toNat) *
          polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat))
    (hcombDen : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm2 tc2 ttop.toNat k.toNat) =
        polyDenA ctx pool1 (polySlice tm1 tc1 ttop.toNat cnt.toNat))
    (hu58 : 2048 + 8 * unit < 2 ^ 58) :
    let hdr' := ((hdr2.set 1 (ttop + k)).set 5 ttop).set 6 k
    Bv64StateWf unit hdr' pool1 tm2 tc2 ∧ Bv64IdealSound hdr' pool1 tm2 tc2 ∧
    Bv64Extends hdr pool tmon tcoef hdr' pool1 tm2 tc2 ∧
    hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧ hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ s < (hdr.getD 2 0#64).toNat,
      hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ u, 10 ≤ u → u ≤ 13 → hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
    (hdr'.getD 5 0#64).toNat + (hdr'.getD 6 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
    (∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm2 tc2 (hdr'.getD 5 0#64).toNat (hdr'.getD 6 0#64).toNat) =
        polyDenA ctx pool (polySlice tmon tcoef abase.toNat alen.toNat) *
          polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat)) := by
  intro hdr'
  obtain ⟨hg0', _, hg1, hg5, hg6, hg2, hg3, hg4, hg10_13, hgStk, hgHyp, hgStp⟩ :=
    hdr_set3_mulSlices_slots (hdr := hdr) (v1 := ttop + k) (v2 := ttop) (v3 := k) hh2L
      (fun u h0 _ _ _ h14 h15 => (hh2Oth u h14 h15).trans (hh1Oth u h0 h14))
  have hg0 : hdr'.getD 0 0#64 = hdr1.getD 0 0#64 := hg0'.trans (hh2Oth 0 (by decide) (by decide))
  have httkLe : ttop.toNat + k.toNat ≤ unit := Nat.le_trans (Nat.add_le_add_left hkLe _) hfit
  have httLeU : ttop.toNat ≤ unit := le_of_add_le_left hfit
  have httk : (ttop + k).toNat = ttop.toNat + k.toNat :=
    bv64_add_toNat ttop k (Nat.lt_of_le_of_lt httkLe (u58_lt64 hu58))
  have hp1_0 : pool1.getD 0 0#64 = 0#64 := by
    rw [list_getD_prefix 0#64 hp1Pref hwf.1 (hpL ▸ hwf.2.1) (hp1L ▸ Nat.le_trans hmLe hmU)]
    exact hwf.2.2.1
  have hwf' : Bv64StateWf unit hdr' pool1 tm2 tc2 := by
    refine ⟨by rw [hg0]; exact Nat.le_trans hwf.1 hmLe, by rw [hg0]; exact hmU, hp1_0,
      by rw [hg1, httk]; exact httkLe, by rw [hg2]; exact hwf.2.2.2.2.1,
      by rw [hg3]; exact hwf.2.2.2.2.2.1, by rw [hg4]; exact hwf.2.2.2.2.2.2.1,
      ?_, ?_, ?_, ?_⟩
    · intro u hu; rw [hg0]; rw [hg1, httk] at hu
      by_cases hlt : u < ttop.toNat
      · rw [list_getD_prefix 0#64 htm2Pref hlt (htm1L ▸ httLeU) (htm2L ▸ httLeU)]
        exact hmV1 u (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _))
      · rw [← Nat.add_sub_cancel' (Nat.not_lt.mp hlt)]
        exact hmV2 (u - ttop.toNat) (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hlt) hu)
    · intro s hs; rw [hg2] at hs
      obtain ⟨hs1, hs2, hs3⟩ := hgStk s (Nat.lt_of_lt_of_le hs hwf.2.2.2.2.1)
      rw [hs1, hs2, hs3, hg1, httk]
      exact ⟨le_add_right_of_le (httEq ▸ (hwf.2.2.2.2.2.2.2.2.1 s hs).1),
        (hwf.2.2.2.2.2.2.2.2.1 s hs).2⟩
    · intro h hh; rw [hg3] at hh; obtain ⟨h1, h2⟩ := hgHyp h
      rw [h1, h2, hg1, httk]; exact le_add_right_of_le (httEq ▸ hwf.2.2.2.2.2.2.2.2.2.1 h hh)
    · intro t ht; rw [hg4] at ht; obtain ⟨t1, t2⟩ := hgStp t
      rw [t1, t2, hg1, httk]; exact le_add_right_of_le (httEq ▸ hwf.2.2.2.2.2.2.2.2.2.2 t ht)
  have hext : Bv64Extends hdr pool tmon tcoef hdr' pool1 tm2 tc2 :=
    ⟨by rw [hg0]; exact hmLe, by rw [hg1, httk, ← httEq]; exact Nat.le_add_right _ _, hp1Pref,
      by rw [← httEq]; exact htm2Pref.trans htm1Pref,
      by rw [← httEq]; exact htc2Pref.trans htc1Pref,
      hg3, by rw [hg4]; exact Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have hstk : ∀ s < (hdr.getD 2 0#64).toNat, _ :=
    fun s hs => hgStk s (Nat.lt_of_lt_of_le hs hwf.2.2.2.2.1)
  refine ⟨hwf', bv64IdealSound_of_extends hpL hp1L htmL htm2L htcL htc2L hwf hideal hext hwf'
      hg2 hg3 hg4 hstk, hext, hg2, hg4, hstk, hg10_13,
    by rw [hg5, hg6, hg1, httk]; exact Nat.le_refl _, fun ctx => by
      rw [hg5, hg6, hcombDen ctx, hden1 ctx]⟩

private theorem bv64_mul_slices_step_den {unit : Nat}
    {hdr pool tmon tcoef hdr1 pool1 tm1 tc1 hdr2 pool2 tm2 tc2 : List (BitVec 64)}
    {abase alen bbase blen ttop i : BitVec 64}
    (hp1L : pool1.length = 2 * unit) (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (httEq : ttop = hdr.getD 1 0#64)
    (habnd : abase.toNat + alen.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hbbnd : bbase.toNat + blen.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hilt : i.toNat < alen.toNat) (hi1 : (i + 1#64).toNat = i.toNat + 1)
    (hh1_1 : hdr1.getD 1 0#64 = ttop)
    (hmLe : (hdr.getD 0 0#64).toNat ≤ (hdr1.getD 0 0#64).toNat)
    (hmU : (hdr1.getD 0 0#64).toNat ≤ 2 * unit)
    (hp1Pref : pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (htm1Pref : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htc1Pref : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (hden1 : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm1 tc1 ttop.toNat (hdr1.getD 14 0#64).toNat) =
        polyDenA ctx pool (polySlice tmon tcoef abase.toNat i.toNat) *
          polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat))
    (hrowDen : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool2 (polySlice tm2 tc2 (hdr1.getD 1 0#64).toNat (hdr2.getD 14 0#64).toNat) =
        polyDenA ctx pool1 (polySlice tm1 tc1 (hdr1.getD 1 0#64).toNat (hdr1.getD 14 0#64).toNat) +
          (tcoef.getD (abase.toNat + i.toNat) 0#64 *
            monWordsDen ctx (monSlice pool1 (tmon.getD (abase.toNat + i.toNat) 0#64).toNat)) *
            polyDenA ctx pool1 (polySlice tm1 tc1 bbase.toNat blen.toNat)) :
    ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool2 (polySlice tm2 tc2 ttop.toNat (hdr2.getD 14 0#64).toNat) =
        polyDenA ctx pool (polySlice tmon tcoef abase.toNat (i + 1#64).toNat) *
          polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat) := by
  intro ctx
  have httLeU : (hdr.getD 1 0#64).toNat ≤ unit := hwf.2.2.2.1
  have httLeU' : ttop.toNat ≤ unit := httEq ▸ httLeU
  have haiLtT : abase.toNat + i.toNat < (hdr.getD 1 0#64).toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habnd
  have haiLtU : abase.toNat + i.toNat < unit := Nat.lt_of_lt_of_le haiLtT httLeU
  have hbbU : bbase.toNat + blen.toNat ≤ unit := Nat.le_trans hbbnd httLeU
  have hrd := hrowDen ctx; rw [hh1_1, hden1 ctx] at hrd
  have hbbDen : polyDenA ctx pool1 (polySlice tm1 tc1 bbase.toNat blen.toNat) =
      polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat) := by
    rw [polySlice_prefix htm1Pref htc1Pref (httEq ▸ hbbnd)
      (htmL ▸ httLeU') (htm1L ▸ httLeU') (htcL ▸ httLeU') (htc1L ▸ httLeU')]
    exact (polyDenA_prefix ctx hp1Pref hmLe (hp1L ▸ hmU)
      (termsMonValid_polySlice (htmL ▸ hbbU) (htcL ▸ hbbU) fun u hu =>
        hwf.2.2.2.2.2.2.2.1 _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu _) hbbnd))).2
  rw [hrd, (monValid_prefix hp1Pref hmLe (hp1L ▸ hmU) (hwf.2.2.2.2.2.2.2.1 _ haiLtT)).2,
    hbbDen, hi1, polySlice_succ _ _ _ _ (htmL ▸ haiLtU) (htcL ▸ haiLtU),
    polyDenA_append, Semiring.right_distrib]
  congr 1; simp only [polyDenA, BitVec.add_zero]
  rw [bv64_getElem_getD0 tmon (htmL ▸ haiLtU) rfl, bv64_getElem_getD0 tcoef (htcL ▸ haiLtU) rfl]

private def MulSlicesInv (work unit abase alen bbase blen : BitVec 64)
    (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)) (R : Mem 64 → Prop)
    (i : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (hdr1 pool1 tm1 tc1 : List (BitVec 64)),
    (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpMon tmpCoef ix ix2 ⋆ R) ml ∧
    i.toNat ≤ alen.toNat ∧ (∀ u, u ≠ 0 → u ≠ 14 → hdr1.getD u 0#64 = hdr.getD u 0#64) ∧
    (hdr.getD 0 0#64).toNat ≤ (hdr1.getD 0 0#64).toNat ∧
    (hdr1.getD 0 0#64).toNat ≤ 2 * unit.toNat ∧
    pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat ∧
    (hdr.getD 1 0#64).toNat + (hdr1.getD 14 0#64).toNat ≤ unit.toNat ∧
    tm1.take (hdr.getD 1 0#64).toNat = tmon.take (hdr.getD 1 0#64).toNat ∧
    tc1.take (hdr.getD 1 0#64).toNat = tcoef.take (hdr.getD 1 0#64).toNat ∧
    (∀ k < (hdr.getD 1 0#64).toNat + (hdr1.getD 14 0#64).toNat,
      MonValid pool1 (hdr1.getD 0 0#64).toNat (tm1.getD k 0#64).toNat) ∧
    (∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm1 tc1 (hdr.getD 1 0#64).toNat (hdr1.getD 14 0#64).toNat) =
        polyDenA ctx pool (polySlice tmon tcoef abase.toNat i.toNat) *
          polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat))

/-- `crp_bv64_mul_slices` satisfies `bv64MulSlicesSpec`. -/
public theorem crp_bv64_mul_slices_wp (Γ : Env)
    (hRow : Γ.Has "crp_bv64_mul_row" bv64MulRowSpec)
    (hComb : Γ.Has "crp_bv64_combine" bv64CombineSpec) :
    ∀ xs m Q X, bv64MulSlicesSpec xs m Q X → Func.wp Γ crp_bv64_mul_slices_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (abase : BitVec 64), (alen : BitVec 64),
    (bbase : BitVec 64), (blen : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, habnd, hbbnd, hQ⟩
  obtain ⟨hhL, hmwf0, Rhdr, hsepH, hreH⟩ :=
    bv64RpnKit.splitHdr (st := ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩) hm
  have ⟨hpL, htmL, htcL, _, _, _, _, _, hu58⟩ := hmwf0; clear hm
  dsimp only [Func.wp, crp_bv64_mul_slices_body, op1, op2]
  refine wp_ld_hdr 1 (hhL ▸ by decide) hsepH <|
    wp_join0_same (alen = 0#64 ∨ blen = 0#64) (fun _ h0 => ?_) fun J0 hJ0 => ?_
  · dsimp only [Blocks.get_here]
    refine wp_st_hdr 5 (hhL ▸ by decide) hsepH fun _ hm1 =>
      wp_st_hdr 6 (set_lt (hhL ▸ by decide)) hm1 fun m2 hm2 => ?_
    dsimp only [Arg.val] at hm2
    have hp := bv64RpnKit.mul_slices_zero_post
      (st := ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩) (abase := abase) (bbase := bbase)
      hhL hmwf0 hwf ((bv64RpnKit_ideal_iff _ _).mpr hideal) h0 rfl
    exact hQ 1#64 _ pool tmon tcoef tmpMon tmpCoef ix ix2 m2
      (hreH _ m2 (len_set (len_set hhL)) hm2) fun _ =>
      ⟨hp.1, (bv64RpnKit_ideal_iff _ _).mp hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
       hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, fun ctx => hp.2.2.2.2.2.2.2.2 ⟨⟩ ctx⟩
  · refine wp_jnz_eq (fun ha0 => hJ0 (Or.inl ha0)) fun _ =>
      wp_jnz_eq (fun hb0 => hJ0 (Or.inr hb0)) fun _ => ?_
    clear hJ0
    refine wp_mul_add <| wp_step_mul_i64 <| wp_mul_add <| wp_mul_add ?_
    dsimp only [Arg.val]
    refine wp_st_hdr 14 (hhL ▸ by decide) hsepH fun m0 hm0 => ?_
    dsimp only [Arg.val] at hm0
    have hwm0 := hreH _ m0 (len_set hhL) hm0; clear hsepH hreH hm0
    refine wp_loop_vars1 (fun i => alen.toNat - i.toNat)
      (MulSlicesInv work unit abase alen bbase blen hdr pool tmon tcoef tmpMon tmpCoef ix ix2 R)
      (fun J i ml ih hinv => ?_) (fun J hJ => ?_)
    · rcases hinv with ⟨hdr1, pool1, tm1, tc1, hwm1, hile, hh1Oth, hmLe, hmU, hp1Pref,
        hfit, htm1Pref, htc1Pref, hmV1, hden1⟩
      clear hwm0; dsimp only [Blocks.get_here]
      refine wp_jnz_ult (fun hilt => ?_) fun hige => ?_
      · dsimp only [Arg.val] at hilt
        obtain ⟨_, ⟨hp1L, htm1L, htc1L, _, _, _, _, _, _⟩, Rrest, hsep1, _⟩ :=
          bv64WorkMem_split4 hwm1
        have haiLt : abase.toNat + i.toNat < (hdr.getD 1 0#64).toNat :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habnd
        have haiU : abase.toNat + i.toNat < unit.toNat := Nat.lt_of_lt_of_le haiLt hwf.2.2.2.1
        refine wp_ld_add (Nat.lt_trans haiU unit.isLt) (htm1L ▸ haiU) (sep4_3 hsep1)
          (getElem_of_take_eq htm1Pref rfl haiLt (htm1L ▸ haiU) (htmL ▸ haiU)) <|
          wp_ld_add (Nat.lt_trans haiU unit.isLt) (htc1L ▸ haiU) (sep4_4 hsep1)
            (getElem_of_take_eq htc1Pref rfl haiLt (htc1L ▸ haiU) (htcL ▸ haiU)) ?_
        clear hsep1
        have hp1_0 : pool1.getD 0 0#64 = 0#64 := by
          rw [list_getD_prefix 0#64 hp1Pref hwf.1 (hpL ▸ hwf.2.1) (hp1L ▸ Nat.le_trans hmLe hmU)]
          exact hwf.2.2.1
        have hh1_1 : hdr1.getD 1 0#64 = hdr.getD 1 0#64 := hh1Oth 1 (by decide) (by decide)
        refine call_step_vs hRow
          (work, unit, tmon.getD (abase.toNat + i.toNat) 0#64,
           tcoef.getD (abase.toNat + i.toNat) 0#64, bbase, blen, ())
          ⟨hdr1, pool1, tm1, tc1, tmpMon, tmpCoef, ix, ix2, R, hwm1,
           Nat.le_trans hwf.1 hmLe, hmU, hp1_0, by rw [hh1_1]; exact hfit,
           by rw [hh1_1]; exact hbbnd,
           (monValid_prefix hp1Pref hmLe (hp1L ▸ hmU) (hwf.2.2.2.2.2.2.2.1 _ haiLt)).1,
           by rw [hh1_1]; exact hmV1, fun r hdr2 pool2 tm2 tc2 m2 hm2 hrowPost => ?_⟩
        dsimp only
        refine wp_jnz_eq
          (fun _ => hQ 0#64 hdr2 pool2 tm2 tc2 tmpMon tmpCoef ix ix2 m2 hm2
            (fun h => absurd rfl h))
          fun hrnz => ?_
        dsimp only [Arg.val] at hrnz
        obtain ⟨hh2Oth, hm2Le, hm2U, hp2Pref, _, hfit2, htm2Pref, htc2Pref,
          hmV2, hrowDen⟩ := hrowPost hrnz
        rw [hh1_1] at hfit2 htm2Pref htc2Pref hmV2
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_of_add_lt unit.isLt haiU
        exact wp_step_add_i64 <| ih (i + 1#64) m2 (bv64_dec_measure hilt)
          ⟨hdr2, pool2, tm2, tc2, hm2, by rw [hi1]; exact hilt,
           fun u hu0 hu14 => (hh2Oth u hu0 hu14).trans (hh1Oth u hu0 hu14),
           Nat.le_trans hmLe hm2Le, hm2U, take_prefix_trans hmLe hp1Pref hp2Pref, hfit2,
           take_prefix_trans (Nat.le_add_right _ _) htm1Pref htm2Pref,
           take_prefix_trans (Nat.le_add_right _ _) htc1Pref htc2Pref, hmV2,
           bv64_mul_slices_step_den hp1L htmL htcL htm1L htc1L hwf rfl habnd hbbnd hilt hi1
             hh1_1 hmLe hmU hp1Pref htm1Pref htc1Pref hden1 hrowDen⟩
      · dsimp only [Arg.val] at hige
        rw [Nat.le_antisymm hile hige] at hden1
        obtain ⟨hh1L, ⟨hp1L, htm1L, _, _, _, _, _, _, _⟩, Rh1, hsepH1, _⟩ :=
          bv64RpnKit.splitHdr (st := ⟨pool1, tm1, tc1, tmpMon, tmpCoef, ix, ix2⟩) hwm1
        refine wp_ld_hdr 14 (hh1L ▸ by decide) hsepH1 ?_; clear hsepH1
        refine call_step_vs hComb (work, unit, hdr.getD 1 0#64, hdr1.getD 14 0#64, ())
          ⟨hdr1, pool1, tm1, tc1, tmpMon, tmpCoef, ix, ix2, (hdr1.getD 0 0#64).toNat, R, hwm1,
           hp1L ▸ hmU, hfit,
           fun j hj => hmV1 ((hdr.getD 1 0#64).toNat + j) (Nat.add_lt_add_left hj _),
           fun k hdr2 tm2 tc2 tmpMon2 tmpCoef2 ix2_1 ix2_2 m3 hm3 hh2Oth hkLe
             htm2Pref htc2Pref hmV2 hcombDen => ?_⟩
        dsimp only
        obtain ⟨hh2L, ⟨_, htm2L, htc2L, _, _, _, _, _, _⟩, Rh2, hsepH2, hreH2⟩ :=
          bv64RpnKit.splitHdr (st := ⟨pool1, tm2, tc2, tmpMon2, tmpCoef2, ix2_1, ix2_2⟩) hm3
        clear hm3 hwm1
        refine wp_mul_add <| wp_step_add_i64 <| wp_store_array64 (addr_mul8_imm work 1)
          (hh2L ▸ by decide) hsepH2 fun _ hm4 =>
          wp_st_hdr 5 (set_lt (hh2L ▸ by decide)) hm4 fun _ hm5 =>
            wp_st_hdr 6 (set_lt (set_lt (hh2L ▸ by decide))) hm5 fun mF hmF => ?_
        dsimp only [Arg.val] at hmF
        exact hQ 1#64 _ pool1 tm2 tc2 tmpMon2 tmpCoef2 ix2_1 ix2_2 mF
          (hreH2 _ mF (len_set (len_set (len_set hh2L))) hmF) fun _ =>
          bv64_mul_slices_post hpL hp1L htmL htcL htm1L htm2L htc2L hwf hideal
            rfl hmLe hmU hp1Pref hfit hkLe hh1Oth hh2Oth hh2L
            htm1Pref htc1Pref htm2Pref htc2Pref hmV1 hmV2 hden1 hcombDen hu58
    · have hg0 : (hdr.set 14 0).getD 0 0#64 = hdr.getD 0 0#64 :=
        bv64_getD_set_ne _ 14 0 _ (by decide)
      have hg14 : (hdr.set 14 0).getD 14 0#64 = 0#64 :=
        bv64_getD_set_self _ 14 _ (hhL ▸ by decide)
      exact hJ 0#64 m0 ⟨_, pool, tmon, tcoef, hwm0, Nat.zero_le _,
        fun u _ h14 => bv64_getD_set_ne _ 14 u _ h14.symm,
        by rw [hg0]; exact Nat.le_refl _, by rw [hg0]; exact hwf.2.1, rfl,
        by rw [hg14, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]; exact hwf.2.2.2.1,
        rfl, rfl,
        fun k hk => by
          rw [hg0]; rw [hg14, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero] at hk
          exact hwf.2.2.2.2.2.2.2.1 k hk,
        fun ctx => by
          rw [hg14, show (0#64 : BitVec 64).toNat = 0 from rfl, polySlice_zero, polySlice_zero,
            polyDenA, BitVec.zero_mul]⟩

/-! ## 3. `crp_bv64_pow_step_wp` & `crp_bv64_op_pow_wp` -/

/-- `crp_bv64_pow_step` satisfies `bv64PowStepSpec`. -/
public theorem crp_bv64_pow_step_wp (Γ : Env)
    (hMul : Γ.Has "crp_bv64_mul_slices" bv64MulSlicesSpec) :
    ∀ xs m Q X, bv64PowStepSpec xs m Q X → Func.wp Γ crp_bv64_pow_step_body xs m Q X := by
  rintro ⟨work, unit, e, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hePos, hrBnd, hcBnd, hQ⟩
  refine bv64RpnKit.pow_step_wp Γ (bv64_has_mulSlices hMul) (work, unit, e, ()) mem Q X
    ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩, R, hm, hwf,
      (bv64RpnKit_ideal_iff _ _).mpr hideal, hePos, hrBnd, hcBnd,
      fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
        st'.ix st'.ix2 m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2, h4, hstk, hr', hc', hden⟩ := hpost hr
  exact ⟨hwf', (bv64RpnKit_ideal_iff _ _).mp hideal', hext', h2, h4, hstk, hr', hc',
    fun ctx => hden ⟨⟩ ctx⟩

private theorem bv64_op_pow_init_one {unit : Nat} {hdr pool tmon tcoef : List (BitVec 64)}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (httLt : (hdr.getD 1 0#64).toNat < unit) (hu58 : 2048 + 8 * unit < 2 ^ 58) :
    let ttop := hdr.getD 1 0#64
    let tm1 := tmon.set ttop.toNat 0#64
    let tc1 := tcoef.set ttop.toNat 1#64
    let hdr1 := hdr.set 1 (ttop + 1#64)
    Bv64StateWf unit hdr1 pool tm1 tc1 ∧ Bv64IdealSound hdr1 pool tm1 tc1 ∧
    Bv64Extends hdr pool tmon tcoef hdr1 pool tm1 tc1 ∧
    ttop.toNat + 1 ≤ (hdr1.getD 1 0#64).toNat ∧
    (∀ ctx : Context (BitVec 64), polyDenA ctx pool (polySlice tm1 tc1 ttop.toNat 1) = 1#64) := by
  intro ttop tm1 tc1 hdr1
  have htm1L : tm1.length = unit := len_set htmL
  have htc1L : tc1.length = unit := len_set htcL
  have htt1 : (ttop + 1#64).toNat = ttop.toNat + 1 :=
    bv64_add1_toNat ttop (Nat.lt_of_le_of_lt httLt (u58_lt64 hu58))
  have hg1 : hdr1.getD 1 0#64 = ttop + 1#64 := bv64_getD_set_self _ _ _ (hhL ▸ by decide)
  have hgOth : ∀ u, u ≠ 1 → hdr1.getD u 0#64 = hdr.getD u 0#64 :=
    fun u h1 => bv64_getD_set_ne _ _ _ _ h1.symm
  have hwf1 : Bv64StateWf unit hdr1 pool tm1 tc1 :=
    ⟨by rw [hgOth 0 (by decide)]; exact hwf.1, by rw [hgOth 0 (by decide)]; exact hwf.2.1,
     hwf.2.2.1, by rw [hg1, htt1]; exact httLt,
     by rw [hgOth 2 (by decide)]; exact hwf.2.2.2.2.1,
     by rw [hgOth 3 (by decide)]; exact hwf.2.2.2.2.2.1,
     by rw [hgOth 4 (by decide)]; exact hwf.2.2.2.2.2.2.1,
     fun k hk => by
       rw [hgOth 0 (by decide)]; rw [hg1, htt1] at hk
       by_cases hlt : k < ttop.toNat
       · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt hlt)]; exact hwf.2.2.2.2.2.2.2.1 k hlt
       · rw [eq_of_lt_succ_not_lt hk hlt, bv64_getD_set_self _ _ _ (htmL ▸ httLt)]
         refine ⟨Nat.lt_of_lt_of_le (by decide) hwf.1, hpL ▸ hwf.2.1, ?_⟩
         change 0 + 1 + (pool.getD 0 0#64).toNat ≤ _
         rw [show (pool.getD 0 0#64).toNat = 0 by rw [hwf.2.2.1]; rfl]; exact hwf.1,
     fun s hs => by
       rw [hgOth 2 (by decide)] at hs
       rw [hgOth (64 + s) (add_ne_of_lt (by decide)), hgOth (128 + s) (add_ne_of_lt (by decide)),
         hgOth (192 + s) (add_ne_of_lt (by decide)), hg1, htt1]
       exact ⟨le_add_right_of_le (hwf.2.2.2.2.2.2.2.2.1 s hs).1, (hwf.2.2.2.2.2.2.2.2.1 s hs).2⟩,
     fun h hh => by
       rw [hgOth 3 (by decide)] at hh
       rw [hgOth (256 + h) (add_ne_of_lt (by decide)), hgOth (512 + h) (add_ne_of_lt (by decide)),
         hg1, htt1]
       exact le_add_right_of_le (hwf.2.2.2.2.2.2.2.2.2.1 h hh),
     fun t ht => by
       rw [hgOth 4 (by decide)] at ht
       rw [hgOth (768 + t) (add_ne_of_lt (by decide)), hgOth (1280 + t) (add_ne_of_lt (by decide)),
         hg1, htt1]
       exact le_add_right_of_le (hwf.2.2.2.2.2.2.2.2.2.2 t ht)⟩
  have hext1 : Bv64Extends hdr pool tmon tcoef hdr1 pool tm1 tc1 :=
    ⟨by rw [hgOth 0 (by decide)]; exact Nat.le_refl _,
      by rw [hg1, htt1]; exact Nat.le_succ _, rfl,
      bv64_take_set_ge _ _ _ _ (Nat.le_refl _), bv64_take_set_ge _ _ _ _ (Nat.le_refl _),
      hgOth 3 (by decide), by rw [hgOth 4 (by decide)]; exact Nat.le_refl _,
      fun h _ => ⟨hgOth (256 + h) (add_ne_of_lt (by decide)),
        hgOth (512 + h) (add_ne_of_lt (by decide))⟩,
      fun t _ => ⟨hgOth (768 + t) (add_ne_of_lt (by decide)),
        hgOth (1280 + t) (add_ne_of_lt (by decide))⟩⟩
  refine ⟨hwf1,
    bv64IdealSound_of_extends hpL hpL htmL htm1L htcL htc1L hwf hideal hext1 hwf1
      (hgOth 2 (by decide)) (hgOth 3 (by decide)) (hgOth 4 (by decide))
      fun s _ => ⟨hgOth (64 + s) (add_ne_of_lt (by decide)),
        hgOth (128 + s) (add_ne_of_lt (by decide)), hgOth (192 + s) (add_ne_of_lt (by decide))⟩,
    hext1, by rw [hg1, htt1]; exact Nat.le_refl _, fun ctx => ?_⟩
  have htl1 : ttop.toNat + 0 + 1 ≤ unit := Nat.add_zero ttop.toNat ▸ httLt
  have htl0 : ttop.toNat + 0 < unit := Nat.lt_of_succ_le htl1
  rw [show (1 : Nat) = 0 + 1 from rfl, polySlice_succ _ _ _ _ (htm1L ▸ htl1) (htc1L ▸ htl1),
    polySlice_zero, List.nil_append,
    show tm1[ttop.toNat + 0]'(htm1L ▸ htl0) = 0#64 by
      rw [bv64_getElem_getD0 tm1 (htm1L ▸ htl0) (Nat.add_zero _),
        bv64_getD_set_self _ _ _ (htmL ▸ httLt)],
    show tc1[ttop.toNat + 0]'(htc1L ▸ htl0) = 1#64 by
      rw [bv64_getElem_getD0 tc1 (htc1L ▸ htl0) (Nat.add_zero _),
        bv64_getD_set_self _ _ _ (htcL ▸ httLt)]]
  exact polyDenA_const ctx pool 1#64 hwf.2.2.1

/-- `crp_bv64_op_pow` satisfies `bv64OpPowSpec`. -/
public theorem crp_bv64_op_pow_wp (Γ : Env)
    (hStep : Γ.Has "crp_bv64_pow_step" bv64PowStepSpec) :
    ∀ xs m Q X, bv64OpPowSpec xs m Q X → Func.wp Γ crp_bv64_op_pow_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (exp : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
  obtain ⟨hhL, hm0, Rrest, hsep, hre⟩ := bv64WorkMem_split4 hm
  have ⟨hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58⟩ := hm0; clear hm
  dsimp only [Func.wp, crp_bv64_op_pow_body, op1, op2]
  refine wp_ld_hdr 2 (hhL ▸ by decide) (sep4_1 hsep) (wp_jnz_ult (fun _ => hfail) fun hsp1 => ?_)
  dsimp only [Arg.val] at hsp1
  refine wp_ld_slot_sub 64 (by decide) (by decide) hsp1 hwf.2.2.2.2.1 hhL (sep4_1 hsep) <|
    wp_ld_slot_sub 128 (by decide) (by decide) hsp1 hwf.2.2.2.2.1 hhL (sep4_1 hsep) <|
    wp_ld_slot_sub 192 (by decide) (by decide) hsp1 hwf.2.2.2.2.1 hhL (sep4_1 hsep) <|
    wp_ld_hdr 1 (hhL ▸ by decide) (sep4_1 hsep) <| wp_jnz_uge (fun _ => hfail) fun httLt => ?_
  dsimp only [Arg.val] at httLt
  refine wp_mul_add <| wp_step_mul_i64 <| wp_mul_add <| wp_mul_add <| wp_mul_add <|
    wp_store_array64 (addr_mul8_var (bv64PtrTmon work unit) _) (htmL ▸ httLt) (sep4_3 hsep)
      fun _ hm1 => wp_mul_add <|
    wp_store_array64 (addr_mul8_var (bv64PtrTcoef work unit) _) (htcL ▸ httLt)
      (sep4_4 (sep4_3_back hm1)) fun _ hm2 => wp_mul_add <| wp_step_add_i64 <|
    wp_store_array64 (addr_mul8_imm work 1) (hhL ▸ by decide) (sep4_1 (sep4_4_back hm2))
      fun m3 hm3 => ?_
  dsimp only [Arg.val] at hm3
  obtain ⟨hwf1, hideal1, hext1, h1Bnd, honeDen⟩ :=
    bv64_op_pow_init_one hhL hpL htmL htcL hwf hideal httLt hu58
  refine wp_jnz_eq (fun hcExp0 => ?_) fun hcExpNe => ?_
  · refine wp_st_slot_sub 64 (by decide) (by decide) hsp1 hwf.2.2.2.2.1 (len_set hhL) hm3
      fun _ hm4 => wp_st_slot_sub 128 (by decide) (by decide) hsp1 hwf.2.2.2.2.1
        (len_set (len_set hhL)) hm4 fun _ hm5 =>
      wp_st_slot_sub 192 (by decide) (by decide) hsp1 hwf.2.2.2.2.1
        (len_set (len_set (len_set hhL))) hm5 fun mF hmF => ?_
    dsimp only [Arg.val] at hcExp0 hmF
    have hwmF := hre _ pool _ _ mF
      (len_set (len_set (len_set (len_set hhL)))) hpL (len_set htmL) (len_set htcL)
      (sep4_1_back hmF)
    have hm1' : Bv64RpnMemWf unit.toNat
        ⟨pool, tmon.set (hdr.getD 1 0#64).toNat 0#64,
         tcoef.set (hdr.getD 1 0#64).toNat 1#64, tmpMon, tmpCoef, ix, ix2⟩ :=
      ⟨hpL, len_set htmL, len_set htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58⟩
    have hpost := bv64RpnKit.op_pow_exp0_finish (exp := exp) hhL hm0 hm1' hwf
      ((bv64RpnKit_ideal_iff _ _).mpr hideal) hwf1
      ((bv64RpnKit_ideal_iff _ _).mpr hideal1) hext1 hsp1 (by rw [hcExp0]; rfl) h1Bnd
      (fun _ ctx => honeDen ctx) rfl rfl
    exact hQ 1#64 _ pool _ _ tmpMon tmpCoef ix ix2 mF hwmF fun _ =>
      ⟨hpost.1, hpost.2.1, (bv64RpnKit_ideal_iff _ _).mp hpost.2.2.1,
       hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1,
       fun ctx => hpost.2.2.2.2.2.2.2 ⟨⟩ ctx⟩
  · have hexpPos : 0 < exp.toNat := by
      dsimp only [Arg.val] at hcExpNe
      exact Nat.pos_of_ne_zero fun hz => hcExpNe (BitVec.eq_of_toNat_eq hz)
    refine wp_st_hdr 10 (set_lt (hhL ▸ by decide)) hm3 fun _ hm4 =>
      wp_st_hdr 11 (set_lt (set_lt (hhL ▸ by decide))) hm4 fun _ hm5 =>
        wp_st_hdr 12 (set_lt (set_lt (set_lt (hhL ▸ by decide)))) hm5 fun _ hm6 =>
          wp_st_hdr 13 (set_lt (set_lt (set_lt (set_lt (hhL ▸ by decide))))) hm6 fun mF hmF => ?_
    dsimp only [Arg.val] at hmF
    have hwmF := hre _ pool _ _ mF
      (len_set (len_set (len_set (len_set (len_set hhL)))))
      hpL (len_set htmL) (len_set htcL) (sep4_1_back hmF)
    exact bv64RpnKit.op_pow_loop_wp "crp_bv64_pow_step" Γ (bv64_has_powStep hStep)
      work unit exp (hdr.getD 1 0#64)
      (hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
      (hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
      (hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
      (hdr.getD 2 0#64) hdr (hdr.set 1 (hdr.getD 1 0#64 + 1#64)) _
      ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩
      ⟨pool, _, _, tmpMon, tmpCoef, ix, ix2⟩ R mF Q X
      hhL hm0 hwf ((bv64RpnKit_ideal_iff _ _).mpr hideal) hwmF
      hwf1 ((bv64RpnKit_ideal_iff _ _).mpr hideal1) hext1 hsp1 hexpPos
      rfl rfl rfl rfl rfl h1Bnd (fun _ ctx => honeDen ctx) rfl rfl
      fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef st'.ix st'.ix2
          m' hm' fun hr =>
            let hp := hpost hr
            ⟨hp.1, hp.2.1, (bv64RpnKit_ideal_iff _ _).mp hp.2.2.1, hp.2.2.2.1,
              hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
              fun ctx => hp.2.2.2.2.2.2.2 ⟨⟩ ctx⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
