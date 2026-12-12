/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Acb
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Proofs.AcbMath
public import LeanQbe.T.Examples.Flint.Proofs.AcbCore
public import LeanQbe.T.Examples.Flint.Proofs.AcbKit
public import LeanQbe.T.Examples.Flint.Proofs.AcbArith
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for FLINT / Arb `acb` Polar & Sqrt (`24`–`26`) (`AcbPolar.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `24`–`26` of `Flint/Src/Acb.lean`:
* `acb_abs` (Euclidean modulus `|z| = √(a^2 + b^2)` via `arb_hypot`).
* `acb_arg` (7-branch quadrant-aware principal argument in `(-π, π]`).
* `acb_sqrt` (6-branch cancellation-free principal square root, pure algebraic — zero
  `RealTransLaws`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Acb
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.AcbArbDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. `acb_abs_wp` (Fn 24) -/

theorem acb_abs_wp (Γ : Env)
    (hArbHypot : Γ.Has "arb_hypot" arbHypotSpec) :
    ∀ xs m Q X, acbAbsFullSpec xs m Q X → Func.wp Γ acb_abs.body xs m Q X := by
  rintro ⟨ctx, res, z, prec, ⟨⟩⟩ m Q X
    ⟨pool, scr, cap, st, vz, R, hwf, hcap, hpos, hfit, hm, hQ⟩
  dsimp only [Func.wp, acb_abs, acb_abs_body]
  have hmu := acbAt_unpack (by framecalc using hm : (AcbAt st z vz ⋆ _) m)
  wp_unfold
  refine wp_call_spec hArbHypot ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scr, cap, st, vz.1, vz.2, R, hwf, hcap, hpos, hfit, by framecalc using hmu,
    fun rc st1 vr m1 hrc hwf1 hExt1 => ⟨fun h1 hvr hm1 => ?_, fun h0 hm1 => ?_⟩⟩
  · subst h1; wp_unfold
    have hp := acbAt_pack (by framecalc using hm1 :
      (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) m1)
    exact (hQ 1#64 st1 vr m1 (Or.inr rfl) hwf1 hExt1).1 rfl
      (fun w hw => hvr w.1 w.2 hw.1 hw.2 trivial) (by framecalc using hp)
  · subst h0; wp_unfold
    have hp := acbAt_pack (by framecalc using hm1 :
      (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) m1)
    exact (hQ 0#64 st1 .indet m1 (Or.inl rfl) hwf1 hExt1).2 rfl (by framecalc using hp)

/-! ## 2. `acb_arg_wp` (Fn 25) & Helpers -/

private theorem acb_arg_repack_z {s1 s2 sF : PoolState} {z : BitVec 64} {vz : AcbVal}
    {P : Mem 64 → Prop} {m : Mem 64} (he1 : s1.Extends sF) (he2 : s2.Extends sF)
    (hm : (ArbAt s1 z vz.1 ⋆ ArbAt s2 (z + 40#64) vz.2 ⋆ P) m) :
    (AcbAt sF z vz ⋆ P) m := by
  have a := sep_mono (P' := ArbAt sF z vz.1) (fun _ h => ArbAt.mono he1 h)
    (by framecalc using hm : (ArbAt s1 z vz.1 ⋆ _) m)
  have b := sep_mono (P' := ArbAt sF (z + 40#64) vz.2) (fun _ h => ArbAt.mono he2 h)
    (by framecalc using a : (ArbAt s2 (z + 40#64) vz.2 ⋆ _) m)
  exact acbAt_pack (by framecalc using b)

private theorem acb_arg_drop3_repack_z {s1 s2 sa sb sc sF : PoolState}
    {z p1 p2 p3 : BitVec 64} {vz : AcbVal} {v1 v2 v3 : ArbVal}
    {P : Mem 64 → Prop} {m : Mem 64} (he1 : s1.Extends sF) (he2 : s2.Extends sF)
    (hm : (ArbAt sa p1 v1 ⋆ ArbAt sb p2 v2 ⋆ ArbAt sc p3 v3 ⋆
      ArbAt s1 z vz.1 ⋆ ArbAt s2 (z + 40#64) vz.2 ⋆ P) m) :
    (ArbSlot p1 ⋆ ArbSlot p2 ⋆ ArbSlot p3 ⋆ AcbAt sF z vz ⋆ P) m := by
  have hzp := acb_arg_repack_z he1 he2 (m := m) (by framecalc using hm)
  have a := arbAt_to_slot_sep (by framecalc using hzp : (ArbAt sa p1 v1 ⋆ _) m)
  have b := arbAt_to_slot_sep (by framecalc using a : (ArbAt sb p2 v2 ⋆ _) m)
  have c := arbAt_to_slot_sep (by framecalc using b : (ArbAt sc p3 v3 ⋆ _) m)
  framecalc using c

private theorem acb_arg_drop2_repack_z {s1 s2 sa sb sF : PoolState}
    {z p1 p2 : BitVec 64} {vz : AcbVal} {v1 v2 : ArbVal}
    {P : Mem 64 → Prop} {m : Mem 64} (he1 : s1.Extends sF) (he2 : s2.Extends sF)
    (hm : (ArbAt sa p1 v1 ⋆ ArbAt sb p2 v2 ⋆
      ArbAt s1 z vz.1 ⋆ ArbAt s2 (z + 40#64) vz.2 ⋆ P) m) :
    (ArbSlot p1 ⋆ ArbSlot p2 ⋆ AcbAt sF z vz ⋆ P) m := by
  have hzp := acb_arg_repack_z he1 he2 (m := m) (by framecalc using hm)
  have a := arbAt_to_slot_sep (by framecalc using hzp : (ArbAt sa p1 v1 ⋆ _) m)
  have b := arbAt_to_slot_sep (by framecalc using a : (ArbAt sb p2 v2 ⋆ _) m)
  framecalc using b

private theorem acb_arg_alloc4_carve {ctx pool scr z : BitVec 64} {st : PoolState} {cap : Nat}
    {vz : AcbVal} {P : Mem 64 → Prop} {m : Mem 64} {p1 p2 p3 p4 : BitVec 64}
    {ok1 ok2 ok3 ok4 : Bool}
    (h1T : ok1 = true → true = true ∧ p1 = scr + BitVec.ofNat 64 0 ∧ p1 ≠ 0#64)
    (h1F : ok1 = false → true = false ∨ p1 = 0#64)
    (h2T : ok2 = true → ok1 = true ∧ p2 = scr + BitVec.ofNat 64 40 ∧ p2 ≠ 0#64)
    (h2F : ok2 = false → ok1 = false ∨ p2 = 0#64)
    (h3T : ok3 = true → ok2 = true ∧ p3 = scr + BitVec.ofNat 64 80 ∧ p3 ≠ 0#64)
    (h3F : ok3 = false → ok2 = false ∨ p3 = 0#64)
    (h4T : ok4 = true → ok3 = true ∧ p4 = scr + BitVec.ofNat 64 120 ∧ p4 ≠ 0#64)
    (h4F : ok4 = false → ok3 = false ∨ p4 = 0#64)
    (h1nz : p1 ≠ 0#64) (h2nz : p2 ≠ 0#64) (h3nz : p3 ≠ 0#64) (h4nz : p4 ≠ 0#64)
    (ht4 : AllocTrack ctx pool scr cap 136 ok4 (BiPool.At pool st ⋆ AcbAt st z vz ⋆ P) m) :
    136 ≤ cap ∧ p1 = scr ∧ p2 = scr + 40#64 ∧ p3 = scr + 80#64 ∧ p4 = scr + 120#64 ∧
    (AcbCtxPtrs ctx pool st (scr + 136#64) (cap - 136) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆ MagSlot (scr + 120#64) ⋆
      ArbAt st z vz.1 ⋆ ArbAt st (z + 40#64) vz.2 ⋆ P) m := by
  have hok4T : ok4 = true := by
    cases h : ok4
    · exfalso
      rcases h4F h with h3 | h0; rotate_left; exact h4nz h0
      rcases h3F h3 with h2 | h0; rotate_left; exact h3nz h0
      rcases h2F h2 with h1 | h0; rotate_left; exact h2nz h0
      rcases h1F h1 with h0 | h0; cases h0; exact h1nz h0
    · rfl
  obtain ⟨hok3T, hp4, _⟩ := h4T hok4T; obtain ⟨hok2T, hp3, _⟩ := h3T hok3T
  obtain ⟨hok1T, hp2, _⟩ := h2T hok2T; obtain ⟨_, hp1, _⟩ := h1T hok1T
  obtain ⟨u4, h136Le, hu4Eq, hm4⟩ := ht4; have hu4 : u4 = 136 := hu4Eq hok4T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hp1
  subst hu4
  have hc := acb_carve3_arb_mag (by framecalc using hm4 : (region scr 136 ⋆ _) m)
  have hz := acbAt_unpack (by framecalc using hc : (AcbAt st z vz ⋆ _) m)
  exact ⟨h136Le, hp1, hp2, hp3, hp4, by unfold AcbCtxPtrs; framecalc using hz⟩

private theorem acb_arg_fallback_pack {ctx pool scr res z : BitVec 64} {cap : Nat}
    {st st1 : PoolState} {vz : AcbVal} {vpi : ArbVal} {mv : ArfVal} {rv m1v m2v : Option Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hT : RealTransLaws)
    (h136Le : 136 ≤ cap) (hcap : cap < 2 ^ 58) (hExt1 : st.Extends st1)
    (hrel : match (motive := ArbVal → Prop) vpi with
            | .ball b => mv = .finite b.mid ∧ rv = some b.rad
            | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none)
    (hpi : vpi.contains cPi) (hm1v : magLe mv.absMagOpt m1v)
    (hm2v : magLe (magAddOpt m1v rv) m2v)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) (scr + 136#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (cap - 136)) ⋆
      BiPool.At pool st1 ⋆ region (scr + 136#64) (cap - 136) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArfAt st1 (scr + 80#64) mv ⋆
      MagAt (scr + 80#64 + 24#64) rv ⋆ MagAt (scr + 120#64) m2v ⋆
      ArfAt st1 res (.finite 0) ⋆ MagAt (res + 24#64) m2v ⋆
      ArbAt st z vz.1 ⋆ ArbAt st (z + 40#64) vz.2 ⋆ R) m) :
    ∃ vr : ArbVal,
      (∀ w : CComplex, vz.contains w → vr.contains (cComplexArg w)) ∧
      storeOk m i64 (ctx + 8#64) ∧
      storeOk (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) ∧
      (AcbCtxPtrs ctx pool st1 scr cap ⋆ ArbAt st1 res vr ⋆ AcbAt st1 z vz ⋆ R)
        (storeMem (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64)
          (BitVec.ofNat 64 cap)) := by
  have hzp := acb_arg_repack_z hExt1 hExt1 (m := m) (by framecalc using hm)
  have hpihS := arbSlot_pack (m := m) (by
    have a := arfAt_to_slot_sep (by framecalc using hzp : (ArfAt st1 (scr + 80#64) mv ⋆ _) m)
    have b := magAt_to_slot_sep (by framecalc using a : (MagAt (scr + 80#64 + 24#64) rv ⋆ _) m)
    framecalc using b)
  have hpiUpS := magAt_to_slot_sep (by framecalc using hpihS : (MagAt (scr + 120#64) m2v ⋆ _) m)
  cases hm2 : m2v with
  | none =>
    have hpiUpS' := hm2 ▸ hpiUpS
    have hresP := arbAt_pack (p := res) (v := .indet) (m := m) (Or.inr rfl)
      (by framecalc using hpiUpS')
    obtain ⟨hok1, hok2, hctx⟩ := acb_restore3_arb_mag h136Le hcap (m := m)
      (by unfold AcbCtxPtrs; framecalc using hresP)
    exact ⟨.indet, fun _ _ => arbVal_contains_indet _, hok1, hok2, by framecalc using hctx⟩
  | some Rpi =>
    have hpiUpS' := hm2 ▸ hpiUpS
    have hRnn : 0 ≤ Rpi := magAt_nonneg (by framecalc using hpiUpS' :
      (MagAt (res + 24#64) (some Rpi) ⋆ _) m)
    have hresP := arbAt_pack (p := res) (v := .ball ⟨0, Rpi, hRnn⟩) (m := m) ⟨rfl, rfl⟩
      (by framecalc using hpiUpS')
    obtain ⟨hok1, hok2, hctx⟩ := acb_restore3_arb_mag h136Le hcap (m := m)
      (by unfold AcbCtxPtrs; framecalc using hresP)
    obtain ⟨_, _, hpiBnd⟩ := arb_fallback_mag_upper hrel hm1v hm2v hm2
    have hpiLe : cPi ≤ CReal.ofRat Rpi := (hpiBnd cPi hpi).2
    refine ⟨.ball ⟨0, Rpi, hRnn⟩, fun w _ => ?_, hok1, hok2, by framecalc using hctx⟩
    obtain ⟨hlo, hhi⟩ := cComplexArg_bounds hT w
    exact arb_zero_mag_ball_contains hRnn (by grind) (by grind)

theorem acb_arg_wp (Γ : Env) (hT : RealTransLaws)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbZero : Γ.Has "acb_is_zero" acbIsZeroFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hArbIsZero : Γ.Has "arb_is_zero" arbIsZeroSpec)
    (hArbPos : Γ.Has "arb_is_positive" AcbArbDeps.arbIsPositiveFullSpec)
    (hArbNegP : Γ.Has "arb_is_negative" AcbArbDeps.arbIsNegativeFullSpec)
    (hArbDiv : Γ.Has "arb_div" (arbBinaryDisjSpec (fun _ ry => ry ≠ 0) (· / ·)))
    (hArbAtan : Γ.Has "arb_atan" AcbArbDeps.arbAtanFullSpec)
    (hArbPi : Γ.Has "arb_const_pi" AcbArbDeps.arbConstPiFullSpec)
    (hArbMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiInplaceSpec)
    (hArbAdd : Γ.Has "arb_add" (arbBinaryDisjSpec (fun _ _ => True) (· + ·)))
    (hArbSub : Γ.Has "arb_sub" (arbBinaryDisjSpec (fun _ _ => True) (· - ·)))
    (hArbNeg : Γ.Has "arb_neg" arbNegDisjSpec)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec)
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hMagSet : Γ.Has "mag_set" magSetSpec) :
    ∀ xs m Q X, acbArgFullSpec xs m Q X → Func.wp Γ acb_arg.body xs m Q X := by
  rintro ⟨ctx, res, z, prec, ⟨⟩⟩ m Q X
    ⟨hprec, pool, scr, cap, st, vz, R, hwf, hcap, hpos, hfit, hm, hQ⟩
  dsimp only [Func.wp, acb_arg, acb_arg_body]
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, AcbCtxPtrs ctx pool st scr cap ⋆ ArbSlot res ⋆ R, hwf,
    by framecalc using hm, ?_⟩
  dsimp only
  fbranch _hf0 _hfNz
  · refine wp_call_spec hArbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbAt st z vz ⋆ R, hwf,
      by framecalc using hm, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ => arbVal_contains_indet _) (by framecalc using hm1)
  refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, AcbCtxPtrs ctx pool st scr cap ⋆ ArbSlot res ⋆ R, hwf,
    by framecalc using hm, ?_⟩
  dsimp only
  fbranch hzNz _hz0
  · have hzEx := bool_true_of_ite64_ne_zero hzNz
    refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbAt st z vz ⋆ R, hwf,
      by framecalc using hm, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    refine (hQ 1#64 st (.ball (RatBall.point 0)) m1 (Or.inr rfl) hwf
      (PoolState.Extends.refl st)).1 rfl (fun w hw => ?_) (by framecalc using hm1)
    rw [acbVal_eq_zero_of_isExactZero hzEx hw, cComplexArg_zero]
    exact arbVal_contains_zero_point
  wp_unfold
  refine ⟨pool, acbCtxPtrs_load_pool (by framecalc using hm),
    scr, acbCtxPtrs_load_scr (by framecalc using hm),
    BitVec.ofNat 64 cap, acbCtxPtrs_load_cap (by framecalc using hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ (ArbSlot res ⋆ R))
    (by unfold AcbCtxPtrs at hm; framecalc using hm)
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht0 fun t ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht1 fun atP ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht2 fun pih ok3 m3 h3T h3F ht3 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 16) (by decide) (by decide) (by decide)
    ht3 fun piUp ok4 m4 h4T h4F ht4 => ?_
  refine wp_join0_same (ok4 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap ht4
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m4) (by framecalc using hmF)
    exact ⟨hok1, hok2, (hQ 0#64 st .indet _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hctx)⟩
  intro Jaf hJaf
  fbranch h1z h1nz
  · wp_unfold; exact hJaf
      (by cases ok4; rfl; exact absurd h1z (h1T (h2T (h3T (h4T rfl).1).1).1).2.2)
  fbranch h2z h2nz
  · wp_unfold; exact hJaf (by cases ok4; rfl; exact absurd h2z (h2T (h3T (h4T rfl).1).1).2.2)
  fbranch h3z h3nz
  · wp_unfold; exact hJaf (by cases ok4; rfl; exact absurd h3z (h3T (h4T rfl).1).2.2)
  fbranch h4z h4nz
  · wp_unfold; exact hJaf (by cases ok4; rfl; exact absurd h4z (h4T rfl).2.2)
  obtain ⟨h136Le, h1eq, rfl, rfl, rfl, hm4c⟩ :=
    acb_arg_alloc4_carve h1T h1F h2T h2F h3T h3F h4T h4F h1nz h2nz h3nz h4nz ht4
  rcases h1eq.symm with rfl
  obtain ⟨hcapSub, hposSub, hfitSub⟩ := acbCtxPtrs_sub_bounds hcap hpos hfit h136Le
  let JoinInv : BitVec 64 → Mem 64 → Prop := fun ok mF =>
    ∃ (stF : PoolState) (vr : ArbVal),
      (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
      (ok = 1#64 → (∀ w : CComplex, vz.contains w → vr.contains (cComplexArg w)) ∧
        (AcbCtxPtrs ctx pool stF (scr + 136#64) (cap - 136) ⋆
          ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
          MagSlot (scr + 120#64) ⋆ ArbAt stF res vr ⋆ AcbAt stF z vz ⋆ R) mF) ∧
      (ok = 0#64 →
        (AcbCtxPtrs ctx pool stF (scr + 136#64) (cap - 136) ⋆
          ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
          MagSlot (scr + 120#64) ⋆ ArbSlot res ⋆ AcbAt stF z vz ⋆ R) mF)
  let FailInv : Mem 64 → Prop := fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
    (AcbCtxPtrs ctx pool stF (scr + 136#64) (cap - 136) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
      MagSlot (scr + 120#64) ⋆ ArbSlot res ⋆ AcbAt stF z vz ⋆ R) mF
  have hJoinRet : ∀ ok mF, JoinInv ok mF →
      storeOk mF i64 (ctx + 8#64) ∧
      storeOk (storeMem mF i64 (ctx + 8#64) scr) i64 (ctx + 16#64) ∧
      Q (ok, ()) (storeMem (storeMem mF i64 (ctx + 8#64) scr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 cap)) := by
    rintro ok mF ⟨stF, vr, hok, hwfF, hExtF, h1F, h0F⟩
    rcases hok with rfl | rfl
    · have hm0 := h0F rfl
      obtain ⟨hok1, hok2, hctx⟩ :=
        acb_restore3_arb_mag h136Le hcap (m := mF) (by framecalc using hm0)
      exact ⟨hok1, hok2, (hQ 0#64 stF vr _ (Or.inl rfl) hwfF hExtF).2 rfl
        (by framecalc using hctx)⟩
    · obtain ⟨hvr, hmOk⟩ := h1F rfl
      obtain ⟨hok1, hok2, hctx⟩ :=
        acb_restore3_arb_mag h136Le hcap (m := mF) (by framecalc using hmOk)
      exact ⟨hok1, hok2, (hQ 1#64 stF vr _ (Or.inr rfl) hwfF hExtF).1 rfl hvr
        (by framecalc using hctx)⟩
  wp_unfold
  -- Branch 3: `arb_is_positive(pool, &z->real) != 0`
  refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.1, _, hwf, by unfold AcbCtxPtrs at hm4c; framecalc using hm4c, ?_⟩
  dsimp only
  fbranch hrePos _hreNPos
  · have hreP := bool_true_of_ite64_ne_zero hrePos
    wp_unfold
    refine wp_call_spec hArbIsZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz.2, _, hwf, by framecalc using hm4c, ?_⟩
    dsimp only
    fbranch himZ _himNZ
    · have him0 := bool_true_of_ite64_ne_zero himZ
      refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st, _, hwf, by framecalc using hm4c, fun m5 hm5 => ?_⟩
      dsimp only; wp_unfold
      have hzp := acbAt_pack (by framecalc using hm5 :
        (ArbAt st z vz.1 ⋆ ArbAt st (z + 40#64) vz.2 ⋆ _) m5)
      obtain ⟨hok1, hok2, hctx⟩ :=
        acb_restore3_arb_mag h136Le hcap (m := m5) (by framecalc using hzp)
      refine ⟨hok1, hok2, (hQ 1#64 st (.ball (RatBall.point 0)) _ (Or.inr rfl) hwf
        (PoolState.Extends.refl st)).1 rfl (fun w hw => ?_) (by framecalc using hctx)⟩
      rw [show w = (w.1, 0) from Prod.ext rfl (arbVal_eq_zero_of_isExactZero him0 hw.2),
        cComplexArg_pos_real_zero_imag hT (arbVal_pos_of_isStrictlyPos hreP hw.1)]
      exact arbVal_contains_zero_point
    · fjoin_vars (inv := JoinInv)
      · intro hji; wp_unfold; exact hJoinRet _ _ hji
      · wp_unfold
        refine wp_call_spec hArbDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 136#64, cap - 136, st, vz.2, vz.1, _, hwf, hcapSub, hposSub, hfitSub,
          by framecalc using hm4c, fun _ st1 vt mA _ hwf1 hExt1 =>
          ⟨fun h1 ht hmA => ?_, fun h0 hmA => ?_⟩⟩
        · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
          refine wp_call_spec hArbAtan ?_; dsimp only [vals, Arg.val]
          refine ⟨by omega, Or.inl ⟨pool, scr + 136#64, cap - 136, st1, vt, _, hwf1, hcapSub,
            hposSub, hfitSub, by framecalc using hmA, fun _ st2 vr mB _ hwf2 hExt2 =>
            ⟨fun h2 hvr hmB => ?_, fun h0 hmB => ?_⟩⟩⟩
          · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
            wp_unfold
            have hzp := acb_arg_repack_z hExt2 hExt2 (m := mB) (by framecalc using hmB)
            have hts := arbAt_to_slot_sep (by framecalc using hzp : (ArbAt st2 scr vt ⋆ _) mB)
            refine hJ 1#64 mB ⟨st2, vr, Or.inr rfl, hwf2, PoolState.Extends.trans hExt1 hExt2,
              fun _ => ⟨fun w hw => ?_, by framecalc using hts⟩, fun h => absurd h (by decide)⟩
            have hw1 := arbVal_pos_of_isStrictlyPos hreP hw.1
            rw [cComplexArg_pos_real hw1]
            exact hvr _ (ht w.2 w.1 hw.2 hw.1 hw1.2.symm) trivial
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hzp := acb_arg_repack_z hExt2 hExt2 (m := mB) (by framecalc using hmB)
              have hts := arbAt_to_slot_sep (by framecalc using hzp : (ArbAt st2 scr vt ⋆ _) mB)
              exact hJ 0#64 mB ⟨st2, .indet, Or.inl rfl, hwf2, PoolState.Extends.trans hExt1 hExt2,
                fun h => absurd h (by decide), fun _ => by framecalc using hts⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hzp := acbAt_pack (by framecalc using hmA :
              (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) mA)
            exact hJ 0#64 mA ⟨st1, .indet, Or.inl rfl, hwf1, hExt1,
              fun h => absurd h (by decide), fun _ => by framecalc using hzp⟩
          · exact absurd rfl hbad
  -- Branch 4: `arb_is_positive(pool, &z->imag) != 0`
  wp_unfold
  refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.2, _, hwf, by unfold AcbCtxPtrs at hm4c; framecalc using hm4c, ?_⟩
  dsimp only
  fbranch himPos _himNPos
  · have himP := bool_true_of_ite64_ne_zero himPos
    fjoin_vars (inv := JoinInv)
    · intro hji; wp_unfold; exact hJoinRet _ _ hji
    · wp_unfold
      refine wp_call_spec hArbDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 136#64, cap - 136, st, vz.1, vz.2, _, hwf, hcapSub, hposSub, hfitSub,
        by framecalc using hm4c, fun _ st1 vt mA _ hwf1 hExt1 =>
        ⟨fun h1 ht hmA => ?_, fun h0 hmA => ?_⟩⟩
      · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
        refine wp_call_spec hArbAtan ?_; dsimp only [vals, Arg.val]
        refine ⟨bv64_toNat_add_le (k := 20) (by omega) (by decide),
          Or.inl ⟨pool, scr + 136#64, cap - 136, st1, vt, _, hwf1, hcapSub, hposSub, hfitSub,
            by framecalc using hmA, fun _ st2 vat mB _ hwf2 hExt2 =>
            ⟨fun h2 hat hmB => ?_, fun h0 hmB => ?_⟩⟩⟩
        · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt02 := PoolState.Extends.trans hExt1 hExt2
          refine wp_call_spec hArbPi ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, scr + 136#64, cap - 136, st2, _, hwf2,
            bv64_toNat_add_le (k := 20) (by omega) (by decide), hcapSub, hposSub, hfitSub,
            by framecalc using hmB, fun _ st3 vpi mC _ hwf3 hExt3 =>
            ⟨fun h3 hpi hmC => ?_, fun h0 hmC => ?_⟩⟩
          · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt03 := PoolState.Extends.trans hExt02 hExt3
            wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st3, vpi, _, rfl, hwf3, by framecalc using hmC, fun vpih mD hpih hmD => ?_⟩
            dsimp only
            have hDat := sep_mono (P' := ArbAt st3 (scr + 40#64) vat) (fun _ h =>
              ArbAt.mono hExt3 h)
              (by framecalc using hmD : (ArbAt st2 (scr + 40#64) vat ⋆ _) mD)
            refine wp_call_spec hArbSub ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, scr + 136#64, cap - 136, st3, vpih, vat, _, hwf3, hcapSub, hposSub,
              hfitSub, by framecalc using hDat, fun _ st4 vr mE _ hwf4 hExt4 =>
              ⟨fun h4 hvr hmE => ?_, fun h0 hmE => ?_⟩⟩
            · subst h4; wp_unfold
              have hExt14 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4)
              have hs3 := acb_arg_drop3_repack_z hExt14 hExt14 (m := mE) (p1 := scr)
                (p2 := scr + 40#64) (p3 := scr + 80#64) (by framecalc using hmE)
              refine hJ 1#64 mE ⟨st4, vr, Or.inr rfl, hwf4, PoolState.Extends.trans hExt03 hExt4,
                fun _ => ⟨fun w hw => ?_, by framecalc using hs3⟩, fun h => absurd h (by decide)⟩
              have hw2 := arbVal_pos_of_isStrictlyPos himP hw.2
              have hpihC : vpih.contains (CReal.ofRat (1 / 2) * cPi) := by
                have := hpih cPi hpi; rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
              rw [cComplexArg_pos_imag hT hw2]
              exact hvr _ _ hpihC (hat _ (ht w.1 w.2 hw.1 hw.2 hw2.2.symm) trivial) trivial
            · subst h0; wp_unfold
              have hExt14 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4)
              have hs3 := acb_arg_drop3_repack_z hExt14 hExt14 (m := mE) (p1 := scr)
                (p2 := scr + 40#64) (p3 := scr + 80#64) (by framecalc using hmE)
              exact hJ 0#64 mE ⟨st4, .indet, Or.inl rfl, hwf4, PoolState.Extends.trans hExt03 hExt4,
                fun h => absurd h (by decide), fun _ => by framecalc using hs3⟩
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hExt13 := PoolState.Extends.trans hExt2 hExt3
              have hs2 := acb_arg_drop2_repack_z hExt13 hExt13 (m := mC) (p1 := scr)
                (p2 := scr + 40#64) (by framecalc using hmC)
              exact hJ 0#64 mC ⟨st3, .indet, Or.inl rfl, hwf3, PoolState.Extends.trans hExt02 hExt3,
                fun h => absurd h (by decide), fun _ => by framecalc using hs2⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hzp := acb_arg_repack_z hExt2 hExt2 (m := mB) (by framecalc using hmB)
            have s1 := arbAt_to_slot_sep (by framecalc using hzp : (ArbAt st2 scr vt ⋆ _) mB)
            exact hJ 0#64 mB ⟨st2, .indet, Or.inl rfl, hwf2, PoolState.Extends.trans hExt1 hExt2,
              fun h => absurd h (by decide), fun _ => by framecalc using s1⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have hzp := acbAt_pack (by framecalc using hmA :
            (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) mA)
          exact hJ 0#64 mA ⟨st1, .indet, Or.inl rfl, hwf1, hExt1,
            fun h => absurd h (by decide), fun _ => by framecalc using hzp⟩
        · exact absurd rfl hbad
  -- Branch 5: `arb_is_negative(pool, &z->imag) != 0`
  wp_unfold
  refine wp_call_spec hArbNegP ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.2, _, hwf, by unfold AcbCtxPtrs at hm4c; framecalc using hm4c, ?_⟩
  dsimp only
  fbranch himNeg _himNNeg
  · have himN := bool_true_of_ite64_ne_zero himNeg
    fjoin_vars (inv := JoinInv)
    · intro hji; wp_unfold; exact hJoinRet _ _ hji
    · wp_unfold
      refine wp_call_spec hArbDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 136#64, cap - 136, st, vz.1, vz.2, _, hwf, hcapSub, hposSub, hfitSub,
        by framecalc using hm4c, fun _ st1 vt mA _ hwf1 hExt1 =>
        ⟨fun h1 ht hmA => ?_, fun h0 hmA => ?_⟩⟩
      · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
        refine wp_call_spec hArbAtan ?_; dsimp only [vals, Arg.val]
        refine ⟨bv64_toNat_add_le (k := 20) (by omega) (by decide),
          Or.inl ⟨pool, scr + 136#64, cap - 136, st1, vt, _, hwf1, hcapSub, hposSub, hfitSub,
            by framecalc using hmA, fun _ st2 vat mB _ hwf2 hExt2 =>
            ⟨fun h2 hat hmB => ?_, fun h0 hmB => ?_⟩⟩⟩
        · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt02 := PoolState.Extends.trans hExt1 hExt2
          refine wp_call_spec hArbPi ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, scr + 136#64, cap - 136, st2, _, hwf2,
            bv64_toNat_add_le (k := 20) (by omega) (by decide), hcapSub, hposSub, hfitSub,
            by framecalc using hmB, fun _ st3 vpi mC _ hwf3 hExt3 =>
            ⟨fun h3 hpi hmC => ?_, fun h0 hmC => ?_⟩⟩
          · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt03 := PoolState.Extends.trans hExt02 hExt3
            wp_unfold
            refine wp_call_spec hArbMul2 ?_; dsimp only [vals, Arg.val]
            refine ⟨st3, vpi, _, rfl, hwf3, by framecalc using hmC, fun vpih mD hpih hmD => ?_⟩
            dsimp only
            have hDat := sep_mono (P' := ArbAt st3 (scr + 40#64) vat) (fun _ h =>
              ArbAt.mono hExt3 h)
              (by framecalc using hmD : (ArbAt st2 (scr + 40#64) vat ⋆ _) mD)
            have hDtS := arbAt_to_slot_sep (by framecalc using hDat : (ArbAt st2 scr vt ⋆ _) mD)
            fjoin_vars (inv := JoinInv)
            · intro hji; wp_unfold; exact hJ _ _ hji
            · refine wp_call_spec hArbAdd ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, scr + 136#64, cap - 136, st3, vpih, vat, _, hwf3, hcapSub, hposSub,
                hfitSub, by framecalc using hDtS, fun _ st4 vsum mE _ hwf4 hExt4 =>
                ⟨fun h4 hsum hmE => ?_, fun h0 hmE => ?_⟩⟩
              · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
                have hExt04 := PoolState.Extends.trans hExt03 hExt4
                refine wp_call_spec hArbNeg ?_; dsimp only [vals, Arg.val]
                refine ⟨st4, vsum, _, hwf4, by unfold AcbCtxPtrs at hmE; framecalc using hmE,
                  fun _ st5 vr mF _ hwf5 hExt5 => ⟨fun h5 ⟨_, hvr⟩ hmF => ?_, fun h0 hmF => ?_⟩⟩
                · subst h5; fbranch hbad _h; · exact absurd hbad (by decide)
                  wp_unfold
                  have hExt15 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3
                    (PoolState.Extends.trans hExt4 hExt5))
                  have hs3 := acb_arg_drop3_repack_z hExt15 hExt15 (m := mF) (p1 := scr)
                    (p2 := scr + 40#64) (p3 := scr + 80#64) (by framecalc using hmF)
                  refine hJ 1#64 mF ⟨st5, vr, Or.inr rfl, hwf5,
                    PoolState.Extends.trans hExt04 hExt5,
                    fun _ => ⟨fun w hw => ?_, by unfold AcbCtxPtrs; framecalc using hs3⟩,
                    fun h => absurd h (by decide)⟩
                  have hw2 := arbVal_neg_of_isStrictlyNeg himN hw.2
                  have hpihC : vpih.contains (CReal.ofRat (1 / 2) * cPi) := by
                    have := hpih cPi hpi
                    rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
                  rw [cComplexArg_neg_imag hT hw2]
                  exact hvr _ (hsum _ _ hpihC (hat _ (ht w.1 w.2 hw.1 hw.2 hw2.2) trivial) trivial)
                · subst h0; fbranch _h hbad
                  · wp_unfold
                    have hExt15 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3
                      (PoolState.Extends.trans hExt4 hExt5))
                    have hs3 := acb_arg_drop3_repack_z hExt15 hExt15 (m := mF) (p1 := scr)
                      (p2 := scr + 40#64) (p3 := scr + 80#64) (by framecalc using hmF)
                    exact hJ 0#64 mF ⟨st5, .indet, Or.inl rfl, hwf5,
                      PoolState.Extends.trans hExt04 hExt5,
                      fun h => absurd h (by decide),
                      fun _ => by unfold AcbCtxPtrs; framecalc using hs3⟩
                  · exact absurd rfl hbad
              · subst h0; fbranch _h hbad
                · wp_unfold
                  have hExt14 := PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4)
                  have hs2 := acb_arg_drop2_repack_z hExt14 hExt14 (m := mE) (p1 := scr + 40#64)
                    (p2 := scr + 80#64) (by framecalc using hmE)
                  exact hJ 0#64 mE ⟨st4, .indet, Or.inl rfl, hwf4,
                    PoolState.Extends.trans hExt03 hExt4,
                    fun h => absurd h (by decide), fun _ => by framecalc using hs2⟩
                · exact absurd rfl hbad
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hExt13 := PoolState.Extends.trans hExt2 hExt3
              have hs2 := acb_arg_drop2_repack_z hExt13 hExt13 (m := mC) (p1 := scr)
                (p2 := scr + 40#64) (by framecalc using hmC)
              exact hJ 0#64 mC ⟨st3, .indet, Or.inl rfl, hwf3, PoolState.Extends.trans hExt02 hExt3,
                fun h => absurd h (by decide), fun _ => by framecalc using hs2⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hzp := acb_arg_repack_z hExt2 hExt2 (m := mB) (by framecalc using hmB)
            have s1 := arbAt_to_slot_sep (by framecalc using hzp : (ArbAt st2 scr vt ⋆ _) mB)
            exact hJ 0#64 mB ⟨st2, .indet, Or.inl rfl, hwf2, PoolState.Extends.trans hExt1 hExt2,
              fun h => absurd h (by decide), fun _ => by framecalc using s1⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have hzp := acbAt_pack (by framecalc using hmA :
            (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) mA)
          exact hJ 0#64 mA ⟨st1, .indet, Or.inl rfl, hwf1, hExt1,
            fun h => absurd h (by decide), fun _ => by framecalc using hzp⟩
        · exact absurd rfl hbad
  -- Branch 6 & 7: negative real axis vs fallback `[-pi_up, +pi_up]`
  refine wp_join0_same True ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    refine wp_call_spec hArbPi ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr + 136#64, cap - 136, st, _, hwf, by decide, hcapSub, hposSub, hfitSub,
      by framecalc using hm4c, fun _ st1 vpi mA _ hwf1 hExt1 =>
      ⟨fun h1 hpi hmA => ?_, fun h0 hmA => ?_⟩⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      obtain ⟨mv, rv, hrel, hAun⟩ := arbAt_unpack (by framecalc using hmA :
        (ArbAt st1 (scr + 80#64) vpi ⋆ _) mA)
      refine wp_call_spec hArfGetMag ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, mv, _, hwf1, by unfold AcbCtxPtrs at hAun; framecalc using hAun,
        fun m1v mB hm1v hmB => ?_⟩
      dsimp only; wp_unfold
      refine wp_mag_add_inplace hMagAdd (by framecalc using hmB) fun m2v mC hm2v hmC => ?_
      have hCres := arbSlot_unpack (by framecalc using hmC : (ArbSlot res ⋆ _) mC)
      refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, _, hwf1, by framecalc using hCres, fun mD hmD => ?_⟩
      dsimp only; wp_unfold
      refine wp_mag_set_at hMagSet (by framecalc using hmD) fun mE hmE => ?_
      wp_unfold
      obtain ⟨vr, hvr, hok1, hok2, hctx⟩ := acb_arg_fallback_pack hT h136Le hcap hExt1
        (by cases vpi <;> exact hrel) hpi hm1v hm2v (m := mE) (by framecalc using hmE)
      exact ⟨hok1, hok2, (hQ 1#64 st1 vr _ (Or.inr rfl) hwf1 hExt1).1 rfl hvr
        (by framecalc using hctx)⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hzp := acb_arg_repack_z hExt1 hExt1 (m := mA) (by framecalc using hmA)
        obtain ⟨hok1, hok2, hctx⟩ :=
          acb_restore3_arb_mag h136Le hcap (m := mA) (by framecalc using hzp)
        exact ⟨hok1, hok2, (hQ 0#64 st1 .indet _ (Or.inl rfl) hwf1 hExt1).2 rfl
          (by framecalc using hctx)⟩
      · exact absurd rfl hbad
  intro Jfb hJfb
  refine wp_call_spec hArbNegP ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.1, _, hwf, by unfold AcbCtxPtrs at hm4c; framecalc using hm4c, ?_⟩
  dsimp only
  fbranch hreNeg _hreNNeg
  · have hreN := bool_true_of_ite64_ne_zero hreNeg
    wp_unfold
    refine wp_call_spec hArbIsZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz.2, _, hwf, by framecalc using hm4c, ?_⟩
    dsimp only
    fbranch himZ _himNZ
    · have him0 := bool_true_of_ite64_ne_zero himZ
      refine wp_call_spec hArbPi ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 136#64, cap - 136, st, _, hwf, by omega, hcapSub, hposSub, hfitSub,
        by framecalc using hm4c, fun _ st1 vr mA _ hwf1 hExt1 =>
        ⟨fun h1 hvr hmA => ?_, fun h0 hmA => ?_⟩⟩
      · subst h1; wp_unfold
        have hzp := acb_arg_repack_z hExt1 hExt1 (m := mA) (by framecalc using hmA)
        obtain ⟨hok1, hok2, hctx⟩ :=
          acb_restore3_arb_mag h136Le hcap (m := mA) (by framecalc using hzp)
        refine ⟨hok1, hok2, (hQ 1#64 st1 vr _ (Or.inr rfl) hwf1 hExt1).1 rfl (fun w hw => ?_)
          (by framecalc using hctx)⟩
        rw [show w = (w.1, 0) from Prod.ext rfl (arbVal_eq_zero_of_isExactZero him0 hw.2),
          cComplexArg_neg_real_zero_imag hT (arbVal_neg_of_isStrictlyNeg hreN hw.1)]
        exact hvr
      · subst h0; wp_unfold
        have hzp := acb_arg_repack_z hExt1 hExt1 (m := mA) (by framecalc using hmA)
        obtain ⟨hok1, hok2, hctx⟩ :=
          acb_restore3_arb_mag h136Le hcap (m := mA) (by framecalc using hzp)
        exact ⟨hok1, hok2, (hQ 0#64 st1 .indet _ (Or.inl rfl) hwf1 hExt1).2 rfl
          (by framecalc using hctx)⟩
    · wp_unfold; exact hJfb trivial
  · wp_unfold; exact hJfb trivial

/-! ## 3. `acb_sqrt_wp` (Fn 26, Pure Algebraic — Zero `RealTransLaws`, Aliasing-Safe) & Helpers -/

private theorem acb_sqrt_alloc6_carve {ctx pool scr z : BitVec 64} {st : PoolState} {cap : Nat}
    {vz : AcbVal} {P : Mem 64 → Prop} {m : Mem 64} {p1 p2 p3 p4 p5 p6 : BitVec 64}
    {ok1 ok2 ok3 ok4 ok5 ok6 : Bool}
    (h1T : ok1 = true → true = true ∧ p1 = scr + BitVec.ofNat 64 0 ∧ p1 ≠ 0#64)
    (h1F : ok1 = false → true = false ∨ p1 = 0#64)
    (h2T : ok2 = true → ok1 = true ∧ p2 = scr + BitVec.ofNat 64 40 ∧ p2 ≠ 0#64)
    (h2F : ok2 = false → ok1 = false ∨ p2 = 0#64)
    (h3T : ok3 = true → ok2 = true ∧ p3 = scr + BitVec.ofNat 64 80 ∧ p3 ≠ 0#64)
    (h3F : ok3 = false → ok2 = false ∨ p3 = 0#64)
    (h4T : ok4 = true → ok3 = true ∧ p4 = scr + BitVec.ofNat 64 120 ∧ p4 ≠ 0#64)
    (h4F : ok4 = false → ok3 = false ∨ p4 = 0#64)
    (h5T : ok5 = true → ok4 = true ∧ p5 = scr + BitVec.ofNat 64 160 ∧ p5 ≠ 0#64)
    (h5F : ok5 = false → ok4 = false ∨ p5 = 0#64)
    (h6T : ok6 = true → ok5 = true ∧ p6 = scr + BitVec.ofNat 64 200 ∧ p6 ≠ 0#64)
    (h6F : ok6 = false → ok5 = false ∨ p6 = 0#64)
    (h1nz : p1 ≠ 0#64) (h2nz : p2 ≠ 0#64) (h3nz : p3 ≠ 0#64)
    (h4nz : p4 ≠ 0#64) (h5nz : p5 ≠ 0#64) (h6nz : p6 ≠ 0#64)
    (ht6 : AllocTrack ctx pool scr cap 216 ok6 (BiPool.At pool st ⋆ AcbAt st z vz ⋆ P) m) :
    216 ≤ cap ∧ p1 = scr ∧ p2 = scr + 40#64 ∧ p3 = scr + 80#64 ∧ p4 = scr + 120#64 ∧
    p5 = scr + 160#64 ∧ p6 = scr + 200#64 ∧
    (AcbCtxPtrs ctx pool st (scr + 216#64) (cap - 216) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
      ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
      AcbAt st z vz ⋆ P) m := by
  have hok6T : ok6 = true := by
    cases h : ok6
    · exfalso
      rcases h6F h with h5 | h0; rotate_left; exact h6nz h0
      rcases h5F h5 with h4 | h0; rotate_left; exact h5nz h0
      rcases h4F h4 with h3 | h0; rotate_left; exact h4nz h0
      rcases h3F h3 with h2 | h0; rotate_left; exact h3nz h0
      rcases h2F h2 with h1 | h0; rotate_left; exact h2nz h0
      rcases h1F h1 with h0 | h0; cases h0; exact h1nz h0
    · rfl
  obtain ⟨hok5T, hp6, _⟩ := h6T hok6T; obtain ⟨hok4T, hp5, _⟩ := h5T hok5T
  obtain ⟨hok3T, hp4, _⟩ := h4T hok4T; obtain ⟨hok2T, hp3, _⟩ := h3T hok3T
  obtain ⟨hok1T, hp2, _⟩ := h2T hok2T; obtain ⟨_, hp1, _⟩ := h1T hok1T
  obtain ⟨u6, h216Le, hu6Eq, hm6⟩ := ht6; have hu6 : u6 = 216 := hu6Eq hok6T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hp1
  subst hu6
  have hc := acb_carve5_arb_mag (by framecalc using hm6 : (region scr 216 ⋆ _) m)
  exact ⟨h216Le, hp1, hp2, hp3, hp4, hp5, hp6, by unfold AcbCtxPtrs; framecalc using hc⟩

private theorem acb_sqrt_fallback_pack {ctx pool scr res z : BitVec 64} {cap : Nat}
    {mode : AcbUnMode} {stF : PoolState} {vz : AcbVal} {vr : ArbVal} {mv : ArfVal}
    {rv m1v m2v m3v : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (h216Le : 216 ≤ cap) (hcap : cap < 2 ^ 58)
    (hrel : match (motive := ArbVal → Prop) vr with
            | .ball b => mv = .finite b.mid ∧ rv = some b.rad
            | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none)
    (hr : ∀ w : CComplex, vz.contains w → vr.contains (cComplexAbs w))
    (hm1v : magLe mv.absMagOpt m1v) (hm2v : magLe (magAddOpt m1v rv) m2v)
    (hm3v : magSqrtUpper m2v m3v)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) (scr + 216#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (cap - 216)) ⋆
      BiPool.At pool stF ⋆ region (scr + 216#64) (cap - 216) ⋆
      ArfAt stF scr mv ⋆ MagAt (scr + 24#64) rv ⋆
      ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆ ArbSlot (scr + 120#64) ⋆
      ArbSlot (scr + 160#64) ⋆ MagAt (scr + 200#64) m3v ⋆
      ArfAt stF res (.finite 0) ⋆ MagAt (res + 24#64) m3v ⋆
      ArfAt stF (res + 40#64) (.finite 0) ⋆ MagAt (res + 40#64 + 24#64) m3v ⋆
      AcbUnRest mode stF z vz ⋆ R) m) :
    ∃ vout : AcbVal,
      (∀ w : CComplex, vz.contains w → vout.contains (cComplexSqrt w)) ∧
      storeOk m i64 (ctx + 8#64) ∧
      storeOk (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) ∧
      (AcbCtxPtrs ctx pool stF scr cap ⋆ AcbUnPost mode stF res z vz vout ⋆ R)
        (storeMem (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64)
          (BitVec.ofNat 64 cap)) := by
  have hrS := arbSlot_pack (m := m) (by
    have a := arfAt_to_slot_sep (by framecalc using hm : (ArfAt stF scr mv ⋆ _) m)
    have b := magAt_to_slot_sep (by framecalc using a : (MagAt (scr + 24#64) rv ⋆ _) m)
    framecalc using b)
  have hrhiS := magAt_to_slot_sep (by framecalc using hrS : (MagAt (scr + 200#64) m3v ⋆ _) m)
  cases hm3 : m3v with
  | none =>
    have hrhiS' := hm3 ▸ hrhiS
    have h1p := arbAt_pack (p := res) (v := .indet) (m := m) (Or.inr rfl)
      (by framecalc using hrhiS')
    have h2p := arbAt_pack (p := res + 40#64) (v := .indet) (m := m) (Or.inr rfl)
      (by framecalc using h1p)
    have hresP := acbAt_pack (by framecalc using h2p :
      (ArbAt stF res .indet ⋆ ArbAt stF (res + 40#64) .indet ⋆ _) m)
    obtain ⟨hok1, hok2, hctx⟩ := acb_restore5_arb_mag h216Le hcap (m := m)
      (by unfold AcbCtxPtrs; framecalc using hresP)
    exact ⟨(.indet, .indet), fun _ _ => acbVal_contains_indet _, hok1, hok2,
      by unfold AcbUnPost; framecalc using hctx⟩
  | some Rhi =>
    have hrhiS' := hm3 ▸ hrhiS
    have hRnn : 0 ≤ Rhi := magAt_nonneg (by framecalc using hrhiS' :
      (MagAt (res + 24#64) (some Rhi) ⋆ _) m)
    have h1p := arbAt_pack (p := res) (v := .ball ⟨0, Rhi, hRnn⟩) (m := m) ⟨rfl, rfl⟩
      (by framecalc using hrhiS')
    have h2p := arbAt_pack (p := res + 40#64) (v := .ball ⟨0, Rhi, hRnn⟩) (m := m) ⟨rfl, rfl⟩
      (by framecalc using h1p)
    have hresP := acbAt_pack (by framecalc using h2p :
      (ArbAt stF res (.ball ⟨0, Rhi, hRnn⟩) ⋆ ArbAt stF (res + 40#64) (.ball ⟨0, Rhi, hRnn⟩) ⋆ _) m)
    obtain ⟨hok1, hok2, hctx⟩ := acb_restore5_arb_mag h216Le hcap (m := m)
      (by unfold AcbCtxPtrs; framecalc using hresP)
    rw [hm3] at hm3v
    cases hm2 : m2v with
    | none => rw [hm2] at hm3v; exact False.elim hm3v
    | some S2 =>
      rw [hm2] at hm3v; simp only [magSqrtUpper] at hm3v
      obtain ⟨_, _, hrBnd⟩ := arb_fallback_mag_upper hrel hm1v hm2v hm2
      refine ⟨(.ball ⟨0, Rhi, hRnn⟩, .ball ⟨0, Rhi, hRnn⟩), fun w hw => ?_, hok1, hok2,
        by unfold AcbUnPost; framecalc using hctx⟩
      exact cComplexSqrt_fallback_contains hRnn
        (CReal.le_trans (hrBnd _ (hr w hw)).2 ((CReal.ofRat_le_iff _ _).mpr hm3v))

private theorem acb_sqrt_right_math {vz : AcbVal} {vr vs vs2 vu vd vv vr1 vr2 : ArbVal}
    (hr : ∀ w : CComplex, vz.contains w → vr.contains (cComplexAbs w))
    (hs : ∀ a b : CReal, vr.contains a → vz.1.contains b → vs.contains (a + b))
    (hs2 : ∀ a : CReal, vs.contains a →
      vs2.contains (a * CReal.ofRat (dyadicVal 1 (BitVec.signExtend 64 (-1 : BitVec 32)).toInt)))
    (hsP : vs2.isStrictlyPos = true)
    (hu : ∀ a : CReal, vs2.contains a → 0 ≤ a → vu.contains (cSqrt a))
    (hd : ∀ a : CReal, vu.contains a →
      vd.contains (a * CReal.ofRat (dyadicVal 1 (BitVec.signExtend 64 (1 : BitVec 32)).toInt)))
    (hv : ∀ a b : CReal, vz.2.contains a → vd.contains b → b ≠ 0 → vv.contains (a / b))
    (hvr1 : ∀ a : CReal, vu.contains a → vr1.contains a)
    (hvr2 : ∀ a : CReal, vv.contains a → vr2.contains a) :
    ∀ w : CComplex, vz.contains w → AcbVal.contains (cComplexSqrt w) (vr1, vr2) := by
  intro w hw
  have hsW : vs2.contains (CReal.ofRat (1 / 2) * (cComplexAbs w + w.1)) := by
    have := hs2 _ (hs _ _ (hr w hw) hw.1)
    rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
  have hsPosW := arbVal_pos_of_isStrictlyPos hsP hsW
  obtain ⟨h2uNe, hsqEq⟩ := cComplexSqrt_right_formula hsPosW
  have huW := hu _ hsW hsPosW.1
  have hdW : vd.contains (CReal.ofRat 2 * cSqrt (CReal.ofRat (1 / 2) * (cComplexAbs w + w.1))) := by
    have := hd _ huW; rwa [bv64_sext32_one_toInt, creal_mul_dyadic_pos1] at this
  rw [hsqEq]
  exact ⟨hvr1 _ huW, hvr2 _ (hv _ _ hw.2 hdW h2uNe)⟩

private theorem acb_sqrt_left_math {vz : AcbVal} {vr vs vs2 vv vd vu vr1 vr2 : ArbVal}
    (hImSign : vz.2.isStrictlyPos = true ∨ vz.2.isStrictlyNeg = true)
    (hr : ∀ w : CComplex, vz.contains w → vr.contains (cComplexAbs w))
    (hs : ∀ a b : CReal, vr.contains a → vz.1.contains b → vs.contains (a - b))
    (hs2 : ∀ a : CReal, vs.contains a →
      vs2.contains (a * CReal.ofRat (dyadicVal 1 (BitVec.signExtend 64 (-1 : BitVec 32)).toInt)))
    (hsP : vs2.isStrictlyPos = true)
    (hvv : ∀ w : CComplex, vz.contains w →
      let sW := CReal.ofRat (1 / 2) * (cComplexAbs w - w.1)
      vv.contains (if vz.2.isStrictlyNeg then -cSqrt sW else cSqrt sW))
    (hd : ∀ a : CReal, vv.contains a →
      vd.contains (a * CReal.ofRat (dyadicVal 1 (BitVec.signExtend 64 (1 : BitVec 32)).toInt)))
    (hu : ∀ a b : CReal, vz.2.contains a → vd.contains b → b ≠ 0 → vu.contains (a / b))
    (hvr1 : ∀ a : CReal, vu.contains a → vr1.contains a)
    (hvr2 : ∀ a : CReal, vv.contains a → vr2.contains a) :
    ∀ w : CComplex, vz.contains w → AcbVal.contains (cComplexSqrt w) (vr1, vr2) := by
  intro w hw
  have hsW : vs2.contains (CReal.ofRat (1 / 2) * (cComplexAbs w - w.1)) := by
    have := hs2 _ (hs _ _ (hr w hw) hw.1)
    rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
  have hsPosW := arbVal_pos_of_isStrictlyPos hsP hsW
  rcases hImSign with himP | himN
  · have hNotNeg : vz.2.isStrictlyNeg = false := by
      cases hn : vz.2.isStrictlyNeg; rfl
      exact False.elim (arbVal_not_pos_and_neg himP hn)
    have hvW := hvv w hw; simp only [hNotNeg, Bool.false_eq_true, ↓reduceIte] at hvW
    obtain ⟨h2vNe, hsqEq⟩ := cComplexSqrt_imag_pos_formula
      (arbVal_pos_of_isStrictlyPos himP hw.2) hsPosW
    have hdW : vd.contains
        (CReal.ofRat 2 * cSqrt (CReal.ofRat (1 / 2) * (cComplexAbs w - w.1))) := by
      have := hd _ hvW; rwa [bv64_sext32_one_toInt, creal_mul_dyadic_pos1] at this
    rw [hsqEq]
    exact ⟨hvr1 _ (hu _ _ hw.2 hdW h2vNe), hvr2 _ hvW⟩
  · have hvW := hvv w hw; simp only [himN, ↓reduceIte] at hvW
    obtain ⟨h2vNe, hsqEq⟩ := cComplexSqrt_imag_neg_formula
      (arbVal_neg_of_isStrictlyNeg himN hw.2) hsPosW
    have hdW : vd.contains
        (CReal.ofRat 2 * (-cSqrt (CReal.ofRat (1 / 2) * (cComplexAbs w - w.1)))) := by
      have := hd _ hvW; rwa [bv64_sext32_one_toInt, creal_mul_dyadic_pos1] at this
    rw [hsqEq]
    exact ⟨hvr1 _ (hu _ _ hw.2 hdW h2vNe), hvr2 _ hvW⟩

private theorem acb_sqrt_repack_fail {mode : AcbUnMode} {s1 s2 sF : PoolState} {res z : BitVec 64}
    {vz : AcbVal} {Rz P : Mem 64 → Prop} {m : Mem 64}
    (he1 : s1.Extends sF) (he2 : s2.Extends sF)
    (hrepackZ : ∀ {st' : PoolState} {F : Mem 64 → Prop} {m' : Mem 64},
      (AcbAt st' z vz ⋆ Rz ⋆ F) m' → (AcbUnPre mode st' res z vz ⋆ F) m')
    (hm : (ArbAt s1 z vz.1 ⋆ ArbAt s2 (z + 40#64) vz.2 ⋆ Rz ⋆ P) m) :
    (AcbUnFail mode sF res z vz ⋆ P) m := by
  have hzp := acb_arg_repack_z he1 he2 (m := m) (by framecalc using hm)
  exact acbUnPre_to_fail (hrepackZ (m' := m) (by framecalc using hzp))

private theorem acb_sqrt_round_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mode : AcbUnMode} {ctx pool scr res z prec : BitVec 64} {cap : Nat}
    {st st4 : PoolState} {vz : AcbVal} {vu vv : ArbVal} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hArbRnd : Γ.Has "arb_set_round" (arbUnaryDisjSpec (fun _ => True) id))
    (h216Le : 216 ≤ cap) (hcap : cap < 2 ^ 58)
    (hcapSub : cap - 216 < 2 ^ 58) (hposSub : 0 < (scr + 216#64).toNat)
    (hfitSub : (scr + 216#64).toNat + (cap - 216) < 2 ^ 64)
    (hwf4 : st4.Wf) (hExt04 : st.Extends st4)
    (hMath : ∀ vr1 vr2 : ArbVal,
      (∀ a : CReal, vu.contains a → vr1.contains a) →
      (∀ a : CReal, vv.contains a → vr2.contains a) →
      ∀ w : CComplex, vz.contains w → AcbVal.contains (cComplexSqrt w) (vr1, vr2))
    (hm4 : (AcbCtxPtrs ctx pool st4 (scr + 216#64) (cap - 216) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbAt st4 (scr + 80#64) vu ⋆
      ArbAt st4 (scr + 120#64) vv ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
      ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆ AcbUnRest mode st4 z vz ⋆ R) m4)
    {Jfail : Cont []}
    (hJfail : ∀ mF, (∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (AcbCtxPtrs ctx pool stF (scr + 216#64) (cap - 216) ⋆
        ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
        ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
        AcbUnFail mode stF res z vz ⋆ R) mF) → Jfail () mF)
    (hQ : ∀ (st' : PoolState) (vr : AcbVal) (m' : Mem 64), st'.Wf → st.Extends st' →
      (∀ w : CComplex, vz.contains w → vr.contains (cComplexSqrt w)) →
      (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnPost mode st' res z vz vr ⋆ R) m' →
        Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_set_round"
        (Arg.var ctx, Arg.var res, Arg.var (scr + 80#64), Arg.var prec, ()) fun r1 =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var r1.1, Arg.imm 0#64, ()) } fun c1 =>
          .jnz (Arg.var c1.1) (.jump Jfail ())
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var res, Arg.imm 40#64, ()) } fun r40 =>
              Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_set_round"
                (Arg.var ctx, Arg.var r40.1, Arg.var (scr + 120#64), Arg.var prec, ()) fun r2 =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                        args := (Arg.var r2.1, Arg.imm 0#64, ()) } fun c2 =>
                  .jnz (Arg.var c2.1) (.jump Jfail ())
                    (.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var ctx, Arg.imm 8#64, ()) } fun p8 =>
                      .store (t := i64) (Arg.var scr) (Arg.var p8.1)
                        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var ctx, Arg.imm 16#64, ()) } fun p16 =>
                          .store (t := i64) (Arg.var (BitVec.ofNat 64 cap)) (Arg.var p16.1)
                            (.ret (Arg.imm 1#64, ())))))) m4 := by
  refine wp_call_spec hArbRnd ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scr + 216#64, cap - 216, st4, vu, _, hwf4, hcapSub, hposSub, hfitSub,
    by framecalc using hm4, fun _ st5 vr1 m5 _ hwf5 hExt5 =>
    ⟨fun h5 hvr1 hm5 => ?_, fun h0 hm5 => ?_⟩⟩
  · subst h5; fbranch hbad _h; · exact absurd hbad (by decide)
    have hExt05 := PoolState.Extends.trans hExt04 hExt5
    have h5v := sep_mono (P' := ArbAt st5 (scr + 120#64) vv) (fun _ h => ArbAt.mono hExt5 h)
      (by framecalc using hm5 : (ArbAt st4 (scr + 120#64) vv ⋆ _) m5)
    wp_unfold
    refine wp_call_spec hArbRnd ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr + 216#64, cap - 216, st5, vv, _, hwf5, hcapSub, hposSub, hfitSub,
      by framecalc using h5v, fun _ st6 vr2 m6 _ hwf6 hExt6 =>
      ⟨fun h6 hvr2 hm6 => ?_, fun h0 hm6 => ?_⟩⟩
    · subst h6; fbranch hbad _h; · exact absurd hbad (by decide)
      wp_unfold
      have h61 := sep_mono (P' := ArbAt st6 res vr1) (fun _ h => ArbAt.mono hExt6 h)
        (by framecalc using hm6 : (ArbAt st5 res vr1 ⋆ _) m6)
      have h6rest := acbUnRest_mono (PoolState.Extends.trans hExt5 hExt6)
        (by framecalc using h61 : (AcbUnRest mode st4 z vz ⋆ _) m6)
      have h6resP := acbAt_pack (by framecalc using h6rest :
        (ArbAt st6 res vr1 ⋆ ArbAt st6 (res + 40#64) vr2 ⋆ _) m6)
      have s3 := arbAt_to_slot_sep (by framecalc using h6resP : (ArbAt st5 (scr + 80#64) vu ⋆ _) m6)
      have s4 := arbAt_to_slot_sep (by framecalc using s3 : (ArbAt st6 (scr + 120#64) vv ⋆ _) m6)
      obtain ⟨hok1, hok2, hctx⟩ :=
        acb_restore5_arb_mag h216Le hcap (m := m6) (by framecalc using s4)
      exact ⟨hok1, hok2, hQ st6 (vr1, vr2) _ hwf6 (PoolState.Extends.trans hExt05 hExt6)
        (hMath vr1 vr2 (fun a ha => hvr1 a ha trivial) (fun a ha => hvr2 a ha trivial))
        (by unfold AcbUnPost; framecalc using hctx)⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        have h61 := arbAt_to_slot_sep (by framecalc using hm6 : (ArbAt st5 res vr1 ⋆ _) m6)
        have h6rest := acbUnRest_mono (PoolState.Extends.trans hExt5 hExt6)
          (by framecalc using h61 : (AcbUnRest mode st4 z vz ⋆ _) m6)
        have h6resS := acbSlot_pack (by framecalc using h6rest :
          (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆ _) m6)
        have s3 := arbAt_to_slot_sep (by framecalc using h6resS : (ArbAt st5 (scr + 80#64) vu ⋆
          _) m6)
        have s4 := arbAt_to_slot_sep (by framecalc using s3 : (ArbAt st6 (scr + 120#64) vv ⋆ _) m6)
        exact hJfail m6 ⟨st6, hwf6, PoolState.Extends.trans hExt05 hExt6,
          by unfold AcbUnFail; framecalc using s4⟩
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      have h5rest := acbUnRest_mono hExt5 (by framecalc using hm5 : (AcbUnRest mode st4 z vz ⋆
        _) m5)
      have h5resS := acbSlot_pack (by framecalc using h5rest :
        (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆ _) m5)
      have s3 := arbAt_to_slot_sep (by framecalc using h5resS : (ArbAt st5 (scr + 80#64) vu ⋆ _) m5)
      have s4 := arbAt_to_slot_sep (by framecalc using s3 : (ArbAt st4 (scr + 120#64) vv ⋆ _) m5)
      exact hJfail m5 ⟨st5, hwf5, PoolState.Extends.trans hExt04 hExt5,
        by unfold AcbUnFail; framecalc using s4⟩
    · exact absurd rfl hbad

private theorem acb_sqrt_restore_fail1 {ctx pool scr res z : BitVec 64} {cap : Nat}
    {mode : AcbUnMode} {s1 s2 stF : PoolState} {vz : AcbVal} {vr : ArbVal}
    {Rz R : Mem 64 → Prop} {m : Mem 64} (h216Le : 216 ≤ cap) (hcap : cap < 2 ^ 58)
    (he1 : s1.Extends stF) (he2 : s2.Extends stF)
    (hrepackZ : ∀ {st' : PoolState} {F : Mem 64 → Prop} {m' : Mem 64},
      (AcbAt st' z vz ⋆ Rz ⋆ F) m' → (AcbUnPre mode st' res z vz ⋆ F) m')
    (hm : (AcbCtxPtrs ctx pool stF (scr + 216#64) (cap - 216) ⋆
      ArbAt stF scr vr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
      ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
      ArbAt s1 z vz.1 ⋆ ArbAt s2 (z + 40#64) vz.2 ⋆ Rz ⋆ R) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool stF scr cap ⋆ AcbUnFail mode stF res z vz ⋆ R)
      (storeMem (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 cap)) := by
  have hp := acb_sqrt_repack_fail he1 he2 hrepackZ (m := m) (by framecalc using hm)
  have s1 := arbAt_to_slot_sep (by framecalc using hp : (ArbAt stF scr vr ⋆ _) m)
  obtain ⟨hok1, hok2, hctx⟩ := acb_restore5_arb_mag h216Le hcap (m := m) (by framecalc using s1)
  exact ⟨hok1, hok2, by framecalc using hctx⟩

private theorem acb_sqrt_restore_fail2 {ctx pool scr res z : BitVec 64} {cap : Nat}
    {mode : AcbUnMode} {s0 s1 s2 s3 stF : PoolState} {vz : AcbVal} {vr vs2 : ArbVal}
    {Rz R : Mem 64 → Prop} {m : Mem 64} (h216Le : 216 ≤ cap) (hcap : cap < 2 ^ 58)
    (he1 : s1.Extends stF) (he2 : s2.Extends stF)
    (hrepackZ : ∀ {st' : PoolState} {F : Mem 64 → Prop} {m' : Mem 64},
      (AcbAt st' z vz ⋆ Rz ⋆ F) m' → (AcbUnPre mode st' res z vz ⋆ F) m')
    (hm : (AcbCtxPtrs ctx pool stF (scr + 216#64) (cap - 216) ⋆
      ArbAt s0 scr vr ⋆ ArbAt s3 (scr + 40#64) vs2 ⋆ ArbSlot (scr + 80#64) ⋆
      ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
      ArbAt s1 z vz.1 ⋆ ArbAt s2 (z + 40#64) vz.2 ⋆ Rz ⋆ R) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool stF scr cap ⋆ AcbUnFail mode stF res z vz ⋆ R)
      (storeMem (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 cap)) := by
  have hp := acb_sqrt_repack_fail he1 he2 hrepackZ (m := m) (by framecalc using hm)
  have u1 := arbAt_to_slot_sep (by framecalc using hp : (ArbAt s0 scr vr ⋆ _) m)
  have u2 := arbAt_to_slot_sep (by framecalc using u1 : (ArbAt s3 (scr + 40#64) vs2 ⋆ _) m)
  obtain ⟨hok1, hok2, hctx⟩ := acb_restore5_arb_mag h216Le hcap (m := m) (by framecalc using u2)
  exact ⟨hok1, hok2, by framecalc using hctx⟩

private theorem acb_sqrt_v0_neg_math {vz : AcbVal} {vr vs vs2 vv0 vv : ArbVal}
    (hN : vz.2.isStrictlyNeg = true)
    (hr : ∀ w : CComplex, vz.contains w → vr.contains (cComplexAbs w))
    (hs : ∀ a b : CReal, vr.contains a → vz.1.contains b → vs.contains (a - b))
    (hs2 : ∀ a : CReal, vs.contains a →
      vs2.contains (a * CReal.ofRat (dyadicVal 1 (BitVec.signExtend 64 (-1 : BitVec 32)).toInt)))
    (hsP : vs2.isStrictlyPos = true)
    (hv0 : ∀ a : CReal, vs2.contains a → 0 ≤ a → vv0.contains (cSqrt a))
    (hneg : ∀ a : CReal, vv0.contains a → vv.contains (-a)) :
    ∀ w : CComplex, vz.contains w →
      let sW := CReal.ofRat (1 / 2) * (cComplexAbs w - w.1)
      vv.contains (if vz.2.isStrictlyNeg then -cSqrt sW else cSqrt sW) := by
  intro w hw; simp only [hN, ↓reduceIte]
  have hsW : vs2.contains (CReal.ofRat (1 / 2) * (cComplexAbs w - w.1)) := by
    have := hs2 _ (hs _ _ (hr w hw) hw.1)
    rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
  exact hneg _ (hv0 _ hsW (arbVal_pos_of_isStrictlyPos hsP hsW).1)

private theorem acb_sqrt_v0_pos_math {vz : AcbVal} {vr vs vs2 vv0 : ArbVal}
    (hNN : vz.2.isStrictlyNeg = false)
    (hr : ∀ w : CComplex, vz.contains w → vr.contains (cComplexAbs w))
    (hs : ∀ a b : CReal, vr.contains a → vz.1.contains b → vs.contains (a - b))
    (hs2 : ∀ a : CReal, vs.contains a →
      vs2.contains (a * CReal.ofRat (dyadicVal 1 (BitVec.signExtend 64 (-1 : BitVec 32)).toInt)))
    (hsP : vs2.isStrictlyPos = true)
    (hv0 : ∀ a : CReal, vs2.contains a → 0 ≤ a → vv0.contains (cSqrt a)) :
    ∀ w : CComplex, vz.contains w →
      let sW := CReal.ofRat (1 / 2) * (cComplexAbs w - w.1)
      vv0.contains (if vz.2.isStrictlyNeg then -cSqrt sW else cSqrt sW) := by
  intro w hw; simp only [hNN, Bool.false_eq_true, ↓reduceIte]
  have hsW : vs2.contains (CReal.ofRat (1 / 2) * (cComplexAbs w - w.1)) := by
    have := hs2 _ (hs _ _ (hr w hw) hw.1)
    rwa [bv64_sext32_neg1_toInt, creal_mul_dyadic_neg1] at this
  exact hv0 _ hsW (arbVal_pos_of_isStrictlyPos hsP hsW).1

private theorem acb_sqrt_fallback_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mode : AcbUnMode} {ctx pool scr res z : BitVec 64} {cap : Nat}
    {st st1 stF : PoolState} {vz : AcbVal} {vr : ArbVal} {R : Mem 64 → Prop} {mF : Mem 64}
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec)
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hMagSqrt : Γ.Has "mag_sqrt" magSqrtSpec)
    (hMagSet : Γ.Has "mag_set" magSetSpec)
    (h216Le : 216 ≤ cap) (hcap : cap < 2 ^ 58)
    (hwfF : stF.Wf) (hExt1 : st.Extends st1) (hExt1F : st1.Extends stF)
    (hr : ∀ w : CComplex, vz.contains w → vr.contains (cComplexAbs w))
    (hmF : (AcbCtxPtrs ctx pool stF (scr + 216#64) (cap - 216) ⋆
      ArbAt stF scr vr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
      ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
      AcbUnFail mode stF res z vz ⋆ R) mF)
    (hQ : ∀ (vr' : AcbVal) (m' : Mem 64),
      (∀ w : CComplex, vz.contains w → vr'.contains (cComplexSqrt w)) →
      (AcbCtxPtrs ctx pool stF scr cap ⋆ AcbUnPost mode stF res z vz vr' ⋆ R) m' →
        Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
        (Arg.var pool, Arg.var (scr + 200#64), Arg.var scr, ()) fun _ =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var scr, Arg.imm 24#64, ()) } fun rrad =>
          Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
            (Arg.var (scr + 200#64), Arg.var (scr + 200#64), Arg.var rrad.1, ()) fun _ =>
            Expr.call (as := [i64, i64]) (bs := []) "mag_sqrt"
              (Arg.var (scr + 200#64), Arg.var (scr + 200#64), ()) fun _ =>
              Expr.call (as := [i64]) (bs := []) "arf_zero" (Arg.var res, ()) fun _ =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var res, Arg.imm 24#64, ()) } fun r1r =>
                  Expr.call (as := [i64, i64]) (bs := []) "mag_set"
                    (Arg.var r1r.1, Arg.var (scr + 200#64), ()) fun _ =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var res, Arg.imm 40#64, ()) } fun resi =>
                      Expr.call (as := [i64]) (bs := []) "arf_zero" (Arg.var resi.1, ()) fun _ =>
                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var res, Arg.imm 64#64, ()) } fun r2r =>
                          Expr.call (as := [i64, i64]) (bs := []) "mag_set"
                            (Arg.var r2r.1, Arg.var (scr + 200#64), ()) fun _ =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var ctx, Arg.imm 8#64, ()) } fun p8 =>
                              .store (t := i64) (Arg.var scr) (Arg.var p8.1)
                                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var ctx, Arg.imm 16#64, ()) } fun p16 =>
                                  .store (t := i64) (Arg.var (BitVec.ofNat 64 cap)) (Arg.var p16.1)
                                    (.ret (Arg.imm 1#64, ())))) mF := by
  have _ := hExt1; have _ := hExt1F
  obtain ⟨mv, rv, hrel, hFun⟩ := arbAt_unpack (by framecalc using hmF : (ArbAt stF scr vr ⋆ _) mF)
  refine wp_call_spec hArfGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨stF, mv, _, hwfF, by unfold AcbCtxPtrs at hFun; framecalc using hFun,
    fun m1v mB hm1v hmB => ?_⟩
  dsimp only; wp_unfold
  refine wp_mag_add_inplace hMagAdd (by framecalc using hmB) fun m2v mC hm2v hmC => ?_
  refine wp_mag_sqrt_inplace hMagSqrt (by framecalc using hmC) fun m3v mD hm3v hmD => ?_
  unfold AcbUnFail at hmD
  have hDrs := acbSlot_unpack (by framecalc using hmD : (AcbSlot res ⋆ _) mD)
  have hDr1 := arbSlot_unpack (by framecalc using hDrs : (ArbSlot res ⋆ _) mD)
  have hDr2 := arbSlot_unpack (by framecalc using hDr1 : (ArbSlot (res + 40#64) ⋆ _) mD)
  refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
  refine ⟨stF, _, hwfF, by framecalc using hDr2, fun mE hmE => ?_⟩
  dsimp only; wp_unfold
  refine wp_mag_set_at hMagSet (by framecalc using hmE) fun mG hmG => ?_
  wp_unfold
  refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
  refine ⟨stF, _, hwfF, by framecalc using hmG, fun mH hmH => ?_⟩
  dsimp only; wp_unfold
  have hH64 : res + 40#64 + 24#64 = res + 64#64 := by rw [BitVec.add_assoc]; rfl
  rw [hH64] at hmH
  refine wp_mag_set_at hMagSet (by framecalc using hmH) fun mI hmI => ?_
  wp_unfold
  rw [← hH64] at hmI
  obtain ⟨vout, hvout, hok1, hok2, hctx⟩ := acb_sqrt_fallback_pack (res := res) h216Le hcap
    (by cases vr <;> exact hrel) hr hm1v hm2v hm3v (m := mI) (by framecalc using hmI)
  exact ⟨hok1, hok2, hQ vout _ hvout hctx⟩

private theorem acb_sqrt_real_neg_math {vz : AcbVal} {vs vv : ArbVal}
    (him0 : vz.2.isExactZero = true) (hreN : vz.1.isStrictlyNeg = true)
    (hs : ∀ a : CReal, vz.1.contains a → vs.contains (-a))
    (hv : ∀ a : CReal, vs.contains a → 0 ≤ a → vv.contains (cSqrt a)) :
    ∀ w : CComplex, vz.contains w →
      AcbVal.contains (cComplexSqrt w) (.ball (RatBall.point 0), vv) := by
  intro w hw
  have hw1 := arbVal_neg_of_isStrictlyNeg hreN hw.1
  rw [show w = (w.1, 0) from Prod.ext rfl (arbVal_eq_zero_of_isExactZero him0 hw.2),
    cComplexSqrt_real_neg hw1]
  exact ⟨arbVal_contains_zero_point, hv (-w.1) (hs w.1 hw.1) (by grind)⟩

private theorem acb_sqrt_left_neg_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mode : AcbUnMode} {ctx pool scr res z : BitVec 64} {cap : Nat}
    {st st1 st2 st3 : PoolState} {vz : AcbVal} {vr vs vs2 vv0 : ArbVal}
    {Rz R : Mem 64 → Prop} {mD : Mem 64}
    (hArbNegP : Γ.Has "arb_is_negative" AcbArbDeps.arbIsNegativeFullSpec)
    (hArbNeg : Γ.Has "arb_neg" arbNegInplaceSpec)
    (h216Le : 216 ≤ cap) (hcap : cap < 2 ^ 58)
    (hwf3 : st3.Wf) (hExt03 : st.Extends st3) (hExt2 : st1.Extends st2) (hExt3 : st2.Extends st3)
    (hr : ∀ w : CComplex, vz.contains w → vr.contains (cComplexAbs w))
    (hs : ∀ a b : CReal, vr.contains a → vz.1.contains b → vs.contains (a - b))
    (hs2 : ∀ a : CReal, vs.contains a →
      vs2.contains (a * CReal.ofRat (dyadicVal 1 (BitVec.signExtend 64 (-1 : BitVec 32)).toInt)))
    (hsP : vs2.isStrictlyPos = true)
    (hv0 : ∀ a : CReal, vs2.contains a → 0 ≤ a → vv0.contains (cSqrt a))
    (hrepackZ : ∀ {st' : PoolState} {F : Mem 64 → Prop} {m' : Mem 64},
      (AcbAt st' z vz ⋆ Rz ⋆ F) m' → (AcbUnPre mode st' res z vz ⋆ F) m')
    (hDz2 : (AcbCtxPtrs ctx pool st3 (scr + 216#64) (cap - 216) ⋆
      ArbAt st2 scr vr ⋆ ArbAt st3 (scr + 40#64) vs2 ⋆ ArbSlot (scr + 80#64) ⋆
      ArbAt st3 (scr + 120#64) vv0 ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
      ArbAt st2 z vz.1 ⋆ ArbAt st3 (z + 40#64) vz.2 ⋆ Rz ⋆ R) mD)
    {Jv : Cont []}
    (hJv : ∀ mE, (∃ (stE : PoolState) (vv : ArbVal), stE.Wf ∧ st3.Extends stE ∧
      (∀ w : CComplex, vz.contains w →
        let sW := CReal.ofRat (1 / 2) * (cComplexAbs w - w.1)
        vv.contains (if vz.2.isStrictlyNeg then -cSqrt sW else cSqrt sW)) ∧
      (AcbCtxPtrs ctx pool stE (scr + 216#64) (cap - 216) ⋆
        ArbAt st2 scr vr ⋆ ArbAt st3 (scr + 40#64) vs2 ⋆ ArbSlot (scr + 80#64) ⋆
        ArbAt stE (scr + 120#64) vv ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
        ArbAt st2 z vz.1 ⋆ ArbAt stE (z + 40#64) vz.2 ⋆ Rz ⋆ R) mE) → Jv () mE)
    (hQFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnFail mode st' res z vz ⋆ R) m' →
        Q (0#64, ()) m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var z, Arg.imm 40#64, ()) }
        fun zi =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "arb_is_negative"
            (Arg.var pool, Arg.var zi.1, ()) fun rc =>
            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                    args := (Arg.var rc.1, Arg.imm 0#64, ()) } fun c1 =>
              .jnz (Arg.var c1.1)
                (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_neg"
                  (Arg.var pool, Arg.var (scr + 120#64), Arg.var (scr + 120#64), ()) fun rn =>
                  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var rn.1, Arg.imm 0#64, ()) } fun c2 =>
                    .jnz (Arg.var c2.1)
                      (.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var ctx, Arg.imm 8#64, ()) } fun p8 =>
                        .store (t := i64) (Arg.var scr) (Arg.var p8.1)
                          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var ctx, Arg.imm 16#64, ()) } fun p16 =>
                            .store (t := i64) (Arg.var (BitVec.ofNat 64 cap)) (Arg.var p16.1)
                              (.ret (Arg.imm 0#64, ()))))
                      (.jump Jv ()))
                (.jump Jv ())) mD := by
  let _ := hExt2
  wp_unfold
  refine wp_call_spec hArbNegP ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, vz.2, _, hwf3, by unfold AcbCtxPtrs at hDz2; framecalc using hDz2, ?_⟩
  dsimp only
  fbranch hnegNz hnegZ
  · have hN := bool_true_of_ite64_ne_zero hnegNz
    refine wp_call_spec hArbNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st3, vv0, _, rfl, hwf3, by unfold AcbCtxPtrs at hDz2; framecalc using hDz2,
      fun _ st4 vv mE _ hwf4 hExt4 => ⟨fun h4 ⟨_, hneg⟩ hmE => ?_, fun h0 hmE => ?_⟩⟩
    · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
      wp_unfold
      have hEz2 := sep_mono (P' := ArbAt st4 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt4 h)
        (by framecalc using hmE : (ArbAt st3 (z + 40#64) vz.2 ⋆ _) mE)
      exact hJv mE ⟨st4, vv, hwf4, hExt4, acb_sqrt_v0_neg_math hN hr hs hs2 hsP hv0 hneg,
        by unfold AcbCtxPtrs; framecalc using hEz2⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        obtain ⟨hok1, hok2, hctx⟩ := acb_sqrt_restore_fail2 h216Le hcap
          (PoolState.Extends.trans hExt3 hExt4) hExt4 hrepackZ (m := mE)
          (by unfold AcbCtxPtrs; framecalc using hmE)
        exact ⟨hok1, hok2, hQFail st4 _ hwf4 (PoolState.Extends.trans hExt03 hExt4) hctx⟩
      · exact absurd rfl hbad
  · have hNN := bool_false_of_ite64_eq_zero hnegZ
    wp_unfold
    exact hJv mD ⟨st3, vv0, hwf3, PoolState.Extends.refl st3,
      acb_sqrt_v0_pos_math hNN hr hs hs2 hsP hv0, by framecalc using hDz2⟩

private theorem acb_sqrt_real_pos_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mode : AcbUnMode} {ctx pool scr res z prec : BitVec 64} {cap : Nat}
    {st : PoolState} {vz : AcbVal} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hArbSqrt : Γ.Has "arb_sqrt" AcbArbDeps.arbSqrtFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hwfM : mode.wf res z) (hwf : st.Wf) (h216Le : 216 ≤ cap) (hcap : cap < 2 ^ 58)
    (hcapSub : cap - 216 < 2 ^ 58) (hposSub : 0 < (scr + 216#64).toNat)
    (hfitSub : (scr + 216#64).toNat + (cap - 216) < 2 ^ 64)
    (him0 : vz.2.isExactZero = true) (hreP : vz.1.isStrictlyPos = true)
    (hm6p : (AcbCtxPtrs ctx pool st (scr + 216#64) (cap - 216) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
      ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
      AcbUnPre mode st res z vz ⋆ R) m6)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (∀ w : CComplex, vz.contains w → True → vr.contains (cComplexSqrt w)) →
        (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnPost mode st' res z vz vr ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnFail mode st' res z vz ⋆ R) m' →
          Q (0#64, ()) m')) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_sqrt"
        (Arg.var ctx, Arg.var res, Arg.var z, Arg.var prec, ()) fun ok =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var res, Arg.imm 40#64, ()) } fun ri =>
          Expr.call (as := [i64]) (bs := []) "arb_zero" (Arg.var ri.1, ()) fun _ =>
            .let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var ctx, Arg.imm 8#64, ()) } fun p8 =>
              .store (t := i64) (Arg.var scr) (Arg.var p8.1)
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var ctx, Arg.imm 16#64, ()) } fun p16 =>
                  .store (t := i64) (Arg.var (BitVec.ofNat 64 cap)) (Arg.var p16.1)
                    (.ret (Arg.var ok.1, ())))) m6 := by
  refine wp_call_arbUn_real_mode hArbSqrt hwfM hwf hcapSub hposSub hfitSub
    (by framecalc using hm6p) fun _ st1 vr1 m7 _ hwf1 hExt1 =>
    ⟨fun h1 hvr1 hm7 => ?_, fun h0 hm7 => ?_⟩
  · subst h1; wp_unfold
    refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, _, hwf1, by framecalc using hm7, fun m8 hm8 => ?_⟩
    dsimp only; wp_unfold
    have hp := acbAt_pack (by framecalc using hm8 :
      (ArbAt st1 res vr1 ⋆ ArbAt st1 (res + 40#64) (.ball (RatBall.point 0)) ⋆ _) m8)
    obtain ⟨hok1, hok2, hctx⟩ :=
      acb_restore5_arb_mag h216Le hcap (m := m8) (by framecalc using hp)
    refine ⟨hok1, hok2, (hQ 1#64 st1 (vr1, .ball (RatBall.point 0)) _ (Or.inr rfl) hwf1 hExt1).1 rfl
      (fun w hw _ => ?_) (by unfold AcbUnPost; framecalc using hctx)⟩
    have hw1 := arbVal_pos_of_isStrictlyPos hreP hw.1
    rw [show w = (w.1, 0) from Prod.ext rfl (arbVal_eq_zero_of_isExactZero him0 hw.2),
      cComplexSqrt_real_pos hw1]
    exact ⟨hvr1 w.1 hw.1 hw1.1, arbVal_contains_zero_point⟩
  · subst h0; wp_unfold; unfold AcbUnFail at hm7
    have h7s := acbSlot_unpack (by framecalc using hm7 : (AcbSlot res ⋆ _) m7)
    refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, _, hwf1, by framecalc using h7s, fun m8 hm8 => ?_⟩
    dsimp only; wp_unfold
    have h8s := acbSlot_pack (p := res) (m := m8) (by
      have a := arbAt_to_slot_sep (by framecalc using hm8 : (ArbAt st1 (res + 40#64) _ ⋆ _) m8)
      framecalc using a)
    obtain ⟨hok1, hok2, hctx⟩ :=
      acb_restore5_arb_mag h216Le hcap (m := m8) (by framecalc using h8s)
    exact ⟨hok1, hok2, (hQ 0#64 st1 (.indet, .indet) _ (Or.inl rfl) hwf1 hExt1).2 rfl
      (by unfold AcbUnFail; framecalc using hctx)⟩

private theorem acb_sqrt_real_neg_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mode : AcbUnMode} {ctx pool scr res z prec : BitVec 64} {cap : Nat}
    {st : PoolState} {vz : AcbVal} {Rz R : Mem 64 → Prop} {m6 : Mem 64}
    (hArbNeg : Γ.Has "arb_neg" arbNegDisjSpec)
    (hArbSqrt : Γ.Has "arb_sqrt" (arbUnaryDisjSpec (fun r => 0 ≤ r) cSqrt))
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbSet : Γ.Has "arb_set" arbSetDisjSpec)
    (hwf : st.Wf) (h216Le : 216 ≤ cap) (hcap : cap < 2 ^ 58)
    (hcapSub : cap - 216 < 2 ^ 58) (hposSub : 0 < (scr + 216#64).toNat)
    (hfitSub : (scr + 216#64).toNat + (cap - 216) < 2 ^ 64)
    (him0 : vz.2.isExactZero = true) (hreN : vz.1.isStrictlyNeg = true)
    (hrepackZ : ∀ {st' : PoolState} {F : Mem 64 → Prop} {m' : Mem 64},
      (AcbAt st' z vz ⋆ Rz ⋆ F) m' → (AcbUnPre mode st' res z vz ⋆ F) m')
    (hm6u : (AcbCtxPtrs ctx pool st (scr + 216#64) (cap - 216) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
      ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
      ArbAt st z vz.1 ⋆ ArbAt st (z + 40#64) vz.2 ⋆ Rz ⋆ R) m6)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (∀ w : CComplex, vz.contains w → True → vr.contains (cComplexSqrt w)) →
        (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnPost mode st' res z vz vr ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnFail mode st' res z vz ⋆ R) m' →
          Q (0#64, ()) m')) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun _ => .cons (fun ok =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ctx, Arg.imm 8#64, ()) } fun p8 =>
            .store (t := i64) (Arg.var scr) (Arg.var p8.1)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var ctx, Arg.imm 16#64, ()) } fun p16 =>
                .store (t := i64) (Arg.var (BitVec.ofNat 64 cap)) (Arg.var p16.1)
                  (.ret (Arg.var ok.1, ())))) .nil)
        fun Jo =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_neg"
            (Arg.var pool, Arg.var (scr + 40#64), Arg.var z, ()) fun r1 =>
            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var r1.1, Arg.imm 0#64, ()) } fun c1 =>
              .jnz (Arg.var c1.1) (.jump Jo.1 (Arg.imm 0#64, ()))
                (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_sqrt"
                  (Arg.var ctx, Arg.var (scr + 120#64), Arg.var (scr + 40#64),
                    Arg.var prec, ()) fun r2 =>
                  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var r2.1, Arg.imm 0#64, ()) } fun c2 =>
                    .jnz (Arg.var c2.1) (.jump Jo.1 (Arg.imm 0#64, ()))
                      (Expr.call (as := [i64]) (bs := []) "arb_zero" (Arg.var res, ()) fun _ =>
                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var res, Arg.imm 40#64, ()) } fun ri =>
                          Expr.call (as := [i64, i64]) (bs := []) "arb_set"
                            (Arg.var ri.1, Arg.var (scr + 120#64), ()) fun _ =>
                            .jump Jo.1 (Arg.imm 1#64, ())))) m6 := by
  fjoin_vars (inv := fun ok mF => ∃ (stF : PoolState) (vr : AcbVal),
      (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
      (ok = 1#64 → (∀ w : CComplex, vz.contains w → vr.contains (cComplexSqrt w)) ∧
        (AcbCtxPtrs ctx pool stF (scr + 216#64) (cap - 216) ⋆
          ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
          ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
          AcbUnPost mode stF res z vz vr ⋆ R) mF) ∧
      (ok = 0#64 →
        (AcbCtxPtrs ctx pool stF (scr + 216#64) (cap - 216) ⋆
          ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
          ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
          AcbUnFail mode stF res z vz ⋆ R) mF))
  · rintro ⟨stF, vr, hok, hwfF, hExtF, h1F, h0F⟩; wp_unfold
    rcases hok with rfl | rfl
    · have hm0 := h0F rfl
      obtain ⟨hok1, hok2, hctx⟩ :=
        acb_restore5_arb_mag h216Le hcap (m := mF) (by framecalc using hm0)
      exact ⟨hok1, hok2, (hQ 0#64 stF vr _ (Or.inl rfl) hwfF hExtF).2 rfl (by framecalc using hctx)⟩
    · obtain ⟨hvr, hmOk⟩ := h1F rfl
      obtain ⟨hok1, hok2, hctx⟩ :=
        acb_restore5_arb_mag h216Le hcap (m := mF) (by framecalc using hmOk)
      exact ⟨hok1, hok2, (hQ 1#64 stF vr _ (Or.inr rfl) hwfF hExtF).1 rfl
        (fun w hw _ => hvr w hw) (by framecalc using hctx)⟩
  · refine wp_call_spec hArbNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz.1, _, hwf, by unfold AcbCtxPtrs at hm6u; framecalc using hm6u,
      fun _ st1 vs m7 _ hwf1 hExt1 => ⟨fun h1 ⟨_, hs⟩ hm7 => ?_, fun h0 hm7 => ?_⟩⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      refine wp_call_spec hArbSqrt ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 216#64, cap - 216, st1, vs, _, hwf1, hcapSub, hposSub, hfitSub,
        by unfold AcbCtxPtrs; framecalc using hm7,
        fun _ st2 vv m8 _ hwf2 hExt2 => ⟨fun h2 hv hm8 => ?_, fun h0 hm8 => ?_⟩⟩
      · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt02 := PoolState.Extends.trans hExt1 hExt2
        have h8zp := acb_sqrt_repack_fail hExt2 hExt02 hrepackZ (m := m8) (by framecalc using hm8)
        unfold AcbUnFail at h8zp
        have h8rs := acbSlot_unpack (by framecalc using h8zp : (AcbSlot res ⋆ _) m8)
        refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, _, hwf2, by framecalc using h8rs, fun m9 hm9 => ?_⟩
        dsimp only; wp_unfold
        refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, vv, _, hwf2, by framecalc using hm9, fun m10 hm10 => ?_⟩
        dsimp only; wp_unfold
        have hresP := acbAt_pack (by framecalc using hm10 :
          (ArbAt st2 res (.ball (RatBall.point 0)) ⋆ ArbAt st2 (res + 40#64) vv ⋆ _) m10)
        have s2 := arbAt_to_slot_sep (by framecalc using hresP :
          (ArbAt st2 (scr + 40#64) vs ⋆ _) m10)
        have s4 := arbAt_to_slot_sep (by framecalc using s2 :
          (ArbAt st2 (scr + 120#64) vv ⋆ _) m10)
        exact hJ 1#64 m10 ⟨st2, (.ball (RatBall.point 0), vv), Or.inr rfl, hwf2, hExt02,
          fun _ => ⟨acb_sqrt_real_neg_math him0 hreN hs hv,
            by unfold AcbUnPost; framecalc using s4⟩,
          fun h => absurd h (by decide)⟩
      · subst h0; fbranch _h hbad
        · wp_unfold
          have hExt02 := PoolState.Extends.trans hExt1 hExt2
          have h8zp := acb_sqrt_repack_fail hExt2 hExt02 hrepackZ (m := m8) (by framecalc using hm8)
          have s2 := arbAt_to_slot_sep (by framecalc using h8zp :
            (ArbAt st2 (scr + 40#64) vs ⋆ _) m8)
          exact hJ 0#64 m8 ⟨st2, (.indet, .indet), Or.inl rfl, hwf2, hExt02,
            fun h => absurd h (by decide), fun _ => by framecalc using s2⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        have h7zp := acb_sqrt_repack_fail (PoolState.Extends.refl st1) hExt1 hrepackZ (m := m7)
          (by framecalc using hm7)
        exact hJ 0#64 m7 ⟨st1, (.indet, .indet), Or.inl rfl, hwf1, hExt1,
          fun h => absurd h (by decide), fun _ => by unfold AcbCtxPtrs; framecalc using h7zp⟩
      · exact absurd rfl hbad

theorem acb_sqrt_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndeterminateFullSpec)
    (hAcbZero : Γ.Has "acb_zero" acbZeroFullSpec)
    (hAcbAbs : Γ.Has "acb_abs" acbAbsFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbSet : Γ.Has "arb_set" arbSetDisjSpec)
    (hArbIsZero : Γ.Has "arb_is_zero" arbIsZeroSpec)
    (hArbPos : Γ.Has "arb_is_positive" AcbArbDeps.arbIsPositiveFullSpec)
    (hArbNegP : Γ.Has "arb_is_negative" AcbArbDeps.arbIsNegativeFullSpec)
    (hArbNeg : Γ.Has "arb_neg" arbNegSpec)
    (hArbSqrt : Γ.Has "arb_sqrt" AcbArbDeps.arbSqrtFullSpec)
    (hArbAdd : Γ.Has "arb_add" (arbBinaryDisjSpec (fun _ _ => True) (· + ·)))
    (hArbSub : Γ.Has "arb_sub" (arbBinaryDisjSpec (fun _ _ => True) (· - ·)))
    (hArbMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiSpec)
    (hArbDiv : Γ.Has "arb_div" (arbBinaryDisjSpec (fun _ ry => ry ≠ 0) (· / ·)))
    (hArbRnd : Γ.Has "arb_set_round" (arbUnaryDisjSpec (fun _ => True) id))
    (hArfSgn : Γ.Has "arf_sgn" arfSgnSpec)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec)
    (hArfGetMag : Γ.Has "arf_get_mag" arfGetMagSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hMagSqrt : Γ.Has "mag_sqrt" magSqrtSpec)
    (hMagSet : Γ.Has "mag_set" magSetSpec) :
    ∀ xs m Q X, acbSqrtFullSpec xs m Q X → Func.wp Γ acb_sqrt.body xs m Q X := by
  refine acb_un_spec_of_core fun mode ctx pool scr res z prec cap st vz R m Q X
      hwfM hwf hcap hpos hfit hm hQ => ?_
  dsimp only [Func.wp, acb_sqrt, acb_sqrt_body]
  obtain ⟨Rz, hmz, hrepackZ⟩ := acbUnPre_has_z hwfM (by framecalc using hm :
    (AcbUnPre mode st res z vz ⋆ _) m)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmz, ?_⟩
  dsimp only
  fbranch _hf0 _hfNz
  · have hf := acbUnPre_to_fail (by framecalc using hm : (AcbUnPre mode st res z vz ⋆ _) m)
    unfold AcbUnFail at hf
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      by framecalc using hf, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => acbVal_contains_indet _) (by unfold AcbUnPost; framecalc using hm1)
  wp_unfold
  refine ⟨pool, acbCtxPtrs_load_pool (by framecalc using hm),
    scr, acbCtxPtrs_load_scr (by framecalc using hm),
    BitVec.ofNat 64 cap, acbCtxPtrs_load_cap (by framecalc using hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ (Rz ⋆ R))
    (by unfold AcbCtxPtrs at hmz; framecalc using hmz)
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht0 fun rP ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht1 fun sP ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht2 fun uP ok3 m3 h3T h3F ht3 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht3 fun vP ok4 m4 h4T h4F ht4 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht4 fun dP ok5 m5 h5T h5F ht5 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 16) (by decide) (by decide) (by decide)
    ht5 fun rhi ok6 m6 h6T h6F ht6 => ?_
  refine wp_join0_same (ok6 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap ht6
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m6) (by framecalc using hmF)
    have hp := acbUnPre_to_fail (hrepackZ
      (m' := storeMem (storeMem m6 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap))
      (by framecalc using hctx))
    exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hp)⟩
  intro Jaf hJaf
  fbranch h1z h1nz
  · wp_unfold; exact hJaf
      (by cases ok6; rfl; exact absurd h1z (h1T (h2T (h3T (h4T (h5T (h6T rfl).1).1).1).1).1).2.2)
  fbranch h2z h2nz
  · wp_unfold; exact hJaf
      (by cases ok6; rfl; exact absurd h2z (h2T (h3T (h4T (h5T (h6T rfl).1).1).1).1).2.2)
  fbranch h3z h3nz
  · wp_unfold; exact hJaf
      (by cases ok6; rfl; exact absurd h3z (h3T (h4T (h5T (h6T rfl).1).1).1).2.2)
  fbranch h4z h4nz
  · wp_unfold; exact hJaf (by cases ok6; rfl; exact absurd h4z (h4T (h5T (h6T rfl).1).1).2.2)
  fbranch h5z h5nz
  · wp_unfold; exact hJaf (by cases ok6; rfl; exact absurd h5z (h5T (h6T rfl).1).2.2)
  fbranch h6z h6nz
  · wp_unfold; exact hJaf (by cases ok6; rfl; exact absurd h6z (h6T rfl).2.2)
  obtain ⟨h216Le, h1eq, rfl, rfl, rfl, rfl, rfl, hm6c⟩ :=
    acb_sqrt_alloc6_carve h1T h1F h2T h2F h3T h3F h4T h4F h5T h5F h6T h6F
      h1nz h2nz h3nz h4nz h5nz h6nz ht6
  rcases h1eq.symm with rfl
  obtain ⟨hcapSub, hposSub, hfitSub⟩ := acbCtxPtrs_sub_bounds hcap hpos hfit h216Le
  have hm6u := acbAt_unpack (by framecalc using hm6c : (AcbAt st z vz ⋆ _) m6)
  let FailInv : Mem 64 → Prop := fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
    (AcbCtxPtrs ctx pool stF (scr + 216#64) (cap - 216) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
      ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
      AcbUnFail mode stF res z vz ⋆ R) mF
  -- General complex path (`acb_abs` + right/left half-plane + fallback)
  refine wp_join0_same True ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    refine wp_call_spec hAcbAbs ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr + 216#64, cap - 216, st, vz, _, hwf, hcapSub, hposSub, hfitSub,
      by framecalc using hm6c, fun _ st1 vr mA _ hwf1 hExt1 =>
      ⟨fun h1 hr hmA => ?_, fun h0 hmA => ?_⟩⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st1.Extends stF ∧
          (AcbCtxPtrs ctx pool stF (scr + 216#64) (cap - 216) ⋆
            ArbAt stF scr vr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
            ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
            AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
      · intro _ mF ⟨stF, hwfF, hExt1F, hmF⟩; dsimp only [Blocks.get_here]
        exact acb_sqrt_fallback_wp hArfZero hArfGetMag hMagAdd hMagSqrt hMagSet h216Le hcap
          hwfF hExt1 hExt1F hr hmF fun vout m' hvout hctx =>
            (hQ 1#64 stF vout m' (Or.inr rfl) hwfF (PoolState.Extends.trans hExt1 hExt1F)).1 rfl
              (fun w hw _ => hvout w hw) hctx
      intro Jfb hJfb
      have hAz := acbAt_unpack (by framecalc using hmA : (AcbAt st1 z vz ⋆ _) mA)
      obtain ⟨mvz, rvz, hrelz, hAz1⟩ := arbAt_unpack (by framecalc using hAz : (ArbAt st1 z vz.1 ⋆
        _) mA)
      refine wp_call_spec hArfSgn ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, mvz, _, hwf1, by unfold AcbCtxPtrs at hAz1; framecalc using hAz1, ?_⟩
      dsimp only
      have hAz' : (AcbCtxPtrs ctx pool st1 (scr + 216#64) (cap - 216) ⋆
          ArbAt st1 scr vr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
          ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
          ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ Rz ⋆ R) mA := by
        framecalc using hAz
      fbranch _hsgnGe _hsgnLt
      · -- Right half-plane: `s = (r + z.real) / 2`
        refine wp_call_spec hArbAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 216#64, cap - 216, st1, vr, vz.1, _, hwf1, hcapSub, hposSub, hfitSub,
          by framecalc using hAz', fun _ st2 vs mB _ hwf2 hExt2 =>
          ⟨fun h2 hs hmB => ?_, fun h0 hmB => ?_⟩⟩
        · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt02 := PoolState.Extends.trans hExt1 hExt2
          wp_unfold
          refine wp_call_spec (hArbMul2.of_le Spec.le_or_right) ?_; dsimp only [vals, Arg.val]
          refine ⟨st2, vs, _, rfl, hwf2, by framecalc using hmB, fun vs2 mC hs2 hmC => ?_⟩
          dsimp only
          refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
          refine ⟨st2, vs2, _, hwf2, by unfold AcbCtxPtrs at hmC; framecalc using hmC, ?_⟩
          dsimp only
          fbranch hsPos _hsNPos
          · have hsP := bool_true_of_ite64_ne_zero hsPos
            refine wp_call_spec (hArbSqrt.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, scr + 216#64, cap - 216, st2, vs2, _, hwf2, hcapSub, hposSub, hfitSub,
              by framecalc using hmC, fun _ st3 vu mD _ hwf3 hExt3 =>
              ⟨fun h3 hu hmD => ?_, fun h0 hmD => ?_⟩⟩
            · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
              have hExt03 := PoolState.Extends.trans hExt02 hExt3
              wp_unfold
              refine wp_call_spec (hArbMul2.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
              refine ⟨st3, vu, _, hwf3, by framecalc using hmD, fun vd mE hd hmE => ?_⟩
              dsimp only
              have hEz2 := sep_mono (P' := ArbAt st3 (z + 40#64) vz.2)
                (fun _ h => ArbAt.mono (PoolState.Extends.trans hExt2 hExt3) h)
                (by framecalc using hmE : (ArbAt st1 (z + 40#64) vz.2 ⋆ _) mE)
              refine wp_join0 FailInv ?_ ?_
              · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
                obtain ⟨hok1, hok2, hctx⟩ :=
                  acb_restore5_arb_mag h216Le hcap (m := mF) (by framecalc using hmF)
                exact ⟨hok1, hok2, (hQ 0#64 stF (.indet,
                  .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl (by framecalc using hctx)⟩
              intro JfR hJfR; wp_unfold
              refine wp_call_spec hArbDiv ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, scr + 216#64, cap - 216, st3, vz.2, vd, _, hwf3, hcapSub, hposSub,
                hfitSub, by framecalc using hEz2, fun _ st4 vv mF _ hwf4 hExt4 =>
                ⟨fun h4 hv hmF => ?_, fun h0 hmF => ?_⟩⟩
              · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
                have hFzp := acb_sqrt_repack_fail (PoolState.Extends.trans hExt3 hExt4)
                  (PoolState.Extends.refl st4) hrepackZ (m := mF) (by framecalc using hmF)
                unfold AcbUnFail at hFzp
                have hFrs := acbSlot_unpack (by framecalc using hFzp : (AcbSlot res ⋆ _) mF)
                have hFu := sep_mono (P' := ArbAt st4 (scr + 80#64) vu) (fun _ h =>
                  ArbAt.mono hExt4 h)
                  (by framecalc using hFrs : (ArbAt st3 (scr + 80#64) vu ⋆ _) mF)
                have s1 := arbAt_to_slot_sep (by framecalc using hFu : (ArbAt st2 scr vr ⋆ _) mF)
                have s2 := arbAt_to_slot_sep (by framecalc using s1 : (ArbAt st3 (scr + 40#64) vs2 ⋆
                  _) mF)
                have s5 := arbAt_to_slot_sep (by framecalc using s2 : (ArbAt st4 (scr + 160#64) vd ⋆
                  _) mF)
                exact acb_sqrt_round_tail_wp hArbRnd h216Le hcap hcapSub hposSub hfitSub hwf4
                  (PoolState.Extends.trans hExt03 hExt4)
                  (fun vr1 vr2 hvr1 hvr2 => acb_sqrt_right_math hr (fun a b ha hb =>
                    hs a b ha hb trivial)
                    hs2 hsP hu hd hv hvr1 hvr2)
                  (by framecalc using s5) hJfR
                  (fun st' vr' m' hwf' hExt' hc hm' =>
                    (hQ 1#64 st' vr' m' (Or.inr rfl) hwf' hExt').1 rfl (fun w hw _ => hc w hw) hm')
              · subst h0; fbranch _h hbad
                · wp_unfold
                  have hFzp := acb_sqrt_repack_fail (PoolState.Extends.trans hExt3 hExt4)
                    (PoolState.Extends.refl st4) hrepackZ (m := mF) (by framecalc using hmF)
                  have s1 := arbAt_to_slot_sep (by framecalc using hFzp : (ArbAt st2 scr vr ⋆ _) mF)
                  have s2 := arbAt_to_slot_sep (by framecalc using s1 :
                    (ArbAt st3 (scr + 40#64) vs2 ⋆ _) mF)
                  have s3 := arbAt_to_slot_sep (by framecalc using s2 :
                    (ArbAt st3 (scr + 80#64) vu ⋆ _) mF)
                  have s5 := arbAt_to_slot_sep (by framecalc using s3 :
                    (ArbAt st4 (scr + 160#64) vd ⋆ _) mF)
                  exact hJfR mF ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4,
                    by framecalc using s5⟩
                · exact absurd rfl hbad
            · subst h0; fbranch _h hbad
              · wp_unfold
                obtain ⟨hok1, hok2, hctx⟩ := acb_sqrt_restore_fail2 h216Le hcap hExt3
                  (PoolState.Extends.trans hExt2 hExt3) hrepackZ (m := mD) (by framecalc using hmD)
                exact ⟨hok1, hok2, (hQ 0#64 st3 (.indet, .indet) _ (Or.inl rfl) hwf3
                  (PoolState.Extends.trans hExt02 hExt3)).2 rfl hctx⟩
              · exact absurd rfl hbad
          · wp_unfold
            have hCzp := acb_sqrt_repack_fail (PoolState.Extends.refl st2) hExt2 hrepackZ (m := mC)
              (by framecalc using hmC)
            have s2 := arbAt_to_slot_sep (by framecalc using hCzp : (ArbAt st2 (scr + 40#64) vs2 ⋆
              _) mC)
            exact hJfb mC ⟨st2, hwf2, hExt2, by framecalc using s2⟩
        · subst h0; fbranch _h hbad
          · wp_unfold
            obtain ⟨hok1, hok2, hctx⟩ := acb_sqrt_restore_fail1 h216Le hcap
              (PoolState.Extends.refl st2) hExt2 hrepackZ (m := mB) (by framecalc using hmB)
            exact ⟨hok1, hok2, (hQ 0#64 st2 (.indet, .indet) _ (Or.inl rfl) hwf2
              (PoolState.Extends.trans hExt1 hExt2)).2 rfl hctx⟩
          · exact absurd rfl hbad
      · -- Left half-plane (`arf_sgn < 0`): `else if (arb_is_positive(im) || arb_is_negative(im))`
        refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st1.Extends stF ∧
            (AcbCtxPtrs ctx pool stF (scr + 216#64) (cap - 216) ⋆
              ArbAt stF scr vr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
              ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ MagSlot (scr + 200#64) ⋆
              AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
        · intro _ mF hfb; dsimp only [Blocks.get_here]; wp_unfold; exact hJfb mF hfb
        intro JelF hJelF
        refine wp_join0_same (vz.2.isStrictlyPos = true ∨ vz.2.isStrictlyNeg = true) ?_ ?_
        · intro _ hImSign; dsimp only [Blocks.get_here]
          refine wp_call_spec hArbSub ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, scr + 216#64, cap - 216, st1, vr, vz.1, _, hwf1, hcapSub, hposSub, hfitSub,
            by framecalc using hAz', fun _ st2 vs mB _ hwf2 hExt2 =>
            ⟨fun h2 hs hmB => ?_, fun h0 hmB => ?_⟩⟩
          · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt02 := PoolState.Extends.trans hExt1 hExt2
            wp_unfold
            refine wp_call_spec (hArbMul2.of_le Spec.le_or_right) ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, vs, _, rfl, hwf2, by framecalc using hmB, fun vs2 mC hs2 hmC => ?_⟩
            dsimp only
            refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, vs2, _, hwf2, by unfold AcbCtxPtrs at hmC; framecalc using hmC, ?_⟩
            dsimp only
            fbranch hsPos _hsNPos
            · have hsP := bool_true_of_ite64_ne_zero hsPos
              refine wp_call_spec (hArbSqrt.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, scr + 216#64, cap - 216, st2, vs2, _, hwf2, hcapSub, hposSub, hfitSub,
                by framecalc using hmC, fun _ st3 vv0 mD _ hwf3 hExt3 =>
                ⟨fun h3 hv0 hmD => ?_, fun h0 hmD => ?_⟩⟩
              · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
                have hExt03 := PoolState.Extends.trans hExt02 hExt3
                have hDz2 := sep_mono (P' := ArbAt st3 (z + 40#64) vz.2)
                  (fun _ h => ArbAt.mono (PoolState.Extends.trans hExt2 hExt3) h)
                  (by framecalc using hmD : (ArbAt st1 (z + 40#64) vz.2 ⋆ _) mD)
                refine wp_join0 (fun mE => ∃ (stE : PoolState) (vv : ArbVal),
                    stE.Wf ∧ st3.Extends stE ∧
                    (∀ w : CComplex, vz.contains w →
                      let sW := CReal.ofRat (1 / 2) * (cComplexAbs w - w.1)
                      vv.contains (if vz.2.isStrictlyNeg then -cSqrt sW else cSqrt sW)) ∧
                    (AcbCtxPtrs ctx pool stE (scr + 216#64) (cap - 216) ⋆
                      ArbAt st2 scr vr ⋆ ArbAt st3 (scr + 40#64) vs2 ⋆ ArbSlot (scr + 80#64) ⋆
                      ArbAt stE (scr + 120#64) vv ⋆ ArbSlot (scr + 160#64) ⋆
                        MagSlot (scr + 200#64) ⋆
                      ArbAt st2 z vz.1 ⋆ ArbAt stE (z + 40#64) vz.2 ⋆ Rz ⋆ R) mE) ?_ ?_
                · intro _ mE ⟨stE, vv, hwfE, hExt3E, hvv, hmE⟩; dsimp only [Blocks.get_here]
                  have hExt0E := PoolState.Extends.trans hExt03 hExt3E
                  wp_unfold
                  refine wp_call_spec (hArbMul2.of_le Spec.le_or_left) ?_; dsimp only [vals,
                    Arg.val]
                  refine ⟨stE, vv, _, hwfE, by framecalc using hmE, fun vd mF hd hmF => ?_⟩
                  dsimp only
                  refine wp_join0 FailInv ?_ ?_
                  · intro _ mX ⟨stX, hwfX, hExtX, hmX⟩; dsimp only [Blocks.get_here]; wp_unfold
                    obtain ⟨hok1, hok2, hctx⟩ :=
                      acb_restore5_arb_mag h216Le hcap (m := mX) (by framecalc using hmX)
                    exact ⟨hok1, hok2, (hQ 0#64 stX (.indet,
                      .indet) _ (Or.inl rfl) hwfX hExtX).2 rfl (by framecalc using hctx)⟩
                  intro JfL hJfL; wp_unfold
                  refine wp_call_spec hArbDiv ?_; dsimp only [vals, Arg.val]
                  refine ⟨pool, scr + 216#64, cap - 216, stE, vz.2, vd, _, hwfE, hcapSub, hposSub,
                    hfitSub, by framecalc using hmF, fun _ st5 vu mG _ hwf5 hExt5 =>
                    ⟨fun h5 hu hmG => ?_, fun h0 hmG => ?_⟩⟩
                  · subst h5; fbranch hbad _h; · exact absurd hbad (by decide)
                    have hGzp := acb_sqrt_repack_fail
                      (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt3E hExt5))
                      (PoolState.Extends.refl st5) hrepackZ (m := mG) (by framecalc using hmG)
                    unfold AcbUnFail at hGzp
                    have hGrs := acbSlot_unpack (by framecalc using hGzp : (AcbSlot res ⋆ _) mG)
                    have hGv := sep_mono (P' := ArbAt st5 (scr + 120#64) vv) (fun _ h =>
                      ArbAt.mono hExt5 h)
                      (by framecalc using hGrs : (ArbAt stE (scr + 120#64) vv ⋆ _) mG)
                    have s1 := arbAt_to_slot_sep (by framecalc using hGv : (ArbAt st2 scr vr ⋆
                      _) mG)
                    have s2 := arbAt_to_slot_sep (by framecalc using s1 :
                      (ArbAt st3 (scr + 40#64) vs2 ⋆ _) mG)
                    have s5 := arbAt_to_slot_sep (by framecalc using s2 :
                      (ArbAt st5 (scr + 160#64) vd ⋆ _) mG)
                    exact acb_sqrt_round_tail_wp hArbRnd h216Le hcap hcapSub hposSub hfitSub hwf5
                      (PoolState.Extends.trans hExt0E hExt5)
                      (fun vr1 vr2 hvr1 hvr2 => acb_sqrt_left_math hImSign hr
                        (fun a b ha hb => hs a b ha hb trivial) hs2 hsP hvv hd hu hvr1 hvr2)
                      (by framecalc using s5) hJfL
                      (fun st' vr' m' hwf' hExt' hc hm' =>
                        (hQ 1#64 st' vr' m' (Or.inr rfl) hwf' hExt').1 rfl (fun w hw _ =>
                          hc w hw) hm')
                  · subst h0; fbranch _h hbad
                    · wp_unfold
                      have hGzp := acb_sqrt_repack_fail
                        (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt3E hExt5))
                        (PoolState.Extends.refl st5) hrepackZ (m := mG) (by framecalc using hmG)
                      have s1 := arbAt_to_slot_sep (by framecalc using hGzp : (ArbAt st2 scr vr ⋆
                        _) mG)
                      have s2 := arbAt_to_slot_sep (by framecalc using s1 :
                        (ArbAt st3 (scr + 40#64) vs2 ⋆ _) mG)
                      have s4 := arbAt_to_slot_sep (by framecalc using s2 :
                        (ArbAt stE (scr + 120#64) vv ⋆ _) mG)
                      have s5 := arbAt_to_slot_sep (by framecalc using s4 :
                        (ArbAt st5 (scr + 160#64) vd ⋆ _) mG)
                      exact hJfL mG ⟨st5, hwf5, PoolState.Extends.trans hExt0E hExt5,
                        by framecalc using s5⟩
                    · exact absurd rfl hbad
                intro Jv hJv
                exact acb_sqrt_left_neg_wp hArbNegP (hArbNeg.of_le Spec.le_or_right) h216Le hcap
                  hwf3 hExt03 hExt2 hExt3 hr (fun a b ha hb => hs a b ha hb trivial) hs2 hsP hv0
                  hrepackZ (by framecalc using hDz2) hJv
                  (fun st' m' hwf' hExt' hctx =>
                    (hQ 0#64 st' (.indet, .indet) m' (Or.inl rfl) hwf' hExt').2 rfl hctx)
              · subst h0; fbranch _h hbad
                · wp_unfold
                  obtain ⟨hok1, hok2, hctx⟩ := acb_sqrt_restore_fail2 h216Le hcap hExt3
                    (PoolState.Extends.trans hExt2 hExt3) hrepackZ (m := mD)
                    (by framecalc using hmD)
                  exact ⟨hok1, hok2, (hQ 0#64 st3 (.indet, .indet) _ (Or.inl rfl) hwf3
                    (PoolState.Extends.trans hExt02 hExt3)).2 rfl hctx⟩
                · exact absurd rfl hbad
            · wp_unfold
              have hCzp := acb_sqrt_repack_fail (PoolState.Extends.refl st2) hExt2 hrepackZ
                (m := mC) (by framecalc using hmC)
              have s2 := arbAt_to_slot_sep (by framecalc using hCzp : (ArbAt st2 (scr + 40#64) vs2 ⋆
                _) mC)
              exact hJelF mC ⟨st2, hwf2, hExt2, by framecalc using s2⟩
          · subst h0; fbranch _h hbad
            · wp_unfold
              obtain ⟨hok1, hok2, hctx⟩ := acb_sqrt_restore_fail1 h216Le hcap
                (PoolState.Extends.refl st2) hExt2 hrepackZ (m := mB) (by framecalc using hmB)
              exact ⟨hok1, hok2, (hQ 0#64 st2 (.indet, .indet) _ (Or.inl rfl) hwf2
                (PoolState.Extends.trans hExt1 hExt2)).2 rfl hctx⟩
            · exact absurd rfl hbad
        intro Jel hJel; wp_unfold
        refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, vz.2, _, hwf1, by unfold AcbCtxPtrs at hAz'; framecalc using hAz', ?_⟩
        dsimp only
        fbranch himPos _himNPos
        · have hP := bool_true_of_ite64_ne_zero himPos
          wp_unfold; exact hJel (Or.inl hP)
        wp_unfold
        refine wp_call_spec hArbNegP ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, vz.2, _, hwf1, by unfold AcbCtxPtrs at hAz'; framecalc using hAz', ?_⟩
        dsimp only
        fbranch himNeg _himNNeg
        · have hN := bool_true_of_ite64_ne_zero himNeg
          wp_unfold; exact hJel (Or.inr hN)
        · wp_unfold
          have hAzp := acbUnPre_to_fail (hrepackZ (m' := mA) (by framecalc using hmA))
          exact hJelF mA ⟨st1, hwf1, PoolState.Extends.refl st1, by framecalc using hAzp⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hAp := acbUnPre_to_fail (hrepackZ (m' := mA) (by framecalc using hmA))
        obtain ⟨hok1, hok2, hctx⟩ :=
          acb_restore5_arb_mag h216Le hcap (m := mA) (by framecalc using hAp)
        exact ⟨hok1, hok2, (hQ 0#64 st1 (.indet, .indet) _ (Or.inl rfl) hwf1 hExt1).2 rfl
          (by framecalc using hctx)⟩
      · exact absurd rfl hbad
  -- Real-axis fast paths (`if (arb_is_zero(&z->imag) != 0)`)
  intro Jgen hJgen; wp_unfold
  refine wp_call_spec hArbIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz.2, _, hwf, by framecalc using hm6u, ?_⟩
  dsimp only
  fbranch himZ _himNZ
  · have him0 := bool_true_of_ite64_ne_zero himZ
    refine wp_call_spec hArbIsZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz.1, _, hwf, by framecalc using hm6u, ?_⟩
    dsimp only
    fbranch hreZ _hreNZ
    · have hre0 := bool_true_of_ite64_ne_zero hreZ
      have h6f := acbUnPre_to_fail (hrepackZ (m' := m6) (by framecalc using hm6c))
      unfold AcbUnFail at h6f
      refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st, _, hwf, by framecalc using h6f, fun m7 hm7 => ?_⟩
      dsimp only; wp_unfold
      obtain ⟨hok1, hok2, hctx⟩ :=
        acb_restore5_arb_mag h216Le hcap (m := m7) (by framecalc using hm7)
      refine ⟨hok1, hok2, (hQ 1#64 st (.ball (RatBall.point 0), .ball (RatBall.point 0)) _
        (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl (fun w hw _ => ?_)
        (by unfold AcbUnPost; framecalc using hctx)⟩
      rw [show w = (0, 0) from Prod.ext (arbVal_eq_zero_of_isExactZero hre0 hw.1)
        (arbVal_eq_zero_of_isExactZero him0 hw.2), cComplexSqrt_zero]
      exact acbVal_contains_zero_point
    refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz.1, _, hwf, by unfold AcbCtxPtrs at hm6u; framecalc using hm6u, ?_⟩
    dsimp only
    fbranch hrePos _hreNPos
    · have hreP := bool_true_of_ite64_ne_zero hrePos
      exact acb_sqrt_real_pos_wp hArbSqrt hArbZero hwfM hwf h216Le hcap hcapSub hposSub hfitSub
        him0 hreP (by have p := hrepackZ (m' := m6) (by framecalc using hm6c); framecalc using p) hQ
    refine wp_call_spec hArbNegP ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz.1, _, hwf, by unfold AcbCtxPtrs at hm6u; framecalc using hm6u, ?_⟩
    dsimp only
    fbranch hreNeg _hreNNeg
    · have hreN := bool_true_of_ite64_ne_zero hreNeg
      exact acb_sqrt_real_neg_wp (hArbNeg.of_le Spec.le_or_left) (hArbSqrt.of_le Spec.le_or_left)
        hArbZero hArbSet hwf h216Le hcap hcapSub hposSub hfitSub him0 hreN hrepackZ
        (by framecalc using hm6u) hQ
    · wp_unfold; exact hJgen trivial
  · wp_unfold; exact hJgen trivial

end

end LeanQbe.T.Examples.Flint.Proofs
