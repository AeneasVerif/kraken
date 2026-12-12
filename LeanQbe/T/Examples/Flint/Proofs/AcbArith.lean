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
# FrameCalc WP Soundness Proofs for FLINT / Arb `acb` Arithmetic (`17`–`23`) (`AcbArith.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `17`–`23` of `Flint/Src/Acb.lean`, covering all `Spec.or` aliasing modes:
* `acb_add`, `acb_sub`, `acb_mul`, `acb_mul_arb`, `acb_inv`, `acb_div`, `acb_pow_ui`.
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

/-! ## 1. `acb_add_wp` & `acb_sub_wp` (Fns 17–18, All 5 Aliasing Modes) -/

theorem acb_add_wp (Γ : Env)
    (hArbAdd : Γ.Has "arb_add" AcbArbDeps.arbAddFullSpec) :
    ∀ xs m Q X, acbAddFullSpec xs m Q X → Func.wp Γ acb_add.body xs m Q X := by
  refine acb_bin_spec_of_core fun mode ctx pool scr res x y prec cap st vx vy R m Q X
      hwfM hwf hcap hpos hfit hm hQ => ?_
  dsimp only [Func.wp, acb_add, acb_add_body]
  have hmu := acbBinPre_unpack_arb (by framecalc using hm : (AcbBinPre mode st res x y vx vy ⋆ _) m)
  refine wp_call_arbBin_mode (mode := mode) (vx := vx.1) (vy := vy.1) hArbAdd hwf hcap hpos hfit
    (by cases mode <;> dsimp only [AcbBinMode.wf] at hwfM ⊢ <;> first
      | trivial | exact hwfM | exact ⟨hwfM.1, congrArg Prod.fst hwfM.2⟩
      | exact ⟨hwfM.1, hwfM.2.1, congrArg Prod.fst hwfM.2.2⟩)
    (by framecalc using hmu) fun rc1 st1 vr1 m1 _ hwf1' hExt1 => ⟨fun h1 hvr1 hm1 => ?_,
      fun h0 hm1 => ?_⟩
  · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
    have hm1m := arbBinPre_mono hExt1
      (by framecalc using hm1 : (ArbBinPre mode st (res + 40#64) (x + 40#64) (y + 40#64) vx.2 vy.2 ⋆
        _) m1)
    wp_unfold
    refine wp_call_arbBin_mode (mode := mode) (vx := vx.2) (vy := vy.2) hArbAdd hwf1' hcap hpos hfit
      (by cases mode <;> dsimp only [AcbBinMode.wf] at hwfM ⊢ <;> first
        | trivial | exact congrArg (· + 40#64) hwfM
        | exact ⟨congrArg (· + 40#64) hwfM.1, congrArg Prod.snd hwfM.2⟩
        | exact ⟨congrArg (· + 40#64) hwfM.1, congrArg (· + 40#64) hwfM.2.1,
            congrArg Prod.snd hwfM.2.2⟩)
      (by framecalc using hm1m) fun rc2 st2 vr2 m2 _ hwf2' hExt2 => ⟨fun h2 hvr2 hm2 => ?_,
        fun h0 hm2 => ?_⟩
    · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
      wp_unfold
      have hm2m := arbBinPost_mono hExt2
        (by framecalc using hm2 : (ArbBinPost mode st1 res x y vx.1 vy.1 vr1 ⋆ _) m2)
      have hp := acbBinPost_pack_arb (m := m2) (by framecalc using hm2m)
      exact (hQ 1#64 st2 (vr1, vr2) m2 (Or.inr rfl) hwf2' (PoolState.Extends.trans hExt1 hExt2)).1
        rfl (fun u v hu hv _ => ⟨hvr1 u.1 v.1 hu.1 hv.1 trivial, hvr2 u.2 v.2 hu.2 hv.2 trivial⟩)
        (by framecalc using hp)
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hm2m := arbBinPost_to_fail (arbBinPost_mono hExt2
          (by framecalc using hm2 : (ArbBinPost mode st1 res x y vx.1 vy.1 vr1 ⋆ _) m2))
        have hp := acbBinFail_pack_arb (m := m2) (by framecalc using hm2m)
        exact (hQ 0#64 st2 (.indet, .indet) m2 (Or.inl rfl) hwf2'
          (PoolState.Extends.trans hExt1 hExt2)).2 rfl (by framecalc using hp)
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      have hm1m := arbBinPre_to_fail (arbBinPre_mono hExt1
        (by framecalc using hm1 :
          (ArbBinPre mode st (res + 40#64) (x + 40#64) (y + 40#64) vx.2 vy.2 ⋆ _) m1))
      have hp := acbBinFail_pack_arb (m := m1) (by framecalc using hm1m)
      exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1' hExt1).2 rfl
        (by framecalc using hp)
    · exact absurd rfl hbad

theorem acb_sub_wp (Γ : Env)
    (hArbSub : Γ.Has "arb_sub" AcbArbDeps.arbSubFullSpec) :
    ∀ xs m Q X, acbSubFullSpec xs m Q X → Func.wp Γ acb_sub.body xs m Q X := by
  refine acb_bin_spec_of_core fun mode ctx pool scr res x y prec cap st vx vy R m Q X
      hwfM hwf hcap hpos hfit hm hQ => ?_
  dsimp only [Func.wp, acb_sub, acb_sub_body]
  have hmu := acbBinPre_unpack_arb (by framecalc using hm : (AcbBinPre mode st res x y vx vy ⋆ _) m)
  refine wp_call_arbBin_mode (mode := mode) (vx := vx.1) (vy := vy.1) hArbSub hwf hcap hpos hfit
    (by cases mode <;> dsimp only [AcbBinMode.wf] at hwfM ⊢ <;> first
      | trivial | exact hwfM | exact ⟨hwfM.1, congrArg Prod.fst hwfM.2⟩
      | exact ⟨hwfM.1, hwfM.2.1, congrArg Prod.fst hwfM.2.2⟩)
    (by framecalc using hmu) fun rc1 st1 vr1 m1 _ hwf1' hExt1 => ⟨fun h1 hvr1 hm1 => ?_,
      fun h0 hm1 => ?_⟩
  · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
    have hm1m := arbBinPre_mono hExt1
      (by framecalc using hm1 : (ArbBinPre mode st (res + 40#64) (x + 40#64) (y + 40#64) vx.2 vy.2 ⋆
        _) m1)
    wp_unfold
    refine wp_call_arbBin_mode (mode := mode) (vx := vx.2) (vy := vy.2) hArbSub hwf1' hcap hpos hfit
      (by cases mode <;> dsimp only [AcbBinMode.wf] at hwfM ⊢ <;> first
        | trivial | exact congrArg (· + 40#64) hwfM
        | exact ⟨congrArg (· + 40#64) hwfM.1, congrArg Prod.snd hwfM.2⟩
        | exact ⟨congrArg (· + 40#64) hwfM.1, congrArg (· + 40#64) hwfM.2.1,
            congrArg Prod.snd hwfM.2.2⟩)
      (by framecalc using hm1m) fun rc2 st2 vr2 m2 _ hwf2' hExt2 => ⟨fun h2 hvr2 hm2 => ?_,
        fun h0 hm2 => ?_⟩
    · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
      wp_unfold
      have hm2m := arbBinPost_mono hExt2
        (by framecalc using hm2 : (ArbBinPost mode st1 res x y vx.1 vy.1 vr1 ⋆ _) m2)
      have hp := acbBinPost_pack_arb (m := m2) (by framecalc using hm2m)
      exact (hQ 1#64 st2 (vr1, vr2) m2 (Or.inr rfl) hwf2' (PoolState.Extends.trans hExt1 hExt2)).1
        rfl (fun u v hu hv _ => ⟨hvr1 u.1 v.1 hu.1 hv.1 trivial, hvr2 u.2 v.2 hu.2 hv.2 trivial⟩)
        (by framecalc using hp)
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hm2m := arbBinPost_to_fail (arbBinPost_mono hExt2
          (by framecalc using hm2 : (ArbBinPost mode st1 res x y vx.1 vy.1 vr1 ⋆ _) m2))
        have hp := acbBinFail_pack_arb (m := m2) (by framecalc using hm2m)
        exact (hQ 0#64 st2 (.indet, .indet) m2 (Or.inl rfl) hwf2'
          (PoolState.Extends.trans hExt1 hExt2)).2 rfl (by framecalc using hp)
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      have hm1m := arbBinPre_to_fail (arbBinPre_mono hExt1
        (by framecalc using hm1 :
          (ArbBinPre mode st (res + 40#64) (x + 40#64) (y + 40#64) vx.2 vy.2 ⋆ _) m1))
      have hp := acbBinFail_pack_arb (m := m1) (by framecalc using hm1m)
      exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1' hExt1).2 rfl
        (by framecalc using hp)
    · exact absurd rfl hbad

/-! ## 3. `acb_mul_wp` & `acb_mul_arb_wp` (Fns 19–20) -/

theorem acb_mul_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndeterminateFullSpec)
    (hArbSet : Γ.Has "arb_set" arbSetDisjSpec)
    (hArbMul : Γ.Has "arb_mul" AcbArbDeps.arbMulFullSpec)
    (hArbAdd : Γ.Has "arb_add" (arbBinaryDisjSpec (fun _ _ => True) (· + ·)))
    (hArbSub : Γ.Has "arb_sub" (arbBinaryDisjSpec (fun _ _ => True) (· - ·))) :
    ∀ xs m Q X, acbMulFullSpec xs m Q X → Func.wp Γ acb_mul.body xs m Q X := by
  refine acb_bin_spec_of_core fun mode ctx pool scr res x y prec cap st vx vy R m Q X
      hwfM hwf hcap hpos hfit hm hQ => ?_
  dsimp only [Func.wp, acb_mul, acb_mul_body]
  refine wp_join0_same True ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    have hf := acbBinPre_to_fail (by framecalc using hm : (AcbBinPre mode st res x y vx vy ⋆ _) m)
    unfold AcbBinFail at hf
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbBinRest mode st x y vx vy ⋆ R, hwf,
      by framecalc using hf, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun u v _ _ _ => acbVal_contains_indet _) (by unfold AcbBinPost; framecalc using hm1)
  intro Jind hJind
  obtain ⟨Rx, hmx, _, _⟩ := acbBinPre_extract_x hwfM (by framecalc using hm :
    (AcbBinPre mode st res x y vx vy ⋆ _) m)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, Rx st ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmx, ?_⟩
  dsimp only
  fbranch _hx0 _hxNz; · wp_unfold; exact hJind trivial
  obtain ⟨Ry, hmy, _, _⟩ := acbBinPre_extract_y hwfM (by framecalc using hm :
    (AcbBinPre mode st res x y vx vy ⋆ _) m)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, Ry st ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmy, ?_⟩
  dsimp only
  fbranch _hy0 _hyNz; · wp_unfold; exact hJind trivial
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (by framecalc using hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (by framecalc using hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ (AcbBinPre mode st res x y vx vy ⋆ R))
    (by unfold AcbCtxPtrs at hm; framecalc using hm)
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht0 fun t1 ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht1 fun t2 ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht2 fun rr ok3 m3 h3T h3F ht3 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht3 fun ri ok4 m4 h4T h4F ht4 => ?_
  refine wp_join0_same (ok4 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap ht4
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m4) (by framecalc using hmF)
    have hf := acbBinPre_to_fail (by framecalc using hctx :
      (AcbBinPre mode st res x y vx vy ⋆ _)
        (storeMem (storeMem m4 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap)))
    exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hf)⟩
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
  have hok4T : ok4 = true := by
    cases h : ok4
    · exfalso
      rcases h4F h with h3 | h0; rotate_left; exact h4nz h0
      rcases h3F h3 with h2 | h0; rotate_left; exact h3nz h0
      rcases h2F h2 with h1 | h0; rotate_left; exact h2nz h0
      rcases h1F h1 with h0 | h0; cases h0; exact h1nz h0
    · rfl
  obtain ⟨hok3T, rfl, _⟩ := h4T hok4T; obtain ⟨hok2T, rfl, _⟩ := h3T hok3T
  obtain ⟨hok1T, rfl, _⟩ := h2T hok2T; obtain ⟨_, h1eq, _⟩ := h1T hok1T
  obtain ⟨u4, h160Le, hu4Eq, hm4⟩ := ht4; have hu4 : u4 = 160 := hu4Eq hok4T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1eq
  subst hu4; rcases h1eq.symm with rfl
  obtain ⟨hcapSub, hposSub, hfitSub⟩ := acbCtxPtrs_sub_bounds hcap hpos hfit h160Le
  have hm4c : (AcbCtxPtrs ctx pool st (scr + 160#64) (cap - 160) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆ ArbSlot (scr + 120#64) ⋆
      AcbBinPre mode st res x y vx vy ⋆ R) m4 := by
    have hc := acb_carve4_arb (by framecalc using hm4 : (region scr 160 ⋆ _) m4)
    unfold AcbCtxPtrs; framecalc using hc
  wp_unfold
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (AcbCtxPtrs ctx pool stF (scr + 160#64) (cap - 160) ⋆
        ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆ ArbSlot (scr + 120#64) ⋆
        AcbBinFail mode stF res x y vx vy ⋆ R) mF) ?_ ?_
  · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hok1, hok2, hctx⟩ := acb_restore4_arb h160Le hcap (m := mF) (by framecalc using hmF)
    exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
      (by framecalc using hctx)⟩
  intro Jcf hJcf
  refine wp_call_arbMul_from_acbBin false false hArbMul hwf hcapSub hposSub hfitSub hwfM
    (by framecalc using hm4c) fun _ st1 vt1 mA _ hwf1 hExt1 => ⟨fun h1 ht1 hmA => ?_, fun h0 hmA =>
      ?_⟩
  · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
    wp_unfold
    refine wp_call_arbMul_from_acbBin true true hArbMul hwf1 hcapSub hposSub hfitSub hwfM
      (by framecalc using hmA) fun _ st2 vt2 mB _ hwf2 hExt2 => ⟨fun h2 ht2 hmB => ?_, fun h0 hmB =>
        ?_⟩
    · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
      have hExt02 := PoolState.Extends.trans hExt1 hExt2
      have hmBt1 := sep_mono (P' := ArbAt st2 scr vt1) (fun _ h => ArbAt.mono hExt2 h)
        (by framecalc using hmB : (ArbAt st1 scr vt1 ⋆ _) mB)
      refine wp_call_spec hArbSub ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 160#64, cap - 160, st2, vt1, vt2,
        ArbSlot (scr + 120#64) ⋆ AcbBinPre mode st2 res x y vx vy ⋆ R,
        hwf2, hcapSub, hposSub, hfitSub, by framecalc using hmBt1,
        fun _ st3 vrr mC _ hwf3 hExt3 => ⟨fun h3 hrr hmC => ?_, fun h0 hmC => ?_⟩⟩
      · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt03 := PoolState.Extends.trans hExt02 hExt3
        have hmC1 := arbAt_to_slot_sep (by framecalc using hmC : (ArbAt st3 scr vt1 ⋆ _) mC)
        have hmC2 := arbAt_to_slot_sep (by framecalc using hmC1 : (ArbAt st3 (scr + 40#64) vt2 ⋆
          _) mC)
        have hmC3 := acbBinPre_mono hExt3 (by framecalc using hmC2 :
          (AcbBinPre mode st2 res x y vx vy ⋆ _) mC)
        wp_unfold
        refine wp_call_arbMul_from_acbBin false true hArbMul hwf3 hcapSub hposSub hfitSub hwfM
          (by framecalc using hmC3) fun _ st4 vt3 mD _ hwf4 hExt4 => ⟨fun h4 ht3 hmD => ?_,
            fun h0 hmD => ?_⟩
        · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt04 := PoolState.Extends.trans hExt03 hExt4
          wp_unfold
          refine wp_call_arbMul_from_acbBin true false hArbMul hwf4 hcapSub hposSub hfitSub hwfM
            (by framecalc using hmD) fun _ st5 vt4 mE _ hwf5 hExt5 => ⟨fun h5 ht4' hmE => ?_,
              fun h0 hmE => ?_⟩
          · subst h5; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt05 := PoolState.Extends.trans hExt04 hExt5
            have hmEt3 := sep_mono (P' := ArbAt st5 scr vt3) (fun _ h => ArbAt.mono hExt5 h)
              (by framecalc using hmE : (ArbAt st4 scr vt3 ⋆ _) mE)
            refine wp_call_spec hArbAdd ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, scr + 160#64, cap - 160, st5, vt3, vt4,
              ArbAt st3 (scr + 80#64) vrr ⋆ AcbBinPre mode st5 res x y vx vy ⋆ R,
              hwf5, hcapSub, hposSub, hfitSub, by framecalc using hmEt3,
              fun _ st6 vri mF _ hwf6 hExt6 => ⟨fun h6 hri hmF => ?_, fun h0 hmF => ?_⟩⟩
            · subst h6; fbranch hbad _h; · exact absurd hbad (by decide)
              have hExt06 := PoolState.Extends.trans hExt05 hExt6
              have hExt36 := PoolState.Extends.trans hExt4 (PoolState.Extends.trans hExt5 hExt6)
              have hmFa := acbBinPre_to_fail (acbBinPre_mono hExt6 (by framecalc using hmF :
                (AcbBinPre mode st5 res x y vx vy ⋆ _) mF))
              unfold AcbBinFail at hmFa
              have hmFb := acbSlot_unpack (by framecalc using hmFa : (AcbSlot res ⋆ _) mF)
              have hmFc := sep_mono (P' := ArbAt st6 (scr + 80#64) vrr) (fun _ h =>
                ArbAt.mono hExt36 h)
                (by framecalc using hmFb : (ArbAt st3 (scr + 80#64) vrr ⋆ _) mF)
              refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
              refine ⟨st6, vrr, _, hwf6, by framecalc using hmFc, fun mG hmG => ?_⟩
              dsimp only; wp_unfold
              refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
              refine ⟨st6, vri, _, hwf6, by framecalc using hmG, fun mH hmH => ?_⟩
              dsimp only; wp_unfold
              have hresP := acbAt_pack (by framecalc using hmH :
                (ArbAt st6 res vrr ⋆ ArbAt st6 (res + 40#64) vri ⋆ _) mH)
              have hs1 := arbAt_to_slot_sep (by framecalc using hresP : (ArbAt st6 scr vt3 ⋆ _) mH)
              have hs2 := arbAt_to_slot_sep (by framecalc using hs1 : (ArbAt st6 (scr + 40#64) vt4 ⋆
                _) mH)
              have hs3 := arbAt_to_slot_sep (by framecalc using hs2 : (ArbAt st6 (scr + 80#64) vrr ⋆
                _) mH)
              have hs4 := arbAt_to_slot_sep (by framecalc using hs3 :
                (ArbAt st6 (scr + 120#64) vri ⋆ _) mH)
              obtain ⟨hok1, hok2, hctx⟩ :=
                acb_restore4_arb h160Le hcap (m := mH) (by framecalc using hs4)
              refine ⟨hok1, hok2, (hQ 1#64 st6 (vrr, vri) _ (Or.inr rfl) hwf6 hExt06).1 rfl
                (fun u v hu hv _ =>
                  ⟨hrr _ _ (ht1 u.1 v.1 hu.1 hv.1) (ht2 u.2 v.2 hu.2 hv.2) trivial,
                  hri _ _ (ht3 u.1 v.2 hu.1 hv.2) (ht4' u.2 v.1 hu.2 hv.1) trivial⟩)
                (by unfold AcbBinPost; framecalc using hctx)⟩
            · subst h0; fbranch _h hbad
              · wp_unfold
                have h1' := arbAt_to_slot_sep (by framecalc using hmF : (ArbAt st6 scr vt3 ⋆ _) mF)
                have h2' := arbAt_to_slot_sep (by framecalc using h1' :
                  (ArbAt st6 (scr + 40#64) vt4 ⋆ _) mF)
                have h3' := arbAt_to_slot_sep (by framecalc using h2' :
                  (ArbAt st3 (scr + 80#64) vrr ⋆ _) mF)
                have h4' := acbBinPre_to_fail (acbBinPre_mono hExt6 (by framecalc using h3' :
                  (AcbBinPre mode st5 res x y vx vy ⋆ _) mF))
                exact hJcf mF ⟨st6, hwf6, PoolState.Extends.trans hExt05 hExt6,
                  by framecalc using h4'⟩
              · exact absurd rfl hbad
          · subst h0; fbranch _h hbad
            · wp_unfold
              have h1' := arbAt_to_slot_sep (by framecalc using hmE : (ArbAt st4 scr vt3 ⋆ _) mE)
              have h2' := arbAt_to_slot_sep (by framecalc using h1' : (ArbAt st3 (scr + 80#64) vrr ⋆
                _) mE)
              have h3' := acbBinPre_to_fail (by framecalc using h2' :
                (AcbBinPre mode st5 res x y vx vy ⋆ _) mE)
              exact hJcf mE ⟨st5, hwf5, PoolState.Extends.trans hExt04 hExt5,
                by framecalc using h3'⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have h1' := arbAt_to_slot_sep (by framecalc using hmD : (ArbAt st3 (scr + 80#64) vrr ⋆
              _) mD)
            have h2' := acbBinPre_to_fail (by framecalc using h1' :
              (AcbBinPre mode st4 res x y vx vy ⋆ _) mD)
            exact hJcf mD ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4, by framecalc using h2'⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have h1' := arbAt_to_slot_sep (by framecalc using hmC : (ArbAt st3 scr vt1 ⋆ _) mC)
          have h2' := arbAt_to_slot_sep (by framecalc using h1' : (ArbAt st3 (scr + 40#64) vt2 ⋆
            _) mC)
          have h3' := acbBinPre_to_fail (acbBinPre_mono hExt3 (by framecalc using h2' :
            (AcbBinPre mode st2 res x y vx vy ⋆ _) mC))
          exact hJcf mC ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt3, by framecalc using h3'⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        have h1' := arbAt_to_slot_sep (by framecalc using hmB : (ArbAt st1 scr vt1 ⋆ _) mB)
        have h2' := acbBinPre_to_fail (by framecalc using h1' :
          (AcbBinPre mode st2 res x y vx vy ⋆ _) mB)
        exact hJcf mB ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2, by framecalc using h2'⟩
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      have h1' := acbBinPre_to_fail (by framecalc using hmA :
        (AcbBinPre mode st1 res x y vx vy ⋆ _) mA)
      exact hJcf mA ⟨st1, hwf1, hExt1, by framecalc using h1'⟩
    · exact absurd rfl hbad

private theorem acb_mul_arb_core_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArbSet : Γ.Has "arb_set" arbSetDisjSpec)
    (hArbMul : Γ.Has "arb_mul" AcbArbDeps.arbMulFullSpec)
    (mode : AcbUnMode) (ctx pool scr res x c prec : BitVec 64) (cap : Nat)
    (st : PoolState) (vx : AcbVal) (vc : ArbVal) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hwfM : mode.wf res x) (hwf : st.Wf) (hcap : cap < 2 ^ 58)
    (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnPre mode st res x vx ⋆ ArbAt st c vc ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (∀ (u : CComplex) (r : CReal), vx.contains u → vc.contains r →
          vr.contains (u.1 * r, u.2 * r)) →
        (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnPost mode st' res x vx vr ⋆
          ArbAt st' c vc ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnFail mode st' res x vx ⋆
          ArbAt st' c vc ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ acb_mul_arb.body (ctx, res, x, c, prec, ()) m Q X := by
  dsimp only [Func.wp, acb_mul_arb, acb_mul_arb_body]
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (by framecalc using hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (by framecalc using hm), ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scr, cap, BiPool.At pool st ⋆ AcbUnPre mode st res x vx ⋆ ArbAt st c vc ⋆ R,
    hcap, hpos, hfit, by unfold AcbCtxPtrs at hm; framecalc using hm, fun cc m1 hcc => ?_⟩
  dsimp only
  have hal :
      (((if BitVec.toNat (40 : BitVec 64) = 0 then 8 else BitVec.toNat (40 : BitVec 64)) + 7) /
        8) * 8 = 40 := by decide
  rw [hal] at hcc
  rcases hcc with ⟨rfl, hm1⟩ | ⟨hccEq, hccNz, h40Le, hm1⟩
  · fbranch _h hbad
    · wp_unfold
      have hctx : (AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnFail mode st res x vx ⋆
          ArbAt st c vc ⋆ R) m1 := by
        have hf := acbUnPre_to_fail (by framecalc using hm1 : (AcbUnPre mode st res x vx ⋆ _) m1)
        unfold AcbCtxPtrs; framecalc using hf
      exact (hQ 0#64 st (.indet, .indet) m1 (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hctx
    · exact absurd rfl hbad
  · rcases hccEq.symm with rfl
    fbranch hbad _h; · exact absurd hbad hccNz
    obtain ⟨hcapSub, hposSub, hfitSub⟩ := acbCtxPtrs_sub_bounds hcap hpos hfit h40Le
    have hm1s : (AcbCtxPtrs ctx pool st (scr + 40#64) (cap - 40) ⋆ ArbSlot scr ⋆
        AcbUnPre mode st res x vx ⋆ ArbAt st c vc ⋆ R) m1 := by
      have h1 := sep_mono (P' := ArbSlot scr) (fun _ h => region40_to_arbSlot h)
        (by framecalc using hm1 : (region scr 40 ⋆ _) m1)
      unfold AcbCtxPtrs; framecalc using h1
    refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vc, AcbCtxPtrs ctx pool st (scr + 40#64) (cap - 40) ⋆
      AcbUnPre mode st res x vx ⋆ R, hwf, by framecalc using hm1s, fun m2 hm2 => ?_⟩
    dsimp only
    let bmode : AcbBinMode := match mode with | .disj => .disj | .inplace => .inplaceL
    fjoin_vars (inv := fun ok mF => ∃ (stF : PoolState) (vr : AcbVal),
        (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
        (ok = 1#64 → (∀ (u : CComplex) (r : CReal), vx.contains u → vc.contains r →
            vr.contains (u.1 * r, u.2 * r)) ∧
          (AcbCtxPtrs ctx pool stF (scr + 40#64) (cap - 40) ⋆ ArbSlot scr ⋆
            AcbUnPost mode stF res x vx vr ⋆ ArbAt stF c vc ⋆ R) mF) ∧
        (ok = 0#64 →
          (AcbCtxPtrs ctx pool stF (scr + 40#64) (cap - 40) ⋆ ArbSlot scr ⋆
            AcbUnFail mode stF res x vx ⋆ ArbAt stF c vc ⋆ R) mF))
    · rintro ⟨stF, vr, hok, hwfF, hExtF, h1F, h0F⟩; wp_unfold
      rcases hok with rfl | rfl
      · have hm0 := h0F rfl
        obtain ⟨hok1, hok2, hctx⟩ :=
          acb_restore1_arb h40Le hcap (m := mF) (by framecalc using hm0)
        exact ⟨hok1, hok2, (hQ 0#64 stF vr _ (Or.inl rfl) hwfF hExtF).2 rfl
          (by framecalc using hctx)⟩
      · obtain ⟨hvr, hmOk⟩ := h1F rfl
        obtain ⟨hok1, hok2, hctx⟩ := acb_restore1_arb h40Le hcap (m := mF) (by framecalc using hmOk)
        exact ⟨hok1, hok2, (hQ 1#64 stF vr _ (Or.inr rfl) hwfF hExtF).1 rfl hvr
          (by framecalc using hctx)⟩
    · have hm2p : (AcbCtxPtrs ctx pool st (scr + 40#64) (cap - 40) ⋆
          ArbBinPre bmode st res x scr vx.1 vc ⋆
          (match mode with
           | .disj => ArbSlot (res + 40#64) ⋆ ArbAt st (x + 40#64) vx.2
           | .inplace => ArbAt st (res + 40#64) vx.2) ⋆ ArbAt st c vc ⋆ R) m2 := by
        cases mode <;> dsimp only [bmode, AcbUnPre, ArbBinPre] at hm2 ⊢
        · have a := acbSlot_unpack (by framecalc using hm2 : (AcbSlot res ⋆ _) m2)
          have b := acbAt_unpack (by framecalc using a : (AcbAt st x vx ⋆ _) m2)
          framecalc using b
        · have a := acbAt_unpack (by framecalc using hm2 : (AcbAt st res vx ⋆ _) m2)
          framecalc using a
      refine wp_call_arbBin_mode (mode := bmode) (vx := vx.1) (vy := vc)
        hArbMul hwf hcapSub hposSub hfitSub
        (by cases mode <;> dsimp only [bmode, AcbUnMode.wf] at hwfM ⊢ <;> assumption)
        (by framecalc using hm2p) fun _ st1 vr1 m3 _ hwf1 hExt1 => ⟨fun h1 hvr1 hm3 => ?_,
          fun h0 hm3 => ?_⟩
      · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
        have hm3p : (AcbCtxPtrs ctx pool st1 (scr + 40#64) (cap - 40) ⋆
            ArbBinPre bmode st1 (res + 40#64) (x + 40#64) scr vx.2 vc ⋆
            (match mode with
             | .disj => ArbAt st1 res vr1 ⋆ ArbAt st1 x vx.1
             | .inplace => ArbAt st1 res vr1) ⋆ ArbAt st1 c vc ⋆ R) m3 := by
          have hc1 := sep_mono (P' := ArbAt st1 c vc) (fun _ h => ArbAt.mono hExt1 h)
            (by framecalc using hm3 : (ArbAt st c vc ⋆ _) m3)
          cases mode <;> dsimp only [bmode, ArbBinPost, ArbBinPre] at hc1 ⊢
          · have hx2 := sep_mono (P' := ArbAt st1 (x + 40#64) vx.2) (fun _ h => ArbAt.mono hExt1 h)
              (by framecalc using hc1 : (ArbAt st (x + 40#64) vx.2 ⋆ _) m3)
            framecalc using hx2
          · have hx2 := sep_mono (P' := ArbAt st1 (res + 40#64) vx.2) (fun _ h =>
              ArbAt.mono hExt1 h)
              (by framecalc using hc1 : (ArbAt st (res + 40#64) vx.2 ⋆ _) m3)
            framecalc using hx2
        wp_unfold
        refine wp_call_arbBin_mode (mode := bmode) (vx := vx.2) (vy := vc)
          hArbMul hwf1 hcapSub hposSub hfitSub
          (by cases mode <;> dsimp only [bmode, AcbUnMode.wf] at hwfM ⊢ <;>
              first | trivial | exact congrArg (· + 40#64) hwfM)
          (by framecalc using hm3p) fun _ st2 vr2 m4 _ hwf2 hExt2 => ⟨fun h2 hvr2 hm4 => ?_,
            fun h0 hm4 => ?_⟩
        · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
          wp_unfold
          have hExt02 := PoolState.Extends.trans hExt1 hExt2
          have hm4p : (AcbCtxPtrs ctx pool st2 (scr + 40#64) (cap - 40) ⋆ ArbSlot scr ⋆
              AcbUnPost mode st2 res x vx (vr1, vr2) ⋆ ArbAt st2 c vc ⋆ R) m4 := by
            have hc2 := sep_mono (P' := ArbAt st2 c vc) (fun _ h => ArbAt.mono hExt2 h)
              (by framecalc using hm4 : (ArbAt st1 c vc ⋆ _) m4)
            cases mode <;> dsimp only [bmode, ArbBinPost, AcbUnPost, AcbUnRest] at hc2 ⊢
            · have hr1 := sep_mono (P' := ArbAt st2 res vr1) (fun _ h => ArbAt.mono hExt2 h)
                (by framecalc using hc2 : (ArbAt st1 res vr1 ⋆ _) m4)
              have hx1 := sep_mono (P' := ArbAt st2 x vx.1) (fun _ h => ArbAt.mono hExt2 h)
                (by framecalc using hr1 : (ArbAt st1 x vx.1 ⋆ _) m4)
              have hs := arbAt_to_slot_sep (by framecalc using hx1 : (ArbAt st2 scr vc ⋆ _) m4)
              have hp1 := acbAt_pack (by framecalc using hs : (ArbAt st2 res vr1 ⋆
                ArbAt st2 (res + 40#64) vr2 ⋆ _) m4)
              have hp2 := acbAt_pack (by framecalc using hp1 : (ArbAt st2 x vx.1 ⋆
                ArbAt st2 (x + 40#64) vx.2 ⋆ _) m4)
              framecalc using hp2
            · have hr1 := sep_mono (P' := ArbAt st2 res vr1) (fun _ h => ArbAt.mono hExt2 h)
                (by framecalc using hc2 : (ArbAt st1 res vr1 ⋆ _) m4)
              have hs := arbAt_to_slot_sep (by framecalc using hr1 : (ArbAt st2 scr vc ⋆ _) m4)
              have hp1 := acbAt_pack (by framecalc using hs : (ArbAt st2 res vr1 ⋆
                ArbAt st2 (res + 40#64) vr2 ⋆ _) m4)
              framecalc using hp1
          exact hJ 1#64 m4 ⟨st2, (vr1, vr2), Or.inr rfl, hwf2, hExt02,
            fun _ => ⟨fun u r hu hr => ⟨hvr1 u.1 r hu.1 hr trivial, hvr2 u.2 r hu.2 hr trivial⟩,
              hm4p⟩,
            fun h => absurd h (by decide)⟩
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hExt02 := PoolState.Extends.trans hExt1 hExt2
            have hm4f : (AcbCtxPtrs ctx pool st2 (scr + 40#64) (cap - 40) ⋆ ArbSlot scr ⋆
                AcbUnFail mode st2 res x vx ⋆ ArbAt st2 c vc ⋆ R) m4 := by
              have hc2 := sep_mono (P' := ArbAt st2 c vc) (fun _ h => ArbAt.mono hExt2 h)
                (by framecalc using hm4 : (ArbAt st1 c vc ⋆ _) m4)
              cases mode <;> dsimp only [bmode, ArbBinFail, AcbUnFail, AcbUnRest] at hc2 ⊢
              · have hr1 := arbAt_to_slot_sep (by framecalc using hc2 : (ArbAt st1 res vr1 ⋆ _) m4)
                have hx1 := sep_mono (P' := ArbAt st2 x vx.1) (fun _ h => ArbAt.mono hExt2 h)
                  (by framecalc using hr1 : (ArbAt st1 x vx.1 ⋆ _) m4)
                have hs := arbAt_to_slot_sep (by framecalc using hx1 : (ArbAt st2 scr vc ⋆ _) m4)
                have hp1 := acbSlot_pack (by framecalc using hs : (ArbSlot res ⋆
                  ArbSlot (res + 40#64) ⋆ _) m4)
                have hp2 := acbAt_pack (by framecalc using hp1 : (ArbAt st2 x vx.1 ⋆
                  ArbAt st2 (x + 40#64) vx.2 ⋆ _) m4)
                framecalc using hp2
              · have hr1 := arbAt_to_slot_sep (by framecalc using hc2 : (ArbAt st1 res vr1 ⋆ _) m4)
                have hs := arbAt_to_slot_sep (by framecalc using hr1 : (ArbAt st2 scr vc ⋆ _) m4)
                have hp1 := acbSlot_pack (by framecalc using hs : (ArbSlot res ⋆
                  ArbSlot (res + 40#64) ⋆ _) m4)
                framecalc using hp1
            exact hJ 0#64 m4 ⟨st2, (.indet, .indet), Or.inl rfl, hwf2, hExt02,
              fun h => absurd h (by decide), fun _ => hm4f⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have hm3f : (AcbCtxPtrs ctx pool st1 (scr + 40#64) (cap - 40) ⋆ ArbSlot scr ⋆
              AcbUnFail mode st1 res x vx ⋆ ArbAt st1 c vc ⋆ R) m3 := by
            have hc1 := sep_mono (P' := ArbAt st1 c vc) (fun _ h => ArbAt.mono hExt1 h)
              (by framecalc using hm3 : (ArbAt st c vc ⋆ _) m3)
            cases mode <;> dsimp only [bmode, ArbBinFail, AcbUnFail, AcbUnRest] at hc1 ⊢
            · have hx2 := sep_mono (P' := ArbAt st1 (x + 40#64) vx.2) (fun _ h =>
                ArbAt.mono hExt1 h)
                (by framecalc using hc1 : (ArbAt st (x + 40#64) vx.2 ⋆ _) m3)
              have hs := arbAt_to_slot_sep (by framecalc using hx2 : (ArbAt st1 scr vc ⋆ _) m3)
              have hp1 := acbSlot_pack (by framecalc using hs : (ArbSlot res ⋆
                ArbSlot (res + 40#64) ⋆ _) m3)
              have hp2 := acbAt_pack (by framecalc using hp1 : (ArbAt st1 x vx.1 ⋆
                ArbAt st1 (x + 40#64) vx.2 ⋆ _) m3)
              framecalc using hp2
            · have hx2 := arbAt_to_slot_sep (by framecalc using hc1 : (ArbAt st (res + 40#64) vx.2 ⋆
                _) m3)
              have hs := arbAt_to_slot_sep (by framecalc using hx2 : (ArbAt st1 scr vc ⋆ _) m3)
              have hp1 := acbSlot_pack (by framecalc using hs : (ArbSlot res ⋆
                ArbSlot (res + 40#64) ⋆ _) m3)
              framecalc using hp1
          exact hJ 0#64 m3 ⟨st1, (.indet, .indet), Or.inl rfl, hwf1, hExt1,
            fun h => absurd h (by decide), fun _ => hm3f⟩
        · exact absurd rfl hbad

theorem acb_mul_arb_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArbSet : Γ.Has "arb_set" arbSetDisjSpec)
    (hArbMul : Γ.Has "arb_mul" AcbArbDeps.arbMulFullSpec) :
    ∀ xs m Q X, acbMulArbFullSpec xs m Q X → Func.wp Γ acb_mul_arb.body xs m Q X :=
  Spec.impl_or (fun ⟨ctx, res, x, c, prec, ⟨⟩⟩ m Q X
      ⟨pool, scr, cap, st, vx, vc, R, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
      acb_mul_arb_core_wp Γ hAlloc hArbSet hArbMul .disj ctx pool scr res x c prec cap st vx vc
        R m Q X trivial hwf hcap hpos hfit (by dsimp only [AcbUnPre]; framecalc using hm)
        fun rc st' vr m' hrc hwf' hExt' =>
          ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
            (by dsimp only [AcbUnPost, AcbUnRest] at hm'; framecalc using hm'),
           fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
            (by dsimp only [AcbUnFail, AcbUnRest] at hm'; framecalc using hm')⟩)
    (fun ⟨ctx, res, x, c, prec, ⟨⟩⟩ m Q X
      ⟨pool, scr, cap, st, vx, vc, R, hrx, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
      acb_mul_arb_core_wp Γ hAlloc hArbSet hArbMul .inplace ctx pool scr res x c prec cap st vx vc
        R m Q X hrx hwf hcap hpos hfit (by dsimp only [AcbUnPre]; framecalc using hm)
        fun rc st' vr m' hrc hwf' hExt' =>
          ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
            (by dsimp only [AcbUnPost, AcbUnRest] at hm'; framecalc using hm'),
           fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
            (by dsimp only [AcbUnFail, AcbUnRest] at hm'; framecalc using hm')⟩)

/-! ## 4. `acb_inv_wp` (Fn 21, Aliasing-Safe) -/

theorem acb_inv_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbCz : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndeterminateFullSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbSet : Γ.Has "arb_set" arbSetDisjSpec)
    (hArbNeg : Γ.Has "arb_neg" arbNegDisjSpec)
    (hArbSqr : Γ.Has "arb_sqr" arbSqrSpec)
    (hArbAdd : Γ.Has "arb_add" (arbBinaryDisjSpec (fun _ _ => True) (· + ·)))
    (hArbDiv : Γ.Has "arb_div" (arbBinaryDisjSpec (fun _ ry => ry ≠ 0) (· / ·)))
    (hArbInv : Γ.Has "arb_inv" arbInvSpec) :
    ∀ xs m Q X, acbInvFullSpec xs m Q X → Func.wp Γ acb_inv.body xs m Q X := by
  refine acb_un_spec_of_core fun mode ctx pool scr res z prec cap st vz R m Q X
      hwfM hwf hcap hpos hfit hm hQ => ?_
  dsimp only [Func.wp, acb_inv, acb_inv_body]
  refine wp_join0_same True ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    have hf := acbUnPre_to_fail (by framecalc using hm : (AcbUnPre mode st res z vz ⋆ _) m)
    unfold AcbUnFail at hf
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      by framecalc using hf, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ => acbVal_contains_indet _) (by unfold AcbUnPost; framecalc using hm1)
  intro Jind hJind
  obtain ⟨Rz, hmz, hrepackZ⟩ := acbUnPre_has_z hwfM (by framecalc using hm :
    (AcbUnPre mode st res z vz ⋆ _) m)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmz, ?_⟩
  dsimp only
  fbranch _hf0 _hfNz; · wp_unfold; exact hJind trivial
  wp_unfold
  refine ⟨pool, acbCtxPtrs_load_pool (by framecalc using hm), ?_⟩
  refine wp_call_spec hAcbCz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, cell64 ctx pool ⋆ cell64 (ctx + 8#64) scr ⋆
    cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆ region scr cap ⋆ Rz ⋆ R, hwf,
    by unfold AcbCtxPtrs at hmz; framecalc using hmz, fun rcz _ hcz0 => ?_⟩
  dsimp only
  fbranch _hczNz hczZ; · wp_unfold; exact hJind trivial
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, Rz ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmz, ?_⟩
  dsimp only
  fbranch hrealNz _hrealZ
  · have hreal : vz.isReal = true := by
      cases h : vz.isReal
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hrealNz; exact absurd rfl hrealNz
      · rfl
    refine wp_call_arbUn_real_mode hArbInv hwfM hwf hcap hpos hfit hm
      fun _ st1 vr1 m1 _ hwf1 hExt1 => ⟨fun h1 hvr1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
      wp_unfold
      refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, AcbCtxPtrs ctx pool st1 scr cap ⋆ ArbAt st1 res vr1 ⋆
        AcbUnRest mode st1 z vz ⋆ R, hwf1, by framecalc using hm1, fun m2 hm2 => ?_⟩
      dsimp only; wp_unfold
      have hp := acbAt_pack (by framecalc using hm2 :
        (ArbAt st1 res vr1 ⋆ ArbAt st1 (res + 40#64) (.ball (RatBall.point 0)) ⋆ _) m2)
      refine (hQ 1#64 st1 (vr1, .ball (RatBall.point 0)) m2 (Or.inr rfl) hwf1 hExt1).1 rfl
        (fun w hw hwne => ?_) (by unfold AcbUnPost; framecalc using hp)
      have hw2 : w.2 = 0 := acbVal_im_eq_zero_of_isReal hreal hw
      have hw1ne : w.1 ≠ 0 := fun h0 => hwne (Prod.ext h0 hw2)
      have hinv := cComplexInv_real_eq hw1ne
      have hweq : w = (w.1, 0) := Prod.ext rfl hw2
      rw [hweq, hinv]
      exact ⟨hvr1 w.1 hw.1 hw1ne, arbVal_contains_zero_point⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        exact (hQ 0#64 st1 (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1).2 rfl hm1
      · exact absurd rfl hbad
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (by framecalc using hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (by framecalc using hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ Rz ⋆ R)
    (by unfold AcbCtxPtrs at hmz; framecalc using hmz)
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht0 fun a2 ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht1 fun b2 ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht2 fun den ok3 m3 h3T h3F ht3 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht3 fun nb ok4 m4 h4T h4F ht4 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht4 fun rr ok5 m5 h5T h5F ht5 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht5 fun ri ok6 m6 h6T h6F ht6 => ?_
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
  obtain ⟨hok5T, rfl, _⟩ := h6T hok6T; obtain ⟨hok4T, rfl, _⟩ := h5T hok5T
  obtain ⟨hok3T, rfl, _⟩ := h4T hok4T; obtain ⟨hok2T, rfl, _⟩ := h3T hok3T
  obtain ⟨hok1T, rfl, _⟩ := h2T hok2T; obtain ⟨_, h1eq, _⟩ := h1T hok1T
  obtain ⟨u6, h240Le, hu6Eq, hm6⟩ := ht6; have hu6 : u6 = 240 := hu6Eq hok6T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1eq
  subst hu6; rcases h1eq.symm with rfl
  obtain ⟨hcapSub, hposSub, hfitSub⟩ := acbCtxPtrs_sub_bounds hcap hpos hfit h240Le
  have hm6c : (AcbCtxPtrs ctx pool st (scr + 240#64) (cap - 240) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
      ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆
      ArbAt st z vz.1 ⋆ ArbAt st (z + 40#64) vz.2 ⋆ Rz ⋆ R) m6 := by
    have hc := acb_carve6_arb (by framecalc using hm6 : (region scr 240 ⋆ _) m6)
    have hz := acbAt_unpack (by framecalc using hc : (AcbAt st z vz ⋆ _) m6)
    unfold AcbCtxPtrs; framecalc using hz
  wp_unfold
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (AcbCtxPtrs ctx pool stF (scr + 240#64) (cap - 240) ⋆
        ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
        ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆
        AcbUnFail mode stF res z vz ⋆ R) mF) ?_ ?_
  · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hok1, hok2, hctx⟩ := acb_restore6_arb h240Le hcap (m := mF) (by framecalc using hmF)
    exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
      (by framecalc using hctx)⟩
  intro Jcf hJcf
  refine wp_call_spec hArbSqr ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scr + 240#64, cap - 240, st, vz.1, _, hwf, hcapSub, hposSub, hfitSub,
    by framecalc using hm6c, fun _ st1 va2 mA _ hwf1 hExt1 => ⟨fun h1 ha2 hmA => ?_, fun h0 hmA =>
      ?_⟩⟩
  · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
    have hA2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
      (by framecalc using hmA : (ArbAt st (z + 40#64) vz.2 ⋆ _) mA)
    wp_unfold
    refine wp_call_spec hArbSqr ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr + 240#64, cap - 240, st1, vz.2, _, hwf1, hcapSub, hposSub, hfitSub,
      by framecalc using hA2, fun _ st2 vb2 mB _ hwf2 hExt2 => ⟨fun h2 hb2 hmB => ?_, fun h0 hmB =>
        ?_⟩⟩
    · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
      have hExt02 := PoolState.Extends.trans hExt1 hExt2
      have hBa2 := sep_mono (P' := ArbAt st2 scr va2) (fun _ h => ArbAt.mono hExt2 h)
        (by framecalc using hmB : (ArbAt st1 scr va2 ⋆ _) mB)
      refine wp_call_spec hArbAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 240#64, cap - 240, st2, va2, vb2, _, hwf2, hcapSub, hposSub, hfitSub,
        by framecalc using hBa2, fun _ st3 vden mC _ hwf3 hExt3 => ⟨fun h3 hden hmC => ?_,
          fun h0 hmC => ?_⟩⟩
      · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt03 := PoolState.Extends.trans hExt02 hExt3
        have hCz2 := sep_mono (P' := ArbAt st3 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt3 h)
          (by framecalc using hmC : (ArbAt st2 (z + 40#64) vz.2 ⋆ _) mC)
        wp_unfold
        refine ⟨pool, acbCtxPtrs_load_pool (by framecalc using hCz2), ?_⟩
        refine wp_call_spec hArbNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨st3, vz.2, _, hwf3, by unfold AcbCtxPtrs at hCz2; framecalc using hCz2,
          fun _ st4 vnb mD _ hwf4 hExt4 => ⟨fun h4 ⟨_, hnb⟩ hmD => ?_, fun h0 hmD => ?_⟩⟩
        · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt04 := PoolState.Extends.trans hExt03 hExt4
          have hDctx : (AcbCtxPtrs ctx pool st4 (scr + 240#64) (cap - 240) ⋆
              ArbAt st4 z vz.1 ⋆ ArbAt st4 (scr + 80#64) vden ⋆ ArbAt st4 (scr + 120#64) vnb ⋆
              ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆ ArbSlot scr ⋆
                ArbSlot (scr + 40#64) ⋆
              ArbAt st4 (z + 40#64) vz.2 ⋆ Rz ⋆ R) mD := by
            have d1 := sep_mono (P' := ArbAt st4 z vz.1)
              (fun _ h =>
                ArbAt.mono (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4)) h)
              (by framecalc using hmD : (ArbAt st1 z vz.1 ⋆ _) mD)
            have d2 := sep_mono (P' := ArbAt st4 (scr + 80#64) vden) (fun _ h => ArbAt.mono hExt4 h)
              (by framecalc using d1 : (ArbAt st3 (scr + 80#64) vden ⋆ _) mD)
            have d3 := arbAt_to_slot_sep (by framecalc using d2 : (ArbAt st3 scr va2 ⋆ _) mD)
            have d4 := arbAt_to_slot_sep (by framecalc using d3 : (ArbAt st3 (scr + 40#64) vb2 ⋆
              _) mD)
            unfold AcbCtxPtrs; framecalc using d4
          refine wp_call_spec hArbDiv ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, scr + 240#64, cap - 240, st4, vz.1, vden, _, hwf4, hcapSub, hposSub,
            hfitSub,
            by framecalc using hDctx, fun _ st5 vrr mE _ hwf5 hExt5 => ⟨fun h5 hrr hmE => ?_,
              fun h0 hmE => ?_⟩⟩
          · subst h5; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt05 := PoolState.Extends.trans hExt04 hExt5
            have hEnb := sep_mono (P' := ArbAt st5 (scr + 120#64) vnb) (fun _ h =>
              ArbAt.mono hExt5 h)
              (by framecalc using hmE : (ArbAt st4 (scr + 120#64) vnb ⋆ _) mE)
            refine wp_call_spec hArbDiv ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, scr + 240#64, cap - 240, st5, vnb, vden, _, hwf5, hcapSub, hposSub,
              hfitSub,
              by framecalc using hEnb, fun _ st6 vri mF _ hwf6 hExt6 => ⟨fun h6 hri hmF => ?_,
                fun h0 hmF => ?_⟩⟩
            · subst h6; fbranch hbad _h; · exact absurd hbad (by decide)
              have hExt06 := PoolState.Extends.trans hExt05 hExt6
              have hFz1 := sep_mono (P' := ArbAt st6 z vz.1) (fun _ h => ArbAt.mono hExt6 h)
                (by framecalc using hmF : (ArbAt st5 z vz.1 ⋆ _) mF)
              have hFz2 := sep_mono (P' := ArbAt st6 (z + 40#64) vz.2)
                (fun _ h => ArbAt.mono (PoolState.Extends.trans hExt5 hExt6) h)
                (by framecalc using hFz1 : (ArbAt st4 (z + 40#64) vz.2 ⋆ _) mF)
              have hFzp := acbUnPre_to_fail (hrepackZ (m' := mF) (by
                have p := acbAt_pack (by framecalc using hFz2 :
                  (ArbAt st6 z vz.1 ⋆ ArbAt st6 (z + 40#64) vz.2 ⋆ _) mF)
                framecalc using p))
              unfold AcbUnFail at hFzp
              have hFrs := acbSlot_unpack (by framecalc using hFzp : (AcbSlot res ⋆ _) mF)
              have hFrr := sep_mono (P' := ArbAt st6 (scr + 160#64) vrr) (fun _ h =>
                ArbAt.mono hExt6 h)
                (by framecalc using hFrs : (ArbAt st5 (scr + 160#64) vrr ⋆ _) mF)
              refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
              refine ⟨st6, vrr, _, hwf6, by framecalc using hFrr, fun mG hmG => ?_⟩
              dsimp only; wp_unfold
              refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
              refine ⟨st6, vri, _, hwf6, by framecalc using hmG, fun mH hmH => ?_⟩
              dsimp only; wp_unfold
              have hresP := acbAt_pack (by framecalc using hmH :
                (ArbAt st6 res vrr ⋆ ArbAt st6 (res + 40#64) vri ⋆ _) mH)
              have hs3 := arbAt_to_slot_sep (by framecalc using hresP :
                (ArbAt st6 (scr + 80#64) vden ⋆ _) mH)
              have hs4 := arbAt_to_slot_sep (by framecalc using hs3 :
                (ArbAt st6 (scr + 120#64) vnb ⋆ _) mH)
              have hs5 := arbAt_to_slot_sep (by framecalc using hs4 :
                (ArbAt st6 (scr + 160#64) vrr ⋆ _) mH)
              have hs6 := arbAt_to_slot_sep (by framecalc using hs5 :
                (ArbAt st6 (scr + 200#64) vri ⋆ _) mH)
              obtain ⟨hok1, hok2, hctx⟩ :=
                acb_restore6_arb h240Le hcap (m := mH) (by framecalc using hs6)
              refine ⟨hok1, hok2, (hQ 1#64 st6 (vrr, vri) _ (Or.inr rfl) hwf6 hExt06).1 rfl
                (fun w hw hwne => ?_) (by unfold AcbUnPost; framecalc using hctx)⟩
              have hn2ne := cComplex_normSq_ne_zero hwne
              have hd : vden.contains (w.1 * w.1 + w.2 * w.2) :=
                hden _ _ (ha2 w.1 hw.1 trivial) (hb2 w.2 hw.2 trivial) trivial
              exact ⟨hrr w.1 _ hw.1 hd hn2ne, hri (-w.2) _ (hnb w.2 hw.2) hd hn2ne⟩
            · subst h0; fbranch _h hbad
              · wp_unfold
                have hExt06 := PoolState.Extends.trans hExt05 hExt6
                have hFz1 := sep_mono (P' := ArbAt st6 z vz.1) (fun _ h => ArbAt.mono hExt6 h)
                  (by framecalc using hmF : (ArbAt st5 z vz.1 ⋆ _) mF)
                have hFz2 := sep_mono (P' := ArbAt st6 (z + 40#64) vz.2)
                  (fun _ h => ArbAt.mono (PoolState.Extends.trans hExt5 hExt6) h)
                  (by framecalc using hFz1 : (ArbAt st4 (z + 40#64) vz.2 ⋆ _) mF)
                have hFzp := acbUnPre_to_fail (hrepackZ (m' := mF) (by
                  have p := acbAt_pack (by framecalc using hFz2 :
                    (ArbAt st6 z vz.1 ⋆ ArbAt st6 (z + 40#64) vz.2 ⋆ _) mF)
                  framecalc using p))
                have hs3 := arbAt_to_slot_sep (by framecalc using hFzp :
                  (ArbAt st6 (scr + 80#64) vden ⋆ _) mF)
                have hs4 := arbAt_to_slot_sep (by framecalc using hs3 :
                  (ArbAt st6 (scr + 120#64) vnb ⋆ _) mF)
                have hs5 := arbAt_to_slot_sep (by framecalc using hs4 :
                  (ArbAt st5 (scr + 160#64) vrr ⋆ _) mF)
                exact hJcf mF ⟨st6, hwf6, hExt06, by framecalc using hs5⟩
              · exact absurd rfl hbad
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hExt05 := PoolState.Extends.trans hExt04 hExt5
              have hEz2 := sep_mono (P' := ArbAt st5 (z + 40#64) vz.2) (fun _ h =>
                ArbAt.mono hExt5 h)
                (by framecalc using hmE : (ArbAt st4 (z + 40#64) vz.2 ⋆ _) mE)
              have hEzp := acbUnPre_to_fail (hrepackZ (m' := mE) (by
                have p := acbAt_pack (by framecalc using hEz2 :
                  (ArbAt st5 z vz.1 ⋆ ArbAt st5 (z + 40#64) vz.2 ⋆ _) mE)
                framecalc using p))
              have hs3 := arbAt_to_slot_sep (by framecalc using hEzp :
                (ArbAt st5 (scr + 80#64) vden ⋆ _) mE)
              have hs4 := arbAt_to_slot_sep (by framecalc using hs3 :
                (ArbAt st4 (scr + 120#64) vnb ⋆ _) mE)
              exact hJcf mE ⟨st5, hwf5, hExt05, by framecalc using hs4⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hExt04 := PoolState.Extends.trans hExt03 hExt4
            have hDz1 := sep_mono (P' := ArbAt st4 z vz.1)
              (fun _ h =>
                ArbAt.mono (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4)) h)
              (by framecalc using hmD : (ArbAt st1 z vz.1 ⋆ _) mD)
            have hDzp := acbUnPre_to_fail (hrepackZ (m' := mD) (by
              have p := acbAt_pack (by framecalc using hDz1 :
                (ArbAt st4 z vz.1 ⋆ ArbAt st4 (z + 40#64) vz.2 ⋆ _) mD)
              framecalc using p))
            have hs1 := arbAt_to_slot_sep (by framecalc using hDzp : (ArbAt st3 scr va2 ⋆ _) mD)
            have hs2 := arbAt_to_slot_sep (by framecalc using hs1 : (ArbAt st3 (scr + 40#64) vb2 ⋆
              _) mD)
            have hs3 := arbAt_to_slot_sep (by framecalc using hs2 : (ArbAt st3 (scr + 80#64) vden ⋆
              _) mD)
            exact hJcf mD ⟨st4, hwf4, hExt04, by unfold AcbCtxPtrs; framecalc using hs3⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have hExt03 := PoolState.Extends.trans hExt02 hExt3
          have hCz1 := sep_mono (P' := ArbAt st3 z vz.1)
            (fun _ h => ArbAt.mono (PoolState.Extends.trans hExt2 hExt3) h)
            (by framecalc using hmC : (ArbAt st1 z vz.1 ⋆ _) mC)
          have hCz2 := sep_mono (P' := ArbAt st3 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt3 h)
            (by framecalc using hCz1 : (ArbAt st2 (z + 40#64) vz.2 ⋆ _) mC)
          have hCzp := acbUnPre_to_fail (hrepackZ (m' := mC) (by
            have p := acbAt_pack (by framecalc using hCz2 :
              (ArbAt st3 z vz.1 ⋆ ArbAt st3 (z + 40#64) vz.2 ⋆ _) mC)
            framecalc using p))
          have hs1 := arbAt_to_slot_sep (by framecalc using hCzp : (ArbAt st3 scr va2 ⋆ _) mC)
          have hs2 := arbAt_to_slot_sep (by framecalc using hs1 : (ArbAt st3 (scr + 40#64) vb2 ⋆
            _) mC)
          exact hJcf mC ⟨st3, hwf3, hExt03, by framecalc using hs2⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hExt02 := PoolState.Extends.trans hExt1 hExt2
        have hBz1 := sep_mono (P' := ArbAt st2 z vz.1) (fun _ h => ArbAt.mono hExt2 h)
          (by framecalc using hmB : (ArbAt st1 z vz.1 ⋆ _) mB)
        have hBzp := acbUnPre_to_fail (hrepackZ (m' := mB) (by
          have p := acbAt_pack (by framecalc using hBz1 :
            (ArbAt st2 z vz.1 ⋆ ArbAt st2 (z + 40#64) vz.2 ⋆ _) mB)
          framecalc using p))
        have hs1 := arbAt_to_slot_sep (by framecalc using hBzp : (ArbAt st1 scr va2 ⋆ _) mB)
        exact hJcf mB ⟨st2, hwf2, hExt02, by framecalc using hs1⟩
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      have hAz2 := sep_mono (P' := ArbAt st1 (z + 40#64) vz.2) (fun _ h => ArbAt.mono hExt1 h)
        (by framecalc using hmA : (ArbAt st (z + 40#64) vz.2 ⋆ _) mA)
      have hAzp := acbUnPre_to_fail (hrepackZ (m' := mA) (by
        have p := acbAt_pack (by framecalc using hAz2 :
          (ArbAt st1 z vz.1 ⋆ ArbAt st1 (z + 40#64) vz.2 ⋆ _) mA)
        framecalc using p))
      exact hJcf mA ⟨st1, hwf1, hExt1, by framecalc using hAzp⟩
    · exact absurd rfl hbad

/-! ## 4. `acb_div_wp` (Fn 22, All 5 Aliasing Modes) -/

private def divDMode (mode : AcbBinMode) : AcbUnMode :=
  match mode with
  | .disj => .disj | .inplaceL => .inplace | .inplaceR => .disj
  | .eqArgs => .disj | .sq => .inplace

private theorem acbBinPre_for_div_real {mode : AcbBinMode} {st : PoolState} {r x y : BitVec 64}
    {vx vy : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} (hwfM : mode.wf r x y vx vy)
    (hm : (AcbBinPre mode st r x y vx vy ⋆ R) m) :
    let dmode : AcbUnMode := divDMode mode
    dmode.wf r x ∧
    ∃ Extra : PoolState → Mem 64 → Prop,
      (AcbUnPre dmode st r x vx ⋆ Extra st ⋆ R) m ∧
      (∀ {s1 s2 : PoolState} {F : Mem 64 → Prop} {m1 : Mem 64}, s1.Extends s2 →
        (Extra s1 ⋆ F) m1 → (Extra s2 ⋆ F) m1) ∧
      (∀ {st1 : PoolState} {vr : AcbVal} {F : Mem 64 → Prop} {m1 : Mem 64},
        (AcbUnPost dmode st1 r x vx vr ⋆ Extra st1 ⋆ F) m1 →
          (AcbBinPost mode st1 r x y vx vy vr ⋆ F) m1) ∧
      (∀ {st1 : PoolState} {F : Mem 64 → Prop} {m1 : Mem 64},
        (AcbUnFail dmode st1 r x vx ⋆ Extra st1 ⋆ F) m1 →
          (AcbBinFail mode st1 r x y vx vy ⋆ F) m1) := by
  cases mode with
  | disj =>
    refine ⟨trivial, fun s => AcbAt s y vy,
      by dsimp only [divDMode, AcbBinPre, AcbUnPre] at hm ⊢; framecalc using hm,
      fun hExt h => sep_mono (fun _ hx => AcbAt.mono hExt hx) h,
      fun h => by
        dsimp only [divDMode, AcbUnPost, AcbUnRest, AcbBinPost, AcbBinRest] at h ⊢
        framecalc using h,
      fun h => by
        dsimp only [divDMode, AcbUnFail, AcbUnRest, AcbBinFail, AcbBinRest] at h ⊢
        framecalc using h⟩
  | inplaceL =>
    refine ⟨hwfM, fun s => AcbAt s y vy,
      by dsimp only [divDMode, AcbBinPre, AcbUnPre] at hm ⊢; framecalc using hm,
      fun hExt h => sep_mono (fun _ hx => AcbAt.mono hExt hx) h,
      fun h => by
        dsimp only [divDMode, AcbUnPost, AcbUnRest, AcbBinPost, AcbBinRest] at h ⊢
        framecalc using h,
      fun h => by
        dsimp only [divDMode, AcbUnFail, AcbUnRest, AcbBinFail, AcbBinRest] at h ⊢
        framecalc using h⟩
  | inplaceR =>
    have h1 := acbAt_to_slot_sep
      (by dsimp only [AcbBinPre] at hm; framecalc using hm : (AcbAt st r vy ⋆ _) m)
    refine ⟨trivial, fun _ => emp, by dsimp only [divDMode, AcbUnPre]; framecalc using h1,
      fun _ h => h,
      fun h => by
        dsimp only [divDMode, AcbUnPost, AcbUnRest, AcbBinPost, AcbBinRest] at h ⊢
        framecalc using h,
      fun h => by
        dsimp only [divDMode, AcbUnFail, AcbUnRest, AcbBinFail, AcbBinRest] at h ⊢
        framecalc using h⟩
  | eqArgs =>
    refine ⟨trivial, fun _ => emp,
      by dsimp only [divDMode, AcbBinPre, AcbUnPre] at hm ⊢; framecalc using hm,
      fun _ h => h,
      fun h => by
        dsimp only [divDMode, AcbUnPost, AcbUnRest, AcbBinPost, AcbBinRest] at h ⊢
        framecalc using h,
      fun h => by
        dsimp only [divDMode, AcbUnFail, AcbUnRest, AcbBinFail, AcbBinRest] at h ⊢
        framecalc using h⟩
  | sq =>
    obtain ⟨hrx, _, _⟩ := hwfM
    refine ⟨hrx, fun _ => emp,
      by dsimp only [divDMode, AcbBinPre, AcbUnPre] at hm ⊢; framecalc using hm,
      fun _ h => h,
      fun h => by
        dsimp only [divDMode, AcbUnPost, AcbUnRest, AcbBinPost, AcbBinRest] at h ⊢
        framecalc using h,
      fun h => by
        dsimp only [divDMode, AcbUnFail, AcbUnRest, AcbBinFail, AcbBinRest] at h ⊢
        framecalc using h⟩

private def ArbUnPre (d : AcbUnMode) (st : PoolState) (r x : BitVec 64) (vx : ArbVal) :
    Mem 64 → Prop :=
  match d with | .disj => ArbSlot r ⋆ ArbAt st x vx | .inplace => ArbAt st r vx

private def ArbUnPost (d : AcbUnMode) (st : PoolState) (r x : BitVec 64) (vx vr : ArbVal) :
    Mem 64 → Prop :=
  match d with | .disj => ArbAt st r vr ⋆ ArbAt st x vx | .inplace => ArbAt st r vr

private def ArbUnFail (d : AcbUnMode) (st : PoolState) (r x : BitVec 64) (vx : ArbVal) :
    Mem 64 → Prop :=
  match d with | .disj => ArbSlot r ⋆ ArbAt st x vx | .inplace => ArbSlot r

private theorem wp_call_arbDiv_unMode {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dmode : AcbUnMode} {ctx pool scr r x yr prec : BitVec 64} {cap : Nat} {st : PoolState}
    {vx vy : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hArbDiv : Γ.Has "arb_div" AcbArbDeps.arbDivFullSpec)
    (hwf : st.Wf) (hcap : cap < 2 ^ 58) (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    (hwfD : dmode.wf r x)
    (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ ArbUnPre dmode st r x vx ⋆ ArbAt st yr vy ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ (rc : BitVec 64) (st1 : PoolState) (vr : ArbVal) (m1 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st1.Wf → st.Extends st1 →
      (rc = 1#64 → (∀ a b : CReal, vx.contains a → vy.contains b → b ≠ 0 → vr.contains (a / b)) →
        (AcbCtxPtrs ctx pool st1 scr cap ⋆ ArbUnPost dmode st1 r x vx vr ⋆
          ArbAt st1 yr vy ⋆ R) m1 → wp Γ Q X (k (1#64, ())) m1) ∧
      (rc = 0#64 →
        (AcbCtxPtrs ctx pool st1 scr cap ⋆ ArbUnFail dmode st1 r x vx ⋆
          ArbAt st1 yr vy ⋆ R) m1 → wp Γ Q X (k (0#64, ())) m1)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div"
      (Arg.var ctx, Arg.var r, Arg.var x, Arg.var yr, Arg.var prec, ()) k) m := by
  cases dmode with
  | disj =>
    dsimp only [ArbUnPre] at hm
    refine wp_call_spec (hArbDiv.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
    exact ⟨pool, scr, cap, st, vx, vy, R, hwf, hcap, hpos, hfit, by framecalc using hm,
      fun rc st1 vr m1 hrc hwf1 hExt1 =>
        ⟨fun h1 hvr hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).1 h1 hvr
          (by dsimp only [ArbUnPost]; framecalc using hm1),
         fun h0 hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).2 h0
          (by dsimp only [ArbUnFail]; framecalc using hm1)⟩⟩
  | inplace =>
    dsimp only [ArbUnPre] at hm
    refine wp_call_spec (hArbDiv.of_le Spec.le_or_right) ?_; dsimp only [vals, Arg.val]
    exact ⟨pool, scr, cap, st, vx, vy, R, hwfD, hwf, hcap, hpos, hfit, by framecalc using hm,
      fun rc st1 vr m1 hrc hwf1 hExt1 =>
        ⟨fun h1 hvr hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).1 h1 hvr
          (by dsimp only [ArbUnPost]; framecalc using hm1),
         fun h0 hm1 => (hk rc st1 vr m1 hrc hwf1 hExt1).2 h0
          (by dsimp only [ArbUnFail]; framecalc using hm1)⟩⟩

private theorem acb_div_dmode_unpack {dmode : AcbUnMode} {st : PoolState} {res x : BitVec 64}
    {vx : AcbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbUnPre dmode st res x vx ⋆ R) m) :
    (ArbUnPre dmode st res x vx.1 ⋆
     ArbUnPre dmode st (res + 40#64) (x + 40#64) vx.2 ⋆ R) m := by
  cases dmode <;> dsimp only [AcbUnPre, ArbUnPre] at hm ⊢
  · have a := acbSlot_unpack (by framecalc using hm : (AcbSlot res ⋆ _) m)
    have b := acbAt_unpack (by framecalc using a : (AcbAt st x vx ⋆ _) m); framecalc using b
  · have a := acbAt_unpack hm; framecalc using a

private theorem acb_div_dmode_step {dmode : AcbUnMode} {st st1 : PoolState} {res x : BitVec 64}
    {vx : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st1)
    (hm : (ArbUnPre dmode st (res + 40#64) (x + 40#64) vx.2 ⋆ R) m) :
    (ArbUnPre dmode st1 (res + 40#64) (x + 40#64) vx.2 ⋆ R) m := by
  cases dmode <;> dsimp only [ArbUnPre] at hm ⊢
  · have a := sep_mono (P' := ArbAt st1 (x + 40#64) vx.2) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using hm : (ArbAt st (x + 40#64) vx.2 ⋆ _) m); framecalc using a
  · exact sep_mono (fun _ h => ArbAt.mono hExt h) hm

private theorem acb_div_dmode_post {dmode : AcbUnMode} {st1 st2 : PoolState} {res x : BitVec 64}
    {vx : AcbVal} {vr1 vr2 : ArbVal} {R : Mem 64 → Prop} {m : Mem 64} (hExt : st1.Extends st2)
    (hm : (ArbUnPost dmode st1 res x vx.1 vr1 ⋆
      ArbUnPost dmode st2 (res + 40#64) (x + 40#64) vx.2 vr2 ⋆ R) m) :
    (AcbUnPost dmode st2 res x vx (vr1, vr2) ⋆ R) m := by
  cases dmode <;> dsimp only [AcbUnPost, AcbUnRest, ArbUnPost] at hm ⊢
  · have hr1 := sep_mono (P' := ArbAt st2 res vr1) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using hm : (ArbAt st1 res vr1 ⋆ _) m)
    have hx1 := sep_mono (P' := ArbAt st2 x vx.1) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using hr1 : (ArbAt st1 x vx.1 ⋆ _) m)
    have p1 := acbAt_pack (by framecalc using hx1 : (ArbAt st2 res vr1 ⋆
      ArbAt st2 (res + 40#64) vr2 ⋆ _) m)
    have p2 := acbAt_pack (by framecalc using p1 : (ArbAt st2 x vx.1 ⋆ ArbAt st2 (x + 40#64) vx.2 ⋆
      _) m)
    framecalc using p2
  · have hr1 := sep_mono (P' := ArbAt st2 res vr1) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using hm : (ArbAt st1 res vr1 ⋆ _) m)
    have p1 := acbAt_pack (by framecalc using hr1 : (ArbAt st2 res vr1 ⋆
      ArbAt st2 (res + 40#64) vr2 ⋆ _) m)
    framecalc using p1

private theorem acb_div_dmode_fail2 {dmode : AcbUnMode} {st1 st2 : PoolState} {res x : BitVec 64}
    {vx : AcbVal} {vr1 : ArbVal} {R : Mem 64 → Prop} {m : Mem 64} (hExt : st1.Extends st2)
    (hm : (ArbUnPost dmode st1 res x vx.1 vr1 ⋆
      ArbUnFail dmode st2 (res + 40#64) (x + 40#64) vx.2 ⋆ R) m) :
    (AcbUnFail dmode st2 res x vx ⋆ R) m := by
  cases dmode <;> dsimp only [AcbUnFail, AcbUnRest, ArbUnPost, ArbUnFail] at hm ⊢
  · have hr1 := arbAt_to_slot_sep (by framecalc using hm : (ArbAt st1 res vr1 ⋆ _) m)
    have hx1 := sep_mono (P' := ArbAt st2 x vx.1) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using hr1 : (ArbAt st1 x vx.1 ⋆ _) m)
    have p1 := acbSlot_pack (by framecalc using hx1 : (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆ _) m)
    have p2 := acbAt_pack (by framecalc using p1 : (ArbAt st2 x vx.1 ⋆ ArbAt st2 (x + 40#64) vx.2 ⋆
      _) m)
    framecalc using p2
  · have hr1 := arbAt_to_slot_sep (by framecalc using hm : (ArbAt st1 res vr1 ⋆ _) m)
    have p1 := acbSlot_pack (by framecalc using hr1 : (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆ _) m)
    framecalc using p1

private theorem acb_div_dmode_fail1 {dmode : AcbUnMode} {st st1 : PoolState} {res x : BitVec 64}
    {vx : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st1)
    (hm : (ArbUnFail dmode st1 res x vx.1 ⋆
      ArbUnPre dmode st (res + 40#64) (x + 40#64) vx.2 ⋆ R) m) :
    (AcbUnFail dmode st1 res x vx ⋆ R) m := by
  cases dmode <;> dsimp only [AcbUnFail, AcbUnRest, ArbUnFail, ArbUnPre] at hm ⊢
  · have hx2 := sep_mono (P' := ArbAt st1 (x + 40#64) vx.2) (fun _ h => ArbAt.mono hExt h)
      (by framecalc using hm : (ArbAt st (x + 40#64) vx.2 ⋆ _) m)
    have p1 := acbSlot_pack (by framecalc using hx2 : (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆ _) m)
    have p2 := acbAt_pack (by framecalc using p1 : (ArbAt st1 x vx.1 ⋆ ArbAt st1 (x + 40#64) vx.2 ⋆
      _) m)
    framecalc using p2
  · have hx2 := arbAt_to_slot_sep (by framecalc using hm : (ArbAt st (res + 40#64) vx.2 ⋆ _) m)
    have p1 := acbSlot_pack (by framecalc using hx2 : (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆ _) m)
    framecalc using p1

private theorem acb_alloc7_arb_carve {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} {p1 p2 p3 p4 p5 p6 p7 : BitVec 64}
    {ok1 ok2 ok3 ok4 ok5 ok6 ok7 : Bool}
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
    (h7T : ok7 = true → ok6 = true ∧ p7 = scr + BitVec.ofNat 64 240 ∧ p7 ≠ 0#64)
    (h7F : ok7 = false → ok6 = false ∨ p7 = 0#64)
    (h1nz : p1 ≠ 0#64) (h2nz : p2 ≠ 0#64) (h3nz : p3 ≠ 0#64) (h4nz : p4 ≠ 0#64)
    (h5nz : p5 ≠ 0#64) (h6nz : p6 ≠ 0#64) (h7nz : p7 ≠ 0#64)
    (ht7 : AllocTrack ctx pool scr cap 280 ok7 (BiPool.At pool st ⋆ P) m) :
    280 ≤ cap ∧ p1 = scr ∧ p2 = scr + 40#64 ∧ p3 = scr + 80#64 ∧ p4 = scr + 120#64 ∧
    p5 = scr + 160#64 ∧ p6 = scr + 200#64 ∧ p7 = scr + 240#64 ∧
    (AcbCtxPtrs ctx pool st (scr + 280#64) (cap - 280) ⋆
      ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆ ArbSlot (scr + 120#64) ⋆
      ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆ ArbSlot (scr + 240#64) ⋆ P) m := by
  have hok7T : ok7 = true := by
    cases h : ok7
    · exfalso
      rcases h7F h with h6 | h0; rotate_left; exact h7nz h0
      rcases h6F h6 with h5 | h0; rotate_left; exact h6nz h0
      rcases h5F h5 with h4 | h0; rotate_left; exact h5nz h0
      rcases h4F h4 with h3 | h0; rotate_left; exact h4nz h0
      rcases h3F h3 with h2 | h0; rotate_left; exact h3nz h0
      rcases h2F h2 with h1 | h0; rotate_left; exact h2nz h0
      rcases h1F h1 with h0 | h0; cases h0; exact h1nz h0
    · rfl
  obtain ⟨hok6T, hp7, _⟩ := h7T hok7T; obtain ⟨hok5T, hp6, _⟩ := h6T hok6T
  obtain ⟨hok4T, hp5, _⟩ := h5T hok5T; obtain ⟨hok3T, hp4, _⟩ := h4T hok4T
  obtain ⟨hok2T, hp3, _⟩ := h3T hok3T; obtain ⟨hok1T, hp2, _⟩ := h2T hok2T
  obtain ⟨_, hp1, _⟩ := h1T hok1T
  obtain ⟨u7, h280Le, hu7Eq, hm7⟩ := ht7; have hu7 : u7 = 280 := hu7Eq hok7T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hp1
  subst hu7
  have hc := acb_carve7_arb (by framecalc using hm7 : (region scr 280 ⋆ _) m)
  exact ⟨h280Le, hp1, hp2, hp3, hp4, hp5, hp6, hp7, by unfold AcbCtxPtrs; framecalc using hc⟩

private theorem acb_div_repack_y_fail {mode : AcbBinMode} {s1 s2 s3 sF : PoolState}
    {res x y : BitVec 64} {vx vy : AcbVal} {Ry2 : PoolState → Mem 64 → Prop} {P : Mem 64 → Prop}
    {m : Mem 64} (he1 : s1.Extends sF) (he2 : s2.Extends sF) (he3 : s3.Extends sF)
    (hRyMono : ∀ {a b : PoolState} {F : Mem 64 → Prop} {m1 : Mem 64}, a.Extends b →
      (Ry2 a ⋆ F) m1 → (Ry2 b ⋆ F) m1)
    (hRyPack : ∀ {st' : PoolState} {F : Mem 64 → Prop} {m' : Mem 64},
      (AcbAt st' y vy ⋆ Ry2 st' ⋆ F) m' → (AcbBinPre mode st' res x y vx vy ⋆ F) m')
    (hm : (ArbAt s1 y vy.1 ⋆ ArbAt s2 (y + 40#64) vy.2 ⋆ Ry2 s3 ⋆ P) m) :
    (AcbBinFail mode sF res x y vx vy ⋆ P) m := by
  have cy1 := sep_mono (P' := ArbAt sF y vy.1) (fun _ h => ArbAt.mono he1 h)
    (by framecalc using hm : (ArbAt s1 y vy.1 ⋆ _) m)
  have cy2 := sep_mono (P' := ArbAt sF (y + 40#64) vy.2) (fun _ h => ArbAt.mono he2 h)
    (by framecalc using cy1 : (ArbAt s2 (y + 40#64) vy.2 ⋆ _) m)
  have cRy := hRyMono he3 (by framecalc using cy2 : (Ry2 s3 ⋆ _) m)
  have cyP := acbAt_pack (by framecalc using cRy :
    (ArbAt sF y vy.1 ⋆ ArbAt sF (y + 40#64) vy.2 ⋆ _) m)
  exact acbBinPre_to_fail (hRyPack (by framecalc using cyP))

private theorem acb_div_general_math {vx vy : AcbVal}
    {vc2 vd2 vden vt1 vt2 vnr vt3 vt4 vni vr1 vr2 : ArbVal}
    (hc2 : ∀ a : CReal, vy.1.contains a → vc2.contains (a * a))
    (hd2 : ∀ a : CReal, vy.2.contains a → vd2.contains (a * a))
    (hden : ∀ a b : CReal, vc2.contains a → vd2.contains b → vden.contains (a + b))
    (ht1 : ∀ a b : CReal, vx.1.contains a → vy.1.contains b → vt1.contains (a * b))
    (ht2 : ∀ a b : CReal, vx.2.contains a → vy.2.contains b → vt2.contains (a * b))
    (hnr : ∀ a b : CReal, vt1.contains a → vt2.contains b → vnr.contains (a + b))
    (ht3 : ∀ a b : CReal, vx.2.contains a → vy.1.contains b → vt3.contains (a * b))
    (ht4 : ∀ a b : CReal, vx.1.contains a → vy.2.contains b → vt4.contains (a * b))
    (hni : ∀ a b : CReal, vt3.contains a → vt4.contains b → vni.contains (a - b))
    (hvr1 : ∀ a b : CReal, vnr.contains a → vden.contains b → b ≠ 0 → vr1.contains (a / b))
    (hvr2 : ∀ a b : CReal, vni.contains a → vden.contains b → b ≠ 0 → vr2.contains (a / b)) :
    ∀ u v : CComplex, vx.contains u → vy.contains v → v ≠ (0, 0) →
      AcbVal.contains (cComplexDiv u v) (vr1, vr2) := by
  intro u v hu hv hvne
  have hn2ne := cComplex_normSq_ne_zero hvne
  have hdv := hden _ _ (hc2 v.1 hv.1) (hd2 v.2 hv.2)
  have hnrv := hnr _ _ (ht1 u.1 v.1 hu.1 hv.1) (ht2 u.2 v.2 hu.2 hv.2)
  have hniv := hni _ _ (ht3 u.2 v.1 hu.2 hv.1) (ht4 u.1 v.2 hu.1 hv.2)
  rw [cComplexDiv_general_eq]
  exact ⟨hvr1 _ _ hnrv hdv hn2ne, hvr2 _ _ hniv hdv hn2ne⟩

private theorem acb_div_fail_pack4 {mode : AcbBinMode} {s1 s2 s3 s4 sF : PoolState}
    {res x y p1 p2 p3 p4 : BitVec 64} {vx vy : AcbVal} {v1 v2 v3 v4 : ArbVal}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbAt s1 p1 v1 ⋆ ArbAt s2 p2 v2 ⋆ ArbAt s3 p3 v3 ⋆ ArbAt s4 p4 v4 ⋆
      AcbBinPre mode sF res x y vx vy ⋆ P) m) :
    (ArbSlot p1 ⋆ ArbSlot p2 ⋆ ArbSlot p3 ⋆ ArbSlot p4 ⋆
      AcbBinFail mode sF res x y vx vy ⋆ P) m := by
  have a := arbAt_to_slot_sep (by framecalc using hm : (ArbAt s1 p1 v1 ⋆ _) m)
  have b := arbAt_to_slot_sep (by framecalc using a : (ArbAt s2 p2 v2 ⋆ _) m)
  have c := arbAt_to_slot_sep (by framecalc using b : (ArbAt s3 p3 v3 ⋆ _) m)
  have d := arbAt_to_slot_sep (by framecalc using c : (ArbAt s4 p4 v4 ⋆ _) m)
  have e := acbBinPre_to_fail (by framecalc using d : (AcbBinPre mode sF res x y vx vy ⋆ _) m)
  framecalc using e

private theorem acb_div_fail_pack3 {mode : AcbBinMode} {s1 s2 s3 sF : PoolState}
    {res x y p1 p2 p3 : BitVec 64} {vx vy : AcbVal} {v1 v2 v3 : ArbVal}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbAt s1 p1 v1 ⋆ ArbAt s2 p2 v2 ⋆ ArbAt s3 p3 v3 ⋆
      AcbBinPre mode sF res x y vx vy ⋆ P) m) :
    (ArbSlot p1 ⋆ ArbSlot p2 ⋆ ArbSlot p3 ⋆ AcbBinFail mode sF res x y vx vy ⋆ P) m := by
  have a := arbAt_to_slot_sep (by framecalc using hm : (ArbAt s1 p1 v1 ⋆ _) m)
  have b := arbAt_to_slot_sep (by framecalc using a : (ArbAt s2 p2 v2 ⋆ _) m)
  have c := arbAt_to_slot_sep (by framecalc using b : (ArbAt s3 p3 v3 ⋆ _) m)
  have d := acbBinPre_to_fail (by framecalc using c : (AcbBinPre mode sF res x y vx vy ⋆ _) m)
  framecalc using d

private theorem acb_div_fail_pack2 {mode : AcbBinMode} {s1 s2 sF : PoolState}
    {res x y p1 p2 : BitVec 64} {vx vy : AcbVal} {v1 v2 : ArbVal}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbAt s1 p1 v1 ⋆ ArbAt s2 p2 v2 ⋆ AcbBinPre mode sF res x y vx vy ⋆ P) m) :
    (ArbSlot p1 ⋆ ArbSlot p2 ⋆ AcbBinFail mode sF res x y vx vy ⋆ P) m := by
  have a := arbAt_to_slot_sep (by framecalc using hm : (ArbAt s1 p1 v1 ⋆ _) m)
  have b := arbAt_to_slot_sep (by framecalc using a : (ArbAt s2 p2 v2 ⋆ _) m)
  have c := acbBinPre_to_fail (by framecalc using b : (AcbBinPre mode sF res x y vx vy ⋆ _) m)
  framecalc using c

private theorem acb_div_final_pair_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mode : AcbBinMode} {ctx pool scr res x y prec : BitVec 64} {cap : Nat}
    {st st9 : PoolState} {vx vy : AcbVal} {vden vnr vni : ArbVal} {R : Mem 64 → Prop}
    {mI : Mem 64}
    (hArbDiv : Γ.Has "arb_div" (arbBinaryDisjSpec (fun _ ry => ry ≠ 0) (· / ·)))
    (h280Le : 280 ≤ cap) (hcap : cap < 2 ^ 58)
    (hcapSub : cap - 280 < 2 ^ 58) (hposSub : 0 < (scr + 280#64).toNat)
    (hfitSub : (scr + 280#64).toNat + (cap - 280) < 2 ^ 64)
    (hwf9 : st9.Wf) (hExt09 : st.Extends st9)
    (hMath : ∀ vr1 vr2 : ArbVal,
      (∀ a b : CReal, vnr.contains a → vden.contains b → b ≠ 0 → vr1.contains (a / b)) →
      (∀ a b : CReal, vni.contains a → vden.contains b → b ≠ 0 → vr2.contains (a / b)) →
      ∀ u v : CComplex, vx.contains u → vy.contains v → v ≠ (0, 0) →
        AcbVal.contains (cComplexDiv u v) (vr1, vr2))
    (hIp : (AcbCtxPtrs ctx pool st9 (scr + 280#64) (cap - 280) ⋆
      ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆
      ArbAt st9 (scr + 200#64) vnr ⋆ ArbAt st9 (scr + 240#64) vni ⋆
      ArbAt st9 (scr + 80#64) vden ⋆ ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆
      ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆
      AcbBinRest mode st9 x y vx vy ⋆ R) mI)
    {Jcf : Cont []}
    (hJcf : ∀ mF, (∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (AcbCtxPtrs ctx pool stF (scr + 280#64) (cap - 280) ⋆
        ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆
        ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆
        ArbSlot (scr + 240#64) ⋆ AcbBinFail mode stF res x y vx vy ⋆ R) mF) → Jcf () mF)
    (hQ : ∀ (st' : PoolState) (vr : AcbVal) (m' : Mem 64), st'.Wf → st.Extends st' →
      (∀ u v : CComplex, vx.contains u → vy.contains v → v ≠ (0, 0) →
        vr.contains (cComplexDiv u v)) →
      (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbBinPost mode st' res x y vx vy vr ⋆ R) m' →
        Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div"
        (Arg.var ctx, Arg.var res, Arg.var (scr + 200#64), Arg.var (scr + 80#64),
          Arg.var prec, ()) fun r1 =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var r1.1, Arg.imm 0#64, ()) } fun c1 =>
          .jnz (Arg.var c1.1) (.jump Jcf ())
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var res, Arg.imm 40#64, ()) } fun r40 =>
              Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div"
                (Arg.var ctx, Arg.var r40.1, Arg.var (scr + 240#64), Arg.var (scr + 80#64),
                  Arg.var prec, ()) fun r2 =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                        args := (Arg.var r2.1, Arg.imm 0#64, ()) } fun c2 =>
                  .jnz (Arg.var c2.1) (.jump Jcf ())
                    (.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var ctx, Arg.imm 8#64, ()) } fun p8 =>
                      .store (t := i64) (Arg.var scr) (Arg.var p8.1)
                        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var ctx, Arg.imm 16#64, ()) } fun p16 =>
                          .store (t := i64) (Arg.var (BitVec.ofNat 64 cap)) (Arg.var p16.1)
                            (.ret (Arg.imm 1#64, ())))))) mI := by
  refine wp_call_spec hArbDiv ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scr + 280#64, cap - 280, st9, vnr, vden, _, hwf9, hcapSub, hposSub, hfitSub,
    by framecalc using hIp, fun _ st10 vr1 mJ _ hwf10 hExt10 =>
    ⟨fun h10 hvr1 hmJ => ?_, fun h0 hmJ => ?_⟩⟩
  · subst h10; fbranch hbad _h; · exact absurd hbad (by decide)
    have hExt010 := PoolState.Extends.trans hExt09 hExt10
    have hJni := sep_mono (P' := ArbAt st10 (scr + 240#64) vni) (fun _ h => ArbAt.mono hExt10 h)
      (by framecalc using hmJ : (ArbAt st9 (scr + 240#64) vni ⋆ _) mJ)
    wp_unfold
    refine wp_call_spec hArbDiv ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr + 280#64, cap - 280, st10, vni, vden, _, hwf10, hcapSub, hposSub, hfitSub,
      by framecalc using hJni, fun _ st11 vr2 mK _ hwf11 hExt11 =>
      ⟨fun h11 hvr2 hmK => ?_, fun h0 hmK => ?_⟩⟩
    · subst h11; fbranch hbad _h; · exact absurd hbad (by decide)
      wp_unfold
      have hK1 := sep_mono (P' := ArbAt st11 res vr1) (fun _ h => ArbAt.mono hExt11 h)
        (by framecalc using hmK : (ArbAt st10 res vr1 ⋆ _) mK)
      have hKrest := acbBinRest_mono (PoolState.Extends.trans hExt10 hExt11)
        (by framecalc using hK1 : (AcbBinRest mode st9 x y vx vy ⋆ _) mK)
      have hKresP := acbAt_pack (by framecalc using hKrest :
        (ArbAt st11 res vr1 ⋆ ArbAt st11 (res + 40#64) vr2 ⋆ _) mK)
      have s3 := arbAt_to_slot_sep (by framecalc using hKresP :
        (ArbAt st11 (scr + 80#64) vden ⋆ _) mK)
      have s6 := arbAt_to_slot_sep (by framecalc using s3 : (ArbAt st10 (scr + 200#64) vnr ⋆ _) mK)
      have s7 := arbAt_to_slot_sep (by framecalc using s6 : (ArbAt st11 (scr + 240#64) vni ⋆ _) mK)
      obtain ⟨hok1, hok2, hctx⟩ := acb_restore7_arb h280Le hcap (m := mK) (by framecalc using s7)
      exact ⟨hok1, hok2, hQ st11 (vr1, vr2) _ hwf11 (PoolState.Extends.trans hExt010 hExt11)
        (hMath vr1 vr2 hvr1 hvr2) (by dsimp only [AcbBinPost]; framecalc using hctx)⟩
    · subst h0; fbranch _h hbad
      · wp_unfold
        have hK1 := arbAt_to_slot_sep (by framecalc using hmK : (ArbAt st10 res vr1 ⋆ _) mK)
        have hKrest := acbBinRest_mono (PoolState.Extends.trans hExt10 hExt11)
          (by framecalc using hK1 : (AcbBinRest mode st9 x y vx vy ⋆ _) mK)
        have hKresS := acbSlot_pack (by framecalc using hKrest :
          (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆ _) mK)
        have s3 := arbAt_to_slot_sep (by framecalc using hKresS :
          (ArbAt st11 (scr + 80#64) vden ⋆ _) mK)
        have s6 := arbAt_to_slot_sep (by framecalc using s3 :
          (ArbAt st10 (scr + 200#64) vnr ⋆ _) mK)
        have s7 := arbAt_to_slot_sep (by framecalc using s6 :
          (ArbAt st11 (scr + 240#64) vni ⋆ _) mK)
        exact hJcf mK ⟨st11, hwf11, PoolState.Extends.trans hExt010 hExt11,
          by unfold AcbBinFail; framecalc using s7⟩
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      have hJrest := acbBinRest_mono hExt10 (by framecalc using hmJ :
        (AcbBinRest mode st9 x y vx vy ⋆ _) mJ)
      have hJresS := acbSlot_pack (by framecalc using hJrest :
        (ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆ _) mJ)
      have s3 := arbAt_to_slot_sep (by framecalc using hJresS :
        (ArbAt st10 (scr + 80#64) vden ⋆ _) mJ)
      have s6 := arbAt_to_slot_sep (by framecalc using s3 :
        (ArbAt st10 (scr + 200#64) vnr ⋆ _) mJ)
      have s7 := arbAt_to_slot_sep (by framecalc using s6 :
        (ArbAt st9 (scr + 240#64) vni ⋆ _) mJ)
      exact hJcf mJ ⟨st10, hwf10, PoolState.Extends.trans hExt09 hExt10,
        by unfold AcbBinFail; framecalc using s7⟩
    · exact absurd rfl hbad

theorem acb_div_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbCz : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndeterminateFullSpec)
    (hAcbReal : Γ.Has "acb_is_real" acbIsRealFullSpec)
    (hArbSet : Γ.Has "arb_set" arbSetDisjSpec)
    (hArbSqr : Γ.Has "arb_sqr" arbSqrSpec)
    (hArbMul : Γ.Has "arb_mul" AcbArbDeps.arbMulFullSpec)
    (hArbAdd : Γ.Has "arb_add" (arbBinaryDisjSpec (fun _ _ => True) (· + ·)))
    (hArbSub : Γ.Has "arb_sub" (arbBinaryDisjSpec (fun _ _ => True) (· - ·)))
    (hArbDiv : Γ.Has "arb_div" AcbArbDeps.arbDivFullSpec) :
    ∀ xs m Q X, acbDivFullSpec xs m Q X → Func.wp Γ acb_div.body xs m Q X := by
  refine acb_bin_spec_of_core fun mode ctx pool scr res x y prec cap st vx vy R m Q X
      hwfM hwf hcap hpos hfit hm hQ => ?_
  dsimp only [Func.wp, acb_div, acb_div_body]
  refine wp_join0_same True ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    have hf := acbBinPre_to_fail (by framecalc using hm : (AcbBinPre mode st res x y vx vy ⋆ _) m)
    unfold AcbBinFail at hf
    refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbBinRest mode st x y vx vy ⋆ R, hwf,
      by framecalc using hf, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.indet, .indet) m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fun _ _ _ _ _ => acbVal_contains_indet _) (by unfold AcbBinPost; framecalc using hm1)
  intro Jind hJind
  obtain ⟨Rx, hmx, _, _⟩ := acbBinPre_extract_x hwfM (by framecalc using hm :
    (AcbBinPre mode st res x y vx vy ⋆ _) m)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, Rx st ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmx, ?_⟩
  dsimp only; fbranch _hx0 _hxNz; · wp_unfold; exact hJind trivial
  obtain ⟨Ry, hmy, hRyMono, hRyPack⟩ := acbBinPre_extract_y hwfM (by framecalc using hm :
    (AcbBinPre mode st res x y vx vy ⋆ _) m)
  refine wp_call_spec hAcbFin ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, Ry st ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmy, ?_⟩
  dsimp only; fbranch _hy0 _hyNz; · wp_unfold; exact hJind trivial
  wp_unfold
  refine ⟨pool, acbCtxPtrs_load_pool (by framecalc using hm), ?_⟩
  refine wp_call_spec hAcbCz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, cell64 ctx pool ⋆ cell64 (ctx + 8#64) scr ⋆
    cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆ region scr cap ⋆ Ry st ⋆ R, hwf,
    by unfold AcbCtxPtrs at hmy; framecalc using hmy, fun _ _ _ => ?_⟩
  dsimp only; fbranch _hczNz _hczZ; · wp_unfold; exact hJind trivial
  refine wp_call_spec hAcbReal ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, Ry st ⋆ AcbCtxPtrs ctx pool st scr cap ⋆ R, hwf, by framecalc using hmy, ?_⟩
  dsimp only
  fbranch hrealNz _hrealZ
  · have hreal : vy.isReal = true := bool_true_of_ite64_ne_zero hrealNz
    wp_unfold
    refine ⟨scr, acbCtxPtrs_load_scr (by framecalc using hm), BitVec.ofNat 64 cap,
      acbCtxPtrs_load_cap (by framecalc using hm), ?_⟩
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr, cap, BiPool.At pool st ⋆ AcbBinPre mode st res x y vx vy ⋆ R,
      hcap, hpos, hfit, by unfold AcbCtxPtrs at hm; framecalc using hm, fun yr m1 hyr => ?_⟩
    dsimp only
    have hal : (((if BitVec.toNat (40 : BitVec 64) = 0 then 8 else BitVec.toNat (40 : BitVec 64)) +
        7) / 8) * 8 = 40 := by decide
    rw [hal] at hyr
    rcases hyr with ⟨rfl, hm1⟩ | ⟨hyrEq, hyrNz, h40Le, hm1⟩
    · fbranch _h hbad
      · wp_unfold
        have hf := acbBinPre_to_fail (by framecalc using hm1 : (AcbBinPre mode st res x y vx vy ⋆
          _) m1)
        exact (hQ 0#64 st (.indet, .indet) m1 (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
          (by unfold AcbCtxPtrs; framecalc using hf)
      · exact absurd rfl hbad
    · rcases hyrEq.symm with rfl
      fbranch hbad _h; · exact absurd hbad hyrNz
      obtain ⟨hcapSub, hposSub, hfitSub⟩ := acbCtxPtrs_sub_bounds hcap hpos hfit h40Le
      have hm1s : (AcbCtxPtrs ctx pool st (scr + 40#64) (cap - 40) ⋆ ArbSlot scr ⋆
          AcbBinPre mode st res x y vx vy ⋆ R) m1 := by
        have h1 := sep_mono (P' := ArbSlot scr) (fun _ h => region40_to_arbSlot h)
          (by framecalc using hm1 : (region scr 40 ⋆ _) m1)
        unfold AcbCtxPtrs; framecalc using h1
      obtain ⟨Ry1, hm1y, _, hRy1Pack⟩ := acbBinPre_extract_y hwfM
        (by framecalc using hm1s : (AcbBinPre mode st res x y vx vy ⋆ _) m1)
      have hm1yu := acbAt_unpack (by framecalc using hm1y : (AcbAt st y vy ⋆ _) m1)
      refine wp_call_spec hArbSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, vy.1, _, hwf, by framecalc using hm1yu, fun m2 hm2 => ?_⟩
      dsimp only
      have hm2p : (AcbCtxPtrs ctx pool st (scr + 40#64) (cap - 40) ⋆ ArbAt st scr vy.1 ⋆
          AcbBinPre mode st res x y vx vy ⋆ R) m2 := by
        have hyP := acbAt_pack (by framecalc using hm2 : (ArbAt st y vy.1 ⋆
          ArbAt st (y + 40#64) vy.2 ⋆ _) m2)
        have hbp := hRy1Pack (m' := m2) (by framecalc using hyP)
        framecalc using hbp
      obtain ⟨hwfD, Extra, hm2d, hExMono, hExPost, hExFail⟩ := acbBinPre_for_div_real hwfM
        (by framecalc using hm2p : (AcbBinPre mode st res x y vx vy ⋆ _) m2)
      let dmode : AcbUnMode := divDMode mode
      have hwfD2 : dmode.wf (res + 40#64) (x + 40#64) := by
        cases mode <;> dsimp only [dmode, divDMode, AcbUnMode.wf] <;>
          dsimp only [AcbBinMode.wf] at hwfM <;>
          first | trivial | exact congrArg (· + 40#64) hwfM | exact congrArg (· + 40#64) hwfM.1
      fjoin_vars (inv := fun ok mF => ∃ (stF : PoolState) (vr : AcbVal),
          (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
          (ok = 1#64 → (∀ u v : CComplex, vx.contains u → vy.contains v → v ≠ (0, 0) →
              vr.contains (cComplexDiv u v)) ∧
            (AcbCtxPtrs ctx pool stF (scr + 40#64) (cap - 40) ⋆ ArbSlot scr ⋆
              AcbBinPost mode stF res x y vx vy vr ⋆ R) mF) ∧
          (ok = 0#64 →
            (AcbCtxPtrs ctx pool stF (scr + 40#64) (cap - 40) ⋆ ArbSlot scr ⋆
              AcbBinFail mode stF res x y vx vy ⋆ R) mF))
      · rintro ⟨stF, vr, hok, hwfF, hExtF, h1F, h0F⟩; wp_unfold
        rcases hok with rfl | rfl
        · have hm0 := h0F rfl
          obtain ⟨hok1, hok2, hctx⟩ :=
            acb_restore1_arb h40Le hcap (m := mF) (by framecalc using hm0)
          exact ⟨hok1, hok2, (hQ 0#64 stF vr _ (Or.inl rfl) hwfF hExtF).2 rfl
            (by framecalc using hctx)⟩
        · obtain ⟨hvr, hmOk⟩ := h1F rfl
          obtain ⟨hok1, hok2, hctx⟩ :=
            acb_restore1_arb h40Le hcap (m := mF) (by framecalc using hmOk)
          exact ⟨hok1, hok2, (hQ 1#64 stF vr _ (Or.inr rfl) hwfF hExtF).1 rfl hvr
            (by framecalc using hctx)⟩
      · have hm2u := acb_div_dmode_unpack (dmode := dmode)
          (by framecalc using hm2d : (AcbUnPre dmode st res x vx ⋆ _) m2)
        refine wp_call_arbDiv_unMode (dmode := dmode) (vx := vx.1) (vy := vy.1)
          hArbDiv hwf hcapSub hposSub hfitSub hwfD
          (by framecalc using hm2u) fun _ st1 vr1 m3 _ hwf1 hExt1 =>
          ⟨fun h1 hvr1 hm3 => ?_, fun h0 hm3 => ?_⟩
        · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
          have hm3e := hExMono hExt1 (by framecalc using hm3 : (Extra st ⋆ _) m3)
          have hm3p := acb_div_dmode_step (dmode := dmode) hExt1 (m := m3)
            (by framecalc using hm3e)
          wp_unfold
          refine wp_call_arbDiv_unMode (dmode := dmode) (vx := vx.2) (vy := vy.1)
            hArbDiv hwf1 hcapSub hposSub hfitSub hwfD2
            (by framecalc using hm3p) fun _ st2 vr2 m4 _ hwf2 hExt2 =>
            ⟨fun h2 hvr2 hm4 => ?_, fun h0 hm4 => ?_⟩
          · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
            wp_unfold
            have hExt02 := PoolState.Extends.trans hExt1 hExt2
            have hm4e := hExMono hExt2 (by framecalc using hm4 : (Extra st1 ⋆ _) m4)
            have hm4s := arbAt_to_slot_sep (by framecalc using hm4e : (ArbAt st2 scr vy.1 ⋆ _) m4)
            have hm4u := acb_div_dmode_post (dmode := dmode) hExt2 (m := m4)
              (by framecalc using hm4s)
            have hm4b := hExPost (m1 := m4) (by framecalc using hm4u)
            refine hJ 1#64 m4 ⟨st2, (vr1, vr2), Or.inr rfl, hwf2, hExt02,
              fun _ => ⟨fun u v hu hv hvne => ?_, by framecalc using hm4b⟩,
              fun h => absurd h (by decide)⟩
            have hv2 : v.2 = 0 := acbVal_im_eq_zero_of_isReal hreal hv
            have hv1ne : v.1 ≠ 0 := fun h0 => hvne (Prod.ext h0 hv2)
            rw [show v = (v.1, 0) from Prod.ext rfl hv2, cComplexDiv_real_eq hv1ne]
            exact ⟨hvr1 u.1 v.1 hu.1 hv.1 hv1ne, hvr2 u.2 v.1 hu.2 hv.1 hv1ne⟩
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hExt02 := PoolState.Extends.trans hExt1 hExt2
              have hm4e := hExMono hExt2 (by framecalc using hm4 : (Extra st1 ⋆ _) m4)
              have hm4s := arbAt_to_slot_sep (by framecalc using hm4e : (ArbAt st2 scr vy.1 ⋆ _) m4)
              have hm4u := acb_div_dmode_fail2 (dmode := dmode) hExt2 (m := m4)
                (by framecalc using hm4s)
              have hm4f := hExFail (m1 := m4) (by framecalc using hm4u)
              exact hJ 0#64 m4 ⟨st2, (.indet, .indet), Or.inl rfl, hwf2, hExt02,
                fun h => absurd h (by decide), fun _ => by framecalc using hm4f⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hm3e := hExMono hExt1 (by framecalc using hm3 : (Extra st ⋆ _) m3)
            have hm3s := arbAt_to_slot_sep (by framecalc using hm3e : (ArbAt st1 scr vy.1 ⋆ _) m3)
            have hm3u := acb_div_dmode_fail1 (dmode := dmode) hExt1 (m := m3)
              (by framecalc using hm3s)
            have hm3f := hExFail (m1 := m3) (by framecalc using hm3u)
            exact hJ 0#64 m3 ⟨st1, (.indet, .indet), Or.inl rfl, hwf1, hExt1,
              fun h => absurd h (by decide), fun _ => by framecalc using hm3f⟩
          · exact absurd rfl hbad
  -- General path: allocate 7 `arb_t`s (`c2, d2, den, t1, t2, nr, ni`)
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (by framecalc using hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (by framecalc using hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ (AcbBinPre mode st res x y vx vy ⋆ R))
    (by unfold AcbCtxPtrs at hm; framecalc using hm)
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht0 fun c2 ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht1 fun d2 ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht2 fun den ok3 m3 h3T h3F ht3 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht3 fun t1 ok4 m4 h4T h4F ht4 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht4 fun t2 ok5 m5 h5T h5F ht5 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht5 fun nr ok6 m6 h6T h6F ht6 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 40) (by decide) (by decide) (by decide)
    ht6 fun ni ok7 m7 h7T h7F ht7 => ?_
  refine wp_join0_same (ok7 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap ht7
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m7) (by framecalc using hmF)
    have hf := acbBinPre_to_fail (by framecalc using hctx :
      (AcbBinPre mode st res x y vx vy ⋆ _)
        (storeMem (storeMem m7 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap)))
    exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hf)⟩
  intro Jaf hJaf
  fbranch h1z h1nz
  · wp_unfold; exact hJaf (by
      cases ok7; rfl
      exact absurd h1z (h1T (h2T (h3T (h4T (h5T (h6T (h7T rfl).1).1).1).1).1).1).2.2)
  fbranch h2z h2nz
  · wp_unfold; exact hJaf
      (by cases ok7; rfl; exact absurd h2z (h2T (h3T (h4T (h5T (h6T (h7T rfl).1).1).1).1).1).2.2)
  fbranch h3z h3nz
  · wp_unfold; exact hJaf
      (by cases ok7; rfl; exact absurd h3z (h3T (h4T (h5T (h6T (h7T rfl).1).1).1).1).2.2)
  fbranch h4z h4nz
  · wp_unfold; exact hJaf
      (by cases ok7; rfl; exact absurd h4z (h4T (h5T (h6T (h7T rfl).1).1).1).2.2)
  fbranch h5z h5nz
  · wp_unfold; exact hJaf (by cases ok7; rfl; exact absurd h5z (h5T (h6T (h7T rfl).1).1).2.2)
  fbranch h6z h6nz
  · wp_unfold; exact hJaf (by cases ok7; rfl; exact absurd h6z (h6T (h7T rfl).1).2.2)
  fbranch h7z h7nz
  · wp_unfold; exact hJaf (by cases ok7; rfl; exact absurd h7z (h7T rfl).2.2)
  obtain ⟨h280Le, h1eq, rfl, rfl, rfl, rfl, rfl, rfl, hm7c⟩ :=
    acb_alloc7_arb_carve h1T h1F h2T h2F h3T h3F h4T h4F h5T h5F h6T h6F h7T h7F
      h1nz h2nz h3nz h4nz h5nz h6nz h7nz ht7
  rcases h1eq.symm with rfl
  obtain ⟨hcapSub, hposSub, hfitSub⟩ := acbCtxPtrs_sub_bounds hcap hpos hfit h280Le
  wp_unfold
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (AcbCtxPtrs ctx pool stF (scr + 280#64) (cap - 280) ⋆
        ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbSlot (scr + 80#64) ⋆ ArbSlot (scr + 120#64) ⋆
        ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆ ArbSlot (scr + 240#64) ⋆
        AcbBinFail mode stF res x y vx vy ⋆ R) mF) ?_ ?_
  · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hok1, hok2, hctx⟩ := acb_restore7_arb h280Le hcap (m := mF) (by framecalc using hmF)
    exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
      (by framecalc using hctx)⟩
  intro Jcf hJcf
  obtain ⟨Ry2, hm7y, hRy2Mono, hRy2Pack⟩ := acbBinPre_extract_y hwfM
    (by framecalc using hm7c : (AcbBinPre mode st res x y vx vy ⋆ _) m7)
  have hm7yu := acbAt_unpack (by framecalc using hm7y : (AcbAt st y vy ⋆ _) m7)
  refine wp_call_spec hArbSqr ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scr + 280#64, cap - 280, st, vy.1, _, hwf, hcapSub, hposSub, hfitSub,
    by framecalc using hm7yu, fun _ st1 vc2 mA _ hwf1 hExt1 => ⟨fun h1 hc2 hmA => ?_, fun h0 hmA =>
      ?_⟩⟩
  · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
    have hAy2 := sep_mono (P' := ArbAt st1 (y + 40#64) vy.2) (fun _ h => ArbAt.mono hExt1 h)
      (by framecalc using hmA : (ArbAt st (y + 40#64) vy.2 ⋆ _) mA)
    wp_unfold
    refine wp_call_spec hArbSqr ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scr + 280#64, cap - 280, st1, vy.2, _, hwf1, hcapSub, hposSub, hfitSub,
      by framecalc using hAy2, fun _ st2 vd2 mB _ hwf2 hExt2 => ⟨fun h2 hd2 hmB => ?_, fun h0 hmB =>
        ?_⟩⟩
    · subst h2; fbranch hbad _h; · exact absurd hbad (by decide)
      have hExt02 := PoolState.Extends.trans hExt1 hExt2
      have hBc2 := sep_mono (P' := ArbAt st2 scr vc2) (fun _ h => ArbAt.mono hExt2 h)
        (by framecalc using hmB : (ArbAt st1 scr vc2 ⋆ _) mB)
      refine wp_call_spec hArbAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 280#64, cap - 280, st2, vc2, vd2, _, hwf2, hcapSub, hposSub, hfitSub,
        by framecalc using hBc2, fun _ st3 vden mC _ hwf3 hExt3 => ⟨fun h3 hden hmC => ?_,
          fun h0 hmC => ?_⟩⟩
      · subst h3; fbranch hbad _h; · exact absurd hbad (by decide)
        have hExt03 := PoolState.Extends.trans hExt02 hExt3
        have hCp : (AcbCtxPtrs ctx pool st3 (scr + 280#64) (cap - 280) ⋆
            ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆ ArbAt st3 (scr + 80#64) vden ⋆
            ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ ArbSlot (scr + 200#64) ⋆
            ArbSlot (scr + 240#64) ⋆ AcbBinPre mode st3 res x y vx vy ⋆ R) mC := by
          have c1 := arbAt_to_slot_sep (by framecalc using hmC : (ArbAt st3 scr vc2 ⋆ _) mC)
          have c2 := arbAt_to_slot_sep (by framecalc using c1 : (ArbAt st3 (scr + 40#64) vd2 ⋆
            _) mC)
          have cy1 := sep_mono (P' := ArbAt st3 y vy.1)
            (fun _ h => ArbAt.mono (PoolState.Extends.trans hExt2 hExt3) h)
            (by framecalc using c2 : (ArbAt st1 y vy.1 ⋆ _) mC)
          have cy2 := sep_mono (P' := ArbAt st3 (y + 40#64) vy.2) (fun _ h => ArbAt.mono hExt3 h)
            (by framecalc using cy1 : (ArbAt st2 (y + 40#64) vy.2 ⋆ _) mC)
          have cRy := hRy2Mono hExt03 (by framecalc using cy2 : (Ry2 st ⋆ _) mC)
          have cyP := acbAt_pack (by framecalc using cRy : (ArbAt st3 y vy.1 ⋆
            ArbAt st3 (y + 40#64) vy.2 ⋆ _) mC)
          have cbp := hRy2Pack (m' := mC) (by framecalc using cyP)
          framecalc using cbp
        refine wp_call_arbMul_from_acbBin false false hArbMul hwf3 hcapSub hposSub hfitSub hwfM
          (by framecalc using hCp) fun _ st4 vt1 mD _ hwf4 hExt4 => ⟨fun h4 ht1 hmD => ?_,
            fun h0 hmD => ?_⟩
        · subst h4; fbranch hbad _h; · exact absurd hbad (by decide)
          have hExt04 := PoolState.Extends.trans hExt03 hExt4
          wp_unfold
          refine wp_call_arbMul_from_acbBin true true hArbMul hwf4 hcapSub hposSub hfitSub hwfM
            (by framecalc using hmD) fun _ st5 vt2 mE _ hwf5 hExt5 => ⟨fun h5 ht2 hmE => ?_,
              fun h0 hmE => ?_⟩
          · subst h5; fbranch hbad _h; · exact absurd hbad (by decide)
            have hExt05 := PoolState.Extends.trans hExt04 hExt5
            have hEt1 := sep_mono (P' := ArbAt st5 (scr + 120#64) vt1) (fun _ h =>
              ArbAt.mono hExt5 h)
              (by framecalc using hmE : (ArbAt st4 (scr + 120#64) vt1 ⋆ _) mE)
            refine wp_call_spec hArbAdd ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, scr + 280#64, cap - 280, st5, vt1, vt2, _, hwf5, hcapSub, hposSub,
              hfitSub,
              by framecalc using hEt1, fun _ st6 vnr mF _ hwf6 hExt6 => ⟨fun h6 hnr hmF => ?_,
                fun h0 hmF => ?_⟩⟩
            · subst h6; fbranch hbad _h; · exact absurd hbad (by decide)
              have hExt06 := PoolState.Extends.trans hExt05 hExt6
              have hFp : (AcbCtxPtrs ctx pool st6 (scr + 280#64) (cap - 280) ⋆
                  ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆ ArbAt st6 (scr + 200#64) vnr ⋆
                  ArbAt st3 (scr + 80#64) vden ⋆ ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆
                  ArbSlot (scr + 240#64) ⋆ AcbBinPre mode st6 res x y vx vy ⋆ R) mF := by
                have f1 := arbAt_to_slot_sep (by framecalc using hmF :
                  (ArbAt st6 (scr + 120#64) vt1 ⋆ _) mF)
                have f2 := arbAt_to_slot_sep (by framecalc using f1 :
                  (ArbAt st6 (scr + 160#64) vt2 ⋆ _) mF)
                have f3 := acbBinPre_mono hExt6 (by framecalc using f2 :
                  (AcbBinPre mode st5 res x y vx vy ⋆ _) mF)
                framecalc using f3
              wp_unfold
              refine wp_call_arbMul_from_acbBin true false hArbMul hwf6 hcapSub hposSub hfitSub hwfM
                (by framecalc using hFp) fun _ st7 vt3 mG _ hwf7 hExt7 => ⟨fun h7 ht3 hmG => ?_,
                  fun h0 hmG => ?_⟩
              · subst h7; fbranch hbad _h; · exact absurd hbad (by decide)
                have hExt07 := PoolState.Extends.trans hExt06 hExt7
                wp_unfold
                refine wp_call_arbMul_from_acbBin false true hArbMul hwf7 hcapSub hposSub hfitSub
                  hwfM
                  (by framecalc using hmG) fun _ st8 vt4 mH _ hwf8 hExt8 => ⟨fun h8 ht4 hmH => ?_,
                    fun h0 hmH => ?_⟩
                · subst h8; fbranch hbad _h; · exact absurd hbad (by decide)
                  have hExt08 := PoolState.Extends.trans hExt07 hExt8
                  have hHt3 := sep_mono (P' := ArbAt st8 (scr + 120#64) vt3) (fun _ h =>
                    ArbAt.mono hExt8 h)
                    (by framecalc using hmH : (ArbAt st7 (scr + 120#64) vt3 ⋆ _) mH)
                  refine wp_call_spec hArbSub ?_; dsimp only [vals, Arg.val]
                  refine ⟨pool, scr + 280#64, cap - 280, st8, vt3, vt4, _, hwf8, hcapSub, hposSub,
                    hfitSub,
                    by framecalc using hHt3, fun _ st9 vni mI _ hwf9 hExt9 => ⟨fun h9 hni hmI => ?_,
                      fun h0 hmI => ?_⟩⟩
                  · subst h9; fbranch hbad _h; · exact absurd hbad (by decide)
                    have hExt09 := PoolState.Extends.trans hExt08 hExt9
                    have hExt39 := PoolState.Extends.trans hExt4 (PoolState.Extends.trans hExt5
                      (PoolState.Extends.trans hExt6 (PoolState.Extends.trans hExt7
                        (PoolState.Extends.trans hExt8 hExt9))))
                    have hExt69 :=
                      PoolState.Extends.trans hExt7 (PoolState.Extends.trans hExt8 hExt9)
                    have hIp : (AcbCtxPtrs ctx pool st9 (scr + 280#64) (cap - 280) ⋆
                        ArbSlot res ⋆ ArbSlot (res + 40#64) ⋆
                        ArbAt st9 (scr + 200#64) vnr ⋆ ArbAt st9 (scr + 240#64) vni ⋆
                        ArbAt st9 (scr + 80#64) vden ⋆ ArbSlot scr ⋆ ArbSlot (scr + 40#64) ⋆
                        ArbSlot (scr + 120#64) ⋆ ArbSlot (scr + 160#64) ⋆
                        AcbBinRest mode st9 x y vx vy ⋆ R) mI := by
                      have i1 := arbAt_to_slot_sep (by framecalc using hmI :
                        (ArbAt st9 (scr + 120#64) vt3 ⋆ _) mI)
                      have i2 := arbAt_to_slot_sep (by framecalc using i1 :
                        (ArbAt st9 (scr + 160#64) vt4 ⋆ _) mI)
                      have i3 := sep_mono (P' := ArbAt st9 (scr + 80#64) vden) (fun _ h =>
                        ArbAt.mono hExt39 h)
                        (by framecalc using i2 : (ArbAt st3 (scr + 80#64) vden ⋆ _) mI)
                      have i4 := sep_mono (P' := ArbAt st9 (scr + 200#64) vnr) (fun _ h =>
                        ArbAt.mono hExt69 h)
                        (by framecalc using i3 : (ArbAt st6 (scr + 200#64) vnr ⋆ _) mI)
                      have i5 := acbBinPre_to_fail (acbBinPre_mono hExt9 (by framecalc using i4 :
                        (AcbBinPre mode st8 res x y vx vy ⋆ _) mI))
                      unfold AcbBinFail at i5
                      have i6 := acbSlot_unpack (by framecalc using i5 : (AcbSlot res ⋆ _) mI)
                      framecalc using i6
                    exact acb_div_final_pair_wp (hArbDiv.of_le Spec.le_or_left) h280Le hcap hcapSub
                      hposSub hfitSub hwf9 hExt09
                      (fun vr1 vr2 hvr1 hvr2 => acb_div_general_math
                        (fun a ha => hc2 a ha trivial) (fun a ha => hd2 a ha trivial)
                        (fun a b ha hb => hden a b ha hb trivial) ht1 ht2
                        (fun a b ha hb => hnr a b ha hb trivial) ht3 ht4
                        (fun a b ha hb => hni a b ha hb trivial) hvr1 hvr2)
                      hIp hJcf (fun st' vr' m' hwf' hExt' hc hm' =>
                        (hQ 1#64 st' vr' m' (Or.inr rfl) hwf' hExt').1 rfl hc hm')
                  · subst h0; fbranch _h hbad
                    · wp_unfold
                      have hpre := acbBinPre_mono hExt9 (by framecalc using hmI :
                        (AcbBinPre mode st8 res x y vx vy ⋆ _) mI)
                      have hf := acb_div_fail_pack4 (m := mI) (p1 := scr + 80#64)
                        (p2 := scr + 120#64) (p3 := scr + 160#64) (p4 := scr + 200#64)
                        (by framecalc using hpre)
                      exact hJcf mI ⟨st9, hwf9, PoolState.Extends.trans hExt08 hExt9,
                        by framecalc using hf⟩
                    · exact absurd rfl hbad
                · subst h0; fbranch _h hbad
                  · wp_unfold
                    have hf := acb_div_fail_pack3 (m := mH) (p1 := scr + 80#64)
                      (p2 := scr + 120#64) (p3 := scr + 200#64) (by framecalc using hmH)
                    exact hJcf mH ⟨st8, hwf8, PoolState.Extends.trans hExt07 hExt8,
                      by framecalc using hf⟩
                  · exact absurd rfl hbad
              · subst h0; fbranch _h hbad
                · wp_unfold
                  have hf := acb_div_fail_pack2 (m := mG) (p1 := scr + 80#64)
                    (p2 := scr + 200#64) (by framecalc using hmG)
                  exact hJcf mG ⟨st7, hwf7, PoolState.Extends.trans hExt06 hExt7,
                    by framecalc using hf⟩
                · exact absurd rfl hbad
            · subst h0; fbranch _h hbad
              · wp_unfold
                have hpre := acbBinPre_mono hExt6 (by framecalc using hmF :
                  (AcbBinPre mode st5 res x y vx vy ⋆ _) mF)
                have hf := acb_div_fail_pack3 (m := mF) (p1 := scr + 80#64)
                  (p2 := scr + 120#64) (p3 := scr + 160#64) (by framecalc using hpre)
                exact hJcf mF ⟨st6, hwf6, PoolState.Extends.trans hExt05 hExt6,
                  by framecalc using hf⟩
              · exact absurd rfl hbad
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hf := acb_div_fail_pack2 (m := mE) (p1 := scr + 80#64)
                (p2 := scr + 120#64) (by framecalc using hmE)
              exact hJcf mE ⟨st5, hwf5, PoolState.Extends.trans hExt04 hExt5,
                by framecalc using hf⟩
            · exact absurd rfl hbad
        · subst h0; fbranch _h hbad
          · wp_unfold
            have d1 := arbAt_to_slot_sep (by framecalc using hmD : (ArbAt st3 (scr + 80#64) vden ⋆
              _) mD)
            have d2 := acbBinPre_to_fail (by framecalc using d1 :
              (AcbBinPre mode st4 res x y vx vy ⋆ _) mD)
            exact hJcf mD ⟨st4, hwf4, PoolState.Extends.trans hExt03 hExt4, by framecalc using d2⟩
          · exact absurd rfl hbad
      · subst h0; fbranch _h hbad
        · wp_unfold
          have c1 := arbAt_to_slot_sep (by framecalc using hmC : (ArbAt st3 scr vc2 ⋆ _) mC)
          have c2 := arbAt_to_slot_sep (by framecalc using c1 : (ArbAt st3 (scr + 40#64) vd2 ⋆
            _) mC)
          have cbp := acb_div_repack_y_fail (m := mC) (PoolState.Extends.trans hExt2 hExt3) hExt3
            (PoolState.Extends.trans hExt02 hExt3) hRy2Mono hRy2Pack (by framecalc using c2)
          exact hJcf mC ⟨st3, hwf3, PoolState.Extends.trans hExt02 hExt3, by framecalc using cbp⟩
        · exact absurd rfl hbad
    · subst h0; fbranch _h hbad
      · wp_unfold
        have b1 := arbAt_to_slot_sep (by framecalc using hmB : (ArbAt st1 scr vc2 ⋆ _) mB)
        have bbp := acb_div_repack_y_fail (m := mB) hExt2 (PoolState.Extends.refl st2)
          (PoolState.Extends.trans hExt1 hExt2) hRy2Mono hRy2Pack (by framecalc using b1)
        exact hJcf mB ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2, by framecalc using bbp⟩
      · exact absurd rfl hbad
  · subst h0; fbranch _h hbad
    · wp_unfold
      have abp := acb_div_repack_y_fail (m := mA) (PoolState.Extends.refl st1) hExt1 hExt1
        hRy2Mono hRy2Pack (by framecalc using hmA)
      exact hJcf mA ⟨st1, hwf1, hExt1, by framecalc using abp⟩
    · exact absurd rfl hbad

/-! ## 5. `acb_pow_ui_wp` (Fn 23, Aliasing-Safe) -/

private theorem acb_pow_ui_core_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbOne : Γ.Has "acb_one" acbOneFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndeterminateFullSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetDisjSpec)
    (hAcbMul : Γ.Has "acb_mul" acbMulFullSpec)
    (hAcbRnd : Γ.Has "acb_set_round" (acbUnaryDisjFullSpec (fun _ => True) id))
    (mode : AcbUnMode) (ctx pool scr res z e prec : BitVec 64) (cap : Nat)
    (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hwfM : mode.wf res z) (hwf : st.Wf) (hcap : cap < 2 ^ 58)
    (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnPre mode st res z vz ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (∀ w : CComplex, vz.contains w → vr.contains (cComplexPow w e.toNat)) →
        (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnPost mode st' res z vz vr ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (AcbCtxPtrs ctx pool st' scr cap ⋆ AcbUnFail mode st' res z vz ⋆ R) m' →
          Q (0#64, ()) m')) :
    Func.wp Γ acb_pow_ui.body (ctx, res, z, e, prec, ()) m Q X := by
  dsimp only [Func.wp, acb_pow_ui, acb_pow_ui_body]
  fbranch he0 heNz
  · have heN : e.toNat = 0 := bv64_eq_zero_toNat he0
    have hf := acbUnPre_to_fail (by framecalc using hm : (AcbUnPre mode st res z vz ⋆ _) m)
    unfold AcbUnFail at hf
    refine wp_call_spec hAcbOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st, AcbCtxPtrs ctx pool st scr cap ⋆ AcbUnRest mode st z vz ⋆ R, hwf,
      by framecalc using hf, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    exact (hQ 1#64 st (.ball (RatBall.point 1), .ball (RatBall.point 0)) m1 (Or.inr rfl) hwf
      (PoolState.Extends.refl st)).1 rfl
      (fun w _ => by rw [heN, cComplexPow_zero]; exact acbVal_contains_one_point)
      (by unfold AcbUnPost; framecalc using hm1)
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
      (fun _ _ => acbVal_contains_indet _) (by unfold AcbUnPost; framecalc using hm1)
  wp_unfold
  refine ⟨scr, acbCtxPtrs_load_scr (by framecalc using hm), BitVec.ofNat 64 cap,
    acbCtxPtrs_load_cap (by framecalc using hm), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := pool) (s0 := scr) (c0 := cap)
    (R := BiPool.At pool st ⋆ AcbAt st z vz ⋆ Rz ⋆ R)
    (by unfold AcbCtxPtrs at hmz; framecalc using hmz)
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 80) (by decide) (by decide) (by decide)
    ht0 fun acc ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap hpos hfit (sz := 80) (by decide) (by decide) (by decide)
    ht1 fun base ok2 m2 h2T h2F ht2 => ?_
  refine wp_join0_same (ok2 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap ht2
    obtain ⟨hok1, hok2, hctx⟩ := acbCtxPtrs_restore_hdr (m := m2) (by framecalc using hmF)
    have hp := acbUnPre_to_fail (hrepackZ
      (m' := storeMem (storeMem m2 i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap))
      (by framecalc using hctx))
    exact ⟨hok1, hok2, (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hp)⟩
  intro Jaf hJaf
  fbranch h1z h1nz
  · wp_unfold; exact hJaf (by cases ok2; rfl; exact absurd h1z (h1T (h2T rfl).1).2.2)
  fbranch h2z h2nz
  · wp_unfold; exact hJaf (by cases ok2; rfl; exact absurd h2z (h2T rfl).2.2)
  have hok2T : ok2 = true := by
    cases h : ok2
    · exfalso
      rcases h2F h with h1 | h0; rotate_left; exact h2nz h0
      rcases h1F h1 with h0 | h0; cases h0; exact h1nz h0
    · rfl
  obtain ⟨hok1T, rfl, _⟩ := h2T hok2T; obtain ⟨_, h1eq, _⟩ := h1T hok1T
  obtain ⟨u2, h160Le, hu2Eq, hm2⟩ := ht2; have hu2 : u2 = 160 := hu2Eq hok2T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1eq
  subst hu2; rcases h1eq.symm with rfl
  obtain ⟨hcapSub, hposSub, hfitSub⟩ := acbCtxPtrs_sub_bounds hcap hpos hfit h160Le
  have hm2c : (AcbCtxPtrs ctx pool st (scr + 160#64) (cap - 160) ⋆
      AcbSlot scr ⋆ AcbSlot (scr + 80#64) ⋆ AcbAt st z vz ⋆ Rz ⋆ R) m2 := by
    have hc := acb_carve2_acb (by framecalc using hm2 : (region scr 160 ⋆ _) m2)
    unfold AcbCtxPtrs; framecalc using hc
  wp_unfold
  refine wp_call_spec hAcbOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hm2c, fun m3 hm3 => ?_⟩
  dsimp only
  refine wp_call_spec hAcbSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vz, _, hwf, by framecalc using hm3, fun m4 hm4 => ?_⟩
  dsimp only
  have hm4f : (AcbCtxPtrs ctx pool st (scr + 160#64) (cap - 160) ⋆
      AcbAt st scr (.ball (RatBall.point 1), .ball (RatBall.point 0)) ⋆
      AcbAt st (scr + 80#64) vz ⋆ AcbSlot res ⋆ AcbUnRest mode st z vz ⋆ R) m4 := by
    have hp := acbUnPre_to_fail (hrepackZ (m' := m4) (by framecalc using hm4))
    unfold AcbUnFail at hp; framecalc using hp
  have hMulL := (hAcbMul.of_le Spec.le_or_right).of_le Spec.le_or_left
  have hMulSq :=
    ((((hAcbMul.of_le Spec.le_or_right).of_le Spec.le_or_right).of_le Spec.le_or_right).of_le
      Spec.le_or_right)
  fwhile_vars (μ := fun cur => cur.toNat)
    (inv := fun cur ml =>
      ∃ (stL : PoolState) (accExp baseExp : Nat) (vacc vbase : AcbVal),
        stL.Wf ∧ st.Extends stL ∧
        accExp + cur.toNat * baseExp = e.toNat ∧
        (∀ w : CComplex, vz.contains w → vacc.contains (cComplexPow w accExp)) ∧
        (∀ w : CComplex, vz.contains w → vbase.contains (cComplexPow w baseExp)) ∧
        (AcbCtxPtrs ctx pool stL (scr + 160#64) (cap - 160) ⋆
          AcbAt stL scr vacc ⋆ AcbAt stL (scr + 80#64) vbase ⋆
          AcbSlot res ⋆ AcbUnRest mode stL z vz ⋆ R) ml)
  · rintro ⟨stL, accExp, baseExp, vacc, vbase, hwfL, hExtL, hExpEq, hAccC, hBaseC, hml⟩
    fbranch hcurNz hcur0
    · have hcurPos : 0 < cur.toNat := bv64_ne_zero_toNat_pos hcurNz
      have hShr : (cur >>> 1#64).toNat = cur.toNat / 2 := by
        rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      refine wp_join0 (fun mA =>
          ∃ (stA : PoolState) (accExp' : Nat) (vacc' : AcbVal),
            stA.Wf ∧ st.Extends stA ∧
            accExp' + (cur >>> 1#64).toNat * (2 * baseExp) = e.toNat ∧
            (∀ w : CComplex, vz.contains w → vacc'.contains (cComplexPow w accExp')) ∧
            (AcbCtxPtrs ctx pool stA (scr + 160#64) (cap - 160) ⋆
              AcbAt stA scr vacc' ⋆ AcbAt stA (scr + 80#64) vbase ⋆
              AcbSlot res ⋆ AcbUnRest mode stA z vz ⋆ R) mA) ?_ ?_
      · intro _ mA ⟨stA, accExp', vacc', hwfA, hExtA, hExpA, hAccA, hmA⟩
        dsimp only [Blocks.get_here]; wp_unfold
        refine wp_join0 (fun mNext =>
            ∃ (stN : PoolState) (baseExp' : Nat) (vbase' : AcbVal),
              stN.Wf ∧ st.Extends stN ∧
              accExp' + (cur >>> 1#64).toNat * baseExp' = e.toNat ∧
              (∀ w : CComplex, vz.contains w → vbase'.contains (cComplexPow w baseExp')) ∧
              (AcbCtxPtrs ctx pool stN (scr + 160#64) (cap - 160) ⋆
                AcbAt stN scr vacc' ⋆ AcbAt stN (scr + 80#64) vbase' ⋆
                AcbSlot res ⋆ AcbUnRest mode stN z vz ⋆ R) mNext) ?_ ?_
        · intro _ mN ⟨stN, baseExp', vbase', hwfN, hExtN, hExpN, hBaseN, hmN⟩
          dsimp only [Blocks.get_here]; wp_unfold
          exact hBack (cur >>> 1#64) mN (by rw [hShr]; omega)
            ⟨stN, accExp', baseExp', vacc', vbase', hwfN, hExtN, hExpN, hAccA, hBaseN, hmN⟩
        intro J2 hJ2
        fbranch hnextNz hnext0
        · refine wp_call_spec hMulSq ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, scr + 160#64, cap - 160, stA, vbase,
            AcbAt stA scr vacc' ⋆ AcbSlot res ⋆ AcbUnRest mode stA z vz ⋆ R,
            rfl, rfl, hwfA, hcapSub, hposSub, hfitSub, by framecalc using hmA,
            fun _ stB vbase' mB _ hwfB hExtB => ⟨fun h1 hvb' hmB => ?_, fun h0 hmB => ?_⟩⟩
          · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
            wp_unfold
            have hExt0B := PoolState.Extends.trans hExtA hExtB
            have hB1 := sep_mono (P' := AcbAt stB scr vacc') (fun _ h => AcbAt.mono hExtB h)
              (by framecalc using hmB : (AcbAt stA scr vacc' ⋆ _) mB)
            have hB2 := acbUnRest_mono hExtB (by framecalc using hB1 :
              (AcbUnRest mode stA z vz ⋆ _) mB)
            refine hJ2 mB ⟨stB, 2 * baseExp, vbase', hwfB, hExt0B, hExpA,
              fun w hw => ?_, by framecalc using hB2⟩
            rw [show 2 * baseExp = baseExp + baseExp by omega, cComplexPow_add]
            exact hvb' _ _ (hBaseC w hw) (hBaseC w hw) trivial
          · subst h0; fbranch _h hbad
            · wp_unfold
              have hExt0B := PoolState.Extends.trans hExtA hExtB
              have hB1 := acbAt_to_slot_sep (by framecalc using hmB : (AcbAt stA scr vacc' ⋆ _) mB)
              have hB2 := acbUnRest_mono hExtB (by framecalc using hB1 :
                (AcbUnRest mode stA z vz ⋆ _) mB)
              obtain ⟨hok1, hok2, hctx⟩ :=
                acb_restore2_acb h160Le hcap (m := mB) (by framecalc using hB2)
              exact ⟨hok1, hok2, (hQ 0#64 stB (.indet, .indet) _ (Or.inl rfl) hwfB hExt0B).2 rfl
                (by unfold AcbUnFail; framecalc using hctx)⟩
            · exact absurd rfl hbad
        · wp_unfold
          have hdiv0 : (cur >>> 1#64).toNat = 0 := bv64_eq_zero_toNat hnext0
          exact hJ2 mA ⟨stA, baseExp, vbase, hwfA, hExtA, by rw [hdiv0] at hExpA ⊢; omega,
            hBaseC, hmA⟩
      intro J1 hJ1
      fbranch hodd heven
      · have hmod1 : cur.toNat % 2 = 1 := by
          have h1 : (cur &&& (1 : BitVec 64)).toNat = cur.toNat % 2 := by
            rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod]
          have hne : cur.toNat % 2 ≠ 0 := fun h0 =>
            hodd (BitVec.eq_of_toNat_eq (by rw [h1, h0]; rfl))
          omega
        refine wp_call_spec hMulL ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, scr + 160#64, cap - 160, stL, vacc, vbase,
          AcbSlot res ⋆ AcbUnRest mode stL z vz ⋆ R, rfl, hwfL, hcapSub, hposSub, hfitSub,
          by framecalc using hml,
          fun _ stA vacc' mA _ hwfA hExtA => ⟨fun h1 hva' hmA => ?_, fun h0 hmA => ?_⟩⟩
        · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
          wp_unfold
          have hExt0A := PoolState.Extends.trans hExtL hExtA
          have hAr := acbUnRest_mono hExtA (by framecalc using hmA : (AcbUnRest mode stL z vz ⋆
            _) mA)
          have hExpA : accExp + baseExp + (cur >>> 1#64).toNat * (2 * baseExp) = e.toNat := by
            have hd : cur.toNat = 2 * (cur.toNat / 2) + 1 := by omega
            rw [hShr]; rw [hd] at hExpEq; grind
          refine hJ1 mA ⟨stA, accExp + baseExp, vacc', hwfA, hExt0A,
            hExpA, fun w hw => ?_, by framecalc using hAr⟩
          rw [cComplexPow_add]
          exact hva' _ _ (hAccC w hw) (hBaseC w hw) trivial
        · subst h0; fbranch _h hbad
          · wp_unfold
            have hExt0A := PoolState.Extends.trans hExtL hExtA
            have hBs := acbAt_to_slot_sep (by framecalc using hmA : (AcbAt stA (scr + 80#64) vbase ⋆
              _) mA)
            have hAr := acbUnRest_mono hExtA (by framecalc using hBs : (AcbUnRest mode stL z vz ⋆
              _) mA)
            obtain ⟨hok1, hok2, hctx⟩ :=
              acb_restore2_acb h160Le hcap (m := mA) (by framecalc using hAr)
            exact ⟨hok1, hok2, (hQ 0#64 stA (.indet, .indet) _ (Or.inl rfl) hwfA hExt0A).2 rfl
              (by unfold AcbUnFail; framecalc using hctx)⟩
          · exact absurd rfl hbad
      · have hmod0 : cur.toNat % 2 = 0 := by
          have h1 : (cur &&& (1 : BitVec 64)).toNat = cur.toNat % 2 := by
            rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod]
          have h0 := congrArg BitVec.toNat heven
          rw [h1] at h0; exact h0
        wp_unfold
        have hExpA : accExp + (cur >>> 1#64).toNat * (2 * baseExp) = e.toNat := by
          have hd : cur.toNat = 2 * (cur.toNat / 2) := by omega
          rw [hShr]; rw [hd] at hExpEq; grind
        exact hJ1 ml ⟨stL, accExp, vacc, hwfL, hExtL, hExpA, hAccC, hml⟩
    · have hcurN : cur.toNat = 0 := bv64_eq_zero_toNat hcur0
      have haccEq : accExp = e.toNat := by
        rw [hcurN, Nat.zero_mul, Nat.add_zero] at hExpEq; exact hExpEq
      refine wp_call_spec hAcbRnd ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scr + 160#64, cap - 160, stL, vacc,
        AcbAt stL (scr + 80#64) vbase ⋆ AcbUnRest mode stL z vz ⋆ R,
        hwfL, hcapSub, hposSub, hfitSub, by framecalc using hml,
        fun _ stF vr mF _ hwfF hExtF => ⟨fun h1 hvr hmF => ?_, fun h0 hmF => ?_⟩⟩
      · subst h1; wp_unfold
        have hExt0F := PoolState.Extends.trans hExtL hExtF
        have hF1 := acbAt_to_slot_sep (by framecalc using hmF : (AcbAt stF scr vacc ⋆ _) mF)
        have hF2 := acbAt_to_slot_sep (by framecalc using hF1 : (AcbAt stL (scr + 80#64) vbase ⋆
          _) mF)
        have hFr := acbUnRest_mono hExtF (by framecalc using hF2 : (AcbUnRest mode stL z vz ⋆ _) mF)
        obtain ⟨hok1, hok2, hctx⟩ :=
          acb_restore2_acb h160Le hcap (m := mF) (by framecalc using hFr)
        exact ⟨hok1, hok2, (hQ 1#64 stF vr _ (Or.inr rfl) hwfF hExt0F).1 rfl
          (fun w hw => hvr _ (haccEq ▸ hAccC w hw) trivial)
          (by unfold AcbUnPost; framecalc using hctx)⟩
      · subst h0; wp_unfold
        have hExt0F := PoolState.Extends.trans hExtL hExtF
        have hF1 := acbAt_to_slot_sep (by framecalc using hmF : (AcbAt stF scr vacc ⋆ _) mF)
        have hF2 := acbAt_to_slot_sep (by framecalc using hF1 : (AcbAt stL (scr + 80#64) vbase ⋆
          _) mF)
        have hFr := acbUnRest_mono hExtF (by framecalc using hF2 : (AcbUnRest mode stL z vz ⋆ _) mF)
        obtain ⟨hok1, hok2, hctx⟩ :=
          acb_restore2_acb h160Le hcap (m := mF) (by framecalc using hFr)
        exact ⟨hok1, hok2, (hQ 0#64 stF (.indet, .indet) _ (Or.inl rfl) hwfF hExt0F).2 rfl
          (by unfold AcbUnFail; framecalc using hctx)⟩
  · wp_unfold
    refine hJ e m4 ⟨st, 0, 1, (.ball (RatBall.point 1), .ball (RatBall.point 0)), vz,
      hwf, PoolState.Extends.refl st, by omega,
      fun w _ => by rw [cComplexPow_zero]; exact acbVal_contains_one_point,
      fun w hw => by rw [cComplexPow_one]; exact hw, hm4f⟩

theorem acb_pow_ui_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbFin : Γ.Has "acb_is_finite" acbIsFiniteFullSpec)
    (hAcbOne : Γ.Has "acb_one" acbOneFullSpec)
    (hAcbIndet : Γ.Has "acb_indeterminate" acbIndeterminateFullSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetDisjSpec)
    (hAcbMul : Γ.Has "acb_mul" acbMulFullSpec)
    (hAcbRnd : Γ.Has "acb_set_round" (acbUnaryDisjFullSpec (fun _ => True) id)) :
    ∀ xs m Q X, acbPowUiFullSpec xs m Q X → Func.wp Γ acb_pow_ui.body xs m Q X :=
  Spec.impl_or (fun ⟨ctx, res, z, e, prec, ⟨⟩⟩ m Q X
      ⟨pool, scr, cap, st, vz, R, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
      acb_pow_ui_core_wp Γ hAlloc hAcbFin hAcbOne hAcbIndet hAcbSet hAcbMul hAcbRnd .disj
        ctx pool scr res z e prec cap st vz R m Q X trivial hwf hcap hpos hfit
        (by dsimp only [AcbUnPre]; framecalc using hm) fun rc st' vr m' hrc hwf' hExt' =>
        ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
          (by dsimp only [AcbUnPost, AcbUnRest] at hm'; framecalc using hm'),
         fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
          (by dsimp only [AcbUnFail, AcbUnRest] at hm'; framecalc using hm')⟩)
    (fun ⟨ctx, res, z, e, prec, ⟨⟩⟩ m Q X
      ⟨pool, scr, cap, st, vz, R, hrz, hwf, hcap, hpos, hfit, hm, hQ⟩ =>
      acb_pow_ui_core_wp Γ hAlloc hAcbFin hAcbOne hAcbIndet hAcbSet hAcbMul hAcbRnd .inplace
        ctx pool scr res z e prec cap st vz R m Q X hrz hwf hcap hpos hfit
        (by dsimp only [AcbUnPre]; framecalc using hm) fun rc st' vr m' hrc hwf' hExt' =>
        ⟨fun h1 hvr hm' => (hQ rc st' vr m' hrc hwf' hExt').1 h1 hvr
          (by dsimp only [AcbUnPost, AcbUnRest] at hm'; framecalc using hm'),
         fun h0 hm' => (hQ rc st' vr m' hrc hwf' hExt').2 h0
          (by dsimp only [AcbUnFail, AcbUnRest] at hm'; framecalc using hm')⟩)

end

end LeanQbe.T.Examples.Flint.Proofs
