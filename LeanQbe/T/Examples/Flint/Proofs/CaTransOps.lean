/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
public import LeanQbe.T.Examples.Flint.Proofs.CaSqrtReuse
public import LeanQbe.T.Examples.Flint.Proofs.CaTrans
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for `ca_log_add_pos_int`, `ca_log`, `ca_atan`, `ca_atanh`
(`Flint/Proofs/CaTransOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for Fns 49–52 of `Flint/Src/Ca.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

private theorem caComplexDiv_ne_zero {a b : CComplex} (ha : a ≠ (0, 0)) (hb : b ≠ (0, 0)) :
    caComplexDiv a b ≠ (0, 0) := by
  intro h0
  have h1 := cComplex_cDiv_mul_cancel hb (z := a)
  rw [h0] at h1
  have h2 : CComplex.cMul (0, 0) b = (0, 0) := CComplex.zero_cMul b
  rw [h2] at h1
  exact ha h1.symm

/-! ## 1. `ca_atan_wp` (Fn 51) & `ca_atanh_wp` (Fn 52) -/

set_option maxHeartbeats 400000 in
theorem ca_atan_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hOne : Γ.Has "ca_one" caOneFullSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hSub : Γ.Has "ca_sub" caSubFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hLog : Γ.Has "ca_log" caLogFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec) :
    ∀ xs m Q X, caAtanFullSpec xs m Q X → Func.wp Γ ca_atan.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, x, R, hst, har, hwfX, ⟨hscX, hDefOrSp⟩, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hmF)
  have hFailU : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaUnaryPre L st' cs' resPtr xPtr x R) m' →
      Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
      (by framecalc using hm' : (CaUnaryPre L st' cs' resPtr xPtr x R ⋆ _) m')
    exact hFail st' ar' cs' P m' hSt' (by framecalc using s1)
  dsimp only [Func.wp, ca_atan, ca_atan_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (by framecalc using hm) (fun ic ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (by framecalc using hm1) (fun ix ar2 m2 har2 hE2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (by framecalc using hm2) (fun num ar3 m3 har3 hE3 hm3 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
    (by framecalc using hm3) (fun den ar4 m4 har4 hE4 hm4 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har4 rfl 144#64 rfl (by decide)
    (by framecalc using hm4) (fun one ar5 m5 har5 hE5 hm5 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har5 rfl 144#64 rfl (by decide)
    (by framecalc using hm5) (fun q ar6 m6 har6 hE6 hm6 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har6 rfl 144#64 rfl (by decide)
    (by framecalc using hm6) (fun lg ar7 m7 har7 hE7 hm7 => ?_)
  have hE07 := ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2
    (ArenaState.Extends.trans hE3 (ArenaState.Extends.trans hE4
      (ArenaState.Extends.trans hE5 (ArenaState.Extends.trans hE6 hE7)))))
  have hStep07 := CaStep.of_arena (cs := cs) hst har7 hE07
  have hFailA : Q (0#64, ()) m7 := hFailU st ar7 cs _ m7 hStep07 (by framecalc using hm7)
  fbranch hic0 hicNz; · exact hFailA
  fbranch hix0 hixNz; · exact hFailA
  fbranch hnum0 hnumNz; · exact hFailA
  fbranch hden0 hdenNz; · exact hFailA
  fbranch hone0 honeNz; · exact hFailA
  fbranch hq0 hqNz; · exact hFailA
  fbranch hlg0 hlgNz; · exact hFailA
  simp only [show ic ≠ 0#64 from hicNz, show ix ≠ 0#64 from hixNz, show num ≠ 0#64 from hnumNz,
    show den ≠ 0#64 from hdenNz, show one ≠ 0#64 from honeNz, show q ≠ 0#64 from hqNz,
    show lg ≠ 0#64 from hlgNz, ↓reduceIte] at hm7
  have hm7Sl : (CaCtxFullAt L ctx st ar7 cs ⋆ CaFullSlot ic ⋆ CaFullSlot ix ⋆ CaFullSlot num ⋆
      CaFullSlot den ⋆ CaFullSlot one ⋆ CaFullSlot q ⋆ CaFullSlot lg ⋆
      CaUnaryPre L st cs resPtr xPtr x R) m7 := by
    have s1 :=
      sep_mono (P' := CaFullSlot ic) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using hm7 : (region ic 144 ⋆ _) m7)
    have s2 :=
      sep_mono (P' := CaFullSlot ix) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s1 : (region ix 144 ⋆ _) m7)
    have s3 :=
      sep_mono (P' := CaFullSlot num) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s2 : (region num 144 ⋆ _) m7)
    have s4 :=
      sep_mono (P' := CaFullSlot den) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s3 : (region den 144 ⋆ _) m7)
    have s5 :=
      sep_mono (P' := CaFullSlot one) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s4 : (region one 144 ⋆ _) m7)
    have s6 :=
      sep_mono (P' := CaFullSlot q) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s5 : (region q 144 ⋆ _) m7)
    have s7 :=
      sep_mono (P' := CaFullSlot lg) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s6 : (region lg 144 ⋆ _) m7)
    framecalc using s7
  -- 1. `ca_one(ctx, one)`
  refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar7, cs, _, hst, har7, by framecalc using hm7Sl, fun ar8 m8 har8 hE8 hm8 => ?_⟩
  have hStep08 := CaStep.trans hStep07 (CaStep.of_arena hst har8 hE8)
  dsimp only
  -- 2. `ca_i(ctx, ic)`
  refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar8, cs, _, hst, har8, by framecalc using hm8,
    fun rc1 st1 ar9 cs1 ic1 m9 hrc1 hStep1 => ?_⟩
  have hStep09 := CaStep.trans hStep08 hStep1
  dsimp only; refine ⟨fun h11 hwf1 hsc1 hDen1 hm9 => ?_, fun h01 hm9 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    have hcs1Wf : cs1.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hm9 : (CaCtxFullAt L ctx st1 ar9 cs1 ⋆ _) m9)).1
    have hm9U := sep_mono (P' := CaUnaryPre L st1 cs1 resPtr xPtr x R)
      (fun _ h => caTrans_unaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1 h)
      (by framecalc using hm9 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m9)
    have hwfX1 := caElemWf_mono_ctx hStep1.2.2.2.2.1 hwfX
    have hscX1 : caFieldScale cs1 (caElemFieldIdx x) = 1 := by
      rw [caFieldScale_elem_mono hcsWf hStep1.2.2.2.2.1 hwfX]; exact hscX
    -- 3. `ca_mul(ctx, ix, ic, x)`
    have hMulPre := caFullSlot_to_binPre_unary (m := m9)
      (P :=
        CaFullSlot num ⋆ CaFullSlot den ⋆ CaFullAt st one (.rat 1) ⋆ CaFullSlot q ⋆ CaFullSlot lg)
      (by framecalc using hm9U)
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar9, cs1, ic1, x, _, hStep09.1, hStep09.2.2.1, hwf1, hwfX1, hMulPre,
      fun rc2 st2 ar10 cs2 ix2 m10 hrc2 hStep2 => ?_⟩
    have hStep010 := CaStep.trans hStep09 hStep2
    dsimp only; refine ⟨fun h12 hwf2 hsc2 hDen2 hSp2 hm10 => ?_, fun h02 hm10 => ?_⟩
    · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
      have hsc2_1 := hsc2 hsc1 hscX1
      have hcs2Wf : cs2.Wf L :=
        (caCtxFullAt_unpack (by framecalc using hm10 : (CaCtxFullAt L ctx st2 ar10 cs2 ⋆ _) m10)).1
      have hm10Sl :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hm10 : (CaUnaryPre L st1 cs1 resPtr xPtr x R ⋆ _) m10)
      have hm10One := sep_mono (P' := CaFullAt st2 one (.rat 1))
        (fun _ h => CaFullAt.mono (PoolState.Extends.trans hStep1.2.1 hStep2.2.1) h)
        (by framecalc using hm10Sl : (CaFullAt st one (.rat 1) ⋆ _) m10)
      -- 4. `ca_add(ctx, num, one, ix)`
      have hAddPre : (CaCtxFullAt L ctx st2 ar10 cs2 ⋆
          CaBinPre L st2 cs2 num one ix (.rat 1) ix2
            (CaFullAt st2 one (.rat 1) ⋆ CaFullAt st2 ix ix2 ⋆ CaFullAt st1 ic ic1 ⋆
             CaFullSlot den ⋆ CaFullSlot q ⋆ CaFullSlot lg ⋆ CaFullSlot resPtr ⋆ R)) m10 :=
        caFullSlot_readable_to_binPre_ctx (by framecalc using hm10One)
          (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st2 ix ix2 ⋆ CaFullAt st1 ic ic1 ⋆
            CaFullSlot den ⋆ CaFullSlot q ⋆ CaFullSlot lg ⋆ CaFullSlot resPtr ⋆ R)
            (by framecalc using hR)))
          (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st2 one (.rat 1) ⋆
            CaFullAt st1 ic ic1 ⋆ CaFullSlot den ⋆ CaFullSlot q ⋆ CaFullSlot lg ⋆
            CaFullSlot resPtr ⋆ R) (by framecalc using hR)))
      refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st2, ar10, cs2, .rat 1, ix2, _, hStep010.1, hStep010.2.2.1, trivial, hwf2, hAddPre,
        fun rc3 st3 ar11 cs3 num3 m11 hrc3 hStep3 => ?_⟩
      have hStep011 := CaStep.trans hStep010 hStep3
      dsimp only; refine ⟨fun h13 hwf3 hsc3 hDen3 hSp3 hm11 => ?_, fun h03 hm11 => ?_⟩
      · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
        have hsc3_1 := hsc3 (caFieldScale_zero hcs2Wf) hsc2_1
        have hcs3Wf : cs3.Wf L :=
          (caCtxFullAt_unpack
            (by framecalc using hm11 : (CaCtxFullAt L ctx st3 ar11 cs3 ⋆ _) m11)).1
        have hm11L1 := sep_mono (P' := CaFullAt st3 one (.rat 1))
          (fun _ h => CaFullAt.mono hStep3.2.1 h)
          (by framecalc using hm11 : (CaFullAt st2 one (.rat 1) ⋆ _) m11)
        have hm11L2 := sep_mono (P' := CaFullAt st3 ix ix2)
          (fun _ h => CaFullAt.mono hStep3.2.1 h)
          (by framecalc using hm11L1 : (CaFullAt st2 ix ix2 ⋆ _) m11)
        -- 5. `ca_sub(ctx, den, one, ix)`
        have hSubPre : (CaCtxFullAt L ctx st3 ar11 cs3 ⋆
            CaBinPre L st3 cs3 den one ix (.rat 1) ix2
              (CaFullAt st3 one (.rat 1) ⋆ CaFullAt st3 ix ix2 ⋆ CaFullAt st3 num num3 ⋆
               CaFullAt st1 ic ic1 ⋆ CaFullSlot q ⋆ CaFullSlot lg ⋆ CaFullSlot resPtr ⋆ R)) m11 :=
          caFullSlot_readable_to_binPre_ctx (by framecalc using hm11L2)
            (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st3 ix ix2 ⋆
              CaFullAt st3 num num3 ⋆ CaFullAt st1 ic ic1 ⋆ CaFullSlot q ⋆ CaFullSlot lg ⋆
              CaFullSlot resPtr ⋆ R) (by framecalc using hR)))
            (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st3 one (.rat 1) ⋆
              CaFullAt st3 num num3 ⋆ CaFullAt st1 ic ic1 ⋆ CaFullSlot q ⋆ CaFullSlot lg ⋆
              CaFullSlot resPtr ⋆ R) (by framecalc using hR)))
        have hwf2_3 := caElemWf_mono_ctx hStep3.2.2.2.2.1 hwf2
        have hsc2_3 : caFieldScale cs3 (caElemFieldIdx ix2) = 1 := by
          rw [caFieldScale_elem_mono hcs2Wf hStep3.2.2.2.2.1 hwf2]; exact hsc2_1
        refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st3, ar11, cs3, .rat 1, ix2, _, hStep011.1, hStep011.2.2.1, trivial, hwf2_3,
          hSubPre, fun rc4 st4 ar12 cs4 den4 m12 hrc4 hStep4 => ?_⟩
        have hStep012 := CaStep.trans hStep011 hStep4
        dsimp only; refine ⟨fun h14 hwf4 hsc4 hDen4 hSp4 hm12 => ?_, fun h04 hm12 => ?_⟩
        · subst h14; fbranch hbad4 _hok4; · exact absurd hbad4 (by decide)
          have hsc4_1 := hsc4 (caFieldScale_zero hcs3Wf) hsc2_3
          have hm12N := sep_mono (P' := CaFullAt st4 num num3)
            (fun _ h => CaFullAt.mono hStep4.2.1 h)
            (by framecalc using hm12 : (CaFullAt st3 num num3 ⋆ _) m12)
          -- 6. `ca_div(ctx, q, num, den)`
          have hDiv1Pre : (CaCtxFullAt L ctx st4 ar12 cs4 ⋆
              CaBinPre L st4 cs4 q num den num3 den4
                (CaFullAt st4 num num3 ⋆ CaFullAt st4 den den4 ⋆ CaFullAt st3 one (.rat 1) ⋆
                 CaFullAt st3 ix ix2 ⋆ CaFullAt st1 ic ic1 ⋆ CaFullSlot lg ⋆
                 CaFullSlot resPtr ⋆ R)) m12 :=
            caFullSlot_readable_to_binPre_ctx (by framecalc using hm12N)
              (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st4 den den4 ⋆
                CaFullAt st3 one (.rat 1) ⋆ CaFullAt st3 ix ix2 ⋆ CaFullAt st1 ic ic1 ⋆
                CaFullSlot lg ⋆ CaFullSlot resPtr ⋆ R) (by framecalc using hR)))
              (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st4 num num3 ⋆
                CaFullAt st3 one (.rat 1) ⋆ CaFullAt st3 ix ix2 ⋆ CaFullAt st1 ic ic1 ⋆
                CaFullSlot lg ⋆ CaFullSlot resPtr ⋆ R) (by framecalc using hR)))
          have hwf3_4 := caElemWf_mono_ctx hStep4.2.2.2.2.1 hwf3
          have hsc3_4 : caFieldScale cs4 (caElemFieldIdx num3) = 1 := by
            rw [caFieldScale_elem_mono hcs3Wf hStep4.2.2.2.2.1 hwf3]; exact hsc3_1
          refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st4, ar12, cs4, num3, den4, _, hStep012.1, hStep012.2.2.1, hwf3_4, hwf4,
            hDiv1Pre, fun rc5 st5 ar13 cs5 q5 m13 hrc5 hStep5 => ?_⟩
          have hStep013 := CaStep.trans hStep012 hStep5
          dsimp only; refine ⟨fun h15 hwf5 hsc5 hDen5 hSp5 hm13 => ?_, fun h05 hm13 => ?_⟩
          · subst h15; fbranch hbad5 _hok5; · exact absurd hbad5 (by decide)
            have hsc5_1 := hsc5 hsc3_4 hsc4_1
            have hLogPreCond : (∃ z, caDen cs5.toRef q5 = some z ∧ (cs5.LogNonzero → z ≠ (0, 0))) ∨
                (∃ tag, q5 = .special tag) ∨ q5 = .rat 0 := by
              rcases hDefOrSp with ⟨z, hz, hSubNe, hAddNe⟩ | hSp
              · have hIxEq := (hDen2 (caFieldCompatible_of_scale_one hsc1 hscX1)).1 _ _
                  hDen1 (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hz)
                have hNumEq : caDen cs3.toRef num3 =
                  some (CComplex.cAdd (1, 0) (CComplex.cMul (0, 1) z)) :=
                  hDen3 (caFieldCompatible_of_scale_one (caFieldScale_zero hcs2Wf) hsc2_1)
                    ((1 : CReal), (0 : CReal)) _ (by simp [caDen, CReal.ofRat_one]) hIxEq trivial
                have hDenEq : caDen cs4.toRef den4 =
                  some (CComplex.cSub (1, 0) (CComplex.cMul (0, 1) z)) :=
                  hDen4 (caFieldCompatible_of_scale_one (caFieldScale_zero hcs3Wf) hsc2_3)
                    ((1 : CReal), (0 : CReal)) _ (by simp [caDen, CReal.ofRat_one])
                      (caDen_mono_ctx hcs2Wf hStep3.2.2.2.2.1 hIxEq) trivial
                rcases (hDen5 (caFieldCompatible_of_scale_one hsc3_4 hsc4_1) hsc4_1).2.1
                  _ _ (caDen_mono_ctx hcs3Wf hStep4.2.2.2.2.1 hNumEq) hDenEq hSubNe with hQEq | hQSp
                · exact Or.inl ⟨_, hQEq, fun _ => caComplexDiv_ne_zero hAddNe hSubNe⟩
                · exact Or.inr (Or.inl hQSp)
              · exact Or.inr (Or.inl (hSp5 (Or.inl (hSp3 (Or.inr (hSp2 (Or.inr hSp)))))))
            -- 7. `ca_log(ctx, lg, q)`
            have hLogPre : (CaCtxFullAt L ctx st5 ar13 cs5 ⋆
                CaUnaryPre L st5 cs5 lg q q5
                  (CaFullAt st5 q q5 ⋆ CaFullAt st4 num num3 ⋆ CaFullAt st4 den den4 ⋆
                   CaFullAt st3 one (.rat 1) ⋆ CaFullAt st3 ix ix2 ⋆ CaFullAt st1 ic ic1 ⋆
                   CaFullSlot resPtr ⋆ R)) m13 :=
              caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm13)
                (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st4 num num3 ⋆
                  CaFullAt st4 den den4 ⋆ CaFullAt st3 one (.rat 1) ⋆ CaFullAt st3 ix ix2 ⋆
                  CaFullAt st1 ic ic1 ⋆ CaFullSlot resPtr ⋆ R) (by framecalc using hR)))
            refine wp_call_spec hLog ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st5, ar13, cs5, q5, _, hStep013.1, hStep013.2.2.1, hwf5,
              ⟨hsc5_1, hLogPreCond⟩, hLogPre, fun rc6 st6 ar14 cs6 lg6 m14 hrc6 hStep6 => ?_⟩
            have hStep014 := CaStep.trans hStep013 hStep6
            dsimp only; refine ⟨fun h16 hwf6 hsc6 hDen6 hSp6 hm14 => ?_, fun h06 hm14 => ?_⟩
            · subst h16; fbranch hbad6 _hok6; · exact absurd hbad6 (by decide)
              wp_unfold
              have hsc6_1 := hsc6 hsc5_1
              have hcs6Wf : cs6.Wf L :=
                (caCtxFullAt_unpack
                  (by framecalc using hm14 : (CaCtxFullAt L ctx st6 ar14 cs6 ⋆ _) m14)).1
              have hPool16 := PoolState.Extends.trans hStep2.2.1 (PoolState.Extends.trans hStep3.2.1
                (PoolState.Extends.trans hStep4.2.1
                  (PoolState.Extends.trans hStep5.2.1 hStep6.2.1)))
              have hCs16 := CaCtxState.Extends.trans hStep2.2.2.2.2.1
                (CaCtxState.Extends.trans hStep3.2.2.2.2.1
                  (CaCtxState.Extends.trans hStep4.2.2.2.2.1
                    (CaCtxState.Extends.trans hStep5.2.2.2.2.1 hStep6.2.2.2.2.1)))
              have hm14Ic := sep_mono (P' := CaFullAt st6 ic ic1)
                (fun _ h => CaFullAt.mono hPool16 h)
                (by framecalc using hm14 : (CaFullAt st1 ic ic1 ⋆ _) m14)
              -- 8. `ca_mul_si(ctx, ic, ic, 2)`
              have hMsPre : (CaCtxFullAt L ctx st6 ar14 cs6 ⋆
                  CaUnaryPre L st6 cs6 ic ic ic1
                    (CaFullAt st6 lg lg6 ⋆ CaFullAt st5 q q5 ⋆ CaFullAt st4 num num3 ⋆
                     CaFullAt st4 den den4 ⋆ CaFullAt st3 one (.rat 1) ⋆ CaFullAt st3 ix ix2 ⋆
                     CaFullSlot resPtr ⋆ R)) m14 := by
                obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hm14Ic :
                  (CaCtxFullAt L ctx st6 ar14 cs6 ⋆ (CaFullAt st6 ic ic1 ⋆
                    (CaFullAt st6 lg lg6 ⋆ CaFullAt st5 q q5 ⋆ CaFullAt st4 num num3 ⋆
                     CaFullAt st4 den den4 ⋆ CaFullAt st3 one (.rat 1) ⋆ CaFullAt st3 ix ix2 ⋆
                     CaFullSlot resPtr ⋆ R))) m14)
                exact sep_iff.mpr ⟨mC, mO, hu, hd, hC, caFullAt_to_unaryPre_self hO⟩
              have hwfIc6 := caElemWf_mono_ctx hCs16 hwf1
              have hscIc6 : caFieldScale cs6 (caElemFieldIdx ic1) = 1 := by
                rw [caFieldScale_elem_mono hcs1Wf hCs16 hwf1]; exact hsc1
              refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
              refine
                ⟨L, st6, ar14, cs6, ic1, _, hStep014.1, hStep014.2.2.1, hwfIc6, trivial, hMsPre,
                fun rc7 st7 ar15 cs7 ic7 m15 hrc7 hStep7 => ?_⟩
              have hStep015 := CaStep.trans hStep014 hStep7
              dsimp only; refine ⟨fun h17 hwf7 hsc7 hDen7 _ hm15 => ?_, fun h07 hm15 => ?_⟩
              · subst h17; fbranch hbad7 _hok7; · exact absurd hbad7 (by decide)
                have hsc7_1 := hsc7 hscIc6
                have hm15Lg := sep_mono (P' := CaFullAt st7 lg lg6)
                  (fun _ h => CaFullAt.mono hStep7.2.1 h)
                  (by framecalc using hm15 : (CaFullAt st6 lg lg6 ⋆ _) m15)
                -- 9. `ca_div(ctx, res, lg, ic)`
                have hDiv2Pre : (CaCtxFullAt L ctx st7 ar15 cs7 ⋆
                    CaBinPre L st7 cs7 resPtr lg ic lg6 ic7
                      (CaFullAt st7 lg lg6 ⋆ CaFullAt st7 ic ic7 ⋆ CaFullAt st5 q q5 ⋆
                       CaFullAt st4 num num3 ⋆ CaFullAt st4 den den4 ⋆ CaFullAt st3 one (.rat 1) ⋆
                       CaFullAt st3 ix ix2 ⋆ R)) m15 :=
                  caFullSlot_readable_to_binPre_ctx (by framecalc using hm15Lg)
                    (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st7 ic ic7 ⋆
                      CaFullAt st5 q q5 ⋆ CaFullAt st4 num num3 ⋆ CaFullAt st4 den den4 ⋆
                      CaFullAt st3 one (.rat 1) ⋆ CaFullAt st3 ix ix2 ⋆ R) (by framecalc using hR)))
                    (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st7 lg lg6 ⋆
                      CaFullAt st5 q q5 ⋆ CaFullAt st4 num num3 ⋆ CaFullAt st4 den den4 ⋆
                      CaFullAt st3 one (.rat 1) ⋆ CaFullAt st3 ix ix2 ⋆ R) (by framecalc using hR)))
                have hwfLg7 := caElemWf_mono_ctx hStep7.2.2.2.2.1 hwf6
                have hscLg7 : caFieldScale cs7 (caElemFieldIdx lg6) = 1 := by
                  rw [caFieldScale_elem_mono hcs6Wf hStep7.2.2.2.2.1 hwf6]; exact hsc6_1
                refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
                refine ⟨L, st7, ar15, cs7, lg6, ic7, _, hStep015.1, hStep015.2.2.1, hwfLg7, hwf7,
                  hDiv2Pre, fun rc8 st8 ar16 cs8 xr m16 hrc8 hStep8 => ?_⟩
                have hStep016 := CaStep.trans hStep015 hStep8
                dsimp only; refine ⟨fun h18 hwfR hscR hDenR hSpR hm16 => ?_, fun h08 hm16 => ?_⟩
                · subst h18; wp_unfold
                  obtain ⟨arF, harF, hExtF, hmF⟩ :=
                    caCtxFullAt_retire_any (m := m16)
                      (P := CaFullAt st7 lg lg6 ⋆ CaFullAt st7 ic ic7 ⋆ CaFullAt st5 q q5 ⋆
                            CaFullAt st4 num num3 ⋆ CaFullAt st4 den den4 ⋆
                              CaFullAt st3 one (.rat 1) ⋆
                            CaFullAt st3 ix ix2)
                      hStep016.2.2.1 (by framecalc using hm16)
                  refine (hQ 1#64 st8 arF cs8 xr m16 (Or.inr rfl)
                    (CaStep.trans hStep016 (CaStep.of_arena hStep016.1 harF hExtF))).1 rfl
                    hwfR (fun _ => hscR hscLg7 hsc7_1) (fun z hz ⟨_, hSubNe, hAddNe⟩ => ?_)
                    (fun hSp =>
                      hSpR (Or.inl (hSp6 (hSp5 (Or.inl (hSp3 (Or.inr (hSp2 (Or.inr hSp)))))))))
                    (by framecalc using hmF)
                  have hIxEq := (hDen2 (caFieldCompatible_of_scale_one hsc1 hscX1)).1 _ _
                    hDen1 (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hz)
                  have hNumEq : caDen cs3.toRef num3 =
                      some (CComplex.cAdd (1, 0) (CComplex.cMul (0, 1) z)) :=
                    hDen3 (caFieldCompatible_of_scale_one (caFieldScale_zero hcs2Wf) hsc2_1)
                      _ _ (by simp [caDen, CReal.ofRat_one]) hIxEq trivial
                  have hDenEq : caDen cs4.toRef den4 =
                      some (CComplex.cSub (1, 0) (CComplex.cMul (0, 1) z)) :=
                    hDen4 (caFieldCompatible_of_scale_one (caFieldScale_zero hcs3Wf) hsc2_3)
                      _ _ (by simp [caDen, CReal.ofRat_one])
                      (caDen_mono_ctx hcs2Wf hStep3.2.2.2.2.1 hIxEq) trivial
                  rcases (hDen5 (caFieldCompatible_of_scale_one hsc3_4 hsc4_1) hsc4_1).2.1
                    _ _ (caDen_mono_ctx hcs3Wf hStep4.2.2.2.2.1 hNumEq) hDenEq hSubNe with hQEq |
                      hQSp
                  · have hLgEq := hDen6 _ hQEq ⟨caComplexDiv_ne_zero hAddNe hSubNe, hsc5_1⟩
                    have h2i : (BitVec.signExtend 64 (2 : BitVec 32)).toInt = 2 := by decide
                    have h2iEq : caDen cs7.toRef ic7 = some (0, CReal.ofRat 2) := by
                      have h := hDen7 _ (caDen_mono_ctx hcs1Wf hCs16 hDen1)
                        (fun hlt => by rw [h2i] at hlt; omega)
                      rw [h2i, show ((2 : Int) : Rat) = 2 from rfl] at h
                      rwa [show CComplex.cMul (0, 1) (CReal.ofRat 2, 0) = (0, CReal.ofRat 2) by
                        apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind] at h
                    have h2iNe : ((0 : CReal), CReal.ofRat 2) ≠ (0, 0) := fun h => by
                      have := (CReal.ofRat_inj (p := 2) (q := 0)).mp (congrArg Prod.snd h); grind
                    rcases (hDenR (caFieldCompatible_of_scale_one hscLg7 hsc7_1) hsc7_1).2.1
                      _ _ (caDen_mono_ctx hcs6Wf hStep7.2.2.2.2.1 hLgEq) h2iEq h2iNe with hEq | hSp
                    · exact Or.inl (by rw [hEq, ← caComplexAtan_eq_div_two_i])
                    · exact Or.inr hSp
                  · exact Or.inr (hSpR (Or.inl (hSp6 hQSp)))
                · subst h08; wp_unfold
                  exact hFail st8 ar16 cs8 _ m16 hStep016 (by framecalc using hm16)
              · subst h07; fbranch _hok7 hbad7
                · wp_unfold; exact hFail st7 ar15 cs7 _ m15 hStep015 (by framecalc using hm15)
                · exact absurd rfl hbad7
            · subst h06; fbranch _hok6 hbad6
              · wp_unfold; exact hFail st6 ar14 cs6 _ m14 hStep014 (by framecalc using hm14)
              · exact absurd rfl hbad6
          · subst h05; fbranch _hok5 hbad5
            · wp_unfold; exact hFail st5 ar13 cs5 _ m13 hStep013 (by framecalc using hm13)
            · exact absurd rfl hbad5
        · subst h04; fbranch _hok4 hbad4
          · wp_unfold; exact hFail st4 ar12 cs4 _ m12 hStep012 (by framecalc using hm12)
          · exact absurd rfl hbad4
      · subst h03; fbranch _hok3 hbad3
        · wp_unfold; exact hFail st3 ar11 cs3 _ m11 hStep011 (by framecalc using hm11)
        · exact absurd rfl hbad3
    · subst h02; fbranch _hok2 hbad2
      · wp_unfold
        have s1 :=
          sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
          (by framecalc using hm10 : (CaUnaryPre L st1 cs1 resPtr xPtr x R ⋆ _) m10)
        exact hFail st2 ar10 cs2 _ m10 hStep010 (by framecalc using s1)
      · exact absurd rfl hbad2
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold
      have s1 :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hm9 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m9)
      exact hFail st1 ar9 cs1 _ m9 hStep09 (by framecalc using s1)
    · exact absurd rfl hbad1

#assert_std3 ca_atan_wp

set_option maxHeartbeats 400000 in
theorem ca_atanh_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hOne : Γ.Has "ca_one" caOneFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hSub : Γ.Has "ca_sub" caSubFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hLog : Γ.Has "ca_log" caLogFullSpec)
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec) :
    ∀ xs m Q X, caAtanhFullSpec xs m Q X → Func.wp Γ ca_atanh.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, x, R, hst, har, hwfX, ⟨hscX, hDefOrSp⟩, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hmF)
  have hFailU : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaUnaryPre L st' cs' resPtr xPtr x R) m' →
      Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
      (by framecalc using hm' : (CaUnaryPre L st' cs' resPtr xPtr x R ⋆ _) m')
    exact hFail st' ar' cs' P m' hSt' (by framecalc using s1)
  dsimp only [Func.wp, ca_atanh, ca_atanh_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (by framecalc using hm) (fun one ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (by framecalc using hm1) (fun num ar2 m2 har2 hE2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (by framecalc using hm2) (fun den ar3 m3 har3 hE3 hm3 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
    (by framecalc using hm3) (fun q ar4 m4 har4 hE4 hm4 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har4 rfl 144#64 rfl (by decide)
    (by framecalc using hm4) (fun lg ar5 m5 har5 hE5 hm5 => ?_)
  have hE05 := ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2
    (ArenaState.Extends.trans hE3 (ArenaState.Extends.trans hE4 hE5)))
  have hStep05 := CaStep.of_arena (cs := cs) hst har5 hE05
  have hFailA : Q (0#64, ()) m5 := hFailU st ar5 cs _ m5 hStep05 (by framecalc using hm5)
  fbranch hone0 honeNz; · exact hFailA
  fbranch hnum0 hnumNz; · exact hFailA
  fbranch hden0 hdenNz; · exact hFailA
  fbranch hq0 hqNz; · exact hFailA
  fbranch hlg0 hlgNz; · exact hFailA
  simp only [show one ≠ 0#64 from honeNz, show num ≠ 0#64 from hnumNz, show den ≠ 0#64 from hdenNz,
    show q ≠ 0#64 from hqNz, show lg ≠ 0#64 from hlgNz, ↓reduceIte] at hm5
  have hm5Sl : (CaCtxFullAt L ctx st ar5 cs ⋆ CaFullSlot one ⋆ CaFullSlot num ⋆ CaFullSlot den ⋆
      CaFullSlot q ⋆ CaFullSlot lg ⋆ CaUnaryPre L st cs resPtr xPtr x R) m5 := by
    have s1 :=
      sep_mono (P' := CaFullSlot one) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using hm5 : (region one 144 ⋆ _) m5)
    have s2 :=
      sep_mono (P' := CaFullSlot num) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s1 : (region num 144 ⋆ _) m5)
    have s3 :=
      sep_mono (P' := CaFullSlot den) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s2 : (region den 144 ⋆ _) m5)
    have s4 :=
      sep_mono (P' := CaFullSlot q) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s3 : (region q 144 ⋆ _) m5)
    have s5 :=
      sep_mono (P' := CaFullSlot lg) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s4 : (region lg 144 ⋆ _) m5)
    framecalc using s5
  -- 1. `ca_one(ctx, one)`
  refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar5, cs, _, hst, har5, by framecalc using hm5Sl, fun ar6 m6 har6 hE6 hm6 => ?_⟩
  have hStep06 := CaStep.trans hStep05 (CaStep.of_arena hst har6 hE6)
  dsimp only
  -- 2. `ca_add(ctx, num, one, x)`
  have hAddPre := caFullSlot_to_binPre_unary (m := m6)
    (P := CaFullSlot den ⋆ CaFullSlot q ⋆ CaFullSlot lg) (by framecalc using hm6)
  refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar6, cs, .rat 1, x, _, hst, har6, trivial, hwfX, hAddPre,
    fun rc1 st1 ar7 cs1 num1 m7 hrc1 hStep1 => ?_⟩
  have hStep07 := CaStep.trans hStep06 hStep1
  dsimp only; refine ⟨fun h11 hwf1 hsc1 hDen1 hSp1 hm7 => ?_, fun h01 hm7 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    have hsc1_1 := hsc1 (caFieldScale_zero hcsWf) hscX
    have hcs1Wf : cs1.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hm7 : (CaCtxFullAt L ctx st1 ar7 cs1 ⋆ _) m7)).1
    have hm7U := sep_mono (P' := CaUnaryPre L st1 cs1 resPtr xPtr x R)
      (fun _ h => caTrans_unaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1 h)
      (by framecalc using hm7 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m7)
    have hm7One := sep_mono (P' := CaFullAt st1 one (.rat 1))
      (fun _ h => CaFullAt.mono hStep1.2.1 h)
      (by framecalc using hm7U : (CaFullAt st one (.rat 1) ⋆ _) m7)
    -- 3. `ca_sub(ctx, den, one, x)`
    have hSubPre := caFullSlot_to_binPre_unary (m := m7)
      (P := CaFullAt st1 num num1 ⋆ CaFullSlot q ⋆ CaFullSlot lg) (by framecalc using hm7One)
    have hwfX1 := caElemWf_mono_ctx hStep1.2.2.2.2.1 hwfX
    have hscX1 : caFieldScale cs1 (caElemFieldIdx x) = 1 := by
      rw [caFieldScale_elem_mono hcsWf hStep1.2.2.2.2.1 hwfX]; exact hscX
    refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar7, cs1, .rat 1, x, _, hStep07.1, hStep07.2.2.1, trivial, hwfX1, hSubPre,
      fun rc2 st2 ar8 cs2 den2 m8 hrc2 hStep2 => ?_⟩
    have hStep08 := CaStep.trans hStep07 hStep2
    dsimp only; refine ⟨fun h12 hwf2 hsc2 hDen2 hSp2 hm8 => ?_, fun h02 hm8 => ?_⟩
    · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
      have hsc2_1 := hsc2 (caFieldScale_zero hcs1Wf) hscX1
      have hm8Sl :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hm8 : (CaUnaryPre L st1 cs1 resPtr xPtr x R ⋆ _) m8)
      have hm8N := sep_mono (P' := CaFullAt st2 num num1)
        (fun _ h => CaFullAt.mono hStep2.2.1 h)
        (by framecalc using hm8Sl : (CaFullAt st1 num num1 ⋆ _) m8)
      -- 4. `ca_div(ctx, q, num, den)`
      have hDivPre : (CaCtxFullAt L ctx st2 ar8 cs2 ⋆
          CaBinPre L st2 cs2 q num den num1 den2
            (CaFullAt st2 num num1 ⋆ CaFullAt st2 den den2 ⋆ CaFullAt st1 one (.rat 1) ⋆
             CaFullSlot lg ⋆ CaFullSlot resPtr ⋆ R)) m8 :=
        caFullSlot_readable_to_binPre_ctx (by framecalc using hm8N)
          (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st2 den den2 ⋆
            CaFullAt st1 one (.rat 1) ⋆ CaFullSlot lg ⋆ CaFullSlot resPtr ⋆ R)
            (by framecalc using hR)))
          (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st2 num num1 ⋆
            CaFullAt st1 one (.rat 1) ⋆ CaFullSlot lg ⋆ CaFullSlot resPtr ⋆ R)
            (by framecalc using hR)))
      have hwf1_2 := caElemWf_mono_ctx hStep2.2.2.2.2.1 hwf1
      have hsc1_2 : caFieldScale cs2 (caElemFieldIdx num1) = 1 := by
        rw [caFieldScale_elem_mono hcs1Wf hStep2.2.2.2.2.1 hwf1]; exact hsc1_1
      refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st2, ar8, cs2, num1, den2, _, hStep08.1, hStep08.2.2.1, hwf1_2, hwf2, hDivPre,
        fun rc3 st3 ar9 cs3 q3 m9 hrc3 hStep3 => ?_⟩
      have hStep09 := CaStep.trans hStep08 hStep3
      dsimp only; refine ⟨fun h13 hwf3 hsc3 hDen3 hSp3 hm9 => ?_, fun h03 hm9 => ?_⟩
      · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
        have hsc3_1 := hsc3 hsc1_2 hsc2_1
        have hLogPreCond : (∃ z, caDen cs3.toRef q3 = some z ∧ (cs3.LogNonzero → z ≠ (0, 0))) ∨
            (∃ tag, q3 = .special tag) ∨ q3 = .rat 0 := by
          rcases hDefOrSp with ⟨z, hz, hSubNe, hAddNe⟩ | hSp
          · have hNumEq : caDen cs1.toRef num1 = some (CComplex.cAdd (1, 0) z) :=
              hDen1 (caFieldCompatible_of_scale_one (caFieldScale_zero hcsWf) hscX)
                _ _ (by simp [caDen, CReal.ofRat_one]) hz trivial
            have hDenEq : caDen cs2.toRef den2 = some (CComplex.cSub (1, 0) z) :=
              hDen2 (caFieldCompatible_of_scale_one (caFieldScale_zero hcs1Wf) hscX1)
                _ _ (by simp [caDen, CReal.ofRat_one])
                (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hz) trivial
            rcases (hDen3 (caFieldCompatible_of_scale_one hsc1_2 hsc2_1) hsc2_1).2.1
              _ _ (caDen_mono_ctx hcs1Wf hStep2.2.2.2.2.1 hNumEq) hDenEq hSubNe with hQEq | hQSp
            · exact Or.inl ⟨_, hQEq, fun _ => caComplexDiv_ne_zero hAddNe hSubNe⟩
            · exact Or.inr (Or.inl hQSp)
          · exact Or.inr (Or.inl (hSp3 (Or.inl (hSp1 (Or.inr hSp)))))
        -- 5. `ca_log(ctx, lg, q)`
        have hLogPre : (CaCtxFullAt L ctx st3 ar9 cs3 ⋆
            CaUnaryPre L st3 cs3 lg q q3
              (CaFullAt st3 q q3 ⋆ CaFullAt st2 num num1 ⋆ CaFullAt st2 den den2 ⋆
               CaFullAt st1 one (.rat 1) ⋆ CaFullSlot resPtr ⋆ R)) m9 :=
          caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm9)
            (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st2 num num1 ⋆
              CaFullAt st2 den den2 ⋆ CaFullAt st1 one (.rat 1) ⋆ CaFullSlot resPtr ⋆ R)
              (by framecalc using hR)))
        refine wp_call_spec hLog ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st3, ar9, cs3, q3, _, hStep09.1, hStep09.2.2.1, hwf3,
          ⟨hsc3_1, hLogPreCond⟩, hLogPre, fun rc4 st4 ar10 cs4 lg4 m10 hrc4 hStep4 => ?_⟩
        have hStep010 := CaStep.trans hStep09 hStep4
        dsimp only; refine ⟨fun h14 hwf4 hsc4 hDen4 hSp4 hm10 => ?_, fun h04 hm10 => ?_⟩
        · subst h14; fbranch hbad4 _hok4; · exact absurd hbad4 (by decide)
          wp_unfold
          have hsc4_1 := hsc4 hsc3_1
          -- 6. `ca_div_si(ctx, res, lg, 2)`
          have hDivSiPre : (CaCtxFullAt L ctx st4 ar10 cs4 ⋆
              CaUnaryPre L st4 cs4 resPtr lg lg4
                (CaFullAt st4 lg lg4 ⋆ CaFullAt st3 q q3 ⋆ CaFullAt st2 num num1 ⋆
                 CaFullAt st2 den den2 ⋆ CaFullAt st1 one (.rat 1) ⋆ R)) m10 :=
            caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm10)
              (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st3 q q3 ⋆
                CaFullAt st2 num num1 ⋆ CaFullAt st2 den den2 ⋆ CaFullAt st1 one (.rat 1) ⋆ R)
                (by framecalc using hR)))
          refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st4, ar10, cs4, lg4, _, hStep010.1, hStep010.2.2.1, hwf4, by decide, hDivSiPre,
            fun rc5 st5 ar11 cs5 xr m11 hrc5 hStep5 => ?_⟩
          have hStep011 := CaStep.trans hStep010 hStep5
          dsimp only; refine ⟨fun h15 hwfR hscR hDenR hSpR hm11 => ?_, fun h05 hm11 => ?_⟩
          · subst h15; wp_unfold
            obtain ⟨arF, harF, hExtF, hmF⟩ :=
              caCtxFullAt_retire_any (m := m11)
                (P := CaFullAt st4 lg lg4 ⋆ CaFullAt st3 q q3 ⋆ CaFullAt st2 num num1 ⋆
                      CaFullAt st2 den den2 ⋆ CaFullAt st1 one (.rat 1))
                hStep011.2.2.1 (by framecalc using hm11)
            refine (hQ 1#64 st5 arF cs5 xr m11 (Or.inr rfl)
              (CaStep.trans hStep011 (CaStep.of_arena hStep011.1 harF hExtF))).1 rfl
              hwfR (fun _ => hscR hsc4_1) (fun z hz ⟨_, hSubNe, hAddNe⟩ => ?_)
              (fun hSp => hSpR (hSp4 (hSp3 (Or.inl (hSp1 (Or.inr hSp))))))
              (by framecalc using hmF)
            have hNumEq : caDen cs1.toRef num1 = some (CComplex.cAdd (1, 0) z) :=
              hDen1 (caFieldCompatible_of_scale_one (caFieldScale_zero hcsWf) hscX)
                _ _ (by simp [caDen, CReal.ofRat_one]) hz trivial
            have hDenEq : caDen cs2.toRef den2 = some (CComplex.cSub (1, 0) z) :=
              hDen2 (caFieldCompatible_of_scale_one (caFieldScale_zero hcs1Wf) hscX1)
                _ _ (by simp [caDen, CReal.ofRat_one])
                (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hz) trivial
            rcases (hDen3 (caFieldCompatible_of_scale_one hsc1_2 hsc2_1) hsc2_1).2.1
              _ _ (caDen_mono_ctx hcs1Wf hStep2.2.2.2.2.1 hNumEq) hDenEq hSubNe with hQEq | hQSp
            · have hLgEq := hDen4 _ hQEq ⟨caComplexDiv_ne_zero hAddNe hSubNe, hsc3_1⟩
              have h2i : (BitVec.signExtend 64 (2 : BitVec 32)).toInt = 2 := by decide
              have hD := hDenR _ hLgEq (fun hlt => by rw [h2i] at hlt; omega)
              rw [h2i, show ((2 : Int) : Rat) = 2 from rfl] at hD
              exact Or.inl (by rw [hD, ← caComplexAtanh_eq_div_two])
            · exact Or.inr (hSpR (hSp4 hQSp))
          · subst h05; wp_unfold
            exact hFail st5 ar11 cs5 _ m11 hStep011 (by framecalc using hm11)
        · subst h04; fbranch _hok4 hbad4
          · wp_unfold; exact hFail st4 ar10 cs4 _ m10 hStep010 (by framecalc using hm10)
          · exact absurd rfl hbad4
      · subst h03; fbranch _hok3 hbad3
        · wp_unfold; exact hFail st3 ar9 cs3 _ m9 hStep09 (by framecalc using hm9)
        · exact absurd rfl hbad3
    · subst h02; fbranch _hok2 hbad2
      · wp_unfold
        have s1 :=
          sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
          (by framecalc using hm8 : (CaUnaryPre L st1 cs1 resPtr xPtr x R ⋆ _) m8)
        exact hFail st2 ar8 cs2 _ m8 hStep08 (by framecalc using s1)
      · exact absurd rfl hbad2
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold
      have s1 :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hm7 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m7)
      exact hFail st1 ar7 cs1 _ m7 hStep07 (by framecalc using s1)
    · exact absurd rfl hbad1

#assert_std3 ca_atanh_wp

end

end LeanQbe.T.Examples.Flint.Proofs
