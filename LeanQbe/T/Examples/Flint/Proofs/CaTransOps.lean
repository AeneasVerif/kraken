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

/-!
# FrameCalc WP Soundness Proofs for `ca_log_add_pos_int`, `ca_log`, `ca_atan`, `ca_atanh`
(`Flint/Proofs/CaTransOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for Fns 49–52 of `Flint/Src/Ca.lean`.
-/

set_option autoImplicit false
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

private theorem caOps_hdr144_to_slot {p : BitVec 64} {m : Mem 64}
    (h : region p 144 m) : CaFullSlot p m :=
  caHdrSlot_to_caFullSlot h

private theorem caOps_fullSlot_fullAt_to_unaryPre_ctx {L : CaCtxLayout} {ctx dst aPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {aE : CaElemRef}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaFullAt st aPtr aE ⋆ P) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs dst aPtr aE (CaFullAt st aPtr aE ⋆ P)) m :=
  caFullSlot_readable_to_unaryPre_ctx (fperm% hm)
    (fun _ hR => Or.inl (caFullAt_to_caReads (fperm% hR)))

private theorem caOps_fullSlot_twoFullAt_to_binPre_ctx {L : CaCtxLayout}
    {ctx dst aPtr bPtr : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {aE bE : CaElemRef} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaFullAt st aPtr aE ⋆
           CaFullAt st bPtr bE ⋆ P) m) :
    (CaCtxFullAt L ctx st ar cs ⋆
      CaBinPre L st cs dst aPtr bPtr aE bE (CaFullAt st aPtr aE ⋆ CaFullAt st bPtr bE ⋆ P)) m :=
  caFullSlot_readable_to_binPre_ctx (fperm% hm)
    (fun _ hR => Or.inl (caFullAt_to_caReads (fperm% hR)))
    (fun _ hR => Or.inl (caFullAt_to_caReads (fperm% hR)))

private theorem caOps_fullAt_to_unaryPre_self_ctx {L : CaCtxLayout} {ctx p : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {v : CaElemRef}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p v ⋆ P) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs p p v P) m := by
  obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (fperm% hm :
    (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p v ⋆ P)) m)
  exact sep_iff.mpr ⟨mC, mO, hu, hd, hC, caFullAt_to_unaryPre_self hO⟩

private theorem caOps_cMul_i_two :
    CComplex.cMul (0, 1) (CReal.ofRat 2, 0) = (0, CReal.ofRat 2) := by
  apply CComplex.ext <;>
    simp only [CComplex.cMul, CReal.zero_mul, CReal.mul_zero, CReal.one_mul,
      CReal.sub_zero, CReal.zero_add]

private theorem caOps_two_i_ne_zero : ((0 : CReal), CReal.ofRat 2) ≠ (0, 0) := fun h =>
  (by decide : (2 : Rat) ≠ 0) ((CReal.ofRat_inj (p := 2) (q := 0)).mp (congrArg Prod.snd h))

/-! ## 1. `ca_atan_wp` (Fn 51) & `ca_atanh_wp` (Fn 52) -/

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
    ⟨L, st, ar, cs, x, R, hst, har, hwfX, hDefOrSp, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (fperm% hmF)
  have hFailU : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaUnaryPre L st' cs' resPtr xPtr x R) m' →
      Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    fsep_apply [caTrans_unaryPre_to_caFullSlot] at hm'
    exact hFail st' ar' cs' P m' hSt' (fperm% hm')
  dsimp only [Func.wp, ca_atan, ca_atan_body]
  refine wp_load_of (caCtxFullAt_load_poly (ctxPtr := ctx) (fperm% hm)) ?_; fsteps_straight
  refine wp_load_of (caCtxFullAt_load_arena (ctxPtr := ctx) (fperm% hm)) ?_
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (fperm% hm) (fun ic ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (fperm% hm1) (fun ix ar2 m2 har2 hE2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (fperm% hm2) (fun num ar3 m3 har3 hE3 hm3 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
    (fperm% hm3) (fun den ar4 m4 har4 hE4 hm4 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har4 rfl 144#64 rfl (by decide)
    (fperm% hm4) (fun one ar5 m5 har5 hE5 hm5 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har5 rfl 144#64 rfl (by decide)
    (fperm% hm5) (fun q ar6 m6 har6 hE6 hm6 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har6 rfl 144#64 rfl (by decide)
    (fperm% hm6) (fun lg ar7 m7 har7 hE7 hm7 => ?_)
  have hE07 := ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2
    (ArenaState.Extends.trans hE3 (ArenaState.Extends.trans hE4
      (ArenaState.Extends.trans hE5 (ArenaState.Extends.trans hE6 hE7)))))
  have hStep07 := CaStep.of_arena (cs := cs) hst har7 hE07
  have hFailA : Q (0#64, ()) m7 := hFailU st ar7 cs _ m7 hStep07 (fperm% hm7)
  fguard_ok hFailA => hicNz
  fguard_ok hFailA => hixNz
  fguard_ok hFailA => hnumNz
  fguard_ok hFailA => hdenNz
  fguard_ok hFailA => honeNz
  fguard_ok hFailA => hqNz
  fguard_ok hFailA => hlgNz
  simp only [show ic ≠ 0#64 from hicNz, show ix ≠ 0#64 from hixNz, show num ≠ 0#64 from hnumNz,
    show den ≠ 0#64 from hdenNz, show one ≠ 0#64 from honeNz, show q ≠ 0#64 from hqNz,
    show lg ≠ 0#64 from hlgNz, ↓reduceIte] at hm7
  fsep_apply! [caOps_hdr144_to_slot] at hm7
  -- 1. `ca_one(ctx, one)`
  refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar7, cs, _, hst, har7, fperm% hm7, fun ar8 m8 har8 hE8 hm8 => ?_⟩
  have hStep08 := CaStep.trans hStep07 (CaStep.of_arena hst har8 hE8)
  dsimp only
  -- 2. `ca_i(ctx, ic)`
  refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar8, cs, _, hst, har8, fperm% hm8,
    fun rc1 st1 ar9 cs1 ic1 m9 hrc1 hStep1 => ?_⟩
  have hStep09 := CaStep.trans hStep08 hStep1
  dsimp only; refine ⟨fun h11 hwf1 hsc1 hDen1 hm9 => ?_, fun h01 hm9 => ?_⟩
  · subst h11; fguard_ok (fun h => absurd h (by decide))
    have hcs1Wf : cs1.Wf L :=
      (caCtxFullAt_unpack (fperm% hm9 : (CaCtxFullAt L ctx st1 ar9 cs1 ⋆ _) m9)).1
    fsep_apply [caTrans_unaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1] at hm9
    have hwfX1 := caElemWf_mono_ctx hStep1.2.2.2.2.1 hwfX
    have hscX1 : caFieldScale cs (caElemFieldIdx x) = 1 →
        caFieldScale cs1 (caElemFieldIdx x) = 1 := fun hscX => by
      rw [caFieldScale_elem_mono hcsWf hStep1.2.2.2.2.1 hwfX]; exact hscX
    -- 3. `ca_mul(ctx, ix, ic, x)`
    have hMulPre := caFullSlot_to_binPre_unary (m := m9)
      (P :=
        CaFullSlot num ⋆ CaFullSlot den ⋆ CaFullAt st one (.rat 1) ⋆ CaFullSlot q ⋆ CaFullSlot lg)
      (fperm% hm9)
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar9, cs1, ic1, x, _, hStep09.1, hStep09.2.2.1, hwf1, hwfX1, hMulPre,
      fun rc2 st2 ar10 cs2 ix2 m10 hrc2 hStep2 => ?_⟩
    have hStep010 := CaStep.trans hStep09 hStep2
    dsimp only; refine ⟨fun h12 hwf2 hsc2 hDen2 _ hSp2 hm10 => ?_, fun h02 hm10 => ?_⟩
    · subst h12; fguard_ok (fun h => absurd h (by decide))
      have hsc2_1 : caFieldScale cs (caElemFieldIdx x) = 1 →
          caFieldScale cs2 (caElemFieldIdx ix2) = 1 := fun h => hsc2 hsc1 (hscX1 h)
      have hcs2Wf : cs2.Wf L :=
        (caCtxFullAt_unpack (fperm% hm10 : (CaCtxFullAt L ctx st2 ar10 cs2 ⋆ _) m10)).1
      fsep_apply [caTrans_unaryPre_to_caFullSlot,
        CaFullAt.mono (p := one) (PoolState.Extends.trans hStep1.2.1 hStep2.2.1)] at hm10
      -- 4. `ca_add(ctx, num, one, ix)`
      have hAddPre := caOps_fullSlot_twoFullAt_to_binPre_ctx (m := m10)
        (dst := num) (aPtr := one) (bPtr := ix) (aE := .rat 1) (bE := ix2)
        (P := CaFullAt st1 ic ic1 ⋆ CaFullSlot den ⋆ CaFullSlot q ⋆ CaFullSlot lg ⋆
              CaFullSlot resPtr ⋆ R) (fperm% hm10)
      refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st2, ar10, cs2, .rat 1, ix2, _, hStep010.1, hStep010.2.2.1, trivial, hwf2, hAddPre,
        fun rc3 st3 ar11 cs3 num3 m11 hrc3 hStep3 => ?_⟩
      have hStep011 := CaStep.trans hStep010 hStep3
      dsimp only; refine ⟨fun h13 hwf3 hsc3 hDen3 hSp3 hm11 => ?_, fun h03 hm11 => ?_⟩
      · subst h13; fguard_ok (fun h => absurd h (by decide))
        have hsc3_1 : caFieldScale cs (caElemFieldIdx x) = 1 →
            caFieldScale cs3 (caElemFieldIdx num3) = 1 :=
          fun h => hsc3 (caFieldScale_zero hcs2Wf) (hsc2_1 h)
        have hcs3Wf : cs3.Wf L :=
          (caCtxFullAt_unpack (fperm% hm11 : (CaCtxFullAt L ctx st3 ar11 cs3 ⋆ _) m11)).1
        fsep_apply! [CaFullAt.mono hStep3.2.1] at hm11
        -- 5. `ca_sub(ctx, den, one, ix)`
        have hSubPre := caOps_fullSlot_twoFullAt_to_binPre_ctx (m := m11)
          (dst := den) (aPtr := one) (bPtr := ix) (aE := .rat 1) (bE := ix2)
          (P := CaFullAt st3 num num3 ⋆ CaFullAt st1 ic ic1 ⋆ CaFullSlot q ⋆ CaFullSlot lg ⋆
                CaFullSlot resPtr ⋆ R) (fperm% hm11)
        have hwf2_3 := caElemWf_mono_ctx hStep3.2.2.2.2.1 hwf2
        have hsc2_3 : caFieldScale cs (caElemFieldIdx x) = 1 →
            caFieldScale cs3 (caElemFieldIdx ix2) = 1 := fun h => by
          rw [caFieldScale_elem_mono hcs2Wf hStep3.2.2.2.2.1 hwf2]; exact hsc2_1 h
        refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st3, ar11, cs3, .rat 1, ix2, _, hStep011.1, hStep011.2.2.1, trivial, hwf2_3,
          hSubPre, fun rc4 st4 ar12 cs4 den4 m12 hrc4 hStep4 => ?_⟩
        have hStep012 := CaStep.trans hStep011 hStep4
        dsimp only; refine ⟨fun h14 hwf4 hsc4 hDen4 hSp4 hm12 => ?_, fun h04 hm12 => ?_⟩
        · subst h14; fguard_ok (fun h => absurd h (by decide))
          have hsc4_1 : caFieldScale cs (caElemFieldIdx x) = 1 →
              caFieldScale cs4 (caElemFieldIdx den4) = 1 :=
            fun h => hsc4 (caFieldScale_zero hcs3Wf) (hsc2_3 h)
          fsep_apply [CaFullAt.mono (p := num) hStep4.2.1] at hm12
          -- 6. `ca_div(ctx, q, num, den)`
          have hDiv1Pre := caOps_fullSlot_twoFullAt_to_binPre_ctx (m := m12)
            (dst := q) (aPtr := num) (bPtr := den) (aE := num3) (bE := den4)
            (P := CaFullAt st3 one (.rat 1) ⋆ CaFullAt st3 ix ix2 ⋆ CaFullAt st1 ic ic1 ⋆
                  CaFullSlot lg ⋆ CaFullSlot resPtr ⋆ R) (fperm% hm12)
          have hwf3_4 := caElemWf_mono_ctx hStep4.2.2.2.2.1 hwf3
          have hsc3_4 : caFieldScale cs (caElemFieldIdx x) = 1 →
              caFieldScale cs4 (caElemFieldIdx num3) = 1 := fun h => by
            rw [caFieldScale_elem_mono hcs3Wf hStep4.2.2.2.2.1 hwf3]; exact hsc3_1 h
          refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st4, ar12, cs4, num3, den4, _, hStep012.1, hStep012.2.2.1, hwf3_4, hwf4,
            hDiv1Pre, fun rc5 st5 ar13 cs5 q5 m13 hrc5 hStep5 => ?_⟩
          have hStep013 := CaStep.trans hStep012 hStep5
          dsimp only; refine ⟨fun h15 hwf5 hsc5 _ hDen5 _ hSp5 hm13 => ?_, fun h05 hm13 => ?_⟩
          · subst h15; fguard_ok (fun h => absurd h (by decide))
            have hsc5_1 : caFieldScale cs (caElemFieldIdx x) = 1 →
                caFieldScale cs5 (caElemFieldIdx q5) = 1 := fun h => hsc5 (hsc3_4 h) (hsc4_1 h)
            have hLogPreCond : (∃ z, caDen cs5.toRef q5 = some z) ∨
                ∃ tag, q5 = .special tag := by
              rcases hDefOrSp with ⟨z, hz, hSubNe⟩ | hSp
              · have hIxEq := hDen2 _ _ hDen1 (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hz)
                have hNumEq : caDen cs3.toRef num3 =
                    some (CComplex.cAdd (1, 0) (CComplex.cMul (0, 1) z)) :=
                  hDen3 ((1 : CReal), (0 : CReal)) _
                    (by simp [caDen, CReal.ofRat_one]) hIxEq trivial
                have hDenEq : caDen cs4.toRef den4 =
                    some (CComplex.cSub (1, 0) (CComplex.cMul (0, 1) z)) :=
                  hDen4 ((1 : CReal), (0 : CReal)) _ (by simp [caDen, CReal.ofRat_one])
                    (caDen_mono_ctx hcs2Wf hStep3.2.2.2.2.1 hIxEq) trivial
                exact Or.inl
                  ⟨_, hDen5 _ _ (caDen_mono_ctx hcs3Wf hStep4.2.2.2.2.1 hNumEq) hDenEq hSubNe⟩
              · exact Or.inr (hSp5 (Or.inl (hSp3 (Or.inr (hSp2 (Or.inr hSp))))))
            -- 7. `ca_log(ctx, lg, q)`
            have hLogPre := caOps_fullSlot_fullAt_to_unaryPre_ctx (m := m13)
              (dst := lg) (aPtr := q) (aE := q5)
              (P := CaFullAt st4 num num3 ⋆ CaFullAt st4 den den4 ⋆ CaFullAt st3 one (.rat 1) ⋆
                    CaFullAt st3 ix ix2 ⋆ CaFullAt st1 ic ic1 ⋆ CaFullSlot resPtr ⋆ R) (fperm% hm13)
            refine wp_call_spec hLog ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st5, ar13, cs5, q5, _, hStep013.1, hStep013.2.2.1, hwf5,
              hLogPreCond, hLogPre, fun rc6 st6 ar14 cs6 lg6 m14 hrc6 hStep6 => ?_⟩
            have hStep014 := CaStep.trans hStep013 hStep6
            dsimp only; refine ⟨fun h16 hwf6 hsc6 hDen6 hSp6 hm14 => ?_, fun h06 hm14 => ?_⟩
            · subst h16; fguard_ok (fun h => absurd h (by decide)); fsteps_straight
              have hsc6_1 : caFieldScale cs (caElemFieldIdx x) = 1 →
                  caFieldScale cs6 (caElemFieldIdx lg6) = 1 := fun h => hsc6 (hsc5_1 h)
              have hcs6Wf : cs6.Wf L :=
                (caCtxFullAt_unpack
                  (fperm% hm14 : (CaCtxFullAt L ctx st6 ar14 cs6 ⋆ _) m14)).1
              have hPool16 := PoolState.Extends.trans hStep2.2.1 (PoolState.Extends.trans hStep3.2.1
                (PoolState.Extends.trans hStep4.2.1
                  (PoolState.Extends.trans hStep5.2.1 hStep6.2.1)))
              have hCs16 := CaCtxState.Extends.trans hStep2.2.2.2.2.1
                (CaCtxState.Extends.trans hStep3.2.2.2.2.1
                  (CaCtxState.Extends.trans hStep4.2.2.2.2.1
                    (CaCtxState.Extends.trans hStep5.2.2.2.2.1 hStep6.2.2.2.2.1)))
              fsep_apply [CaFullAt.mono (p := ic) hPool16] at hm14
              -- 8. `ca_mul_si(ctx, ic, ic, 2)`
              have hMsPre := caOps_fullAt_to_unaryPre_self_ctx (m := m14) (p := ic) (v := ic1)
                (P := CaFullAt st6 lg lg6 ⋆ CaFullAt st5 q q5 ⋆ CaFullAt st4 num num3 ⋆
                      CaFullAt st4 den den4 ⋆ CaFullAt st3 one (.rat 1) ⋆ CaFullAt st3 ix ix2 ⋆
                      CaFullSlot resPtr ⋆ R) (fperm% hm14)
              have hwfIc6 := caElemWf_mono_ctx hCs16 hwf1
              have hscIc6 : caFieldScale cs6 (caElemFieldIdx ic1) = 1 := by
                rw [caFieldScale_elem_mono hcs1Wf hCs16 hwf1]; exact hsc1
              refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
              refine
                ⟨L, st6, ar14, cs6, ic1, _, hStep014.1, hStep014.2.2.1, hwfIc6, trivial, hMsPre,
                fun rc7 st7 ar15 cs7 ic7 m15 hrc7 hStep7 => ?_⟩
              have hStep015 := CaStep.trans hStep014 hStep7
              dsimp only; refine ⟨fun h17 hwf7 hsc7 hDen7 _ hm15 => ?_, fun h07 hm15 => ?_⟩
              · subst h17; fguard_ok (fun h => absurd h (by decide))
                have hsc7_1 := hsc7 hscIc6
                fsep_apply [CaFullAt.mono (p := lg) hStep7.2.1] at hm15
                -- 9. `ca_div(ctx, res, lg, ic)`
                have hDiv2Pre := caOps_fullSlot_twoFullAt_to_binPre_ctx (m := m15)
                  (dst := resPtr) (aPtr := lg) (bPtr := ic) (aE := lg6) (bE := ic7)
                  (P := CaFullAt st5 q q5 ⋆ CaFullAt st4 num num3 ⋆ CaFullAt st4 den den4 ⋆
                        CaFullAt st3 one (.rat 1) ⋆ CaFullAt st3 ix ix2 ⋆ R) (fperm% hm15)
                have hwfLg7 := caElemWf_mono_ctx hStep7.2.2.2.2.1 hwf6
                have hscLg7 : caFieldScale cs (caElemFieldIdx x) = 1 →
                    caFieldScale cs7 (caElemFieldIdx lg6) = 1 := fun h => by
                  rw [caFieldScale_elem_mono hcs6Wf hStep7.2.2.2.2.1 hwf6]; exact hsc6_1 h
                refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
                refine ⟨L, st7, ar15, cs7, lg6, ic7, _, hStep015.1, hStep015.2.2.1, hwfLg7, hwf7,
                  hDiv2Pre, fun rc8 st8 ar16 cs8 xr m16 hrc8 hStep8 => ?_⟩
                have hStep016 := CaStep.trans hStep015 hStep8
                dsimp only; refine ⟨fun h18 hwfR hscR _ hDenR _ hSpR hm16 => ?_, fun h08 hm16 => ?_⟩
                · subst h18; fsteps_straight
                  obtain ⟨arF, harF, hExtF, hmF⟩ :=
                    caCtxFullAt_retire_any (m := m16)
                      (P := CaFullAt st7 lg lg6 ⋆ CaFullAt st7 ic ic7 ⋆ CaFullAt st5 q q5 ⋆
                            CaFullAt st4 num num3 ⋆ CaFullAt st4 den den4 ⋆
                            CaFullAt st3 one (.rat 1) ⋆ CaFullAt st3 ix ix2)
                      hStep016.2.2.1 (fperm% hm16)
                  refine (hQ 1#64 st8 arF cs8 xr m16 (Or.inr rfl)
                    (CaStep.trans hStep016 (CaStep.of_arena hStep016.1 harF hExtF))).1 rfl
                    hwfR (fun h => hscR (hscLg7 h) hsc7_1) (fun z hz ⟨hSubNe, hAddNe⟩ => ?_)
                    (fun hSp =>
                      hSpR (Or.inl (hSp6 (hSp5 (Or.inl (hSp3 (Or.inr (hSp2 (Or.inr hSp)))))))))
                    (fperm% hmF)
                  have hIxEq := hDen2 _ _ hDen1 (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hz)
                  have hNumEq : caDen cs3.toRef num3 =
                      some (CComplex.cAdd (1, 0) (CComplex.cMul (0, 1) z)) :=
                    hDen3 _ _ (by simp [caDen, CReal.ofRat_one]) hIxEq trivial
                  have hDenEq : caDen cs4.toRef den4 =
                      some (CComplex.cSub (1, 0) (CComplex.cMul (0, 1) z)) :=
                    hDen4 _ _ (by simp [caDen, CReal.ofRat_one])
                      (caDen_mono_ctx hcs2Wf hStep3.2.2.2.2.1 hIxEq) trivial
                  have hQEq :=
                    hDen5 _ _ (caDen_mono_ctx hcs3Wf hStep4.2.2.2.2.1 hNumEq) hDenEq hSubNe
                  have hLgEq := hDen6 _ hQEq (caComplexDiv_ne_zero hAddNe hSubNe)
                  have h2i : (2#64 : BitVec 64).toInt = 2 := by decide
                  have h2iEq : caDen cs7.toRef ic7 = some (0, CReal.ofRat 2) := by
                    have h := hDen7 _ (caDen_mono_ctx hcs1Wf hCs16 hDen1)
                      (fun hlt => absurd (h2i ▸ hlt) (by decide))
                    rw [h2i, show ((2 : Int) : Rat) = 2 from rfl] at h
                    rwa [caOps_cMul_i_two] at h
                  have hEq := hDenR _ _
                    (caDen_mono_ctx hcs6Wf hStep7.2.2.2.2.1 hLgEq) h2iEq caOps_two_i_ne_zero
                  rw [hEq, ← caComplexAtan_eq_div_two_i]
                · subst h08; fsteps_straight
                  exact hFail st8 ar16 cs8 _ m16 hStep016 (fperm% hm16)
              · subst h07; fguard_split _, _ =>
                  exact hFail st7 ar15 cs7 _ m15 hStep015 (fperm% hm15)
            · subst h06; fguard_split _, _ => exact hFail st6 ar14 cs6 _ m14 hStep014 (fperm% hm14)
          · subst h05; fguard_split _, _ => exact hFail st5 ar13 cs5 _ m13 hStep013 (fperm% hm13)
        · subst h04; fguard_split _, _ => exact hFail st4 ar12 cs4 _ m12 hStep012 (fperm% hm12)
      · subst h03; fguard_split _, _ => exact hFail st3 ar11 cs3 _ m11 hStep011 (fperm% hm11)
    · subst h02; fguard_split _, _ =>
        fsep_apply [caTrans_unaryPre_to_caFullSlot] at hm10
        exact hFail st2 ar10 cs2 _ m10 hStep010 (fperm% hm10)
  · subst h01; fguard_split _, _ =>
      fsep_apply [caTrans_unaryPre_to_caFullSlot] at hm9
      exact hFail st1 ar9 cs1 _ m9 hStep09 (fperm% hm9)

#assert_std3 ca_atan_wp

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
    ⟨L, st, ar, cs, x, R, hst, har, hwfX, hDefOrSp, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (fperm% hmF)
  have hFailU : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaUnaryPre L st' cs' resPtr xPtr x R) m' →
      Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    fsep_apply [caTrans_unaryPre_to_caFullSlot] at hm'
    exact hFail st' ar' cs' P m' hSt' (fperm% hm')
  dsimp only [Func.wp, ca_atanh, ca_atanh_body]
  refine wp_load_of (caCtxFullAt_load_poly (ctxPtr := ctx) (fperm% hm)) ?_; fsteps_straight
  refine wp_load_of (caCtxFullAt_load_arena (ctxPtr := ctx) (fperm% hm)) ?_
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (fperm% hm) (fun one ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (fperm% hm1) (fun num ar2 m2 har2 hE2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (fperm% hm2) (fun den ar3 m3 har3 hE3 hm3 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
    (fperm% hm3) (fun q ar4 m4 har4 hE4 hm4 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har4 rfl 144#64 rfl (by decide)
    (fperm% hm4) (fun lg ar5 m5 har5 hE5 hm5 => ?_)
  have hE05 := ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2
    (ArenaState.Extends.trans hE3 (ArenaState.Extends.trans hE4 hE5)))
  have hStep05 := CaStep.of_arena (cs := cs) hst har5 hE05
  have hFailA : Q (0#64, ()) m5 := hFailU st ar5 cs _ m5 hStep05 (fperm% hm5)
  fguard_ok hFailA => honeNz
  fguard_ok hFailA => hnumNz
  fguard_ok hFailA => hdenNz
  fguard_ok hFailA => hqNz
  fguard_ok hFailA => hlgNz
  simp only [show one ≠ 0#64 from honeNz, show num ≠ 0#64 from hnumNz, show den ≠ 0#64 from hdenNz,
    show q ≠ 0#64 from hqNz, show lg ≠ 0#64 from hlgNz, ↓reduceIte] at hm5
  fsep_apply! [caOps_hdr144_to_slot] at hm5
  -- 1. `ca_one(ctx, one)`
  refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar5, cs, _, hst, har5, fperm% hm5, fun ar6 m6 har6 hE6 hm6 => ?_⟩
  have hStep06 := CaStep.trans hStep05 (CaStep.of_arena hst har6 hE6)
  dsimp only
  -- 2. `ca_add(ctx, num, one, x)`
  have hAddPre := caFullSlot_to_binPre_unary (m := m6)
    (P := CaFullSlot den ⋆ CaFullSlot q ⋆ CaFullSlot lg) (fperm% hm6)
  refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar6, cs, .rat 1, x, _, hst, har6, trivial, hwfX, hAddPre,
    fun rc1 st1 ar7 cs1 num1 m7 hrc1 hStep1 => ?_⟩
  have hStep07 := CaStep.trans hStep06 hStep1
  dsimp only; refine ⟨fun h11 hwf1 hsc1 hDen1 hSp1 hm7 => ?_, fun h01 hm7 => ?_⟩
  · subst h11; fguard_ok (fun h => absurd h (by decide))
    have hsc1_1 : caFieldScale cs (caElemFieldIdx x) = 1 →
        caFieldScale cs1 (caElemFieldIdx num1) = 1 :=
      fun h => hsc1 (caFieldScale_zero hcsWf) h
    have hcs1Wf : cs1.Wf L :=
      (caCtxFullAt_unpack (fperm% hm7 : (CaCtxFullAt L ctx st1 ar7 cs1 ⋆ _) m7)).1
    fsep_apply [caTrans_unaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1,
      CaFullAt.mono (p := one) hStep1.2.1] at hm7
    -- 3. `ca_sub(ctx, den, one, x)`
    have hSubPre := caFullSlot_to_binPre_unary (m := m7)
      (P := CaFullAt st1 num num1 ⋆ CaFullSlot q ⋆ CaFullSlot lg) (fperm% hm7)
    have hwfX1 := caElemWf_mono_ctx hStep1.2.2.2.2.1 hwfX
    have hscX1 : caFieldScale cs (caElemFieldIdx x) = 1 →
        caFieldScale cs1 (caElemFieldIdx x) = 1 := fun hscX => by
      rw [caFieldScale_elem_mono hcsWf hStep1.2.2.2.2.1 hwfX]; exact hscX
    refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar7, cs1, .rat 1, x, _, hStep07.1, hStep07.2.2.1, trivial, hwfX1, hSubPre,
      fun rc2 st2 ar8 cs2 den2 m8 hrc2 hStep2 => ?_⟩
    have hStep08 := CaStep.trans hStep07 hStep2
    dsimp only; refine ⟨fun h12 hwf2 hsc2 hDen2 hSp2 hm8 => ?_, fun h02 hm8 => ?_⟩
    · subst h12; fguard_ok (fun h => absurd h (by decide))
      have hsc2_1 : caFieldScale cs (caElemFieldIdx x) = 1 →
          caFieldScale cs2 (caElemFieldIdx den2) = 1 :=
        fun h => hsc2 (caFieldScale_zero hcs1Wf) (hscX1 h)
      fsep_apply [caTrans_unaryPre_to_caFullSlot, CaFullAt.mono (p := num) hStep2.2.1] at hm8
      -- 4. `ca_div(ctx, q, num, den)`
      have hDivPre := caOps_fullSlot_twoFullAt_to_binPre_ctx (m := m8)
        (dst := q) (aPtr := num) (bPtr := den) (aE := num1) (bE := den2)
        (P := CaFullAt st1 one (.rat 1) ⋆ CaFullSlot lg ⋆ CaFullSlot resPtr ⋆ R) (fperm% hm8)
      have hwf1_2 := caElemWf_mono_ctx hStep2.2.2.2.2.1 hwf1
      have hsc1_2 : caFieldScale cs (caElemFieldIdx x) = 1 →
          caFieldScale cs2 (caElemFieldIdx num1) = 1 := fun h => by
        rw [caFieldScale_elem_mono hcs1Wf hStep2.2.2.2.2.1 hwf1]; exact hsc1_1 h
      refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st2, ar8, cs2, num1, den2, _, hStep08.1, hStep08.2.2.1, hwf1_2, hwf2, hDivPre,
        fun rc3 st3 ar9 cs3 q3 m9 hrc3 hStep3 => ?_⟩
      have hStep09 := CaStep.trans hStep08 hStep3
      dsimp only; refine ⟨fun h13 hwf3 hsc3 _ hDen3 _ hSp3 hm9 => ?_, fun h03 hm9 => ?_⟩
      · subst h13; fguard_ok (fun h => absurd h (by decide))
        have hsc3_1 : caFieldScale cs (caElemFieldIdx x) = 1 →
            caFieldScale cs3 (caElemFieldIdx q3) = 1 := fun h => hsc3 (hsc1_2 h) (hsc2_1 h)
        have hLogPreCond : (∃ z, caDen cs3.toRef q3 = some z) ∨ ∃ tag, q3 = .special tag := by
          rcases hDefOrSp with ⟨z, hz, hSubNe⟩ | hSp
          · have hNumEq : caDen cs1.toRef num1 = some (CComplex.cAdd (1, 0) z) :=
              hDen1 _ _ (by simp [caDen, CReal.ofRat_one]) hz trivial
            have hDenEq : caDen cs2.toRef den2 = some (CComplex.cSub (1, 0) z) :=
              hDen2 _ _ (by simp [caDen, CReal.ofRat_one])
                (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hz) trivial
            exact Or.inl
              ⟨_, hDen3 _ _ (caDen_mono_ctx hcs1Wf hStep2.2.2.2.2.1 hNumEq) hDenEq hSubNe⟩
          · exact Or.inr (hSp3 (Or.inl (hSp1 (Or.inr hSp))))
        -- 5. `ca_log(ctx, lg, q)`
        have hLogPre := caOps_fullSlot_fullAt_to_unaryPre_ctx (m := m9)
          (dst := lg) (aPtr := q) (aE := q3)
          (P := CaFullAt st2 num num1 ⋆ CaFullAt st2 den den2 ⋆ CaFullAt st1 one (.rat 1) ⋆
                CaFullSlot resPtr ⋆ R) (fperm% hm9)
        refine wp_call_spec hLog ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st3, ar9, cs3, q3, _, hStep09.1, hStep09.2.2.1, hwf3,
          hLogPreCond, hLogPre, fun rc4 st4 ar10 cs4 lg4 m10 hrc4 hStep4 => ?_⟩
        have hStep010 := CaStep.trans hStep09 hStep4
        dsimp only; refine ⟨fun h14 hwf4 hsc4 hDen4 hSp4 hm10 => ?_, fun h04 hm10 => ?_⟩
        · subst h14; fguard_ok (fun h => absurd h (by decide)); fsteps_straight
          have hsc4_1 : caFieldScale cs (caElemFieldIdx x) = 1 →
              caFieldScale cs4 (caElemFieldIdx lg4) = 1 := fun h => hsc4 (hsc3_1 h)
          -- 6. `ca_div_si(ctx, res, lg, 2)`
          have hDivSiPre := caOps_fullSlot_fullAt_to_unaryPre_ctx (m := m10)
            (dst := resPtr) (aPtr := lg) (aE := lg4)
            (P := CaFullAt st3 q q3 ⋆ CaFullAt st2 num num1 ⋆ CaFullAt st2 den den2 ⋆
                  CaFullAt st1 one (.rat 1) ⋆ R) (fperm% hm10)
          refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st4, ar10, cs4, lg4, _, hStep010.1, hStep010.2.2.1, hwf4, by decide, hDivSiPre,
            fun rc5 st5 ar11 cs5 xr m11 hrc5 hStep5 => ?_⟩
          have hStep011 := CaStep.trans hStep010 hStep5
          dsimp only; refine ⟨fun h15 hwfR hscR hDenR hSpR hm11 => ?_, fun h05 hm11 => ?_⟩
          · subst h15; fsteps_straight
            obtain ⟨arF, harF, hExtF, hmF⟩ :=
              caCtxFullAt_retire_any (m := m11)
                (P := CaFullAt st4 lg lg4 ⋆ CaFullAt st3 q q3 ⋆ CaFullAt st2 num num1 ⋆
                      CaFullAt st2 den den2 ⋆ CaFullAt st1 one (.rat 1))
                hStep011.2.2.1 (fperm% hm11)
            refine (hQ 1#64 st5 arF cs5 xr m11 (Or.inr rfl)
              (CaStep.trans hStep011 (CaStep.of_arena hStep011.1 harF hExtF))).1 rfl
              hwfR (fun h => hscR (hsc4_1 h)) (fun z hz ⟨hSubNe, hAddNe⟩ => ?_)
              (fun hSp => hSpR (hSp4 (hSp3 (Or.inl (hSp1 (Or.inr hSp))))))
              (fperm% hmF)
            have hNumEq : caDen cs1.toRef num1 = some (CComplex.cAdd (1, 0) z) :=
              hDen1 _ _ (by simp [caDen, CReal.ofRat_one]) hz trivial
            have hDenEq : caDen cs2.toRef den2 = some (CComplex.cSub (1, 0) z) :=
              hDen2 _ _ (by simp [caDen, CReal.ofRat_one])
                (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hz) trivial
            have hQEq :=
              hDen3 _ _ (caDen_mono_ctx hcs1Wf hStep2.2.2.2.2.1 hNumEq) hDenEq hSubNe
            have hLgEq := hDen4 _ hQEq (caComplexDiv_ne_zero hAddNe hSubNe)
            have h2i : (2#64 : BitVec 64).toInt = 2 := by decide
            have hD := hDenR _ hLgEq (fun hlt => absurd (h2i ▸ hlt) (by decide))
            rw [h2i, show ((2 : Int) : Rat) = 2 from rfl] at hD
            rw [hD, ← caComplexAtanh_eq_div_two]
          · subst h05; fsteps_straight
            exact hFail st5 ar11 cs5 _ m11 hStep011 (fperm% hm11)
        · subst h04; fguard_split _, _ => exact hFail st4 ar10 cs4 _ m10 hStep010 (fperm% hm10)
      · subst h03; fguard_split _, _ => exact hFail st3 ar9 cs3 _ m9 hStep09 (fperm% hm9)
    · subst h02; fguard_split _, _ =>
        fsep_apply [caTrans_unaryPre_to_caFullSlot] at hm8
        exact hFail st2 ar8 cs2 _ m8 hStep08 (fperm% hm8)
  · subst h01; fguard_split _, _ =>
      fsep_apply [caTrans_unaryPre_to_caFullSlot] at hm7
      exact hFail st1 ar7 cs1 _ m7 hStep07 (fperm% hm7)

#assert_std3 ca_atanh_wp

end

end LeanQbe.T.Examples.Flint.Proofs
