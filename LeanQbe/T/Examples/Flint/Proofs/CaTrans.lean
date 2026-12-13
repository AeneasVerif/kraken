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
# FrameCalc WP Soundness Proofs for `ca_exp_single`, `ca_exp`, `ca_cos`, `ca_sin`
(`Flint/Proofs/CaTrans.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for Fns 45–48 of `Flint/Src/Ca.lean`.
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

/-! ## 1. Shared Transcendental Separation-Logic Mini-Kit -/

theorem caTrans_unaryPre_mono {L : CaCtxLayout} {st st' : PoolState} {cs cs' : CaCtxState}
    {resPtr xPtr : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hSt : st.Extends st') (hCs : cs.Extends cs')
    (hm : CaUnaryPre L st cs resPtr xPtr x R m) :
    CaUnaryPre L st' cs' resPtr xPtr x R m := by
  unfold CaUnaryPre at hm ⊢
  by_cases hEq : resPtr = xPtr
  · subst hEq; simp only [↓reduceIte] at hm ⊢
    obtain ⟨mA, mB, rfl, hd, hA, _, hB⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨mA, mB, rfl, hd, CaFullAt.mono hSt hA, fun h => absurd rfl h, hB⟩
  · simp only [hEq, ↓reduceIte] at hm ⊢
    obtain ⟨mA, mB, rfl, hd, hA, hRd, hB⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨mA, mB, rfl, hd, hA, fun h => CaReadable.mono hSt hCs (hRd h), hB⟩

theorem caTrans_unaryPre_to_caFullSlot {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {resPtr xPtr : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CaUnaryPre L st cs resPtr xPtr x R m) :
    (CaFullSlot resPtr ⋆ R) m := by
  unfold CaUnaryPre at hm
  by_cases hEq : resPtr = xPtr
  · subst hEq; simp only [↓reduceIte] at hm
    obtain ⟨mA, mB, rfl, hd, hA, _, hB⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨mA, mB, rfl, hd, caFullAt_to_caFullSlot hA, hB⟩
  · simp only [hEq, ↓reduceIte] at hm
    obtain ⟨mA, mB, rfl, hd, hA, _, hB⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨mA, mB, rfl, hd, hA, hB⟩

theorem caUnaryPre_to_caReadable {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {resPtr xPtr : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CaUnaryPre L st cs resPtr xPtr x R m) :
    CaReadable L st cs m xPtr x := by
  unfold CaUnaryPre at hm
  by_cases hEq : resPtr = xPtr
  · subst hEq; simp only [↓reduceIte] at hm
    obtain ⟨mA, mB, rfl, hd, hA, _, _⟩ := sep_iff.mp hm
    exact Or.inl (caFullAt_to_caReads (R := fun m0 => m0 = mB)
      (sep_iff.mpr ⟨mA, mB, rfl, hd, hA, rfl⟩))
  · simp only [hEq, ↓reduceIte] at hm
    obtain ⟨mA, mB, rfl, hd, _, hRd, _⟩ := sep_iff.mp hm
    exact CaReadable.mono_mem memSub_union_right (hRd hEq)

theorem caUnaryPre_to_caReads_full {L : CaCtxLayout} {ctx resPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef}
    {R P : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R ⋆ P) m) :
    CaReads st m xPtr x := by
  obtain ⟨mL, mP, rfl, hdP, hL, _⟩ := sep_iff.mp hm
  obtain ⟨mCtx, mU, rfl, hdCU, hCtx, hU⟩ := sep_iff.mp hL
  have hPair : (CaCtxFullAt L ctx st ar cs ⋆ CaReadPre L st cs xPtr x (fun m0 => m0 = mU))
      (mCtx.union mU) := sep_iff.mpr ⟨mCtx, mU, rfl, hdCU, hCtx, ⟨caUnaryPre_to_caReadable hU, rfl⟩⟩
  exact CaReads.mono_mem (memSub_union_left hdP) (caReadable_to_caReads_full hPair)

theorem caFullAt_ne_caUnaryPre_x {L : CaCtxLayout} {ctx p resPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {v x : CaElemRef}
    {R P : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullAt st p v ⋆ CaCtxFullAt L ctx st ar cs ⋆
           CaUnaryPre L st cs resPtr xPtr x R ⋆ P) m) :
    p ≠ xPtr := by
  intro hEq; subst hEq
  obtain ⟨mA, mRest, hu, hd, hA, hRest⟩ := sep_iff.mp (by framecalc using hm :
    (CaFullAt st p v ⋆ (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr p x R ⋆ P)) m)
  have hRd : CaReads st mRest p x := caUnaryPre_to_caReads_full hRest
  have hldR : ∃ w : BitVec 64, loadVal mRest i64 p = some w := by
    cases x with
    | rat _ => exact ⟨0#64, hRd.1⟩
    | nf fi _ => exact ⟨BitVec.ofNat 64 fi, hRd.1⟩
    | mpolyQ fi _ _ => exact ⟨BitVec.ofNat 64 fi, hRd.1⟩
    | special _ => exact hRd.1
  obtain ⟨wR, hwR⟩ := hldR
  have hMemR : p ∈ mRest := by
    simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hwR
    obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := hwR
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)
  have hMemA : p ∈ mA := by
    obtain ⟨DA, hDA⟩ := caFullAt_to_caFullSlot hA
    obtain ⟨mH, _, rfl, hdH, hH, _⟩ := sep_iff.mp hDA
    unfold CaHdrSlot at hH
    rw [show (144 : Nat) = 8 + 136 by decide, region_split (by decide)] at hH
    obtain ⟨m8, _, rfl, hd8, h8, _⟩ := sep_iff.mp hH
    obtain ⟨w0, hw0⟩ := region8_to_cell64 h8
    have hv := loadVal_of_memSub (memSub_trans (memSub_union_left hd8) (memSub_union_left hdH))
      (loadVal_cell64 (by framecalc using hw0))
    simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := hv
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)
  exact (eq_empty_iff_forall_not_mem.mp hd p)
    (by rw [inter_eq, mem_inter_iff]; exact ⟨hMemA, hMemR⟩)

theorem caFullAt_to_binPre_self_unary {L : CaCtxLayout} {ctx p resPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {v x : CaElemRef}
    {R P : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p v ⋆
           (CaUnaryPre L st cs resPtr xPtr x R ⋆ P)) m) :
    (CaCtxFullAt L ctx st ar cs ⋆
      CaBinPre L st cs p p xPtr v x (CaUnaryPre L st cs resPtr xPtr x R ⋆ P)) m := by
  have hNe : p ≠ xPtr := caFullAt_ne_caUnaryPre_x (m := m) (by framecalc using hm)
  obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p v ⋆
      (CaUnaryPre L st cs resPtr xPtr x R ⋆ P))) m)
  obtain ⟨mP, mRest, rfl, hdPR, hP, hRest⟩ := sep_iff.mp hO
  refine sep_iff.mpr ⟨mCtx, mP.union mRest, hu, hd, hCtx, ?_⟩
  unfold CaBinPre; simp only [hNe, ↓reduceIte]
  refine sep_iff.mpr ⟨mP, mRest, rfl, hdPR, hP, fun h => absurd rfl h, fun _ => ?_, hRest⟩
  obtain ⟨mU, mQ, rfl, hdUQ, hU, _⟩ := sep_iff.mp hRest
  exact CaReadable.mono_mem (memSub_union_left hdUQ) (caUnaryPre_to_caReadable hU)

theorem caFullSlot_to_binPre_unary {L : CaCtxLayout} {ctx dst aPtr resPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {aE x : CaElemRef}
    {R P : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaFullAt st aPtr aE ⋆
           CaUnaryPre L st cs resPtr xPtr x R ⋆ P) m) :
    (CaCtxFullAt L ctx st ar cs ⋆
      CaBinPre L st cs dst aPtr xPtr aE x
        (CaFullAt st aPtr aE ⋆ CaUnaryPre L st cs resPtr xPtr x R ⋆ P)) m := by
  refine caFullSlot_readable_to_binPre_ctx (by framecalc using hm)
    (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaUnaryPre L st cs resPtr xPtr x R ⋆ P)
      (by framecalc using hR)))
    (fun mR hR => by
      obtain ⟨mU, _, rfl, hdU, hU, _⟩ := sep_iff.mp (by framecalc using hR :
        (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) mR)
      exact CaReadable.mono_mem (memSub_union_left hdU) (caUnaryPre_to_caReadable hU))

theorem caFullAt_to_unaryPre_self {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {p : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullAt st p x ⋆ R) m) : CaUnaryPre L st cs p p x R m := by
  unfold CaUnaryPre; simp only [↓reduceIte]
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, fun h => absurd rfl h, h2⟩

theorem caInitAt_to_special {st : PoolState} {p : BitVec 64} {tag : Nat} {m : Mem 64}
    (hm : (cell64 p 0#64 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 tag) ⋆
           BigRat.AtRat st (p + 16#64) 0 ⋆ region (p + 32#64) 112) m) :
    CaFullAt st p (.special tag) m := by
  have hm1 := sep_mono (P' := region (p + 16#64) 16)
    (fun _ h => bigRatSlot_to_region16 (bigRatAtRat_to_slot h))
    (by framecalc using hm : (BigRat.AtRat st (p + 16#64) 0 ⋆ _) m)
  have hm2 := region_merge_step (p := p + 16#64) (a := 16) (b := 112) (by decide)
    (by framecalc using hm1 : (region (p + 16#64) 16 ⋆ region (p + 16#64 + 16#64) 112 ⋆ _) m)
  exact ⟨0#64, by framecalc using hm2⟩

/-! ## 2. `ca_cos_wp` (Fn 47) & `ca_sin_wp` (Fn 48) -/

set_option maxHeartbeats 400000 in
theorem ca_cos_wp (Γ : Env) (hT : CaTransLaws)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hExp : Γ.Has "ca_exp" caExpFullSpec)
    (hInv : Γ.Has "ca_inv" caInvFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec) :
    ∀ xs m Q X, caCosFullSpec xs m Q X → Func.wp Γ ca_cos.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, x, R, hst, har, hwfX, hDefOrSp, hm, hQ⟩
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
  dsimp only [Func.wp, ca_cos, ca_cos_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (by framecalc using hm) (fun ix ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (by framecalc using hm1) (fun e ar2 m2 har2 hE2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (by framecalc using hm2) (fun ei ar3 m3 har3 hE3 hm3 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
    (by framecalc using hm3) (fun sum ar4 m4 har4 hE4 hm4 => ?_)
  have hE04 :=
    ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2 (ArenaState.Extends.trans hE3 hE4))
  have hStep04 := CaStep.of_arena (cs := cs) hst har4 hE04
  have hFailA : Q (0#64, ()) m4 := hFailU st ar4 cs _ m4 hStep04 (by framecalc using hm4)
  fbranch hix0 hixNz; · exact hFailA
  fbranch he0 heNz; · exact hFailA
  fbranch hei0 heiNz; · exact hFailA
  fbranch hsum0 hsumNz; · exact hFailA
  simp only [show ix ≠ 0#64 from hixNz, show e ≠ 0#64 from heNz,
    show ei ≠ 0#64 from heiNz, show sum ≠ 0#64 from hsumNz, ↓reduceIte] at hm4
  have hm4Sl : (CaCtxFullAt L ctx st ar4 cs ⋆ CaFullSlot ix ⋆ CaFullSlot e ⋆
      CaFullSlot ei ⋆ CaFullSlot sum ⋆ CaUnaryPre L st cs resPtr xPtr x R) m4 := by
    have s1 :=
      sep_mono (P' := CaFullSlot ix) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using hm4 : (region ix 144 ⋆ _) m4)
    have s2 :=
      sep_mono (P' := CaFullSlot e) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s1 : (region e 144 ⋆ _) m4)
    have s3 :=
      sep_mono (P' := CaFullSlot ei) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s2 : (region ei 144 ⋆ _) m4)
    have s4 :=
      sep_mono (P' := CaFullSlot sum) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s3 : (region sum 144 ⋆ _) m4)
    framecalc using s4
  -- 1. `ca_i(ctx, ix)`
  refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar4, cs, _, hst, har4, by framecalc using hm4Sl,
    fun rc1 st1 ar5 cs1 ix1 m5 hrc1 hStep1 => ?_⟩
  have hStep05 := CaStep.trans hStep04 hStep1
  dsimp only; refine ⟨fun h11 hwf1 hsc1 hDen1 hm5 => ?_, fun h01 hm5 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    have hm5U := sep_mono (P' := CaUnaryPre L st1 cs1 resPtr xPtr x R)
      (fun _ h => caTrans_unaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1 h)
      (by framecalc using hm5 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m5)
    have hcsWf : cs.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
    have hwfX1 := caElemWf_mono_ctx hStep1.2.2.2.2.1 hwfX
    have hscX1 : caFieldScale cs (caElemFieldIdx x) = 1 →
        caFieldScale cs1 (caElemFieldIdx x) = 1 := fun hscX => by
      rw [caFieldScale_elem_mono hcsWf hStep1.2.2.2.2.1 hwfX]; exact hscX
    -- 2. `ca_mul(ctx, ix, ix, x)`
    have hMulPre := caFullAt_to_binPre_self_unary (m := m5)
      (P := CaFullSlot e ⋆ CaFullSlot ei ⋆ CaFullSlot sum) (by framecalc using hm5U)
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar5, cs1, ix1, x, _, hStep05.1, hStep05.2.2.1, hwf1, hwfX1, hMulPre,
      fun rc2 st2 ar6 cs2 ix2 m6 hrc2 hStep2 => ?_⟩
    have hStep06 := CaStep.trans hStep05 hStep2
    dsimp only; refine ⟨fun h12 hwf2 hsc2 hDen2 _ hSp2 hm6 => ?_, fun h02 hm6 => ?_⟩
    · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
      have hm6Sl :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hm6 : (CaUnaryPre L st1 cs1 resPtr xPtr x R ⋆ _) m6)
      have hsc2_1 : caFieldScale cs (caElemFieldIdx x) = 1 →
          caFieldScale cs2 (caElemFieldIdx ix2) = 1 := fun h => hsc2 hsc1 (hscX1 h)
      have hDef2 : (∃ z, caDen cs2.toRef ix2 = some z) ∨ ∃ tag, ix2 = .special tag := by
        rcases hDefOrSp with ⟨zx, hzx⟩ | hSp
        · exact Or.inl ⟨_, hDen2 _ _
            hDen1 (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hzx)⟩
        · exact Or.inr (hSp2 (Or.inr hSp))
      -- 3. `ca_exp(ctx, e, ix)`
      have hExpPre : (CaCtxFullAt L ctx st2 ar6 cs2 ⋆
          CaUnaryPre L st2 cs2 e ix ix2
            (CaFullAt st2 ix ix2 ⋆ CaFullSlot ei ⋆ CaFullSlot sum ⋆ CaFullSlot resPtr ⋆ R)) m6 :=
        caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm6Sl)
          (fun _ hR => Or.inl (caFullAt_to_caReads
            (R := CaFullSlot ei ⋆ CaFullSlot sum ⋆ CaFullSlot resPtr ⋆ R) (by framecalc using hR)))
      refine wp_call_spec hExp ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st2, ar6, cs2, ix2, _, hStep06.1, hStep06.2.2.1, hwf2, hDef2, hExpPre,
        fun rc3 st3 ar7 cs3 eE m7 hrc3 hStep3 => ?_⟩
      have hStep07 := CaStep.trans hStep06 hStep3
      dsimp only; refine ⟨fun h13 hwfE hscE hDenE hSpE hm7 => ?_, fun h03 hm7 => ?_⟩
      · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
        have hscE1 : caFieldScale cs (caElemFieldIdx x) = 1 →
            caFieldScale cs3 (caElemFieldIdx eE) = 1 := fun h => hscE (hsc2_1 h)
        -- 4. `ca_inv(ctx, ei, e)`
        have hInvPre : (CaCtxFullAt L ctx st3 ar7 cs3 ⋆
            CaUnaryPre L st3 cs3 ei e eE
              (CaFullAt st3 e eE ⋆ CaFullAt st2 ix ix2 ⋆ CaFullSlot sum ⋆ CaFullSlot resPtr ⋆ R))
                m7 :=
          caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm7)
            (fun _ hR => Or.inl (caFullAt_to_caReads
              (R := CaFullAt st2 ix ix2 ⋆ CaFullSlot sum ⋆ CaFullSlot resPtr ⋆ R)
                (by framecalc using hR)))
        refine wp_call_spec hInv ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st3, ar7, cs3, eE, _, hStep07.1, hStep07.2.2.1, hwfE, hInvPre,
          fun rc4 st4 ar8 cs4 eiE m8 hrc4 hStep4 => ?_⟩
        have hStep08 := CaStep.trans hStep07 hStep4
        dsimp only; refine ⟨fun h14 hwfEi hscEi _ _ hDenEi _ hSpEi hm8 => ?_, fun h04 hm8 => ?_⟩
        · subst h14; fbranch hbad4 _hok4; · exact absurd hbad4 (by decide)
          have hscEi1 : caFieldScale cs (caElemFieldIdx x) = 1 →
              caFieldScale cs4 (caElemFieldIdx eiE) = 1 := fun h => hscEi (hscE1 h)
          have hcs3Wf : cs3.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hm7 : (CaCtxFullAt L ctx st3 ar7 cs3 ⋆ _) m7)).1
          have hm8E := sep_mono (P' := CaFullAt st4 e eE) (fun _ h => CaFullAt.mono hStep4.2.1 h)
            (by framecalc using hm8 : (CaFullAt st3 e eE ⋆ _) m8)
          -- 5. `ca_add(ctx, sum, e, ei)`
          have hAddPre : (CaCtxFullAt L ctx st4 ar8 cs4 ⋆
              CaBinPre L st4 cs4 sum e ei eE eiE
                (CaFullAt st4 e eE ⋆ CaFullAt st4 ei eiE ⋆ CaFullAt st2 ix ix2 ⋆
                 CaFullSlot resPtr ⋆ R)) m8 :=
            caFullSlot_readable_to_binPre_ctx (by framecalc using hm8E)
              (fun _ hR => Or.inl (caFullAt_to_caReads
                (R := CaFullAt st4 ei eiE ⋆ CaFullAt st2 ix ix2 ⋆ CaFullSlot resPtr ⋆ R)
                (by framecalc using hR)))
              (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st4 e eE ⋆
                CaFullAt st2 ix ix2 ⋆ CaFullSlot resPtr ⋆ R) (by framecalc using hR)))
          have hwfE4 := caElemWf_mono_ctx hStep4.2.2.2.2.1 hwfE
          have hscE4 : caFieldScale cs (caElemFieldIdx x) = 1 →
              caFieldScale cs4 (caElemFieldIdx eE) = 1 := fun h => by
            rw [caFieldScale_elem_mono hcs3Wf hStep4.2.2.2.2.1 hwfE]; exact hscE1 h
          refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st4, ar8, cs4, eE, eiE, _, hStep08.1, hStep08.2.2.1, hwfE4, hwfEi, hAddPre,
            fun rc5 st5 ar9 cs5 sumE m9 hrc5 hStep5 => ?_⟩
          have hStep09 := CaStep.trans hStep08 hStep5
          dsimp only; refine ⟨fun h15 hwfSum hscSum hDenSum hSpSum hm9 => ?_, fun h05 hm9 => ?_⟩
          · subst h15; fbranch hbad5 _hok5; · exact absurd hbad5 (by decide)
            wp_unfold
            have hscSum1 : caFieldScale cs (caElemFieldIdx x) = 1 →
                caFieldScale cs5 (caElemFieldIdx sumE) = 1 := fun h => hscSum (hscE4 h) (hscEi1 h)
            -- 6. `ca_div_si(ctx, res, sum, 2)`
            have hDivPre : (CaCtxFullAt L ctx st5 ar9 cs5 ⋆
                CaUnaryPre L st5 cs5 resPtr sum sumE
                  (CaFullAt st5 sum sumE ⋆ CaFullAt st4 e eE ⋆ CaFullAt st4 ei eiE ⋆
                   CaFullAt st2 ix ix2 ⋆ R)) m9 :=
              caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm9)
                (fun _ hR => Or.inl (caFullAt_to_caReads
                  (R := CaFullAt st4 e eE ⋆ CaFullAt st4 ei eiE ⋆ CaFullAt st2 ix ix2 ⋆ R)
                  (by framecalc using hR)))
            refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st5, ar9, cs5, sumE, _, hStep09.1, hStep09.2.2.1, hwfSum, by decide, hDivPre,
              fun rc6 st6 ar10 cs6 xr m10 hrc6 hStep6 => ?_⟩
            have hStep010 := CaStep.trans hStep09 hStep6
            dsimp only; refine ⟨fun h16 hwfR hscR hDenR hSpR hm10 => ?_, fun h06 hm10 => ?_⟩
            · subst h16; wp_unfold
              obtain ⟨arF, harF, hExtF, hmF⟩ :=
                caCtxFullAt_retire_any (m := m10)
                  (P := CaFullAt st5 sum sumE ⋆ CaFullAt st4 e eE ⋆ CaFullAt st4 ei eiE ⋆
                        CaFullAt st2 ix ix2)
                  hStep010.2.2.1 (by framecalc using hm10)
              refine (hQ 1#64 st6 arF cs6 xr m10 (Or.inr rfl)
                (CaStep.trans hStep010 (CaStep.of_arena hStep010.1 harF hExtF))).1 rfl
                hwfR (fun h => hscR (hscSum1 h)) (fun z hz hLN => ?_)
                (fun hSp => hSpR (hSpSum (Or.inl (hSpE (hSp2 (Or.inr hSp))))))
                (by framecalc using hmF)
              have hIxEq : caDen cs2.toRef ix2 = some (-z.2, z.1) := by
                have h := hDen2 _ _ hDen1 (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hz)
                rwa [show CComplex.cMul (0, 1) z = (-z.2, z.1) by
                  apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind] at h
              have hEEq := hDenE (-z.2, z.1) hIxEq (hStep06.2.2.2.2.2.2 hLN)
              have hEiEq := hDenEi _ hEEq (hT.caComplexExp_ne_zero _)
              have hSumEq := hDenSum _ _
                (caDen_mono_ctx hcs3Wf hStep4.2.2.2.2.1 hEEq) hEiEq trivial
              have h2i : (BitVec.signExtend 64 (2 : BitVec 32)).toInt = 2 := by decide
              have hD := hDenR _ hSumEq (fun h => by rw [h2i] at h; omega)
              rw [h2i, show ((2 : Int) : Rat) = 2 from rfl] at hD
              rw [hD, hT.caComplexCos_eq_exp]
            · subst h06; wp_unfold
              exact hFail st6 ar10 cs6 _ m10 hStep010 (by framecalc using hm10)
          · subst h05; fbranch _hok5 hbad5
            · wp_unfold; exact hFail st5 ar9 cs5 _ m9 hStep09 (by framecalc using hm9)
            · exact absurd rfl hbad5
        · subst h04; fbranch _hok4 hbad4
          · wp_unfold; exact hFail st4 ar8 cs4 _ m8 hStep08 (by framecalc using hm8)
          · exact absurd rfl hbad4
      · subst h03; fbranch _hok3 hbad3
        · wp_unfold; exact hFail st3 ar7 cs3 _ m7 hStep07 (by framecalc using hm7)
        · exact absurd rfl hbad3
    · subst h02; fbranch _hok2 hbad2
      · wp_unfold
        have s1 :=
          sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
          (by framecalc using hm6 : (CaUnaryPre L st1 cs1 resPtr xPtr x R ⋆ _) m6)
        exact hFail st2 ar6 cs2 _ m6 hStep06 (by framecalc using s1)
      · exact absurd rfl hbad2
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold
      have s1 :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hm5 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m5)
      exact hFail st1 ar5 cs1 _ m5 hStep05 (by framecalc using s1)
    · exact absurd rfl hbad1

#assert_std3 ca_cos_wp

set_option maxHeartbeats 400000 in
theorem ca_sin_wp (Γ : Env) (hT : CaTransLaws)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hExp : Γ.Has "ca_exp" caExpFullSpec)
    (hInv : Γ.Has "ca_inv" caInvFullSpec)
    (hSub : Γ.Has "ca_sub" caSubFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec) :
    ∀ xs m Q X, caSinFullSpec xs m Q X → Func.wp Γ ca_sin.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, x, R, hst, har, hwfX, hDefOrSp, hm, hQ⟩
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
  dsimp only [Func.wp, ca_sin, ca_sin_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (by framecalc using hm) (fun ic ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (by framecalc using hm1) (fun ix ar2 m2 har2 hE2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (by framecalc using hm2) (fun e ar3 m3 har3 hE3 hm3 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
    (by framecalc using hm3) (fun ei ar4 m4 har4 hE4 hm4 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har4 rfl 144#64 rfl (by decide)
    (by framecalc using hm4) (fun diff ar5 m5 har5 hE5 hm5 => ?_)
  have hE05 := ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2
    (ArenaState.Extends.trans hE3 (ArenaState.Extends.trans hE4 hE5)))
  have hStep05 := CaStep.of_arena (cs := cs) hst har5 hE05
  have hFailA : Q (0#64, ()) m5 := hFailU st ar5 cs _ m5 hStep05 (by framecalc using hm5)
  fbranch hic0 hicNz; · exact hFailA
  fbranch hix0 hixNz; · exact hFailA
  fbranch he0 heNz; · exact hFailA
  fbranch hei0 heiNz; · exact hFailA
  fbranch hdiff0 hdiffNz; · exact hFailA
  simp only [show ic ≠ 0#64 from hicNz, show ix ≠ 0#64 from hixNz, show e ≠ 0#64 from heNz,
    show ei ≠ 0#64 from heiNz, show diff ≠ 0#64 from hdiffNz, ↓reduceIte] at hm5
  have hm5Sl : (CaCtxFullAt L ctx st ar5 cs ⋆ CaFullSlot ic ⋆ CaFullSlot ix ⋆ CaFullSlot e ⋆
      CaFullSlot ei ⋆ CaFullSlot diff ⋆ CaUnaryPre L st cs resPtr xPtr x R) m5 := by
    have s1 :=
      sep_mono (P' := CaFullSlot ic) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using hm5 : (region ic 144 ⋆ _) m5)
    have s2 :=
      sep_mono (P' := CaFullSlot ix) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s1 : (region ix 144 ⋆ _) m5)
    have s3 :=
      sep_mono (P' := CaFullSlot e) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s2 : (region e 144 ⋆ _) m5)
    have s4 :=
      sep_mono (P' := CaFullSlot ei) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s3 : (region ei 144 ⋆ _) m5)
    have s5 :=
      sep_mono (P' := CaFullSlot diff) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s4 : (region diff 144 ⋆ _) m5)
    framecalc using s5
  -- 1. `ca_i(ctx, ic)`
  refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar5, cs, _, hst, har5, by framecalc using hm5Sl,
    fun rc1 st1 ar6 cs1 ic1 m6 hrc1 hStep1 => ?_⟩
  have hStep06 := CaStep.trans hStep05 hStep1
  dsimp only; refine ⟨fun h11 hwf1 hsc1 hDen1 hm6 => ?_, fun h01 hm6 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    have hm6U := sep_mono (P' := CaUnaryPre L st1 cs1 resPtr xPtr x R)
      (fun _ h => caTrans_unaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1 h)
      (by framecalc using hm6 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m6)
    have hcsWf : cs.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
    have hcs1Wf : cs1.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hm6 : (CaCtxFullAt L ctx st1 ar6 cs1 ⋆ _) m6)).1
    have hwfX1 := caElemWf_mono_ctx hStep1.2.2.2.2.1 hwfX
    have hscX1 : caFieldScale cs (caElemFieldIdx x) = 1 →
        caFieldScale cs1 (caElemFieldIdx x) = 1 := fun hscX => by
      rw [caFieldScale_elem_mono hcsWf hStep1.2.2.2.2.1 hwfX]; exact hscX
    -- 2. `ca_mul(ctx, ix, ic, x)`
    have hMulPre := caFullSlot_to_binPre_unary (m := m6)
      (P := CaFullSlot e ⋆ CaFullSlot ei ⋆ CaFullSlot diff) (by framecalc using hm6U)
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar6, cs1, ic1, x, _, hStep06.1, hStep06.2.2.1, hwf1, hwfX1, hMulPre,
      fun rc2 st2 ar7 cs2 ix2 m7 hrc2 hStep2 => ?_⟩
    have hStep07 := CaStep.trans hStep06 hStep2
    dsimp only; refine ⟨fun h12 hwf2 hsc2 hDen2 _ hSp2 hm7 => ?_, fun h02 hm7 => ?_⟩
    · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
      have hm7Sl :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hm7 : (CaUnaryPre L st1 cs1 resPtr xPtr x R ⋆ _) m7)
      have hsc2_1 : caFieldScale cs (caElemFieldIdx x) = 1 →
          caFieldScale cs2 (caElemFieldIdx ix2) = 1 := fun h => hsc2 hsc1 (hscX1 h)
      have hDef2 : (∃ z, caDen cs2.toRef ix2 = some z) ∨ ∃ tag, ix2 = .special tag := by
        rcases hDefOrSp with ⟨zx, hzx⟩ | hSp
        · exact Or.inl ⟨_, hDen2 _ _
            hDen1 (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hzx)⟩
        · exact Or.inr (hSp2 (Or.inr hSp))
      -- 3. `ca_exp(ctx, e, ix)`
      have hExpPre : (CaCtxFullAt L ctx st2 ar7 cs2 ⋆
          CaUnaryPre L st2 cs2 e ix ix2
            (CaFullAt st2 ix ix2 ⋆ CaFullAt st1 ic ic1 ⋆ CaFullSlot ei ⋆
             CaFullSlot diff ⋆ CaFullSlot resPtr ⋆ R)) m7 :=
        caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm7Sl)
          (fun _ hR => Or.inl (caFullAt_to_caReads
            (R := CaFullAt st1 ic ic1 ⋆ CaFullSlot ei ⋆ CaFullSlot diff ⋆ CaFullSlot resPtr ⋆ R)
            (by framecalc using hR)))
      refine wp_call_spec hExp ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st2, ar7, cs2, ix2, _, hStep07.1, hStep07.2.2.1, hwf2, hDef2, hExpPre,
        fun rc3 st3 ar8 cs3 eE m8 hrc3 hStep3 => ?_⟩
      have hStep08 := CaStep.trans hStep07 hStep3
      dsimp only; refine ⟨fun h13 hwfE hscE hDenE hSpE hm8 => ?_, fun h03 hm8 => ?_⟩
      · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
        have hscE1 : caFieldScale cs (caElemFieldIdx x) = 1 →
            caFieldScale cs3 (caElemFieldIdx eE) = 1 := fun h => hscE (hsc2_1 h)
        -- 4. `ca_inv(ctx, ei, e)`
        have hInvPre : (CaCtxFullAt L ctx st3 ar8 cs3 ⋆
            CaUnaryPre L st3 cs3 ei e eE
              (CaFullAt st3 e eE ⋆ CaFullAt st2 ix ix2 ⋆ CaFullAt st1 ic ic1 ⋆
               CaFullSlot diff ⋆ CaFullSlot resPtr ⋆ R)) m8 :=
          caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm8)
            (fun _ hR => Or.inl (caFullAt_to_caReads
              (R :=
                CaFullAt st2 ix ix2 ⋆ CaFullAt st1 ic ic1 ⋆ CaFullSlot diff ⋆ CaFullSlot resPtr ⋆ R)
              (by framecalc using hR)))
        refine wp_call_spec hInv ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st3, ar8, cs3, eE, _, hStep08.1, hStep08.2.2.1, hwfE, hInvPre,
          fun rc4 st4 ar9 cs4 eiE m9 hrc4 hStep4 => ?_⟩
        have hStep09 := CaStep.trans hStep08 hStep4
        dsimp only; refine ⟨fun h14 hwfEi hscEi _ _ hDenEi _ hSpEi hm9 => ?_, fun h04 hm9 => ?_⟩
        · subst h14; fbranch hbad4 _hok4; · exact absurd hbad4 (by decide)
          have hscEi1 : caFieldScale cs (caElemFieldIdx x) = 1 →
              caFieldScale cs4 (caElemFieldIdx eiE) = 1 := fun h => hscEi (hscE1 h)
          have hcs3Wf : cs3.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hm8 : (CaCtxFullAt L ctx st3 ar8 cs3 ⋆ _) m8)).1
          have hm9E := sep_mono (P' := CaFullAt st4 e eE) (fun _ h => CaFullAt.mono hStep4.2.1 h)
            (by framecalc using hm9 : (CaFullAt st3 e eE ⋆ _) m9)
          -- 5. `ca_sub(ctx, diff, e, ei)`
          have hSubPre : (CaCtxFullAt L ctx st4 ar9 cs4 ⋆
              CaBinPre L st4 cs4 diff e ei eE eiE
                (CaFullAt st4 e eE ⋆ CaFullAt st4 ei eiE ⋆ CaFullAt st2 ix ix2 ⋆
                 CaFullAt st1 ic ic1 ⋆ CaFullSlot resPtr ⋆ R)) m9 :=
            caFullSlot_readable_to_binPre_ctx (by framecalc using hm9E)
              (fun _ hR => Or.inl (caFullAt_to_caReads
                (R := CaFullAt st4 ei eiE ⋆ CaFullAt st2 ix ix2 ⋆ CaFullAt st1 ic ic1 ⋆
                  CaFullSlot resPtr ⋆ R) (by framecalc using hR)))
              (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st4 e eE ⋆
                CaFullAt st2 ix ix2 ⋆ CaFullAt st1 ic ic1 ⋆ CaFullSlot resPtr ⋆ R)
                (by framecalc using hR)))
          have hwfE4 := caElemWf_mono_ctx hStep4.2.2.2.2.1 hwfE
          have hscE4 : caFieldScale cs (caElemFieldIdx x) = 1 →
              caFieldScale cs4 (caElemFieldIdx eE) = 1 := fun h => by
            rw [caFieldScale_elem_mono hcs3Wf hStep4.2.2.2.2.1 hwfE]; exact hscE1 h
          refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st4, ar9, cs4, eE, eiE, _, hStep09.1, hStep09.2.2.1, hwfE4, hwfEi, hSubPre,
            fun rc5 st5 ar10 cs5 diffE m10 hrc5 hStep5 => ?_⟩
          have hStep010 := CaStep.trans hStep09 hStep5
          dsimp only
          refine ⟨fun h15 hwfDiff hscDiff hDenDiff hSpDiff hm10 => ?_, fun h05 hm10 => ?_⟩
          · subst h15; fbranch hbad5 _hok5; · exact absurd hbad5 (by decide)
            wp_unfold
            have hscDiff1 : caFieldScale cs (caElemFieldIdx x) = 1 →
                caFieldScale cs5 (caElemFieldIdx diffE) = 1 := fun h => hscDiff (hscE4 h) (hscEi1 h)
            have hPool15 := PoolState.Extends.trans hStep2.2.1 (PoolState.Extends.trans hStep3.2.1
              (PoolState.Extends.trans hStep4.2.1 hStep5.2.1))
            have hCs15 := CaCtxState.Extends.trans hStep2.2.2.2.2.1
              (CaCtxState.Extends.trans hStep3.2.2.2.2.1
                (CaCtxState.Extends.trans hStep4.2.2.2.2.1 hStep5.2.2.2.2.1))
            have hm10Ic := sep_mono (P' := CaFullAt st5 ic ic1)
              (fun _ h => CaFullAt.mono hPool15 h)
              (by framecalc using hm10 : (CaFullAt st1 ic ic1 ⋆ _) m10)
            -- 6. `ca_mul_si(ctx, ic, ic, 2)`
            have hMsPre : (CaCtxFullAt L ctx st5 ar10 cs5 ⋆
                CaUnaryPre L st5 cs5 ic ic ic1
                  (CaFullAt st5 diff diffE ⋆ CaFullAt st4 e eE ⋆ CaFullAt st4 ei eiE ⋆
                   CaFullAt st2 ix ix2 ⋆ CaFullSlot resPtr ⋆ R)) m10 := by
              obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hm10Ic :
                (CaCtxFullAt L ctx st5 ar10 cs5 ⋆ (CaFullAt st5 ic ic1 ⋆
                  (CaFullAt st5 diff diffE ⋆ CaFullAt st4 e eE ⋆ CaFullAt st4 ei eiE ⋆
                   CaFullAt st2 ix ix2 ⋆ CaFullSlot resPtr ⋆ R))) m10)
              exact sep_iff.mpr ⟨mC, mO, hu, hd, hC, caFullAt_to_unaryPre_self hO⟩
            have hwfIc5 := caElemWf_mono_ctx hCs15 hwf1
            have hscIc5 : caFieldScale cs5 (caElemFieldIdx ic1) = 1 := by
              rw [caFieldScale_elem_mono hcs1Wf hCs15 hwf1]; exact hsc1
            refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st5, ar10, cs5, ic1, _, hStep010.1, hStep010.2.2.1, hwfIc5, trivial, hMsPre,
              fun rc6 st6 ar11 cs6 ic2 m11 hrc6 hStep6 => ?_⟩
            have hStep011 := CaStep.trans hStep010 hStep6
            dsimp only; refine ⟨fun h16 hwfIc2 hscIc2 hDenIc2 _ hm11 => ?_, fun h06 hm11 => ?_⟩
            · subst h16; fbranch hbad6 _hok6; · exact absurd hbad6 (by decide)
              have hscIc2_1 := hscIc2 hscIc5
              have hcs5Wf : cs5.Wf L :=
                (caCtxFullAt_unpack
                  (by framecalc using hm10 : (CaCtxFullAt L ctx st5 ar10 cs5 ⋆ _) m10)).1
              have hm11D := sep_mono (P' := CaFullAt st6 diff diffE)
                (fun _ h => CaFullAt.mono hStep6.2.1 h)
                (by framecalc using hm11 : (CaFullAt st5 diff diffE ⋆ _) m11)
              -- 7. `ca_div(ctx, res, diff, ic)`
              have hDivPre : (CaCtxFullAt L ctx st6 ar11 cs6 ⋆
                  CaBinPre L st6 cs6 resPtr diff ic diffE ic2
                    (CaFullAt st6 diff diffE ⋆ CaFullAt st6 ic ic2 ⋆ CaFullAt st4 e eE ⋆
                     CaFullAt st4 ei eiE ⋆ CaFullAt st2 ix ix2 ⋆ R)) m11 :=
                caFullSlot_readable_to_binPre_ctx (by framecalc using hm11D)
                  (fun _ hR => Or.inl (caFullAt_to_caReads
                    (R := CaFullAt st6 ic ic2 ⋆ CaFullAt st4 e eE ⋆ CaFullAt st4 ei eiE ⋆
                      CaFullAt st2 ix ix2 ⋆ R) (by framecalc using hR)))
                  (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st6 diff diffE ⋆
                    CaFullAt st4 e eE ⋆ CaFullAt st4 ei eiE ⋆ CaFullAt st2 ix ix2 ⋆ R)
                    (by framecalc using hR)))
              have hwfDiff6 := caElemWf_mono_ctx hStep6.2.2.2.2.1 hwfDiff
              have hscDiff6 : caFieldScale cs (caElemFieldIdx x) = 1 →
                  caFieldScale cs6 (caElemFieldIdx diffE) = 1 := fun h => by
                rw [caFieldScale_elem_mono hcs5Wf hStep6.2.2.2.2.1 hwfDiff]; exact hscDiff1 h
              refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
              refine ⟨L, st6, ar11, cs6, diffE, ic2, _, hStep011.1, hStep011.2.2.1, hwfDiff6,
                hwfIc2, hDivPre, fun rc7 st7 ar12 cs7 xr m12 hrc7 hStep7 => ?_⟩
              have hStep012 := CaStep.trans hStep011 hStep7
              dsimp only; refine ⟨fun h17 hwfR hscR _ hDenR _ hSpR hm12 => ?_, fun h07 hm12 => ?_⟩
              · subst h17; wp_unfold
                obtain ⟨arF, harF, hExtF, hmF⟩ :=
                  caCtxFullAt_retire_any (m := m12)
                    (P := CaFullAt st6 diff diffE ⋆ CaFullAt st6 ic ic2 ⋆ CaFullAt st4 e eE ⋆
                          CaFullAt st4 ei eiE ⋆ CaFullAt st2 ix ix2)
                    hStep012.2.2.1 (by framecalc using hm12)
                refine (hQ 1#64 st7 arF cs7 xr m12 (Or.inr rfl)
                  (CaStep.trans hStep012 (CaStep.of_arena hStep012.1 harF hExtF))).1 rfl
                  hwfR (fun h => hscR (hscDiff6 h) hscIc2_1) (fun z hz hLN => ?_)
                  (fun hSp => hSpR (Or.inl (hSpDiff (Or.inl (hSpE (hSp2 (Or.inr hSp)))))))
                  (by framecalc using hmF)
                have hIxEq : caDen cs2.toRef ix2 = some (-z.2, z.1) := by
                  have h := hDen2 _ _ hDen1 (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hz)
                  rwa [show CComplex.cMul (0, 1) z = (-z.2, z.1) by
                    apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind] at h
                have hEEq := hDenE (-z.2, z.1) hIxEq (hStep07.2.2.2.2.2.2 hLN)
                have hEiEq := hDenEi _ hEEq (hT.caComplexExp_ne_zero _)
                have hDiffEq := hDenDiff _ _
                  (caDen_mono_ctx hcs3Wf hStep4.2.2.2.2.1 hEEq) hEiEq trivial
                have h2i : (BitVec.signExtend 64 (2 : BitVec 32)).toInt = 2 := by decide
                have h2iEq : caDen cs6.toRef ic2 = some (0, CReal.ofRat 2) := by
                  have h := hDenIc2 _ (caDen_mono_ctx hcs1Wf hCs15 hDen1)
                    (fun hlt => by rw [h2i] at hlt; omega)
                  rw [h2i, show ((2 : Int) : Rat) = 2 from rfl] at h
                  rwa [show CComplex.cMul (0, 1) (CReal.ofRat 2, 0) = (0, CReal.ofRat 2) by
                    apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind] at h
                have h2iNe : ((0 : CReal), CReal.ofRat 2) ≠ (0, 0) := fun h => by
                  have := (CReal.ofRat_inj (p := 2) (q := 0)).mp (congrArg Prod.snd h); grind
                have hEq := hDenR _ _
                  (caDen_mono_ctx hcs5Wf hStep6.2.2.2.2.1 hDiffEq) h2iEq h2iNe
                rw [hEq, hT.caComplexSin_eq_exp]
              · subst h07; wp_unfold
                exact hFail st7 ar12 cs7 _ m12 hStep012 (by framecalc using hm12)
            · subst h06; fbranch _hok6 hbad6
              · wp_unfold; exact hFail st6 ar11 cs6 _ m11 hStep011 (by framecalc using hm11)
              · exact absurd rfl hbad6
          · subst h05; fbranch _hok5 hbad5
            · wp_unfold; exact hFail st5 ar10 cs5 _ m10 hStep010 (by framecalc using hm10)
            · exact absurd rfl hbad5
        · subst h04; fbranch _hok4 hbad4
          · wp_unfold; exact hFail st4 ar9 cs4 _ m9 hStep09 (by framecalc using hm9)
          · exact absurd rfl hbad4
      · subst h03; fbranch _hok3 hbad3
        · wp_unfold; exact hFail st3 ar8 cs3 _ m8 hStep08 (by framecalc using hm8)
        · exact absurd rfl hbad3
    · subst h02; fbranch _hok2 hbad2
      · wp_unfold
        have s1 :=
          sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
          (by framecalc using hm7 : (CaUnaryPre L st1 cs1 resPtr xPtr x R ⋆ _) m7)
        exact hFail st2 ar7 cs2 _ m7 hStep07 (by framecalc using s1)
      · exact absurd rfl hbad2
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold
      have s1 :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hm6 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m6)
      exact hFail st1 ar6 cs1 _ m6 hStep06 (by framecalc using s1)
    · exact absurd rfl hbad1

#assert_std3 ca_sin_wp

end

end LeanQbe.T.Examples.Flint.Proofs
