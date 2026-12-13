/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Groebner
public import LeanQbe.T.Examples.Flint.Spec.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proofs for Nullstellensatz Checker (`Flint/Proofs/GroebnerNullst.lean`)

`Γ`-parametric FrameCalc WP soundness (`<= std3`, `0` `sorry`) for:
1. `gb_build_rabinowitsch_wp`: builds `mpolyRabinowitsch F = 1 - x_n * lift(F)`.
2. `gb_check_nullstellensatz_wp`: proves `gb_check_nullstellensatz` satisfies
   `gbCheckNullstellensatzSpec` (returning `1` unconditionally certifies
   `NullstellensatzCert.Valid Gs F ⟨d, qRab, Qs⟩`).
3. `gb_check_nullstellensatz_complex_zero_sound`: end-to-end Hilbert Nullstellensatz soundness
   bridging `gb_check_nullstellensatz = 1` directly to `evalMpolyC F v = (0, 0)` on `V(Gs)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Groebner
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

private theorem nullst_mulTerm_eq (p : FmpzMpoly) (c : Int) (e : MpolyExp) :
    mpolyMulTermSpec p c e = gbMulTerm c e p := by
  unfold mpolyMulTermSpec gbMulTerm
  congr 1; congr 1
  apply List.map_congr_left
  intro t _
  simp only [Int.mul_comm t.coeff c, mpolyExpAdd_comm t.exp e]

private theorem nullst_atCap_to_at_sep {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {alloc : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (FmpzMpolyAtCap st p P alloc ⋆ R) m) : (FmpzMpolyAt st p P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, hu, hd, fmpzMpolyAtCap_to_at h1, h2⟩

private theorem nullst_at_mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (h : (FmpzMpolyAt st p P ⋆ R) m) : (FmpzMpolyAt st' p P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, hu, hd, FmpzMpolyAt.mono hExt h1, h2⟩

private theorem nullst_array_mono_sep {st st' : PoolState} {p : BitVec 64}
    {Gs : List FmpzMpoly} {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (h : (FmpzMpolyArrayAt st p Gs ⋆ R) m) : (FmpzMpolyArrayAt st' p Gs ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, hu, hd, FmpzMpolyArrayAt.mono hExt h1, h2⟩

private theorem nullst_array_all_canon {st : PoolState} {p : BitVec 64}
    {Gs : List FmpzMpoly} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyArrayAt st p Gs ⋆ R) m) : ∀ g ∈ Gs, mpolyIsCanonical g := by
  induction Gs generalizing p R with
  | nil => intro _ h; cases h
  | cons g gs ih =>
    simp only [FmpzMpolyArrayAt] at hm
    intro g' hmem
    rcases List.mem_cons.mp hmem with rfl | htl
    · obtain ⟨_, _, _, _, ⟨_, _, _, _, _, hcan, _⟩, _⟩ :=
        sep_iff.mp (by framecalc using hm : (FmpzMpolyAt st p g' ⋆ _) m)
      exact hcan
    · exact ih (by framecalc using hm : (FmpzMpolyArrayAt st (p + 40#64) gs ⋆ _) m) g' htl

private theorem nullst_at_load_nvars {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzMpolyAt st p P ⋆ R) m) :
    mpolyIsCanonical P ∧ loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) := by
  obtain ⟨mA, mB, hu, hd, ⟨cPtr, ePtr, hs, cTail, eTail, hCan, _, _, _, _, _, hcells⟩, hB⟩ :=
    sep_iff.mp hm
  have h0 : (cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
       array64 cPtr (hs ++ cTail) ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail)))
      mA := by
    framecalc using hcells
  exact ⟨hCan, loadVal_cell64 (by
    have h1 := sep_iff.mpr ⟨mA, mB, hu, hd, h0, hB⟩; framecalc using h1)⟩

private theorem nullst_retire_withDom {ctxPtr poolPtr arenaPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {P R : Mem 64 → Prop} {D : BitVec 64 → Prop} {m : Mem 64}
    (hm : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ WithDom P D ⋆ R) m) :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st (ar.retire D) ⋆ R) m := by
  have h0 := withDom_toMemDom (by framecalc using hm : (WithDom P D ⋆ _) m)
  have h1 := mpolyCtxPtrs_unpack (by framecalc using h0 :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  have h2 := arena_absorb_memDom (by framecalc using h1 :
    (FlintArenaAt arenaPtr ar ⋆ MemDom D ⋆ _) m)
  have h3 := mpolyCtxPtrs_pack (by framecalc using h2 :
    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      FlintArenaAt arenaPtr (ar.retire D) ⋆ R) m)
  framecalc using h3

private theorem nullst_empty_slotNv {p : BitVec 64} {nv : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hnv : nv < 2 ^ 64)
    (hm : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ R) m) :
    ∃ D : BitVec 64 → Prop, (WithDom (FmpzMpolySlotCapNv p nv 0) D ⋆ R) m := by
  have hcells : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 0) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 0) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ array64 0#64 [] ⋆
      array (t := i32) 0#64 [] ⋆ R) m := by
    simp only [array64, array, sep_emp]; framecalc using hm
  obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by framecalc using hcells :
    ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 0) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 0) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 0#64 [] ⋆ array (t := i32) 0#64 []) ⋆ R) m)
  exact withDom_intro (sep_iff.mpr ⟨mA, mB, hu, hd,
    ⟨0, [], [], rfl, 0#64, 0#64, Nat.le_refl _, by decide, hnv, by simp, hA⟩, hB⟩)

private theorem nullst_init_hdr5 {p w0 w1 w2 w3 w4 : BitVec 64} {nv : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hnv : nv < 2 ^ 64)
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ R) m) :
    let m1 := storeMem m i64 p 0#64
    let m2 := storeMem m1 i64 (p + 8#64) 0#64
    let m3 := storeMem m2 i64 (p + 16#64) 0#64
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 nv)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧
    ∃ D : BitVec 64 → Prop, (WithDom (FmpzMpolySlotCapNv p nv 0) D ⋆ R) m5 := by
  obtain ⟨h0, hm1⟩ := store_cell64 (a := p) (m := m) 0#64 (by framecalc using hm)
  obtain ⟨h1, hm2⟩ := store_cell64 (a := p + 8#64) (m := storeMem m i64 p 0#64) 0#64
    (by framecalc using hm1)
  obtain ⟨h2, hm3⟩ := store_cell64 (a := p + 16#64)
    (m := storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) 0#64
    (by framecalc using hm2)
  obtain ⟨h3, hm4⟩ := store_cell64 (a := p + 24#64)
    (m := storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) 0#64)
    0#64 (by framecalc using hm3)
  obtain ⟨h4, hm5⟩ := store_cell64 (a := p + 32#64)
    (m := storeMem (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64)
      i64 (p + 16#64) 0#64) i64 (p + 24#64) 0#64)
    (BitVec.ofNat 64 nv) (by framecalc using hm4)
  exact ⟨h0, h1, h2, h3, h4, nullst_empty_slotNv hnv (by framecalc using hm5)⟩

private theorem nullst_region_to_arr32 {p : BitVec 64} {nv : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hpos : 0 < nv) (hnv56 : nv < 2 ^ 56)
    (hm : (region p ((4 * nv + 7) / 8 * 8) ⋆ R) m) :
    ∃ (es : List (BitVec 32)) (Dpad : BitVec 64 → Prop),
      es.length = nv ∧
      (array (t := i32) p es ⋆ MemDom Dpad ⋆ R) m ∧
      (∀ (es' : List (BitVec 32)) (R' : Mem 64 → Prop) (m' : Mem 64),
        es'.length = nv → (array (t := i32) p es' ⋆ MemDom Dpad ⋆ R') m' →
        ∃ Dfull : BitVec 64 → Prop, (MemDom Dfull ⋆ R') m') := by
  let pad := (4 * nv + 7) / 8 * 8 - 4 * nv
  have hsplit : (4 * nv + 7) / 8 * 8 = 4 * nv + pad := by omega
  rw [hsplit] at hm
  obtain ⟨mReg, mRest, hu, hd, hReg, hRest⟩ := sep_iff.mp hm
  rw [region_split (a := p) (n1 := 4 * nv) (n2 := pad) (by omega)] at hReg
  have hmSp := sep_iff.mpr ⟨mReg, mRest, hu, hd, hReg, hRest⟩
  obtain ⟨es, hlen, hmArr⟩ := region_to_array32_sep (a := p) (n := nv) (by omega)
    (by framecalc using hmSp :
      (region p (4 * nv) ⋆ (region (p + BitVec.ofNat 64 (4 * nv)) pad ⋆ R)) m)
  rw [region_eq_memDom (a := p + BitVec.ofNat 64 (4 * nv)) (n := pad) (by omega)] at hmArr
  refine ⟨es, inRange (p + BitVec.ofNat 64 (4 * nv)) pad, hlen, by framecalc using hmArr,
    fun es' R' m' hlen' hm' => ?_⟩
  obtain ⟨m1, m2, hu1, hd1, hArr', h2⟩ := sep_iff.mp (by framecalc using hm' :
    (array (t := i32) p es' ⋆
      (MemDom (inRange (p + BitVec.ofNat 64 (4 * nv)) pad) ⋆ R')) m')
  have hReg' : region p (4 * nv) m1 := by
    have h0 := array_to_region (by rw [show i32.bytes = 4 from rfl, hlen']; omega) hArr'
    rw [show i32.bytes = 4 from rfl, hlen'] at h0
    exact h0
  rw [region_eq_memDom (a := p) (n := 4 * nv) (by omega)] at hReg'
  have hDomPair := sep_iff.mpr ⟨m1, m2, hu1, hd1, hReg', h2⟩
  exact ⟨_, memDom_merge (by framecalc using hDomPair :
    (MemDom (inRange p (4 * nv)) ⋆
      MemDom (inRange (p + BitVec.ofNat 64 (4 * nv)) pad) ⋆ R') m')⟩

private theorem replicate_set_last_map (nv : Nat) :
    ((List.replicate (nv + 1) (0#32)).set nv 1#32).map BitVec.toNat =
    List.replicate nv 0 ++ [1] := by
  induction nv with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ (n := k + 1), List.set_cons_succ, List.map_cons, ih,
      List.replicate_succ, List.cons_append]
    rfl

/-- **WP Soundness of `gb_build_rabinowitsch` (`<= std3`):**
`gb_build_rabinowitsch(ctx, res, f)` builds `mpolyRabinowitsch F = 1 - x_n * lift(F)`. -/
theorem gb_build_rabinowitsch_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hLift : Γ.Has "fmpz_mpoly_lift_var" fmpzMpolyLiftVarSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hSub : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec) :
    ∀ xs m Q X, gbBuildRabinowitschSpec xs m Q X →
      Func.wp Γ gb_build_rabinowitsch.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, fPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, F, dRes, R, hst, har, hnv56, hm, hQ⟩
  have hnv1_64 : F.nvars + 1 < 2 ^ 64 := by omega
  have hnv1Ne0 : F.nvars + 1 ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨_, hldNv⟩ := nullst_at_load_nvars
    (by framecalc using hm : (FmpzMpolyAt st fPtr F ⋆ _) m)
  have hmUnp := mpolyCtxPtrs_unpack (by framecalc using hm :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  have hldAr : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
    loadVal_cell64 (by framecalc using hmUnp)
  have hnv1Bv : BitVec.ofNat 64 F.nvars + 1#64 = BitVec.ofNat 64 (F.nvars + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : F.nvars < 2 ^ 64),
      Nat.mod_eq_of_lt hnv1_64]
  have hal40 : ((if BitVec.toNat (40 : BitVec 64) = 0 then 8
      else BitVec.toNat (40 : BitVec 64)) + 7) / 8 * 8 = 40 := by decide
  have hRet0 : ∀ st' ar' dRes' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
       WithDom (FmpzMpolySlot resPtr) dRes' ⋆ FmpzMpolyAt st' fPtr F ⋆ R) m' →
      Q (0#64, ()) m' := fun st' ar' dRes' m' hst' hExt' har' hAr' hm' =>
    (hQ 0#64 st' ar' dRes' m' (Or.inl rfl) hst' hExt' har' hAr').2 rfl (by framecalc using hm')
  dsimp only [Func.wp, gb_build_rabinowitsch, gb_build_rabinowitsch_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 F.nvars, hldNv, arenaPtr, hldAr, ?_⟩
  -- 1. Alloc `lifted` (40B)
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar,
    cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
    WithDom (FmpzMpolySlot resPtr) dRes ⋆ FmpzMpolyAt st fPtr F ⋆ R,
    har, by framecalc using hmUnp, ?_⟩
  dsimp only; intro liftPtr m1 hAlloc1
  rcases hAlloc1 with ⟨rfl, hm1⟩ | ⟨_, hLiftNe, h40L, har1, hExtAr1, hm1⟩
  · fbranch h1 h2
    · have hmP := mpolyCtxPtrs_pack (by framecalc using hm1 :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
          FlintArenaAt arenaPtr ar ⋆ _) m1)
      exact hRet0 st ar dRes m1 hst (PoolState.Extends.refl st) har
        (ArenaState.Extends.refl ar) (by framecalc using hmP)
    · exact absurd rfl h2
  rw [hal40] at h40L har1 hExtAr1 hm1
  fbranch h1 h2
  · exact absurd h1 hLiftNe
  obtain ⟨w0, w1, w2, w3, w4, hmLHdr⟩ := region_to_fmpzMpolyHdr_sep
    (by framecalc using hm1 : (region liftPtr 40 ⋆ _) m1)
  wp_unfold
  rw [show BitVec.ofNat 64 F.nvars + 1 = BitVec.ofNat 64 (F.nvars + 1) from hnv1Bv]
  obtain ⟨hs0, hs1, hs2, hs3, hs4, dLift0, hmLift0⟩ :=
    nullst_init_hdr5 (p := liftPtr) (m := m1) hnv1_64 (by framecalc using hmLHdr)
  refine ⟨hs0, hs1, hs2, hs3, hs4, ?_⟩
  generalize hmL0Eq :
    storeMem (storeMem (storeMem (storeMem (storeMem m1 i64 liftPtr 0#64)
      i64 (liftPtr + 8#64) 0#64) i64 (liftPtr + 16#64) 0#64)
      i64 (liftPtr + 24#64) 0#64) i64 (liftPtr + 32#64) (BitVec.ofNat 64 (F.nvars + 1)) = mL0
    at hmLift0 ⊢
  -- 2. Call `fmpz_mpoly_lift_var(arena, lifted, f)`
  have hmLiftSl := withDom_mono_pred (P' := FmpzMpolySlot liftPtr)
    (fun _ h => ⟨0, fmpzMpolySlotCapNv_to_slotCap h⟩) hmLift0
  refine wp_call_spec hLift ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar.bump 40, F, dLift0,
    cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
    WithDom (FmpzMpolySlot resPtr) dRes ⋆ R,
    hst, har1, hnv1_64, by framecalc using hmLiftSl, ?_⟩
  dsimp only; intro rcL arL dLift mL hrcL harL hExtArL
  have hExtAr0L := ArenaState.Extends.trans hExtAr1 hExtArL
  refine ⟨fun h1L hmL => ?_, fun h0L hmL => ?_⟩
  · subst h1L
    fbranch hzL hnzL
    · exact absurd hzL (by decide)
    -- 3. Alloc `ymulf` (40B)
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨arL,
      cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      WithDom (FmpzMpolyAt st liftPtr (mpolyLiftVar F)) dLift ⋆
      WithDom (FmpzMpolySlot resPtr) dRes ⋆ FmpzMpolyAt st fPtr F ⋆ R,
      harL, by framecalc using hmL, ?_⟩
    dsimp only; intro ymPtr mY hAllocY
    rcases hAllocY with ⟨rfl, hmY⟩ | ⟨_, hYmNe, h40Y, harY, hExtArY, hmY⟩
    · fbranch h1 h2
      · have hmP := mpolyCtxPtrs_pack (by framecalc using hmY :
          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
            FlintArenaAt arenaPtr arL ⋆ _) mY)
        have hmRL := nullst_retire_withDom (by framecalc using hmP :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st arL ⋆
            WithDom (FmpzMpolyAt st liftPtr (mpolyLiftVar F)) dLift ⋆ _) mY)
        exact hRet0 st (arL.retire dLift) dRes mY hst (PoolState.Extends.refl st)
          (ArenaState.Wf.retire harL)
          (ArenaState.Extends.trans hExtAr0L (ArenaState.Extends.retire _ _))
          (by framecalc using hmRL)
      · exact absurd rfl h2
    rw [hal40] at h40Y harY hExtArY hmY
    have hExtAr0Y := ArenaState.Extends.trans hExtAr0L hExtArY
    fbranch h1 h2
    · exact absurd h1 hYmNe
    obtain ⟨y0, y1, y2, y3, y4, hmYHdr⟩ := region_to_fmpzMpolyHdr_sep
      (by framecalc using hmY : (region ymPtr 40 ⋆ _) mY)
    wp_unfold
    obtain ⟨hy0, hy1, hy2, hy3, hy4, dYm0, hmYm0⟩ :=
      nullst_init_hdr5 (p := ymPtr) (m := mY) hnv1_64 (by framecalc using hmYHdr)
    refine ⟨hy0, hy1, hy2, hy3, hy4, ?_⟩
    generalize hmY0Eq :
      storeMem (storeMem (storeMem (storeMem (storeMem mY i64 ymPtr 0#64)
        i64 (ymPtr + 8#64) 0#64) i64 (ymPtr + 16#64) 0#64)
        i64 (ymPtr + 24#64) 0#64) i64 (ymPtr + 32#64) (BitVec.ofNat 64 (F.nvars + 1)) = mY0
      at hmYm0 ⊢
    -- 4. Alloc `yexp` (`(nv + 1) * 4` bytes)
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨arL.bump 40,
      cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      WithDom (FmpzMpolySlotCapNv ymPtr (F.nvars + 1) 0) dYm0 ⋆
      WithDom (FmpzMpolyAt st liftPtr (mpolyLiftVar F)) dLift ⋆
      WithDom (FmpzMpolySlot resPtr) dRes ⋆ FmpzMpolyAt st fPtr F ⋆ R,
      harY, by framecalc using hmYm0, ?_⟩
    dsimp only; intro yexpPtr mE hAllocE
    have h4nv1 : (BitVec.ofNat 64 (F.nvars + 1) * 4).toNat = 4 * (F.nvars + 1) := by
      simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv1_64]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hBumpE : ((if (BitVec.ofNat 64 (F.nvars + 1) * 4).toNat = 0 then 8
        else (BitVec.ofNat 64 (F.nvars + 1) * 4).toNat) + 7) / 8 * 8 =
        (4 * (F.nvars + 1) + 7) / 8 * 8 := by
      simp only [h4nv1, show 4 * (F.nvars + 1) ≠ 0 by omega, ↓reduceIte]
    rcases hAllocE with ⟨rfl, hmE⟩ | ⟨_, hYeNe, _, harE, hExtArE, hmE⟩
    · fbranch h3 h4
      · have hmP := mpolyCtxPtrs_pack (by framecalc using hmE :
          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
            FlintArenaAt arenaPtr (arL.bump 40) ⋆ _) mE)
        have hmR1 := nullst_retire_withDom (by framecalc using hmP :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st _ ⋆
            WithDom (FmpzMpolySlotCapNv ymPtr (F.nvars + 1) 0) dYm0 ⋆ _) mE)
        have hmR2 := nullst_retire_withDom (by framecalc using hmR1 :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st _ ⋆
            WithDom (FmpzMpolyAt st liftPtr (mpolyLiftVar F)) dLift ⋆ _) mE)
        exact hRet0 st _ dRes mE hst (PoolState.Extends.refl st)
          (ArenaState.Wf.retire (ArenaState.Wf.retire harY))
          (ArenaState.Extends.trans hExtAr0Y
            (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
              (ArenaState.Extends.retire _ _)))
          (by framecalc using hmR2)
      · exact absurd rfl h4
    rw [hBumpE] at harE hExtArE hmE
    have hExtAr0E := ArenaState.Extends.trans hExtAr0Y hExtArE
    fbranch h3 h4
    · exact absurd h3 hYeNe
    -- 5. `mpoly_exp_zero(yexp, nv + 1)`, store `yexp[nv] = 1u`, `fmpz_mpoly_mul_term`
    obtain ⟨es0, DpadE, hes0Len, hmArr0, hRetE⟩ :=
      nullst_region_to_arr32 (Nat.zero_lt_succ F.nvars) hnv56 (by framecalc using hmE :
        (region yexpPtr ((4 * (F.nvars + 1) + 7) / 8 * 8) ⋆ _) mE)
    refine wp_call_spec hExpZero ?_; dsimp only [vals, Arg.val]
    refine ⟨es0, _, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv1_64]; exact hes0Len,
      by framecalc using hmArr0, ?_⟩
    dsimp only; intro mZ hmZ
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv1_64] at hmZ
    obtain ⟨hstY, hmZ1⟩ := array32_store_idx (i := BitVec.ofNat 64 F.nvars) (v := 1#32)
      (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : F.nvars < 2 ^ 64)])
      (by framecalc using hmZ :
        (array (t := i32) yexpPtr (List.replicate (F.nvars + 1) 0#32) ⋆ _) mZ)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : F.nvars < 2 ^ 64)] at hmZ1
    wp_unfold; refine ⟨hstY, ?_⟩
    generalize hmZ1Eq : storeMem mZ i32 (yexpPtr + BitVec.ofNat 64 F.nvars * 4#64) 1#32 = mZ1
      at hmZ1 ⊢
    -- Convert `lifted` to `WithDom (FmpzMpolyAtCap ...)` and `ymulf` to `SlotCap`
    obtain ⟨mLA, mLB, huLA, hdLA, ⟨hLiftAt, hLiftDom⟩, hLB⟩ := sep_iff.mp (by framecalc using hmZ1 :
      (WithDom (FmpzMpolyAt st liftPtr (mpolyLiftVar F)) dLift ⋆ _) mZ1)
    obtain ⟨alLift, hLiftCap⟩ := fmpzMpolyAt_to_atCap (by exact hnv1_64) hLiftAt
    have hmLiftCap : (WithDom (FmpzMpolyAtCap st liftPtr (mpolyLiftVar F) alLift) dLift ⋆ _) mZ1 :=
      sep_iff.mpr ⟨mLA, mLB, huLA, hdLA, ⟨hLiftCap, hLiftDom⟩, hLB⟩
    have hmYmSl := withDom_mono_pred (fun _ h => fmpzMpolySlotCapNv_to_slotCap h)
      (by framecalc using hmLiftCap :
        (WithDom (FmpzMpolySlotCapNv ymPtr (F.nvars + 1) 0) dYm0 ⋆ _) mZ1)
    have hmZ1P := mpolyCtxPtrs_pack (by framecalc using hmYmSl :
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
        FlintArenaAt arenaPtr _ ⋆ _) mZ1)
    let yExpWs : List (BitVec 32) := (List.replicate (F.nvars + 1) 0#32).set F.nvars 1#32
    have hyExpLen : yExpWs.length = (mpolyLiftVar F).nvars := by simp [yExpWs, mpolyLiftVar]
    have hBi1 : BigInt.Denotes st 3#64 1 := Or.inl ⟨by unfold isInlineInt; omega, rfl⟩
    have hLiftNv : (mpolyLiftVar F).nvars = F.nvars + 1 := rfl
    refine wp_call_spec hMulTerm ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, arenaPtr, st, _, mpolyLiftVar F, 1, 0, alLift, yExpWs, dYm0, dLift,
      MemDom DpadE ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ FmpzMpolyAt st fPtr F ⋆ R,
      hst, harE, hBi1, hyExpLen,
      by rw [hLiftNv]; simp only [optExpArrayAt, hnv1Ne0, ↓reduceIte]; framecalc using hmZ1P, ?_⟩
    dsimp only; intro rcM stM arM alYmM dYmM mM hrcM hstM hExtStM harM hExtArM _
    have hExtAr0M := ArenaState.Extends.trans hExtAr0E hExtArM
    have hYmVal : mpolyMulTermSpec (mpolyLiftVar F) 1 (yExpWs.map BitVec.toNat) =
        gbMulTerm 1 (List.replicate F.nvars 0 ++ [1]) (mpolyLiftVar F) := by
      rw [replicate_set_last_map F.nvars, nullst_mulTerm_eq]
    rw [hYmVal]
    refine ⟨fun h1M hmM => ?_, fun h0M hmM => ?_⟩
    · subst h1M
      fbranch hzM hnzM
      · exact absurd hzM (by decide)
      -- Retire `lifted` and `yexp` immediately (no longer needed!)
      rw [hLiftNv] at hmM
      simp only [optExpArrayAt, hnv1Ne0, ↓reduceIte] at hmM
      obtain ⟨DE, hmRE⟩ := hRetE yExpWs _ mM (by simp [yExpWs]) (by framecalc using hmM)
      have hmU1 := mpolyCtxPtrs_unpack (by framecalc using hmRE :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM arM ⋆ _) mM)
      have hmA1 := arena_absorb_memDom (by framecalc using hmU1 :
        (FlintArenaAt arenaPtr arM ⋆ MemDom DE ⋆ _) mM)
      have hmP1 := mpolyCtxPtrs_pack (by framecalc using hmA1 :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stM ⋆
          FlintArenaAt arenaPtr (arM.retire DE) ⋆ _) mM)
      have hmR1 := nullst_retire_withDom (by framecalc using hmP1 :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM (arM.retire DE) ⋆
          WithDom (FmpzMpolyAtCap stM liftPtr (mpolyLiftVar F) alLift) dLift ⋆ _) mM)
      have hmF3 := nullst_at_mono_sep hExtStM (by framecalc using hmR1 :
        (FmpzMpolyAt st fPtr F ⋆ _) mM)
      have harM2 : ((arM.retire DE).retire dLift).Wf :=
        ArenaState.Wf.retire (ArenaState.Wf.retire harM)
      have hExtAr0M2 : ar.Extends ((arM.retire DE).retire dLift) :=
        ArenaState.Extends.trans hExtAr0M
          (ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _))
      -- 6. Alloc `onep` (40B), init header, `fmpz_mpoly_one`
      have hmUM2 := mpolyCtxPtrs_unpack (by framecalc using hmF3 :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM _ ⋆ _) mM)
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨(arM.retire DE).retire dLift,
        cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stM ⋆
        WithDom (FmpzMpolyAtCap stM ymPtr
          (gbMulTerm 1 (List.replicate F.nvars 0 ++ [1]) (mpolyLiftVar F)) alYmM) dYmM ⋆
        WithDom (FmpzMpolySlot resPtr) dRes ⋆ FmpzMpolyAt stM fPtr F ⋆ R,
        harM2, by framecalc using hmUM2, ?_⟩
      dsimp only; intro onePtr mO hAllocO
      rcases hAllocO with ⟨rfl, hmO⟩ | ⟨_, hOneNe, h40O, harO, hExtArO, hmO⟩
      · fbranch h1 h2
        · have hmP := mpolyCtxPtrs_pack (by framecalc using hmO :
            (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stM ⋆
              FlintArenaAt arenaPtr _ ⋆ _) mO)
          have hmRY := nullst_retire_withDom (by framecalc using hmP :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM _ ⋆
              WithDom (FmpzMpolyAtCap stM ymPtr _ alYmM) dYmM ⋆ _) mO)
          exact hRet0 stM _ dRes mO hstM hExtStM (ArenaState.Wf.retire harM2)
            (ArenaState.Extends.trans hExtAr0M2 (ArenaState.Extends.retire _ _))
            (by framecalc using hmRY)
        · exact absurd rfl h2
      rw [hal40] at h40O harO hExtArO hmO
      have hExtAr0O := ArenaState.Extends.trans hExtAr0M2 hExtArO
      fbranch h1 h2
      · exact absurd h1 hOneNe
      obtain ⟨o0, o1, o2, o3, o4, hmOHdr⟩ := region_to_fmpzMpolyHdr_sep
        (by framecalc using hmO : (region onePtr 40 ⋆ _) mO)
      wp_unfold
      obtain ⟨ho0, ho1, ho2, ho3, ho4, dOne0, hmOne0⟩ :=
        nullst_init_hdr5 (p := onePtr) (m := mO) hnv1_64 (by framecalc using hmOHdr)
      refine ⟨ho0, ho1, ho2, ho3, ho4, ?_⟩
      generalize hmO0Eq :
        storeMem (storeMem (storeMem (storeMem (storeMem mO i64 onePtr 0#64)
          i64 (onePtr + 8#64) 0#64) i64 (onePtr + 16#64) 0#64)
          i64 (onePtr + 24#64) 0#64) i64 (onePtr + 32#64) (BitVec.ofNat 64 (F.nvars + 1)) = mO0
        at hmOne0 ⊢
      refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
      refine ⟨stM, _, F.nvars + 1, 0, dOne0,
        cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stM ⋆
        WithDom (FmpzMpolyAtCap stM ymPtr _ alYmM) dYmM ⋆
        WithDom (FmpzMpolySlot resPtr) dRes ⋆ FmpzMpolyAt stM fPtr F ⋆ R,
        hstM, harO, by framecalc using hmOne0, ?_⟩
      dsimp only; intro rcO arO1 alOne dOne mO1 hrcO harO1 hExtArO1 _ _
      have hExtAr0O1 := ArenaState.Extends.trans hExtAr0O hExtArO1
      refine ⟨fun h1O hmO1 => ?_, fun h0O hmO1 => ?_⟩
      · subst h1O
        fbranch hzO hnzO
        · exact absurd hzO (by decide)
        -- 7. `fmpz_mpoly_sub(ctx, res, onep, ymulf)`
        have hmPO1 := mpolyCtxPtrs_pack (by framecalc using hmO1 :
          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stM ⋆
            FlintArenaAt arenaPtr arO1 ⋆ _) mO1)
        obtain ⟨mR0, mRRest, huR, hdR, ⟨⟨alRes, hRslot⟩, hRdom⟩, hRRest⟩ :=
          sep_iff.mp (by framecalc using hmPO1 : (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) mO1)
        have hmResCap : (WithDom (FmpzMpolySlotCap resPtr alRes) dRes ⋆ _) mO1 :=
          sep_iff.mpr ⟨mR0, mRRest, huR, hdR, ⟨hRslot, hRdom⟩, hRRest⟩
        have hResNeO : resPtr ≠ onePtr :=
          fmpzMpolySlot_at_ne (m := mO1) (by
            have h1 := withDom_elim (by framecalc using hmPO1 :
              (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) mO1)
            have h2 := nullst_atCap_to_at_sep (withDom_elim (by framecalc using h1 :
              (WithDom (FmpzMpolyAtCap stM onePtr _ alOne) dOne ⋆ _) mO1))
            framecalc using h2)
        have hResNeY : resPtr ≠ ymPtr :=
          fmpzMpolySlot_at_ne (m := mO1) (by
            have h1 := withDom_elim (by framecalc using hmPO1 :
              (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) mO1)
            have h2 := nullst_atCap_to_at_sep (withDom_elim (by framecalc using h1 :
              (WithDom (FmpzMpolyAtCap stM ymPtr _ alYmM) dYmM ⋆ _) mO1))
            framecalc using h2)
        have hOneNeY : onePtr ≠ ymPtr :=
          fmpzMpolyAt_at_ne (m := mO1) (by
            have h1 := nullst_atCap_to_at_sep (withDom_elim (by framecalc using hmPO1 :
              (WithDom (FmpzMpolyAtCap stM onePtr _ alOne) dOne ⋆ _) mO1))
            have h2 := nullst_atCap_to_at_sep (withDom_elim (by framecalc using h1 :
              (WithDom (FmpzMpolyAtCap stM ymPtr _ alYmM) dYmM ⋆ _) mO1))
            framecalc using h2)
        refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, arenaPtr, stM, arO1,
          mpolyOne (F.nvars + 1),
          gbMulTerm 1 (List.replicate F.nvars 0 ++ [1]) (mpolyLiftVar F),
          alRes, alOne, alYmM, dRes, dOne, dYmM,
          FmpzMpolyAt stM fPtr F ⋆ R,
          hstM, harO1, rfl, ?_, ?_⟩
        · simp only [FmpzMpolyBinCapPre, hResNeO, hResNeY, hOneNeY, ↓reduceIte]
          framecalc using hmResCap
        · dsimp only; intro rcS stS arS alResS dResS mS hrcS hstS hExtStS harS hExtArS _
          have hExtSt0S := PoolState.Extends.trans hExtStM hExtStS
          have hExtAr0S := ArenaState.Extends.trans hExtAr0O1 hExtArS
          refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
          · subst h1S
            simp only [FmpzMpolyBinCapPost, FmpzMpolyBinCapRest, hResNeO, hResNeY, hOneNeY,
              ↓reduceIte] at hmS
            have hmFS := nullst_at_mono_sep hExtStS (by framecalc using hmS :
              (FmpzMpolyAt stM fPtr F ⋆ _) mS)
            have hmR1 := nullst_retire_withDom (by framecalc using hmFS :
              (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stS arS ⋆
                WithDom (FmpzMpolyAtCap stS onePtr _ alOne) dOne ⋆ _) mS)
            have hmR2 := nullst_retire_withDom (by framecalc using hmR1 :
              (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stS _ ⋆
                WithDom (FmpzMpolyAtCap stS ymPtr _ alYmM) dYmM ⋆ _) mS)
            have hRabEq : mpolySub (mpolyOne (F.nvars + 1))
                (gbMulTerm 1 (List.replicate F.nvars 0 ++ [1]) (mpolyLiftVar F)) =
                mpolyRabinowitsch F := rfl
            rw [hRabEq] at hmR2
            have hmResAt := withDom_mono_pred (fun _ h => fmpzMpolyAtCap_to_at h)
              (by framecalc using hmR2 :
                (WithDom (FmpzMpolyAtCap stS resPtr (mpolyRabinowitsch F) alResS) dResS ⋆ _) mS)
            exact (hQ 1#64 stS _ dResS mS (Or.inr rfl) hstS hExtSt0S
              (ArenaState.Wf.retire (ArenaState.Wf.retire harS))
              (ArenaState.Extends.trans hExtAr0S
                (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                  (ArenaState.Extends.retire _ _)))).1 rfl (by framecalc using hmResAt)
          · subst h0S
            simp only [FmpzMpolyBinCapFail, FmpzMpolyBinCapRest, hResNeO, hResNeY, hOneNeY,
              ↓reduceIte] at hmS
            have hmFS := nullst_at_mono_sep hExtStS (by framecalc using hmS :
              (FmpzMpolyAt stM fPtr F ⋆ _) mS)
            have hmR1 := nullst_retire_withDom (by framecalc using hmFS :
              (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stS arS ⋆
                WithDom (FmpzMpolyAtCap stS onePtr _ alOne) dOne ⋆ _) mS)
            have hmR2 := nullst_retire_withDom (by framecalc using hmR1 :
              (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stS _ ⋆
                WithDom (FmpzMpolyAtCap stS ymPtr _ alYmM) dYmM ⋆ _) mS)
            have hmResSl := withDom_mono_pred (P' := FmpzMpolySlot resPtr)
              (fun _ h => ⟨alResS, h⟩) (by framecalc using hmR2 :
                (WithDom (FmpzMpolySlotCap resPtr alResS) dResS ⋆ _) mS)
            exact hRet0 stS _ dResS mS hstS hExtSt0S
              (ArenaState.Wf.retire (ArenaState.Wf.retire harS))
              (ArenaState.Extends.trans hExtAr0S
                (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                  (ArenaState.Extends.retire _ _)))
              (by framecalc using hmResSl)
      · subst h0O
        fbranch hzO hnzO
        · have hmP := mpolyCtxPtrs_pack (by framecalc using hmO1 :
            (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stM ⋆
              FlintArenaAt arenaPtr arO1 ⋆ _) mO1)
          have hmR1 := nullst_retire_withDom (by framecalc using hmP :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM arO1 ⋆
              WithDom (FmpzMpolySlotCapNv onePtr (F.nvars + 1) alOne) dOne ⋆ _) mO1)
          have hmR2 := nullst_retire_withDom (by framecalc using hmR1 :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM _ ⋆
              WithDom (FmpzMpolyAtCap stM ymPtr _ alYmM) dYmM ⋆ _) mO1)
          exact hRet0 stM _ dRes mO1 hstM hExtStM
            (ArenaState.Wf.retire (ArenaState.Wf.retire harO1))
            (ArenaState.Extends.trans hExtAr0O1
              (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                (ArenaState.Extends.retire _ _)))
            (by framecalc using hmR2)
        · exact absurd rfl hnzO
    · subst h0M
      fbranch hzM hnzM
      · rw [hLiftNv] at hmM
        simp only [optExpArrayAt, hnv1Ne0, ↓reduceIte] at hmM
        obtain ⟨DE, hmRE⟩ := hRetE yExpWs _ mM (by simp [yExpWs]) (by framecalc using hmM)
        have hmU1 := mpolyCtxPtrs_unpack (by framecalc using hmRE :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM arM ⋆ _) mM)
        have hmA1 := arena_absorb_memDom (by framecalc using hmU1 :
          (FlintArenaAt arenaPtr arM ⋆ MemDom DE ⋆ _) mM)
        have hmP1 := mpolyCtxPtrs_pack (by framecalc using hmA1 :
          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stM ⋆
            FlintArenaAt arenaPtr (arM.retire DE) ⋆ _) mM)
        have hmR1 := nullst_retire_withDom (by framecalc using hmP1 :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM _ ⋆
            WithDom (FmpzMpolyAtCap stM liftPtr (mpolyLiftVar F) alLift) dLift ⋆ _) mM)
        have hmR2 := nullst_retire_withDom (by framecalc using hmR1 :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stM _ ⋆
            WithDom (FmpzMpolySlotCap ymPtr alYmM) dYmM ⋆ _) mM)
        have hmFM := nullst_at_mono_sep hExtStM (by framecalc using hmR2 :
          (FmpzMpolyAt st fPtr F ⋆ _) mM)
        exact hRet0 stM _ dRes mM hstM hExtStM
          (ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire harM)))
          (ArenaState.Extends.trans hExtAr0M
            (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
              (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                (ArenaState.Extends.retire _ _))))
          (by framecalc using hmFM)
      · exact absurd rfl hnzM
  · subst h0L
    fbranch hzL hnzL
    · have hmP := mpolyCtxPtrs_pack (by framecalc using hmL :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
          FlintArenaAt arenaPtr arL ⋆ _) mL)
      have hmRL := nullst_retire_withDom (by framecalc using hmP :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st arL ⋆
          WithDom (FmpzMpolySlot liftPtr) dLift ⋆ _) mL)
      exact hRet0 st (arL.retire dLift) dRes mL hst (PoolState.Extends.refl st)
        (ArenaState.Wf.retire harL)
        (ArenaState.Extends.trans hExtAr0L (ArenaState.Extends.retire _ _))
        (by framecalc using hmRL)
    · exact absurd rfl hnzL

#assert_std3 gb_build_rabinowitsch_wp

private theorem nullst_array_append_one {st : PoolState} {p : BitVec 64}
    {Gs : List FmpzMpoly} {g : FmpzMpoly} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyArrayAt st p Gs ⋆
      FmpzMpolyAt st (p + BitVec.ofNat 64 (40 * Gs.length)) g ⋆ R) m) :
    (FmpzMpolyArrayAt st p (Gs ++ [g]) ⋆ R) m := by
  induction Gs generalizing p R with
  | nil =>
    simp only [FmpzMpolyArrayAt, List.nil_append, List.length_nil, Nat.mul_zero, emp_sep, sep_emp]
      at hm ⊢
    have h0 : p + BitVec.ofNat 64 0 = p := by simp
    rw [h0] at hm
    exact hm
  | cons hd tl ih =>
    simp only [FmpzMpolyArrayAt, List.cons_append, List.length_cons] at hm ⊢
    have haddr : p + BitVec.ofNat 64 (40 * (tl.length + 1)) =
        (p + 40#64) + BitVec.ofNat 64 (40 * tl.length) := by bv_omega
    rw [haddr] at hm
    have h1 := ih (p := p + 40#64) (R := FmpzMpolyAt st p hd ⋆ R) (by framecalc using hm)
    framecalc using h1

private theorem nullst_array_split_elem {st : PoolState} {p : BitVec 64}
    {Gs : List FmpzMpoly} {k : Nat} (hk : k < Gs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyArrayAt st p Gs ⋆ R) m) :
    ∃ (F : Mem 64 → Prop),
      (FmpzMpolyAt st (p + BitVec.ofNat 64 (40 * k)) (Gs[k]'hk) ⋆ F ⋆ R) m ∧
      ∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64), st.Extends st' →
        (FmpzMpolyAt st' (p + BitVec.ofNat 64 (40 * k)) (Gs[k]'hk) ⋆ F ⋆ R') m' →
        (FmpzMpolyArrayAt st' p Gs ⋆ R') m' := by
  induction Gs generalizing p k R with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons g gs ih =>
    simp only [FmpzMpolyArrayAt] at hm
    cases k with
    | zero =>
      refine ⟨FmpzMpolyArrayAt st (p + 40#64) gs, ?_, fun st' R' m' hExt hm' => ?_⟩
      · simpa using (by framecalc using hm :
          (FmpzMpolyAt st p g ⋆ FmpzMpolyArrayAt st (p + 40#64) gs ⋆ R) m)
      · simp only [FmpzMpolyArrayAt]
        simp only [Nat.mul_zero, List.getElem_cons_zero] at hm'
        have h0 : p + BitVec.ofNat 64 0 = p := by simp
        rw [h0] at hm'
        obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (by framecalc using hm' :
          (FmpzMpolyArrayAt st (p + 40#64) gs ⋆ (FmpzMpolyAt st' p g ⋆ R')) m')
        have htl := sep_iff.mpr ⟨m1, m2, hu, hd, FmpzMpolyArrayAt.mono hExt h1, h2⟩
        framecalc using htl
    | succ k' =>
      have hk' : k' < gs.length := Nat.lt_of_succ_lt_succ hk
      obtain ⟨F, hF, hBack⟩ := ih (p := p + 40#64) (k := k') hk' (R := FmpzMpolyAt st p g ⋆ R)
        (by framecalc using hm)
      have haddr : p + 40#64 + BitVec.ofNat 64 (40 * k') = p + BitVec.ofNat 64 (40 * (k' + 1)) := by
        bv_omega
      rw [haddr] at hF
      refine ⟨FmpzMpolyAt st p g ⋆ F, by simp only [List.getElem_cons_succ]; framecalc using hF,
        fun st' R' m' hExt hm' => ?_⟩
      rw [← haddr] at hm'
      simp only [List.getElem_cons_succ] at hm'
      have h1 := hBack st' (FmpzMpolyAt st p g ⋆ R') m' hExt (by framecalc using hm')
      have h2 := nullst_at_mono_sep hExt (by framecalc using h1 : (FmpzMpolyAt st p g ⋆ _) m')
      simp only [FmpzMpolyArrayAt]
      framecalc using h2

private theorem nullst_one_and_check
    {ctxPtr poolPtr arenaPtr fPtr gensPtr qsPtr gAllPtr onePtr ngens scaleH : BitVec 64}
    {st st2 : PoolState} {ar arO : ArenaState}
    {F qRab : FmpzMpoly} {Gs Qs : List FmpzMpoly} {d : Int}
    {dRab dArr dOne0 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mO0 : Mem 64}
    {Q postOne : Post [i64]} {X : XPost}
    (hst2 : st2.Wf) (hExtSt2 : st.Extends st2) (harO : arO.Wf) (hExtAr0O : ar.Extends arO)
    (hnv56 : F.nvars + 1 < 2 ^ 56)
    (hGsLen : Gs.length = ngens.toNat) (hQsLen : Qs.length = ngens.toNat)
    (hng56 : ngens.toNat + 1 < 2 ^ 56)
    (hGsNv : ∀ g ∈ Gs, g.nvars = F.nvars)
    (hqRabNv : qRab.nvars = F.nvars + 1) (hQsNv : ∀ q ∈ Qs, q.nvars = F.nvars + 1)
    (hScDen : BigInt.Denotes st scaleH d)
    (hmOne0 : (FlintArenaAt arenaPtr arO ⋆
      WithDom (FmpzMpolySlotCapNv onePtr (F.nvars + 1) 0) dOne0 ⋆
      cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
      WithDom (FmpzMpolyAt st2 gAllPtr (mpolyRabinowitsch F)) dRab ⋆
      WithDom (FmpzMpolyArrayAt st2 (gAllPtr + 40#64) (Gs.map mpolyLiftVar)) dArr ⋆
      FmpzMpolyAt st2 fPtr F ⋆ FmpzMpolyArrayAt st2 gensPtr Gs ⋆
      FmpzMpolyArrayAt st2 qsPtr (qRab :: Qs) ⋆ R) mO0)
    (hRet0 : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
       FmpzMpolyAt st' fPtr F ⋆ FmpzMpolyArrayAt st' gensPtr Gs ⋆
       FmpzMpolyArrayAt st' qsPtr (qRab :: Qs) ⋆ R) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → NullstellensatzCert.Valid Gs F ⟨d, qRab, Qs⟩) →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyAt st' fPtr F ⋆
       FmpzMpolyArrayAt st' gensPtr Gs ⋆ FmpzMpolyArrayAt st' qsPtr (qRab :: Qs) ⋆ R) m' →
      Q (rc, ()) m')
    (hPostOne0 : ∀ mO1, Q (0#64, ()) mO1 → postOne (0#64, ()) mO1)
    (hPostOne1 : ∀ mO1,
      gbCheckIdealMemSpec (ctxPtr, onePtr, gAllPtr, qsPtr, ngens + 1#64, scaleH, ()) mO1
        (fun r m3 => Q (r.1, ()) m3) X →
      postOne (1#64, ()) mO1) :
    fmpzMpolyOneSpec (arenaPtr, onePtr, ()) mO0 postOne X := by
  refine ⟨st2, arO, F.nvars + 1, 0, dOne0,
    cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
    WithDom (FmpzMpolyAt st2 gAllPtr (mpolyRabinowitsch F)) dRab ⋆
    WithDom (FmpzMpolyArrayAt st2 (gAllPtr + 40#64) (Gs.map mpolyLiftVar)) dArr ⋆
    FmpzMpolyAt st2 fPtr F ⋆ FmpzMpolyArrayAt st2 gensPtr Gs ⋆
    FmpzMpolyArrayAt st2 qsPtr (qRab :: Qs) ⋆ R,
    hst2, harO, by framecalc using hmOne0, ?_⟩
  intro rcO arO1 alOne dOne mO1 hrcO harO1 hExtArO1 _ _
  have hExtAr0O1 := ArenaState.Extends.trans hExtAr0O hExtArO1
  refine ⟨fun h1O hmO1 => ?_, fun h0O hmO1 => ?_⟩
  · subst h1O
    apply hPostOne1
    have hmPO1 := mpolyCtxPtrs_pack (by framecalc using hmO1 :
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
        FlintArenaAt arenaPtr arO1 ⋆ _) mO1)
    have hmCheckPre : (FlintPolyCtxAt ctxPtr st2 arO1 ⋆
        FmpzMpolyAt st2 onePtr (mpolyOne (F.nvars + 1)) ⋆
        FmpzMpolyArrayAt st2 gAllPtr (mpolyRabinowitsch F :: Gs.map mpolyLiftVar) ⋆
        FmpzMpolyArrayAt st2 qsPtr (qRab :: Qs) ⋆
        (FmpzMpolyAt st2 fPtr F ⋆ FmpzMpolyArrayAt st2 gensPtr Gs ⋆ R)) mO1 := by
      have h1 := nullst_atCap_to_at_sep (withDom_elim (by framecalc using hmPO1 :
        (WithDom (FmpzMpolyAtCap st2 onePtr (mpolyOne (F.nvars + 1)) alOne) dOne ⋆ _) mO1))
      have h2 := withDom_elim (by framecalc using h1 :
        (WithDom (FmpzMpolyAt st2 gAllPtr (mpolyRabinowitsch F)) dRab ⋆ _) mO1)
      have h3 := withDom_elim (by framecalc using h2 :
        (WithDom (FmpzMpolyArrayAt st2 (gAllPtr + 40#64) (Gs.map mpolyLiftVar)) dArr ⋆ _) mO1)
      have h4 := mpolyCtxPtrs_to_at (by framecalc using h3 :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 arO1 ⋆ _) mO1)
      simp only [FmpzMpolyArrayAt] at h4 ⊢
      framecalc using h4
    refine ⟨st2, arO1, mpolyOne (F.nvars + 1),
      mpolyRabinowitsch F :: Gs.map mpolyLiftVar, qRab :: Qs, d,
      FmpzMpolyAt st2 fPtr F ⋆ FmpzMpolyArrayAt st2 gensPtr Gs ⋆ R,
      hst2, harO1, hnv56,
      by simp only [List.length_cons, List.length_map, hGsLen,
        BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
      by simp only [List.length_cons, hQsLen,
        BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
      fun g hg => by
        rcases List.mem_cons.mp hg with rfl | htl
        · rfl
        · rcases List.mem_map.mp htl with ⟨g0, hg0, rfl⟩
          simp [mpolyLiftVar, hGsNv g0 hg0],
      fun q hq => by
        rcases List.mem_cons.mp hq with rfl | htl
        · exact hqRabNv
        · exact hQsNv q htl,
      BigInt.Denotes.mono hExtSt2 hScDen, hmCheckPre, ?_⟩
    intro rcC st3 ar3 m3 hrcC hst3 hExtSt3 har3 hExtAr3 hValidC hm3
    have hExtSt03 := PoolState.Extends.trans hExtSt2 hExtSt3
    have hExtAr03 := ArenaState.Extends.trans hExtAr0O1 hExtAr3
    obtain ⟨poolPtr3, arenaPtr3, hm3P⟩ := mpolyCtxAt_to_ptrs
      (by framecalc using hm3 : (FlintPolyCtxAt ctxPtr st3 ar3 ⋆ _) m3)
    obtain ⟨dOne3, hm3D1⟩ := withDom_intro (by framecalc using hm3P :
      (FmpzMpolyAt st3 onePtr (mpolyOne (F.nvars + 1)) ⋆ _) m3)
    obtain ⟨dGAll3, hm3D2⟩ := withDom_intro (by framecalc using hm3D1 :
      (FmpzMpolyArrayAt st3 gAllPtr (mpolyRabinowitsch F :: Gs.map mpolyLiftVar) ⋆ _) m3)
    have hm3R1 := nullst_retire_withDom (by framecalc using hm3D2 :
      (MpolyCtxPtrs ctxPtr poolPtr3 arenaPtr3 st3 ar3 ⋆
        WithDom (FmpzMpolyAt st3 onePtr (mpolyOne (F.nvars + 1))) dOne3 ⋆ _) m3)
    have hm3R2 := nullst_retire_withDom (by framecalc using hm3R1 :
      (MpolyCtxPtrs ctxPtr poolPtr3 arenaPtr3 st3 _ ⋆
        WithDom (FmpzMpolyArrayAt st3 gAllPtr (mpolyRabinowitsch F :: Gs.map mpolyLiftVar))
          dGAll3 ⋆ _) m3)
    have hm3F := nullst_at_mono_sep hExtSt3 (by framecalc using hm3R2 :
      (FmpzMpolyAt st2 fPtr F ⋆ _) m3)
    have hm3Gs := nullst_array_mono_sep hExtSt3 (by framecalc using hm3F :
      (FmpzMpolyArrayAt st2 gensPtr Gs ⋆ _) m3)
    have hm3Ctx := mpolyCtxPtrs_to_at (by framecalc using hm3Gs :
      (MpolyCtxPtrs ctxPtr poolPtr3 arenaPtr3 st3 _ ⋆ _) m3)
    exact hQ rcC st3 ((ar3.retire dOne3).retire dGAll3) m3 hrcC hst3 hExtSt03
      (ArenaState.Wf.retire (ArenaState.Wf.retire har3))
      (ArenaState.Extends.trans hExtAr03
        (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
          (ArenaState.Extends.retire _ _)))
      (fun h1C => by
        have hV := hValidC h1C
        exact ⟨hV.1, hqRabNv, (hV.2.2.1 qRab (List.Mem.head _)).2,
          hQsLen.trans hGsLen.symm,
          fun q hq => hV.2.2.1 q (List.Mem.tail _ hq), hV.2.2.2⟩)
      (by framecalc using hm3Ctx)
  · subst h0O
    apply hPostOne0
    have hmP := mpolyCtxPtrs_pack (by framecalc using hmO1 :
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
        FlintArenaAt arenaPtr arO1 ⋆ _) mO1)
    have hmR1 := nullst_retire_withDom (by framecalc using hmP :
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 arO1 ⋆
        WithDom (FmpzMpolySlotCapNv onePtr (F.nvars + 1) alOne) dOne ⋆ _) mO1)
    have hmR2 := nullst_retire_withDom (by framecalc using hmR1 :
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 _ ⋆
        WithDom (FmpzMpolyAt st2 gAllPtr (mpolyRabinowitsch F)) dRab ⋆ _) mO1)
    have hmR3 := nullst_retire_withDom (by framecalc using hmR2 :
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 _ ⋆
        WithDom (FmpzMpolyArrayAt st2 (gAllPtr + 40#64) (Gs.map mpolyLiftVar)) dArr ⋆ _) mO1)
    exact hRet0 st2 _ mO1 hst2 hExtSt2
      (ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire harO1)))
      (ArenaState.Extends.trans hExtAr0O1
        (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
          (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
            (ArenaState.Extends.retire _ _))))
      (by framecalc using hmR3)

/-- **Layer 2A Proof-Carrying Hilbert Nullstellensatz Checker WP Soundness (`<= std3`):**
`gb_check_nullstellensatz` satisfies `gbCheckNullstellensatzSpec`: returning `1` unconditionally
certifies `NullstellensatzCert.Valid Gs F ⟨d, qRab, Qs⟩`. -/
theorem gb_check_nullstellensatz_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hRab : Γ.Has "gb_build_rabinowitsch" gbBuildRabinowitschSpec)
    (hLift : Γ.Has "fmpz_mpoly_lift_var" fmpzMpolyLiftVarSpec)
    (hOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hCheck : Γ.Has "gb_check_ideal_mem" gbCheckIdealMemSpec) :
    ∀ xs m Q X, gbCheckNullstellensatzSpec xs m Q X →
      Func.wp Γ gb_check_nullstellensatz.body xs m Q X := by
  rintro ⟨ctxPtr, fPtr, gensPtr, qsPtr, ngens, scaleH, ⟨⟩⟩ m Q X
    ⟨st, ar, F, qRab, Gs, Qs, d, R, hst, har, hnv56, hGsLen, hQsLen, hng56,
      hGsNv, hqRabNv, hQsNv, hScDen, hm, hQ⟩
  have hnv1_64 : F.nvars + 1 < 2 ^ 64 := by omega
  obtain ⟨poolPtr, arenaPtr, hmCtx⟩ := mpolyCtxAt_to_ptrs
    (by framecalc using hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  have hmUnp := mpolyCtxPtrs_unpack (by framecalc using hmCtx :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  have hldPool : loadVal m i64 ctxPtr = some poolPtr :=
    loadVal_cell64 (by framecalc using hmUnp)
  have hRet0 : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
       FmpzMpolyAt st' fPtr F ⋆ FmpzMpolyArrayAt st' gensPtr Gs ⋆
       FmpzMpolyArrayAt st' qsPtr (qRab :: Qs) ⋆ R) m' →
      Q (0#64, ()) m' := fun st' ar' m' hst' hExt' har' hAr' hm' => by
    have hAt := mpolyCtxPtrs_to_at (by framecalc using hm' :
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆ _) m')
    exact hQ 0#64 st' ar' m' (Or.inl rfl) hst' hExt' har' hAr'
      (fun h => absurd h (by decide)) (by framecalc using hAt)
  dsimp only [Func.wp, gb_check_nullstellensatz, gb_check_nullstellensatz_body]
  wp_unfold; refine ⟨poolPtr, hldPool, ?_⟩
  -- 1. `bi_cmp(pool, scale, BI_ZERO) <= 0`
  refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨st, d, 0,
    cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
    FmpzMpolyAt st fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆
    FmpzMpolyArrayAt st qsPtr (qRab :: Qs) ⋆ R,
    hst, hScDen, Or.inl ⟨by unfold isInlineInt; omega, rfl⟩, by framecalc using hmUnp, ?_⟩
  dsimp only
  fbranch hLeZero hPos
  · exact hQ 0#64 st ar m (Or.inl rfl) hst (PoolState.Extends.refl st) har
      (ArenaState.Extends.refl ar) (fun h => absurd h (by decide)) hm
  · have hdPos : 0 < d := by
      by_cases h1 : d < 0
      · simp only [cmpInt64, h1, ↓reduceIte] at hPos; exact absurd hPos (by decide)
      · by_cases h2 : d = 0
        · subst h2; exact absurd hPos (by decide)
        · omega
    obtain ⟨_, hldNv⟩ := nullst_at_load_nvars
      (by framecalc using hmUnp : (FmpzMpolyAt st fPtr F ⋆ _) m)
    have hldAr : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
      loadVal_cell64 (by framecalc using hmUnp)
    have hnv1Bv : BitVec.ofNat 64 F.nvars + 1 = BitVec.ofNat 64 (F.nvars + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : F.nvars < 2 ^ 64),
        Nat.mod_eq_of_lt hnv1_64]
    have hng1Bv : (ngens + 1).toNat = ngens.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have h40ng1 : ((ngens + 1) * 40).toNat = 40 * (ngens.toNat + 1) := by
      rw [BitVec.toNat_mul, hng1Bv, show (40 : BitVec 64).toNat = 40 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hBumpG : ((if ((ngens + 1) * 40).toNat = 0 then 8 else ((ngens + 1) * 40).toNat) + 7) /
        8 * 8 = 40 * (ngens.toNat + 1) := by
      simp only [h40ng1, show 40 * (ngens.toNat + 1) ≠ 0 by omega, ↓reduceIte]; omega
    have hal40 : ((if BitVec.toNat (40 : BitVec 64) = 0 then 8
        else BitVec.toNat (40 : BitVec 64)) + 7) / 8 * 8 = 40 := by decide
    wp_unfold; refine ⟨BitVec.ofNat 64 F.nvars, hldNv, arenaPtr, hldAr, ?_⟩
    -- 2. Alloc `g_all` (`(ngens + 1) * 40` bytes)
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar,
      cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      FmpzMpolyAt st fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆
      FmpzMpolyArrayAt st qsPtr (qRab :: Qs) ⋆ R,
      har, by framecalc using hmUnp, ?_⟩
    dsimp only; intro gAllPtr m1 hAllocG
    rcases hAllocG with ⟨rfl, hm1⟩ | ⟨_, hGNe, _, har1, hExtAr1, hm1⟩
    · fbranch h1 h2
      · have hmP := mpolyCtxPtrs_pack (by framecalc using hm1 :
          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
            FlintArenaAt arenaPtr ar ⋆ _) m1)
        exact hRet0 st ar m1 hst (PoolState.Extends.refl st) har
          (ArenaState.Extends.refl ar) (by framecalc using hmP)
      · exact absurd rfl h2
    rw [hBumpG] at har1 hExtAr1 hm1
    fbranch h1 h2
    · exact absurd h1 hGNe
    -- Split `region gAllPtr (40 * (ngens + 1))` into `40` + `40 * ngens`
    have hspG := region_split (a := gAllPtr) (n1 := 40) (n2 := 40 * ngens.toNat) (by omega)
    rw [show 40 * (ngens.toNat + 1) = 40 + 40 * ngens.toNat by omega] at hm1
    rw [hspG] at hm1
    obtain ⟨w0, w1, w2, w3, w4, hmG0Hdr⟩ := region_to_fmpzMpolyHdr_sep
      (by framecalc using hm1 : (region gAllPtr 40 ⋆ _) m1)
    wp_unfold
    rw [hnv1Bv, show gAllPtr + 0 * 40 = gAllPtr by bv_omega]
    obtain ⟨hg0, hg1, hg2, hg3, hg4, dG0, hmG0⟩ :=
      nullst_init_hdr5 (p := gAllPtr) (m := m1) hnv1_64 (by framecalc using hmG0Hdr)
    refine ⟨hg0, hg1, hg2, hg3, hg4, ?_⟩
    generalize hmG0Eq :
      storeMem (storeMem (storeMem (storeMem (storeMem m1 i64 gAllPtr 0#64)
        i64 (gAllPtr + 8#64) 0#64) i64 (gAllPtr + 16#64) 0#64)
        i64 (gAllPtr + 24#64) 0#64) i64 (gAllPtr + 32#64) (BitVec.ofNat 64 (F.nvars + 1)) = mG0
      at hmG0 ⊢
    -- 3. `gb_build_rabinowitsch(ctx, &g_all[0], f)`
    have hmG0Sl := withDom_mono_pred (P' := FmpzMpolySlot gAllPtr)
      (fun _ h => ⟨0, fmpzMpolySlotCapNv_to_slotCap h⟩) hmG0
    have hmG0P := mpolyCtxPtrs_pack (by framecalc using hmG0Sl :
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
        FlintArenaAt arenaPtr _ ⋆ _) mG0)
    refine wp_call_spec hRab ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, arenaPtr, st, ar.bump (40 * (ngens.toNat + 1)), F, dG0,
      region (gAllPtr + 40#64) (40 * ngens.toNat) ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆ FmpzMpolyArrayAt st qsPtr (qRab :: Qs) ⋆ R,
      hst, har1, hnv56, by framecalc using hmG0P, ?_⟩
    dsimp only; intro rcR st2 ar2 dRab m2 hrcR hst2 hExtSt2 har2 hExtAr2
    have hExtAr02 := ArenaState.Extends.trans hExtAr1 hExtAr2
    refine ⟨fun h1R hm2 => ?_, fun h0R hm2 => ?_⟩
    · subst h1R
      fbranch hzR hnzR
      · exact absurd hzR (by decide)
      have hmGs2 := nullst_array_mono_sep hExtSt2 (by framecalc using hm2 :
        (FmpzMpolyArrayAt st gensPtr Gs ⋆ _) m2)
      have hmQs2 := nullst_array_mono_sep hExtSt2 (by framecalc using hmGs2 :
        (FmpzMpolyArrayAt st qsPtr (qRab :: Qs) ⋆ _) m2)
      -- 4. Loop over `k < ngens`: lift `gens[k]` into `g_all[k + 1]`
      obtain ⟨dArr0, hmArr0⟩ := withDom_intro
        (P := FmpzMpolyArrayAt st2 (gAllPtr + 40#64) ([] : List FmpzMpoly))
        (by simp only [FmpzMpolyArrayAt, emp_sep]; exact hmQs2)
      fwhile_vars (μ := fun k => ngens.toNat - k.toNat)
        (inv := fun k ml =>
          ∃ (arL : ArenaState) (dArr : BitVec 64 → Prop),
            k.toNat ≤ ngens.toNat ∧ arL.Wf ∧ ar.Extends arL ∧
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 arL ⋆
             WithDom (FmpzMpolyAt st2 gAllPtr (mpolyRabinowitsch F)) dRab ⋆
             WithDom (FmpzMpolyArrayAt st2 (gAllPtr + 40#64)
               ((Gs.take k.toNat).map mpolyLiftVar)) dArr ⋆
             region (gAllPtr + 40#64 + BitVec.ofNat 64 (40 * k.toNat))
               (40 * (ngens.toNat - k.toNat)) ⋆
             FmpzMpolyAt st2 fPtr F ⋆ FmpzMpolyArrayAt st2 gensPtr Gs ⋆
             FmpzMpolyArrayAt st2 qsPtr (qRab :: Qs) ⋆ R) ml)
      · rintro ⟨arL, dArr, hkLe, harL, hExtArL, hml⟩
        fbranch hkLt hkGe
        · have hkG : k.toNat < Gs.length := by omega
          have h40k : k * 40 = BitVec.ofNat 64 (40 * k.toNat) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_mul, Nat.mul_comm]
          have hgAddr : gensPtr + k * 40 = gensPtr + BitVec.ofNat 64 (40 * k.toNat) := by
            rw [h40k]
          have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by have := BitVec.isLt ngens; omega)]
          have h40k1 : gAllPtr + (k + 1) * 40 =
              gAllPtr + 40#64 + BitVec.ofNat 64 (40 * k.toNat) := by
            bv_omega
          obtain ⟨Fg, hFg, hFgBack⟩ := nullst_array_split_elem hkG
            (by framecalc using hml : (FmpzMpolyArrayAt st2 gensPtr Gs ⋆ _) ml)
          obtain ⟨_, hldGnv⟩ := nullst_at_load_nvars (by rw [sep_assoc] at hFg; exact hFg)
          have hgNvEq : (Gs[k.toNat]'hkG).nvars = F.nvars := hGsNv _ (List.getElem_mem hkG)
          rw [hgNvEq] at hldGnv
          wp_unfold; rw [hgAddr]
          refine ⟨BitVec.ofNat 64 F.nvars, hldGnv, ?_⟩
          fbranch hgNvNe hgNvEq'
          · exact absurd rfl hgNvNe
          -- Split 40B from `region (gAllPtr + 40 + 40*k) (40 * (ngens - k))`
          have hremEq : 40 * (ngens.toNat - k.toNat) =
              40 + 40 * (ngens.toNat - (k.toNat + 1)) := by omega
          have hspK := region_split
            (a := gAllPtr + 40#64 + BitVec.ofNat 64 (40 * k.toNat))
            (n1 := 40) (n2 := 40 * (ngens.toNat - (k.toNat + 1))) (by omega)
          have haddr2 : gAllPtr + 40#64 + BitVec.ofNat 64 (40 * k.toNat) + BitVec.ofNat 64 40 =
              gAllPtr + 40#64 + BitVec.ofNat 64 (40 * (k.toNat + 1)) := by bv_omega
          rw [haddr2] at hspK
          rw [hremEq, hspK] at hFg
          obtain ⟨u0, u1, u2, u3, u4, hmSlotHdr⟩ := region_to_fmpzMpolyHdr_sep
            (by framecalc using hFg :
              (region (gAllPtr + 40#64 + BitVec.ofNat 64 (40 * k.toNat)) 40 ⋆ _) ml)
          rw [h40k1]
          obtain ⟨hu0, hu1, hu2, hu3, hu4, dSlot, hmSlot⟩ :=
            nullst_init_hdr5 (p := gAllPtr + 40#64 + BitVec.ofNat 64 (40 * k.toNat)) (m := ml)
              hnv1_64 (by framecalc using hmSlotHdr)
          refine ⟨hu0, hu1, hu2, hu3, hu4, ?_⟩
          generalize hmSlEq :
            storeMem (storeMem (storeMem (storeMem (storeMem ml
              i64 (gAllPtr + 40#64 + BitVec.ofNat 64 (40 * k.toNat)) 0#64)
              i64 (gAllPtr + 40#64 + BitVec.ofNat 64 (40 * k.toNat) + 8#64) 0#64)
              i64 (gAllPtr + 40#64 + BitVec.ofNat 64 (40 * k.toNat) + 16#64) 0#64)
              i64 (gAllPtr + 40#64 + BitVec.ofNat 64 (40 * k.toNat) + 24#64) 0#64)
              i64 (gAllPtr + 40#64 + BitVec.ofNat 64 (40 * k.toNat) + 32#64)
                (BitVec.ofNat 64 (F.nvars + 1)) = mSl at hmSlot ⊢
          have hmSl2 := withDom_mono_pred
            (P' := FmpzMpolySlot (gAllPtr + 40#64 + BitVec.ofNat 64 (40 * k.toNat)))
            (fun _ h => ⟨0, fmpzMpolySlotCapNv_to_slotCap h⟩) hmSlot
          have hmUnpSl := mpolyCtxPtrs_unpack (by framecalc using hmSl2 :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 arL ⋆ _) mSl)
          refine wp_call_spec hLift ?_; dsimp only [vals, Arg.val]
          refine ⟨st2, arL, Gs[k.toNat]'hkG, dSlot,
            cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
            WithDom (FmpzMpolyAt st2 gAllPtr (mpolyRabinowitsch F)) dRab ⋆
            WithDom (FmpzMpolyArrayAt st2 (gAllPtr + 40#64)
              ((Gs.take k.toNat).map mpolyLiftVar)) dArr ⋆
            region (gAllPtr + 40#64 + BitVec.ofNat 64 (40 * (k.toNat + 1)))
              (40 * (ngens.toNat - (k.toNat + 1))) ⋆
            FmpzMpolyAt st2 fPtr F ⋆ Fg ⋆ FmpzMpolyArrayAt st2 qsPtr (qRab :: Qs) ⋆ R,
            hst2, harL, by rw [hgNvEq]; exact hnv1_64, by framecalc using hmUnpSl, ?_⟩
          dsimp only; intro rcLk arLk dSlot' mLk hrcLk harLk hExtArLk
          have hExtAr0Lk := ArenaState.Extends.trans hExtArL hExtArLk
          refine ⟨fun h1Lk hmLk => ?_, fun h0Lk hmLk => ?_⟩
          · subst h1Lk
            fbranch hzLk hnzLk
            · exact absurd hzLk (by decide)
            have hmReG := (hFgBack st2 _ mLk (PoolState.Extends.refl st2)
              (by framecalc using hmLk))
            have hmPk := mpolyCtxPtrs_pack (by framecalc using hmReG :
              (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
                FlintArenaAt arenaPtr arLk ⋆ _) mLk)
            -- Merge new lifted element into `WithDom (FmpzMpolyArrayAt ... (take (k+1)))`
            have hTakeMap : ((Gs.take (k.toNat + 1)).map mpolyLiftVar) =
                ((Gs.take k.toNat).map mpolyLiftVar) ++ [mpolyLiftVar (Gs[k.toNat]'hkG)] := by
              rw [List.take_succ_eq_append_getElem hkG, List.map_append]; rfl
            have hLenMap : ((Gs.take k.toNat).map mpolyLiftVar).length = k.toNat := by
              simp [List.length_take]; omega
            obtain ⟨mP, mRest, huP, hdP, hP, hRest⟩ := sep_iff.mp (by framecalc using hmPk :
              ((WithDom (FmpzMpolyArrayAt st2 (gAllPtr + 40#64)
                ((Gs.take k.toNat).map mpolyLiftVar)) dArr ⋆
                WithDom (FmpzMpolyAt st2 (gAllPtr + 40#64 + BitVec.ofNat 64 (40 * k.toNat))
                  (mpolyLiftVar (Gs[k.toNat]'hkG))) dSlot') ⋆ _) mLk)
            have hPair := sep_iff.mpr ⟨mP, mRest, huP, hdP, withDom_sep_intro hP, hRest⟩
            have hmLkNew := withDom_mono_pred
              (P' := FmpzMpolyArrayAt st2 (gAllPtr + 40#64)
                ((Gs.take (k.toNat + 1)).map mpolyLiftVar))
              (fun _ h => by
                rw [hTakeMap]
                have h0 := nullst_array_append_one (R := emp) (by rw [hLenMap, sep_emp]; exact h)
                rwa [sep_emp] at h0) hPair
            refine hBack (k + 1#64) mLk (by omega)
              ⟨arLk, fun x => dArr x ∨ dSlot' x, by omega, harLk, hExtAr0Lk, ?_⟩
            rw [hk1]; framecalc using hmLkNew
          · subst h0Lk
            fbranch hzLk hnzLk
            · have hmReG := (hFgBack st2 _ mLk (PoolState.Extends.refl st2)
                (by framecalc using hmLk))
              have hmPk := mpolyCtxPtrs_pack (by framecalc using hmReG :
                (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
                  FlintArenaAt arenaPtr arLk ⋆ _) mLk)
              have hmR1 := nullst_retire_withDom (by framecalc using hmPk :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 arLk ⋆
                  WithDom (FmpzMpolyAt st2 gAllPtr (mpolyRabinowitsch F)) dRab ⋆ _) mLk)
              have hmR2 := nullst_retire_withDom (by framecalc using hmR1 :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 _ ⋆
                  WithDom (FmpzMpolySlot (gAllPtr + 40#64 + BitVec.ofNat 64 (40 * k.toNat)))
                    dSlot' ⋆ _) mLk)
              have hmR3 := nullst_retire_withDom (by framecalc using hmR2 :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 _ ⋆
                  WithDom (FmpzMpolyArrayAt st2 (gAllPtr + 40#64)
                    ((Gs.take k.toNat).map mpolyLiftVar)) dArr ⋆ _) mLk)
              rw [region_eq_memDom (a := gAllPtr + 40#64 + BitVec.ofNat 64 (40 * (k.toNat + 1)))
                (n := 40 * (ngens.toNat - (k.toNat + 1))) (by omega)] at hmR3
              have hmU := mpolyCtxPtrs_unpack (by framecalc using hmR3 :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 _ ⋆ _) mLk)
              have hmA := arena_absorb_memDom (by framecalc using hmU :
                (FlintArenaAt arenaPtr _ ⋆ MemDom _ ⋆ _) mLk)
              have hmFin := mpolyCtxPtrs_pack (by framecalc using hmA :
                (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
                  FlintArenaAt arenaPtr _ ⋆ _) mLk)
              exact hRet0 st2 _ mLk hst2 hExtSt2
                (ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire
                  (ArenaState.Wf.retire harLk))))
                (ArenaState.Extends.trans hExtAr0Lk
                  (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                    (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                      (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                        (ArenaState.Extends.retire _ _)))))
                (by framecalc using hmFin)
            · exact absurd rfl hnzLk
        · -- Loop done (`k = ngens`): alloc `onep`, `fmpz_mpoly_one`, `gb_check_ideal_mem`
          have hkEq : k.toNat = ngens.toNat := by omega
          have hTakeAll : Gs.take k.toNat = Gs := List.take_of_length_le (by omega)
          have hRem0 : 40 * (ngens.toNat - k.toNat) = 0 := by omega
          rw [hTakeAll, hRem0, region_zero] at hml
          simp only [sep_emp] at hml
          -- 5. Alloc `onep` (40B)
          have hmUnpL := mpolyCtxPtrs_unpack (by framecalc using hml :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 arL ⋆ _) ml)
          refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
          refine ⟨arL,
            cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
            WithDom (FmpzMpolyAt st2 gAllPtr (mpolyRabinowitsch F)) dRab ⋆
            WithDom (FmpzMpolyArrayAt st2 (gAllPtr + 40#64) (Gs.map mpolyLiftVar)) dArr ⋆
            FmpzMpolyAt st2 fPtr F ⋆ FmpzMpolyArrayAt st2 gensPtr Gs ⋆
            FmpzMpolyArrayAt st2 qsPtr (qRab :: Qs) ⋆ R,
            harL, by framecalc using hmUnpL, ?_⟩
          dsimp only; intro onePtr mO hAllocO
          rcases hAllocO with ⟨rfl, hmO⟩ | ⟨_, hOneNe, h40O, harO, hExtArO, hmO⟩
          · fbranch h1 h2
            · have hmP := mpolyCtxPtrs_pack (by framecalc using hmO :
                (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st2 ⋆
                  FlintArenaAt arenaPtr arL ⋆ _) mO)
              have hmR1 := nullst_retire_withDom (by framecalc using hmP :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 arL ⋆
                  WithDom (FmpzMpolyAt st2 gAllPtr (mpolyRabinowitsch F)) dRab ⋆ _) mO)
              have hmR2 := nullst_retire_withDom (by framecalc using hmR1 :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 _ ⋆
                  WithDom (FmpzMpolyArrayAt st2 (gAllPtr + 40#64) (Gs.map mpolyLiftVar)) dArr ⋆
                  _) mO)
              exact hRet0 st2 _ mO hst2 hExtSt2 (ArenaState.Wf.retire (ArenaState.Wf.retire harL))
                (ArenaState.Extends.trans hExtArL
                  (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                    (ArenaState.Extends.retire _ _)))
                (by framecalc using hmR2)
            · exact absurd rfl h2
          rw [hal40] at h40O harO hExtArO hmO
          have hExtAr0O := ArenaState.Extends.trans hExtArL hExtArO
          fbranch h1 h2
          · exact absurd h1 hOneNe
          obtain ⟨o0, o1, o2, o3, o4, hmOHdr⟩ := region_to_fmpzMpolyHdr_sep
            (by framecalc using hmO : (region onePtr 40 ⋆ _) mO)
          wp_unfold
          obtain ⟨ho0, ho1, ho2, ho3, ho4, dOne0, hmOne0⟩ :=
            nullst_init_hdr5 (p := onePtr) (m := mO) hnv1_64 (by framecalc using hmOHdr)
          refine ⟨ho0, ho1, ho2, ho3, ho4, ?_⟩
          generalize hmO0Eq :
            storeMem (storeMem (storeMem (storeMem (storeMem mO i64 onePtr 0#64)
              i64 (onePtr + 8#64) 0#64) i64 (onePtr + 16#64) 0#64)
              i64 (onePtr + 24#64) 0#64) i64 (onePtr + 32#64) (BitVec.ofNat 64 (F.nvars + 1)) = mO0
            at hmOne0 ⊢
          -- 6. `fmpz_mpoly_one(arena, onep)` + `gb_check_ideal_mem`
          refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
          exact nullst_one_and_check hst2 hExtSt2 harO hExtAr0O hnv56 hGsLen hQsLen hng56
            hGsNv hqRabNv hQsNv hScDen (by framecalc using hmOne0) hRet0 hQ
            (fun mO1 h0 => by
              fbranch hzO hnzO
              · exact h0
              · exact absurd rfl hnzO)
            (fun mO1 hChk => by
              fbranch hzO hnzO
              · exact absurd hzO (by decide)
              · refine wp_call_spec hCheck ?_; dsimp only [wp, vals, Arg.val, lift2]; exact hChk)
      · wp_unfold
        refine hJ 0#64 m2 ⟨ar2, dArr0, Nat.zero_le _, har2, hExtAr02, ?_⟩
        have h0k : (0#64 : BitVec 64).toNat = 0 := rfl
        simp only [h0k, List.take_zero, List.map_nil, Nat.mul_zero, Nat.sub_zero]
        have hadd0 : gAllPtr + 40#64 + BitVec.ofNat 64 0 = gAllPtr + 40#64 := by simp
        rw [hadd0]
        framecalc using hmArr0
    · subst h0R
      fbranch hzR hnzR
      · have hmGs2 := nullst_array_mono_sep hExtSt2 (by framecalc using hm2 :
          (FmpzMpolyArrayAt st gensPtr Gs ⋆ _) m2)
        have hmQs2 := nullst_array_mono_sep hExtSt2 (by framecalc using hmGs2 :
          (FmpzMpolyArrayAt st qsPtr (qRab :: Qs) ⋆ _) m2)
        have hmR1 := nullst_retire_withDom (by framecalc using hmQs2 :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 ar2 ⋆
            WithDom (FmpzMpolySlot gAllPtr) dRab ⋆ _) m2)
        rw [region_eq_memDom (a := gAllPtr + 40#64) (n := 40 * ngens.toNat) (by omega)] at hmR1
        have hmU := mpolyCtxPtrs_unpack (by framecalc using hmR1 :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 (ar2.retire dRab) ⋆ _) m2)
        have hmA := arena_absorb_memDom (by framecalc using hmU :
          (FlintArenaAt arenaPtr (ar2.retire dRab) ⋆ MemDom _ ⋆ _) m2)
        have hmFin := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (by framecalc using hmA :
          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
            BiPool.At poolPtr st2 ⋆ FlintArenaAt arenaPtr _ ⋆ _) m2))
        exact hQ 0#64 st2 _ m2 (Or.inl rfl) hst2 hExtSt2
          (ArenaState.Wf.retire (ArenaState.Wf.retire har2))
          (ArenaState.Extends.trans hExtAr02
            (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
              (ArenaState.Extends.retire _ _)))
          (fun h => absurd h (by decide)) (by framecalc using hmFin)
      · exact absurd rfl hnzR

/-- **End-to-End Hilbert Nullstellensatz Soundness of `gb_check_nullstellensatz` (`<= std3`):**
Whenever `gb_check_nullstellensatz` returns `1`, `F` vanishes at every complex common root of
`Gs`. -/
theorem gb_check_nullstellensatz_complex_zero_sound (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hRab : Γ.Has "gb_build_rabinowitsch" gbBuildRabinowitschSpec)
    (hLift : Γ.Has "fmpz_mpoly_lift_var" fmpzMpolyLiftVarSpec)
    (hOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hCheck : Γ.Has "gb_check_ideal_mem" gbCheckIdealMemSpec)
    (ctxPtr fPtr gensPtr qsPtr ngens scaleH : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (st : PoolState) (ar : ArenaState) (F qRab : FmpzMpoly) (Gs Qs : List FmpzMpoly)
    (d : Int) (v : Nat → CComplex) (R : Mem 64 → Prop)
    (hst : st.Wf) (har : ar.Wf) (hnv56 : F.nvars + 1 < 2 ^ 56)
    (hGsLen : Gs.length = ngens.toNat) (hQsLen : Qs.length = ngens.toNat)
    (hng56 : ngens.toNat + 1 < 2 ^ 56)
    (hGsNv : ∀ g ∈ Gs, g.nvars = F.nvars ∧ evalMpolyC g v = (0, 0))
    (hqRabNv : qRab.nvars = F.nvars + 1) (hQsNv : ∀ q ∈ Qs, q.nvars = F.nvars + 1)
    (hScDen : BigInt.Denotes st scaleH d)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyAt st fPtr F ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆ FmpzMpolyArrayAt st qsPtr (qRab :: Qs) ⋆ R) m)
    (hQ : ∀ rc st' ar' m',
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → evalMpolyC F v = (0, 0)) →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyAt st' fPtr F ⋆
        FmpzMpolyArrayAt st' gensPtr Gs ⋆ FmpzMpolyArrayAt st' qsPtr (qRab :: Qs) ⋆ R) m' →
      Q (rc, ()) m') :
    Func.wp Γ gb_check_nullstellensatz.body
      (ctxPtr, fPtr, gensPtr, qsPtr, ngens, scaleH, ()) m Q X := by
  have hFCan := (nullst_at_load_nvars (by framecalc using hm : (FmpzMpolyAt st fPtr F ⋆ _) m)).1
  have hGsCan := nullst_array_all_canon
    (by framecalc using hm : (FmpzMpolyArrayAt st gensPtr Gs ⋆ _) m)
  refine gb_check_nullstellensatz_wp Γ hCmp hAlloc hRab hLift hOne hCheck _ m Q X
    ⟨st, ar, F, qRab, Gs, Qs, d, R, hst, har, hnv56, hGsLen, hQsLen, hng56,
      fun g hg => (hGsNv g hg).1, hqRabNv, hQsNv, hScDen, hm,
      fun rc st' ar' m' hrc hst' hExt' har' hAr' hV hm' =>
        hQ rc st' ar' m' hrc hst' hExt' har' hAr' (fun h1 =>
          nullstellensatzCert_sound Gs F ⟨d, qRab, Qs⟩ hFCan (hV h1) v
            (fun g hg => ⟨(hGsNv g hg).1, hGsCan g hg, (hGsNv g hg).2⟩)) hm'⟩

#assert_std3 gb_check_nullstellensatz_wp
#assert_std3 gb_check_nullstellensatz_complex_zero_sound

end

end LeanQbe.T.Examples.Flint.Proofs
