/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Stage-3 `init_projs_eta` Heap-Denotation Semantics
(`SingleFile/UnivIndLoopsSemEarlyStage3`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
shard discharging the `ok = true` heap-denotation semantic invariant of Stage 3
(`lkAddIndInitProjsEtaSpec` on `lkIndPreK 35`) transitioning `SfIndEarlySt2` → `SfIndEarlySt3`:

1. **Byte-Array Cell Slices & Fixed-Domain Frame Updates**:
   - `lkU8Cells`, `lkU8Cells_get`, `lkU8Cells_snoc`: separating-conjunction slices of `i8` cells
     at `base + idx` for the `m_has_projs` and `m_has_eta` arrays.
   - `sfStage3_write1_frame`, `sfStage3_write2_frame`: fixed-domain frame preservation for
     single-array (`projP[idx]` or `etaP[idx]`) and paired-array (`projP[idx]`, `etaP[idx]`)
     writes alongside arbitrary disjoint frame `P`.
2. **Compiled `lean__add_inductive_fn__is_rec` Bridge on `lkIndPreK 35`**:
   - `sfIndStage3_isRec_frame`: unwraps `"lean__add_inductive_fn__is_rec"` from `lkIndPreK 35`
     (`lkIndPre35_unwrap_is_rec`/`enter`) and `"lk_ind_has_ind_occ"` from `lkIndPreK 29`
     (`lkIndPre29_unwrap_has_ind_occ`/`enter`), walking `lkIsRecOuterLoop` → `lkIsRecCtorLoop` →
     `lkIsRecPiLoop` to thread any frame `P` preserved by `lkIndHasIndOccSpec (lkIndPreK 14)`.
3. **Stage-3 `LkIndLoopOkSpec` & `LkIndLoopStageSpec` Dischargers**:
   - `SfIndStage3LoopSem`: structured semantic obligations over `SfIndEarlySt2` (buffer split,
     `Prest` reconstruction of `SfIndEarlyStage2Inv`, constructor list length soundness, `is_rec`
     soundness, and `etaBytes[0]` field-sort hook).
   - `sfIndStage3_initProjsEta_ok_sem`, `sfIndStage3_initProjsEta_sem_compiled`: walk compiled
     `lkInitProjsEtaChain` by induction on remaining rows, pinning `indD`, `indSz`, `nindP`,
     `nind`, `isImpred`, `projP`, `etaP` directly from `SfIndEarlyStage2Inv`, updating
     `projBytes`/`etaBytes`, establishing `lkProjsEtaStepOk` on every row, and composing with
     `MR 108`'s `sfIndStage3_initProjsEta_compiled` to discharge `LkIndLoopStageSpec`!
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage3

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (lkCps lkCps_mono SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Early
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarly
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Architecture-free import guard: zero ISA imports permitted.
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndLoopsSemEarlyStage3 leaked arch imports: {arch.toList}"

local notation "ty2" => ([i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpB" => ([Ty.bool, Ty.bool, i32] : List Ty)

/-! ## Private Arithmetic, Fixed-Domain & Monotonicity Helpers -/

private theorem bv8_sw32_eq_zero_iff_s3 (b : BitVec 8) :
    b.setWidth 32 = 0#32 ↔ b = 0#8 := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
    have hb : b.toNat < 256 := b.isLt
    have h0 : b.toNat = 0 := by omega
    exact BitVec.eq_of_toNat_eq (by simpa using h0)
  · intro h; subst h; decide

private theorem cSpec_mono_s3 {Γ : Env} {nm : String} {as bs : List Ty} :
    SpecMono (Env.InductiveWp5.cSpec Γ nm as bs) := by
  intro xs m Q1 Q2 X1 X2 ⟨Q0, h0, hq0⟩ hq
  exact ⟨Q0, h0, fun r m' h' => hq r m' (hq0 r m' h')⟩

private theorem lkInitProjsEtaChain_mono_s3 {S_isRec : Spec ty2 tyExpB} (hM : SpecMono S_isRec)
    {rt st indD indSz nindP projP etaP : BitVec 64} {isImpred : BitVec 32}
    {Q1 Q2 : Post tyExpV} (hImp : ∀ r m', Q1 r m' → Q2 r m') :
    ∀ {idx : Nat} {rows : List (BitVec 64 × BitVec 64 × BitVec 8 × BitVec 8)} {m : Mem 64},
      lkInitProjsEtaChain S_isRec rt st indD indSz nindP projP etaP isImpred idx rows m Q1 →
      lkInitProjsEtaChain S_isRec rt st indD indSz nindP projP etaP isImpred idx rows m Q2
  | _, [], _, ⟨hm, hq⟩ => ⟨hm, hImp _ _ hq⟩
  | idx, (it, nind, oldP, oldE) :: rest, _, ⟨hm0, hHasP⟩ => by
    refine ⟨hm0, ?_⟩
    rcases hHasP with ⟨hp8, Rhp, hmHp, h1⟩
    refine ⟨hp8, Rhp, hmHp, ?_⟩
    dsimp only at h1 ⊢
    by_cases hhp : hp8.setWidth 32 = 0#32
    · rw [ite_eq_left hhp] at h1 ⊢
      rcases h1 with ⟨he8, Rhe, hmHe, h2⟩
      refine ⟨he8, Rhe, hmHe, ?_⟩
      dsimp only at h2 ⊢
      by_cases hhe : he8.setWidth 32 ≠ 0#32
      · rw [ite_eq_left hhe] at h2 ⊢; exact hImp _ _ h2
      · rw [ite_eq_right hhe] at h2 ⊢
        rcases h2 with ⟨Rw, hmW, hk⟩
        exact ⟨Rw, hmW, fun m3 hm3 => lkInitProjsEtaChain_mono_s3 hM hImp (hk m3 hm3)⟩
    · rw [ite_eq_right hhp] at h1 ⊢
      rcases h1 with ⟨cs, Rcs, hmCs, α, Elem, xs, hxl, hlm, h2⟩
      refine ⟨cs, Rcs, hmCs, α, Elem, xs, hxl, hlm, ?_⟩
      dsimp only at h2 ⊢
      by_cases hnc : BitVec.ofNat 64 xs.length ≠ 1#64
      · rw [ite_eq_left hnc] at h2 ⊢; exact hImp _ _ h2
      · rw [ite_eq_right hnc] at h2 ⊢
        rcases h2 with ⟨Rn, hmN, h3⟩
        refine ⟨Rn, hmN, ?_⟩
        by_cases hni : nind ≠ 0#64
        · rw [ite_eq_left hni] at h3 ⊢; exact hImp _ _ h3
        · rw [ite_eq_right hni] at h3 ⊢
          by_cases himp : isImpred ≠ 0#32
          · rw [ite_eq_left himp] at h3 ⊢; exact hImp _ _ h3
          · rw [ite_eq_right himp] at h3 ⊢
            rcases h3 with ⟨Rp, hmP, hkP⟩
            refine ⟨Rp, hmP, fun m3 hm3 => ?_⟩
            rcases hkP m3 hm3 with ⟨he8, Rhe, hmHe, h4⟩
            refine ⟨he8, Rhe, hmHe, ?_⟩
            dsimp only at h4 ⊢
            by_cases hhe : he8.setWidth 32 ≠ 0#32
            · rw [ite_eq_left hhe] at h4 ⊢
              refine hM _ _ _ _ _ _ h4 (fun ⟨ok, isRec, err, ⟨⟩⟩ m5 h5 => ?_)
              dsimp only at h5 ⊢
              cases ok
              · simp only [↓reduceIte] at h5 ⊢; exact hImp _ _ h5
              · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
                cases isRec
                · simp only [Bool.false_eq_true, ↓reduceIte] at h5 ⊢
                  rcases h5 with ⟨Re, hmE, hkE⟩
                  exact ⟨Re, hmE, fun m6 hm6 => lkInitProjsEtaChain_mono_s3 hM hImp (hkE m6 hm6)⟩
                · simp only [↓reduceIte] at h5 ⊢; exact hImp _ _ h5
            · rw [ite_eq_right hhe] at h4 ⊢
              rcases h4 with ⟨Re, hmE, hkE⟩
              exact ⟨Re, hmE, fun m5 hm5 => lkInitProjsEtaChain_mono_s3 hM hImp (hkE m5 hm5)⟩

private theorem lkIsRecPiLoop_mono_s3 {S_hasOcc : Spec ty2 [i32]} (hM : SpecMono S_hasOcc)
    {st : BitVec 64} {Q1 Q2 : Post tyExpB} {K1 K2 : Mem 64 → Prop}
    (hQ : ∀ r m', Q1 r m' → Q2 r m') (hK : ∀ m', K1 m' → K2 m') :
    ∀ {fuel : Nat} {t : BitVec 64} {m : Mem 64},
      lkIsRecPiLoop S_hasOcc st fuel t m Q1 K1 → lkIsRecPiLoop S_hasOcc st fuel t m Q2 K2
  | 0, _, _, h => False.elim h
  | fuel + 1, t, m, h => by
    dsimp only [lkIsRecPiLoop] at h ⊢
    dsimp only [lkCps, lkObjTagSpec] at h ⊢
    by_cases hsc : isTaggedScalar t = true
    · rw [ite_eq_left hsc] at h ⊢
      by_cases ht7 : (lkUnbox t).setWidth 32 = 7#32
      · rw [ite_eq_left ht7] at h ⊢
        rcases h with ⟨dom, Rd, hmd, hOcc⟩
        refine ⟨dom, Rd, hmd, hM _ _ _ _ _ _ hOcc (fun ⟨ho, ⟨⟩⟩ m2 h2 => ?_)⟩
        dsimp only at h2 ⊢
        by_cases h2e : ho = 2#32
        · rw [ite_eq_left h2e] at h2 ⊢; exact hQ _ _ h2
        · rw [ite_eq_right h2e] at h2 ⊢
          by_cases h0e : ho ≠ 0#32
          · rw [ite_eq_left h0e] at h2 ⊢; exact hQ _ _ h2
          · rw [ite_eq_right h0e] at h2 ⊢
            rcases h2 with ⟨bd, Rb, hmb, hRec⟩
            exact ⟨bd, Rb, hmb, lkIsRecPiLoop_mono_s3 hM hQ hK hRec⟩
      · rw [ite_eq_right ht7] at h ⊢; exact hK _ h
    · rw [ite_eq_right hsc] at h ⊢
      rcases h with ⟨hdr, Rh, hmh, h1⟩
      refine ⟨hdr, Rh, hmh, ?_⟩
      by_cases ht7 : hdr.tag.setWidth 32 = 7#32
      · rw [ite_eq_left ht7] at h1 ⊢
        rcases h1 with ⟨dom, Rd, hmd, hOcc⟩
        refine ⟨dom, Rd, hmd, hM _ _ _ _ _ _ hOcc (fun ⟨ho, ⟨⟩⟩ m2 h2 => ?_)⟩
        dsimp only at h2 ⊢
        by_cases h2e : ho = 2#32
        · rw [ite_eq_left h2e] at h2 ⊢; exact hQ _ _ h2
        · rw [ite_eq_right h2e] at h2 ⊢
          by_cases h0e : ho ≠ 0#32
          · rw [ite_eq_left h0e] at h2 ⊢; exact hQ _ _ h2
          · rw [ite_eq_right h0e] at h2 ⊢
            rcases h2 with ⟨bd, Rb, hmb, hRec⟩
            exact ⟨bd, Rb, hmb, lkIsRecPiLoop_mono_s3 hM hQ hK hRec⟩
      · rw [ite_eq_right ht7] at h1 ⊢; exact hK _ h1

private theorem lkIsRecCtorLoop_mono_s3 {S_hasOcc : Spec ty2 [i32]} (hM : SpecMono S_hasOcc)
    {st : BitVec 64} {Q1 Q2 : Post tyExpB} {K1 K2 : Mem 64 → Prop}
    (hQ : ∀ r m', Q1 r m' → Q2 r m') (hK : ∀ m', K1 m' → K2 m') :
    ∀ {n : Nat} {cs : BitVec 64} {m : Mem 64},
      lkIsRecCtorLoop S_hasOcc st n cs m Q1 K1 → lkIsRecCtorLoop S_hasOcc st n cs m Q2 K2
  | 0, _, _, ⟨h0, hk⟩ => ⟨h0, hK _ hk⟩
  | _ + 1, _, _, ⟨h0, h1, cd, Rcd, hmcd, cty, Rct, hmct, fuel, hPi⟩ =>
    ⟨h0, h1, cd, Rcd, hmcd, cty, Rct, hmct, fuel,
      lkIsRecPiLoop_mono_s3 hM hQ (fun _ ⟨nxt, Rnx, hmnx, hNext⟩ =>
        ⟨nxt, Rnx, hmnx, lkIsRecCtorLoop_mono_s3 hM hQ hK hNext⟩) hPi⟩

private theorem lkIsRecOuterLoop_mono_s3 {S_hasOcc : Spec ty2 [i32]} (hM : SpecMono S_hasOcc)
    {st : BitVec 64} {Keep : Mem 64 → Prop} {Q1 Q2 : Post tyExpB}
    (hQ : ∀ r m', Q1 r m' → Q2 r m') :
    ∀ {its : List (BitVec 64)} {m : Mem 64},
      lkIsRecOuterLoop S_hasOcc st Keep its m Q1 → lkIsRecOuterLoop S_hasOcc st Keep its m Q2
  | [], _, ⟨hk, hq⟩ => ⟨hk, hQ _ _ hq⟩
  | _ :: _, _, ⟨hk, cs, Rcs, hmcs, n, hC⟩ =>
    ⟨hk, cs, Rcs, hmcs, n, lkIsRecCtorLoop_mono_s3 hM hQ
      (fun _ hO => lkIsRecOuterLoop_mono_s3 hM hQ hO) hC⟩

private theorem projsEta_rows_snoc_s3 {vd : VInductDecl} {isImpred : BitVec 32}
    {preP preE : List (BitVec 8)} {bpNew beNew : BitVec 8} {vIt : VInductType}
    (hPE : preP.length = preE.length) (hvIt : vd.types[preP.length]? = some vIt)
    (hPrev : ∀ (d : Nat) (vIt' : VInductType) (bp be : BitVec 8),
      vd.types[d]? = some vIt' → preP[d]? = some bp → preE[d]? = some be →
      lkProjsEtaStepOk bp be (BitVec.ofNat 64 vIt'.ctors.length)
        (BitVec.ofNat 64 vIt'.indices.length) isImpred vd.isRec = true)
    (hStep : lkProjsEtaStepOk bpNew beNew (BitVec.ofNat 64 vIt.ctors.length)
      (BitVec.ofNat 64 vIt.indices.length) isImpred vd.isRec = true) :
    ∀ (d : Nat) (vIt' : VInductType) (bp be : BitVec 8),
      vd.types[d]? = some vIt' → (preP ++ [bpNew])[d]? = some bp →
      (preE ++ [beNew])[d]? = some be →
      lkProjsEtaStepOk bp be (BitVec.ofNat 64 vIt'.ctors.length)
        (BitVec.ofNat 64 vIt'.indices.length) isImpred vd.isRec = true := by
  intro d vIt' bp be hv' hbp hbe
  by_cases hlt : d < preP.length
  · rw [List.getElem?_append_left hlt] at hbp
    rw [List.getElem?_append_left (by omega)] at hbe
    exact hPrev d vIt' bp be hv' hbp hbe
  · have hdEq : d = preP.length := by
      have h1' : d < (preP ++ [bpNew]).length := (List.getElem?_eq_some_iff.mp hbp).1
      simp at h1'; omega
    subst hdEq
    rw [List.getElem?_append_right (Nat.le_refl _)] at hbp
    rw [List.getElem?_append_right (by omega)] at hbe
    have hsub0 : preP.length - preE.length = 0 := by omega
    simp [hsub0] at hbp hbe; subst hbp; subst hbe
    have hvEq : vIt' = vIt := Option.some.inj (hv'.symm.trans hvIt)
    subst hvEq; exact hStep

public section

/-! ## 1. Byte-Array Cell Slices & Fixed-Domain Frame Updates -/

/-- Separating-conjunction slice of `i8` cells starting at `base + BitVec.ofNat 64 idx`. -/
@[expose] def lkU8Cells (base : BitVec 64) : Nat → List (BitVec 8) → Mem 64 → Prop
  | _, [] => emp
  | idx, b :: bs =>
    cell (t := i8) (base + BitVec.ofNat 64 idx) b ⋆ lkU8Cells base (idx + 1) bs

/-- Project the `d`-th byte cell out of `lkU8Cells base idx bs ⋆ P`. -/
theorem lkU8Cells_get {base : BitVec 64} :
    ∀ {idx : Nat} {bs : List (BitVec 8)} {d : Nat} {b : BitVec 8} {P : Mem 64 → Prop} {m : Mem 64},
      (lkU8Cells base idx bs ⋆ P) m → bs[d]? = some b →
      ∃ R, (cell (t := i8) (base + BitVec.ofNat 64 (idx + d)) b ⋆ R) m
  | _, [], _, _, _, _, _, hget => by simp at hget
  | idx, hd :: tl, 0, b, P, m, h, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    dsimp only [lkU8Cells] at h
    exact ⟨lkU8Cells base (idx + 1) tl ⋆ P, by simpa using (by fperm h :
      (cell (t := i8) (base + BitVec.ofNat 64 idx) hd ⋆ (lkU8Cells base (idx + 1) tl ⋆ P)) m)⟩
  | idx, hd :: tl, d + 1, b, P, m, h, hget => by
    simp only [List.getElem?_cons_succ] at hget
    dsimp only [lkU8Cells] at h
    have h1 : (lkU8Cells base (idx + 1) tl ⋆
        (cell (t := i8) (base + BitVec.ofNat 64 idx) hd ⋆ P)) m := by fperm h
    have h2 := lkU8Cells_get h1 hget
    have hEq : idx + 1 + d = idx + (d + 1) := by omega
    rw [hEq] at h2
    exact h2

/-- Append one `i8` cell at `base + BitVec.ofNat 64 (idx + pre.length)` onto `lkU8Cells`. -/
theorem lkU8Cells_snoc {base : BitVec 64} :
    ∀ {idx : Nat} {pre : List (BitVec 8)} {b : BitVec 8} {m : Mem 64},
      (lkU8Cells base idx pre ⋆ cell (t := i8) (base + BitVec.ofNat 64 (idx + pre.length)) b) m →
      lkU8Cells base idx (pre ++ [b]) m
  | idx, [], b, m, h => by
    dsimp only [lkU8Cells, List.nil_append, List.length_nil, Nat.add_zero] at h ⊢
    fperm h
  | idx, hd :: tl, b, m, h => by
    dsimp only [lkU8Cells, List.cons_append, List.length_cons] at h ⊢
    have hEq : idx + (tl.length + 1) = idx + 1 + tl.length := by omega
    rw [hEq] at h
    have hA : (cell (t := i8) (base + BitVec.ofNat 64 idx) hd ⋆
        (lkU8Cells base (idx + 1) tl ⋆
          cell (t := i8) (base + BitVec.ofNat 64 (idx + 1 + tl.length)) b)) m := by fperm h
    exact sep_mono_r (fun _ ha => lkU8Cells_snoc ha) hA

/-- Fixed-domain frame update for one pointer cell `cell64 a1 v1` and one byte cell
`cell (t := i8) a2 b1` updating `b1 → bNew`, preserving any disjoint frame `P` alongside `R`! -/
theorem sfStage3_write1_frame {a1 v1 v2 a2 : BitVec 64} {b1 b2 bNew : BitVec 8}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hP : (cell64 a1 v1 ⋆ cell (t := i8) a2 b1 ⋆ P) m)
    (hR : (cell64 a1 v2 ⋆ cell (t := i8) a2 b2 ⋆ R) m) :
    v1 = v2 ∧ b1 = b2 ∧
    ∃ R' : Mem 64 → Prop, (cell64 a1 v1 ⋆ cell (t := i8) a2 b1 ⋆ R') m ∧
      ∀ m', (cell64 a1 v1 ⋆ cell (t := i8) a2 bNew ⋆ R') m' →
        (cell64 a1 v1 ⋆ cell (t := i8) a2 bNew ⋆ R) m' ∧
        (cell64 a1 v1 ⋆ cell (t := i8) a2 bNew ⋆ P) m' := by
  have hv : v1 = v2 := sfLoopCell64_agree (by fperm hP) (by fperm hR)
  have hb : b1 = b2 := sfLoopCell8_agree (by fperm hP) (by fperm hR)
  subst v2; subst b2
  have hPa : ((cell64 a1 v1 ⋆ cell (t := i8) a2 b1) ⋆ P) m := by fperm hP
  have hRa : ((cell64 a1 v1 ⋆ cell (t := i8) a2 b1) ⋆ R) m := by fperm hR
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hPa
  obtain ⟨mR, hmR, hRmR⟩ := sep_tighten_r hRa
  have hD := hasFixedDom_sep (hasFixedDom_cell64 a1 v1) (hasFixedDom_cell (t := i8) a2 b1)
  have hmEq := sep_fixedDom_cancel hD hD hmP hmR
  refine ⟨rfl, rfl, Eq mP, by fperm hmP, fun m' hm' => ?_⟩
  have hm'a : ((cell64 a1 v1 ⋆ cell (t := i8) a2 bNew) ⋆ Eq mP) m' := by fperm hm'
  have hOutR := sep_mono_r (fun _ h => h ▸ (hmEq ▸ hRmR)) hm'a
  have hOutP := sep_mono_r (fun _ h => h ▸ hPmP) hm'a
  exact ⟨by fperm hOutR, by fperm hOutP⟩

/-- Fixed-domain frame update for two pointer cells `cell64 a1 v1 ⋆ cell64 a2 v2` and two byte
cells `cell (t := i8) a3 b1 ⋆ cell (t := i8) a4 b2` updating `b1 → b1New, b2 → b2New`, preserving
any disjoint frame `P` alongside `R`! -/
theorem sfStage3_write2_frame {a1 v1 v1' a2 v2 v2' a3 a4 : BitVec 64}
    {b1 b1' b2 b2' b1New b2New : BitVec 8} {P R : Mem 64 → Prop} {m : Mem 64}
    (hP : (cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell (t := i8) a3 b1 ⋆ cell (t := i8) a4 b2 ⋆ P) m)
    (hR : (cell64 a1 v1' ⋆ cell64 a2 v2' ⋆ cell (t := i8) a3 b1' ⋆ cell (t := i8) a4 b2' ⋆ R) m) :
    v1 = v1' ∧ v2 = v2' ∧ b1 = b1' ∧ b2 = b2' ∧
    ∃ R' : Mem 64 → Prop,
      (cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell (t := i8) a3 b1 ⋆ cell (t := i8) a4 b2 ⋆ R') m ∧
      ∀ m',
        (cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell (t := i8) a3 b1New ⋆ cell (t := i8) a4 b2New ⋆ R') m' →
        (cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell (t := i8) a3 b1New ⋆ cell (t := i8) a4 b2New ⋆ R) m' ∧
        (cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ cell (t := i8) a3 b1New ⋆
          cell (t := i8) a4 b2New ⋆ P) m' := by
  have hv1 : v1 = v1' := sfLoopCell64_agree (by fperm hP) (by fperm hR)
  have hv2 : v2 = v2' := sfLoopCell64_agree (by fperm hP) (by fperm hR)
  have hb1 : b1 = b1' := sfLoopCell8_agree (by fperm hP) (by fperm hR)
  have hb2 : b2 = b2' := sfLoopCell8_agree (by fperm hP) (by fperm hR)
  subst v1'; subst v2'; subst b1'; subst b2'
  have hPa : (((cell64 a1 v1 ⋆ cell64 a2 v2) ⋆
      (cell (t := i8) a3 b1 ⋆ cell (t := i8) a4 b2)) ⋆ P) m := by fperm hP
  have hRa : (((cell64 a1 v1 ⋆ cell64 a2 v2) ⋆
      (cell (t := i8) a3 b1 ⋆ cell (t := i8) a4 b2)) ⋆ R) m := by fperm hR
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hPa
  obtain ⟨mR, hmR, hRmR⟩ := sep_tighten_r hRa
  have hD := hasFixedDom_sep
    (hasFixedDom_sep (hasFixedDom_cell64 a1 v1) (hasFixedDom_cell64 a2 v2))
    (hasFixedDom_sep (hasFixedDom_cell (t := i8) a3 b1) (hasFixedDom_cell (t := i8) a4 b2))
  have hmEq := sep_fixedDom_cancel hD hD hmP hmR
  refine ⟨rfl, rfl, rfl, rfl, Eq mP, by fperm hmP, fun m' hm' => ?_⟩
  have hm'a : (((cell64 a1 v1 ⋆ cell64 a2 v2) ⋆
      (cell (t := i8) a3 b1New ⋆ cell (t := i8) a4 b2New)) ⋆ Eq mP) m' := by fperm hm'
  have hOutR := sep_mono_r (fun _ h => h ▸ (hmEq ▸ hRmR)) hm'a
  have hOutP := sep_mono_r (fun _ h => h ▸ hPmP) hm'a
  exact ⟨by fperm hOutR, by fperm hOutP⟩

/-! ## 2. Compiled `lean__add_inductive_fn__is_rec` Frame Bridge on `lkIndPreK 35` -/

/-- **Compiled `is_rec` Frame Preservation (`sfIndStage3_isRec_frame`)**:
unwraps `"lean__add_inductive_fn__is_rec"` from `lkIndPreK 35` (`lkIndPre35_unwrap_is_rec` /
`enter`) and `"lk_ind_has_ind_occ"` from `lkIndPreK 29` (`lkIndPre29_unwrap_has_ind_occ` /
`enter`), walking `lkIsRecOuterLoop` → `lkIsRecCtorLoop` → `lkIsRecPiLoop` to prove that any
predicate `P : Mem 64 → Prop` preserved by `lkIndHasIndOccSpec (lkIndPreK 14)` (when `ho ≠ 2#32`)
is preserved across `is_rec` whenever `ok = true`! -/
theorem sfIndStage3_isRec_frame {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64} {Q : Post tyExpB}
    (hOcc : ∀ {e : BitVec 64} {m0 : Mem 64} {K : Post [i32]}, P m0 →
      lkIndHasIndOccSpec (lkIndPreK 14 Γext Ψ ro) (st, e, ()) m0 K (fun _ _ _ _ => False) →
      lkIndHasIndOccSpec (lkIndPreK 14 Γext Ψ ro) (st, e, ()) m0
        (fun (ho, ()) m1 => K (ho, ()) m1 ∧ (ho ≠ 2#32 → P m1)) (fun _ _ _ _ => False))
    (hP : P m)
    (hSpec : Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
      ty2 tyExpB (rt, st, ()) m Q (fun _ _ _ _ => False)) :
    Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
      ty2 tyExpB (rt, st, ()) m
      (fun (ok, isRec, err, ()) m' => Q (ok, isRec, err, ()) m' ∧ (ok = true → P m'))
      (fun _ _ _ _ => False) := by
  let S_occ := Env.InductiveWp5.cSpec (lkIndPreK 29 Γext Ψ ro) "lk_ind_has_ind_occ" ty2 [i32]
  have hOccC : ∀ {e : BitVec 64} {m0 : Mem 64} {K : Post [i32]}, P m0 →
      S_occ (st, e, ()) m0 K (fun _ _ _ _ => False) →
      S_occ (st, e, ()) m0 (fun (ho, ()) m1 => K (ho, ()) m1 ∧ (ho ≠ 2#32 → P m1))
        (fun _ _ _ _ => False) := by
    intro e m0 K hPm ⟨Q0, h0, hq0⟩
    obtain ⟨Q1, h1, hq1⟩ := lkIndPre29_unwrap_has_ind_occ h0
    exact ⟨_, lkIndPre29_enter_has_ind_occ (hOcc hPm h1),
      fun ⟨ho, ⟨⟩⟩ m1 ⟨hq, hp⟩ => ⟨hq0 _ m1 (hq1 _ m1 hq), hp⟩⟩
  rcases hSpec with ⟨Q0, h0, hq0⟩
  obtain ⟨Q1, hRec, hq1⟩ := lkIndPre35_unwrap_is_rec h0
  let Q1' : Post tyExpB := fun (ok, isRec, err, ()) m' => Q1 (ok, isRec, err, ()) m' ∧
    (ok = true → P m')
  have hPi : ∀ (fuel : Nat) (t : BitVec 64) (m0 : Mem 64) (K : Mem 64 → Prop),
      P m0 → lkIsRecPiLoop S_occ st fuel t m0 Q1 K →
      lkIsRecPiLoop S_occ st fuel t m0 Q1' (fun m1 => K m1 ∧ P m1) := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ h; exact False.elim h
    | succ fuel ih =>
      intro t m0 K hPm h
      dsimp only [lkIsRecPiLoop, lkCps, lkObjTagSpec] at h ⊢
      by_cases hsc : isTaggedScalar t = true
      · rw [ite_eq_left hsc] at h ⊢
        by_cases ht7 : (lkUnbox t).setWidth 32 = 7#32
        · rw [ite_eq_left ht7] at h ⊢
          rcases h with ⟨dom, Rd, hmd, hO⟩
          refine ⟨dom, Rd, hmd, cSpec_mono_s3 _ _ _ _ _ (fun _ _ _ _ => False) (hOccC hPm hO)
            (fun ⟨ho, ⟨⟩⟩ m2 ⟨h2, hp2⟩ => ?_)⟩
          dsimp only at h2 ⊢
          by_cases h2e : ho = 2#32
          · rw [ite_eq_left h2e] at h2 ⊢; exact ⟨h2, fun hf => by cases hf⟩
          · rw [ite_eq_right h2e] at h2 ⊢
            by_cases h0e : ho ≠ 0#32
            · rw [ite_eq_left h0e] at h2 ⊢; exact ⟨h2, fun _ => hp2 h2e⟩
            · rw [ite_eq_right h0e] at h2 ⊢
              rcases h2 with ⟨bd, Rb, hmb, hNext⟩
              exact ⟨bd, Rb, hmb, ih bd m2 K (hp2 h2e) hNext⟩
        · rw [ite_eq_right ht7] at h ⊢; exact ⟨h, hPm⟩
      · rw [ite_eq_right hsc] at h ⊢
        rcases h with ⟨hdr, Rh, hmh, h1⟩
        refine ⟨hdr, Rh, hmh, ?_⟩
        by_cases ht7 : hdr.tag.setWidth 32 = 7#32
        · rw [ite_eq_left ht7] at h1 ⊢
          rcases h1 with ⟨dom, Rd, hmd, hO⟩
          refine ⟨dom, Rd, hmd, cSpec_mono_s3 _ _ _ _ _ (fun _ _ _ _ => False) (hOccC hPm hO)
            (fun ⟨ho, ⟨⟩⟩ m2 ⟨h2, hp2⟩ => ?_)⟩
          dsimp only at h2 ⊢
          by_cases h2e : ho = 2#32
          · rw [ite_eq_left h2e] at h2 ⊢; exact ⟨h2, fun hf => by cases hf⟩
          · rw [ite_eq_right h2e] at h2 ⊢
            by_cases h0e : ho ≠ 0#32
            · rw [ite_eq_left h0e] at h2 ⊢; exact ⟨h2, fun _ => hp2 h2e⟩
            · rw [ite_eq_right h0e] at h2 ⊢
              rcases h2 with ⟨bd, Rb, hmb, hNext⟩
              exact ⟨bd, Rb, hmb, ih bd m2 K (hp2 h2e) hNext⟩
        · rw [ite_eq_right ht7] at h1 ⊢; exact ⟨h1, hPm⟩
  have hCtor : ∀ (n : Nat) (cs : BitVec 64) (m0 : Mem 64) (K : Mem 64 → Prop),
      P m0 → lkIsRecCtorLoop S_occ st n cs m0 Q1 K →
      lkIsRecCtorLoop S_occ st n cs m0 Q1' (fun m1 => K m1 ∧ P m1) := by
    intro n; induction n with
    | zero => intro _ _ _ hPm ⟨h0, hk⟩; exact ⟨h0, hk, hPm⟩
    | succ n ih =>
      intro cs m0 K hPm ⟨h0, h1, cd, Rcd, hmcd, cty, Rct, hmct, fuel, hP0⟩
      refine ⟨h0, h1, cd, Rcd, hmcd, cty, Rct, hmct, fuel,
        lkIsRecPiLoop_mono_s3 cSpec_mono_s3 (fun _ _ hx => hx)
          (fun m2 ⟨⟨nxt, Rnx, hmnx, hNext⟩, hPm2⟩ => ⟨nxt, Rnx, hmnx, ih nxt m2 K hPm2 hNext⟩)
          (hPi fuel cty m0 _ hPm hP0)⟩
  have hOuter : ∀ (Keep : Mem 64 → Prop) (its : List (BitVec 64)) (m0 : Mem 64),
      P m0 → lkIsRecOuterLoop S_occ st Keep its m0 Q1 →
      lkIsRecOuterLoop S_occ st Keep its m0 Q1' := by
    intro Keep its; induction its with
    | nil => intro m0 hPm ⟨hk, hq⟩; exact ⟨hk, hq, fun _ => hPm⟩
    | cons it rest ih =>
      intro m0 hPm ⟨hk, cs, Rcs, hmcs, n, hC0⟩
      exact ⟨hk, cs, Rcs, hmcs, n, lkIsRecCtorLoop_mono_s3 cSpec_mono_s3 (fun _ _ hx => hx)
        (fun m2 ⟨hNext, hPm2⟩ => ih m2 hPm2 hNext) (hCtor n cs m0 _ hPm hC0)⟩
  rcases hRec with ⟨indData, indSz, its, hlen, hfit, hOut⟩
  exact ⟨Q1', lkIndPre35_enter_is_rec ⟨indData, indSz, its, hlen, hfit, hOuter _ its m hP hOut⟩,
    fun ⟨ok, isRec, err, ⟨⟩⟩ m' ⟨hq, hp⟩ => ⟨hq0 _ m' (hq1 _ m' hq), hp⟩⟩

/-! ## 3. Stage-3 `LkIndLoopOkSpec` & `LkIndLoopStageSpec` Dischargers -/

/-- Structured semantic soundness bundle for Stage 3 (`init_projs_eta` on `lkIndPreK 35`):
decomposes `SfIndEarlyStage2Inv` into mutable `projP`/`etaP` `lkU8Cells` buffers plus a
disjoint static frame `Prest s`, pairs constructor-count, `is_rec`, and `etaBytes[0]` field-sort
hooks, and transitions `SfIndEarlySt2` → `SfIndEarlySt3`.
Retained fields: `pre_split`, `prest_stage2`, `ctors_len_eq`, `isRec_sem`, `eta0_fields`. -/
structure SfIndStage3LoopSem (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : LkHeapDen) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr opsPtr st : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (vd : VInductDecl)
    (Prest : SfIndEarlyStage2Snap → Mem 64 → Prop) : Prop where
  pre_split : ∀ (s : SfIndEarlyStage2Snap) (m : Mem 64),
    SfIndEarlyStage2Inv den env lkenv rt pool envPtr opsPtr st lps np tys vd s m →
    ∃ (oldPs oldEs : List (BitVec 8)),
      oldPs.length = s.indSz.toNat ∧ oldEs.length = s.indSz.toNat ∧
      (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
        lkU8Cells s.projP 0 oldPs ⋆ lkU8Cells s.etaP 0 oldEs ⋆ Prest s) m
  prest_stage2 : ∀ (s : SfIndEarlyStage2Snap) (m : Mem 64),
    (∃ R, (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆ Prest s ⋆ R) m) →
    SfIndEarlyStage2Inv den env lkenv rt pool envPtr opsPtr st lps np tys vd s m
  ctors_len_eq : ∀ (s : SfIndEarlyStage2Snap) (d : Nat) (it cs nct : BitVec 64)
      (vIt : VInductType) (m : Mem 64),
    SfIndEarlyStage2Inv den env lkenv rt pool envPtr opsPtr st lps np tys vd s m →
    vd.types[d]? = some vIt →
    (∃ R, (cell64 (s.indData + BitVec.ofNat 64 (d * 8)) it ⋆ R) m) →
    (∃ R, (cell64 (it + BitVec.ofNat 64 (8 + 2 * 8)) cs ⋆ R) m) →
    (∃ (α : Type) (Elem : BitVec 64 → α → Prop) (xs : List α),
      xs.length < 2 ^ 64 ∧ lkListMemAt Elem m xs cs ∧ nct = BitVec.ofNat 64 xs.length) →
    nct = BitVec.ofNat 64 vIt.ctors.length
  isRec_sem : ∀ (s : SfIndEarlyStage2Snap) (P : Mem 64 → Prop) {m : Mem 64} {K : Post tyExpB},
    P m →
    SfIndEarlyStage2Inv den env lkenv rt pool envPtr opsPtr st lps np tys vd s m →
    Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec" ty2 tyExpB
      (rt, st, ()) m K (fun _ _ _ _ => False) →
    Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec" ty2 tyExpB
      (rt, st, ()) m
      (fun (ok, isRec, err, ()) m' =>
        K (ok, isRec, err, ()) m' ∧ (ok = true → isRec = false → P m' ∧ vd.isRec = false))
      (fun _ _ _ _ => False)
  eta0_fields : ∀ (s : SfIndEarlyStage2Snap) (it : BitVec 64) (hp8 he8 : BitVec 8)
      (m0 m1 : Mem 64),
    SfIndEarlyStage2Inv den env lkenv rt pool envPtr opsPtr st lps np tys vd s m0 →
    SfIndEarlyStage2Inv den env lkenv rt pool envPtr opsPtr st lps np tys vd s m1 →
    (∃ R, (cell64 (s.indData + 0#64) it ⋆ R) m0) →
    (∃ R, (cell (t := i8) (it + BitVec.ofNat 64 (8 + 26)) hp8 ⋆ R) m0) → hp8 ≠ 0#8 →
    (∃ R, (cell (t := i8) (it + BitVec.ofNat 64 (8 + 27)) he8 ⋆ R) m1) → he8 ≠ 0#8 →
    vd.isRec = false →
    ∀ vIt c, vd.types = [vIt] → vIt.ctors = [c] →
      ∀ i, i < c.fields.length → (c.fieldSorts.getD i .zero).IsZero

/-- **Stage-3 Pure `ok = true` Invariant Discharger (`sfIndStage3_initProjsEta_ok_sem`)**:
walks real compiled `lkInitProjsEtaChain` over `lkIndPreK 35` by induction on `rows`, pinning
`indD`, `indSz`, `nindP`, `nind`, `isImpred`, `projP`, and `etaP` directly against
`SfIndEarlyStage2Inv`, framing every byte write with `sfStage3_write1_frame`/`write2_frame`, and
discharging `LkIndLoopOkSpec` into `SfIndEarlySt3`! -/
theorem sfIndStage3_initProjsEta_ok_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr opsPtr st : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {vd : VInductDecl}
    {Prest : SfIndEarlyStage2Snap → Mem 64 → Prop}
    (hSem : SfIndStage3LoopSem Γext Ψ ro den env lkenv rt pool envPtr opsPtr st
      lps np tys vd Prest) :
    LkIndLoopOkSpec
      (lkAddIndInitProjsEtaSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
          ty2 tyExpB))
      rt st
      (SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr st lps np tys vd)
      (SfIndEarlySt3 den env lkenv rt pool envPtr opsPtr st lps np tys vd) := by
  let S_isRec := Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro)
    "lean__add_inductive_fn__is_rec" ty2 tyExpB
  intro m Q ⟨s, hS2⟩ hSpec
  rcases hSpec with ⟨indD, indSz, nindP, projP, etaP, isImpred, rows, hlen, hfit, hCh⟩
  obtain ⟨oldPs, oldEs, hPsLen, hEsLen, hSplit0⟩ := hSem.pre_split s m hS2
  have hSzEq : indSz = s.indSz := by
    have h176 : st + 168#64 + 8#64 = st + 176#64 := by bv_omega
    cases rows with
    | nil =>
      rcases hCh with ⟨⟨Rk, hmK⟩, _⟩
      obtain ⟨Ri, hmI⟩ := SfIndEarlyStage2Inv.indVec_mem hS2
      dsimp only [lkIndObjVecMem] at hmI; rw [h176] at hmI
      exact sfLoopCell64_agree hmK (by fperm hmI)
    | cons r rs =>
      rcases hCh with ⟨⟨R0, hm0⟩, _⟩
      obtain ⟨Ri, hmI⟩ := SfIndEarlyStage2Inv.indVec_mem hS2
      dsimp only [lkIndObjVecMem] at hmI; rw [h176] at hmI
      exact sfLoopCell64_agree (by fperm hm0) (by fperm hmI)
  subst hSzEq
  have hWalk :
      ∀ (rowsRem : List (BitVec 64 × BitVec 64 × BitVec 8 × BitVec 8))
        (preP preE remP remE : List (BitVec 8)) (mx : Mem 64),
      preP.length = preE.length →
      remP.length = rowsRem.length →
      remE.length = rowsRem.length →
      preP.length + rowsRem.length = s.indSz.toNat →
      (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
        lkU8Cells s.projP 0 preP ⋆ lkU8Cells s.projP preP.length remP ⋆
        lkU8Cells s.etaP 0 preE ⋆ lkU8Cells s.etaP preP.length remE ⋆ Prest s) mx →
      (∀ (d : Nat) (vIt : VInductType) (bp be : BitVec 8),
        vd.types[d]? = some vIt → preP[d]? = some bp → preE[d]? = some be →
        lkProjsEtaStepOk bp be (BitVec.ofNat 64 vIt.ctors.length)
          (BitVec.ofNat 64 vIt.indices.length) s.isImpred vd.isRec = true) →
      (∀ (be : BitVec 8), preE[0]? = some be → be ≠ 0#8 →
        ∀ vIt c, vd.types = [vIt] → vIt.ctors = [c] →
          ∀ i, i < c.fields.length → (c.fieldSorts.getD i .zero).IsZero) →
      lkInitProjsEtaChain S_isRec rt st indD s.indSz nindP projP etaP isImpred
        preP.length rowsRem mx Q →
      lkInitProjsEtaChain S_isRec rt st indD s.indSz nindP projP etaP isImpred
        preP.length rowsRem mx
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
          (ok = true → SfIndEarlySt3 den env lkenv rt pool envPtr opsPtr st lps np tys vd m')) := by
    intro rowsRem; induction rowsRem with
    | nil =>
      intro preP preE remP remE mx hPE hRP hRE hTot hMem hRowsOk hEta0 ⟨hk, hq⟩
      refine ⟨hk, hq, fun _ => ?_⟩
      have hLenP : preP.length = s.indSz.toNat := by simpa using hTot
      have hLenE : preE.length = s.indSz.toNat := by omega
      have hS2' : SfIndEarlyStage2Inv den env lkenv rt pool envPtr opsPtr st lps np tys vd s mx :=
        hSem.prest_stage2 s mx ⟨_, by framecalc using hMem⟩
      refine ⟨{ toSfIndEarlyStage2Snap := s, projBytes := preP, etaBytes := preE },
        { toStage2 := hS2'
        , projBytes_len := hLenP
        , etaBytes_len := hLenE
        , proj_cells := fun d bp hget => by
            dsimp only
            have hP0 : (lkU8Cells s.projP 0 preP ⋆
                (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                  lkU8Cells s.projP preP.length remP ⋆ lkU8Cells s.etaP 0 preE ⋆
                  lkU8Cells s.etaP preP.length remE ⋆ Prest s)) mx := by fperm hMem
            simpa using lkU8Cells_get hP0 hget
        , eta_cells := fun d be hget => by
            dsimp only
            have hE0 : (lkU8Cells s.etaP 0 preE ⋆
                (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                  lkU8Cells s.projP 0 preP ⋆ lkU8Cells s.projP preP.length remP ⋆
                  lkU8Cells s.etaP preP.length remE ⋆ Prest s)) mx := by fperm hMem
            simpa using lkU8Cells_get hE0 hget
        , projsEta_rows_ok := hRowsOk
        , eta_fields_prop := hEta0 }⟩
    | cons row rest ih =>
      rcases row with ⟨it, nind, oldP, oldE⟩
      intro preP preE remP remE mx hPE hRP hRE hTot hMem hRowsOk hEta0 ⟨⟨R0, hm0⟩, hHasP⟩
      cases remP with
      | nil => simp at hRP
      | cons rp0 rpt =>
        cases remE with
        | nil => simp at hRE
        | cons re0 ret =>
          have hS2x : SfIndEarlyStage2Inv den env lkenv rt pool envPtr opsPtr st
              lps np tys vd s mx := hSem.prest_stage2 s mx ⟨_, by framecalc using hMem⟩
          have hIndDEq : indD = s.indData := by
            obtain ⟨Ri, hmI⟩ := SfIndEarlyStage2Inv.indVec_mem hS2x
            exact sfLoopCell64_agree (by fperm hm0)
              (by dsimp only [lkIndObjVecMem] at hmI; fperm hmI)
          have hdLt : preP.length < vd.types.length := by
            have := SfIndEarlyStage2Inv.indSz_eq hS2x; simp at hTot; omega
          obtain ⟨vIt, hvIt⟩ : ∃ vIt, vd.types[preP.length]? = some vIt :=
            ⟨vd.types[preP.length]'hdLt, List.getElem?_eq_getElem hdLt⟩
          refine ⟨⟨R0, hm0⟩, ?_⟩
          rcases hHasP with ⟨hp8, Rhp, hmHp, h1⟩
          refine ⟨hp8, Rhp, hmHp, ?_⟩
          dsimp only at h1 ⊢
          let idx := preP.length
          let idxBv := BitVec.ofNat 64 idx
          change (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
            lkU8Cells s.projP 0 preP ⋆ lkU8Cells s.projP idx (rp0 :: rpt) ⋆
            lkU8Cells s.etaP 0 preE ⋆ lkU8Cells s.etaP idx (re0 :: ret) ⋆ Prest s) mx at hMem
          by_cases hhp : hp8.setWidth 32 = 0#32
          · rw [ite_eq_left hhp] at h1 ⊢
            rcases h1 with ⟨he8, Rhe, hmHe, h2⟩
            refine ⟨he8, Rhe, hmHe, ?_⟩
            dsimp only at h2 ⊢
            by_cases hhe : he8.setWidth 32 ≠ 0#32
            · rw [ite_eq_left hhe] at h2 ⊢; exact ⟨h2, fun hf => by cases hf⟩
            · rw [ite_eq_right hhe] at h2 ⊢
              rcases h2 with ⟨Rw, hmW, hk⟩
              have hPframe : (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                  cell (t := i8) (s.projP + idxBv) rp0 ⋆ cell (t := i8) (s.etaP + idxBv) re0 ⋆
                  (lkU8Cells s.projP 0 preP ⋆ lkU8Cells s.projP (idx + 1) rpt ⋆
                    lkU8Cells s.etaP 0 preE ⋆ lkU8Cells s.etaP (idx + 1) ret ⋆ Prest s)) mx := by
                dsimp only [lkU8Cells] at hMem; fperm hMem
              have hProjEq : s.projP = projP :=
                sfLoopCell64_agree (by fperm hPframe) (by fperm hmW)
              have hEtaEq : s.etaP = etaP :=
                sfLoopCell64_agree (by fperm hPframe) (by fperm hmW)
              subst hProjEq; subst hEtaEq
              obtain ⟨_, _, hRpEq, hReEq, R', hmR', hUpd⟩ :=
                sfStage3_write2_frame (b1New := 0#8) (b2New := 0#8) hPframe hmW
              subst hRpEq; subst hReEq
              refine ⟨R', hmR', fun m3 hm3 => ?_⟩
              obtain ⟨hm3W, hm3P⟩ := hUpd m3 hm3
              have hMem3 : (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                  lkU8Cells s.projP 0 (preP ++ [0#8]) ⋆
                  lkU8Cells s.projP (preP ++ [0#8]).length rpt ⋆
                  lkU8Cells s.etaP 0 (preE ++ [0#8]) ⋆
                  lkU8Cells s.etaP (preP ++ [0#8]).length ret ⋆ Prest s) m3 := by
                have hSnapP : (lkU8Cells s.projP 0 preP ⋆
                    cell (t := i8) (s.projP + BitVec.ofNat 64 (0 + preP.length)) 0#8) =
                    (lkU8Cells s.projP 0 preP ⋆ cell (t := i8) (s.projP + idxBv) 0#8) := by
                  simp [idx, idxBv]
                have hSnapE : (lkU8Cells s.etaP 0 preE ⋆
                    cell (t := i8) (s.etaP + BitVec.ofNat 64 (0 + preE.length)) 0#8) =
                    (lkU8Cells s.etaP 0 preE ⋆ cell (t := i8) (s.etaP + idxBv) 0#8) := by
                  simp [← hPE, idx, idxBv]
                have hG : ((lkU8Cells s.projP 0 preP ⋆ cell (t := i8) (s.projP + idxBv) 0#8) ⋆
                    ((lkU8Cells s.etaP 0 preE ⋆ cell (t := i8) (s.etaP + idxBv) 0#8) ⋆
                    (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                      lkU8Cells s.projP (idx + 1) rpt ⋆ lkU8Cells s.etaP (idx + 1) ret ⋆
                      Prest s))) m3 := by fperm hm3P
                have hG1 := sep_mono (fun _ ha =>
                  lkU8Cells_snoc (base := s.projP) (idx := 0) (pre := preP) (b := 0#8)
                    (by rw [hSnapP]; exact ha)) hG
                have hG1a : ((lkU8Cells s.etaP 0 preE ⋆ cell (t := i8) (s.etaP + idxBv) 0#8) ⋆
                    (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                      lkU8Cells s.projP 0 (preP ++ [0#8]) ⋆ lkU8Cells s.projP (idx + 1) rpt ⋆
                      lkU8Cells s.etaP (idx + 1) ret ⋆ Prest s)) m3 := by fperm hG1
                have hG1' := sep_mono (fun _ ha =>
                  lkU8Cells_snoc (base := s.etaP) (idx := 0) (pre := preE) (b := 0#8)
                    (by rw [hSnapE]; exact ha)) hG1a
                have hG2 : (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                    lkU8Cells s.projP 0 (preP ++ [0#8]) ⋆ lkU8Cells s.projP (idx + 1) rpt ⋆
                    lkU8Cells s.etaP 0 (preE ++ [0#8]) ⋆ lkU8Cells s.etaP (idx + 1) ret ⋆
                    Prest s) m3 := by fperm hG1'
                simpa [List.length_append, idx] using hG2
              have hRows3 := projsEta_rows_snoc_s3 (bpNew := 0#8) (beNew := 0#8) hPE hvIt hRowsOk
                (by unfold lkProjsEtaStepOk; rw [ite_eq_left rfl]; decide)
              have hEta3 : ∀ (be : BitVec 8), (preE ++ [0#8])[0]? = some be → be ≠ 0#8 →
                  ∀ vIt' c, vd.types = [vIt'] → vIt'.ctors = [c] →
                    ∀ i, i < c.fields.length → (c.fieldSorts.getD i .zero).IsZero := by
                intro be hbe hne
                cases preE with
                | nil => simp at hbe; exact False.elim (hne hbe.symm)
                | cons e0 es => exact hEta0 be (by simpa using hbe) hne
              simpa [List.length_append, idx] using
                ih (preP ++ [0#8]) (preE ++ [0#8]) rpt ret m3 (by simp [hPE])
                  (by simp at hRP; omega) (by simp at hRE; omega) (by simp at hTot ⊢; omega)
                  hMem3 hRows3 hEta3 (by simpa [List.length_append, idx] using hk m3 hm3W)
          · rw [ite_eq_right hhp] at h1 ⊢
            have hHpNe : hp8 ≠ 0#8 := fun h0 => hhp ((bv8_sw32_eq_zero_iff_s3 hp8).mpr h0)
            rcases h1 with ⟨cs, Rcs, hmCs, α, Elem, xs, hxl, hlm, h2⟩
            refine ⟨cs, Rcs, hmCs, α, Elem, xs, hxl, hlm, ?_⟩
            dsimp only at h2 ⊢
            by_cases hnc : BitVec.ofNat 64 xs.length ≠ 1#64
            · rw [ite_eq_left hnc] at h2 ⊢; exact ⟨h2, fun hf => by cases hf⟩
            · rw [ite_eq_right hnc] at h2 ⊢
              have hNct1 : BitVec.ofNat 64 xs.length = 1#64 := Decidable.of_not_not hnc
              have hCtors1 : BitVec.ofNat 64 vIt.ctors.length = 1#64 := by
                have hEqCt := hSem.ctors_len_eq s idx it cs (BitVec.ofNat 64 xs.length) vIt mx
                  hS2x hvIt ⟨_, by rw [← hIndDEq]; fperm hm0⟩ ⟨Rcs, hmCs⟩
                  ⟨α, Elem, xs, hxl, hlm, rfl⟩
                rw [← hEqCt]; exact hNct1
              rcases h2 with ⟨Rn, hmN, h3⟩
              refine ⟨Rn, hmN, ?_⟩
              by_cases hni : nind ≠ 0#64
              · rw [ite_eq_left hni] at h3 ⊢; exact ⟨h3, fun hf => by cases hf⟩
              · rw [ite_eq_right hni] at h3 ⊢
                have hNind0 : nind = 0#64 := Decidable.of_not_not hni
                have hNindPEq : nindP = s.nindP := by
                  obtain ⟨Ra, hmA⟩ := SfIndEarlyStage2Inv.arrays_mem hS2x
                  exact sfLoopCell64_agree (by fperm hmN) (by fperm hmA)
                have hVItInd0 : BitVec.ofNat 64 vIt.indices.length = 0#64 := by
                  obtain ⟨Rni, hmNi⟩ := SfIndEarlyStage2Inv.nind_exact hS2x idx vIt hvIt
                  have hEqNi := sfLoopCell64_agree hmNi (by rw [← hNindPEq]; fperm hmN)
                  rw [hEqNi]; exact hNind0
                by_cases himp : isImpred ≠ 0#32
                · rw [ite_eq_left himp] at h3 ⊢; exact ⟨h3, fun hf => by cases hf⟩
                · rw [ite_eq_right himp] at h3 ⊢
                  have hImp0 : isImpred = 0#32 := Decidable.of_not_not himp
                  have hSImp0 : s.isImpred = 0#32 := by
                    obtain ⟨Rsf, hmSf⟩ := SfIndEarlyStage2Inv.sort_flags_mem hS2x
                    have hEqI := sfLoopCell32_agree
                      (by fperm hmSf : (cell (t := i32) (st + 264#64) s.isImpred ⋆
                        (cell64 (st + 112#64) s.resLvl ⋆ cell (t := i32) (st + 120#64) s.isNotZ ⋆
                          cell (t := i32) (st + 268#64) s.hasLE ⋆ Rsf)) mx)
                      (by fperm hmN : (cell (t := i32) (st + 264#64) isImpred ⋆
                        (cell64 (st + 144#64) nindP ⋆
                          cell64 (nindP + BitVec.ofNat 64 (idx * 8)) nind ⋆ Rn)) mx)
                    rw [hEqI]; exact hImp0
                  rcases h3 with ⟨Rp, hmP, hkP⟩
                  have hPframe1 : (cell64 (st + 272#64) s.projP ⋆
                      cell (t := i8) (s.projP + idxBv) rp0 ⋆
                      (cell64 (st + 280#64) s.etaP ⋆ lkU8Cells s.projP 0 preP ⋆
                        lkU8Cells s.projP (idx + 1) rpt ⋆ lkU8Cells s.etaP 0 preE ⋆
                        cell (t := i8) (s.etaP + idxBv) re0 ⋆
                        lkU8Cells s.etaP (idx + 1) ret ⋆ Prest s)) mx := by
                    dsimp only [lkU8Cells] at hMem; fperm hMem
                  have hProjEq : s.projP = projP :=
                    sfLoopCell64_agree (by fperm hPframe1) (by fperm hmP)
                  subst hProjEq
                  obtain ⟨_, hRpEq, Rp', hmRp', hUpdP⟩ :=
                    sfStage3_write1_frame (bNew := 1#8) hPframe1 hmP
                  subst hRpEq
                  refine ⟨Rp', hmRp', fun m3 hm3 => ?_⟩
                  obtain ⟨hm3P, hm3F⟩ := hUpdP m3 hm3
                  have hMem3P : (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                      lkU8Cells s.projP 0 (preP ++ [1#8]) ⋆
                      lkU8Cells s.projP (idx + 1) rpt ⋆
                      lkU8Cells s.etaP 0 preE ⋆ cell (t := i8) (s.etaP + idxBv) re0 ⋆
                      lkU8Cells s.etaP (idx + 1) ret ⋆ Prest s) m3 := by
                    have hSnapP : (lkU8Cells s.projP 0 preP ⋆
                        cell (t := i8) (s.projP + BitVec.ofNat 64 (0 + preP.length)) 1#8) =
                        (lkU8Cells s.projP 0 preP ⋆ cell (t := i8) (s.projP + idxBv) 1#8) := by
                      simp [idx, idxBv]
                    have hG : ((lkU8Cells s.projP 0 preP ⋆ cell (t := i8) (s.projP + idxBv) 1#8) ⋆
                        (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                          lkU8Cells s.projP (idx + 1) rpt ⋆ lkU8Cells s.etaP 0 preE ⋆
                          cell (t := i8) (s.etaP + idxBv) re0 ⋆
                          lkU8Cells s.etaP (idx + 1) ret ⋆ Prest s)) m3 := by fperm hm3F
                    have hG1 := sep_mono (fun _ ha =>
                      lkU8Cells_snoc (base := s.projP) (idx := 0) (pre := preP) (b := 1#8)
                        (by rw [hSnapP]; exact ha)) hG
                    fperm hG1
                  rcases hkP m3 hm3P with ⟨he8, Rhe, hmHe, h4⟩
                  refine ⟨he8, Rhe, hmHe, ?_⟩
                  dsimp only at h4 ⊢
                  let Pmid : Mem 64 → Prop := fun my =>
                    (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                      lkU8Cells s.projP 0 (preP ++ [1#8]) ⋆ lkU8Cells s.projP (idx + 1) rpt ⋆
                      lkU8Cells s.etaP 0 preE ⋆ cell (t := i8) (s.etaP + idxBv) re0 ⋆
                      lkU8Cells s.etaP (idx + 1) ret ⋆ Prest s) my
                  by_cases hhe : he8.setWidth 32 ≠ 0#32
                  · rw [ite_eq_left hhe] at h4 ⊢
                    have hHeNe : he8 ≠ 0#8 := fun h0 => hhe ((bv8_sw32_eq_zero_iff_s3 he8).mpr h0)
                    have hS2m3 : SfIndEarlyStage2Inv den env lkenv rt pool envPtr opsPtr st
                        lps np tys vd s m3 := hSem.prest_stage2 s m3 ⟨_, by framecalc using hMem3P⟩
                    have hIsRec := hSem.isRec_sem s Pmid hMem3P hS2m3 h4
                    refine cSpec_mono_s3 _ _ _ _ _ (fun _ _ _ _ => False) hIsRec
                      (fun ⟨ok, isRec, err, ⟨⟩⟩ m5 ⟨h5, hPostR⟩ => ?_)
                    dsimp only at h5 ⊢
                    cases ok
                    · simp only [↓reduceIte] at h5 ⊢; exact ⟨h5, fun hf => by cases hf⟩
                    · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
                      cases isRec
                      · simp only [Bool.false_eq_true, ↓reduceIte] at h5 ⊢
                        obtain ⟨hMem5, hVdNR⟩ := hPostR rfl rfl
                        rcases h5 with ⟨Re, hmE, hkE⟩
                        have hEframe : (cell64 (st + 280#64) s.etaP ⋆
                            cell (t := i8) (s.etaP + idxBv) re0 ⋆
                            (cell64 (st + 272#64) s.projP ⋆
                              lkU8Cells s.projP 0 (preP ++ [1#8]) ⋆
                              lkU8Cells s.projP (idx + 1) rpt ⋆
                              lkU8Cells s.etaP 0 preE ⋆
                              lkU8Cells s.etaP (idx + 1) ret ⋆ Prest s)) m5 := by
                          dsimp only [Pmid] at hMem5; fperm hMem5
                        have hEtaEq : s.etaP = etaP :=
                          sfLoopCell64_agree (by fperm hEframe) (by fperm hmE)
                        subst hEtaEq
                        obtain ⟨_, hReEq, Re', hmRe', hUpdE⟩ :=
                          sfStage3_write1_frame (bNew := 1#8) hEframe hmE
                        subst hReEq
                        refine ⟨Re', hmRe', fun m6 hm6 => ?_⟩
                        obtain ⟨hm6E, hm6F⟩ := hUpdE m6 hm6
                        have hMem6 : (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                            lkU8Cells s.projP 0 (preP ++ [1#8]) ⋆
                            lkU8Cells s.projP (preP ++ [1#8]).length rpt ⋆
                            lkU8Cells s.etaP 0 (preE ++ [1#8]) ⋆
                            lkU8Cells s.etaP (preP ++ [1#8]).length ret ⋆ Prest s) m6 := by
                          have hSnapE : (lkU8Cells s.etaP 0 preE ⋆
                              cell (t := i8) (s.etaP + BitVec.ofNat 64 (0 + preE.length)) 1#8) =
                              (lkU8Cells s.etaP 0 preE ⋆ cell (t := i8) (s.etaP + idxBv) 1#8) := by
                            simp [← hPE, idx, idxBv]
                          have hG : ((lkU8Cells s.etaP 0 preE ⋆
                              cell (t := i8) (s.etaP + idxBv) 1#8) ⋆
                              (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                                lkU8Cells s.projP 0 (preP ++ [1#8]) ⋆
                                lkU8Cells s.projP (idx + 1) rpt ⋆
                                lkU8Cells s.etaP (idx + 1) ret ⋆ Prest s)) m6 := by fperm hm6F
                          have hG1 := sep_mono (fun _ ha =>
                            lkU8Cells_snoc (base := s.etaP) (idx := 0) (pre := preE) (b := 1#8)
                              (by rw [hSnapE]; exact ha)) hG
                          have hG2 : (cell64 (st + 272#64) s.projP ⋆
                              cell64 (st + 280#64) s.etaP ⋆
                              lkU8Cells s.projP 0 (preP ++ [1#8]) ⋆
                              lkU8Cells s.projP (idx + 1) rpt ⋆
                              lkU8Cells s.etaP 0 (preE ++ [1#8]) ⋆
                              lkU8Cells s.etaP (idx + 1) ret ⋆
                              Prest s) m6 := by fperm hG1
                          simpa [List.length_append, idx] using hG2
                        have hRows6 := projsEta_rows_snoc_s3 (bpNew := 1#8) (beNew := 1#8)
                          hPE hvIt hRowsOk (by
                            rw [hCtors1, hVItInd0, hSImp0, hVdNR]
                            unfold lkProjsEtaStepOk; decide)
                        have hEta6 : ∀ (be : BitVec 8), (preE ++ [1#8])[0]? = some be → be ≠ 0#8 →
                            ∀ vIt' c, vd.types = [vIt'] → vIt'.ctors = [c] →
                              ∀ i, i < c.fields.length → (c.fieldSorts.getD i .zero).IsZero := by
                          intro be hbe hne
                          cases preE with
                          | nil =>
                            have hIdx0 : preP.length = 0 := by omega
                            have hm0' : ∃ R, (cell64 (s.indData + 0#64) it ⋆ R) mx := by
                              have h00 : BitVec.ofNat 64 (preP.length * 8) = 0#64 := by
                                simp [hIdx0]
                              exact ⟨_, by rw [← hIndDEq, ← h00]; fperm hm0⟩
                            exact hSem.eta0_fields s it hp8 he8 mx m3 hS2x hS2m3
                              hm0' ⟨Rhp, hmHp⟩ hHpNe ⟨Rhe, hmHe⟩ hHeNe hVdNR
                          | cons e0 es => exact hEta0 be (by simpa using hbe) hne
                        simpa [List.length_append, idx] using
                          ih (preP ++ [1#8]) (preE ++ [1#8]) rpt ret m6 (by simp [hPE])
                            (by simp at hRP; omega) (by simp at hRE; omega)
                            (by simp at hTot ⊢; omega) hMem6 hRows6 hEta6
                            (by simpa [List.length_append, idx] using hkE m6 hm6E)
                      · simp only [↓reduceIte] at h5 ⊢; exact ⟨h5, fun hf => by cases hf⟩
                  · rw [ite_eq_right hhe] at h4 ⊢
                    rcases h4 with ⟨Re, hmE, hkE⟩
                    have hEframe : (cell64 (st + 280#64) s.etaP ⋆
                        cell (t := i8) (s.etaP + idxBv) re0 ⋆
                        (cell64 (st + 272#64) s.projP ⋆
                          lkU8Cells s.projP 0 (preP ++ [1#8]) ⋆
                          lkU8Cells s.projP (idx + 1) rpt ⋆
                          lkU8Cells s.etaP 0 preE ⋆
                          lkU8Cells s.etaP (idx + 1) ret ⋆ Prest s)) m3 := by
                      framecalc using hMem3P
                    have hEtaEq : s.etaP = etaP :=
                      sfLoopCell64_agree (by fperm hEframe) (by fperm hmE)
                    subst hEtaEq
                    obtain ⟨_, hReEq, Re', hmRe', hUpdE⟩ :=
                      sfStage3_write1_frame (bNew := 0#8) hEframe hmE
                    subst hReEq
                    refine ⟨Re', hmRe', fun m5 hm5 => ?_⟩
                    obtain ⟨hm5E, hm5F⟩ := hUpdE m5 hm5
                    have hMem5 : (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                        lkU8Cells s.projP 0 (preP ++ [1#8]) ⋆
                        lkU8Cells s.projP (preP ++ [1#8]).length rpt ⋆
                        lkU8Cells s.etaP 0 (preE ++ [0#8]) ⋆
                        lkU8Cells s.etaP (preP ++ [1#8]).length ret ⋆ Prest s) m5 := by
                      have hSnapE : (lkU8Cells s.etaP 0 preE ⋆
                          cell (t := i8) (s.etaP + BitVec.ofNat 64 (0 + preE.length)) 0#8) =
                          (lkU8Cells s.etaP 0 preE ⋆ cell (t := i8) (s.etaP + idxBv) 0#8) := by
                        simp [← hPE, idx, idxBv]
                      have hG : ((lkU8Cells s.etaP 0 preE ⋆
                          cell (t := i8) (s.etaP + idxBv) 0#8) ⋆
                          (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                            lkU8Cells s.projP 0 (preP ++ [1#8]) ⋆
                            lkU8Cells s.projP (idx + 1) rpt ⋆
                            lkU8Cells s.etaP (idx + 1) ret ⋆ Prest s)) m5 := by fperm hm5F
                      have hG1 := sep_mono (fun _ ha =>
                        lkU8Cells_snoc (base := s.etaP) (idx := 0) (pre := preE) (b := 0#8)
                          (by rw [hSnapE]; exact ha)) hG
                      have hG2 : (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
                          lkU8Cells s.projP 0 (preP ++ [1#8]) ⋆ lkU8Cells s.projP (idx + 1) rpt ⋆
                          lkU8Cells s.etaP 0 (preE ++ [0#8]) ⋆ lkU8Cells s.etaP (idx + 1) ret ⋆
                          Prest s) m5 := by fperm hG1
                      simpa [List.length_append, idx] using hG2
                    have hRows5 := projsEta_rows_snoc_s3 (bpNew := 1#8) (beNew := 0#8)
                      hPE hvIt hRowsOk (by
                        rw [hCtors1, hVItInd0, hSImp0]
                        unfold lkProjsEtaStepOk; cases vd.isRec <;> decide)
                    have hEta5 : ∀ (be : BitVec 8), (preE ++ [0#8])[0]? = some be → be ≠ 0#8 →
                        ∀ vIt' c, vd.types = [vIt'] → vIt'.ctors = [c] →
                          ∀ i, i < c.fields.length → (c.fieldSorts.getD i .zero).IsZero := by
                      intro be hbe hne
                      cases preE with
                      | nil => simp at hbe; exact False.elim (hne hbe.symm)
                      | cons e0 es => exact hEta0 be (by simpa using hbe) hne
                    simpa [List.length_append, idx] using
                      ih (preP ++ [1#8]) (preE ++ [0#8]) rpt ret m5 (by simp [hPE])
                        (by simp at hRP; omega) (by simp at hRE; omega)
                        (by simp at hTot ⊢; omega) hMem5 hRows5 hEta5
                        (by simpa [List.length_append, idx] using hkE m5 hm5E)
  refine ⟨indD, s.indSz, nindP, projP, etaP, isImpred, rows, hlen, hfit, ?_⟩
  have hMem0 : (cell64 (st + 272#64) s.projP ⋆ cell64 (st + 280#64) s.etaP ⋆
      lkU8Cells s.projP 0 [] ⋆ lkU8Cells s.projP 0 oldPs ⋆
      lkU8Cells s.etaP 0 [] ⋆ lkU8Cells s.etaP 0 oldEs ⋆ Prest s) m := by
    dsimp only [lkU8Cells]; fperm hSplit0
  exact hWalk rows [] [] oldPs oldEs m rfl (by omega) (by omega) (by simp; omega) hMem0
    (fun _ _ _ _ _ hbp _ => by simp at hbp)
    (fun _ hbe _ => by simp at hbe) hCh

/-- **Stage-3 Full Compiled Semantic Discharger (`sfIndStage3_initProjsEta_sem_compiled`)**:
composes `sfIndStage3_initProjsEta_ok_sem` with `MR 108`'s `sfIndStage3_initProjsEta_compiled` to
discharge `LkIndLoopStageSpec` on `lkAddIndInitProjsEtaSpec (cSpec (lkIndPreK 35) "is_rec")`! -/
theorem sfIndStage3_initProjsEta_sem_compiled {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : LkHeapDen} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr opsPtr st : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {vd : VInductDecl}
    {Prest : SfIndEarlyStage2Snap → Mem 64 → Prop}
    (hSem : SfIndStage3LoopSem Γext Ψ ro den env lkenv rt pool envPtr opsPtr st
      lps np tys vd Prest) :
    LkIndLoopStageSpec
      (lkAddIndInitProjsEtaSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro) "lean__add_inductive_fn__is_rec"
          ty2 tyExpB))
      rt st
      (SfIndEarlySt2 den env lkenv rt pool envPtr opsPtr st lps np tys vd)
      (SfIndEarlySt3 den env lkenv rt pool envPtr opsPtr st lps np tys vd) :=
  sfIndStage3_initProjsEta_compiled (sfIndStage3_initProjsEta_ok_sem hSem)

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 lkU8Cells
#assert_std3 lkU8Cells_get
#assert_std3 lkU8Cells_snoc
#assert_std3 sfStage3_write1_frame
#assert_std3 sfStage3_write2_frame
#assert_std3 sfIndStage3_isRec_frame
#assert_std3 SfIndStage3LoopSem
#assert_std3 sfIndStage3_initProjsEta_ok_sem
#assert_std3 sfIndStage3_initProjsEta_sem_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarlyStage3
