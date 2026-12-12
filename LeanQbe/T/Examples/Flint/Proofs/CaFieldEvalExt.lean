/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldEval
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldEvalExtBody
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Soundness Proofs for Calcium Full Evaluation (`Flint/Proofs/CaFieldEvalExt.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/CaField.lean` (`flintCaField_fns` Fns 27 & 29, re-exporting Fn 26 from
`CaFieldEvalExtBody.lean`):
* `ca_eval_mpoly_from_cached` (via `public import CaFieldEvalExtBody`)
* `ca_eval_ca_from_cached` (`ca_t` evaluation at cached extension balls)
* `ca_eval_acb` (top-level certified `acb_t` evaluation of `ca_t`).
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
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 27. `ca_eval_ca_from_cached_wp` (Fn 27) -/

private theorem cComplexDiv_eq_caComplexDiv (a b : CComplex) :
    cComplexDiv a b = caComplexDiv a b := by
  unfold cComplexDiv caComplexDiv cComplexInv caComplexInv
  simp only [CReal.div_eq_mul_inv]

private theorem evalQPolyC_qPolyNormalise (p : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyNormalise p) z = evalQPolyC p z := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [qPolyNormalise]
    cases h : qPolyNormalise cs with
    | nil =>
      rw [h] at ih
      simp only [evalQPolyC] at ih ⊢
      by_cases hc : c = 0
      · subst hc
        simp only [↓reduceIte, evalQPolyC, CReal.ofRat_zero, ← ih,
          show (0, 0) = CComplex.zero from rfl, CComplex.cMul_zero, CComplex.cAdd_zero]
      · simp only [hc, ↓reduceIte, evalQPolyC, ← ih]
    | cons d ds =>
      rw [h] at ih
      simp only [evalQPolyC] at ih ⊢
      rw [ih]

private theorem evalZPolyC_div_eq_evalQPolyC (cs : FmpzPoly) (den : Nat) (hden : 0 < den)
    (z : CComplex) :
    cComplexDiv (evalZPolyC cs z) (CReal.ofRat (den : Rat), 0) =
      evalQPolyC (qPolyOfZPoly cs den) z := by
  have hdNeQ : ((den : Int) : Rat) ≠ 0 := by
    intro h; have : (den : Int) = 0 := by exact_mod_cast h
    omega
  have hdNe : (CReal.ofRat (den : Rat), (0 : CReal)) ≠ (0, 0) := by
    intro h
    have h1 := congrArg Prod.fst h
    dsimp only at h1
    rw [← CReal.ofRat_zero] at h1
    have h2 := CReal.ofRat_inj.mp h1
    exact hdNeQ (by simpa using h2)
  unfold qPolyOfZPoly
  rw [evalQPolyC_qPolyNormalise, cComplexDiv_eq_caComplexDiv, cComplex_cDiv_eq_iff hdNe]
  induction cs with
  | nil =>
    simp only [List.map_nil, evalZPolyC, evalQPolyC]
    exact (zero_cMul_pair _).symm
  | cons c rest ih =>
    simp only [List.map_cons, evalZPolyC, evalQPolyC]
    change (CReal.ofRat (c : Rat), 0) + z * evalZPolyC rest z =
      ((CReal.ofRat ((c : Rat) / (den : Rat)), 0) +
        z * evalQPolyC (rest.map fun x : Int => (x : Rat) / (den : Rat)) z) *
        (CReal.ofRat (den : Rat), 0)
    have hmul : (CReal.ofRat ((c : Rat) / (den : Rat)), (0 : CReal)) *
        (CReal.ofRat (den : Rat), 0) = (CReal.ofRat (c : Rat), 0) := by
      apply CComplex.ext <;> dsimp only
      · change CReal.ofRat ((c : Rat) / (den : Rat)) * CReal.ofRat (den : Rat) - 0 * 0 =
          CReal.ofRat (c : Rat)
        rw [← CReal.ofRat_mul]
        have hq : (c : Rat) / (den : Rat) * (den : Rat) = (c : Rat) := by
          have : (den : Rat) ≠ 0 := by simpa using hdNeQ
          grind
        rw [hq]; grind
      · change CReal.ofRat ((c : Rat) / (den : Rat)) * 0 + 0 * CReal.ofRat (den : Rat) = 0
        grind
    have hih : evalZPolyC rest z =
        evalQPolyC (rest.map fun x : Int => (x : Rat) / (den : Rat)) z *
          (CReal.ofRat (den : Rat), 0) :=
      ih
    rw [hih]; grind

private theorem caCtxFullAt_split_subPtrs {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (CaCtxSubPtrs L ctxPtr st ar ⋆ F st ⋆ R) m ∧
      (∀ (st1 st2 : PoolState) (m0 : Mem 64), st1.Extends st2 → F st1 m0 → F st2 m0) ∧
      (∀ (st' : PoolState) (i : Nat) (hi : i < cs.exts.length) (G : Mem 64 → Prop) (m0 : Mem 64),
        (F st' ⋆ G) m0 →
        AcbReads st' m0 (L.extsPtr + BitVec.ofNat 64 (224 * i) + 136#64) (cs.exts[i]'hi).enc) ∧
      (∀ (st' : PoolState) (xPtr : BitVec 64) (x : CaElemRef) (G R0 : Mem 64 → Prop) (m0 : Mem 64),
        (F st' ⋆ G ⋆ CaReadPre L st' cs xPtr x R0) m0 → CaReads st' m0 xPtr x) ∧
      ∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (CaCtxSubPtrs L ctxPtr st' ar ⋆ F st' ⋆ R') m' →
        (CaCtxFullAt L ctxPtr st' ar cs ⋆ R') m' := by
  obtain ⟨hwf, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨h1, h2, h3, hQ⟩ := caQqbarCtxPtrs_unpack
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆ _)
        m)
  let F : PoolState → Mem 64 → Prop := fun s =>
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
    cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
    cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt s L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆
    CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · have hsp : ((cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
        cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st ⋆ region L.scrPtr L.scrCap) ⋆
        (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
         cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
         FlintArenaAt L.arenaPtr ar ⋆ F st ⋆ R)) m := by
      dsimp only [F]; framecalc using hQ
    obtain ⟨mA, mB, rfl, hd, hA, hB⟩ := sep_iff.mp hsp
    have hArb : CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st mA := ⟨h1, h2, h3, hA⟩
    have hAll := sep_iff.mpr ⟨mA, mB, rfl, hd, hArb, hB⟩
    unfold CaCtxSubPtrs; framecalc using hAll
  · intro st1 st2 m0 hExt hF
    dsimp only [F] at hF ⊢
    have a1 := sep_mono (P := CaExtArrayAt st1 L.extsPtr cs.exts)
      (P' := CaExtArrayAt st2 L.extsPtr cs.exts) (fun _ h => CaExtArrayAt.mono hExt h)
      (by framecalc using hF : (CaExtArrayAt st1 L.extsPtr cs.exts ⋆ _) m0)
    have a2 := sep_mono (P := CaFieldArrayAt st1 L.fieldsPtr cs.fields)
      (P' := CaFieldArrayAt st2 L.fieldsPtr cs.fields) (fun _ h => CaFieldArrayAt.mono hExt h)
      (by framecalc using a1 : (CaFieldArrayAt st1 L.fieldsPtr cs.fields ⋆ _) m0)
    have a3 := sep_mono (P := CaArgArrayAt st1 L.argsPtr cs.args cs.argSnap 0)
      (P' := CaArgArrayAt st2 L.argsPtr cs.args cs.argSnap 0)
      (fun _ h => CaArgArrayAt.mono hExt h)
      (by framecalc using a2 : (CaArgArrayAt st1 L.argsPtr cs.args cs.argSnap 0 ⋆ _) m0)
    framecalc using a3
  · intro st' i hi G m0 hFG
    dsimp only [F] at hFG
    exact caExtArrayAt_getElem_encReads (by framecalc using hFG) i hi
  · intro st' xPtr x G R0 m0 hFG
    dsimp only [F] at hFG
    exact caArgArrayAt_readable_to_reads (by framecalc using hFG)
  · intro st' R' m' hm'
    have hsp : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆
        (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
         cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
         FlintArenaAt L.arenaPtr ar ⋆ F st' ⋆ R')) m' := by
      unfold CaCtxSubPtrs at hm'; framecalc using hm'
    obtain ⟨mA, mB, rfl, hd, ⟨_, _, _, hA⟩, hB⟩ := sep_iff.mp hsp
    have h0 : ((cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
        cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st' ⋆ region L.scrPtr L.scrCap) ⋆
        (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
         cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
         FlintArenaAt L.arenaPtr ar ⋆ F st' ⋆ R')) (mA.union mB) :=
      sep_iff.mpr ⟨mA, mB, rfl, hd, hA, hB⟩
    dsimp only [F] at h0
    have hq := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap)
      (st := st') (ar := ar) (m := mA.union mB) h1 h2 h3 (by framecalc using h0)
    exact caCtxFullAt_pack hwf (by framecalc using hq)

private theorem cells3_to_region24 {p w0 w1 w2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ F) m) :
    (region p 24 ⋆ F) m := by
  have harr : (array64 p [w0, w1, w2] ⋆ F) m := by
    dsimp only [array64, array]; framecalc using hm
  exact sep_mono (P := array64 p [w0, w1, w2]) (P' := region p 24)
    (fun _ h => array64_to_region (by simp) h) harr

private theorem release_184 {L : CaCtxLayout} {ctx : BitVec 64} {st' : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {zp num den : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hCap : 184 ≤ ar.cap - ar.top)
    (hZp : zp = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hNum : num = zp + 24#64) (hDen : den = num + 80#64)
    (hm : (CaCtxFullAt L ctx st' (ar.clearRetired.bump 184) cs ⋆
           region zp 24 ⋆ AcbSlot num ⋆ AcbSlot den ⋆ MemDom ar.retired ⋆ F) m) :
    storeOk m i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctx st' ar cs ⋆ F)
      (storeMem m i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have a1 := sep_mono (P := AcbSlot num) (P' := region num 80) (fun _ h => acbSlot_to_region80C h)
    (by framecalc using hm : (AcbSlot num ⋆ _) m)
  have a2 := sep_mono (P := AcbSlot den) (P' := region den 80) (fun _ h => acbSlot_to_region80C h)
    (by framecalc using a1 : (AcbSlot den ⋆ _) m)
  rw [hDen, hNum] at a2
  have m1 := sep_mono (P := region zp 24 ⋆ region (zp + 24#64) 80) (P' := region zp 104)
    (fun _ h => region_merge (a := zp) (n1 := 24) (n2 := 80) (by omega) h)
    (by framecalc using a2 : ((region zp 24 ⋆ region (zp + 24#64) 80) ⋆ _) m)
  have m2 := sep_mono (P := region zp 104 ⋆ region (zp + 104#64) 80) (P' := region zp 184)
    (fun _ h => region_merge (a := zp) (n1 := 104) (n2 := 80) (by omega) h)
    (by rw [show zp + 24#64 + 80#64 = zp + 104#64 by rw [BitVec.add_assoc]; rfl] at m1
        framecalc using m1 : ((region zp 104 ⋆ region (zp + 104#64) 80) ⋆ _) m)
  exact caCtxFullAt_release_region har hCap rfl (by rw [← hZp]; framecalc using m2)

private theorem release_160 {L : CaCtxLayout} {ctx : BitVec 64} {st' : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {num den : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hCap : 160 ≤ ar.cap - ar.top)
    (hNum : num = ar.bufPtr + BitVec.ofNat 64 ar.top) (hDen : den = num + 80#64)
    (hm : (CaCtxFullAt L ctx st' (ar.clearRetired.bump 160) cs ⋆
           AcbSlot num ⋆ AcbSlot den ⋆ MemDom ar.retired ⋆ F) m) :
    storeOk m i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctx st' ar cs ⋆ F)
      (storeMem m i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have a1 := sep_mono (P := AcbSlot num) (P' := region num 80) (fun _ h => acbSlot_to_region80C h)
    (by framecalc using hm : (AcbSlot num ⋆ _) m)
  have a2 := sep_mono (P := AcbSlot den) (P' := region den 80) (fun _ h => acbSlot_to_region80C h)
    (by framecalc using a1 : (AcbSlot den ⋆ _) m)
  rw [hDen] at a2
  have m1 := sep_mono (P := region num 80 ⋆ region (num + 80#64) 80) (P' := region num 160)
    (fun _ h => region_merge (a := num) (n1 := 80) (n2 := 80) (by omega) h)
    (by framecalc using a2 : ((region num 80 ⋆ region (num + 80#64) 80) ⋆ _) m)
  exact caCtxFullAt_release_region har hCap rfl (by rw [← hNum]; framecalc using m1)


private theorem ca_eval_ca_from_cached_wp_nf (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hEvalZPoly : Γ.Has "ca_eval_fmpz_poly_acb" caEvalFmpzPolyAcbFullSpec)
    (hArbSetZ : Γ.Has "arb_set_fmpz" CaDeps.arbSetFmpzSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hAcbDiv : Γ.Has "acb_div" CaDeps.acbDivSpec)
    {ctx res xPtr prec : Val i64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {L : CaCtxLayout} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {R : Mem 64 → Prop}
    {fi : Nat} {poly : FmpqPoly}
    (hst : st.Wf) (har : ar.Wf) (hxwf : CaElemWf cs (.nf fi poly)) (hctxWf : cs.Wf L)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ AcbSlot res ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m)
    (hCaR0 : CaReads st m xPtr (.nf fi poly))
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → CaPoolStep st st' →
      (rc = 1#64 → (∀ z, caDen cs.toRef (.nf fi poly) = some z → vr.contains z) →
        (CaCtxFullAt L ctx st' ar cs ⋆ AcbAt st' res vr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar cs ⋆ AcbSlot res ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (ca_eval_ca_from_cached_body Val Cont (ctx, res, xPtr, prec, ())) m := by
  dsimp only [ca_eval_ca_from_cached_body]
  obtain ⟨hfiLt, ⟨eIdx, nfMod, hfi⟩, _hNorm⟩ := hxwf
  have hfWf : (CaFieldEntry.nf eIdx nfMod).Wf cs.exts :=
    hctxWf.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hfi)
  obtain ⟨_, Pz, zRoot, ent, hent, _, _, _⟩ := hfWf
  have heIdxLt : eIdx < cs.exts.length := by
    cases h : decide (eIdx < cs.exts.length)
    · rw [List.getElem?_eq_none (by simp at h; omega)] at hent; cases hent
    · simpa using h
  have hentEq : cs.exts[eIdx]'heIdxLt = ent :=
    Option.some.inj ((List.getElem?_eq_getElem heIdxLt).symm.trans hent)
  have hEntCont : ent.enc.contains ent.kind.denote := by
    have h := hctxWf.2.2.2.2.2.1 eIdx heIdxLt; rw [hentEq] at h; exact h.2.1
  obtain ⟨hldFi, hldSp, _, _⟩ := hCaR0
  have hldFields := caCtxFullAt_load_fields (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  have hldKind1 : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) = some 1#64 := by
    have h := caCtxFullAt_load_field_kind (fi := fi) hfiLt
      (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    have hfeq : cs.fields[fi]'hfiLt = .nf eIdx nfMod :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hfi)
    rw [hfeq] at h
    simpa [Nat.mul_comm, ← bv64_mul_nat_ofNat, BitVec.mul_comm, caFieldKindBv] using h
  have hldPoly := caCtxFullAt_load_poly (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  have hldArena := caCtxFullAt_load_arena (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  have hldTop : loadVal m i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintArenaAt at hSpA; exact loadVal_cell64 (by framecalc using hSpA)
  have hmEnter : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 0) ⋆
      region (ar.bufPtr + BitVec.ofNat 64 ar.top) 0 ⋆ MemDom ar.retired ⋆
      (FA ⋆ AcbSlot res ⋆ CaReadPre L st cs xPtr (.nf fi poly) R)) m := by
    have h1 := arena_enter_frame (by framecalc using hSpA : (FlintArenaAt L.arenaPtr ar ⋆ _) m)
    have hb0 : ar.clearRetired.bump 0 = ar.clearRetired := by
      simp [ArenaState.bump, ArenaState.clearRetired]
    rw [hb0, region_zero]; framecalc using h1
  wp_unfold; refine ⟨0#64, hldSp, ?_⟩
  fbranch hbad _h; · exact absurd hbad (by decide)
  refine ⟨L.fieldsPtr, hldFields, BitVec.ofNat 64 fi, hldFi, 1#64, hldKind1, ?_⟩
  fbranch hbad0 _h0; · exact absurd hbad0 (by decide)
  refine
    ⟨L.polyPtr, hldPoly, L.arenaPtr, hldArena, BitVec.ofNat 64 ar.top, hldTop, 1#64, hldKind1, ?_⟩
  fbranch _h1 hbad1
  · refine arena_alloc_step_used (sz := 24) hAlloc har (Nat.zero_le _) rfl (by omega) rfl (by omega)
      hmEnter ?_
    intro zp k1 m1 hk1 hk18 hZp hm1
    refine arena_alloc_step_used (sz := 80) hAlloc har hk1 hk18 (by omega) rfl (by omega) hm1 ?_
    intro num k2 m2 hk2 hk28 hNum hm2
    refine arena_alloc_step_used (sz := 80) hAlloc har hk2 hk28 (by omega) rfl (by omega) hm2 ?_
    intro denP k3 m3 hk3 hk38 hDenP hm3
    refine wp_join_group
      (fun _ ml => ∃ k : Nat, k ≤ ar.cap - ar.top ∧ k % 8 = 0 ∧
        (FlintArenaAt L.arenaPtr (ar.clearRetired.bump k) ⋆
         region (ar.bufPtr + BitVec.ofNat 64 ar.top) k ⋆ MemDom ar.retired ⋆
         (FA ⋆ AcbSlot res ⋆ CaReadPre L st cs xPtr (.nf fi poly) R)) ml)
      (fun _ _ ml ⟨k, hk, hk8, hJ⟩ => by
        obtain ⟨hok, hmR⟩ := arena_release_region har hk hk8 hJ
        wp_unfold; refine ⟨hok, ?_⟩
        have hmC := hReA ar (AcbSlot res ⋆ CaReadPre L st cs xPtr (.nf fi poly) R)
          (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top))
          (by framecalc using hmR)
        have hRR : (R ⋆ (CaCtxFullAt L ctx st ar cs ⋆ AcbSlot res))
            (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
          sep_mono (P := CaReadPre L st cs xPtr (.nf fi poly) R) (P' := R) (fun _ h => h.2)
            (by framecalc using hmC)
        exact (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) (CaPoolStep.refl hst)).2 rfl
          (by framecalc using hRR))
      (fun J hJ => ?_)
    wp_unfold
    fbranch hZ1 hNe1; · exact hJ () m3 ⟨k3, hk3, hk38, hm3⟩
    fbranch hZ2 hNe2; · exact hJ () m3 ⟨k3, hk3, hk38, hm3⟩
    fbranch hZ3 hNe3; · exact hJ () m3 ⟨k3, hk3, hk38, hm3⟩
    rcases hZp with ⟨h0, _⟩ | ⟨hZpPtr, _, rfl⟩; · exact absurd h0 hNe1
    rcases hNum with ⟨h0, _⟩ | ⟨hNumPtr, _, rfl⟩; · exact absurd h0 hNe2
    rcases hDenP with ⟨h0, _⟩ | ⟨hDenPtr, _, rfl⟩; · exact absurd h0 hNe3
    have hZpPtr' : zp = ar.bufPtr + BitVec.ofNat 64 ar.top := by simpa using hZpPtr
    have hNum' : num = zp + 24#64 := by rw [hNumPtr, hZpPtr', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hDen' : denP = num + 80#64 := by
      rw [hDenPtr, hNumPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hm3c : (CaCtxFullAt L ctx st (ar.clearRetired.bump 184) cs ⋆
        region zp 24 ⋆ AcbSlot num ⋆ AcbSlot denP ⋆ MemDom ar.retired ⋆
        AcbSlot res ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m3 := by
      have hmCtx := hReA (ar.clearRetired.bump 184)
        (region (ar.bufPtr + BitVec.ofNat 64 ar.top) 184 ⋆ MemDom ar.retired ⋆
         AcbSlot res ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m3 (by framecalc using hm3)
      have s0 : (region zp 184 ⋆ (CaCtxFullAt L ctx st (ar.clearRetired.bump 184) cs ⋆
          MemDom ar.retired ⋆ AcbSlot res ⋆ CaReadPre L st cs xPtr (.nf fi poly) R)) m3 := by
        rw [hZpPtr']; framecalc using hmCtx
      have s1 := region_split_left (a := zp) (n1 := 24) (n2 := 160) (by omega) s0
      rw [← hNum'] at s1
      have s2 := region_split_left (a := num) (n1 := 80) (n2 := 80) (by omega)
        (by framecalc using s1 : (region num 160 ⋆ _) m3)
      rw [← hDen'] at s2
      have c1 :=
        sep_mono (P := region num 80) (P' := AcbSlot num) (fun _ h => region80_to_acbSlotC h)
        (by framecalc using s2 : (region num 80 ⋆ _) m3)
      have c2 :=
        sep_mono (P := region denP 80) (P' := AcbSlot denP) (fun _ h => region80_to_acbSlotC h)
        (by framecalc using c1 : (region denP 80 ⋆ _) m3)
      framecalc using c2
    obtain ⟨FSub, hSpSub3, hMonoSub, hExtSub, hRdSub, hReSub⟩ :=
      caCtxFullAt_split_subPtrs (by framecalc using hm3c :
        (CaCtxFullAt L ctx st (ar.clearRetired.bump 184) cs ⋆ _) m3)
    obtain ⟨mFR3, mRest3, hEq3F, hd3F, hFR3, hRest3⟩ := sep_iff.mp
      (by framecalc using hSpSub3 :
        ((FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) ⋆
         (CaCtxSubPtrs L ctx st (ar.clearRetired.bump 184) ⋆ region zp 24 ⋆ AcbSlot num ⋆
          AcbSlot denP ⋆ MemDom ar.retired ⋆ AcbSlot res)) m3)
    have hCa3F : CaReads st mFR3 xPtr (.nf fi poly) :=
      hRdSub st xPtr (.nf fi poly) emp R mFR3 (by framecalc using hFR3)
    obtain ⟨_, _, _, mSub3, hsub3, csZ3, den3, hdenPos3, hZNorm3, _, _, hPolyEq3,
      cPtr3, dH3, hs3, tail3, _hDenNe3, hHsLen3, hAllocLt3, hDenL3, hDenD3, hQpMem3⟩ := hCa3F
    have hSub3M3 : memSub mSub3 m3 :=
      memSub_trans hsub3 (by rw [← hEq3F]; exact memSub_union_left hd3F)
    have hldC3 : loadVal m3 i64 (xPtr + 32#64) = some cPtr3 :=
      loadVal_of_memSub hSub3M3 (loadVal_cell64 (by framecalc using hQpMem3))
    have hldD3F : loadVal mFR3 i64 (xPtr + 40#64) = some dH3 := by
      rw [← show xPtr + 32#64 + 8#64 = xPtr + 40#64 by rw [BitVec.add_assoc]; rfl]
      exact loadVal_of_memSub hsub3 (loadVal_cell64 (by framecalc using hQpMem3))
    have hldCoeff3F : ∀ (i : Nat) (hi : i < hs3.length),
        loadVal mFR3 i64 (cPtr3 + BitVec.ofNat 64 (8 * i)) = some (hs3[i]'hi) := fun i hi => by
      have harr : (array64 cPtr3 (hs3 ++ tail3) ⋆
          (cell64 (xPtr + 32#64) cPtr3 ⋆ cell64 (xPtr + 32#64 + 8#64) dH3 ⋆
           cell64 (xPtr + 32#64 + 16#64) (BitVec.ofNat 64 csZ3.length) ⋆
           cell64 (xPtr + 32#64 + 24#64) (BitVec.ofNat 64 (hs3.length + tail3.length)))) mSub3 := by
        framecalc using hQpMem3
      have hld := array64_loadVal_idx (hs3 ++ tail3) cPtr3 _ mSub3 harr i (by simp; omega)
      rw [List.getElem_append_left hi] at hld
      exact loadVal_of_memSub hsub3 hld
    obtain ⟨mZp, mRest3B, hEq3Z, hd3Z, hRegZp, hRest3B⟩ := sep_iff.mp
      (by framecalc using hRest3 : (region zp 24 ⋆ _) mRest3)
    obtain ⟨wsZp, hwsLen, hArrZp⟩ := region_to_array64C 3 zp (by omega) hRegZp
    rcases wsZp with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hwsLen
    dsimp only [array64, array] at hArrZp
    have hm3z : (cell64 zp w0 ⋆ cell64 (zp + 8#64) w1 ⋆ cell64 (zp + 16#64) w2 ⋆
        (fun m0 => m0 = mFR3 ∧ (FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m0) ⋆
        CaCtxSubPtrs L ctx st (ar.clearRetired.bump 184) ⋆ AcbSlot num ⋆ AcbSlot denP ⋆
        MemDom ar.retired ⋆ AcbSlot res) m3 := by
      have h0 : ((cell64 zp w0 ⋆ cell64 (zp + 8#64) w1 ⋆ cell64 (zp + 16#64) w2) ⋆
          (CaCtxSubPtrs L ctx st (ar.clearRetired.bump 184) ⋆ AcbSlot num ⋆ AcbSlot denP ⋆
           MemDom ar.retired ⋆ AcbSlot res)) mRest3 :=
        sep_iff.mpr
          ⟨mZp, mRest3B, hEq3Z, hd3Z, by framecalc using hArrZp, by framecalc using hRest3B⟩
      have h1 : ((fun m0 => m0 = mFR3 ∧ (FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m0) ⋆
          ((cell64 zp w0 ⋆ cell64 (zp + 8#64) w1 ⋆ cell64 (zp + 16#64) w2) ⋆
           (CaCtxSubPtrs L ctx st (ar.clearRetired.bump 184) ⋆ AcbSlot num ⋆ AcbSlot denP ⋆
            MemDom ar.retired ⋆ AcbSlot res))) m3 :=
        sep_iff.mpr ⟨mFR3, mRest3, hEq3F, hd3F, ⟨rfl, hFR3⟩, h0⟩
      framecalc using h1
    obtain ⟨hok1, hm4⟩ := store_cell64 cPtr3 (by framecalc using hm3z : (cell64 zp w0 ⋆ _) m3)
    obtain ⟨hok2, hm5⟩ := store_cell64 (BitVec.ofNat 64 csZ3.length)
      (by framecalc using hm4 : (cell64 (zp + 8#64) w1 ⋆ _) (storeMem m3 i64 zp cPtr3))
    obtain ⟨hok3, hm6⟩ := store_cell64 (BitVec.ofNat 64 (hs3.length + tail3.length))
      (by framecalc using hm5 :
        (cell64 (zp + 16#64) w2 ⋆ _)
          (storeMem (storeMem m3 i64 zp cPtr3) i64 (zp + 8#64) (BitVec.ofNat 64 csZ3.length)))
    have hm6Ctx : (CaCtxFullAt L ctx st (ar.clearRetired.bump 184) cs ⋆
        cell64 zp cPtr3 ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csZ3.length) ⋆
        cell64 (zp + 16#64) (BitVec.ofNat 64 (hs3.length + tail3.length)) ⋆
        AcbSlot num ⋆ AcbSlot denP ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
        CaReadPre L st cs xPtr (.nf fi poly) R)
        (storeMem (storeMem (storeMem m3 i64 zp cPtr3) i64 (zp + 8#64)
          (BitVec.ofNat 64 csZ3.length)) i64 (zp + 16#64)
          (BitVec.ofNat 64 (hs3.length + tail3.length))) := by
      have h0 := sep_mono
        (P := fun m0 => m0 = mFR3 ∧ (FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m0)
        (P' := FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) (fun _ h => h.2)
        (by framecalc using hm6 : ((fun m0 => m0 = mFR3 ∧ _) ⋆ _)
          (storeMem (storeMem (storeMem m3 i64 zp cPtr3) i64 (zp + 8#64)
            (BitVec.ofNat 64 csZ3.length)) i64 (zp + 16#64)
            (BitVec.ofNat 64 (hs3.length + tail3.length))))
      have h1 := hReSub st _
        (storeMem (storeMem (storeMem m3 i64 zp cPtr3) i64 (zp + 8#64)
          (BitVec.ofNat 64 csZ3.length)) i64 (zp + 16#64)
          (BitVec.ofNat 64 (hs3.length + tail3.length)))
        (by framecalc using h0)
      framecalc using h1
    have hldExts6 := caCtxFullAt_load_exts
      (m := storeMem (storeMem (storeMem m3 i64 zp cPtr3) i64 (zp + 8#64)
        (BitVec.ofNat 64 csZ3.length)) i64 (zp + 16#64)
        (BitVec.ofNat 64 (hs3.length + tail3.length))) (by framecalc using hm6Ctx)
    obtain ⟨extPtr6, hldExtPtr6, _, hldExtIdx6⟩ := caCtxFullAt_load_field_extIdx
      (m := storeMem (storeMem (storeMem m3 i64 zp cPtr3) i64 (zp + 8#64)
        (BitVec.ofNat 64 csZ3.length)) i64 (zp + 16#64)
        (BitVec.ofNat 64 (hs3.length + tail3.length))) hfi (by framecalc using hm6Ctx)
    have hldExt0 : loadVal _ i64 (extPtr6 + 0#64 * 8#64) = some (BitVec.ofNat 64 eIdx) :=
      hldExtIdx6 0 (by simp [CaFieldEntry.extIdxs])
    have hFAddr : L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 =
        L.fieldsPtr + BitVec.ofNat 64 (96 * fi) := by
      rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, BitVec.mul_comm]
    have hGenAddr : L.extsPtr + BitVec.ofNat 64 eIdx * 224#64 + 136#64 =
        L.extsPtr + BitVec.ofNat 64 (224 * eIdx) + 136#64 := by
      rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, BitVec.mul_comm]
    have hldL4 : loadVal (storeMem m3 i64 zp cPtr3) i64 (xPtr + 48#64) =
        some (BitVec.ofNat 64 csZ3.length) := by
      have h0 : ((fun m0 => m0 = mFR3 ∧ (FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m0) ⋆
          (cell64 zp cPtr3 ⋆ cell64 (zp + 8#64) w1 ⋆ cell64 (zp + 16#64) w2 ⋆
           CaCtxSubPtrs L ctx st (ar.clearRetired.bump 184) ⋆ AcbSlot num ⋆ AcbSlot denP ⋆
           MemDom ar.retired ⋆ AcbSlot res))
          (storeMem m3 i64 zp cPtr3) := by framecalc using hm4
      obtain ⟨_, _, hEq, hd, ⟨rfl, _⟩, _⟩ := sep_iff.mp h0
      rw [← hEq, ← show xPtr + 32#64 + 16#64 = xPtr + 48#64 by rw [BitVec.add_assoc]; rfl]
      exact loadVal_of_memSub (memSub_trans hsub3 (memSub_union_left hd))
        (loadVal_cell64 (by framecalc using hQpMem3))
    have hldA5 : loadVal (storeMem (storeMem m3 i64 zp cPtr3) i64 (zp + 8#64)
          (BitVec.ofNat 64 csZ3.length)) i64 (xPtr + 56#64) =
        some (BitVec.ofNat 64 (hs3.length + tail3.length)) := by
      have h0 : ((fun m0 => m0 = mFR3 ∧ (FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m0) ⋆
          (cell64 zp cPtr3 ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csZ3.length) ⋆
           cell64 (zp + 16#64) w2 ⋆
           CaCtxSubPtrs L ctx st (ar.clearRetired.bump 184) ⋆ AcbSlot num ⋆ AcbSlot denP ⋆
           MemDom ar.retired ⋆ AcbSlot res))
          (storeMem (storeMem m3 i64 zp cPtr3) i64 (zp + 8#64) (BitVec.ofNat 64 csZ3.length)) := by
        framecalc using hm5
      obtain ⟨_, _, hEq, hd, ⟨rfl, _⟩, _⟩ := sep_iff.mp h0
      rw [← hEq, ← show xPtr + 32#64 + 24#64 = xPtr + 56#64 by rw [BitVec.add_assoc]; rfl]
      exact loadVal_of_memSub (memSub_trans hsub3 (memSub_union_left hd))
        (loadVal_cell64 (by framecalc using hQpMem3))
    refine ⟨cPtr3, hldC3, hok1, BitVec.ofNat 64 csZ3.length, hldL4, hok2,
      BitVec.ofNat 64 (hs3.length + tail3.length), hldA5, hok3,
      L.extsPtr, hldExts6, extPtr6, by simpa [hFAddr] using hldExtPtr6,
      BitVec.ofNat 64 eIdx, by simpa using hldExt0, ?_⟩
    refine wp_call_spec hEvalZPoly ?_; dsimp only [vals, Arg.val]
    have hPreEv : (CaCtxSubPtrs L ctx st (ar.clearRetired.bump 184) ⋆ AcbSlot num ⋆
        (fun mR => FmpzPolyReads st mR zp csZ3 ∧
          AcbReads st mR (L.extsPtr + BitVec.ofNat 64 eIdx * 224#64 + 136#64) ent.enc ∧
          ((fun m0 => m0 = mFR3 ∧ (FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m0) ⋆
           cell64 zp cPtr3 ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csZ3.length) ⋆
           cell64 (zp + 16#64) (BitVec.ofNat 64 (hs3.length + tail3.length)) ⋆
           AcbSlot denP ⋆ MemDom ar.retired ⋆ AcbSlot res) mR))
        (storeMem (storeMem (storeMem m3 i64 zp cPtr3) i64 (zp + 8#64)
          (BitVec.ofNat 64 csZ3.length)) i64 (zp + 16#64)
          (BitVec.ofNat 64 (hs3.length + tail3.length))) := by
      have hsp : ((CaCtxSubPtrs L ctx st (ar.clearRetired.bump 184) ⋆ AcbSlot num) ⋆
          ((fun m0 => m0 = mFR3 ∧ (FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m0) ⋆
           cell64 zp cPtr3 ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csZ3.length) ⋆
           cell64 (zp + 16#64) (BitVec.ofNat 64 (hs3.length + tail3.length)) ⋆
           AcbSlot denP ⋆ MemDom ar.retired ⋆ AcbSlot res))
          (storeMem (storeMem (storeMem m3 i64 zp cPtr3) i64 (zp + 8#64)
            (BitVec.ofNat 64 csZ3.length)) i64 (zp + 16#64)
            (BitVec.ofNat 64 (hs3.length + tail3.length))) := by framecalc using hm6
      obtain ⟨m1, m2, hEqS, hdS, h1, h2⟩ := sep_iff.mp hsp
      have hFRSub2 : memSub mFR3 m2 := by
        obtain ⟨_, _, hEq2, hd2, ⟨rfl, _⟩, _⟩ := sep_iff.mp
          (by framecalc using h2 :
            ((fun m0 => m0 = mFR3 ∧ (FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m0) ⋆
             (cell64 zp cPtr3 ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csZ3.length) ⋆
              cell64 (zp + 16#64) (BitVec.ofNat 64 (hs3.length + tail3.length)) ⋆
              AcbSlot denP ⋆ MemDom ar.retired ⋆ AcbSlot res)) m2)
        rw [← hEq2]; exact memSub_union_left hd2
      have hGenR : AcbReads st m2 (L.extsPtr + BitVec.ofNat 64 eIdx * 224#64 + 136#64) ent.enc := by
        rw [hGenAddr, ← hentEq]
        exact AcbReads.mono_mem hFRSub2 (hExtSub st eIdx heIdxLt _ mFR3 hFR3)
      have hZpR : FmpzPolyReads st m2 zp csZ3 :=
        ⟨cPtr3, hs3, hs3.length + tail3.length, hZNorm3, hHsLen3, by omega, hAllocLt3, hDenL3,
         loadVal_cell64 (by framecalc using h2),
         loadVal_cell64 (by framecalc using h2),
         loadVal_cell64 (by framecalc using h2),
         fun i hi => loadVal_of_memSub hFRSub2 (hldCoeff3F i hi)⟩
      exact sep_iff.mpr ⟨m1, m2, hEqS, hdS, h1, ⟨hZpR, hGenR, h2⟩⟩
    have hAr184Wf : (ar.clearRetired.bump 184).Wf := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := ArenaState.Wf.clearRetired har
      dsimp only [ArenaState.clearRetired] at h1 h2 h3 h4 h5
      refine ⟨by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega, h2,
        by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega, h4, h5⟩
    refine ⟨L, st, ar.clearRetired.bump 184, csZ3, ent.enc, _, hst, hAr184Wf, hPreEv,
      fun rc1 st1 vnum m7 hrc1 hStep1 => ⟨fun _ hNumC _ hm7 => ?_, fun _ hm7 => ?_⟩⟩
    · have hFRSub7 : memSub mFR3 m7 := by
        obtain ⟨_, _, hEq7, hd7, ⟨rfl, _⟩, _⟩ := sep_iff.mp
          (by framecalc using hm7 :
            ((fun m0 => m0 = mFR3 ∧ (FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m0) ⋆
             (CaCtxSubPtrs L ctx st1 (ar.clearRetired.bump 184) ⋆ AcbAt st1 num vnum ⋆
              cell64 zp cPtr3 ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csZ3.length) ⋆
              cell64 (zp + 16#64) (BitVec.ofNat 64 (hs3.length + tail3.length)) ⋆
              AcbSlot denP ⋆ MemDom ar.retired ⋆ AcbSlot res)) m7)
        rw [← hEq7]; exact memSub_union_left hd7
      have hldD7 : loadVal m7 i64 (xPtr + 40#64) = some dH3 := loadVal_of_memSub hFRSub7 hldD3F
      have hF2 : (FSub st1 ⋆ (CaCtxSubPtrs L ctx st1 (ar.clearRetired.bump 184) ⋆
          AcbAt st1 num vnum ⋆ cell64 zp cPtr3 ⋆
          cell64 (zp + 8#64) (BitVec.ofNat 64 csZ3.length) ⋆
          cell64 (zp + 16#64) (BitVec.ofNat 64 (hs3.length + tail3.length)) ⋆
          AcbSlot denP ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
          CaReadPre L st cs xPtr (.nf fi poly) R)) m7 := by
        have h0 := sep_mono
          (P := fun m0 => m0 = mFR3 ∧ (FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m0)
          (P' := FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) (fun _ h => h.2)
          (by framecalc using hm7 : ((fun m0 => m0 = mFR3 ∧ _) ⋆ _) m7)
        have h1 := sep_mono (P := FSub st) (P' := FSub st1)
          (fun _ h => hMonoSub st st1 _ hStep1.2 h) (by framecalc using h0 : (FSub st ⋆ _) m7)
        framecalc using h1
      have hm7C := hReSub st1 _ m7 (by framecalc using hF2)
      wp_unfold; fbranch hbadE _hE; · exact absurd hbadE (by decide)
      refine ⟨dH3, hldD7, ?_⟩
      refine wp_call_spec hArbSetZ ?_; dsimp only [vals, Arg.val]
      have hm7d := acbSlot_unpackC (by framecalc using hm7C : (AcbSlot denP ⋆ _) m7)
      refine ⟨st1, (den3 : Int), _, hStep1.1, BigInt.Denotes.mono hStep1.2 hDenD3,
        by framecalc using hm7d, fun m8 hm8 => ?_⟩
      wp_unfold
      refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, _, hStep1.1, by framecalc using hm8, fun m9 hm9 => ?_⟩
      have hm9d : (CaCtxFullAt L ctx st1 (ar.clearRetired.bump 184) cs ⋆
          AcbAt st1 denP (.ball (RatBall.point ((den3 : Int) : Rat)), .ball (RatBall.point 0)) ⋆
          AcbAt st1 num vnum ⋆ cell64 zp cPtr3 ⋆
          cell64 (zp + 8#64) (BitVec.ofNat 64 csZ3.length) ⋆
          cell64 (zp + 16#64) (BitVec.ofNat 64 (hs3.length + tail3.length)) ⋆
          MemDom ar.retired ⋆ AcbSlot res ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m9 := by
        have h := acbAt_packC (st := st1) (p := denP)
          (vr := .ball (RatBall.point ((den3 : Int) : Rat))) (vi := .ball (RatBall.point 0))
          (m := m9) (F := CaCtxFullAt L ctx st1 (ar.clearRetired.bump 184) cs ⋆
            AcbAt st1 num vnum ⋆ cell64 zp cPtr3 ⋆
            cell64 (zp + 8#64) (BitVec.ofNat 64 csZ3.length) ⋆
            cell64 (zp + 16#64) (BitVec.ofNat 64 (hs3.length + tail3.length)) ⋆
            MemDom ar.retired ⋆ AcbSlot res ⋆ CaReadPre L st cs xPtr (.nf fi poly) R)
          (by framecalc using hm9)
        framecalc using h
      have hldArb9 := caCtxFullAt_load_arb (m := m9) (by framecalc using hm9d)
      wp_unfold; refine ⟨L.arbPtr, hldArb9, ?_⟩
      obtain ⟨FArb, hSpArb, hMonoArb, hReArb⟩ := caCtxFullAt_split_arb (by framecalc using hm9d :
        (CaCtxFullAt L ctx st1 (ar.clearRetired.bump 184) cs ⋆ _) m9)
      refine wp_call_spec hAcbDiv ?_; dsimp only [vals, Arg.val, CaDeps.acbDivSpec,
        CaDeps.acbBinCtxSpec]
      have hResNeNum : res ≠ num := acbSlot_ne_acbAt_ext (by framecalc using hm9d :
        (AcbSlot res ⋆ AcbAt st1 num vnum ⋆ _) m9)
      have hPreDiv : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ AcbSlot res ⋆
          (fun mR => AcbReads st1 mR num vnum ∧
            AcbReads st1 mR denP
              (.ball (RatBall.point ((den3 : Int) : Rat)), .ball (RatBall.point 0)) ∧
            (FArb st1 ⋆ AcbAt st1 num vnum ⋆
             AcbAt st1 denP (.ball (RatBall.point ((den3 : Int) : Rat)), .ball (RatBall.point 0)) ⋆
             cell64 zp cPtr3 ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csZ3.length) ⋆
             cell64 (zp + 16#64) (BitVec.ofNat 64 (hs3.length + tail3.length)) ⋆
             MemDom ar.retired ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) mR)) m9 := by
        have hsp : ((CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ AcbSlot res) ⋆
            (FArb st1 ⋆ AcbAt st1 num vnum ⋆
             AcbAt st1 denP (.ball (RatBall.point ((den3 : Int) : Rat)), .ball (RatBall.point 0)) ⋆
             cell64 zp cPtr3 ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 csZ3.length) ⋆
             cell64 (zp + 16#64) (BitVec.ofNat 64 (hs3.length + tail3.length)) ⋆
             MemDom ar.retired ⋆ CaReadPre L st cs xPtr (.nf fi poly) R)) m9 := by
          framecalc using hSpArb
        obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
        exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1,
          ⟨acbAt_to_acbReads (by framecalc using h2 : (AcbAt st1 num vnum ⋆ _) m2),
           acbAt_to_acbReads (by framecalc using h2 : (AcbAt st1 denP _ ⋆ _) m2), h2⟩⟩
      refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st1, vnum,
        (.ball (RatBall.point ((den3 : Int) : Rat)), .ball (RatBall.point 0)), _, hStep1.1,
        by simpa [hResNeNum] using hPreDiv, fun rc2 st2 vr m10 _ hStep2 =>
          ⟨fun _ hDivC _ hm10 => ?_, fun _ hm10 => ?_⟩⟩
      · have hF3 := sep_mono (P := FArb st1) (P' := FArb st2)
          (fun _ h => hMonoArb st1 st2 _ hStep2.2 h) (by framecalc using hm10 : (FArb st1 ⋆ _) m10)
        have hm10C := hReArb st2 _ m10 (by framecalc using hF3)
        have hReg24 := cells3_to_region24 (p := zp) (m := m10) (by framecalc using hm10C)
        have h1 := sep_mono (P := AcbAt st1 num vnum) (P' := AcbSlot num)
          (fun _ h => acbAt_to_acbSlot h) (by framecalc using hReg24 : (AcbAt st1 num vnum ⋆ _) m10)
        have h2 := sep_mono (P := AcbAt st1 denP _) (P' := AcbSlot denP)
          (fun _ h => acbAt_to_acbSlot h) (by framecalc using h1 : (AcbAt st1 denP _ ⋆ _) m10)
        obtain ⟨hok, hmFin⟩ := release_184 (m := m10) har (by omega) hZpPtr' hNum' hDen'
          (by framecalc using h2)
        wp_unfold; refine ⟨hok, ?_⟩
        have hRR : (R ⋆ (CaCtxFullAt L ctx st2 ar cs ⋆ AcbAt st2 res vr))
            (storeMem m10 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
          sep_mono (P := CaReadPre L st cs xPtr (.nf fi poly) R) (P' := R) (fun _ h => h.2)
            (by framecalc using hmFin)
        refine (hQ 1#64 st2 vr _ (Or.inr rfl) (CaPoolStep.trans hStep1 hStep2)).1 rfl ?_
          (by framecalc using hRR)
        intro z hz
        simp only [caDen, CaCtxState.toRef, List.getElem?_map, hfi, Option.map_some,
          CaFieldEntry.toRef, hent, CaFieldRef.env, List.getElem?_cons_zero,
            Option.some.injEq] at hz
        subst hz
        have hdenNe : (CReal.ofRat ((den3 : Int) : Rat), (0 : CReal)) ≠ (0, 0) := by
          intro h0; have h1 := congrArg Prod.fst h0; dsimp only at h1
          rw [← CReal.ofRat_zero] at h1
          have h2 := CReal.ofRat_inj.mp h1
          have : (den3 : Int) = 0 := by exact_mod_cast h2
          omega
        rw [hPolyEq3, ← evalZPolyC_div_eq_evalQPolyC csZ3 den3 hdenPos3 ent.kind.denote]
        exact hDivC _ _ (hNumC _ hEntCont) (acbVal_int_contains _) hdenNe
      · have hF3 := sep_mono (P := FArb st1) (P' := FArb st2)
          (fun _ h => hMonoArb st1 st2 _ hStep2.2 h) (by framecalc using hm10 : (FArb st1 ⋆ _) m10)
        have hm10C := hReArb st2 _ m10 (by framecalc using hF3)
        have hReg24 := cells3_to_region24 (p := zp) (m := m10) (by framecalc using hm10C)
        have h1 := sep_mono (P := AcbAt st1 num vnum) (P' := AcbSlot num)
          (fun _ h => acbAt_to_acbSlot h) (by framecalc using hReg24 : (AcbAt st1 num vnum ⋆ _) m10)
        have h2 := sep_mono (P := AcbAt st1 denP _) (P' := AcbSlot denP)
          (fun _ h => acbAt_to_acbSlot h) (by framecalc using h1 : (AcbAt st1 denP _ ⋆ _) m10)
        obtain ⟨hok, hmFin⟩ := release_184 (m := m10) har (by omega) hZpPtr' hNum' hDen'
          (by framecalc using h2)
        wp_unfold; refine ⟨hok, ?_⟩
        have hRR : (R ⋆ (CaCtxFullAt L ctx st2 ar cs ⋆ AcbSlot res))
            (storeMem m10 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
          sep_mono (P := CaReadPre L st cs xPtr (.nf fi poly) R) (P' := R) (fun _ h => h.2)
            (by framecalc using hmFin)
        exact (hQ 0#64 st2 (.indet, .indet) _ (Or.inl rfl)
          (CaPoolStep.trans hStep1 hStep2)).2 rfl (by framecalc using hRR)
    · have hF2 : (FSub st1 ⋆ (CaCtxSubPtrs L ctx st1 (ar.clearRetired.bump 184) ⋆
          AcbSlot num ⋆ cell64 zp cPtr3 ⋆
          cell64 (zp + 8#64) (BitVec.ofNat 64 csZ3.length) ⋆
          cell64 (zp + 16#64) (BitVec.ofNat 64 (hs3.length + tail3.length)) ⋆
          AcbSlot denP ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
          CaReadPre L st cs xPtr (.nf fi poly) R)) m7 := by
        have h0 := sep_mono
          (P := fun m0 => m0 = mFR3 ∧ (FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) m0)
          (P' := FSub st ⋆ CaReadPre L st cs xPtr (.nf fi poly) R) (fun _ h => h.2)
          (by framecalc using hm7 : ((fun m0 => m0 = mFR3 ∧ _) ⋆ _) m7)
        have h1 := sep_mono (P := FSub st) (P' := FSub st1)
          (fun _ h => hMonoSub st st1 _ hStep1.2 h) (by framecalc using h0 : (FSub st ⋆ _) m7)
        framecalc using h1
      have hm7C := hReSub st1 _ m7 (by framecalc using hF2)
      wp_unfold; fbranch _hE hbadE
      · have hReg24 := cells3_to_region24 (p := zp) (m := m7) (by framecalc using hm7C)
        obtain ⟨hok, hmFin⟩ := release_184 (m := m7) har (by omega) hZpPtr' hNum' hDen'
          (by framecalc using hReg24)
        refine ⟨hok, ?_⟩
        have hRR : (R ⋆ (CaCtxFullAt L ctx st1 ar cs ⋆ AcbSlot res))
            (storeMem m7 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
          sep_mono (P := CaReadPre L st cs xPtr (.nf fi poly) R) (P' := R) (fun _ h => h.2)
            (by framecalc using hmFin)
        exact (hQ 0#64 st1 (.indet, .indet) _ (Or.inl rfl) hStep1).2 rfl (by framecalc using hRR)
      · exact absurd rfl hbadE
  · exact absurd rfl hbad1


private theorem ca_eval_ca_from_cached_wp_mpolyQ (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hAcbDiv : Γ.Has "acb_div" CaDeps.acbDivSpec)
    (hEvalMpoly : Γ.Has "ca_eval_mpoly_from_cached" caEvalMpolyFromCachedFullSpec)
    {ctx res xPtr prec : Val i64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {L : CaCtxLayout} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {R : Mem 64 → Prop}
    {fi : Nat} {Nx Dx : FmpzMpoly}
    (hst : st.Wf) (har : ar.Wf) (hxwf : CaElemWf cs (.mpolyQ fi Nx Dx))
    (hm :
      (CaCtxFullAt L ctx st ar cs ⋆ AcbSlot res ⋆ CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R) m)
    (hCaR0 : CaReads st m xPtr (.mpolyQ fi Nx Dx))
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → CaPoolStep st st' →
      (rc = 1#64 → (∀ z, caDen cs.toRef (.mpolyQ fi Nx Dx) = some z → vr.contains z) →
        (CaCtxFullAt L ctx st' ar cs ⋆ AcbAt st' res vr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar cs ⋆ AcbSlot res ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (ca_eval_ca_from_cached_body Val Cont (ctx, res, xPtr, prec, ())) m := by
  dsimp only [ca_eval_ca_from_cached_body]
  obtain ⟨es, ideal, iv, sc, vp, hfi, hNxNv, hDxNv, _hCan, _hU1, _hU2⟩ := hxwf
  obtain ⟨hldFi, hldSp, _, _hMqR⟩ := hCaR0
  have hldFields := caCtxFullAt_load_fields (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  have hfiLt : fi < cs.fields.length := by
    cases h : decide (fi < cs.fields.length)
    · rw [List.getElem?_eq_none (by simp at h; omega)] at hfi; cases hfi
    · simpa using h
  have hldKind2 : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) = some 2#64 := by
    have h := caCtxFullAt_load_field_kind (fi := fi) hfiLt
      (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    have hfeq : cs.fields[fi]'hfiLt = .mpoly es ideal iv sc vp :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hfi)
    rw [hfeq] at h
    simpa [Nat.mul_comm, ← bv64_mul_nat_ofNat, BitVec.mul_comm, caFieldKindBv] using h
  have hldPoly := caCtxFullAt_load_poly (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  have hldArena := caCtxFullAt_load_arena (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  have hldTop : loadVal m i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintArenaAt at hSpA; exact loadVal_cell64 (by framecalc using hSpA)
  have hmEnter : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 0) ⋆
      region (ar.bufPtr + BitVec.ofNat 64 ar.top) 0 ⋆ MemDom ar.retired ⋆
      (FA ⋆ AcbSlot res ⋆ CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R)) m := by
    have h1 := arena_enter_frame (by framecalc using hSpA : (FlintArenaAt L.arenaPtr ar ⋆ _) m)
    have hb0 : ar.clearRetired.bump 0 = ar.clearRetired := by
      simp [ArenaState.bump, ArenaState.clearRetired]
    rw [hb0, region_zero]; framecalc using h1
  wp_unfold; refine ⟨0#64, hldSp, ?_⟩
  fbranch hbad _h; · exact absurd hbad (by decide)
  refine ⟨L.fieldsPtr, hldFields, BitVec.ofNat 64 fi, hldFi, 2#64, hldKind2, ?_⟩
  fbranch hbad0 _h0; · exact absurd hbad0 (by decide)
  refine
    ⟨L.polyPtr, hldPoly, L.arenaPtr, hldArena, BitVec.ofNat 64 ar.top, hldTop, 2#64, hldKind2, ?_⟩
  fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
  refine arena_alloc_step_used (sz := 80) hAlloc har (Nat.zero_le _) rfl (by omega) rfl (by omega)
    hmEnter ?_
  intro num k1 m1 hk1 hk18 hNum hm1
  refine arena_alloc_step_used (sz := 80) hAlloc har hk1 hk18 (by omega) rfl (by omega) hm1 ?_
  intro denP k2 m2 hk2 hk28 hDenP hm2
  refine wp_join_group
    (fun _ ml => ∃ k : Nat, k ≤ ar.cap - ar.top ∧ k % 8 = 0 ∧
      (FlintArenaAt L.arenaPtr (ar.clearRetired.bump k) ⋆
       region (ar.bufPtr + BitVec.ofNat 64 ar.top) k ⋆ MemDom ar.retired ⋆
       (FA ⋆ AcbSlot res ⋆ CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R)) ml)
    (fun _ _ ml ⟨k, hk, hk8, hJ⟩ => by
      obtain ⟨hok, hmR⟩ := arena_release_region har hk hk8 hJ
      wp_unfold; refine ⟨hok, ?_⟩
      have hmC := hReA ar (AcbSlot res ⋆ CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R)
        (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top))
        (by framecalc using hmR)
      have hRR : (R ⋆ (CaCtxFullAt L ctx st ar cs ⋆ AcbSlot res))
          (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
        sep_mono (P := CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R) (P' := R) (fun _ h => h.2)
          (by framecalc using hmC)
      exact (hQ 0#64 st (.indet, .indet) _ (Or.inl rfl) (CaPoolStep.refl hst)).2 rfl
        (by framecalc using hRR))
    (fun J hJ => ?_)
  wp_unfold
  fbranch hZ1 hNe1; · exact hJ () m2 ⟨k2, hk2, hk28, hm2⟩
  fbranch hZ2 hNe2; · exact hJ () m2 ⟨k2, hk2, hk28, hm2⟩
  rcases hNum with ⟨h0, _⟩ | ⟨hNumPtr, _, rfl⟩; · exact absurd h0 hNe1
  rcases hDenP with ⟨h0, _⟩ | ⟨hDenPtr, _, rfl⟩; · exact absurd h0 hNe2
  have hNumPtr' : num = ar.bufPtr + BitVec.ofNat 64 ar.top := by simpa using hNumPtr
  have hDen' : denP = num + 80#64 := by rw [hDenPtr, hNumPtr', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hm2c : (CaCtxFullAt L ctx st (ar.clearRetired.bump 160) cs ⋆
      AcbSlot num ⋆ AcbSlot denP ⋆ MemDom ar.retired ⋆
      AcbSlot res ⋆ CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R) m2 := by
    have hmCtx := hReA (ar.clearRetired.bump 160)
      (region (ar.bufPtr + BitVec.ofNat 64 ar.top) 160 ⋆ MemDom ar.retired ⋆
       AcbSlot res ⋆ CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R) m2 (by framecalc using hm2)
    have s0 : (region num 160 ⋆ (CaCtxFullAt L ctx st (ar.clearRetired.bump 160) cs ⋆
        MemDom ar.retired ⋆ AcbSlot res ⋆ CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R)) m2 := by
      rw [hNumPtr']; framecalc using hmCtx
    have s1 := region_split_left (a := num) (n1 := 80) (n2 := 80) (by omega) s0
    rw [← hDen'] at s1
    have c1 := sep_mono (P := region num 80) (P' := AcbSlot num) (fun _ h => region80_to_acbSlotC h)
      (by framecalc using s1 : (region num 80 ⋆ _) m2)
    have c2 :=
      sep_mono (P := region denP 80) (P' := AcbSlot denP) (fun _ h => region80_to_acbSlotC h)
      (by framecalc using c1 : (region denP 80 ⋆ _) m2)
    framecalc using c2
  have hAr160Wf : (ar.clearRetired.bump 160).Wf := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := ArenaState.Wf.clearRetired har
    dsimp only [ArenaState.clearRetired] at h1 h2 h3 h4 h5
    refine ⟨by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega, h2,
      by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega, h4, h5⟩
  have hFAddr : L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 =
      L.fieldsPtr + BitVec.ofNat 64 (96 * fi) := by
    rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, BitVec.mul_comm]
  -- Join block for OOM from either ca_eval_mpoly_from_cached call
  refine wp_join_group
    (fun _ mE => ∃ stE : PoolState, CaPoolStep st stE ∧
      (CaCtxFullAt L ctx stE (ar.clearRetired.bump 160) cs ⋆
       AcbSlot num ⋆ AcbSlot denP ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
       CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R) mE)
    (fun _ _ mE ⟨stE, hSE, hmE⟩ => by
      obtain ⟨hok, hmFin⟩ := release_160 (m := mE) har (by omega) hNumPtr' hDen'
        (by framecalc using hmE)
      wp_unfold; refine ⟨hok, ?_⟩
      have hRR : (R ⋆ (CaCtxFullAt L ctx stE ar cs ⋆ AcbSlot res))
          (storeMem mE i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
        sep_mono (P := CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R) (P' := R) (fun _ h => h.2)
          (by framecalc using hmFin)
      exact (hQ 0#64 stE (.indet, .indet) _ (Or.inl rfl) hSE).2 rfl (by framecalc using hRR))
    (fun JErr hErr => ?_)
  -- 1. ca_eval_mpoly_from_cached(ctx, num, &x->mq.num, f, prec)
  refine wp_call_spec hEvalMpoly ?_; dsimp only [vals, Arg.val]
  have hPreN : (CaCtxFullAt L ctx st (ar.clearRetired.bump 160) cs ⋆ AcbSlot num ⋆
      (fun mR => (FmpzMpolyReads st mR (xPtr + 64#64) Nx ∨
        ∃ xP fi' N' D', CaReadable L st cs mR xP (.mpolyQ fi' N' D') ∧
          ((xPtr + 64#64 = xP + 64#64 ∧ Nx = N') ∨ (xPtr + 64#64 = xP + 104#64 ∧ Nx = D'))) ∧
        (AcbSlot denP ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
         CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R) mR)) m2 := by
    have hsp : ((CaCtxFullAt L ctx st (ar.clearRetired.bump 160) cs ⋆ AcbSlot num) ⋆
        (AcbSlot denP ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
         CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R)) m2 := by framecalc using hm2c
    obtain ⟨mA, mB, rfl, hd, hA, hB⟩ := sep_iff.mp hsp
    have hRdB : CaReadable L st cs mB xPtr (.mpolyQ fi Nx Dx) := by
      obtain ⟨_, _, rfl, _, _, hRd, _⟩ := sep_iff.mp
        (by framecalc using hB : (_ ⋆ CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R) mB)
      exact CaReadable.mono_mem memSub_union_right hRd
    exact sep_iff.mpr ⟨mA, mB, rfl, hd, hA,
      ⟨Or.inr ⟨xPtr, fi, Nx, Dx, hRdB, Or.inl ⟨rfl, rfl⟩⟩, hB⟩⟩
  refine ⟨L, st, ar.clearRetired.bump 160, cs, Nx, fi, .mpoly es ideal iv sc vp, _,
    hst, hAr160Wf, hfi, hFAddr, hNxNv, hPreN,
    fun rc1 st1 vnum m3 _ hStep1 => ⟨fun _ hNumC hm3 => ?_, fun _ hm3 => ?_⟩⟩
  · -- 2. ca_eval_mpoly_from_cached(ctx, den, &x->mq.den, f, prec)
    wp_unfold; fbranch hbadN _hN; · exact absurd hbadN (by decide)
    refine wp_call_spec hEvalMpoly ?_; dsimp only [vals, Arg.val]
    have hPreD : (CaCtxFullAt L ctx st1 (ar.clearRetired.bump 160) cs ⋆ AcbSlot denP ⋆
        (fun mR => (FmpzMpolyReads st1 mR (xPtr + 104#64) Dx ∨
          ∃ xP fi' N' D', CaReadable L st1 cs mR xP (.mpolyQ fi' N' D') ∧
            ((xPtr + 104#64 = xP + 64#64 ∧ Dx = N') ∨ (xPtr + 104#64 = xP + 104#64 ∧ Dx = D'))) ∧
          (AcbAt st1 num vnum ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
           CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R) mR)) m3 := by
      have hsp : ((CaCtxFullAt L ctx st1 (ar.clearRetired.bump 160) cs ⋆ AcbSlot denP) ⋆
          (AcbAt st1 num vnum ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆
           CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R)) m3 := by framecalc using hm3
      obtain ⟨mA, mB, rfl, hd, hA, hB⟩ := sep_iff.mp hsp
      have hRdB : CaReadable L st1 cs mB xPtr (.mpolyQ fi Nx Dx) := by
        obtain ⟨_, _, rfl, _, _, hRd, _⟩ := sep_iff.mp
          (by framecalc using hB : (_ ⋆ CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R) mB)
        exact CaReadable.mono hStep1.2 (CaCtxState.Extends.refl cs)
          (CaReadable.mono_mem memSub_union_right hRd)
      exact sep_iff.mpr ⟨mA, mB, rfl, hd, hA,
        ⟨Or.inr ⟨xPtr, fi, Nx, Dx, hRdB, Or.inr ⟨rfl, rfl⟩⟩, hB⟩⟩
    refine ⟨L, st1, ar.clearRetired.bump 160, cs, Dx, fi, .mpoly es ideal iv sc vp, _,
      hStep1.1, hAr160Wf, hfi, hFAddr, hDxNv, hPreD,
      fun rc2 st2 vden m4 _ hStep2 => ⟨fun _ hDenC hm4 => ?_, fun _ hm4 => ?_⟩⟩
    · -- 3. acb_div(ctx->arb, res, num, den, prec)
      have hStep02 := CaPoolStep.trans hStep1 hStep2
      wp_unfold; fbranch hbadD _hD; · exact absurd hbadD (by decide)
      have hldArb4 := caCtxFullAt_load_arb (m := m4) (by framecalc using hm4)
      refine ⟨L.arbPtr, hldArb4, ?_⟩
      obtain ⟨FArb, hSpArb, hMonoArb, hReArb⟩ := caCtxFullAt_split_arb (by framecalc using hm4 :
        (CaCtxFullAt L ctx st2 (ar.clearRetired.bump 160) cs ⋆ _) m4)
      refine wp_call_spec hAcbDiv ?_; dsimp only [vals, Arg.val, CaDeps.acbDivSpec,
        CaDeps.acbBinCtxSpec]
      have hResNeNum : res ≠ num := acbSlot_ne_acbAt_ext (by framecalc using hm4 :
        (AcbSlot res ⋆ AcbAt st1 num vnum ⋆ _) m4)
      have hPreDiv : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st2 ⋆ AcbSlot res ⋆
          (fun mR => AcbReads st2 mR num vnum ∧ AcbReads st2 mR denP vden ∧
            (FArb st2 ⋆ AcbAt st1 num vnum ⋆ AcbAt st2 denP vden ⋆ MemDom ar.retired ⋆
             CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R) mR)) m4 := by
        have hsp : ((CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st2 ⋆ AcbSlot res) ⋆
            (FArb st2 ⋆ AcbAt st1 num vnum ⋆ AcbAt st2 denP vden ⋆ MemDom ar.retired ⋆
             CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R)) m4 := by framecalc using hSpArb
        obtain ⟨mA, mB, rfl, hd, hA, hB⟩ := sep_iff.mp hsp
        exact sep_iff.mpr ⟨mA, mB, rfl, hd, hA,
          ⟨AcbReads.mono hStep2.2
             (acbAt_to_acbReads (by framecalc using hB : (AcbAt st1 num vnum ⋆ _) mB)),
           acbAt_to_acbReads (by framecalc using hB : (AcbAt st2 denP vden ⋆ _) mB), hB⟩⟩
      refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st2, vnum, vden, _, hStep2.1,
        by simpa [hResNeNum] using hPreDiv, fun rc3 st3 vr m5 _ hStep3 =>
          ⟨fun _ hDivC _ hm5 => ?_, fun _ hm5 => ?_⟩⟩
      · have hF3 := sep_mono (P := FArb st2) (P' := FArb st3)
          (fun _ h => hMonoArb st2 st3 _ hStep3.2 h) (by framecalc using hm5 : (FArb st2 ⋆ _) m5)
        have hm5C := hReArb st3 _ m5 (by framecalc using hF3)
        have h1 := sep_mono (P := AcbAt st1 num vnum) (P' := AcbSlot num)
          (fun _ h => acbAt_to_acbSlot h) (by framecalc using hm5C : (AcbAt st1 num vnum ⋆ _) m5)
        have h2 := sep_mono (P := AcbAt st2 denP vden) (P' := AcbSlot denP)
          (fun _ h => acbAt_to_acbSlot h) (by framecalc using h1 : (AcbAt st2 denP vden ⋆ _) m5)
        obtain ⟨hok, hmFin⟩ := release_160 (m := m5) har (by omega) hNumPtr' hDen'
          (by framecalc using h2)
        wp_unfold; refine ⟨hok, ?_⟩
        have hRR : (R ⋆ (CaCtxFullAt L ctx st3 ar cs ⋆ AcbAt st3 res vr))
            (storeMem m5 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
          sep_mono (P := CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R) (P' := R) (fun _ h => h.2)
            (by framecalc using hmFin)
        refine (hQ 1#64 st3 vr _ (Or.inr rfl) (CaPoolStep.trans hStep02 hStep3)).1 rfl ?_
          (by framecalc using hRR)
        intro z hz
        simp only [caDen, CaCtxState.toRef, List.getElem?_map, hfi, Option.map_some] at hz
        split at hz
        · cases hz
        · rename_i hDenNe
          simp only [Option.some.injEq] at hz; subst hz
          rw [← cComplexDiv_eq_caComplexDiv]
          exact hDivC _ _ hNumC hDenC hDenNe
      · have hF3 := sep_mono (P := FArb st2) (P' := FArb st3)
          (fun _ h => hMonoArb st2 st3 _ hStep3.2 h) (by framecalc using hm5 : (FArb st2 ⋆ _) m5)
        have hm5C := hReArb st3 _ m5 (by framecalc using hF3)
        have h1 := sep_mono (P := AcbAt st1 num vnum) (P' := AcbSlot num)
          (fun _ h => acbAt_to_acbSlot h) (by framecalc using hm5C : (AcbAt st1 num vnum ⋆ _) m5)
        have h2 := sep_mono (P := AcbAt st2 denP vden) (P' := AcbSlot denP)
          (fun _ h => acbAt_to_acbSlot h) (by framecalc using h1 : (AcbAt st2 denP vden ⋆ _) m5)
        obtain ⟨hok, hmFin⟩ := release_160 (m := m5) har (by omega) hNumPtr' hDen'
          (by framecalc using h2)
        wp_unfold; refine ⟨hok, ?_⟩
        have hRR : (R ⋆ (CaCtxFullAt L ctx st3 ar cs ⋆ AcbSlot res))
            (storeMem m5 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
          sep_mono (P := CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R) (P' := R) (fun _ h => h.2)
            (by framecalc using hmFin)
        exact (hQ 0#64 st3 (.indet, .indet) _ (Or.inl rfl)
          (CaPoolStep.trans hStep02 hStep3)).2 rfl (by framecalc using hRR)
    · wp_unfold; fbranch _hD hbadD
      · have h1 := sep_mono (P := AcbAt st1 num vnum) (P' := AcbSlot num)
          (fun _ h => acbAt_to_acbSlot h) (by framecalc using hm4 : (AcbAt st1 num vnum ⋆ _) m4)
        exact hErr () m4 ⟨st2, CaPoolStep.trans hStep1 hStep2, by framecalc using h1⟩
      · exact absurd rfl hbadD
  · wp_unfold; fbranch _hN hbadN
    · exact hErr () m3 ⟨st1, hStep1, by framecalc using hm3⟩
    · exact absurd rfl hbadN



theorem ca_eval_ca_from_cached_wp (Γ : Env)
    (hAcbIndet : Γ.Has "acb_indeterminate" CaDeps.acbIndetSpec)
    (hAcbSetFmpq : Γ.Has "acb_set_fmpq" CaDeps.acbSetFmpqCtxSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hEvalZPoly : Γ.Has "ca_eval_fmpz_poly_acb" caEvalFmpzPolyAcbFullSpec)
    (hArbSetZ : Γ.Has "arb_set_fmpz" CaDeps.arbSetFmpzSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hAcbDiv : Γ.Has "acb_div" CaDeps.acbDivSpec)
    (hEvalMpoly : Γ.Has "ca_eval_mpoly_from_cached" caEvalMpolyFromCachedFullSpec) :
    ∀ xs m Q X, caEvalCaFromCachedFullSpec xs m Q X →
      Func.wp Γ ca_eval_ca_from_cached.body xs m Q X := by
  rintro ⟨ctx, res, xPtr, prec, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hxwf, hm, hQ⟩
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ (AcbSlot res ⋆ CaReadPre L st cs xPtr x R)) m)).1
  have hCaR0 : CaReads st m xPtr x := by
    have hsp : (CaCtxFullAt L ctx st ar cs ⋆
        CaReadPre L st cs xPtr x (AcbSlot res ⋆ R)) m := by
      have h0 : (CaCtxFullAt L ctx st ar cs ⋆ (AcbSlot res ⋆ CaReadPre L st cs xPtr x R)) m := by
        framecalc using hm
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
      obtain ⟨mA, mB, rfl, hdAB, hA, hRd, hR⟩ := sep_iff.mp h2
      exact sep_iff.mpr ⟨m1, mA.union mB, rfl, hd, h1,
        ⟨CaReadable.mono_mem memSub_union_right hRd, sep_iff.mpr ⟨mA, mB, rfl, hdAB, hA, hR⟩⟩⟩
    exact caReadable_to_caReads_full hsp
  dsimp only [Func.wp, ca_eval_ca_from_cached, ca_eval_ca_from_cached_body]
  cases x with
  | special tag =>
    obtain ⟨_, hldSp, _⟩ := hCaR0
    have hTagNz : BitVec.ofNat 64 tag ≠ 0#64 := by
      intro h; have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxwf.2] at h1
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      have : 0 < tag := hxwf.1; omega
    wp_unfold; refine ⟨BitVec.ofNat 64 tag, hldSp, ?_⟩
    fbranch _h hbad
    · refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
      have hPre : (AcbSlot res ⋆ (CaCtxFullAt L ctx st ar cs ⋆ R)) m := by
        have h1 := sep_mono (P := CaReadPre L st cs xPtr (.special tag) R) (P' := R)
          (fun _ h => h.2) (by framecalc using hm : (CaReadPre L st cs xPtr (.special tag) R ⋆ _) m)
        framecalc using h1
      refine ⟨st, CaCtxFullAt L ctx st ar cs ⋆ R, hst, hPre, fun m' hm' => ?_⟩
      wp_unfold
      exact (hQ 1#64 st (.indet, .indet) m' (Or.inr rfl) (CaPoolStep.refl hst)).1 rfl
        (fun _ h => by simp [caDen] at h) (by framecalc using hm')
    · exact absurd hbad hTagNz
  | rat q =>
    obtain ⟨hldFi, hldSp, hBrR⟩ := hCaR0
    have hldFields := caCtxFullAt_load_fields (by framecalc using hm :
      (CaCtxFullAt L ctx st ar cs ⋆ (AcbSlot res ⋆ CaReadPre L st cs xPtr (.rat q) R)) m)
    have h0Lt : 0 < cs.fields.length := by
      cases h : cs.fields with
      | nil => have := hctxWf.2.2.2.2.1; rw [h] at this; cases this
      | cons _ _ => exact Nat.zero_lt_succ _
    have hldKind0 : loadVal m i64 (L.fieldsPtr + 0#64 * 96#64) = some 0#64 := by
      have h := caCtxFullAt_load_field_kind (fi := 0) h0Lt
        (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
      have h0eq : cs.fields[0]'h0Lt = .qq :=
        Option.some.inj ((List.getElem?_eq_getElem h0Lt).symm.trans hctxWf.2.2.2.2.1)
      simpa [h0eq, caFieldKindBv] using h
    have hldArb := caCtxFullAt_load_arb (by framecalc using hm :
      (CaCtxFullAt L ctx st ar cs ⋆ (AcbSlot res ⋆ CaReadPre L st cs xPtr (.rat q) R)) m)
    wp_unfold; refine ⟨0#64, hldSp, ?_⟩
    fbranch hbad _h; · exact absurd hbad (by decide)
    refine ⟨L.fieldsPtr, hldFields, 0#64, hldFi, 0#64, hldKind0, ?_⟩
    fbranch _h0 hbad0
    · refine ⟨L.arbPtr, hldArb, ?_⟩
      obtain ⟨FArb, hSpArb, hMonoArb, _, hRdArb, hReArb⟩ :=
        caCtxFullAt_split_arb_ext (by framecalc using hm :
        (CaCtxFullAt L ctx st ar cs ⋆ (AcbSlot res ⋆ CaReadPre L st cs xPtr (.rat q) R)) m)
      refine wp_call_spec hAcbSetFmpq ?_; dsimp only [vals, Arg.val]
      have hPreQ : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st ⋆ AcbSlot res ⋆
          (fun mR => BigRatReads st mR (xPtr + 16#64) q ∧ (FArb st ⋆ R) mR)) m := by
        have hsp : ((CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st ⋆ AcbSlot res) ⋆
            (FArb st ⋆ CaReadPre L st cs xPtr (.rat q) R)) m := by framecalc using hSpArb
        obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
        have hBr2 : BigRatReads st m2 (xPtr + 16#64) q :=
          (hRdArb st xPtr (.rat q) emp R m2 (by framecalc using h2)).2.2
        have h2R : (FArb st ⋆ R) m2 := by
          have h0 := sep_mono (P := CaReadPre L st cs xPtr (.rat q) R) (P' := R) (fun _ h => h.2)
            (by framecalc using h2 : (CaReadPre L st cs xPtr (.rat q) R ⋆ _) m2)
          framecalc using h0
        exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ⟨hBr2, h2R⟩⟩
      refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st, q, FArb st ⋆ R, hst, hPreQ,
        fun rc st' vr m' hrc hStep => ⟨fun _ hCont hm' => ?_, fun _ hm' => ?_⟩⟩
      · have hF2 :=
          sep_mono (P := FArb st) (P' := FArb st') (fun _ h => hMonoArb st st' _ hStep.2 h)
          (by framecalc using hm' : (FArb st ⋆ _) m')
        have hmC := hReArb st' (AcbAt st' res vr ⋆ R) m' (by framecalc using hF2)
        refine (hQ 1#64 st' vr m' (Or.inr rfl) hStep).1 rfl ?_ (by framecalc using hmC)
        intro z hz; simp only [caDen, Option.some.injEq] at hz; subst hz; exact hCont
      · have hF2 :=
          sep_mono (P := FArb st) (P' := FArb st') (fun _ h => hMonoArb st st' _ hStep.2 h)
          (by framecalc using hm' : (FArb st ⋆ _) m')
        have hmC := hReArb st' (AcbSlot res ⋆ R) m' (by framecalc using hF2)
        exact (hQ 0#64 st' (.indet, .indet) m' (Or.inl rfl) hStep).2 rfl (by framecalc using hmC)
    · exact absurd rfl hbad0
  | nf fi poly =>
    exact ca_eval_ca_from_cached_wp_nf Γ hAlloc hEvalZPoly hArbSetZ hArbZero hAcbDiv
      hst har hxwf hctxWf hm hCaR0 hQ
  | mpolyQ fi Nx Dx =>
    exact ca_eval_ca_from_cached_wp_mpolyQ Γ hAlloc hAcbDiv hEvalMpoly
      hst har hxwf hm hCaR0 hQ

#assert_std3 ca_eval_ca_from_cached_wp


/-! ## 29. `ca_eval_acb_wp` (Fn 29) -/

private theorem caCtxFullAt_load_field_len {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} {f : CaFieldEntry}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfi : cs.fields[fi]? = some f)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 8#64) =
      some (BitVec.ofNat 64 f.extIdxs.length) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  have hlt : fi < cs.fields.length := by
    cases h : decide (fi < cs.fields.length)
    · rw [List.getElem?_eq_none (by simp at h; omega)] at hfi; cases hfi
    · simpa using h
  have hfeq : cs.fields[fi]'hlt = f :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hfi)
  obtain ⟨_, hsp, _, _⟩ := caFieldArrayAt_split_idx hlt
    (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  rw [hfeq] at hsp
  exact caFieldFullAt_load_len (m := m) (by framecalc using hsp)

theorem ca_eval_acb_wp (Γ : Env)
    (hAcbIndet : Γ.Has "acb_indeterminate" CaDeps.acbIndetSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hEvalExt : Γ.Has "ca_field_eval_ext_acb" caFieldEvalExtAcbFullSpec)
    (hEvalCached : Γ.Has "ca_eval_ca_from_cached" caEvalCaFromCachedFullSpec) :
    ∀ xs m Q X, caEvalAcbFullSpec xs m Q X →
      Func.wp Γ ca_eval_acb.body xs m Q X := by
  rintro ⟨ctx, res, xPtr, prec, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hxwf, hm, hQ⟩
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ (AcbSlot res ⋆ CaReadPre L st cs xPtr x R)) m)).1
  have hCaR0 : CaReads st m xPtr x := by
    have h0 : (CaCtxFullAt L ctx st ar cs ⋆ (AcbSlot res ⋆ CaReadPre L st cs xPtr x R)) m := by
      framecalc using hm
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
    obtain ⟨mA, mB, rfl, hdAB, hA, hRd, hR⟩ := sep_iff.mp h2
    exact caReadable_to_caReads_full (sep_iff.mpr ⟨m1, mA.union mB, rfl, hd, h1,
      ⟨CaReadable.mono_mem memSub_union_right hRd, sep_iff.mpr ⟨mA, mB, rfl, hdAB, hA, hR⟩⟩⟩)
  dsimp only [Func.wp, ca_eval_acb, ca_eval_acb_body]
  cases hx : x with
  | special tag =>
    rw [hx] at hxwf hm hQ hCaR0
    obtain ⟨_, hldSp, _⟩ := hCaR0
    have hTagNz : BitVec.ofNat 64 tag ≠ 0#64 := by
      intro h; have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxwf.2] at h1
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      have : 0 < tag := hxwf.1; omega
    wp_unfold; refine ⟨BitVec.ofNat 64 tag, hldSp, ?_⟩
    fbranch _h hbad
    · refine wp_call_spec hAcbIndet ?_; dsimp only [vals, Arg.val]
      have hPre : (AcbSlot res ⋆ (CaCtxFullAt L ctx st ar cs ⋆ R)) m := by
        have h1 := sep_mono (P := CaReadPre L st cs xPtr (.special tag) R) (P' := R)
          (fun _ h => h.2) (by framecalc using hm : (CaReadPre L st cs xPtr (.special tag) R ⋆ _) m)
        framecalc using h1
      refine ⟨st, CaCtxFullAt L ctx st ar cs ⋆ R, hst, hPre, fun m' hm' => ?_⟩
      wp_unfold
      exact (hQ 1#64 st cs (.indet, .indet) m' (Or.inr rfl) (CaStep.refl cs hst har)).1 rfl
        (fun _ h => by simp [caDen] at h) (by framecalc using hm')
    · exact absurd hbad hTagNz
  | rat q =>
    rw [hx] at hxwf hm hQ hCaR0
    obtain ⟨hldFi, hldSp, _⟩ := hCaR0
    have hldFields := caCtxFullAt_load_fields (by framecalc using hm :
      (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    have h0Lt : 0 < cs.fields.length := by
      cases h : cs.fields with
      | nil => have := hctxWf.2.2.2.2.1; rw [h] at this; cases this
      | cons _ _ => exact Nat.zero_lt_succ _
    have hldKind0 : loadVal m i64 (L.fieldsPtr + 0#64 * 96#64) = some 0#64 := by
      have h := caCtxFullAt_load_field_kind (fi := 0) h0Lt
        (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
      have h0eq : cs.fields[0]'h0Lt = .qq :=
        Option.some.inj ((List.getElem?_eq_getElem h0Lt).symm.trans hctxWf.2.2.2.2.1)
      simpa [h0eq, caFieldKindBv] using h
    wp_unfold; refine ⟨0#64, hldSp, ?_⟩
    fbranch hbad _h; · exact absurd hbad (by decide)
    refine ⟨L.fieldsPtr, hldFields, 0#64, hldFi, ?_⟩
    refine wp_join_group
      (fun _ mJ => (CaCtxFullAt L ctx st ar cs ⋆ AcbSlot res ⋆
        CaReadPre L st cs xPtr (.rat q) R) mJ)
      (fun _ _ mJ hmJ => by
        refine wp_call_spec hEvalCached ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st, ar, cs, .rat q, R, hst, har, trivial, hmJ,
          fun rc st' vr m' hrc hStep => ⟨fun _ hC hm' =>
            (hQ 1#64 st' cs vr m' (Or.inr rfl) (CaStep.of_pool hStep har)).1 rfl hC hm',
          fun _ hm' =>
            (hQ 0#64 st' cs (.indet, .indet) m' (Or.inl rfl) (CaStep.of_pool hStep har)).2 rfl
              hm'⟩⟩)
      (fun J hJ => ?_)
    wp_unfold; refine ⟨0#64, hldKind0, ?_⟩
    fbranch hbad0 _h0; · exact absurd rfl hbad0
    exact hJ () m hm
  | nf fi poly | mpolyQ fi Nx Dx =>
    -- Both nf and mpolyQ have f != .qq and 0 < f.extIdxs.length
    have hFInfo : ∃ f : CaFieldEntry, cs.fields[fi]? = some f ∧ caFieldKindBv f ≠ 0#64 ∧
        0 < f.extIdxs.length ∧ f.extIdxs.length < 2 ^ 64 ∧
        loadVal m i64 xPtr = some (BitVec.ofNat 64 fi) ∧
        loadVal m i64 (xPtr + 8#64) = some 0#64 := by
      first
      | (rw [hx] at hxwf hCaR0; obtain ⟨_, ⟨eIdx, nfMod, hfi⟩, _⟩ := hxwf
         exact
           ⟨.nf eIdx nfMod, hfi, by dsimp [caFieldKindBv]; decide, by simp [CaFieldEntry.extIdxs],
           by simp [CaFieldEntry.extIdxs], hCaR0.1, hCaR0.2.1⟩)
      | (rw [hx] at hxwf hCaR0; obtain ⟨es, ideal, iv, sc, vp, hfi, _, _, _, _, _⟩ := hxwf
         have hfWf := hctxWf.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hfi)
         exact ⟨.mpoly es ideal iv sc vp, hfi, by dsimp [caFieldKindBv]; decide, hfWf.2.2.2.2.2.2.1,
           by have := hfWf.2.2.1; simp [CaFieldEntry.extIdxs]; omega, hCaR0.1, hCaR0.2.1⟩)
    obtain ⟨f, hfi, hKindNe, hLenPos, hLenLt64, hldFi, hldSp⟩ := hFInfo
    have hfiLt : fi < cs.fields.length := by
      cases h : decide (fi < cs.fields.length)
      · rw [List.getElem?_eq_none (by simp at h; omega)] at hfi; cases hfi
      · simpa using h
    have hFAddr : L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 =
        L.fieldsPtr + BitVec.ofNat 64 (96 * fi) := by
      rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, BitVec.mul_comm]
    have hldFields := caCtxFullAt_load_fields (by framecalc using hm :
      (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    have hldKind : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) =
        some (caFieldKindBv f) := by
      have h := caCtxFullAt_load_field_kind (fi := fi) hfiLt
        (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
      have hfeq : cs.fields[fi]'hfiLt = f :=
        Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hfi)
      rw [hfeq] at h; simpa [hFAddr] using h
    have hldFLen : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 8#64) =
        some (BitVec.ofNat 64 f.extIdxs.length) := by
      simpa [hFAddr] using caCtxFullAt_load_field_len (m := m) hfi (by framecalc using hm)
    obtain ⟨extPtr, hldExtPtr0, _, hldExtIdx0⟩ :=
      caCtxFullAt_load_field_extIdx (m := m) hfi (by framecalc using hm)
    have hldExtPtr : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 16#64) =
        some extPtr := by simpa [hFAddr] using hldExtPtr0
    have hLenNat : (BitVec.ofNat 64 f.extIdxs.length).toNat = f.extIdxs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt64]
    wp_unfold; refine ⟨0#64, hldSp, ?_⟩
    fbranch hbad _h; · exact absurd hbad (by decide)
    refine ⟨L.fieldsPtr, hldFields, BitVec.ofNat 64 fi, hldFi, ?_⟩
    refine wp_join_group
      (fun _ mJ => ∃ (stJ : PoolState) (csJ : CaCtxState),
        CaStep st stJ ar ar cs csJ ∧
        (CaCtxFullAt L ctx stJ ar csJ ⋆ AcbSlot res ⋆ CaReadPre L stJ csJ xPtr x R) mJ)
      (fun _ _ mJ ⟨stJ, csJ, hStepJ, hmJ⟩ => by
        refine wp_call_spec hEvalCached ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stJ, ar, csJ, x, R, hStepJ.1, har, caElemWf_mono_ctx hStepJ.2.2.2.2.1 hxwf, hmJ,
          fun rc st' vr m' hrc hStep => ⟨fun _ hC hm' =>
            (hQ 1#64 st' csJ vr m' (Or.inr rfl)
              (CaStep.trans hStepJ (CaStep.of_pool hStep har))).1 rfl hC hm',
          fun _ hm' =>
            (hQ 0#64 st' csJ (.indet, .indet) m' (Or.inl rfl)
              (CaStep.trans hStepJ (CaStep.of_pool hStep har))).2 rfl hm'⟩⟩)
      (fun JAfter hAfter => ?_)
    wp_unfold; refine ⟨caFieldKindBv f, hldKind, ?_⟩
    fbranch _hK hbadK
    · refine ⟨BitVec.ofNat 64 f.extIdxs.length, hldFLen, ?_⟩
      fbranch _hL hbadL
      · fwhile_vars (μ := fun _me k => f.extIdxs.length - k.toNat)
          (inv := fun _me k ml => m = ml ∧ k.toNat ≤ f.extIdxs.length)
        · rintro ⟨rfl, hkle⟩
          wp_unfold; refine ⟨BitVec.ofNat 64 f.extIdxs.length, hldFLen, ?_⟩
          fbranch hklt hkge
          · rw [hLenNat] at hklt
            have hldK : loadVal m i64 (extPtr + k * 8#64) =
                some (BitVec.ofNat 64 (f.extIdxs[k.toNat]'hklt)) := by
              simpa [bv64_ofNat_toNat_eq] using hldExtIdx0 k.toNat hklt
            have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
            refine wp_join_group (fun _ ml => m = ml)
              (fun _ mv ml hmlEq => by
                subst hmlEq; wp_unfold; exact hBack mv.fst (k + 1#64) m (by omega) ⟨rfl, by omega⟩)
              (fun Jm hJm => ?_)
            wp_unfold
            refine ⟨extPtr, hldExtPtr, BitVec.ofNat 64 (f.extIdxs[k.toNat]'hklt), hldK, ?_⟩
            fbranch _hgt _hle
            · refine ⟨extPtr, hldExtPtr, BitVec.ofNat 64 (f.extIdxs[k.toNat]'hklt), hldK, ?_⟩
              exact hJm (BitVec.ofNat 64 (f.extIdxs[k.toNat]'hklt), ()) m rfl
            · exact hJm (_me, ()) m rfl
          · have hldPoly := caCtxFullAt_load_poly (by framecalc using hm :
              (CaCtxFullAt L ctx st ar cs ⋆ _) m)
            have hldArena := caCtxFullAt_load_arena (by framecalc using hm :
              (CaCtxFullAt L ctx st ar cs ⋆ _) m)
            obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (by framecalc using hm :
              (CaCtxFullAt L ctx st ar cs ⋆ _) m)
            have hldTop : loadVal m i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
              unfold FlintArenaAt at hSpA; exact loadVal_cell64 (by framecalc using hSpA)
            have hmEnter : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 0) ⋆
                region (ar.bufPtr + BitVec.ofNat 64 ar.top) 0 ⋆ MemDom ar.retired ⋆
                (FA ⋆ AcbSlot res ⋆ CaReadPre L st cs xPtr x R)) m := by
              have h1 :=
                arena_enter_frame (by framecalc using hSpA : (FlintArenaAt L.arenaPtr ar ⋆ _) m)
              have hb0 : ar.clearRetired.bump 0 = ar.clearRetired := by
                simp [ArenaState.bump, ArenaState.clearRetired]
              rw [hb0, region_zero]; framecalc using h1
            refine ⟨L.polyPtr, hldPoly, L.arenaPtr, hldArena, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
            refine arena_alloc_step_used (sz := 80) hAlloc har (Nat.zero_le _) rfl (by omega) rfl
              (by omega) hmEnter ?_
            intro dum k1 m1 hk1 hk18 hDum hm1
            wp_unfold; fbranch hDumZ hDumNe
            · rcases hDum with ⟨_, rfl⟩ | ⟨_, hne, _⟩
              · have hb0 : ar.clearRetired.bump 0 = ar.clearRetired := by
                  simp [ArenaState.bump, ArenaState.clearRetired]
                rw [hb0, region_zero] at hm1
                have hm1A : (FlintArenaAt L.arenaPtr ar ⋆
                    (FA ⋆ AcbSlot res ⋆ CaReadPre L st cs xPtr x R)) m1 := by
                  unfold FlintArenaAt at hm1 ⊢; dsimp only [ArenaState.clearRetired] at hm1
                  rw [memDom_empty] at hm1; framecalc using hm1
                have hm1C := hReA ar _ m1 (by framecalc using hm1A)
                have hRR : (R ⋆ (CaCtxFullAt L ctx st ar cs ⋆ AcbSlot res)) m1 :=
                  sep_mono (P := CaReadPre L st cs xPtr x R) (P' := R) (fun _ h => h.2)
                    (by framecalc using hm1C)
                exact
                  (hQ 0#64 st cs (.indet, .indet) m1 (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
                  (by framecalc using hRR)
              · exact absurd hDumZ hne
            · rcases hDum with ⟨h0, _⟩ | ⟨hDumPtr, _, rfl⟩
              · exact absurd h0 hDumNe
              have hDumPtr' : dum = ar.bufPtr + BitVec.ofNat 64 ar.top := by simpa using hDumPtr
              have hAr80Wf : (ar.clearRetired.bump 80).Wf := by
                obtain ⟨h1, h2, h3, h4, h5⟩ := ArenaState.Wf.clearRetired har
                dsimp only [ArenaState.clearRetired] at h1 h2 h3 h4 h5
                refine ⟨by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega, h2,
                  by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega, h4, h5⟩
              have hm1C : (CaCtxFullAt L ctx st (ar.clearRetired.bump 80) cs ⋆ AcbSlot dum ⋆
                  (MemDom ar.retired ⋆ AcbSlot res ⋆ CaReadPre L st cs xPtr x R)) m1 := by
                have h0 := hReA (ar.clearRetired.bump 80)
                  (region (ar.bufPtr + BitVec.ofNat 64 ar.top) 80 ⋆ MemDom ar.retired ⋆
                   AcbSlot res ⋆ CaReadPre L st cs xPtr x R) m1 (by framecalc using hm1)
                rw [← hDumPtr'] at h0
                have h1 := sep_mono (P := region dum 80) (P' := AcbSlot dum)
                  (fun _ h => region80_to_acbSlotC h)
                    (by framecalc using h0 : (region dum 80 ⋆ _) m1)
                framecalc using h1
              refine wp_call_spec hEvalExt ?_; dsimp only [vals, Arg.val]
              refine ⟨L, st, ar.clearRetired.bump 80, cs, _, hst, hAr80Wf, hm1C,
                fun rc1 st1 cs1 vdum m2 _ hStep1 => ⟨fun _ _ hm2 => ?_, fun _ hm2 => ?_⟩⟩
              · have hD2 := sep_mono (P := AcbAt st1 dum vdum) (P' := region dum 80)
                  (fun _ h => acbAt_to_region80 h)
                    (by framecalc using hm2 : (AcbAt st1 dum vdum ⋆ _) m2)
                obtain ⟨hok, hm3⟩ := caCtxFullAt_release_region (m := m2) har (by omega) rfl
                  (by rw [← hDumPtr']; framecalc using hD2)
                wp_unfold; refine ⟨hok, ?_⟩
                fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
                have hRd1 :
                  (CaReadPre L st1 cs1 xPtr x R ⋆ (CaCtxFullAt L ctx st1 ar cs1 ⋆ AcbSlot res))
                    (storeMem m2 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
                  sep_mono (P := CaReadPre L st cs xPtr x R)
                    (P' := CaReadPre L st1 cs1 xPtr x R)
                    (fun _ h => ⟨CaReadable.mono hStep1.2.1 hStep1.2.2.2.2.1 h.1, h.2⟩)
                    (by framecalc using hm3)
                exact hAfter () _ ⟨st1, cs1,
                  ⟨hStep1.1, hStep1.2.1, har, ArenaState.Extends.refl ar,
                   hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩,
                  by framecalc using hRd1⟩
              · have hD2 := sep_mono (P := AcbSlot dum) (P' := region dum 80)
                  (fun _ h => acbSlot_to_region80C h)
                  (by framecalc using hm2 : (AcbSlot dum ⋆ _) m2)
                obtain ⟨hok, hm3⟩ := caCtxFullAt_release_region (m := m2) har (by omega) rfl
                  (by rw [← hDumPtr']; framecalc using hD2)
                wp_unfold; refine ⟨hok, ?_⟩
                fbranch _h0 hbad0
                · have hRR : (R ⋆ (CaCtxFullAt L ctx st1 ar cs1 ⋆ AcbSlot res))
                      (storeMem m2 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) :=
                    sep_mono (P := CaReadPre L st cs xPtr x R) (P' := R) (fun _ h => h.2)
                      (by framecalc using hm3)
                  exact (hQ 0#64 st1 cs1 (.indet, .indet) _ (Or.inl rfl)
                    ⟨hStep1.1, hStep1.2.1, har, ArenaState.Extends.refl ar,
                     hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩).2 rfl
                    (by framecalc using hRR)
                · exact absurd rfl hbad0
        · wp_unfold; exact hJ 0#64 0#64 m ⟨rfl, Nat.zero_le _⟩
      · have h0 : (0 : BitVec 64).toNat = 0 := rfl; rw [hLenNat] at hbadL; omega
    · exact absurd hbadK hKindNe

#assert_std3 ca_eval_acb_wp

end

end LeanQbe.T.Examples.Flint.Proofs
