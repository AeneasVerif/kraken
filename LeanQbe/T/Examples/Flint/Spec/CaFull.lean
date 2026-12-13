/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Flint.Spec.CaDeps

/-!
# Full FrameCalc WP Specifications for All 107 Calcium Functions (`Spec/CaFull.lean`)
Arch-free, exit-insensitive (`Spec.XFree`), unbudgeted separation-logic contracts matching
`flintCaField_fns ++ flintCa_fns ++ flintCaPoly_fns ++ flintCaMat_fns` (`29 + 57 + 8 + 13 = 107`
functions) verbatim, cleanly decoupled from in-flight upstream modules via `Spec/CaDeps.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 4. `CaField` Function Contracts (`1`–`29`, Exact `flintCaField_fns` Order) -/

def caFieldArenaAllocSpec : Spec [i64, i64] [i64] := fmpzPolyArenaAllocSpec
def caInitFullSpec : Spec [i64] [] := fun (xPtr, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (CaHdrSlot xPtr ⋆ R) m ∧ ∀ m', (CaInitAt st xPtr ⋆ R) m' → Q () m'
def caCopyStructNormalSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, dstPtr, srcPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs dstPtr srcPtr x R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaFullAt st dstPtr x ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaFullSlot dstPtr ⋆ R) m' → Q (0#64, ()) m')
def caCopyStructFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, dstPtr, srcPtr, ()) m Q X =>
  caCopyStructNormalSpec (ctxPtr, dstPtr, srcPtr, ()) m Q X ∨
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧
    (CaCtxCoreAt L ctxPtr st ar cs 0 1 ⋆ CaUnaryPre L st cs dstPtr srcPtr x R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (CaCtxCoreAt L ctxPtr st ar' cs 0 1 ⋆ CaFullAt st dstPtr x ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxCoreAt L ctxPtr st ar' cs 0 1 ⋆ CaFullSlot dstPtr ⋆ R) m' →
        Q (0#64, ()) m')
def caStructuralEqualFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, aPtr, bPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (xa xb : CaElemRef)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ CaElemWf cs xa ∧ CaElemWf cs xb ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaReadPairPre L st cs aPtr bPtr xa xb R) m ∧
    ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 → xa = xb) → Q (rc, ()) m
def CaCtxBufsAt (p : BitVec 64) (L : CaCtxLayout) : Mem 64 → Prop :=
  cell64 p L.extsPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 L.extCap) ⋆
  cell64 (p + 16#64) L.fieldsPtr ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 L.fieldCap) ⋆
  cell64 (p + 32#64) L.argsPtr ⋆ cell64 (p + 40#64) (BitVec.ofNat 64 L.argCap)
def CaCtxState.init : CaCtxState := ⟨[], [.qq], [], 4096#64, 8#64, 0#64, fun _ => ∅⟩
def caCtxInitFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, polyPtr, arbPtr, qctxPtr, bufsPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (R : Mem 64 → Prop),
      L.polyPtr = polyPtr ∧ L.arbPtr = arbPtr ∧ L.qctxPtr = qctxPtr ∧ st.Wf ∧ ar.Wf ∧ L.Wf ∧
      (region ctxPtr 120 ⋆ CaCtxBufsAt bufsPtr L ⋆
       CaQqbarCtxPtrs qctxPtr polyPtr arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       region L.extsPtr (224 * L.extCap) ⋆ region L.fieldsPtr (96 * L.fieldCap) ⋆
       region L.argsPtr (144 * L.argCap) ⋆ R) m ∧
      ∀ m', (CaCtxFullAt L ctxPtr st ar CaCtxState.init ⋆ CaCtxBufsAt bufsPtr L ⋆ R) m' →
        Q (1#64, ()) m'
def caCtxSetOptionFullSpec : Spec [i64, i64, i64] [] := fun (ctxPtr, opt, val, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m ∧ let cs' : CaCtxState :=
      if opt = 0#64 then { cs with vietaLim := val }
      else if opt = 1#64 then { cs with precLim := val }
      else if opt = 2#64 then { cs with trigForm := val }
      else cs
    ∀ m', (CaCtxFullAt L ctxPtr st ar cs' ⋆ R) m' → Q () m'
def caExtCopyQqbarFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (arenaPtr, dstPtr, srcPtr, ()) m Q _ =>
    ∃ (st : PoolState) (ar : ArenaState) (P : FmpzPoly) (z : CComplex) (enc : AcbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 2 ≤ P.length ∧ evalZPolyC P z = (0, 0) ∧ CaQqbarQSep P z enc ∧
      (FlintArenaAt arenaPtr ar ⋆ QqbarHdrSlot dstPtr ⋆
       (fun mR => FmpzPolyReads st mR srcPtr P ∧ AcbReads st mR (srcPtr + 24#64) enc ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
        (rc = 1#64 → (FlintArenaAt arenaPtr ar' ⋆ FmpzPolyAt st dstPtr P ⋆
          AcbAt st (dstPtr + 24#64) enc ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (FlintArenaAt arenaPtr ar' ⋆ QqbarSlot dstPtr ⋆ R) m' → Q (0#64, ()) m')
def caCtxExtFindOrAddConstFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, idxOut, kind, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (wOld : BitVec 64)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (kind = 1#64 ∨ kind = 2#64) ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ cell64 idxOut wOld ⋆ R) m ∧
      let kRef : CaExtKind := if kind = 1#64 then .constPi else .constLog2
      ∀ (rc : BitVec 64) (cs' : CaCtxState) (idx : Nat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st ar ar cs cs' →
        (rc = 1#64 → (∃ e, cs'.exts[idx]? = some e ∧ e.kind = kRef) →
          (CaCtxFullAt L ctxPtr st ar cs' ⋆ cell64 idxOut (BitVec.ofNat 64 idx) ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st ar cs ⋆ cell64 idxOut wOld ⋆ R) m' → Q (0#64, ()) m')
def caCtxExtFindOrAddQqbarFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, idxOut, qPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (wOld : BitVec 64)
      (P : FmpzPoly) (z : CComplex) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ cell64 idxOut wOld ⋆ CaDeps.QqbarQSepAt st qPtr P z ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (idx : Nat)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → cs.Extends cs' →
        (cs.LogNonzero → cs'.LogNonzero) → (cs.CanonQuad → ((P = [1, 0, 1] → z = (0, 1)) ∧
           (∀ d : Int, 0 < d → P = [-d, 0, 1] → z = (cSqrt (CReal.ofRat (d : Rat)), 0))) →
          cs'.CanonQuad) → (rc = 1#64 → (∃ e, cs'.exts[idx]? = some e ∧ e.kind = .qqbar P z) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ cell64 idxOut (BitVec.ofNat 64 idx) ⋆
           CaDeps.QqbarQSepAt st' qPtr P z ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ cell64 idxOut wOld ⋆
           CaDeps.QqbarQSepAt st' qPtr P z ⋆ R) m' → Q (0#64, ()) m')
def caCtxExtFindOrAddUnaryFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, idxOut, kind, argPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (wOld : BitVec 64)
      (arg : CaElemRef) (zArg : CComplex) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (kind = 3#64 ∨ kind = 4#64 ∨ kind = 5#64) ∧
      CaElemWf cs arg ∧ caFieldScale cs (caElemFieldIdx arg) = 1 ∧
      caDen cs.toRef arg = some zArg ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ cell64 idxOut wOld ⋆ CaReadPre L st cs argPtr arg R) m ∧
      let kRef : CaExtKind :=
        if kind = 3#64 then .expOf zArg else if kind = 4#64 then .logOf zArg else .sqrtOf zArg
      ∀ (rc : BitVec 64) (ar' : ArenaState) (cs' : CaCtxState) (idx : Nat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → cs.Extends cs' →
        (cs.CanonQuad → cs'.CanonQuad) →
        (cs.LogNonzero → (kind = 4#64 → zArg ≠ (0, 0)) → cs'.LogNonzero) →
        (rc = 1#64 → (∃ e, cs'.exts[idx]? = some e ∧ e.kind = kRef) →
          (CaCtxFullAt L ctxPtr st ar' cs' ⋆ cell64 idxOut (BitVec.ofNat 64 idx) ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st ar' cs' ⋆ cell64 idxOut wOld ⋆ R) m' →
            Q (0#64, ()) m')
def caCtxFieldQqFullSpec : Spec [i64] [i64] := fun (ctxPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m ∧ Q (0#64, ()) m
def caCtxFieldNfFromExtFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, fidxOut, extIdx, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (wOld : BitVec 64)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ cell64 fidxOut wOld ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (fi : Nat)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → cs'.exts = cs.exts →
        (rc = 1#64 → (∃ nfMod, cs'.fields[fi]? = some (.nf extIdx.toNat nfMod)) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ cell64 fidxOut (BitVec.ofNat 64 fi) ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ cell64 fidxOut wOld ⋆ R) m' →
            Q (0#64, ()) m')
def caFieldVarPosFullSpec : Spec [i64, i64] [i64] := fun (fPtr, extIdx, ()) m Q _ =>
  ∃ (st : PoolState) (f : CaFieldEntry),
    st.Wf ∧ (∀ i ∈ f.extIdxs, i < 2 ^ 64) ∧ CaFieldReads st m fPtr f ∧
    ∀ pos : Nat, pos ≤ f.extIdxs.length →
      (pos < f.extIdxs.length → f.extIdxs[pos]? = some extIdx.toNat) →
      (pos = f.extIdxs.length → ∀ i ∈ f.extIdxs, i ≠ extIdx.toNat) → Q (BitVec.ofNat 64 pos, ()) m
def caMpolyRemapFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, dstPtr, srcPtr, srcFPtr, dstFPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (fSkip : Nat)
      (srcP : FmpzMpoly) (sf df : CaFieldEntry) (dDst : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (∀ i ∈ sf.extIdxs, i < cs.exts.length) ∧
      (∀ i ∈ df.extIdxs, i < cs.exts.length) ∧ sf.extIdxs.length < 2 ^ 24 ∧
      df.extIdxs.length < 2 ^ 24 ∧ sf.extIdxs.Nodup ∧
      srcP.nvars = sf.extIdxs.length ∧
      (CaCtxCoreAt L ctxPtr st ar cs fSkip 0 ⋆ WithDom (FmpzMpolyInitSlot dstPtr) dDst ⋆
       (fun mR =>
         (FmpzMpolyReads st mR srcPtr srcP ∨
          ∃ xPtr fi Nx Dx, CaReadable L st cs mR xPtr (.mpolyQ fi Nx Dx) ∧
            ((srcPtr = xPtr + 64#64 ∧ srcP = Nx) ∨ (srcPtr = xPtr + 104#64 ∧ srcP = Dx))) ∧
         CaFieldReadable L st cs mR srcFPtr sf ∧ CaFieldReadable L st cs mR dstFPtr df ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dDst' : BitVec 64 → Prop)
        (dstP : FmpzMpoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dDst dDst' →
        (rc = 1#64 → dstP.nvars = df.extIdxs.length → (srcP.terms ≠ [] → dstP.terms ≠ []) →
          (∀ extEnv : Nat → CComplex,
            evalMpolyC dstP (fun j => match df.extIdxs[j]? with
              | some e => extEnv e | none => (0, 0)) =
            evalMpolyC srcP (fun v => match sf.extIdxs[v]? with
              | some e => extEnv e | none => (0, 0))) →
          (CaCtxCoreAt L ctxPtr st' ar' cs fSkip 0 ⋆
            WithDom (FmpzMpolyAt st' dstPtr dstP) dDst' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (CaCtxCoreAt L ctxPtr st' ar' cs fSkip 0 ⋆ WithDom (FmpzMpolySlot dstPtr) dDst' ⋆ R) m' →
          Q (0#64, ()) m')
def caMpolyFromFmpzPolyVarFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, dstPtr, pPtr, varPos, nvars, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (fSkip : Nat)
      (P : FmpzPoly) (dDst : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ varPos.toNat < nvars.toNat ∧ nvars.toNat < 2 ^ 24 ∧
      (CaCtxCoreAt L ctxPtr st ar cs fSkip 0 ⋆ WithDom (FmpzMpolyInitSlot dstPtr) dDst ⋆
       (fun mR => CaPolyReadable L st cs mR pPtr P ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (ar' : ArenaState) (dDst' : BitVec 64 → Prop) (dstP : FmpzMpoly)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dDst dDst' →
        (rc = 1#64 → dstP.nvars = nvars.toNat →
          (∀ v : Nat → CComplex, evalMpolyC dstP v = evalZPolyC P (v varPos.toNat)) →
          (∀ t, dstP.terms.head? = some t → P ≠ [] → t.coeff = polyLastD P 0) →
          (CaCtxCoreAt L ctxPtr st ar' cs fSkip 0 ⋆
            WithDom (FmpzMpolyAt st dstPtr dstP) dDst' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (CaCtxCoreAt L ctxPtr st ar' cs fSkip 0 ⋆ WithDom (FmpzMpolySlot dstPtr) dDst' ⋆ R) m' →
          Q (0#64, ()) m')
def caArgToIntegralMpolyFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, outPtr, argPtr, dstFPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (arg : CaElemRef)
      (es : List Nat) (dOut dF : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs arg ∧ caFieldScale cs (caElemFieldIdx arg) = 1 ∧
      (∀ i ∈ es, i < cs.exts.length) ∧ es.length < 2 ^ 24 ∧
      (CaCtxCoreAt L ctxPtr st ar cs 1 0 ⋆ WithDom (FmpzMpolyInitSlot outPtr) dOut ⋆
       WithDom (CaFieldFullAt st dstFPtr (.mpoly es [] false 1 [])) dF ⋆
       CaReadPre L st cs argPtr arg R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dOut' : BitVec 64 → Prop)
        (outP : FmpzMpoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dOut dOut' →
        (rc = 1#64 → outP.nvars = es.length →
          (∀ z : CComplex, caDen cs.toRef arg = some z →
            evalMpolyC outP ((CaFieldEntry.mpoly es [] false 1 []).toRef cs.exts).env = z) →
          (CaCtxCoreAt L ctxPtr st' ar' cs 1 0 ⋆ WithDom (FmpzMpolyAt st' outPtr outP) dOut' ⋆
           WithDom (CaFieldFullAt st' dstFPtr (.mpoly es [] false 1 [])) dF ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxCoreAt L ctxPtr st' ar' cs 1 0 ⋆ WithDom (FmpzMpolySlot outPtr) dOut' ⋆
           WithDom (CaFieldFullAt st' dstFPtr (.mpoly es [] false 1 [])) dF ⋆ R) m' →
            Q (0#64, ()) m')
def caFieldBuildIdealAlgebraicFullSpec : Spec [i64, i64] [i64] := fun (ctxPtr, fPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (es : List Nat)
    (dF : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (∀ i ∈ es, i < cs.exts.length) ∧ 0 < es.length ∧ es.length < 2 ^ 24 ∧
    es.Nodup ∧ (CaCtxCoreAt L ctxPtr st ar cs 1 0 ⋆
      WithDom (CaFieldFullAt st fPtr (.mpoly es [] false 1 [])) dF ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dF' : BitVec 64 → Prop)
      (ideal : List FmpzMpoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dF dF' →
      (rc = 1#64 → (CaFieldEntry.mpoly es ideal false 1 []).Wf cs.exts →
        (CaCtxCoreAt L ctxPtr st' ar' cs 1 0 ⋆
         WithDom (CaFieldFullAt st' fPtr (.mpoly es ideal false 1 [])) dF' ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxCoreAt L ctxPtr st' ar' cs 1 0 ⋆ WithDom (region fPtr 96) dF' ⋆ R) m' →
        Q (0#64, ()) m')
def caCollectExtsDescFullSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, outPtr, outLenPtr, inPtr, inLen, maxLen, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
      (inXs outBuf : List (BitVec 64)) (wOld : BitVec 64) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ inXs.length = inLen.toNat ∧ outBuf.length = maxLen.toNat ∧
      (∀ w ∈ inXs, w.toNat < cs.exts.length) ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ array64 outPtr outBuf ⋆ cell64 outLenPtr wOld ⋆
       array64 inPtr inXs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (outXs' : List (BitVec 64)) (n : Nat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → outXs'.length = maxLen.toNat → (rc = 1#64 → n ≤ maxLen.toNat →
          (∀ k, k < n → (outXs'.getD k 0#64).toNat < cs.exts.length) →
          (∀ w ∈ inXs, ∃ k, k < n ∧ outXs'[k]? = some w) →
          (∀ i j, i < j → j < n → (outXs'.getD j 0#64).toNat < (outXs'.getD i 0#64).toNat) →
          (CaCtxFullAt L ctxPtr st ar cs ⋆ array64 outPtr outXs' ⋆
           cell64 outLenPtr (BitVec.ofNat 64 n) ⋆ array64 inPtr inXs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st ar cs ⋆ array64 outPtr outXs' ⋆
           cell64 outLenPtr wOld ⋆ array64 inPtr inXs ⋆ R) m' → Q (0#64, ()) m')
def caCtxFieldMpolyFromExtsFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, fidxOut, extsPtr, len, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (wOld : BitVec 64)
      (inXs : List (BitVec 64)) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ inXs.length = len.toNat ∧ (∀ w ∈ inXs, w.toNat < cs.exts.length) ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ cell64 fidxOut wOld ⋆ array64 extsPtr inXs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (fi : Nat)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → cs'.exts = cs.exts →
        (rc = 1#64 → (∃ f, cs'.fields[fi]? = some f ∧ f.scale = 1 ∧
            (∀ w ∈ inXs, w.toNat ∈ f.extIdxs)) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ cell64 fidxOut (BitVec.ofNat 64 fi) ⋆
           array64 extsPtr inXs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → ar.Conserves ar' (fun _ => False) (fun _ => False) → cs' = cs →
          (CaCtxFullAt L ctxPtr st' ar' cs ⋆ cell64 fidxOut wOld ⋆
           array64 extsPtr inXs ⋆ R) m' → Q (0#64, ()) m')
def caFieldBuildIdealVietaFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, fidxOut, cpPtr, extsPtr, n, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (wOld : BitVec 64)
      (P : FmpqPoly) (eXs : List (BitVec 64)) (rs : List CComplex) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 1 ≤ n.toNat ∧ n.toNat < 2 ^ 24 ∧ eXs.length = n.toNat ∧ rs.length = n.toNat ∧
      P.length = n.toNat + 1 ∧ qPolyIsMonic P ∧
      (∀ i, i < n.toNat → ∃ e : CaExtEntry, cs.exts[(eXs.getD i 0#64).toNat]? = some e ∧
        e.kind.denote = rs.getD i (0, 0) ∧ evalQPolyC P (rs.getD i (0, 0)) = (0, 0)) ∧
      (∀ i j, i < j → j < n.toNat → rs.getD i (0, 0) ≠ rs.getD j (0, 0)) ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ cell64 fidxOut wOld ⋆
       FmpqPolyAt st cpPtr P ⋆ array64 extsPtr eXs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (fi : Nat)
        (D : Nat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → (rc = 1#64 → 0 < D →
          (∀ dH : BitVec 64, loadVal m' i64 (cpPtr + 8#64) = some dH →
            BigInt.Denotes st' dH (D : Int)) → (∃ ideal vp, cs'.fields[fi]? =
            some (.mpoly (eXs.map BitVec.toNat) ideal true (D : Int) vp)) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ cell64 fidxOut (BitVec.ofNat 64 fi) ⋆
           FmpqPolyAt st' cpPtr P ⋆ array64 extsPtr eXs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ cell64 fidxOut wOld ⋆
           FmpqPolyAt st' cpPtr P ⋆ array64 extsPtr eXs ⋆ R) m' → Q (0#64, ()) m')
def caReduceInFieldFullSpec : Spec [i64, i64] [i64] := fun (ctxPtr, xPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ CaElemReduceWf cs x ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullReduceAt st xPtr x ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (x' : CaElemRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → (rc = 1#64 → CaElemWf cs x' →
        (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs (caElemFieldIdx x') = 1) →
        (∀ z : CComplex, caDen cs.toRef x = some z → caDen cs.toRef x' = some z) →
        (CaIsPole cs x → CaIsPole cs x') →
        (CaCtxFullAt L ctxPtr st' ar' cs ⋆ CaFullAt st' xPtr x' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs ⋆ CaFullSlot xPtr ⋆ R) m' → Q (0#64, ()) m')
def mpolyTermDeg (t : MpolyTerm) : Nat := t.exp.foldl (· + ·) 0
def mpolyMaxDeg (P : FmpzMpoly) : Nat :=
  P.terms.foldl (fun acc t => max acc (mpolyTermDeg t)) 0
def mpolyHomogScale (P : FmpzMpoly) (sSrc sDst : Int) (maxDeg : Nat) : FmpzMpoly :=
  ⟨P.nvars, P.terms.map fun t =>
    let d := mpolyTermDeg t
    ⟨t.coeff * (sSrc ^ d * sDst ^ (maxDeg - d)), t.exp⟩⟩
def caBiPowU64FullSpec : Spec [i64, i64, i64] [i64] := fun (poolPtr, baseH, exp, ()) m Q _ =>
  ∃ (st : PoolState) (base : Int) (R : Mem 64 → Prop),
    st.Wf ∧ BigInt.Denotes st baseH base ∧ (BiPool.At poolPtr st ⋆ R) m ∧
    ∀ (ret : BitVec 64) (st' : PoolState) (m' : Mem 64),
      CaPoolStep st st' →
      (ret = 0#64 ∨ BigInt.Denotes st' ret (base ^ exp.toNat)) →
      (BiPool.At poolPtr st' ⋆ R) m' → Q (ret, ()) m'
def caMpolyHomogScaleFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, pPtr, sSrcH, sDstH, maxDeg, ()) m Q _ =>
    ∃ (st : PoolState) (P : FmpzMpoly) (sSrc sDst : Int) (R : Mem 64 → Prop),
      st.Wf ∧ P.nvars < 2 ^ 24 ∧ 0 < sSrc ∧ 0 < sDst ∧
      (∀ t ∈ P.terms, mpolyTermDeg t ≤ maxDeg.toNat) ∧
      BigInt.Denotes st sSrcH sSrc ∧ BigInt.Denotes st sDstH sDst ∧
      (BiPool.At poolPtr st ⋆ FmpzMpolyAt st pPtr P ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (rc = 1#64 →
          (BiPool.At poolPtr st' ⋆
           FmpzMpolyAt st' pPtr (mpolyHomogScale P sSrc sDst maxDeg.toNat) ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ FmpzMpolySlot pPtr ⋆ R) m' → Q (0#64, ()) m')
def caMpolyQRescaleFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, qPtr, sSrcH, sDstH, ()) m Q _ =>
    ∃ (st : PoolState) (num den : FmpzMpoly) (sSrc sDst : Int) (R : Mem 64 → Prop),
      st.Wf ∧ num.nvars < 2 ^ 24 ∧ den.nvars = num.nvars ∧ den.terms ≠ [] ∧
      0 < sSrc ∧ 0 < sDst ∧
      BigInt.Denotes st sSrcH sSrc ∧ BigInt.Denotes st sDstH sDst ∧
      (BiPool.At poolPtr st ⋆ FmpzMpolyAt st qPtr num ⋆
       FmpzMpolyAt st (qPtr + 40#64) den ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (num' den' : FmpzMpoly) (D : Nat) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (rc = 1#64 → num'.nvars = num.nvars → den'.nvars = num.nvars → den'.terms ≠ [] →
          (∀ α : Nat → CComplex,
            evalMpolyC num' (fun j => CComplex.cMul (CReal.ofRat (sDst : Rat), 0) (α j)) =
              CComplex.cMul (caComplexPow (CReal.ofRat (sDst : Rat), 0) D)
                (evalMpolyC num (fun j => CComplex.cMul (CReal.ofRat (sSrc : Rat), 0) (α j))) ∧
            evalMpolyC den' (fun j => CComplex.cMul (CReal.ofRat (sDst : Rat), 0) (α j)) =
              CComplex.cMul (caComplexPow (CReal.ofRat (sDst : Rat), 0) D)
                (evalMpolyC den (fun j => CComplex.cMul (CReal.ofRat (sSrc : Rat), 0) (α j)))) →
          (BiPool.At poolPtr st' ⋆ FmpzMpolyAt st' qPtr num' ⋆
           FmpzMpolyAt st' (qPtr + 40#64) den' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ FmpzMpolySlot qPtr ⋆
           FmpzMpolySlot (qPtr + 40#64) ⋆ R) m' → Q (0#64, ()) m')
def caLiftToFieldFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, dstFi, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
      (df : CaFieldEntry) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧ cs.fields[dstFi.toNat]? = some df ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (x' : CaElemRef) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → (rc = 1#64 → CaElemWf cs x' →
          ((∀ tag, x ≠ .special tag) →
            (∀ tag, x' ≠ .special tag) ∧ caElemFieldIdx x' = dstFi.toNat) →
          (caFieldScale cs (caElemFieldIdx x) = 1 → df.scale = 1 →
            caFieldScale cs (caElemFieldIdx x') = 1) →
          (∀ z : CComplex, caDen cs.toRef x = some z →
            caDen cs.toRef x' = some z ∧ caElemFieldIdx x' = dstFi.toNat) →
          (CaIsPole cs x → CaIsPole cs x') →
          (CaCtxFullAt L ctxPtr st' ar' cs ⋆ CaFullAt st' resPtr x' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caFieldJoinFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, fidxOut, f1, f2, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (wOld : BitVec 64)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ f1.toNat < cs.fields.length ∧ f2.toNat < cs.fields.length ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ cell64 fidxOut wOld ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (fi : Nat)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
        (rc = 1#64 → (∃ f : CaFieldEntry, cs'.fields[fi]? = some f ∧
            (f1 ≠ 0#64 ∨ f2 ≠ 0#64 → f ≠ .qq) ∧
            (caFieldScale cs f1.toNat = 1 → caFieldScale cs f2.toNat = 1 → f.scale = 1) ∧
            (∀ fa : CaFieldEntry, cs.fields[f1.toNat]? = some fa →
              ∀ e ∈ fa.extIdxs, e ∈ f.extIdxs) ∧
            (∀ fb : CaFieldEntry, cs.fields[f2.toNat]? = some fb →
              ∀ e ∈ fb.extIdxs, e ∈ f.extIdxs)) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ cell64 fidxOut (BitVec.ofNat 64 fi) ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ cell64 fidxOut wOld ⋆ R) m' →
            Q (0#64, ()) m')
def caEvalFmpzPolyAcbFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, pPtr, zPtr, _prec, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (P : FmpzPoly) (vz : AcbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (CaCtxSubPtrs L ctxPtr st ar ⋆ AcbSlot resPtr ⋆
       (fun mR => FmpzPolyReads st mR pPtr P ∧ AcbReads st mR zPtr vz ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (rc = 1#64 → (∀ u : CComplex, vz.contains u → vr.contains (evalZPolyC P u)) →
          (CaCtxSubPtrs L ctxPtr st' ar ⋆ AcbAt st' resPtr vr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxSubPtrs L ctxPtr st' ar ⋆ AcbSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caQqbarRefineAcbFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, zPtr, pPtr, _prec, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (P : FmpzPoly) (vz : AcbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (CaCtxSubPtrs L ctxPtr st ar ⋆ AcbAt st zPtr vz ⋆
       (fun mR => FmpzPolyReads st mR pPtr P ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vz' : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (∀ r : CComplex, evalZPolyC P r = (0, 0) → vz.contains r → vz'.contains r) →
        (caAcbIsReal vz = true → caAcbIsReal vz' = true) →
        (CaCtxSubPtrs L ctxPtr st' ar ⋆ AcbAt st' zPtr vz' ⋆ R) m' → Q (rc, ()) m'
def caEvalMpolyFromCachedFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, pPtr, fPtr, _prec, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
      (P : FmpzMpoly) (fi : Nat) (f : CaFieldEntry) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ cs.fields[fi]? = some f ∧
      fPtr = L.fieldsPtr + BitVec.ofNat 64 (96 * fi) ∧ P.nvars = f.extIdxs.length ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ AcbSlot resPtr ⋆
       (fun mR => (FmpzMpolyReads st mR pPtr P ∨
         ∃ xPtr fi' Nx Dx, CaReadable L st cs mR xPtr (.mpolyQ fi' Nx Dx) ∧
           ((pPtr = xPtr + 64#64 ∧ P = Nx) ∨ (pPtr = xPtr + 104#64 ∧ P = Dx))) ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (rc = 1#64 → vr.contains (evalMpolyC P (f.toRef cs.exts).env) →
          (CaCtxFullAt L ctxPtr st' ar cs ⋆ AcbAt st' resPtr vr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar cs ⋆ AcbSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caEvalCaFromCachedFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ AcbSlot resPtr ⋆ CaReadPre L st cs xPtr x R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (rc = 1#64 → (∀ z : CComplex, caDen cs.toRef x = some z → vr.contains z) →
          (CaCtxFullAt L ctxPtr st' ar cs ⋆ AcbAt st' resPtr vr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar cs ⋆ AcbSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caFieldEvalExtAcbFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, extIdx, _prec, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ AcbSlot resPtr ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (cs' : CaCtxState) (vr : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar cs cs' →
        (rc = 1#64 → (∀ e : CaExtEntry, cs'.exts[extIdx.toNat]? = some e →
            vr.contains e.kind.denote) →
          (CaCtxFullAt L ctxPtr st' ar cs' ⋆ AcbAt st' resPtr vr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar cs' ⋆ AcbSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caEvalAcbFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, _prec, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ AcbSlot resPtr ⋆ CaReadPre L st cs xPtr x R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (cs' : CaCtxState) (vr : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar cs cs' →
        (rc = 1#64 → (∀ z : CComplex, caDen cs'.toRef x = some z → vr.contains z) →
          (CaCtxFullAt L ctxPtr st' ar cs' ⋆ AcbAt st' resPtr vr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar cs' ⋆ AcbSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

/-! ## 5. `Ca` Function Contracts (`30`–`86`, Exact `flintCa_fns` Order) -/

def caConstOpSpec (c : CComplex) : Spec [i64, i64] [i64] := fun (ctxPtr, resPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
        caDen cs'.toRef xr = some c →
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caUnaryOpSpec (Guard : CaCtxState → CaElemRef → CComplex → Prop)
    (op : CComplex → CComplex) : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → (rc = 1#64 → CaElemWf cs' xr →
          (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs' (caElemFieldIdx xr) = 1) →
          (∀ z : CComplex, caDen cs.toRef x = some z → Guard cs x z →
            caDen cs'.toRef xr = some (op z)) →
          ((∃ tag, x = .special tag) → ∃ tag, xr = .special tag) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' →
          Q (0#64, ()) m')
def caUnaryOpOptSpec (Guard : CaCtxState → CaElemRef → CComplex → Prop)
    (op : CComplex → CComplex) : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
      (R : Mem 64 → Prop), st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
        (rc = 1#64 → CaElemWf cs' xr →
          (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs' (caElemFieldIdx xr) = 1) →
          (∀ z : CComplex, caDen cs.toRef x = some z → Guard cs x z →
            caDen cs'.toRef xr = some (op z) ∨ ∃ tag, xr = .special tag) →
          ((∃ tag, x = .special tag) → ∃ tag, xr = .special tag) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' →
          Q (0#64, ()) m')
def caUnaryOpPreSpec (Pre : CaCtxState → CaElemRef → Prop)
    (Guard : CaCtxState → CaElemRef → CComplex → Prop)
    (op : CComplex → CComplex) : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧ Pre cs x ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → (rc = 1#64 → CaElemWf cs' xr →
          (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs' (caElemFieldIdx xr) = 1) →
          (∀ z : CComplex, caDen cs.toRef x = some z → Guard cs x z →
            caDen cs'.toRef xr = some (op z)) →
          ((∃ tag, x = .special tag) → ∃ tag, xr = .special tag) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' →
          Q (0#64, ()) m')
def caUnaryOpOptPreSpec (Pre : CaCtxState → CaElemRef → Prop)
    (Guard : CaCtxState → CaElemRef → CComplex → Prop)
    (op : CComplex → CComplex) : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
      (R : Mem 64 → Prop), st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧ Pre cs x ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
        (rc = 1#64 → CaElemWf cs' xr →
          (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs' (caElemFieldIdx xr) = 1) →
          (∀ z : CComplex, caDen cs.toRef x = some z → Guard cs x z →
            caDen cs'.toRef xr = some (op z) ∨ ∃ tag, xr = .special tag) →
          ((∃ tag, x = .special tag) → ∃ tag, xr = .special tag) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' →
          Q (0#64, ()) m')
def caBinOpSpec (Guard : CaCtxState → CaElemRef → CaElemRef → CComplex → CComplex → Prop)
    (op : CComplex → CComplex → CComplex) : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x y : CaElemRef)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧ CaElemWf cs y ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaBinPre L st cs resPtr xPtr yPtr x y R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → (rc = 1#64 → CaElemWf cs' xr →
          (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs (caElemFieldIdx y) = 1 →
            caFieldScale cs' (caElemFieldIdx xr) = 1) →
          (∀ zx zy : CComplex, caDen cs.toRef x = some zx → caDen cs.toRef y = some zy →
            Guard cs x y zx zy → caDen cs'.toRef xr = some (op zx zy)) →
          (((∃ tag, x = .special tag) ∨ (∃ tag, y = .special tag)) → ∃ tag, xr = .special tag) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' →
          Q (0#64, ()) m')
def caScalarOpSpec (P : Int → Prop) (op : CComplex → Int → CComplex) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, v, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧ P v.toInt ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → (rc = 1#64 → CaElemWf cs' xr →
          (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs' (caElemFieldIdx xr) = 1) →
          (∀ z : CComplex, caDen cs.toRef x = some z → (v.toInt < 0 → z ≠ (0, 0)) →
            caDen cs'.toRef xr = some (op z v.toInt)) →
          ((∃ tag, x = .special tag) → ∃ tag, xr = .special tag) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' →
          Q (0#64, ()) m')
def caZeroFullSpec : Spec [i64, i64] [] := fun (ctxPtr, resPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆ R) m ∧
    ∀ (ar' : ArenaState) (m' : Mem 64), ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaFullAt st resPtr (.rat 0) ⋆ R) m' → Q () m'
def caOneFullSpec : Spec [i64, i64] [] := fun (ctxPtr, resPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆ R) m ∧
    ∀ (ar' : ArenaState) (m' : Mem 64), ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaFullAt st resPtr (.rat 1) ⋆ R) m' → Q () m'
def caSetFullSpec : Spec [i64, i64, i64] [i64] := caCopyStructNormalSpec
def caSetSiFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, v, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → (CaCtxFullAt L ctxPtr st' ar' cs ⋆
        CaFullAt st' resPtr (.rat (v.toInt : Rat)) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caSetFmpzFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, zH, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (z : Int)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ BigInt.Denotes st zH z ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆ R) m ∧
    ∀ (ar' : ArenaState) (m' : Mem 64), ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaFullAt st resPtr (.rat (z : Rat)) ⋆ R) m' →
        Q (1#64, ()) m'
def caSetFmpqFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, qPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (q : Rat)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆
      (fun mR => BigRatReads st mR qPtr q ∧ R mR)) m ∧
    ∀ (ar' : ArenaState) (m' : Mem 64), ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaFullAt st resPtr (.rat q) ⋆ R) m' → Q (1#64, ()) m'
def caGetFmpqFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ BigRat.Slot resPtr ⋆ CaReadPre L st cs xPtr x R) m ∧
    ∀ (rc : BitVec 64) (q : Rat) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 → x = .rat q →
        (CaCtxFullAt L ctxPtr st ar cs ⋆ BigRat.AtRat st resPtr q ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st ar cs ⋆ BigRat.Slot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caGetAcbFullSpec : Spec [i64, i64, i64, i64] [i64] := caEvalAcbFullSpec
def caSetExtGenFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, extIdx, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → cs'.exts = cs.exts →
      (rc = 1#64 → CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
        (∀ e : CaExtEntry, cs'.exts[extIdx.toNat]? = some e →
          caDen cs'.toRef xr = some e.kind.denote) →
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caSetQqbarFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, qPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
    (P : FmpzPoly) (z : CComplex) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆ CaDeps.QqbarQSepAt st qPtr P z ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → cs.Extends cs' →
      (cs.LogNonzero → cs'.LogNonzero) → (cs.CanonQuad →
        ((P = [1, 0, 1] → z = (0, 1)) ∧
         (∀ d : Int, 0 < d → P = [-d, 0, 1] → z = (cSqrt (CReal.ofRat (d : Rat)), 0))) →
        cs'.CanonQuad) → (rc = 1#64 → CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
        caDen cs'.toRef xr = some z → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆
         CaDeps.QqbarQSepAt st' qPtr P z ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆
         CaDeps.QqbarQSepAt st' qPtr P z ⋆ R) m' → Q (0#64, ()) m')
def caIFullSpec := caConstOpSpec (0, 1)
def caPiFullSpec := caConstOpSpec (cPi, 0)
def caLog2ConstFullSpec := caConstOpSpec (cLog2, 0)
def caNegFullSpec := caUnaryOpSpec (fun _ _ _ => True) caCNeg
def caAddsubFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, yPtr, isSub, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x y : CaElemRef)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧ CaElemWf cs y ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaBinPre L st cs resPtr xPtr yPtr x y R) m ∧
      let op := if isSub ≠ 0#64 then CComplex.cSub else CComplex.cAdd
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → (rc = 1#64 → CaElemWf cs' xr →
          (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs (caElemFieldIdx y) = 1 →
            caFieldScale cs' (caElemFieldIdx xr) = 1) →
          (∀ zx zy : CComplex, caDen cs.toRef x = some zx → caDen cs.toRef y = some zy →
            caDen cs'.toRef xr = some (op zx zy)) →
          (((∃ tag, x = .special tag) ∨ (∃ tag, y = .special tag)) → ∃ tag, xr = .special tag) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' →
          Q (0#64, ()) m')
def caAddFullSpec := caBinOpSpec (fun _ _ _ _ _ => True) CComplex.cAdd
def caSubFullSpec := caBinOpSpec (fun _ _ _ _ _ => True) CComplex.cSub
def caMulFullSpec : Spec [i64, i64, i64, i64] [i64] := fun (ctxPtr, resPtr, xPtr, yPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x y : CaElemRef)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧ CaElemWf cs y ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaBinPre L st cs resPtr xPtr yPtr x y R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → (rc = 1#64 → CaElemWf cs' xr →
        (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs (caElemFieldIdx y) = 1 →
          caFieldScale cs' (caElemFieldIdx xr) = 1) →
        (∀ zx zy : CComplex, caDen cs.toRef x = some zx → caDen cs.toRef y = some zy →
          caDen cs'.toRef xr = some (CComplex.cMul zx zy)) →
        (∀ zx : CComplex, caDen cs.toRef x = some zx →
          ((zx ≠ (0, 0) ∧ CaIsPole cs y) ∨ ∃ tag, y = .special tag) →
          caDen cs'.toRef xr = none) →
        (((∃ tag, x = .special tag) ∨ (∃ tag, y = .special tag)) → ∃ tag, xr = .special tag) →
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caSqrFullSpec := caUnaryOpSpec (fun _ _ _ => True) (fun z => CComplex.cMul z z)
def caInvQuadMonomialFastFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧ (∀ tag, x ≠ .special tag) ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → (rc = 1#64 → CaElemWf cs' xr →
          (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs' (caElemFieldIdx xr) = 1) →
          caDen cs.toRef x ≠ some (0, 0) →
          (∀ z : CComplex, caDen cs.toRef x = some z → z ≠ (0, 0) →
            caDen cs'.toRef xr = some (caComplexInv z)) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' →
          Q (0#64, ()) m')
def caInvFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → (rc = 1#64 → CaElemWf cs' xr →
        (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs' (caElemFieldIdx xr) = 1) →
        (caElemFieldIdx x = 0 → caElemFieldIdx xr = 0) →
        (∀ q : Rat, x = .rat q → q ≠ 0 → xr = .rat (1 / q)) →
        (∀ z : CComplex, caDen cs.toRef x = some z → z ≠ (0, 0) →
          caDen cs'.toRef xr = some (caComplexInv z) ∨ xr = .special 3) →
        (caDen cs.toRef x = some (0, 0) → CaIsPole cs' xr) →
        ((∃ tag, x = .special tag) → ∃ tag, xr = .special tag) →
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caDivFullSpec : Spec [i64, i64, i64, i64] [i64] := fun (ctxPtr, resPtr, xPtr, yPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x y : CaElemRef)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧ CaElemWf cs y ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaBinPre L st cs resPtr xPtr yPtr x y R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → (rc = 1#64 → CaElemWf cs' xr →
        (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs (caElemFieldIdx y) = 1 →
          caFieldScale cs' (caElemFieldIdx xr) = 1) →
        (∀ zx : CComplex, ∀ q : Rat, caDen cs.toRef x = some zx → y = .rat q → q ≠ 0 →
          caDen cs'.toRef xr = some (caComplexDiv zx (CReal.ofRat q, 0))) →
        (∀ zx zy : CComplex, caDen cs.toRef x = some zx → caDen cs.toRef y = some zy →
          zy ≠ (0, 0) →
          caDen cs'.toRef xr = some (caComplexDiv zx zy) ∨ ∃ tag, xr = .special tag) →
        (∀ zx : CComplex, caDen cs.toRef x = some zx → zx ≠ (0, 0) →
          caDen cs.toRef y = some (0, 0) → caDen cs'.toRef xr = none) →
        (((∃ tag, x = .special tag) ∨ (∃ tag, y = .special tag)) → ∃ tag, xr = .special tag) →
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caAddSiFullSpec :=
  caScalarOpSpec (fun _ => True) (fun z v => CComplex.cAdd z (CReal.ofRat (v : Rat), 0))
def caSubSiFullSpec :=
  caScalarOpSpec (fun _ => True) (fun z v => CComplex.cSub z (CReal.ofRat (v : Rat), 0))
def caMulSiFullSpec :=
  caScalarOpSpec (fun _ => True) (fun z v => CComplex.cMul z (CReal.ofRat (v : Rat), 0))
def caDivSiFullSpec :=
  caScalarOpSpec (fun v => v ≠ 0) (fun z v => caComplexDiv z (CReal.ofRat (v : Rat), 0))
def caPowUiFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, e, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → (rc = 1#64 → CaElemWf cs' xr →
          (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs' (caElemFieldIdx xr) = 1) →
          (∀ z : CComplex, caDen cs.toRef x = some z →
            caDen cs'.toRef xr = some (caComplexPow z e.toNat)) →
          (e ≠ 0#64 → (∃ tag, x = .special tag) → ∃ tag, xr = .special tag) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' →
          Q (0#64, ()) m')
def caPowSiFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, xPtr, v, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' → (rc = 1#64 → CaElemWf cs' xr →
          (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs' (caElemFieldIdx xr) = 1) →
          (∀ z : CComplex, caDen cs.toRef x = some z → (v.toInt < 0 → z ≠ (0, 0)) →
            caDen cs'.toRef xr = some (caZPow z v.toInt) ∨ (v.toInt < 0 ∧ xr = .special 3)) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' →
          Q (0#64, ()) m')
def caConjExtGenFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, extIdx, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (e : CaExtEntry)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ cs.exts[extIdx.toNat]? = some e ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
        (e.ConjSound → caDen cs'.toRef xr = some (CComplex.cConj e.kind.denote) ∨
          ∃ tag, xr = .special tag) →
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caEvalMpolyCaFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, pPtr, valsPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
      (P : FmpzMpoly) (vals : List CaElemRef) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ vals.length = P.nvars ∧ (∀ v ∈ vals, CaElemWf cs v) ∧
      (∀ v ∈ vals, caFieldScale cs (caElemFieldIdx v) = 1) ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆ CaFullArrayAt st valsPtr vals ⋆
       (fun mR => (FmpzMpolyReads st mR pPtr P ∨
         ∃ xPtr fi Nx Dx, CaReadable L st cs mR xPtr (.mpolyQ fi Nx Dx) ∧
           ((pPtr = xPtr + 64#64 ∧ P = Nx) ∨ (pPtr = xPtr + 104#64 ∧ P = Dx))) ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
        (rc = 1#64 → CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
          (∀ env : Nat → CComplex,
            (∀ k, k < vals.length → caDen cs.toRef (vals.getD k (.rat 0)) = some (env k) ∨
              ∃ tag, vals.getD k (.rat 0) = .special tag) →
            caDen cs'.toRef xr = some (evalMpolyC P env) ∨ ∃ tag, xr = .special tag) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆
           CaFullArrayAt st' valsPtr vals ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆
           CaFullArrayAt st' valsPtr vals ⋆ R) m' → Q (0#64, ()) m')
def caConjFullSpec :=
  caUnaryOpOptSpec (fun cs x _ => CaElemConjSound cs x ∧ caFieldScale cs (caElemFieldIdx x) = 1)
    CComplex.cConj
def caReFullSpec :=
  caUnaryOpOptSpec (fun cs x _ => CaElemConjSound cs x ∧ caFieldScale cs (caElemFieldIdx x) = 1)
    (fun z => (z.1, 0))
def caImFullSpec :=
  caUnaryOpOptSpec (fun cs x _ => CaElemConjSound cs x ∧ caFieldScale cs (caElemFieldIdx x) = 1)
    (fun z => (z.2, 0))
def caAbs2FullSpec :=
  caUnaryOpOptSpec (fun cs x _ => CaElemConjSound cs x ∧ caFieldScale cs (caElemFieldIdx x) = 1)
    (fun z => (z.1 * z.1 + z.2 * z.2, 0))
def caBiIsqrtExactFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, rOut, nH, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (wOld : BitVec 64)
    (n : Int) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ BigInt.Denotes st nH n ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ cell64 rOut wOld ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (rh : BitVec 64) (r : Int) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
      (rc = 1#64 → BigInt.Denotes st' rh r → 0 ≤ r → r * r = n →
        (CaCtxFullAt L ctxPtr st' ar cs ⋆ cell64 rOut rh ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar cs ⋆ cell64 rOut wOld ⋆ R) m' → Q (0#64, ()) m')
def caBrSqrtExactFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, rOut, qPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (q : Rat)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ BigRat.Slot rOut ⋆
      (fun mR => BigRatReads st mR qPtr q ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (r : Rat) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' → (rc = 1#64 → 0 ≤ r → r * r = q →
        (CaCtxFullAt L ctxPtr st' ar cs ⋆ BigRat.AtRat st' rOut r ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar cs ⋆ BigRat.Slot rOut ⋆ R) m' → Q (0#64, ()) m')
def caSqrtSquarefreeIntFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, dH, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (d : Int)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 1 ≤ d ∧ BigInt.Denotes st dH d ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
        (rc = 1#64 → CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
          caDen cs'.toRef xr = some (cSqrt (CReal.ofRat (d : Rat)), 0) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' →
          Q (0#64, ()) m')
def caSqrtPosIntFullSpec : Spec [i64, i64, i64] [i64] := caSqrtSquarefreeIntFullSpec
def caSqrtRatFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, qPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (q : Rat)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆
      (fun mR => BigRatReads st mR qPtr q ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
        caDen cs'.toRef xr = some (caComplexSqrt (CReal.ofRat q, 0)) →
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caCertifySqrtSignFullSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, candPtr, xPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
      (cand x : CaElemRef) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs cand ∧ CaElemWf cs x ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullAt st candPtr cand ⋆
       CaReadPre L st cs xPtr x R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
        (cand' : CaElemRef) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
        (rc = 1#64 → CaElemWf cs' cand' →
          (caFieldScale cs (caElemFieldIdx cand) = 1 →
            caFieldScale cs' (caElemFieldIdx cand') = 1) →
          (∀ w : CComplex, caDen cs.toRef cand = some w →
            caDen cs'.toRef cand' = some w ∨ caDen cs'.toRef cand' = some (caCNeg w)) →
          (∀ z : CComplex, caDen cs.toRef x = some z →
            caDen cs.toRef cand = some (caComplexSqrt z) →
            caDen cs'.toRef cand' = some (caComplexSqrt z)) →
          ((∃ tag, cand = .special tag) → ∃ tag, cand' = .special tag) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' candPtr cand' ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot candPtr ⋆ R) m' →
          Q (0#64, ()) m')
def caSqrtDenestNfFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧ caFieldScale cs (caElemFieldIdx x) = 1 ∧ resPtr ≠ xPtr ∧
    (∀ tag, x ≠ .special tag) ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆ CaReadPre L st cs xPtr x R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
        (∀ z : CComplex, caDen cs.toRef x = some z → cs.CanonQuad →
          caDen cs'.toRef xr = some (caComplexSqrt z)) →
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caSqrtFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧ caFieldScale cs (caElemFieldIdx x) = 1 ∧ resPtr ≠ xPtr ∧
    ((∃ z, caDen cs.toRef x = some z) ∨ ∃ tag, x = .special tag) ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆
      (fun mR => CaReads st mR xPtr x ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr →
        (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs' (caElemFieldIdx xr) = 1) →
        (∀ q : Rat, x = .rat q → caDen cs'.toRef xr = some (caComplexSqrt (CReal.ofRat q, 0))) →
        (∀ z : CComplex, caDen cs.toRef x = some z → cs.CanonQuad →
          caFieldScale cs (caElemFieldIdx x) = 1 →
          (∃ w : CComplex, caDen cs'.toRef xr = some w ∧ CComplex.cMul w w = z) ∨
            ∃ tag, xr = .special tag) →
        ((∃ tag, x = .special tag) → ∃ tag, xr = .special tag) →
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caAbsFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, xPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧ caFieldScale cs (caElemFieldIdx x) = 1 ∧
    CaElemConjSound cs x ∧ ((∃ z, caDen cs.toRef x = some z) ∨ ∃ tag, x = .special tag) ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr →
        (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs' (caElemFieldIdx xr) = 1) →
        (∀ z : CComplex, caDen cs.toRef x = some z → cs.CanonQuad → CaElemConjSound cs x →
          caFieldScale cs (caElemFieldIdx x) = 1 →
          (∃ w : CComplex, caDen cs'.toRef xr = some w ∧
            CComplex.cMul w w = (z.1 * z.1 + z.2 * z.2, 0)) ∨ ∃ tag, xr = .special tag) →
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
def caRootOfUnityFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, pIn, qIn, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 1 ≤ qIn.toNat ∧ qIn.toNat < 2 ^ 62 ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆ R) m ∧
      let z := caComplexExp (0, CReal.ofRat (2 * (pIn.toInt : Rat) / (qIn.toNat : Rat)) * cPi)
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
        (rc = 1#64 → CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
          (caDen cs'.toRef xr = some z ∨ ∃ tag, xr = .special tag) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' →
          Q (0#64, ()) m')
def caExpSingleFullSpec :=
  caUnaryOpOptPreSpec
    (fun cs x => caFieldScale cs (caElemFieldIdx x) = 1 ∧
      ((∃ z, caDen cs.toRef x = some z) ∨ ∃ tag, x = .special tag))
    (fun cs x _ => cs.LogNonzero ∧ caFieldScale cs (caElemFieldIdx x) = 1) caComplexExp
def caExpFullSpec :=
  caUnaryOpOptPreSpec
    (fun cs x => caFieldScale cs (caElemFieldIdx x) = 1 ∧
      ((∃ z, caDen cs.toRef x = some z) ∨ ∃ tag, x = .special tag))
    (fun cs x _ => cs.LogNonzero ∧ caFieldScale cs (caElemFieldIdx x) = 1) caComplexExp
def caCosFullSpec :=
  caUnaryOpOptPreSpec
    (fun cs x => caFieldScale cs (caElemFieldIdx x) = 1 ∧
      ((∃ z, caDen cs.toRef x = some z) ∨ ∃ tag, x = .special tag))
    (fun cs x _ => cs.LogNonzero ∧ caFieldScale cs (caElemFieldIdx x) = 1) caComplexCos
def caSinFullSpec :=
  caUnaryOpOptPreSpec
    (fun cs x => caFieldScale cs (caElemFieldIdx x) = 1 ∧
      ((∃ z, caDen cs.toRef x = some z) ∨ ∃ tag, x = .special tag))
    (fun cs x _ => cs.LogNonzero ∧ caFieldScale cs (caElemFieldIdx x) = 1) caComplexSin
def caLogAddPosIntFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, accPtr, nH, sign, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
      (acc : CaElemRef) (n : Int) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ CaElemWf cs acc ∧ 1 ≤ n ∧ BigInt.Denotes st nH n ∧
      (sign.toInt = 1 ∨ sign.toInt = -1) ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullAt st accPtr acc ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
        (acc' : CaElemRef) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
        (rc = 1#64 → CaElemWf cs' acc' →
          (caFieldScale cs (caElemFieldIdx acc) = 1 →
            caFieldScale cs' (caElemFieldIdx acc') = 1) →
          (caFieldScale cs (caElemFieldIdx acc) = 1 →
            ∀ za : CComplex, caDen cs.toRef acc = some za →
              caDen cs'.toRef acc' = some (CComplex.cAdd za
                (CReal.ofRat (sign.toInt : Rat) * cLog (CReal.ofRat (n : Rat)), 0))) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' accPtr acc' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot accPtr ⋆ R) m' →
          Q (0#64, ()) m')
def caLogFullSpec :=
  caUnaryOpPreSpec
    (fun cs x => caFieldScale cs (caElemFieldIdx x) = 1 ∧
      ((∃ z, caDen cs.toRef x = some z ∧ (cs.LogNonzero → z ≠ (0, 0))) ∨
        (∃ tag, x = .special tag) ∨ x = .rat 0))
    (fun cs x z => z ≠ (0, 0) ∧ caFieldScale cs (caElemFieldIdx x) = 1) caComplexLog
def caAtanFullSpec :=
  caUnaryOpOptPreSpec
    (fun cs x => caFieldScale cs (caElemFieldIdx x) = 1 ∧
      ((∃ z, caDen cs.toRef x = some z ∧
          CComplex.cSub (1, 0) (CComplex.cMul (0, 1) z) ≠ (0, 0) ∧
          CComplex.cAdd (1, 0) (CComplex.cMul (0, 1) z) ≠ (0, 0)) ∨
        ∃ tag, x = .special tag))
    (fun cs x z => caFieldScale cs (caElemFieldIdx x) = 1 ∧
      CComplex.cSub (1, 0) (CComplex.cMul (0, 1) z) ≠ (0, 0) ∧
      CComplex.cAdd (1, 0) (CComplex.cMul (0, 1) z) ≠ (0, 0)) caComplexAtan
def caAtanhFullSpec :=
  caUnaryOpOptPreSpec
    (fun cs x => caFieldScale cs (caElemFieldIdx x) = 1 ∧
      ((∃ z, caDen cs.toRef x = some z ∧
          CComplex.cSub (1, 0) z ≠ (0, 0) ∧ CComplex.cAdd (1, 0) z ≠ (0, 0)) ∨
        ∃ tag, x = .special tag))
    (fun cs x z => caFieldScale cs (caElemFieldIdx x) = 1 ∧
      CComplex.cSub (1, 0) z ≠ (0, 0) ∧ CComplex.cAdd (1, 0) z ≠ (0, 0)) caComplexAtanh
def caExtIsIFullSpec : Spec [i64, i64] [i64] := fun (ctxPtr, extIdx, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (e : CaExtEntry)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ cs.exts[extIdx.toNat]? = some e ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m ∧
    ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → e.kind.denote = (0, 1) ∨ e.kind.denote = (0, -1)) → Q (rc, ()) m
def caCheckLogLincombZeroCandFullSpec : Spec [i64, i64] [i64] := fun (ctxPtr, zPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaReadPre L st cs zPtr x R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → cs.LogNonzero →
        ∀ z : CComplex, caDen cs.toRef x = some z → z = (0, 0)) →
      (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ R) m' → Q (rc, ()) m'
def caSimplifyLogsIsZeroFullSpec : Spec [i64, i64] [i64] := caCheckLogLincombZeroCandFullSpec
def caCheckIsZeroFullSpec : Spec [i64, i64] [i64] := fun (ctxPtr, xPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x : CaElemRef)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧ cs.LogNonzero ∧ cs.precLim.toNat < 2 ^ 63 ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaReadPre L st cs xPtr x R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → CaStep st st' ar ar' cs cs' →
      (∀ z : CComplex, caDen cs.toRef x = some z →
        CaIsZeroSound cs'.toRef x (CaTruth.fromNat rc.toNat)) →
      (caElemFieldIdx x = 0 → CaIsZeroSound cs'.toRef x (CaTruth.fromNat rc.toNat)) →
      (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ R) m' → Q (rc, ()) m'
def caCheckEqualFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, xPtr, yPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (x y : CaElemRef)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ CaElemWf cs x ∧ CaElemWf cs y ∧ cs.LogNonzero ∧ cs.precLim.toNat < 2 ^ 63 ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaReadPairPre L st cs xPtr yPtr x y R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → CaStep st st' ar ar' cs cs' →
      (∀ zx zy : CComplex, caDen cs.toRef x = some zx → caDen cs.toRef y = some zy →
        CaEqualSound cs'.toRef x y (CaTruth.fromNat rc.toNat)) →
      (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ R) m' → Q (rc, ()) m'

/-! ## 6. `CaPoly` Function Contracts (`87`–`94`, Exact `flintCaPoly_fns` Order) -/

noncomputable def evalCaPolyD (ctx : CaCtxRef) (cs : List CaElemRef) (z : CComplex) : CComplex :=
  match cs with
  | [] => (0, 0)
  | c :: rest =>
    CComplex.cAdd ((caDen ctx c).getD (0, 0)) (CComplex.cMul z (evalCaPolyD ctx rest z))
def caPolyFitLengthFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, pPtr, len, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
    (coeffs : List CaElemRef) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (∀ c ∈ coeffs, CaElemWf cs c) ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaPolyFullAt st pPtr coeffs ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (∃ (cPtr : BitVec 64) (alloc : Nat),
          coeffs.length ≤ alloc ∧ len.toNat ≤ alloc ∧ alloc < 2 ^ 24 ∧
          (CaCtxFullAt L ctxPtr st ar' cs ⋆ cell64 pPtr cPtr ⋆
           cell64 (pPtr + 8#64) (BitVec.ofNat 64 coeffs.length) ⋆
           cell64 (pPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆ CaFullArrayAt st cPtr coeffs ⋆
           CaFullSlotsAt (cPtr + BitVec.ofNat 64 (144 * coeffs.length))
             (alloc - coeffs.length) ⋆ R) m') → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaPolyFullAt st pPtr coeffs ⋆ R) m' →
        Q (0#64, ()) m')
def caPolyNormaliseFullSpec : Spec [i64, i64] [] := fun (ctxPtr, pPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
    (coeffs : List CaElemRef) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (∀ c ∈ coeffs, CaElemWf cs c) ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaPolyFullAt st pPtr coeffs ⋆ R) m ∧
    ∀ (coeffs' : List CaElemRef) (m' : Mem 64),
      coeffs' = coeffs.take coeffs'.length → coeffs'.length ≤ coeffs.length →
      (∀ c ∈ coeffs', CaElemWf cs c) →
      (∀ z : CComplex, evalCaPolyD cs.toRef coeffs' z = evalCaPolyD cs.toRef coeffs z) →
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaPolyFullAt st pPtr coeffs' ⋆ R) m' → Q () m'
def caPolyZeroFullSpec : Spec [i64, i64] [] := fun (ctxPtr, pPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
    (coeffs : List CaElemRef) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ CaPolyFullAt st pPtr coeffs ⋆ R) m ∧
    ∀ m', (CaCtxFullAt L ctxPtr st ar cs ⋆ CaPolyFullAt st pPtr [] ⋆ R) m' → Q () m'
def caPolyOneFullSpec : Spec [i64, i64] [i64] := fun (ctxPtr, pPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
    (coeffs : List CaElemRef) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (∀ c ∈ coeffs, CaElemWf cs c) ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaPolyFullAt st pPtr coeffs ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaPolyFullAt st pPtr [.rat 1] ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaPolyFullAt st pPtr coeffs ⋆ R) m' →
        Q (0#64, ()) m')
def caPolySetFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, aPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
    (csRes csA : List CaElemRef) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (∀ c ∈ csRes, CaElemWf cs c) ∧ (∀ c ∈ csA, CaElemWf cs c) ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆
     (if resPtr = aPtr then fun m0 => csRes = csA ∧ CaPolyFullAt st resPtr csA m0
      else CaPolyFullAt st resPtr csRes ⋆ CaPolyFullAt st aPtr csA) ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaPolyFullAt st resPtr csA ⋆
        (if resPtr = aPtr then emp else CaPolyFullAt st aPtr csA) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaPolySlot resPtr ⋆
        (if resPtr = aPtr then emp else CaPolyFullAt st aPtr csA) ⋆ R) m' → Q (0#64, ()) m')
def caPolyMulFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
      (csRes csA csB : List CaElemRef) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (∀ c ∈ csRes, CaElemWf cs c) ∧ (∀ c ∈ csA, CaElemWf cs c) ∧ (∀ c ∈ csB, CaElemWf cs c) ∧
      (∀ c ∈ csA, caFieldScale cs (caElemFieldIdx c) = 1) ∧
      (∀ d ∈ csB, caFieldScale cs (caElemFieldIdx d) = 1) ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆
       (if resPtr = aPtr then
          if resPtr = bPtr then fun m0 => csRes = csA ∧ csA = csB ∧ CaPolyFullAt st resPtr csA m0
          else fun m0 => csRes = csA ∧ (CaPolyFullAt st resPtr csA ⋆ CaPolyFullAt st bPtr csB) m0
        else if resPtr = bPtr then
          fun m0 => csRes = csB ∧ (CaPolyFullAt st resPtr csB ⋆ CaPolyFullAt st aPtr csA) m0
        else if aPtr = bPtr then
          fun m0 => csA = csB ∧ (CaPolyFullAt st resPtr csRes ⋆ CaPolyFullAt st aPtr csA) m0
        else CaPolyFullAt st resPtr csRes ⋆ CaPolyFullAt st aPtr csA ⋆ CaPolyFullAt st bPtr csB) ⋆
       R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
        (csOut : List CaElemRef) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
        let rest :=
          if resPtr = aPtr then if resPtr = bPtr then emp else CaPolyFullAt st' bPtr csB
          else if resPtr = bPtr then CaPolyFullAt st' aPtr csA
          else if aPtr = bPtr then CaPolyFullAt st' aPtr csA
          else CaPolyFullAt st' aPtr csA ⋆ CaPolyFullAt st' bPtr csB
        (rc = 1#64 → (∀ c ∈ csOut, CaElemWf cs' c ∧ caFieldScale cs' (caElemFieldIdx c) = 1) →
          ((∀ c ∈ csA, ∃ v, caDen cs.toRef c = some v) →
           (∀ d ∈ csB, ∃ v, caDen cs.toRef d = some v) →
           (∀ c ∈ csOut, ∃ v, caDen cs'.toRef c = some v) ∧
           ∀ z : CComplex, evalCaPolyD cs'.toRef csOut z =
             CComplex.cMul (evalCaPolyD cs.toRef csA z) (evalCaPolyD cs.toRef csB z)) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaPolyFullAt st' resPtr csOut ⋆ rest ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaPolySlot resPtr ⋆ rest ⋆ R) m' →
            Q (0#64, ()) m')
def caPolySetRootsFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, rootsPtr, n, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
      (csRes roots : List CaElemRef) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ roots.length = n.toNat ∧
      (∀ c ∈ csRes, CaElemWf cs c) ∧ (∀ r ∈ roots, CaElemWf cs r) ∧
      (∀ r ∈ roots, caFieldScale cs (caElemFieldIdx r) = 1) ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaPolyFullAt st resPtr csRes ⋆
       CaFullArrayAt st rootsPtr roots ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
        (csOut : List CaElemRef) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
        (rc = 1#64 → (∀ c ∈ csOut, CaElemWf cs' c) →
          ((∀ r ∈ roots, ∃ v, caDen cs.toRef r = some v) →
            ∀ z : CComplex, evalCaPolyD cs'.toRef csOut z =
              roots.foldl (fun acc r =>
                CComplex.cMul acc (CComplex.cSub z ((caDen cs.toRef r).getD (0, 0)))) (1, 0)) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaPolyFullAt st' resPtr csOut ⋆
           CaFullArrayAt st' rootsPtr roots ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaPolySlot resPtr ⋆
           CaFullArrayAt st' rootsPtr roots ⋆ R) m' → Q (0#64, ()) m')
def caPolyEvaluateFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, pPtr, xPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
      (coeffs : List CaElemRef) (x : CaElemRef) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (∀ c ∈ coeffs, CaElemWf cs c) ∧ CaElemWf cs x ∧
      (∀ c ∈ coeffs, caFieldScale cs (caElemFieldIdx c) = 1) ∧
      caFieldScale cs (caElemFieldIdx x) = 1 ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaPolyFullAt st pPtr coeffs ⋆
       CaUnaryPre L st cs resPtr xPtr x R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
        (rc = 1#64 → CaElemWf cs' xr →
          (∀ zx : CComplex, caDen cs.toRef x = some zx →
            (∀ c ∈ coeffs, ∃ v, caDen cs.toRef c = some v) →
            caDen cs'.toRef xr = some (evalCaPolyD cs.toRef coeffs zx)) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaPolyFullAt st' pPtr coeffs ⋆
           CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaPolyFullAt st' pPtr coeffs ⋆
           CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')

/-! ## 7. `CaMat` Function Contracts (`95`–`107`, Exact `flintCaMat_fns` Order) -/

def caCSum (f : Nat → CComplex) : Nat → CComplex
  | 0 => (0, 0)
  | n + 1 => CComplex.cAdd (caCSum f n) (f n)
def caListAllRat (es : List CaElemRef) : Bool :=
  es.all fun x => match x with | .rat _ => true | _ => false
def caMatAsFmpq (r c : Nat) (es : List CaElemRef) : FmpqMat :=
  ⟨r, c, es.map fun x => match x with | .rat q => q | _ => 0⟩
def caMatZeroFullSpec : Spec [i64, i64] [] := fun (ctxPtr, matPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (r c : Nat)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ CaMatFullSlot matPtr r c ⋆ R) m ∧
    ∀ (ar' : ArenaState) (m' : Mem 64), ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctxPtr st ar' cs ⋆
       CaMatFullAt st matPtr r c (List.replicate (r * c) (.rat 0)) ⋆ R) m' → Q () m'
def caMatOneFullSpec : Spec [i64, i64] [] := fun (ctxPtr, matPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (r c : Nat)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ CaMatFullSlot matPtr r c ⋆ R) m ∧
    let es := List.ofFn fun idx : Fin (r * c) =>
      if idx.1 / c = idx.1 % c then CaElemRef.rat 1 else .rat 0
    ∀ (ar' : ArenaState) (m' : Mem 64), ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaMatFullAt st matPtr r c es ⋆ R) m' → Q () m'
def caMatSetFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, matPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
    (r c : Nat) (es : List CaElemRef) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (∀ e ∈ es, CaElemWf cs e) ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆
     (if resPtr = matPtr then CaMatFullAt st resPtr r c es
      else CaMatFullSlot resPtr r c ⋆ CaMatFullAt st matPtr r c es) ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaMatFullAt st resPtr r c es ⋆
        (if resPtr = matPtr then emp else CaMatFullAt st matPtr r c es) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaMatFullSlot resPtr r c ⋆
        (if resPtr = matPtr then emp else CaMatFullAt st matPtr r c es) ⋆ R) m' →
        Q (0#64, ()) m')
def caMatHilbertFullSpec : Spec [i64, i64] [i64] := fun (ctxPtr, matPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (r c : Nat)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ CaMatFullSlot matPtr r c ⋆ R) m ∧
    let es := List.ofFn fun idx : Fin (r * c) =>
      CaElemRef.rat ((1 : Rat) / (((idx.1 / c) + (idx.1 % c) + 1 : Nat) : Rat))
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → (CaCtxFullAt L ctxPtr st' ar' cs ⋆ CaMatFullAt st' matPtr r c es ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs ⋆ CaMatFullSlot matPtr r c ⋆ R) m' →
        Q (0#64, ()) m')
def caMatDftFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, matPtr, nBv, dir, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (r c : Nat)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (CaCtxFullAt L ctxPtr st ar cs ⋆ CaMatFullSlot matPtr r c ⋆ R) m ∧
      let N := nBv.toNat
      let ζ := caComplexExp (0, CReal.ofRat (2 / (N : Rat)) * cPi)
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
        (es : List CaElemRef) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → cs.Extends cs' →
        (cs.LogNonzero → cs'.LogNonzero) →
        (rc = 1#64 → 1 ≤ N → r = N → c = N → es.length = N * N →
          (∀ e ∈ es, CaElemWf cs' e) →
          (∀ i j, i < N → j < N →
            let rem := (i * j) % N
            let want : CComplex :=
              if 0 < dir.toInt then caComplexDiv (caComplexPow ζ rem) (CReal.ofRat (N : Rat), 0)
              else caComplexPow ζ (if rem = 0 then 0 else N - rem)
            caDen cs'.toRef (es.getD (i * N + j) (.rat 0)) = some want) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaMatFullAt st' matPtr N N es ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaMatFullSlot matPtr r c ⋆ R) m' →
            Q (0#64, ()) m')
def caMatMulFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
      (r k c : Nat) (esA esB : List CaElemRef) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (∀ e ∈ esA, CaElemWf cs e) ∧ (∀ e ∈ esB, CaElemWf cs e) ∧
      (∀ e ∈ esA, caFieldScale cs (caElemFieldIdx e) = 1) ∧
      (∀ e ∈ esB, caFieldScale cs (caElemFieldIdx e) = 1) ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆
       (if resPtr = aPtr then
          if resPtr = bPtr then
            fun m0 => r = k ∧ k = c ∧ esA = esB ∧ CaMatFullAt st resPtr r c esA m0
          else fun m0 => k = c ∧ (CaMatFullAt st resPtr r k esA ⋆ CaMatFullAt st bPtr k c esB) m0
        else if resPtr = bPtr then
          fun m0 => r = k ∧ (CaMatFullAt st resPtr k c esB ⋆ CaMatFullAt st aPtr r k esA) m0
        else if aPtr = bPtr then
          fun m0 => r = k ∧ k = c ∧ esA = esB ∧
            (CaMatFullSlot resPtr r c ⋆ CaMatFullAt st aPtr r k esA) m0
        else CaMatFullSlot resPtr r c ⋆ CaMatFullAt st aPtr r k esA ⋆
             CaMatFullAt st bPtr k c esB) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
        (esOut : List CaElemRef) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
        let rest :=
          if resPtr = aPtr then if resPtr = bPtr then emp else CaMatFullAt st' bPtr k c esB
          else if resPtr = bPtr then CaMatFullAt st' aPtr r k esA
          else if aPtr = bPtr then CaMatFullAt st' aPtr r k esA
          else CaMatFullAt st' aPtr r k esA ⋆ CaMatFullAt st' bPtr k c esB
        (rc = 1#64 → esOut.length = r * c →
          (∀ e ∈ esOut, CaElemWf cs' e ∧ caFieldScale cs' (caElemFieldIdx e) = 1) →
          ((∀ e ∈ esA, ∃ v, caDen cs.toRef e = some v) →
           (∀ e ∈ esB, ∃ v, caDen cs.toRef e = some v) →
           ∀ i j, i < r → j < c →
             caDen cs'.toRef (esOut.getD (i * c + j) (.rat 0)) =
               some (caCSum (fun t =>
                 CComplex.cMul ((caDen cs.toRef (esA.getD (i * k + t) (.rat 0))).getD (0, 0))
                               ((caDen cs.toRef (esB.getD (t * c + j) (.rat 0))).getD (0, 0))) k)) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaMatFullAt st' resPtr r c esOut ⋆ rest ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaMatFullSlot resPtr r c ⋆ rest ⋆ R) m' →
            Q (0#64, ()) m')
def caMatSubFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
      (r c : Nat) (esA esB : List CaElemRef) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (∀ e ∈ esA, CaElemWf cs e) ∧ (∀ e ∈ esB, CaElemWf cs e) ∧
      (∀ i, i < r * c →
        CaFieldCompatible cs (caElemFieldIdx (esA.getD i (.rat 0)))
          (caElemFieldIdx (esB.getD i (.rat 0)))) ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆
       (if resPtr = aPtr then
          if resPtr = bPtr then fun m0 => esA = esB ∧ CaMatFullAt st resPtr r c esA m0
          else CaMatFullAt st resPtr r c esA ⋆ CaMatFullAt st bPtr r c esB
        else if resPtr = bPtr then CaMatFullAt st resPtr r c esB ⋆ CaMatFullAt st aPtr r c esA
        else if aPtr = bPtr then
          fun m0 => esA = esB ∧ (CaMatFullSlot resPtr r c ⋆ CaMatFullAt st aPtr r c esA) m0
        else CaMatFullSlot resPtr r c ⋆ CaMatFullAt st aPtr r c esA ⋆
             CaMatFullAt st bPtr r c esB) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
        (esOut : List CaElemRef) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
        let rest :=
          if resPtr = aPtr then if resPtr = bPtr then emp else CaMatFullAt st' bPtr r c esB
          else if resPtr = bPtr then CaMatFullAt st' aPtr r c esA
          else if aPtr = bPtr then CaMatFullAt st' aPtr r c esA
          else CaMatFullAt st' aPtr r c esA ⋆ CaMatFullAt st' bPtr r c esB
        (rc = 1#64 → esOut.length = r * c → (∀ e ∈ esOut, CaElemWf cs' e) →
          (∀ i, i < r * c → ∀ za zb : CComplex,
            caDen cs.toRef (esA.getD i (.rat 0)) = some za →
            caDen cs.toRef (esB.getD i (.rat 0)) = some zb →
            caDen cs'.toRef (esOut.getD i (.rat 0)) = some (CComplex.cSub za zb)) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaMatFullAt st' resPtr r c esOut ⋆ rest ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaMatFullSlot resPtr r c ⋆ rest ⋆ R) m' →
            Q (0#64, ()) m')
def caMatTraceFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, resPtr, matPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState)
    (n : Nat) (es : List CaElemRef) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (∀ e ∈ es, CaElemWf cs e) ∧
    (∀ e ∈ es, caFieldScale cs (caElemFieldIdx e) = 1) ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot resPtr ⋆ CaMatFullAt st matPtr n n es ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
        ((∀ e ∈ es, ∃ v, caDen cs.toRef e = some v) →
          caDen cs'.toRef xr = some (caCSum (fun i =>
            (caDen cs.toRef (es.getD (i * n + i) (.rat 0))).getD (0, 0)) n)) →
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆
         CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆
         CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (0#64, ()) m')
def caMatIsFmpqFullSpec : Spec [i64] [i64] := fun (matPtr, ()) m Q _ =>
  ∃ (st : PoolState) (r c : Nat) (es : List CaElemRef) (R : Mem 64 → Prop), st.Wf ∧
    (∀ e ∈ es, match e with
      | .rat _ => True | .nf fi _ => 0 < fi ∧ fi < 2 ^ 64
      | .mpolyQ fi _ _ => 0 < fi ∧ fi < 2 ^ 64 | .special tag => 0 < tag ∧ tag < 2 ^ 64) ∧
    (CaMatFullAt st matPtr r c es ⋆ R) m ∧ Q (if caListAllRat es then 1#64 else 0#64, ()) m
def caMatToFmpqMatFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, qmPtr, matPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (r c : Nat)
    (es : List CaElemRef) (R : Mem 64 → Prop), st.Wf ∧ ar.Wf ∧ caListAllRat es = true ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ region qmPtr 24 ⋆ CaMatFullAt st matPtr r c es ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → ar'.Wf →
      ar.Extends ar' → (rc = 1#64 → (CaCtxFullAt L ctxPtr st ar' cs ⋆
        FmpqMatAt st qmPtr (caMatAsFmpq r c es) ⋆ CaMatFullAt st matPtr r c es ⋆ R) m' →
        Q (1#64, ()) m') ∧ (rc = 0#64 → (CaCtxFullAt L ctxPtr st ar' cs ⋆ region qmPtr 24 ⋆
        CaMatFullAt st matPtr r c es ⋆ R) m' → Q (0#64, ()) m')
def caMatDetFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, detPtr, matPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (n : Nat)
    (es : List CaElemRef) (R : Mem 64 → Prop), st.Wf ∧ ar.Wf ∧ cs.LogNonzero ∧
    cs.precLim.toNat < 2 ^ 63 ∧ (∀ e ∈ es, CaElemWf cs e) ∧
    (∀ e ∈ es, caFieldScale cs (caElemFieldIdx e) = 1) ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot detPtr ⋆ CaMatFullAt st matPtr n n es ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr → (caListAllRat es = true →
          caDen cs'.toRef xr = some (CReal.ofRat (qMatDet (caMatAsFmpq n n es)), 0)) →
        (n = 0 → caDen cs'.toRef xr = some (1, 0)) →
        (n = 1 → ∀ z, caDen cs.toRef (es.getD 0 (.rat 0)) = some z → caDen cs'.toRef xr = some z) →
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' detPtr xr ⋆
         CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot detPtr ⋆
         CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (0#64, ()) m')
def caMatCharpolyFullSpec : Spec [i64, i64, i64] [i64] := fun (ctxPtr, cpPtr, matPtr, ()) m Q _ =>
  ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (n : Nat)
    (csOld es : List CaElemRef) (R : Mem 64 → Prop), st.Wf ∧ ar.Wf ∧ (∀ c ∈ csOld, CaElemWf cs c) ∧
    (∀ e ∈ es, CaElemWf cs e) ∧ (∀ e ∈ es, caFieldScale cs (caElemFieldIdx e) = 1) ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ CaPolyFullAt st cpPtr csOld ⋆
     CaMatFullAt st matPtr n n es ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (cpCs : List CaElemRef) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      CaStep st st' ar ar' cs cs' → (rc = 1#64 → cpCs.length = n + 1 →
        (∀ c ∈ cpCs, CaElemWf cs' c) → (caListAllRat es = true → ∀ z : CComplex,
          evalCaPolyD cs'.toRef cpCs z = evalQPolyC (charpoly (caMatAsFmpq n n es)) z) →
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaPolyFullAt st' cpPtr cpCs ⋆
         CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaPolySlot cpPtr ⋆
         CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (0#64, ()) m')
def caMatEigenvaluesFullSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, eigsPtr, cntPtr, matPtr, ()) m Q _ =>
    ∃ (L : CaCtxLayout) (st : PoolState) (ar : ArenaState) (cs : CaCtxState) (n : Nat)
      (es : List CaElemRef) (wOld : BitVec 64) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (∀ e ∈ es, CaElemWf cs e) ∧
      (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlotsAt eigsPtr n ⋆ cell64 cntPtr wOld ⋆
       CaMatFullAt st matPtr n n es ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
        (eigs : List CaElemRef) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
        cs.Extends cs' → (cs.LogNonzero → cs'.LogNonzero) → (rc = 1#64 → eigs.length ≤ n →
          (∀ e ∈ eigs, CaElemWf cs' e) → (caListAllRat es = true → ∀ e ∈ eigs, ∃ z : CComplex,
            caDen cs'.toRef e = some z ∧ evalQPolyC (charpoly (caMatAsFmpq n n es)) z = (0, 0)) →
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullArrayAt st' eigsPtr eigs ⋆
           CaFullSlotsAt (eigsPtr + BitVec.ofNat 64 (144 * eigs.length)) (n - eigs.length) ⋆
           cell64 cntPtr (BitVec.ofNat 64 eigs.length) ⋆ CaMatFullAt st' matPtr n n es ⋆ R) m' →
            Q (1#64, ()) m') ∧ (rc = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆
           CaFullSlotsAt eigsPtr n ⋆ cell64 cntPtr wOld ⋆ CaMatFullAt st' matPtr n n es ⋆ R) m' →
            Q (0#64, ()) m')

/-! ## 8. Complete `107`-Row Spec Table (`flintCaFullSpecs`) & Capability Accessors -/

open CaDeps (dSE) in
def flintCaFieldFullSpecs : List SpecEntry :=
  [ dSE "ca_field_arena_alloc" caFieldArenaAllocSpec, dSE "ca_init" caInitFullSpec
  , dSE "ca_copy_struct" caCopyStructFullSpec, dSE "ca_structural_equal" caStructuralEqualFullSpec
  , dSE "ca_ctx_init" caCtxInitFullSpec, dSE "ca_ctx_set_option" caCtxSetOptionFullSpec
  , dSE "ca_ext_copy_qqbar" caExtCopyQqbarFullSpec
  , dSE "ca_ctx_ext_find_or_add_const" caCtxExtFindOrAddConstFullSpec
  , dSE "ca_ctx_ext_find_or_add_qqbar" caCtxExtFindOrAddQqbarFullSpec
  , dSE "ca_ctx_ext_find_or_add_unary" caCtxExtFindOrAddUnaryFullSpec
  , dSE "ca_ctx_field_qq" caCtxFieldQqFullSpec
  , dSE "ca_ctx_field_nf_from_ext" caCtxFieldNfFromExtFullSpec
  , dSE "ca_field_var_pos" caFieldVarPosFullSpec, dSE "ca_mpoly_remap" caMpolyRemapFullSpec
  , dSE "ca_mpoly_from_fmpz_poly_var" caMpolyFromFmpzPolyVarFullSpec
  , dSE "ca_arg_to_integral_mpoly" caArgToIntegralMpolyFullSpec
  , dSE "ca_field_build_ideal_algebraic" caFieldBuildIdealAlgebraicFullSpec
  , dSE "ca_collect_exts_desc" caCollectExtsDescFullSpec
  , dSE "ca_ctx_field_mpoly_from_exts" caCtxFieldMpolyFromExtsFullSpec
  , dSE "ca_field_build_ideal_vieta" caFieldBuildIdealVietaFullSpec
  , dSE "ca_reduce_in_field" caReduceInFieldFullSpec
  , dSE "ca_bi_pow_u64" caBiPowU64FullSpec
  , dSE "ca_mpoly_homog_scale" caMpolyHomogScaleFullSpec
  , dSE "ca_mpoly_q_rescale" caMpolyQRescaleFullSpec
  , dSE "ca_lift_to_field" caLiftToFieldFullSpec
  , dSE "ca_field_join" caFieldJoinFullSpec, dSE "ca_eval_fmpz_poly_acb" caEvalFmpzPolyAcbFullSpec
  , dSE "ca_qqbar_refine_acb" caQqbarRefineAcbFullSpec
  , dSE "ca_eval_mpoly_from_cached" caEvalMpolyFromCachedFullSpec
  , dSE "ca_eval_ca_from_cached" caEvalCaFromCachedFullSpec
  , dSE "ca_field_eval_ext_acb" caFieldEvalExtAcbFullSpec, dSE "ca_eval_acb" caEvalAcbFullSpec ]
open CaDeps (dSE) in
def flintCaOnlyFullSpecs : List SpecEntry :=
  [ dSE "ca_zero" caZeroFullSpec, dSE "ca_one" caOneFullSpec, dSE "ca_set" caSetFullSpec
  , dSE "ca_set_si" caSetSiFullSpec, dSE "ca_set_fmpz" caSetFmpzFullSpec
  , dSE "ca_set_fmpq" caSetFmpqFullSpec, dSE "ca_get_fmpq" caGetFmpqFullSpec
  , dSE "ca_get_acb" caGetAcbFullSpec, dSE "ca_set_ext_gen" caSetExtGenFullSpec
  , dSE "ca_set_qqbar" caSetQqbarFullSpec, dSE "ca_i" caIFullSpec, dSE "ca_pi" caPiFullSpec
  , dSE "ca_log2_const" caLog2ConstFullSpec, dSE "ca_neg" caNegFullSpec
  , dSE "ca_addsub" caAddsubFullSpec, dSE "ca_add" caAddFullSpec, dSE "ca_sub" caSubFullSpec
  , dSE "ca_mul" caMulFullSpec, dSE "ca_sqr" caSqrFullSpec
  , dSE "ca_inv_quad_monomial_fast" caInvQuadMonomialFastFullSpec, dSE "ca_inv" caInvFullSpec
  , dSE "ca_div" caDivFullSpec, dSE "ca_add_si" caAddSiFullSpec, dSE "ca_sub_si" caSubSiFullSpec
  , dSE "ca_mul_si" caMulSiFullSpec, dSE "ca_div_si" caDivSiFullSpec
  , dSE "ca_pow_ui" caPowUiFullSpec, dSE "ca_pow_si" caPowSiFullSpec
  , dSE "ca_conj_ext_gen" caConjExtGenFullSpec, dSE "ca_eval_mpoly_ca" caEvalMpolyCaFullSpec
  , dSE "ca_conj" caConjFullSpec, dSE "ca_re" caReFullSpec, dSE "ca_im" caImFullSpec
  , dSE "ca_abs2" caAbs2FullSpec, dSE "ca_bi_isqrt_exact" caBiIsqrtExactFullSpec
  , dSE "ca_br_sqrt_exact" caBrSqrtExactFullSpec
  , dSE "ca_sqrt_squarefree_int" caSqrtSquarefreeIntFullSpec
  , dSE "ca_sqrt_pos_int" caSqrtPosIntFullSpec, dSE "ca_sqrt_rat" caSqrtRatFullSpec
  , dSE "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec
  , dSE "ca_sqrt_denest_nf" caSqrtDenestNfFullSpec, dSE "ca_sqrt" caSqrtFullSpec
  , dSE "ca_abs" caAbsFullSpec, dSE "ca_root_of_unity" caRootOfUnityFullSpec
  , dSE "ca_exp_single" caExpSingleFullSpec, dSE "ca_exp" caExpFullSpec
  , dSE "ca_cos" caCosFullSpec, dSE "ca_sin" caSinFullSpec
  , dSE "ca_log_add_pos_int" caLogAddPosIntFullSpec, dSE "ca_log" caLogFullSpec
  , dSE "ca_atan" caAtanFullSpec, dSE "ca_atanh" caAtanhFullSpec
  , dSE "ca_ext_is_i" caExtIsIFullSpec
  , dSE "ca_check_log_lincomb_zero_cand" caCheckLogLincombZeroCandFullSpec
  , dSE "ca_simplify_logs_is_zero" caSimplifyLogsIsZeroFullSpec
  , dSE "ca_check_is_zero" caCheckIsZeroFullSpec, dSE "ca_check_equal" caCheckEqualFullSpec ]
open CaDeps (dSE) in
def flintCaPolyFullSpecs : List SpecEntry :=
  [ dSE "ca_poly_fit_length" caPolyFitLengthFullSpec
  , dSE "ca_poly_normalise" caPolyNormaliseFullSpec, dSE "ca_poly_zero" caPolyZeroFullSpec
  , dSE "ca_poly_one" caPolyOneFullSpec, dSE "ca_poly_set" caPolySetFullSpec
  , dSE "ca_poly_mul" caPolyMulFullSpec, dSE "ca_poly_set_roots" caPolySetRootsFullSpec
  , dSE "ca_poly_evaluate" caPolyEvaluateFullSpec ]
open CaDeps (dSE) in
def flintCaMatFullSpecs : List SpecEntry :=
  [ dSE "ca_mat_zero" caMatZeroFullSpec, dSE "ca_mat_one" caMatOneFullSpec
  , dSE "ca_mat_set" caMatSetFullSpec, dSE "ca_mat_hilbert" caMatHilbertFullSpec
  , dSE "ca_mat_dft" caMatDftFullSpec, dSE "ca_mat_mul" caMatMulFullSpec
  , dSE "ca_mat_sub" caMatSubFullSpec, dSE "ca_mat_trace" caMatTraceFullSpec
  , dSE "ca_mat_is_fmpq" caMatIsFmpqFullSpec, dSE "ca_mat_to_fmpq_mat" caMatToFmpqMatFullSpec
  , dSE "ca_mat_det" caMatDetFullSpec, dSE "ca_mat_charpoly" caMatCharpolyFullSpec
  , dSE "ca_mat_eigenvalues" caMatEigenvaluesFullSpec ]
/-- Complete `107`-row Calcium spec table matching
`flintCaField_fns ++ flintCa_fns ++ flintCaPoly_fns ++ flintCaMat_fns` verbatim. -/
def flintCaFullSpecs : List SpecEntry :=
  flintCaFieldFullSpecs ++ flintCaOnlyFullSpecs ++ flintCaPolyFullSpecs ++ flintCaMatFullSpecs
end
public section
theorem has_caFull_of_mem {Γ : Env} {nm : String} {ps rs : List Ty} {S : Spec ps rs}
    (h : Γ.Sat flintCaFullSpecs) (hm : ⟨nm, ps, rs, S, false⟩ ∈ flintCaFullSpecs) : Γ.Has nm S :=
  h.has_of_noExit_false hm rfl
theorem has_caDeps_of_mem {Γ : Env} {nm : String} {ps rs : List Ty} {S : Spec ps rs}
    (h : Γ.Sat CaDeps.caDepsSpecs) (hm : ⟨nm, ps, rs, S, false⟩ ∈ CaDeps.caDepsSpecs) :
    Γ.Has nm S := h.has_of_noExit_false hm rfl
end
end LeanQbe.T.Examples.Flint.Spec
