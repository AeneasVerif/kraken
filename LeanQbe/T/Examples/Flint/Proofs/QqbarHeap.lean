/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
public import LeanQbe.T.Examples.Flint.Proofs.ArfConv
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
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

/-!
# Shared FrameCalc Separation-Logic & Aliasing Kit for FLINT `qqbar` (`Proofs/QqbarHeap.lean`)

Reusable zero-duplication separation-logic combinators (`set_option framecalc.check true`,
`<= std3`, `0` `sorry`) shared by `QqbarCore`, `QqbarEval`, `QqbarBasic`, `QqbarFactor`,
`QqbarUnary`, and `QqbarOps`:
1. `MonoHeap` instances for `QqbarUnaryDomRest`, `QqbarBinDomRest`, `QqbarCmpPairDom`,
   `FmpzPolyUnaryCapRest`, `FmpzPolyBinCapRest`, `ArbCmpPair`, `ArbUnaryRest`, `ArfUnaryRest`.
2. `QqbarCtxPtrs` field loaders and lossless splitting/repacking with `FlintPolyCtxPtrs`,
   `ArbCtxPtrs`, `AcbCtxPtrs`, `BiPool.At`, `FlintArenaAt`, and mark/release arena frames.
3. Generic `region` carving & collapsing (`cell64`, `BigRat.Slot`, `MagSlot`, `ArfSlot`,
   `ArbSlot`, `AcbSlot`, `FmpzPolyHdrSlot`, `QqbarHdrSlot`, `array64`) + `ArbCtxPtrs` scratch
   frame restoration.
4. `ArbAt`/`AcbAt`/`QqbarIsoAt`/`QqbarSlot` pack/unpack, `WithDom` splitting, and aliasing
   bundle combinators (`QqbarUnaryDom*`, `QqbarBinDom*`, `QqbarCmpPairDom`).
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
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Monotonicity & `MonoHeap` Instances for `QqbarFull` Bundles -/

theorem q_arbAt_mono {st st' : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hExt : st.Extends st') (h : ArbAt st p v m) : ArbAt st' p v m := by
  obtain ⟨mv, rv, hrel, hsep⟩ := h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hsep
  exact ⟨mv, rv, hrel, sep_iff.mpr ⟨m1, m2, hu, hd, ArfAt.mono hExt h1, h2⟩⟩

theorem q_acbAt_mono {st st' : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hExt : st.Extends st') (h : AcbAt st p v m) : AcbAt st' p v m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, hu, hd, q_arbAt_mono hExt h1, q_arbAt_mono hExt h2⟩

theorem q_qqbarIsoAt_mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly} {z : CComplex}
    {m : Mem 64} (hExt : st.Extends st') (h : QqbarIsoAt st p P z m) :
    QqbarIsoAt st' p P z m := by
  obtain ⟨enc, hne, hev, hcon, huniq, hsep⟩ := h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hsep
  exact ⟨enc, hne, hev, hcon, huniq,
    sep_iff.mpr ⟨m1, m2, hu, hd, FmpzPolyAt.mono hExt h1, q_acbAt_mono hExt h2⟩⟩

theorem q_qqbarIsoAt_withDom_mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly} {z : CComplex}
    {d : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (h : WithDom (QqbarIsoAt st p P z) d m) : WithDom (QqbarIsoAt st' p P z) d m :=
  ⟨q_qqbarIsoAt_mono hExt h.1, h.2⟩

theorem q_fmpzPolyAtCap_withDom_mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {alloc : Nat} {d : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (h : WithDom (FmpzPolyAtCap st p P alloc) d m) : WithDom (FmpzPolyAtCap st' p P alloc) d m :=
  ⟨FmpzPolyAtCap.mono hExt h.1, h.2⟩

theorem QqbarUnaryDomRest.mono {st st' : PoolState} {resPtr xPtr : BitVec 64} {Px : FmpzPoly}
    {zx : CComplex} {dX : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (h : QqbarUnaryDomRest st resPtr xPtr Px zx dX m) :
    QqbarUnaryDomRest st' resPtr xPtr Px zx dX m := by
  unfold QqbarUnaryDomRest at h ⊢
  by_cases heq : resPtr = xPtr
  · simp only [heq, ↓reduceIte] at h ⊢; exact h
  · simp only [heq, ↓reduceIte] at h ⊢; exact q_qqbarIsoAt_withDom_mono hExt h

theorem QqbarBinDomRest.mono {st st' : PoolState} {resPtr xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st')
    (h : QqbarBinDomRest st resPtr xPtr yPtr Px Py zx zy dX dY m) :
    QqbarBinDomRest st' resPtr xPtr yPtr Px Py zx zy dX dY m := by
  unfold QqbarBinDomRest at h ⊢
  by_cases h1 : resPtr = xPtr
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : xPtr = yPtr
    · simp only [h2, ↓reduceIte] at h ⊢; exact h
    · simp only [h2, ↓reduceIte] at h ⊢; exact q_qqbarIsoAt_withDom_mono hExt h
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : resPtr = yPtr
    · simp only [h2, ↓reduceIte] at h ⊢; exact q_qqbarIsoAt_withDom_mono hExt h
    · simp only [h2, ↓reduceIte] at h ⊢
      by_cases h3 : xPtr = yPtr
      · simp only [h3, ↓reduceIte] at h ⊢; exact q_qqbarIsoAt_withDom_mono hExt h
      · simp only [h3, ↓reduceIte] at h ⊢
        have h' := sep_mono (P' := WithDom (QqbarIsoAt st' xPtr Px zx) dX)
          (fun _ ha => q_qqbarIsoAt_withDom_mono hExt ha) h
        have h'' : (WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆
            WithDom (QqbarIsoAt st' xPtr Px zx) dX) m := by framecalc using h'
        have h''' := sep_mono (P' := WithDom (QqbarIsoAt st' yPtr Py zy) dY)
          (fun _ hb => q_qqbarIsoAt_withDom_mono hExt hb) h''
        framecalc using h'''

theorem QqbarCmpPairDom.mono {st st' : PoolState} {xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dX dY : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (h : QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY m) :
    QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY m := by
  unfold QqbarCmpPairDom at h ⊢
  by_cases heq : xPtr = yPtr
  · simp only [heq, ↓reduceIte] at h ⊢
    exact ⟨h.1, h.2.1, q_qqbarIsoAt_withDom_mono hExt h.2.2⟩
  · simp only [heq, ↓reduceIte] at h ⊢
    have h' := sep_mono (P' := WithDom (QqbarIsoAt st' xPtr Px zx) dX)
      (fun _ ha => q_qqbarIsoAt_withDom_mono hExt ha) h
    have h'' : (WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆
        WithDom (QqbarIsoAt st' xPtr Px zx) dX) m := by framecalc using h'
    have h''' := sep_mono (P' := WithDom (QqbarIsoAt st' yPtr Py zy) dY)
      (fun _ hb => q_qqbarIsoAt_withDom_mono hExt hb) h''
    framecalc using h'''

theorem FmpzPolyUnaryCapRest.monoQ {st st' : PoolState} {resPtr aPtr : BitVec 64} {A : FmpzPoly}
    {allocA : Nat} {dA : BitVec 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (h : FmpzPolyUnaryCapRest st resPtr aPtr A allocA dA m) :
    FmpzPolyUnaryCapRest st' resPtr aPtr A allocA dA m := by
  unfold FmpzPolyUnaryCapRest at h ⊢
  by_cases heq : resPtr = aPtr
  · simp only [heq, ↓reduceIte] at h ⊢; exact h
  · simp only [heq, ↓reduceIte] at h ⊢; exact q_fmpzPolyAtCap_withDom_mono hExt h

instance (resPtr xPtr : BitVec 64) (Px : FmpzPoly) (zx : CComplex) (dX : BitVec 64 → Prop) :
    MonoHeap (fun st : PoolState => QqbarUnaryDomRest st resPtr xPtr Px zx dX) where
  mono hExt h := QqbarUnaryDomRest.mono hExt h

instance (resPtr xPtr yPtr : BitVec 64) (Px Py : FmpzPoly) (zx zy : CComplex)
    (dX dY : BitVec 64 → Prop) :
    MonoHeap (fun st : PoolState => QqbarBinDomRest st resPtr xPtr yPtr Px Py zx zy dX dY) where
  mono hExt h := QqbarBinDomRest.mono hExt h

instance (xPtr yPtr : BitVec 64) (Px Py : FmpzPoly) (zx zy : CComplex)
    (dX dY : BitVec 64 → Prop) :
    MonoHeap (fun st : PoolState => QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY) where
  mono hExt h := QqbarCmpPairDom.mono hExt h

instance (resPtr aPtr : BitVec 64) (A : FmpzPoly) (allocA : Nat) (dA : BitVec 64 → Prop) :
    MonoHeap (fun st : PoolState => FmpzPolyUnaryCapRest st resPtr aPtr A allocA dA) where
  mono hExt h := FmpzPolyUnaryCapRest.monoQ hExt h

/-! ## 2. `QqbarCtxPtrs` & `ArbCtxPtrs` / `AcbCtxPtrs` / `FlintPolyCtxPtrs` Bridges -/

theorem arbCtxPtrs_to_acbCtx {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    cap < 2 ^ 58 ∧ 0 < scr.toNat ∧ scr.toNat + cap < 2 ^ 64 ∧
    (AcbCtxPtrs ctx pool st scr cap ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨h1, h2, h3, hm1⟩, hm2⟩ := sep_iff.mp hm
  exact ⟨h1, h2, h3, sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩⟩

theorem acbCtxPtrs_to_arbCtx {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : cap < 2 ^ 58) (h2 : 0 < scr.toNat) (h3 : scr.toNat + cap < 2 ^ 64)
    (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    (ArbCtxPtrs ctx pool st scr cap ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨h1, h2, h3, hm1⟩, hm2⟩

theorem arbCtxPtrs_load_pool {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    loadVal m i64 ctx = some pool := by
  obtain ⟨_, _, _, ha⟩ := arbCtxPtrs_to_acbCtx hm
  unfold AcbCtxPtrs at ha; exact loadVal_cell64 (by framecalc using ha)

theorem arbCtxPtrs_load_scr {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    loadVal m i64 (ctx + 8#64) = some scr := by
  obtain ⟨_, _, _, ha⟩ := arbCtxPtrs_to_acbCtx hm
  unfold AcbCtxPtrs at ha; exact loadVal_cell64 (by framecalc using ha)

theorem arbCtxPtrs_load_cap {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    loadVal m i64 (ctx + 16#64) = some (BitVec.ofNat 64 cap) := by
  obtain ⟨_, _, _, ha⟩ := arbCtxPtrs_to_acbCtx hm
  unfold AcbCtxPtrs at ha; exact loadVal_cell64 (by framecalc using ha)

theorem arbCtxPtrs_sub_bounds {scrPtr : BitVec 64} {scrCap used : Nat}
    (hcap : scrCap < 2 ^ 58) (hpos : 0 < scrPtr.toNat) (hfit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hle : used ≤ scrCap) :
    scrCap - used < 2 ^ 58 ∧
    0 < (scrPtr + BitVec.ofNat 64 used).toNat ∧
    (scrPtr + BitVec.ofNat 64 used).toNat + (scrCap - used) < 2 ^ 64 := by
  have hadd : (scrPtr + BitVec.ofNat 64 used).toNat = scrPtr.toNat + used := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by omega⟩

theorem arbCtxPtrs_restore_region {ctx pool s0 : BitVec 64} {st : PoolState} {c0 used : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcap : c0 < 2 ^ 58) (hpos : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hle : used ≤ c0)
    (hm : (ArbCtxPtrs ctx pool st (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆
      region s0 used ⋆ R) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) s0) i64 (ctx + 16#64) ∧
    (ArbCtxPtrs ctx pool st s0 c0 ⋆ R)
      (storeMem (storeMem m i64 (ctx + 8#64) s0) i64 (ctx + 16#64) (BitVec.ofNat 64 c0)) := by
  obtain ⟨_, _, _, ha⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs ctx pool st (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆
      (region s0 used ⋆ R)) m)
  unfold AcbCtxPtrs at ha
  have hmerge : (region s0 used ⋆ region (s0 + BitVec.ofNat 64 used) (c0 - used)) =
      region s0 c0 := by
    have hsum : used + (c0 - used) = c0 := by omega
    rw [← hsum]; exact region_merge_eq (by omega) (by omega)
  have h1 : ((region s0 used ⋆ region (s0 + BitVec.ofNat 64 used) (c0 - used)) ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) (s0 + BitVec.ofNat 64 used) ⋆
       cell64 (ctx + 16#64) (BitVec.ofNat 64 (c0 - used)) ⋆ BiPool.At pool st ⋆ R)) m := by
    framecalc using ha
  rw [hmerge] at h1
  obtain ⟨hok1, hm1⟩ := store_cell64 s0 (by framecalc using h1 :
    (cell64 (ctx + 8#64) (s0 + BitVec.ofNat 64 used) ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 16#64) (BitVec.ofNat 64 (c0 - used)) ⋆
       BiPool.At pool st ⋆ region s0 c0 ⋆ R)) m)
  obtain ⟨hok2, hm2⟩ := store_cell64 (BitVec.ofNat 64 c0) (by framecalc using hm1 :
    (cell64 (ctx + 16#64) (BitVec.ofNat 64 (c0 - used)) ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) s0 ⋆ BiPool.At pool st ⋆ region s0 c0 ⋆ R))
      (storeMem m i64 (ctx + 8#64) s0))
  refine ⟨hok1, hok2, acbCtxPtrs_to_arbCtx hcap hpos hfit ?_⟩
  unfold AcbCtxPtrs; framecalc using hm2

theorem qqbarCtxPtrs_unpack {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    cap < 2 ^ 58 ∧ 0 < scr.toNat ∧ scr.toNat + cap < 2 ^ 64 ∧
    (cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆
     cell64 poly pool ⋆ cell64 (poly + 8#64) arena ⋆
     cell64 arb pool ⋆ cell64 (arb + 8#64) scr ⋆ cell64 (arb + 16#64) (BitVec.ofNat 64 cap) ⋆
     BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ region scr cap ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨h1, h2, h3, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h12 : ((cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆
      cell64 poly pool ⋆ cell64 (poly + 8#64) arena ⋆
      cell64 arb pool ⋆ cell64 (arb + 8#64) scr ⋆ cell64 (arb + 16#64) (BitVec.ofNat 64 cap) ⋆
      BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ region scr cap) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨h1, h2, h3, by framecalc using h12⟩

theorem qqbarCtxPtrs_pack {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : cap < 2 ^ 58) (h2 : 0 < scr.toNat) (h3 : scr.toNat + cap < 2 ^ 64)
    (hm : (cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆
      cell64 poly pool ⋆ cell64 (poly + 8#64) arena ⋆
      cell64 arb pool ⋆ cell64 (arb + 8#64) scr ⋆ cell64 (arb + 16#64) (BitVec.ofNat 64 cap) ⋆
      BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ region scr cap ⋆ R) m) :
    (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m := by
  have h0 : ((cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆
      cell64 poly pool ⋆ cell64 (poly + 8#64) arena ⋆
      cell64 arb pool ⋆ cell64 (arb + 8#64) scr ⋆ cell64 (arb + 16#64) (BitVec.ofNat 64 cap) ⋆
      BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ region scr cap) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨h1, h2, h3, hm1⟩, hm2⟩

theorem qqbarCtxPtrs_to_polyCtx {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    cap < 2 ^ 58 ∧ 0 < scr.toNat ∧ scr.toNat + cap < 2 ^ 64 ∧
    (FlintPolyCtxPtrs poly pool arena st ar ⋆
      (cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆ cell64 arb pool ⋆
       cell64 (arb + 8#64) scr ⋆ cell64 (arb + 16#64) (BitVec.ofNat 64 cap) ⋆
       region scr cap ⋆ R)) m := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack hm
  exact ⟨h1, h2, h3, by unfold FlintPolyCtxPtrs; framecalc using hu⟩

theorem qqbarCtxPtrs_of_polyCtx {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : cap < 2 ^ 58) (h2 : 0 < scr.toNat) (h3 : scr.toNat + cap < 2 ^ 64)
    (hm : (FlintPolyCtxPtrs poly pool arena st ar ⋆
      (cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆ cell64 arb pool ⋆
       cell64 (arb + 8#64) scr ⋆ cell64 (arb + 16#64) (BitVec.ofNat 64 cap) ⋆
       region scr cap ⋆ R)) m) :
    (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m := by
  unfold FlintPolyCtxPtrs at hm
  exact qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hm)

theorem qqbarCtxPtrs_to_arbCtx {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    (ArbCtxPtrs arb pool st scr cap ⋆
      (cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆ cell64 poly pool ⋆
       cell64 (poly + 8#64) arena ⋆ FlintArenaAt arena ar ⋆ R)) m := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack hm
  exact acbCtxPtrs_to_arbCtx h1 h2 h3 (by unfold AcbCtxPtrs; framecalc using hu)

theorem qqbarCtxPtrs_of_arbCtx {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbCtxPtrs arb pool st scr cap ⋆
      (cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆ cell64 poly pool ⋆
       cell64 (poly + 8#64) arena ⋆ FlintArenaAt arena ar ⋆ R)) m) :
    (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m := by
  obtain ⟨h1, h2, h3, ha⟩ := arbCtxPtrs_to_acbCtx hm
  unfold AcbCtxPtrs at ha
  exact qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using ha)

theorem qqbarCtxPtrs_enter_frame {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    (QqbarCtxPtrs ctx poly arb pool arena st ar.clearRetired scr cap ⋆
      MemDom ar.retired ⋆ R) m := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack hm
  have he := arena_enter_frame (by framecalc using hu : (FlintArenaAt arena ar ⋆ _) m)
  have hp := qqbarCtxPtrs_pack (R := MemDom ar.retired ⋆ R) (m := m)
    h1 h2 h3 (by framecalc using he)
  framecalc using hp

theorem qqbarCtxPtrs_release_frame {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar0 arF : ArenaState} {cap : Nat} {dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf) (hbuf : arF.bufPtr = ar0.bufPtr) (hcap : arF.cap = ar0.cap)
    (htop : ar0.top ≤ arF.top)
    (hcover : ∀ k, (dDead k ∨ arF.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) k)
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st arF scr cap ⋆
      MemDom dDead ⋆ MemDom ar0.retired ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (QqbarCtxPtrs ctx poly arb pool arena st ar0 scr cap ⋆ R)
      (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack
    (by framecalc using hm : (QqbarCtxPtrs ctx poly arb pool arena st arF scr cap ⋆
      (MemDom dDead ⋆ MemDom ar0.retired ⋆ R)) m)
  obtain ⟨hok, hm1⟩ := arena_release_frame hwfF hbuf hcap htop hcover
    (by framecalc using hu : (FlintArenaAt arena arF ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆
      (cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆ cell64 poly pool ⋆
       cell64 (poly + 8#64) arena ⋆ cell64 arb pool ⋆ cell64 (arb + 8#64) scr ⋆
       cell64 (arb + 16#64) (BitVec.ofNat 64 cap) ⋆ BiPool.At pool st ⋆ region scr cap ⋆ R)) m)
  exact ⟨hok, qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hm1)⟩

/-! ## 3. Region Carving & Collapsing (`Arf`, `Mag`, `Arb`, `Acb`, `BigRat`, `QqbarHdr`) -/

theorem q_arbAt_unpack {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) :
    ∃ (mv : ArfVal) (rv : Option Rat),
      (match (generalizing := false) v with
       | .ball b => mv = .finite b.mid ∧ rv = some b.rad
       | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none) ∧
      (ArfAt st p mv ⋆ MagAt (p + 24#64) rv ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hA, hm2⟩ := sep_iff.mp hm
  obtain ⟨mv, rv, hrel, hm1⟩ := hA
  have h0 : ((ArfAt st p mv ⋆ MagAt (p + 24#64) rv) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  refine ⟨mv, rv, hrel, ?_⟩
  framecalc using h0

theorem q_arbAt_pack {st : PoolState} {p : BitVec 64} {v : ArbVal} {mv : ArfVal} {rv : Option Rat}
    (hrel : match v with
            | .ball b => mv = .finite b.mid ∧ rv = some b.rad
            | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfAt st p mv ⋆ MagAt (p + 24#64) rv ⋆ R) m) :
    (ArbAt st p v ⋆ R) m := by
  have h0 : ((ArfAt st p mv ⋆ MagAt (p + 24#64) rv) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨mv, rv, hrel, hm1⟩, hm2⟩

theorem q_arbAt_to_slot {st : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hm : ArbAt st p v m) : ArbSlot p m := by
  obtain ⟨_, _, _, hsep⟩ := hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hsep
  exact sep_iff.mpr ⟨m1, m2, hu, hd, arfAt_to_slot h1, magAt_to_slot h2⟩

theorem q_acbAt_to_slot {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hm : AcbAt st p v m) : AcbSlot p m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, q_arbAt_to_slot h1, q_arbAt_to_slot h2⟩

theorem q_region8_to_cell64 {p : BitVec 64} {m : Mem 64} (hm : region p 8 m) :
    ∃ v : BitVec 64, cell64 p v m :=
  region8_to_cell64 hm

theorem q_region16_to_bigRatSlot {p : BitVec 64} {m : Mem 64} (hm : region p 16 m) :
    BigRat.Slot p m := by
  rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨w0, hw0⟩ := q_region8_to_cell64 h1
  obtain ⟨w1, hw1⟩ := q_region8_to_cell64 h2
  exact ⟨w0, w1, sep_iff.mpr ⟨m1, m2, hu, hd, hw0, hw1⟩⟩

theorem q_bigRatSlot_to_region16 {p : BitVec 64} {m : Mem 64} (hm : BigRat.Slot p m) :
    region p 16 m := by
  obtain ⟨w0, w1, hsep⟩ := hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hsep
  rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, cell64_to_region h1, cell64_to_region h2⟩

theorem q_bigRatAtRat_to_slot {st : PoolState} {p : BitVec 64} {q : Rat} {m : Mem 64}
    (hm : BigRat.AtRat st p q m) : BigRat.Slot p m := by
  obtain ⟨hn, hd, hsep, _, _⟩ := hm
  exact ⟨hn, hd, hsep⟩

theorem q_acbAt_unpack {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) :
    (ArbAt st p v.1 ⋆ ArbAt st (p + 40#64) v.2 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  have h0 : ((ArbAt st p v.1 ⋆ ArbAt st (p + 40#64) v.2) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩
  framecalc using h0

theorem q_acbAt_pack {st : PoolState} {p : BitVec 64} {v1 v2 : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbAt st p v1 ⋆ ArbAt st (p + 40#64) v2 ⋆ R) m) :
    (AcbAt st p (v1, v2) ⋆ R) m := by
  have h0 : ((ArbAt st p v1 ⋆ ArbAt st (p + 40#64) v2) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩

theorem q_arbSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ R) m) : (ArfSlot p ⋆ MagSlot (p + 24#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  have h0 : ((ArfSlot p ⋆ MagSlot (p + 24#64)) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩
  framecalc using h0

theorem q_arbSlot_pack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfSlot p ⋆ MagSlot (p + 24#64) ⋆ R) m) : (ArbSlot p ⋆ R) m := by
  have h0 : ((ArfSlot p ⋆ MagSlot (p + 24#64)) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩

theorem q_acbSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ R) m) : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  have h0 : ((ArbSlot p ⋆ ArbSlot (p + 40#64)) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩
  framecalc using h0

theorem q_acbSlot_pack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m) : (AcbSlot p ⋆ R) m := by
  have h0 : ((ArbSlot p ⋆ ArbSlot (p + 40#64)) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩

theorem q_region40_to_arbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 40 m) :
    ArbSlot p m := by
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, region24_to_arfSlot h1, region16_to_magSlot h2⟩

theorem q_arbSlot_to_region40 {p : BitVec 64} {m : Mem 64} (hm : ArbSlot p m) :
    region p 40 m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, arfSlot_to_region24 h1, magSlot_to_region16 h2⟩

theorem q_region80_to_acbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 80 m) :
    AcbSlot p m := by
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, q_region40_to_arbSlot h1, q_region40_to_arbSlot h2⟩

theorem q_acbSlot_to_region80 {p : BitVec 64} {m : Mem 64} (hm : AcbSlot p m) :
    region p 80 m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, q_arbSlot_to_region40 h1, q_arbSlot_to_region40 h2⟩

theorem q_region24_to_fmpzPolyHdrSlot {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) :
    FmpzPolyHdrSlot p m := region24_to_arfSlot hm

theorem q_region104_to_qqbarHdrSlot {p : BitVec 64} {m : Mem 64} (hm : region p 104 m) :
    QqbarHdrSlot p m := by
  rw [show (104 : Nat) = 24 + 80 by decide, region_split (by decide)] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, q_region24_to_fmpzPolyHdrSlot h1, q_region80_to_acbSlot h2⟩

theorem q_region_to_array64 :
    ∀ (n : Nat) (p : BitVec 64) {m : Mem 64},
      8 * n ≤ 2 ^ 64 → region p (8 * n) m → ∃ ws : List (BitVec 64), ws.length = n ∧ array64 p ws m
  | 0, p, m, _, hm => ⟨[], rfl, by simpa [array64, region_zero] using hm⟩
  | n + 1, p, m, hfit, hm => by
    have hsum : 8 + 8 * n = 8 * (n + 1) := by omega
    rw [← hsum, region_split (by omega)] at hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨w, hw⟩ := q_region8_to_cell64 h1
    obtain ⟨ws, hlen, hws⟩ := q_region_to_array64 n (p + 8#64) (by omega) h2
    exact ⟨w :: ws, by simp [hlen], sep_iff.mpr ⟨m1, m2, hu, hd, hw, hws⟩⟩

/-! ## 4. `QqbarIsoAt` / `QqbarSlot` Pack/Unpack, `WithDom`, & Aliasing Combinators -/

theorem qqbarIsoAt_unpack {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {z : CComplex}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (QqbarIsoAt st p P z ⋆ R) m) :
    ∃ enc : AcbVal,
      P ≠ [] ∧ evalZPolyC P z = (0, 0) ∧ enc.contains z ∧
      (∀ w : CComplex, enc.contains w → evalZPolyC P w = (0, 0) → w = z) ∧
      (FmpzPolyAt st p P ⋆ AcbAt st (p + 24#64) enc ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨enc, hne, hev, hcon, huniq, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h12 : ((FmpzPolyAt st p P ⋆ AcbAt st (p + 24#64) enc) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨enc, hne, hev, hcon, huniq, by framecalc using h12⟩

theorem qqbarIsoAt_pack {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {z : CComplex}
    {enc : AcbVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : P ≠ []) (hev : evalZPolyC P z = (0, 0)) (hcon : enc.contains z)
    (huniq : ∀ w : CComplex, enc.contains w → evalZPolyC P w = (0, 0) → w = z)
    (hm : (FmpzPolyAt st p P ⋆ AcbAt st (p + 24#64) enc ⋆ R) m) :
    (QqbarIsoAt st p P z ⋆ R) m := by
  have h0 : ((FmpzPolyAt st p P ⋆ AcbAt st (p + 24#64) enc) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨enc, hne, hev, hcon, huniq, hm1⟩, hm2⟩

theorem qqbarIsoAt_to_slot {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {z : CComplex}
    {m : Mem 64} (hm : QqbarIsoAt st p P z m) : QqbarSlot p m := by
  obtain ⟨_, _, _, _, _, hsep⟩ := hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hsep
  exact sep_iff.mpr ⟨m1, m2, hu, hd, fmpzPolyAt_to_slot h1, q_acbAt_to_slot h2⟩

theorem qqbarIsoAt_withDom_unpack {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {z : CComplex}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarIsoAt st p P z) d ⋆ R) m) :
    ∃ (enc : AcbVal) (alloc : Nat) (dP dE : BitVec 64 → Prop),
      P ≠ [] ∧ evalZPolyC P z = (0, 0) ∧ enc.contains z ∧
      (∀ w : CComplex, enc.contains w → evalZPolyC P w = (0, 0) → w = z) ∧
      (∀ k, d k ↔ dP k ∨ dE k) ∧
      (WithDom (FmpzPolyAtCap st p P alloc) dP ⋆ WithDom (AcbAt st (p + 24#64) enc) dE ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨⟨enc, hne, hev, hcon, huniq, hsep⟩, hdom⟩, hm2⟩ := sep_iff.mp hm
  obtain ⟨mP, mE, rfl, hPE, hP, hE⟩ := sep_iff.mp hsep
  obtain ⟨alloc, hPcap⟩ := fmpzPolyAt_to_atCap hP
  refine ⟨enc, alloc, (fun k => k ∈ mP), (fun k => k ∈ mE), hne, hev, hcon, huniq, ?_, ?_⟩
  · intro k; rw [← hdom k, union_eq, mem_union_iff]
  · have h12 : ((WithDom (FmpzPolyAtCap st p P alloc) (fun k => k ∈ mP) ⋆
        WithDom (AcbAt st (p + 24#64) enc) (fun k => k ∈ mE)) ⋆ R) m :=
      sep_iff.mpr ⟨mP ∪ mE, m2, hu, hd,
        sep_iff.mpr ⟨mP, mE, rfl, hPE, ⟨hPcap, fun _ => Iff.rfl⟩, ⟨hE, fun _ => Iff.rfl⟩⟩, hm2⟩
    framecalc using h12

theorem qqbarIsoAt_withDom_pack {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {z : CComplex}
    {enc : AcbVal} {alloc : Nat} {dP dE : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : P ≠ []) (hev : evalZPolyC P z = (0, 0)) (hcon : enc.contains z)
    (huniq : ∀ w : CComplex, enc.contains w → evalZPolyC P w = (0, 0) → w = z)
    (hm : (WithDom (FmpzPolyAtCap st p P alloc) dP ⋆
      WithDom (AcbAt st (p + 24#64) enc) dE ⋆ R) m) :
    (WithDom (QqbarIsoAt st p P z) (fun k => dP k ∨ dE k) ⋆ R) m := by
  have h1 : ((WithDom (FmpzPolyAtCap st p P alloc) dP ⋆
      WithDom (AcbAt st (p + 24#64) enc) dE) ⋆ R) m := by framecalc using hm
  have h2 := sep_mono (fun _ hx => withDom_sep_intro hx) h1
  exact withDom_mono_pred (fun _ h => by
    obtain ⟨mP, mE, hu, hd, hP, hE⟩ := sep_iff.mp h
    exact ⟨enc, hne, hev, hcon, huniq,
      sep_iff.mpr ⟨mP, mE, hu, hd, fmpzPolyAtCap_to_at hP, hE⟩⟩) h2

theorem qqbarSlot_withDom_unpack {p : BitVec 64} {d : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (WithDom (QqbarSlot p) d ⋆ R) m) :
    ∃ (alloc : Nat) (dP dE : BitVec 64 → Prop),
      (∀ k, d k ↔ dP k ∨ dE k) ∧
      (WithDom (FmpzPolySlotCap p alloc) dP ⋆ WithDom (AcbSlot (p + 24#64)) dE ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hsep, hdom⟩, hm2⟩ := sep_iff.mp hm
  obtain ⟨mP, mE, rfl, hPE, ⟨alloc, hP⟩, hE⟩ := sep_iff.mp hsep
  refine ⟨alloc, (fun k => k ∈ mP), (fun k => k ∈ mE),
    fun k => by rw [← hdom k, union_eq, mem_union_iff], ?_⟩
  have h12 : ((WithDom (FmpzPolySlotCap p alloc) (fun k => k ∈ mP) ⋆
      WithDom (AcbSlot (p + 24#64)) (fun k => k ∈ mE)) ⋆ R) m :=
    sep_iff.mpr ⟨mP ∪ mE, m2, hu, hd,
      sep_iff.mpr ⟨mP, mE, rfl, hPE, ⟨hP, fun _ => Iff.rfl⟩, ⟨hE, fun _ => Iff.rfl⟩⟩, hm2⟩
  framecalc using h12

theorem qqbarSlot_withDom_pack {p : BitVec 64} {alloc : Nat} {dP dE : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap p alloc) dP ⋆ WithDom (AcbSlot (p + 24#64)) dE ⋆ R) m) :
    (WithDom (QqbarSlot p) (fun k => dP k ∨ dE k) ⋆ R) m := by
  have h1 : ((WithDom (FmpzPolySlotCap p alloc) dP ⋆
      WithDom (AcbSlot (p + 24#64)) dE) ⋆ R) m := by framecalc using hm
  have h2 := sep_mono (fun _ hx => withDom_sep_intro hx) h1
  exact withDom_mono_pred (fun _ h => by
    obtain ⟨mP, mE, hu, hd, hP, hE⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨mP, mE, hu, hd, fmpzPolySlotCap_to_slot hP, hE⟩) h2

theorem qqbarEmptySlot_to_slot {p : BitVec 64} {m : Mem 64} (hm : QqbarEmptySlot p m) :
    QqbarSlot p m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, fmpzPolyEmptySlot_to_slot h1, h2⟩

theorem qqbarUnaryDomPre_disj {st : PoolState} {resPtr xPtr : BitVec 64} {Px : FmpzPoly}
    {zx : CComplex} {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m) :
    resPtr ≠ xPtr ∧ (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ R) m := by
  have hne : resPtr ≠ xPtr := by
    intro heq; subst heq
    obtain ⟨_, dP, _, _, h1⟩ := qqbarSlot_withDom_unpack
      (by framecalc using hm : (WithDom (QqbarSlot resPtr) dRes ⋆
        (WithDom (QqbarIsoAt st resPtr Px zx) dX ⋆ R)) m)
    obtain ⟨_, _, dP2, _, _, _, _, _, _, h2⟩ := qqbarIsoAt_withDom_unpack
      (by framecalc using h1 : (WithDom (QqbarIsoAt st resPtr Px zx) dX ⋆
        (WithDom (FmpzPolySlotCap resPtr _) dP ⋆ _)) m)
    have h3 := withDom_elim (by framecalc using h2 : (WithDom (FmpzPolySlotCap resPtr _) dP ⋆ _) m)
    have h4 := withDom_elim
      (by framecalc using h3 : (WithDom (FmpzPolyAtCap st resPtr Px _) dP2 ⋆ _) m)
    obtain ⟨c1, _, _, _, _, _, hu1⟩ := fmpzPolySlotCap_unpack
      (by framecalc using h4 : (FmpzPolySlotCap resPtr _ ⋆ (FmpzPolyAtCap st resPtr Px _ ⋆ _)) m)
    obtain ⟨c2, _, _, _, _, _, _, _, hu2⟩ := fmpzPolyAtCap_unpack
      (by framecalc using hu1 : (FmpzPolyAtCap st resPtr Px _ ⋆ (cell64 resPtr c1 ⋆ _)) m)
    exact cell64_sep_ne (by framecalc using hu2 : (cell64 resPtr c1 ⋆ cell64 resPtr c2 ⋆ _) m) rfl
  refine ⟨hne, ?_⟩; unfold QqbarUnaryDomPre; simp only [hne, ↓reduceIte]; framecalc using hm

theorem qqbarUnaryDomPre_inplace {st : PoolState} {p : BitVec 64} {Px : FmpzPoly} {zx : CComplex}
    {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarIsoAt st p Px zx) dRes ⋆ R) m) :
    (QqbarUnaryDomPre st p p Px zx dRes dX ⋆ R) m := by
  unfold QqbarUnaryDomPre; simp only [↓reduceIte]; exact hm

/-! ## 5. BitVec, List, `Mag`, `Arb`/`Arf` Aliasing, & `WithDom` Store Helpers -/

theorem q_bv64_ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  simpa [BitVec.ult] using h

theorem q_bv64_ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h

theorem q_bv64_ule_true {a b : BitVec 64} (h : a.ule b = true) : a.toNat ≤ b.toNat := by
  simpa [BitVec.ule] using h

theorem q_bv64_ule_false {a b : BitVec 64} (h : a.ule b = false) : b.toNat < a.toNat := by
  simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at h; exact h

theorem q_bv64_eq_zero_toNat {a : BitVec 64} (h : a = 0#64) : a.toNat = 0 := by
  subst h; rfl

theorem q_bv64_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

theorem q_bv64_toInt_of_lt_2_63 {a : BitVec 64} (h : a.toNat < 2 ^ 63) :
    a.toInt = (a.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

theorem q_list_take_set_eq {α : Type _} {xs ys : List α} {i : Nat} {v : α}
    (htake : xs.take i = ys.take i) (hi : i < ys.length) (hv : v = ys[i]'hi)
    (hxs : i < xs.length) :
    (xs.set i v).take (i + 1) = ys.take (i + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 hk2
    simp only [List.length_take, List.length_set] at hk1 hk2
    simp only [List.getElem_take, List.getElem_set]
    by_cases hki : k = i
    · subst hki; simp [hv]
    · have hklt : k < i := by omega
      simp only [Ne.symm hki, ↓reduceIte]
      have h1 := congrArg (fun l => l[k]?) htake
      rw [List.getElem?_take_of_lt hklt, List.getElem?_take_of_lt hklt,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj h1

theorem q_magAt_unpack {p : BitVec 64} {v : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MagAt p v ⋆ R) m) :
    ∃ man exp : BitVec 64, MagWord.Wf man exp ∧ MagWord.val man exp = v ∧
      (cell64 p man ⋆ cell64 (p + 8#64) exp ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨man, exp, hw, hv, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h12 : ((cell64 p man ⋆ cell64 (p + 8#64) exp) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨man, exp, hw, hv, by framecalc using h12⟩

theorem q_magCmpVal_sle0_le {a b : Rat}
    (h : BitVec.sle (BitVec.ofInt 64 (magCmpVal (some a) (some b))) 0#64 = true) :
    a ≤ b := by
  unfold magCmpVal at h
  by_cases h1 : a < b
  · exact Rat.le_of_lt h1
  · by_cases h2 : b < a
    · simp [h1, h2] at h
    · grind

theorem q_acbCtxPtrs_restore_same {ctx pool scr : BitVec 64} {st : PoolState} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) ∧
    (AcbCtxPtrs ctx pool st scr cap ⋆ R)
      (storeMem (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap)) := by
  unfold AcbCtxPtrs at hm ⊢
  obtain ⟨hok1, hm1⟩ := store_cell64 scr
    (by framecalc using hm : (cell64 (ctx + 8#64) scr ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆
       BiPool.At pool st ⋆ region scr cap ⋆ R)) m)
  obtain ⟨hok2, hm2⟩ := store_cell64 (BitVec.ofNat 64 cap)
    (by framecalc using hm1 : (cell64 (ctx + 16#64) (BitVec.ofNat 64 cap) ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) scr ⋆
       BiPool.At pool st ⋆ region scr cap ⋆ R)) (storeMem m i64 (ctx + 8#64) scr))
  exact ⟨hok1, hok2, by framecalc using hm2⟩

theorem q_arbReads_of_arbAt {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) : ArbReads st m p v := by
  obtain ⟨mv, rv, hrel, hu⟩ := q_arbAt_unpack hm
  obtain ⟨mant, exp, spec, hwf, ha⟩ := arfAt_unpack
    (by framecalc using hu : (ArfAt st p mv ⋆ (MagAt (p + 24#64) rv ⋆ R)) m)
  exact ⟨mv, rv, hrel,
    ⟨mant, exp, spec, hwf, loadVal_cell64 (by framecalc using ha),
      loadVal_cell64 (by framecalc using ha), loadVal_cell64 (by framecalc using ha)⟩,
    ⟨ArfAt st p mv ⋆ R, by framecalc using hu⟩⟩

theorem q_arbCmpPair_reads_both {st : PoolState} {x y : BitVec 64} {vx vy : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbCmpPair st x y vx vy ⋆ R) m) :
    ArbReads st m x vx ∧ ArbReads st m y vy := by
  unfold ArbCmpPair at hm
  by_cases heq : x = y
  · simp only [heq, ↓reduceIte] at hm
    obtain ⟨m1, m2, hu, hd, ⟨rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
    have h0 : (ArbAt st y vx ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
    have hr := q_arbReads_of_arbAt h0; exact ⟨heq ▸ hr, hr⟩
  · simp only [heq, ↓reduceIte] at hm
    exact ⟨q_arbReads_of_arbAt (by framecalc using hm),
      q_arbReads_of_arbAt (by framecalc using hm)⟩

theorem q_arbCmpPair_of_disj {st : PoolState} {x y : BitVec 64} {vx vy : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st x vx ⋆ ArbAt st y vy ⋆ R) m) :
    (ArbCmpPair st x y vx vy ⋆ R) m := by
  have hne : x ≠ y := by
    intro heq; subst heq
    obtain ⟨_, _, _, h1⟩ := q_arbAt_unpack
      (by framecalc using hm : (ArbAt st x vx ⋆ (ArbAt st x vy ⋆ R)) m)
    obtain ⟨_, _, _, h2⟩ := q_arbAt_unpack
      (by framecalc using h1 : (ArbAt st x vy ⋆ (ArfAt st x _ ⋆ _)) m)
    obtain ⟨_, _, _, _, ha1⟩ := arfAt_unpack (by framecalc using h2 : (ArfAt st x _ ⋆ _) m)
    obtain ⟨_, _, _, _, ha2⟩ := arfAt_unpack
      (by framecalc using ha1 : (ArfAt st x _ ⋆ (cell64 x _ ⋆ _)) m)
    exact cell64_sep_ne (by framecalc using ha2 : (cell64 x _ ⋆ cell64 x _ ⋆ _) m) rfl
  unfold ArbCmpPair; simp only [hne, ↓reduceIte]; framecalc using hm

theorem q_arbCmpPair_to_disj {st : PoolState} {x y : BitVec 64} {vx vy : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : x ≠ y) (hm : (ArbCmpPair st x y vx vy ⋆ R) m) :
    (ArbAt st x vx ⋆ ArbAt st y vy ⋆ R) m := by
  unfold ArbCmpPair at hm; simp only [hne, ↓reduceIte] at hm; framecalc using hm

theorem q_arbUnaryPre_of_disj {st : PoolState} {res x : BitVec 64} {vx : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot res ⋆ ArbAt st x vx ⋆ R) m) :
    res ≠ x ∧ (ArbUnaryPre st res x vx ⋆ R) m := by
  have hne : res ≠ x := by
    intro heq; subst heq
    have h1 := q_arbSlot_unpack (by framecalc using hm : (ArbSlot res ⋆ (ArbAt st res vx ⋆ R)) m)
    obtain ⟨_, _, _, h2⟩ := q_arbAt_unpack (by framecalc using h1 : (ArbAt st res vx ⋆ _) m)
    obtain ⟨_, _, _, hs⟩ := arfSlot_unpack (by framecalc using h2 : (ArfSlot res ⋆ _) m)
    obtain ⟨_, _, _, _, ha⟩ := arfAt_unpack (by framecalc using hs : (ArfAt st res _ ⋆ _) m)
    exact cell64_sep_ne (by framecalc using ha : (cell64 res _ ⋆ cell64 res _ ⋆ _) m) rfl
  refine ⟨hne, ?_⟩; unfold ArbUnaryPre; simp only [hne, ↓reduceIte]; framecalc using hm

theorem q_arbUnaryRest_of_disj {st : PoolState} {res x : BitVec 64} {vx : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : res ≠ x)
    (hm : (ArbUnaryRest st res x vx ⋆ R) m) : (ArbAt st x vx ⋆ R) m := by
  unfold ArbUnaryRest at hm; simp only [hne, ↓reduceIte] at hm; exact hm

theorem q_fmpzPolyBufAt_withDom_unpack {p : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyBufAt p n ws) d ⋆ R) m) :
    ∃ cPtr : BitVec 64, n ≤ ws.length ∧ ws.length < 2 ^ 58 ∧
      (∀ k, d k ↔ inRange p 24 k ∨ inRange cPtr (8 * ws.length) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨⟨cPtr, hle, hlt, hm1⟩, hdom⟩, hm2⟩ := sep_iff.mp hm
  have h12 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  refine ⟨cPtr, hle, hlt, ?_, by framecalc using h12⟩
  obtain ⟨mH, mArr, rfl, _, hH, hArr⟩ := sep_iff.mp
    (by framecalc using hm1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length)) ⋆ array64 cPtr ws) m1)
  have hHreg : region p 24 mH := by
    have h3 : array64 p [cPtr, BitVec.ofNat 64 n, BitVec.ofNat 64 ws.length] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) h3
  have hAreg : region cPtr (8 * ws.length) mArr := array64_to_region (by omega) hArr
  intro k
  rw [← hdom k, union_eq, mem_union_iff, region_to_memDom (by decide) hHreg k,
    region_to_memDom (by omega) hAreg k]

theorem q_fmpzPolyAtCap_withDom_pack {st : PoolState} {p cPtr : BitVec 64} {P : FmpzPoly}
    {hs tail : List (BitVec 64)} {alloc : Nat} {d : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hnorm : zPolyIsNormal P) (hlen : hs.length = P.length)
    (hal : hs.length + tail.length = alloc) (hlt : alloc < 2 ^ 58)
    (hden : BigIntListDenotes st hs P)
    (hdEq : ∀ k, d k ↔ inRange p 24 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st p P alloc) d ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail)) ⋆ R) m := by
    framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨⟨hnorm, cPtr, hs, tail, hlen, hal, hlt, hden, hm1⟩, ?_⟩, hm2⟩
  obtain ⟨mH, mArr, rfl, _, hH, hArr⟩ := sep_iff.mp
    (by framecalc using hm1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr (hs ++ tail)) m1)
  have hHreg : region p 24 mH := by
    have h3 : array64 p [cPtr, BitVec.ofNat 64 P.length, BitVec.ofNat 64 alloc] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) h3
  have hAreg : region cPtr (8 * alloc) mArr := by
    have hlenA : (hs ++ tail).length = alloc := by simp [hal]
    simpa [hlenA] using array64_to_region (by simp [hal]; omega) hArr
  intro k
  rw [hdEq k, union_eq, mem_union_iff, region_to_memDom (by decide) hHreg k,
    region_to_memDom (by omega) hAreg k]

theorem q_fmpzPolySlotCap_to_bufAt_withDom {p : BitVec 64} {alloc : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom (FmpzPolySlotCap p alloc) d ⋆ R) m) :
    ∃ (n : Nat) (ws : List (BitVec 64)), ws.length = alloc ∧
      (WithDom (FmpzPolyBufAt p n ws) d ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨⟨n, ws, hlen, hbuf⟩, hdom⟩, hm2⟩ := sep_iff.mp hm
  exact ⟨n, ws, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩⟩

theorem q_fmpzPolyReads_of_sep {P R : Mem 64 → Prop} {st : PoolState} {p : BitVec 64}
    {Poly : FmpzPoly} {m : Mem 64}
    (hm : (P ⋆ fun mR => FmpzPolyReads st mR p Poly ∧ R mR) m) :
    FmpzPolyReads st m p Poly := by
  obtain ⟨m1, m2, rfl, hd, _,
      ⟨cPtr, hs, alloc, hnorm, hlen, hle, hlt, hden, h0, h1, h2, hall⟩, _⟩ :=
    sep_iff.mp hm
  have hL : ∀ a v, loadVal m2 i64 a = some v → loadVal (m1.union m2) i64 a = some v := fun a v h =>
    loadVal_frame (F := P)
      (by have h0 : (P ⋆ Eq m2) (m1.union m2) := sep_iff.mpr ⟨m1, m2, rfl, hd, ‹P m1›, rfl⟩
          framecalc using h0) h
  exact ⟨cPtr, hs, alloc, hnorm, hlen, hle, hlt, hden, hL _ _ h0, hL _ _ h1, hL _ _ h2,
    fun i hi => hL _ _ (hall i hi)⟩

theorem q_arbCmpPair_to_arfBin_fresh {st : PoolState} {dm outerPtr innerPtr : BitVec 64}
    {bo bi : RatBall} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfSlot dm ⋆ ArbCmpPair st outerPtr innerPtr (.ball bo) (.ball bi) ⋆ R) m) :
    ∃ Rmag : Mem 64 → Prop,
      (ArfBinPre st dm innerPtr outerPtr (.finite bi.mid) (.finite bo.mid) ⋆ Rmag) m ∧
      (∀ (st' : PoolState) (vr : ArfVal) (m' : Mem 64),
        st.Extends st' →
        (ArfAt st' dm vr ⋆ ArfBinRest st' dm innerPtr outerPtr (.finite bi.mid) (.finite bo.mid) ⋆
          Rmag) m' →
        MagReads m' (innerPtr + 24#64) (some bi.rad) ∧
        MagReads m' (outerPtr + 24#64) (some bo.rad) ∧
        (ArfAt st' dm vr ⋆ ArbCmpPair st' outerPtr innerPtr (.ball bo) (.ball bi) ⋆ R) m') ∧
      (∀ (st' : PoolState) (m' : Mem 64),
        st.Extends st' →
        (ArfSlot dm ⋆ ArfBinRest st' dm innerPtr outerPtr (.finite bi.mid) (.finite bo.mid) ⋆
          Rmag) m' →
        (ArfSlot dm ⋆ ArbCmpPair st' outerPtr innerPtr (.ball bo) (.ball bi) ⋆ R) m') := by
  have hne : ∀ (p : BitVec 64) (v : ArbVal) (P : Mem 64 → Prop),
      (ArfSlot dm ⋆ ArbAt st p v ⋆ P) m → dm ≠ p := by
    intro p v P h hEq; subst hEq
    obtain ⟨_, _, _, ha⟩ := q_arbAt_unpack
      (by framecalc using h : (ArbAt st dm v ⋆ (ArfSlot dm ⋆ P)) m)
    obtain ⟨_, _, _, hs⟩ := arfSlot_unpack
      (by framecalc using ha : (ArfSlot dm ⋆ (ArfAt st dm _ ⋆ _)) m)
    obtain ⟨_, _, _, _, hf⟩ := arfAt_unpack
      (by framecalc using hs : (ArfAt st dm _ ⋆ (cell64 dm _ ⋆ _)) m)
    exact cell64_sep_ne (by framecalc using hf : (cell64 dm _ ⋆ cell64 dm _ ⋆ _) m) rfl
  unfold ArbCmpPair at hm
  by_cases heq : outerPtr = innerPtr
  · subst heq; simp only [↓reduceIte] at hm
    obtain ⟨ma, mb, hu, hd, ⟨hbalEq, hma⟩, hmb⟩ := sep_iff.mp
      (by framecalc using hm : ((fun m' => ArbVal.ball bo = ArbVal.ball bi ∧
        ArbAt st outerPtr (.ball bo) m') ⋆ _) m)
    cases hbalEq
    have h0 : (ArfSlot dm ⋆ ArbAt st outerPtr (.ball bo) ⋆ R) m := by
      have ht : (ArbAt st outerPtr (.ball bo) ⋆ (ArfSlot dm ⋆ R)) m :=
        sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb⟩
      framecalc using ht
    have hdmNe : dm ≠ outerPtr := hne outerPtr (.ball bo) R h0
    obtain ⟨_, _, ⟨rfl, rfl⟩, hu0⟩ := q_arbAt_unpack
      (by framecalc using h0 : (ArbAt st outerPtr (.ball bo) ⋆ (ArfSlot dm ⋆ R)) m)
    refine ⟨MagAt (outerPtr + 24#64) (some bo.rad) ⋆ R, ?_, fun st' vr m' _ hm' => ?_,
      fun st' m' _ hm' => ?_⟩
    · unfold ArfBinPre; simp only [hdmNe, ↓reduceIte]
      have hpair : ((ArfSlot dm ⋆ ArfAt st outerPtr (.finite bo.mid)) ⋆
          (MagAt (outerPtr + 24#64) (some bo.rad) ⋆ R)) m := by framecalc using hu0
      obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp hpair
      exact sep_iff.mpr ⟨m1, m2, hu1, hd1, ⟨trivial, h1⟩, h2⟩
    · unfold ArfBinRest at hm'; simp only [hdmNe, ↓reduceIte] at hm'
      have hmr : MagReads m' (outerPtr + 24#64) (some bo.rad) :=
        ⟨ArfAt st' dm vr ⋆ ArfAt st' outerPtr (.finite bo.mid) ⋆ R, by framecalc using hm'⟩
      have harb := q_arbAt_pack (v := .ball bo) ⟨rfl, rfl⟩
        (by framecalc using hm' : (ArfAt st' outerPtr (.finite bo.mid) ⋆
          MagAt (outerPtr + 24#64) (some bo.rad) ⋆ (ArfAt st' dm vr ⋆ R)) m')
      refine ⟨hmr, hmr, ?_⟩
      unfold ArbCmpPair; simp only [↓reduceIte]
      obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp
        (by framecalc using harb : (ArbAt st' outerPtr (.ball bo) ⋆ (ArfAt st' dm vr ⋆ R)) m')
      let P : Mem 64 → Prop := fun m0 => True ∧ ArbAt st' outerPtr (.ball bo) m0
      have ht : (P ⋆ (ArfAt st' dm vr ⋆ R)) m' :=
        sep_iff.mpr ⟨m1, m2, hu1, hd1, ⟨trivial, h1⟩, h2⟩
      change ((ArfAt st' dm vr ⋆ P) ⋆ R) m'; framecalc using ht
    · unfold ArfBinRest at hm'; simp only [hdmNe, ↓reduceIte] at hm'
      have harb := q_arbAt_pack (v := .ball bo) ⟨rfl, rfl⟩
        (by framecalc using hm' : (ArfAt st' outerPtr (.finite bo.mid) ⋆
          MagAt (outerPtr + 24#64) (some bo.rad) ⋆ (ArfSlot dm ⋆ R)) m')
      unfold ArbCmpPair; simp only [↓reduceIte]
      obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp
        (by framecalc using harb : (ArbAt st' outerPtr (.ball bo) ⋆ (ArfSlot dm ⋆ R)) m')
      let P : Mem 64 → Prop := fun m0 => True ∧ ArbAt st' outerPtr (.ball bo) m0
      have ht : (P ⋆ (ArfSlot dm ⋆ R)) m' :=
        sep_iff.mpr ⟨m1, m2, hu1, hd1, ⟨trivial, h1⟩, h2⟩
      change ((ArfSlot dm ⋆ P) ⋆ R) m'; framecalc using ht
  · simp only [heq, ↓reduceIte] at hm
    have hdmO : dm ≠ outerPtr := hne outerPtr (.ball bo) (ArbAt st innerPtr (.ball bi) ⋆ R)
      (by framecalc using hm)
    have hdmI : dm ≠ innerPtr := hne innerPtr (.ball bi) (ArbAt st outerPtr (.ball bo) ⋆ R)
      (by framecalc using hm)
    have hIO : innerPtr ≠ outerPtr := Ne.symm heq
    obtain ⟨_, _, ⟨rfl, rfl⟩, hu1⟩ := q_arbAt_unpack
      (by framecalc using hm : (ArbAt st outerPtr (.ball bo) ⋆ _) m)
    obtain ⟨_, _, ⟨rfl, rfl⟩, hu2⟩ := q_arbAt_unpack
      (by framecalc using hu1 : (ArbAt st innerPtr (.ball bi) ⋆ _) m)
    refine ⟨MagAt (outerPtr + 24#64) (some bo.rad) ⋆ MagAt (innerPtr + 24#64) (some bi.rad) ⋆ R,
      ?_, fun st' vr m' _ hm' => ?_, fun st' m' _ hm' => ?_⟩
    · unfold ArfBinPre; simp only [hdmI, hdmO, hIO, ↓reduceIte]; framecalc using hu2
    · unfold ArfBinRest at hm'; simp only [hdmI, hdmO, hIO, ↓reduceIte] at hm'
      have hmi : MagReads m' (innerPtr + 24#64) (some bi.rad) :=
        ⟨ArfAt st' dm vr ⋆ ArfAt st' innerPtr (.finite bi.mid) ⋆
          ArfAt st' outerPtr (.finite bo.mid) ⋆ MagAt (outerPtr + 24#64) (some bo.rad) ⋆ R,
         by framecalc using hm'⟩
      have hmo : MagReads m' (outerPtr + 24#64) (some bo.rad) :=
        ⟨ArfAt st' dm vr ⋆ ArfAt st' innerPtr (.finite bi.mid) ⋆
          ArfAt st' outerPtr (.finite bo.mid) ⋆ MagAt (innerPtr + 24#64) (some bi.rad) ⋆ R,
         by framecalc using hm'⟩
      have ho := q_arbAt_pack (v := .ball bo) ⟨rfl, rfl⟩
        (by framecalc using hm' : (ArfAt st' outerPtr (.finite bo.mid) ⋆
          MagAt (outerPtr + 24#64) (some bo.rad) ⋆
          (ArfAt st' dm vr ⋆ ArfAt st' innerPtr (.finite bi.mid) ⋆
           MagAt (innerPtr + 24#64) (some bi.rad) ⋆ R)) m')
      have hi := q_arbAt_pack (v := .ball bi) ⟨rfl, rfl⟩
        (by framecalc using ho : (ArfAt st' innerPtr (.finite bi.mid) ⋆
          MagAt (innerPtr + 24#64) (some bi.rad) ⋆
          (ArfAt st' dm vr ⋆ ArbAt st' outerPtr (.ball bo) ⋆ R)) m')
      refine ⟨hmi, hmo, ?_⟩
      unfold ArbCmpPair; simp only [heq, ↓reduceIte]; framecalc using hi
    · unfold ArfBinRest at hm'; simp only [hdmI, hdmO, hIO, ↓reduceIte] at hm'
      have ho := q_arbAt_pack (v := .ball bo) ⟨rfl, rfl⟩
        (by framecalc using hm' : (ArfAt st' outerPtr (.finite bo.mid) ⋆
          MagAt (outerPtr + 24#64) (some bo.rad) ⋆
          (ArfSlot dm ⋆ ArfAt st' innerPtr (.finite bi.mid) ⋆
           MagAt (innerPtr + 24#64) (some bi.rad) ⋆ R)) m')
      have hi := q_arbAt_pack (v := .ball bi) ⟨rfl, rfl⟩
        (by framecalc using ho : (ArfAt st' innerPtr (.finite bi.mid) ⋆
          MagAt (innerPtr + 24#64) (some bi.rad) ⋆
          (ArfSlot dm ⋆ ArbAt st' outerPtr (.ball bo) ⋆ R)) m')
      unfold ArbCmpPair; simp only [heq, ↓reduceIte]; framecalc using hi

theorem q_arbAt_to_slot_sep {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) : (ArbSlot p ⋆ R) m :=
  sep_mono (fun _ h => q_arbAt_to_slot h) hm

theorem q_acbAt_to_slot_sep {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) : (AcbSlot p ⋆ R) m :=
  sep_mono (fun _ h => q_acbAt_to_slot h) hm

theorem q_arbAt_to_region40_sep {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) : (region p 40 ⋆ R) m :=
  sep_mono (fun _ h => q_arbSlot_to_region40 (q_arbAt_to_slot h)) hm

theorem q_acbAt_to_region80_sep {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) : (region p 80 ⋆ R) m :=
  sep_mono (fun _ h => q_acbSlot_to_region80 (q_acbAt_to_slot h)) hm

theorem q_arfAt_to_region24_sep {st : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p v ⋆ R) m) : (region p 24 ⋆ R) m :=
  sep_mono (fun _ h => arfSlot_to_region24 (arfAt_to_slot h)) hm

theorem q_magAt_to_region16_sep {p : BitVec 64} {v : Option Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (MagAt p v ⋆ R) m) : (region p 16 ⋆ R) m :=
  sep_mono (fun _ h => magSlot_to_region16 (magAt_to_slot h)) hm

theorem q_bigRatAtRat_to_region16_sep {st : PoolState} {p : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.AtRat st p q ⋆ R) m) : (region p 16 ⋆ R) m :=
  sep_mono (fun _ h => q_bigRatSlot_to_region16 (q_bigRatAtRat_to_slot h)) hm

theorem q_withDom_acb_update {st st' : PoolState} {p : BitVec 64} {v v' : AcbVal}
    {dE : BitVec 64 → Prop} {R : Mem 64 → Prop} {m m' : Mem 64}
    (h1 : (WithDom (AcbAt st p v) dE ⋆ R) m)
    (h2 : (AcbAt st' p v' ⋆ R) m') :
    ∃ dE' : BitVec 64 → Prop, (∀ k, dE' k ↔ dE k) ∧ (WithDom (AcbAt st' p v') dE' ⋆ R) m' := by
  have hdomEq : ∀ (m1 : Mem 64) (s : PoolState) (u : AcbVal),
      AcbAt s p u m1 → MemDom (inRange p 80) m1 := fun m1 s u hu =>
    region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hu))
  obtain ⟨ma, mb, _, _, ⟨ha, hda⟩, _⟩ := sep_iff.mp h1
  have hdE_rng : ∀ k, dE k ↔ inRange p 80 k := fun k => (hda k).symm.trans (hdomEq ma st v ha k)
  obtain ⟨ma', mb', hu', hd', ha', hb'⟩ := sep_iff.mp h2
  refine ⟨inRange p 80, fun k => (hdE_rng k).symm,
    sep_iff.mpr ⟨ma', mb', hu', hd', ⟨ha', hdomEq ma' st' v' ha'⟩, hb'⟩⟩

theorem q_withDom_acbSlot_of_at {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {dE : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (WithDom (AcbAt st p v) dE ⋆ R) m) :
    (WithDom (AcbSlot p) dE ⋆ R) m :=
  withDom_mono_pred (fun _ ha => q_acbAt_to_slot ha) h

theorem q_withDom_acbSlot_to_at {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {dE : BitVec 64 → Prop} {R : Mem 64 → Prop} {m m' : Mem 64}
    (h1 : (WithDom (AcbSlot p) dE ⋆ R) m)
    (h2 : (AcbAt st p v ⋆ R) m') :
    (WithDom (AcbAt st p v) dE ⋆ R) m' := by
  obtain ⟨ma, _, _, _, ⟨ha, hda⟩, _⟩ := sep_iff.mp h1
  have hdomS : ∀ k, dE k ↔ inRange p 80 k := fun k =>
    (hda k).symm.trans (region_to_memDom (by decide) (q_acbSlot_to_region80 ha) k)
  obtain ⟨ma', mb', hu', hd', ha', hb'⟩ := sep_iff.mp h2
  have hdomA : MemDom dE ma' := fun k =>
    (region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot ha')) k).trans
      (hdomS k).symm
  exact sep_iff.mpr ⟨ma', mb', hu', hd', ⟨ha', hdomA⟩, hb'⟩

theorem qqbarCmpPairDom_eq {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {z : CComplex}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarIsoAt st p P z) dX ⋆ R) m) :
    (QqbarCmpPairDom st p p P P z z dX dY ⋆ R) m := by
  unfold QqbarCmpPairDom; simp only [↓reduceIte]
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨trivial, trivial, h1⟩, h2⟩

theorem qqbarCmpPairDom_disj {st : PoolState} {xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ R) m) :
    xPtr ≠ yPtr ∧ (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m := by
  have hne : xPtr ≠ yPtr := by
    intro heq; subst heq
    obtain ⟨_, _, dP1, _, _, _, _, _, _, h1⟩ := qqbarIsoAt_withDom_unpack
      (by framecalc using hm : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆
        (WithDom (QqbarIsoAt st xPtr Py zy) dY ⋆ R)) m)
    obtain ⟨_, _, dP2, _, _, _, _, _, _, h2⟩ := qqbarIsoAt_withDom_unpack
      (by framecalc using h1 : (WithDom (QqbarIsoAt st xPtr Py zy) dY ⋆
        (WithDom (FmpzPolyAtCap st xPtr Px _) dP1 ⋆ _)) m)
    have h3 := withDom_elim
      (by framecalc using h2 : (WithDom (FmpzPolyAtCap st xPtr Px _) dP1 ⋆ _) m)
    have h4 := withDom_elim
      (by framecalc using h3 : (WithDom (FmpzPolyAtCap st xPtr Py _) dP2 ⋆ _) m)
    obtain ⟨c1, _, _, _, _, _, _, _, hu1⟩ := fmpzPolyAtCap_unpack
      (by framecalc using h4 : (FmpzPolyAtCap st xPtr Px _ ⋆ (FmpzPolyAtCap st xPtr Py _ ⋆ _)) m)
    obtain ⟨c2, _, _, _, _, _, _, _, hu2⟩ := fmpzPolyAtCap_unpack
      (by framecalc using hu1 : (FmpzPolyAtCap st xPtr Py _ ⋆ (cell64 xPtr c1 ⋆ _)) m)
    exact cell64_sep_ne (by framecalc using hu2 : (cell64 xPtr c1 ⋆ cell64 xPtr c2 ⋆ _) m) rfl
  refine ⟨hne, ?_⟩; unfold QqbarCmpPairDom; simp only [hne, ↓reduceIte]; framecalc using hm

theorem qqbarBinDomPre_disj {st : PoolState} {resPtr xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆
      WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ R) m) :
    resPtr ≠ xPtr ∧ resPtr ≠ yPtr ∧ xPtr ≠ yPtr ∧
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m := by
  have hrx := (qqbarUnaryDomPre_disj (by framecalc using hm :
    (WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)).1
  have hry := (qqbarUnaryDomPre_disj (by framecalc using hm :
    (WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ _) m)).1
  have hxy := (qqbarCmpPairDom_disj (by framecalc using hm :
    (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ _) m)).1
  refine ⟨hrx, hry, hxy, ?_⟩
  unfold QqbarBinDomPre; simp only [hrx, hry, hxy, ↓reduceIte]; framecalc using hm

theorem qqbarBinDomPre_to_unary {st : PoolState} {resPtr xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆
      (if resPtr = yPtr ∨ xPtr = yPtr then emp else WithDom (QqbarIsoAt st yPtr Py zy) dY) ⋆ R) m ∨
    (resPtr = yPtr ∧ resPtr ≠ xPtr ∧
      (WithDom (QqbarIsoAt st resPtr Py zy) dRes ⋆
        WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m) := by
  unfold QqbarBinDomPre at hm
  by_cases h1 : resPtr = xPtr
  · left; subst h1; simp only [↓reduceIte] at hm
    unfold QqbarUnaryDomPre; simp only [↓reduceIte]
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte, true_or] at hm ⊢
      obtain ⟨m1, m2, hu, hd, ⟨_, _, h1'⟩, h2'⟩ := sep_iff.mp hm
      have h0 : (WithDom (QqbarIsoAt st resPtr Px zx) dRes ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, h1', h2'⟩
      framecalc using h0
    · simp only [h2, ↓reduceIte, or_self] at hm ⊢; framecalc using hm
  · by_cases h2 : resPtr = yPtr
    · right; subst h2; simp only [h1, ↓reduceIte] at hm
      exact ⟨rfl, h1, by framecalc using hm⟩
    · left; simp only [h1, h2, ↓reduceIte, false_or] at hm ⊢
      unfold QqbarUnaryDomPre; simp only [h1, ↓reduceIte]
      by_cases h3 : xPtr = yPtr
      · subst h3; simp only [↓reduceIte] at hm ⊢
        obtain ⟨m1, m2, hu, hd, ⟨_, _, h1'⟩, h2'⟩ := sep_iff.mp hm
        have h0 : ((WithDom (QqbarSlot resPtr) dRes ⋆
            WithDom (QqbarIsoAt st xPtr Px zx) dX) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, h1', h2'⟩
        framecalc using h0
      · simp only [h3, ↓reduceIte] at hm ⊢; framecalc using hm

end

meta section

open Lean

private def isQqbarFullSpatialHead (n : Name) : Bool :=
  match n with
  | ``QqbarCtxPtrs | ``ArbCtxPtrs | ``AcbCtxPtrs | ``FlintPolyCtxPtrs
  | ``QqbarUnaryDomRest | ``QqbarUnaryDomPre | ``QqbarUnaryDomPost | ``QqbarUnaryDomFail
  | ``QqbarBinDomRest | ``QqbarBinDomPre | ``QqbarBinDomPost | ``QqbarBinDomFail
  | ``QqbarCmpPairDom
  | ``FmpzPolyUnaryCapRest | ``FmpzPolyUnaryCapPre | ``FmpzPolyUnaryCapPost | ``FmpzPolyUnaryCapFail
  | ``FmpzPolyBinCapRest | ``FmpzPolyBinCapPre | ``FmpzPolyBinCapPost | ``FmpzPolyBinCapFail
  | ``ArbUnaryRest | ``ArbUnaryPre | ``ArbBinRest | ``ArbBinPre | ``ArbCmpPair
  | ``ArfUnaryRest | ``ArfUnaryPre | ``ArfBinRest | ``ArfBinPre | ``ArfCmpPair => true
  | _ => false

initialize FC.registerProtectedSpatialHead isQqbarFullSpatialHead
initialize LeanQbe.T.C0Grind.registerHeavyHead isQqbarFullSpatialHead

initialize FC.Ext.registerMonoHeap {
  heapName := ``QqbarUnaryDomRest
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``QqbarUnaryDomRest.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``QqbarBinDomRest
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``QqbarBinDomRest.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``QqbarCmpPairDom
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``QqbarCmpPairDom.mono
}

initialize FC.Ext.registerMonoHeap {
  heapName := ``FmpzPolyUnaryCapRest
  stateArgIdx := 0
  extRelName := ``PoolState.Extends
  monoThm := ``FmpzPolyUnaryCapRest.monoQ
}

end

end LeanQbe.T.Examples.Flint.Proofs
