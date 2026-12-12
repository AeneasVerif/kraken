/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaPoly
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
public import LeanQbe.T.Examples.Flint.Proofs.CaPolyOpsBody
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
# FrameCalc WP Soundness Proofs for Calcium `CaPoly` Ops (`Flint/Proofs/CaPolyOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_poly_mul` (Fn 92) and `ca_poly_set_roots` (Fn 93) of `Flint/Src/CaPoly.lean`.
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
open LeanQbe.T.Examples.Flint.Src.CaPoly
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 2. `ca_poly_set_roots_wp` (Fn 93) -/

private theorem store_region24_zero {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p 0#64) i64 (p + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) ∧
    ∀ st, (CaPolyFullAt st p [] ⋆ R)
      (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) 0#64) := by
  obtain ⟨m0, mR, rfl, hd, hreg, hR⟩ := sep_iff.mp hm
  obtain ⟨w0, w1, w2, hcs⟩ := region24_to_cells64 hreg
  have h0 : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R))
      (m0.union mR) := by
    have ht := sep_iff.mpr ⟨m0, mR, rfl, hd, hcs, hR⟩; framecalc using ht
  obtain ⟨hok0, h1⟩ := store_cell64 0#64 h0
  let m1 := storeMem (m0.union mR) i64 p 0#64
  have h1' : (cell64 p 0#64 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R)) m1 := h1
  obtain ⟨hok1, h2⟩ := store_cell64 (m := m1) 0#64 (by framecalc using h1' :
    (cell64 (p + 8#64) w1 ⋆ (cell64 p 0#64 ⋆ cell64 (p + 16#64) w2 ⋆ R)) m1)
  let m2 := storeMem m1 i64 (p + 8#64) 0#64
  have h2' : (cell64 (p + 8#64) 0#64 ⋆ (cell64 p 0#64 ⋆ cell64 (p + 16#64) w2 ⋆ R)) m2 := h2
  obtain ⟨hok2, h3⟩ := store_cell64 (m := m2) 0#64 (by framecalc using h2' :
    (cell64 (p + 16#64) w2 ⋆ (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ R)) m2)
  let m3 := storeMem m2 i64 (p + 16#64) 0#64
  have h3' : (cell64 (p + 16#64) 0#64 ⋆ (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ R)) m3 := h3
  refine ⟨hok0, hok1, hok2, fun st => ?_⟩
  obtain ⟨mP, mO, hu, hd', hP, hO⟩ := sep_iff.mp
    (by framecalc using h3' :
      ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64) ⋆ R) m3)
  have hPF : CaPolyFullAt st p [] mP :=
    ⟨0#64, 0, Nat.le_refl 0, by decide, by
      simp only [List.length_nil, CaFullArrayAt, Nat.mul_zero, Nat.sub_zero, CaFullSlotsAt]
      framecalc using hP⟩
  exact sep_iff.mpr ⟨mP, mO, hu, hd', hPF, hO⟩

private theorem evalCaPolyD_linear_neg (ctx : CaCtxRef) {negR : CaElemRef} {v : CComplex}
    (hneg : caDen ctx negR = some (caCNeg v)) (z : CComplex) :
    evalCaPolyD ctx [negR, .rat 1] z = CComplex.cSub z v := by
  simp only [evalCaPolyD]; rw [hneg]
  simp only [caDen, CReal.ofRat_one, Option.getD_some, caCNeg]
  simp only [CComplex.cAdd, CComplex.cMul, CComplex.cSub]
  ext <;> simp <;> grind

private theorem polyProdFold_mono {L : CaCtxLayout} {cs cs' : CaCtxState} (hwf : cs.Wf L)
    (hExt : cs.Extends cs') {ps : List (List CaElemRef)}
    (hDef : ∀ p ∈ ps, ∀ c ∈ p, ∃ v, caDen cs.toRef c = some v) (z : CComplex) (acc : CComplex) :
    ps.foldl (fun a p => CComplex.cMul a (evalCaPolyD cs'.toRef p z)) acc =
      ps.foldl (fun a p => CComplex.cMul a (evalCaPolyD cs.toRef p z)) acc := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p pt ih =>
    simp only [List.foldl_cons]
    have hpEq : evalCaPolyD cs'.toRef p z = evalCaPolyD cs.toRef p z := by
      have hpDef := hDef p List.mem_cons_self
      clear hDef ih pt acc
      induction p with
      | nil => rfl
      | cons c ct ihc =>
        simp only [evalCaPolyD]
        obtain ⟨vc, hvc⟩ := hpDef c List.mem_cons_self
        rw [hvc, caDen_mono_ctx hwf hExt hvc, ihc (fun x hx => hpDef x (List.mem_cons_of_mem _ hx))]
    rw [hpEq]
    exact ih (fun q hq => hDef q (List.mem_cons_of_mem _ hq)) _

private theorem polyProdFold_pair_step (ctx : CaCtxRef) (pre suf : List (List CaElemRef))
    (p1 p2 pMul : List CaElemRef) (z : CComplex)
    (hmul : evalCaPolyD ctx pMul z = CComplex.cMul (evalCaPolyD ctx p1 z) (evalCaPolyD ctx p2 z)) :
    ((pre ++ [pMul]) ++ suf).foldl (fun a p => CComplex.cMul a (evalCaPolyD ctx p z)) (1, 0) =
      (pre ++ p1 :: p2 :: suf).foldl (fun a p => CComplex.cMul a (evalCaPolyD ctx p z)) (1, 0) := by
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hmul]
  congr 1; exact (CComplex.cMul_assoc _ _ _).symm

private theorem caPolySetRoots_retire_init_fail {L : CaCtxLayout}
    {ctx resPtr cur nxt : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {csRes : List CaElemRef} {curPs nxtPs : List (List CaElemRef)} {remC remN : Nat}
    {pCurR pNxtR : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hremC : remC ≤ 2 ^ 64) (hremN : remN ≤ 2 ^ 64)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaPolyArrayAt st cur curPs ⋆ region pCurR remC ⋆
      CaPolyArrayAt st nxt nxtPs ⋆ region pNxtR remN ⋆ CaPolyFullAt st resPtr csRes ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctx st ar' cs ⋆ CaPolySlot resPtr ⋆ R) m := by
  obtain ⟨ar1, har1, h1, hm1⟩ := caCtxFullAt_retire_polyArray har
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ CaPolyArrayAt st cur curPs ⋆
      (region pCurR remC ⋆ CaPolyArrayAt st nxt nxtPs ⋆ region pNxtR remN ⋆
       CaPolyFullAt st resPtr csRes ⋆ R)) m)
  obtain ⟨ar2, har2, h2, hm2⟩ := caCtxFullAt_retire_region har1 hremC
    (by framecalc using hm1 : (CaCtxFullAt L ctx st ar1 cs ⋆ region pCurR remC ⋆
      (CaPolyArrayAt st nxt nxtPs ⋆ region pNxtR remN ⋆ CaPolyFullAt st resPtr csRes ⋆ R)) m)
  obtain ⟨ar3, har3, h3, hm3⟩ := caCtxFullAt_retire_polyArray har2
    (by framecalc using hm2 : (CaCtxFullAt L ctx st ar2 cs ⋆ CaPolyArrayAt st nxt nxtPs ⋆
      (region pNxtR remN ⋆ CaPolyFullAt st resPtr csRes ⋆ R)) m)
  obtain ⟨ar4, har4, h4, hm4⟩ := caCtxFullAt_retire_region har3 hremN
    (by framecalc using hm3 : (CaCtxFullAt L ctx st ar3 cs ⋆ region pNxtR remN ⋆
      (CaPolyFullAt st resPtr csRes ⋆ R)) m)
  have hS := sep_mono (P' := CaPolySlot resPtr) (fun _ h => caPolyFullAt_to_caPolySlot h)
    (by framecalc using hm4 : (CaPolyFullAt st resPtr csRes ⋆
      (CaCtxFullAt L ctx st ar4 cs ⋆ R)) m)
  exact ⟨ar4, har4,
    ArenaState.Extends.trans h1 (ArenaState.Extends.trans h2 (ArenaState.Extends.trans h3 h4)),
    by framecalc using hS⟩

private theorem caPolySetRoots_retire_tree_fail {L : CaCtxLayout}
    {ctx resPtr cur nxt : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {csRes : List CaElemRef} {curPs nxtPs : List (List CaElemRef)}
    {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaPolyArrayAt st cur curPs ⋆
      CaPolyArrayAt st nxt nxtPs ⋆ CaPolyFullAt st resPtr csRes ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctx st ar' cs ⋆ CaPolySlot resPtr ⋆ R) m := by
  obtain ⟨ar1, har1, h1, hm1⟩ := caCtxFullAt_retire_polyArray har
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ CaPolyArrayAt st cur curPs ⋆
      (CaPolyArrayAt st nxt nxtPs ⋆ CaPolyFullAt st resPtr csRes ⋆ R)) m)
  obtain ⟨ar2, har2, h2, hm2⟩ := caCtxFullAt_retire_polyArray har1
    (by framecalc using hm1 : (CaCtxFullAt L ctx st ar1 cs ⋆ CaPolyArrayAt st nxt nxtPs ⋆
      (CaPolyFullAt st resPtr csRes ⋆ R)) m)
  have hS := sep_mono (P' := CaPolySlot resPtr) (fun _ h => caPolyFullAt_to_caPolySlot h)
    (by framecalc using hm2 : (CaPolyFullAt st resPtr csRes ⋆
      (CaCtxFullAt L ctx st ar2 cs ⋆ R)) m)
  exact ⟨ar2, har2, ArenaState.Extends.trans h1 h2, by framecalc using hS⟩

/-- Split `cur[i]` and `cur[i+1]` from `CaPolyArrayAt st cur curPs`. -/
private theorem caPolyArrayAt_split_pair {st : PoolState} {p : BitVec 64}
    {ps : List (List CaElemRef)} {i : Nat} (hi : i + 1 < ps.length) :
    CaPolyArrayAt st p ps =
      (CaPolyArrayAt st p (ps.take i) ⋆
       CaPolyFullAt st (p + BitVec.ofNat 64 (24 * i)) (ps[i]'(by omega)) ⋆
       CaPolyFullAt st (p + BitVec.ofNat 64 (24 * (i + 1))) (ps[i + 1]'hi) ⋆
       CaPolyArrayAt st (p + BitVec.ofNat 64 (24 * (i + 2))) (ps.drop (i + 2))) := by
  have hsp : ps = ps.take i ++ (ps[i]'(by omega)) :: (ps[i + 1]'hi) :: ps.drop (i + 2) := by
    have h1 := List.take_append_drop i ps
    rw [List.drop_eq_getElem_cons (by omega : i < ps.length),
      List.drop_eq_getElem_cons hi] at h1
    exact h1.symm
  funext m; apply propext
  conv => lhs; rw [hsp]
  rw [caPolyArrayAt_append, List.length_take_of_le (by omega)]
  simp only [CaPolyArrayAt, bv64_mul_24_succ]
  constructor <;> (intro h; framecalc using h)

private theorem caPolySetRoots_tree_retire_split {L : CaCtxLayout}
    {ctx resPtr cur nxt : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {csRes : List CaElemRef} {curPs nxtPs : List (List CaElemRef)} {outCnt : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaPolyArrayAt st cur curPs ⋆
      CaPolyArrayAt st nxt (nxtPs.take outCnt) ⋆
      CaPolySlot (nxt + BitVec.ofNat 64 (24 * outCnt)) ⋆
      CaPolyArrayAt st (nxt + BitVec.ofNat 64 (24 * (outCnt + 1))) (nxtPs.drop (outCnt + 1)) ⋆
      CaPolyFullAt st resPtr csRes ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctx st ar' cs ⋆ CaPolySlot resPtr ⋆ R) m := by
  obtain ⟨ar1, har1, h1, hm1⟩ := caCtxFullAt_retire_polyArray har
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ CaPolyArrayAt st cur curPs ⋆
      (CaPolyArrayAt st nxt (nxtPs.take outCnt) ⋆
       CaPolySlot (nxt + BitVec.ofNat 64 (24 * outCnt)) ⋆
       CaPolyArrayAt st (nxt + BitVec.ofNat 64 (24 * (outCnt + 1))) (nxtPs.drop (outCnt + 1)) ⋆
       CaPolyFullAt st resPtr csRes ⋆ R)) m)
  obtain ⟨ar2, har2, h2, hm2⟩ := caCtxFullAt_retire_polyArray har1
    (by framecalc using hm1 : (CaCtxFullAt L ctx st ar1 cs ⋆
      CaPolyArrayAt st nxt (nxtPs.take outCnt) ⋆
      (CaPolySlot (nxt + BitVec.ofNat 64 (24 * outCnt)) ⋆
       CaPolyArrayAt st (nxt + BitVec.ofNat 64 (24 * (outCnt + 1))) (nxtPs.drop (outCnt + 1)) ⋆
       CaPolyFullAt st resPtr csRes ⋆ R)) m)
  obtain ⟨ar3, har3, h3, hm3⟩ := caCtxFullAt_retire_polySlot har2
    (by framecalc using hm2 : (CaCtxFullAt L ctx st ar2 cs ⋆
      CaPolySlot (nxt + BitVec.ofNat 64 (24 * outCnt)) ⋆
      (CaPolyArrayAt st (nxt + BitVec.ofNat 64 (24 * (outCnt + 1))) (nxtPs.drop (outCnt + 1)) ⋆
       CaPolyFullAt st resPtr csRes ⋆ R)) m)
  obtain ⟨ar4, har4, h4, hm4⟩ := caCtxFullAt_retire_polyArray har3
    (by framecalc using hm3 : (CaCtxFullAt L ctx st ar3 cs ⋆
      CaPolyArrayAt st (nxt + BitVec.ofNat 64 (24 * (outCnt + 1))) (nxtPs.drop (outCnt + 1)) ⋆
      (CaPolyFullAt st resPtr csRes ⋆ R)) m)
  have hS := sep_mono (P' := CaPolySlot resPtr) (fun _ h => caPolyFullAt_to_caPolySlot h)
    (by framecalc using hm4 : (CaPolyFullAt st resPtr csRes ⋆
      (CaCtxFullAt L ctx st ar4 cs ⋆ R)) m)
  exact ⟨ar4, har4,
    ArenaState.Extends.trans h1 (ArenaState.Extends.trans h2 (ArenaState.Extends.trans h3 h4)),
    by framecalc using hS⟩


private theorem caPolySetRoots_mul_succ_repack {L : CaCtxLayout}
    {ctx curP nxtP resPtr rootsPtr : BitVec 64} {stJ stM : PoolState} {arM : ArenaState}
    {csM : CaCtxState} {oc ii : Nat} {cPs nPsJ : List (List CaElemRef)}
    {csOut csRes roots : List CaElemRef} {R : Mem 64 → Prop} {mM : Mem 64}
    (hExt : stJ.Extends stM) (hoc : oc < nPsJ.length) (hii : ii + 1 < cPs.length)
    (hmM : (CaCtxFullAt L ctx stM arM csM ⋆
      CaPolyFullAt stM (nxtP + BitVec.ofNat 64 (24 * oc)) csOut ⋆
      CaPolyFullAt stM (curP + BitVec.ofNat 64 (24 * ii)) (cPs[ii]'(by omega)) ⋆
      CaPolyFullAt stM (curP + BitVec.ofNat 64 (24 * (ii + 1))) (cPs[ii + 1]'hii) ⋆
      CaPolyArrayAt stJ nxtP (nPsJ.take oc) ⋆
      CaPolyArrayAt stJ (nxtP + BitVec.ofNat 64 (24 * (oc + 1))) (nPsJ.drop (oc + 1)) ⋆
      CaPolyArrayAt stJ curP (cPs.take ii) ⋆
      CaPolyArrayAt stJ (curP + BitVec.ofNat 64 (24 * (ii + 2))) (cPs.drop (ii + 2)) ⋆
      CaPolyFullAt stJ resPtr csRes ⋆ CaFullArrayAt stJ rootsPtr roots ⋆ R) mM) :
    (CaCtxFullAt L ctx stM arM csM ⋆ CaPolyArrayAt stM curP cPs ⋆
      CaPolyArrayAt stM nxtP (nPsJ.set oc csOut) ⋆ CaPolyFullAt stM resPtr csRes ⋆
      CaFullArrayAt stM rootsPtr roots ⋆ R) mM := by
  have h1 := sep_mono (P' := CaPolyArrayAt stM nxtP (nPsJ.take oc))
    (fun _ h => CaPolyArrayAt.mono hExt h)
    (by framecalc using hmM : (CaPolyArrayAt stJ nxtP (nPsJ.take oc) ⋆ _) mM)
  have h2 := sep_mono (P' := CaPolyArrayAt stM (nxtP + BitVec.ofNat 64 (24 * (oc + 1)))
      (nPsJ.drop (oc + 1))) (fun _ h => CaPolyArrayAt.mono hExt h)
    (by framecalc using h1 : (CaPolyArrayAt stJ
      (nxtP + BitVec.ofNat 64 (24 * (oc + 1))) (nPsJ.drop (oc + 1)) ⋆ _) mM)
  have h3 := sep_mono (P' := CaPolyArrayAt stM curP (cPs.take ii))
    (fun _ h => CaPolyArrayAt.mono hExt h)
    (by framecalc using h2 : (CaPolyArrayAt stJ curP (cPs.take ii) ⋆ _) mM)
  have h4 := sep_mono (P' := CaPolyArrayAt stM (curP + BitVec.ofNat 64 (24 * (ii + 2)))
      (cPs.drop (ii + 2))) (fun _ h => CaPolyArrayAt.mono hExt h)
    (by framecalc using h3 : (CaPolyArrayAt stJ
      (curP + BitVec.ofNat 64 (24 * (ii + 2))) (cPs.drop (ii + 2)) ⋆ _) mM)
  have h5 := sep_mono (P' := CaPolyFullAt stM resPtr csRes) (fun _ h => CaPolyFullAt.mono hExt h)
    (by framecalc using h4 : (CaPolyFullAt stJ resPtr csRes ⋆ _) mM)
  have h6 := sep_mono (P' := CaFullArrayAt stM rootsPtr roots)
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using h5 : (CaFullArrayAt stJ rootsPtr roots ⋆ _) mM)
  obtain ⟨mN, mR1, hu1, hd1, hN, hR1⟩ := sep_iff.mp (by framecalc using h6 :
    ((CaPolyArrayAt stM nxtP (nPsJ.take oc) ⋆
      CaPolyFullAt stM (nxtP + BitVec.ofNat 64 (24 * oc)) csOut ⋆
      CaPolyArrayAt stM (nxtP + BitVec.ofNat 64 (24 * (oc + 1))) (nPsJ.drop (oc + 1))) ⋆ _) mM)
  have hTot := sep_iff.mpr ⟨mN, mR1, hu1, hd1, caPolyArrayAt_set hoc csOut hN, hR1⟩
  rw [caPolyArrayAt_split_pair hii]; framecalc using hTot

private theorem caPolySetRoots_mul_fail_repack {L : CaCtxLayout}
    {ctx curP nxtP resPtr rootsPtr : BitVec 64} {stJ stM : PoolState} {arM : ArenaState}
    {csM : CaCtxState} {oc ii : Nat} {cPs nPsJ : List (List CaElemRef)}
    {csRes roots : List CaElemRef} {R : Mem 64 → Prop} {mM : Mem 64}
    (hExt : stJ.Extends stM) (hii : ii + 1 < cPs.length)
    (hmM : (CaCtxFullAt L ctx stM arM csM ⋆
      CaPolySlot (nxtP + BitVec.ofNat 64 (24 * oc)) ⋆
      CaPolyFullAt stM (curP + BitVec.ofNat 64 (24 * ii)) (cPs[ii]'(by omega)) ⋆
      CaPolyFullAt stM (curP + BitVec.ofNat 64 (24 * (ii + 1))) (cPs[ii + 1]'hii) ⋆
      CaPolyArrayAt stJ nxtP (nPsJ.take oc) ⋆
      CaPolyArrayAt stJ (nxtP + BitVec.ofNat 64 (24 * (oc + 1))) (nPsJ.drop (oc + 1)) ⋆
      CaPolyArrayAt stJ curP (cPs.take ii) ⋆
      CaPolyArrayAt stJ (curP + BitVec.ofNat 64 (24 * (ii + 2))) (cPs.drop (ii + 2)) ⋆
      CaPolyFullAt stJ resPtr csRes ⋆ CaFullArrayAt stJ rootsPtr roots ⋆ R) mM) :
    (CaCtxFullAt L ctx stM arM csM ⋆ CaPolyArrayAt stM curP cPs ⋆
      CaPolyArrayAt stM nxtP (nPsJ.take oc) ⋆ CaPolySlot (nxtP + BitVec.ofNat 64 (24 * oc)) ⋆
      CaPolyArrayAt stM (nxtP + BitVec.ofNat 64 (24 * (oc + 1))) (nPsJ.drop (oc + 1)) ⋆
      CaPolyFullAt stM resPtr csRes ⋆ CaFullArrayAt stM rootsPtr roots ⋆ R) mM := by
  have h1 := sep_mono (P' := CaPolyArrayAt stM nxtP (nPsJ.take oc))
    (fun _ h => CaPolyArrayAt.mono hExt h)
    (by framecalc using hmM : (CaPolyArrayAt stJ nxtP (nPsJ.take oc) ⋆ _) mM)
  have h2 := sep_mono (P' := CaPolyArrayAt stM (nxtP + BitVec.ofNat 64 (24 * (oc + 1)))
      (nPsJ.drop (oc + 1))) (fun _ h => CaPolyArrayAt.mono hExt h)
    (by framecalc using h1 : (CaPolyArrayAt stJ
      (nxtP + BitVec.ofNat 64 (24 * (oc + 1))) (nPsJ.drop (oc + 1)) ⋆ _) mM)
  have h3 := sep_mono (P' := CaPolyArrayAt stM curP (cPs.take ii))
    (fun _ h => CaPolyArrayAt.mono hExt h)
    (by framecalc using h2 : (CaPolyArrayAt stJ curP (cPs.take ii) ⋆ _) mM)
  have h4 := sep_mono (P' := CaPolyArrayAt stM (curP + BitVec.ofNat 64 (24 * (ii + 2)))
      (cPs.drop (ii + 2))) (fun _ h => CaPolyArrayAt.mono hExt h)
    (by framecalc using h3 : (CaPolyArrayAt stJ
      (curP + BitVec.ofNat 64 (24 * (ii + 2))) (cPs.drop (ii + 2)) ⋆ _) mM)
  have h5 := sep_mono (P' := CaPolyFullAt stM resPtr csRes) (fun _ h => CaPolyFullAt.mono hExt h)
    (by framecalc using h4 : (CaPolyFullAt stJ resPtr csRes ⋆ _) mM)
  have h6 := sep_mono (P' := CaFullArrayAt stM rootsPtr roots)
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using h5 : (CaFullArrayAt stJ rootsPtr roots ⋆ _) mM)
  rw [caPolyArrayAt_split_pair hii]; framecalc using h6

private theorem caPolySetRoots_pair_den_step {L : CaCtxLayout} {cs2 csJ csM : CaCtxState}
    {cPs nPsJ : List (List CaElemRef)} {csOut : List CaElemRef}
    {cnt ii oc : Nat} {z tgt : CComplex}
    (hcs2Wf : cs2.Wf L) (hcsJWf : csJ.Wf L) (hcs2J : cs2.Extends csJ) (hcsJM : csJ.Extends csM)
    (hcntLe : cnt ≤ cPs.length) (hocLt : oc < nPsJ.length) (hpair : ii + 1 < cnt)
    (_hiiLt : ii + 1 < cPs.length)
    (hD2All : ∀ p ∈ cPs.take cnt, ∀ c ∈ p, ∃ v, caDen cs2.toRef c = some v)
    (hDJAll : ∀ p ∈ nPsJ.take oc, ∀ c ∈ p, ∃ v, caDen csJ.toRef c = some v)
    (hMulEq : (∀ x ∈ cPs[ii]'(by omega), ∃ v, caDen csJ.toRef x = some v) →
      (∀ x ∈ cPs[ii + 1]'(by omega), ∃ v, caDen csJ.toRef x = some v) →
      evalCaPolyD csM.toRef csOut z =
        CComplex.cMul (evalCaPolyD csJ.toRef (cPs[ii]'(by omega)) z)
          (evalCaPolyD csJ.toRef (cPs[ii + 1]'(by omega)) z))
    (hFoldJ : (nPsJ.take oc ++ (cPs.take cnt).drop ii).foldl
      (fun a p => CComplex.cMul a (evalCaPolyD csJ.toRef p z)) (1, 0) = tgt) :
    ((nPsJ.set oc csOut).take (oc + 1) ++ (cPs.take cnt).drop (ii + 2)).foldl
      (fun a p => CComplex.cMul a (evalCaPolyD csM.toRef p z)) (1, 0) = tgt := by
  have htkSet : (nPsJ.set oc csOut).take (oc + 1) = nPsJ.take oc ++ [csOut] := by
    rw [List.take_succ_eq_append_getElem (by simp; omega),
      List.getElem_set_self, List.take_set_of_le (Nat.le_refl _)]
  have hD1 : ∀ x ∈ cPs[ii]'(by omega), ∃ v, caDen csJ.toRef x = some v := fun x hx =>
    let ⟨v, hv⟩ := hD2All _ (by
      have hm' := List.getElem_mem (l := cPs.take cnt) (n := ii) (by simp; omega)
      simpa [List.getElem_take] using hm') x hx
    ⟨v, caDen_mono_ctx hcs2Wf hcs2J hv⟩
  have hD2 : ∀ x ∈ cPs[ii + 1]'(by omega), ∃ v, caDen csJ.toRef x = some v := fun x hx =>
    let ⟨v, hv⟩ := hD2All _ (by
      have hm' := List.getElem_mem (l := cPs.take cnt) (n := ii + 1) (by simp; omega)
      simpa [List.getElem_take] using hm') x hx
    ⟨v, caDen_mono_ctx hcs2Wf hcs2J hv⟩
  have hSingle : ∀ (p : List CaElemRef), (∀ x ∈ p, ∃ v, caDen csJ.toRef x = some v) →
      evalCaPolyD csM.toRef p z = evalCaPolyD csJ.toRef p z := fun p hp => by
    have hF := polyProdFold_mono hcsJWf hcsJM (ps := [p])
      (fun q hq => by simp at hq; subst hq; exact hp) z (1, 0)
    simp only [List.foldl_cons, List.foldl_nil] at hF
    have h1 : ∀ w : CComplex, CComplex.cMul (1, 0) w = w := fun w => by
      simp only [CComplex.cMul]; ext <;> grind
    rwa [h1, h1] at hF
  have hMulVal : evalCaPolyD csM.toRef csOut z =
      CComplex.cMul (evalCaPolyD csM.toRef (cPs[ii]'(by omega)) z)
        (evalCaPolyD csM.toRef (cPs[ii + 1]'(by omega)) z) := by
    rw [hMulEq hD1 hD2, hSingle _ hD1, hSingle _ hD2]
  rw [htkSet, polyProdFold_pair_step csM.toRef (nPsJ.take oc) ((cPs.take cnt).drop (ii + 2))
    (cPs[ii]'(by omega)) (cPs[ii + 1]'(by omega)) csOut z hMulVal]
  have hDropEq : (cPs.take cnt).drop ii =
      (cPs[ii]'(by omega)) :: (cPs[ii + 1]'(by omega)) :: (cPs.take cnt).drop (ii + 2) := by
    rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
    simp only [List.getElem_take]
  rw [← hDropEq]
  have hDefAll : ∀ p ∈ nPsJ.take oc ++ (cPs.take cnt).drop ii,
      ∀ c ∈ p, ∃ v, caDen csJ.toRef c = some v := fun p hp c hc => by
    rcases List.mem_append.mp hp with hp0 | hp1
    · exact hDJAll p hp0 c hc
    · obtain ⟨v, hv⟩ := hD2All p (List.mem_of_mem_drop hp1) c hc
      exact ⟨v, caDen_mono_ctx hcs2Wf hcs2J hv⟩
  rw [polyProdFold_mono hcsJWf hcsJM hDefAll z (1, 0)]; exact hFoldJ

private theorem caPolySetRoots_retire_final {L : CaCtxLayout} {ctx curP nxtP : BitVec 64}
    {st2 : PoolState} {arF : ArenaState} {cs2 : CaCtxState}
    {cPs nPs : List (List CaElemRef)} {F : Mem 64 → Prop} {m : Mem 64}
    (harF : arF.Wf) (hPos : 0 < cPs.length)
    (hm : (CaCtxFullAt L ctx st2 arF cs2 ⋆ CaPolyFullAt st2 curP (cPs[0]'hPos) ⋆
      CaPolyArrayAt st2 (curP + 24#64) (cPs.drop 1) ⋆ CaPolyArrayAt st2 nxtP nPs ⋆ F) m) :
    ∃ arB : ArenaState, arB.Wf ∧ arF.Extends arB ∧ (CaCtxFullAt L ctx st2 arB cs2 ⋆ F) m := by
  have hReC : (CaCtxFullAt L ctx st2 arF cs2 ⋆ CaPolyArrayAt st2 curP cPs ⋆
      CaPolyArrayAt st2 nxtP nPs ⋆ F) m := by
    rw [caPolyArrayAt_split_elem hPos]
    simp only [List.take_zero, CaPolyArrayAt, Nat.mul_zero, BitVec.add_zero,
      show 24 * 1 = 24 by decide]
    framecalc using hm
  obtain ⟨arA, harA, hAa, hmA⟩ := caCtxFullAt_retire_polyArray harF
    (by framecalc using hReC : (CaCtxFullAt L ctx st2 arF cs2 ⋆ CaPolyArrayAt st2 curP cPs ⋆ _) m)
  obtain ⟨arB, harB, hBa, hmB⟩ := caCtxFullAt_retire_polyArray harA
    (by framecalc using hmA : (CaCtxFullAt L ctx st2 arA cs2 ⋆ CaPolyArrayAt st2 nxtP nPs ⋆ _) m)
  exact ⟨arB, harB, ArenaState.Extends.trans hAa hBa, by framecalc using hmB⟩

private abbrev caPolySetRootsTreeExpr (ctx resPtr cur nxt iEnd n : BitVec 64) :
    Expr Val Cont [i64] :=
  .group (sig := [[i64, i64, i64, i64]]) (fun Js =>
    Blocks.cons (fun (p11 : Tup Val [i64, i64, i64, i64]) =>
      .let_ { code := .cmp .ugt i64 .bool rfl, args := (Arg.var p11.2.2.2.1, Arg.imm 1, ()) }
        fun p12 =>
      .jnz (Arg.var p12.1)
        (.group (sig := [[i64, i64]]) (fun Js1 =>
          Blocks.cons (fun (p13 : Tup Val [i64, i64]) =>
            .let_ { code := .add i64, args := (Arg.var p13.1, Arg.imm 1, ()) } fun p14 =>
            .let_
              { code := .cmp .ult i64 .bool rfl, args := (Arg.var p14.1, Arg.var p11.2.2.2.1, ()) }
              fun p15 =>
            .jnz (Arg.var p15.1)
              (.let_ { code := .mul i64, args := (Arg.var p13.2.1, Arg.imm 24, ()) } fun p16 =>
               .let_ { code := .add i64, args := (Arg.var p11.2.1, Arg.var p16.1, ()) } fun p17 =>
               .let_ { code := .mul i64, args := (Arg.var p13.1, Arg.imm 24, ()) } fun p18 =>
               .let_ { code := .add i64, args := (Arg.var p11.1, Arg.var p18.1, ()) } fun p19 =>
               .let_ { code := .add i64, args := (Arg.var p13.1, Arg.imm 1, ()) } fun p20 =>
               .let_ { code := .mul i64, args := (Arg.var p20.1, Arg.imm 24, ()) } fun p21 =>
               .let_ { code := .add i64, args := (Arg.var p11.1, Arg.var p21.1, ()) } fun p22 =>
               .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_poly_mul"
                 (Arg.var ctx, Arg.var p17.1, Arg.var p19.1, Arg.var p22.1, ()) fun rM =>
               .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rM.1, Arg.imm 0, ()) }
                 fun bM =>
               .jnz (Arg.var bM.1) (.ret (Arg.imm 0, ()))
                 (.let_ { code := .add i64, args := (Arg.var p13.2.1, Arg.imm 1, ()) } fun ocN =>
                  .let_ { code := .add i64, args := (Arg.var p13.1, Arg.imm 2, ()) } fun iN =>
                  .jump Js1.1 (Arg.var iN.1, Arg.var ocN.1, ())))
              (.group (sig := [[i64]]) (fun _Js2 =>
                Blocks.cons (fun (pOc : Tup Val [i64]) =>
                  .jump Js.1 (Arg.var p11.2.1, Arg.var p11.1, Arg.var p13.1, Arg.var pOc.1, ()))
                Blocks.nil)
               (fun Js2 =>
                 .let_
                   { code := .cmp .ult i64 .bool rfl,
                     args := (Arg.var p13.1, Arg.var p11.2.2.2.1, ()) } fun bOdd =>
                 .jnz (Arg.var bOdd.1)
                   (.let_ { code := .mul i64, args := (Arg.var p13.2.1, Arg.imm 24, ()) }
                      fun q17 =>
                    .let_ { code := .add i64, args := (Arg.var p11.2.1, Arg.var q17.1, ()) }
                      fun q18 =>
                    .let_ { code := .mul i64, args := (Arg.var p13.1, Arg.imm 24, ()) } fun q19 =>
                    .let_ { code := .add i64, args := (Arg.var p11.1, Arg.var q19.1, ()) }
                      fun q20 =>
                    .call (as := [i64, i64, i64]) (bs := [i64]) "ca_poly_set"
                      (Arg.var ctx, Arg.var q18.1, Arg.var q20.1, ()) fun rS =>
                    .let_
                      { code := .cmp .eq i64 .bool rfl, args := (Arg.var rS.1, Arg.imm 0, ()) }
                      fun bS =>
                    .jnz (Arg.var bS.1) (.ret (Arg.imm 0, ()))
                      (.let_ { code := .add i64, args := (Arg.var p13.2.1, Arg.imm 1, ()) }
                         fun ocN =>
                       .jump Js2.1 (Arg.var ocN.1, ())))
                   (.jump Js2.1 (Arg.var p13.2.1, ())))))
          Blocks.nil)
          (fun Js1 => .jump Js1.1 (Arg.imm 0, Arg.imm 0, ())))
        (.let_ { code := .mul i64, args := (Arg.imm 0, Arg.imm 24, ()) } fun z24 =>
         .let_ { code := .add i64, args := (Arg.var p11.1, Arg.var z24.1, ()) } fun c0 =>
         .call (as := [i64, i64, i64]) (bs := [i64]) "ca_poly_set"
           (Arg.var ctx, Arg.var resPtr, Arg.var c0.1, ()) fun rF =>
         .ret (Arg.var rF.1, ())))
    Blocks.nil)
    (fun Js => .jump Js.1 (Arg.var cur, Arg.var nxt, Arg.var iEnd, Arg.var n, ()))

private theorem caPolySetRoots_tree_wp (Γ : Env)
    (hPSet : Γ.Has "ca_poly_set" caPolySetFullSpec)
    (hPMul : Γ.Has "ca_poly_mul" caPolyMulFullSpec)
    {L : CaCtxLayout} {ctx resPtr rootsPtr cur nxt n : BitVec 64}
    {st sti : PoolState} {ar ari : ArenaState} {cs csi : CaCtxState}
    {csRes roots : List CaElemRef} {curPs : List (List CaElemRef)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {ml1 : Mem 64}
    (hnPos : 0 < n.toNat) (hnBound : n.toNat ≤ 128102389400760776)
    (hcurLen : curPs.length = n.toNat) (hStep1 : CaStep st sti ar ari cs csi)
    (hwfR : ∀ c ∈ csRes, CaElemWf cs c)
    (hwf1 : ∀ p ∈ curPs, ∀ c ∈ p, CaElemWf csi c ∧ caFieldScale csi (caElemFieldIdx c) = 1)
    (hDen1 : (∀ r ∈ roots, ∃ v, caDen cs.toRef r = some v) →
      (∀ p ∈ curPs, ∀ c ∈ p, ∃ v, caDen csi.toRef c = some v) ∧
      ∀ z, (curPs.take n.toNat).foldl
        (fun a p => CComplex.cMul a (evalCaPolyD csi.toRef p z)) (1, 0) =
        roots.foldl (fun acc r =>
          CComplex.cMul acc (CComplex.cSub z ((caDen cs.toRef r).getD (0, 0)))) (1, 0))
    (hml1 : (CaCtxFullAt L ctx sti ari csi ⋆ CaPolyArrayAt sti cur curPs ⋆
      CaPolyArrayAt sti nxt (List.replicate n.toNat []) ⋆
      CaPolyFullAt sti resPtr csRes ⋆ CaFullArrayAt sti rootsPtr roots ⋆ R) ml1)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (csOut : List CaElemRef) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → (∀ c ∈ csOut, CaElemWf cs' c) →
        ((∀ r ∈ roots, ∃ v, caDen cs.toRef r = some v) → ∀ z,
          evalCaPolyD cs'.toRef csOut z =
            roots.foldl (fun acc r =>
              CComplex.cMul acc (CComplex.cSub z ((caDen cs.toRef r).getD (0, 0)))) (1, 0)) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaPolyFullAt st' resPtr csOut ⋆
          CaFullArrayAt st' rootsPtr roots ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaPolySlot resPtr ⋆
        CaFullArrayAt st' rootsPtr roots ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (caPolySetRootsTreeExpr ctx resPtr cur nxt (BitVec.ofNat 64 n.toNat) n) ml1 := by
  dsimp only [caPolySetRootsTreeExpr]
  have hnBv : BitVec.ofNat 64 n.toNat = n :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt n.isLt])
  let target : CComplex → CComplex := fun z =>
    roots.foldl (fun acc r =>
      CComplex.cMul acc (CComplex.cSub z ((caDen cs.toRef r).getD (0, 0)))) (1, 0)
  have hTreeInit : (∀ r ∈ roots, ∃ v, caDen cs.toRef r = some v) →
      ∀ z, (curPs.take n.toNat).foldl
        (fun a p => CComplex.cMul a (evalCaPolyD csi.toRef p z)) (1, 0) = target z :=
    fun hDR => (hDen1 hDR).2
  -- Loop 2 state: `(curPtr, nxtPtr, iDummy, count, st, ar, cs, curPs, nxtPs)`
  let Inv2 : BitVec 64 × BitVec 64 × BitVec 64 × Nat × PoolState × ArenaState ×
      CaCtxState × List (List CaElemRef) × List (List CaElemRef) → Prop :=
    fun ⟨_, _, _, cnt, st2, ar2', cs2, cPs, nPs⟩ =>
      1 ≤ cnt ∧ cnt ≤ n.toNat ∧ cPs.length = n.toNat ∧ nPs.length = n.toNat ∧
      CaStep st st2 ar ar2' cs cs2 ∧
      (∀ p ∈ cPs, ∀ c ∈ p, CaElemWf cs2 c ∧ caFieldScale cs2 (caElemFieldIdx c) = 1) ∧
      (∀ p ∈ nPs, ∀ c ∈ p, CaElemWf cs2 c ∧ caFieldScale cs2 (caElemFieldIdx c) = 1) ∧
      ((∀ r ∈ roots, ∃ v, caDen cs.toRef r = some v) →
        (∀ p ∈ cPs.take cnt, ∀ c ∈ p, ∃ v, caDen cs2.toRef c = some v) ∧
        ∀ z, (cPs.take cnt).foldl
          (fun a p => CComplex.cMul a (evalCaPolyD cs2.toRef p z)) (1, 0) = target z)
  let Mem2 : BitVec 64 × BitVec 64 × BitVec 64 × Nat × PoolState × ArenaState ×
      CaCtxState × List (List CaElemRef) × List (List CaElemRef) → Mem 64 → Prop :=
    fun ⟨curP, nxtP, _, _, st2, ar2', cs2, cPs, nPs⟩ =>
      CaCtxFullAt L ctx st2 ar2' cs2 ⋆ CaPolyArrayAt st2 curP cPs ⋆
      CaPolyArrayAt st2 nxtP nPs ⋆ CaPolyFullAt st2 resPtr csRes ⋆
      CaFullArrayAt st2 rootsPtr roots ⋆ R
  refine wp_while_record
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Nat × PoolState × ArenaState ×
      CaCtxState × List (List CaElemRef) × List (List CaElemRef))
    (proj := fun s => (s.1, s.2.1, s.2.2.1, BitVec.ofNat 64 s.2.2.2.1, ()))
    (μ := fun s => s.2.2.2.1) Inv2 Mem2 emp
    (fun J2 hJ2 => by
      wp_unfold
      have hArg : (cur, nxt, BitVec.ofNat 64 n.toNat, n, ()) =
          (cur, nxt, BitVec.ofNat 64 n.toNat, BitVec.ofNat 64 n.toNat, ()) := by rw [hnBv]
      rw [hArg]
      refine hJ2 (cur, nxt, BitVec.ofNat 64 n.toNat, n.toNat, sti, ari, csi, curPs,
          List.replicate n.toNat []) ml1
        ⟨hnPos, Nat.le_refl _, hcurLen, List.length_replicate, hStep1, hwf1,
         (fun p hp => by rw [(List.mem_replicate.mp hp).2]; exact fun _ h => nomatch h),
         fun hDR => ⟨fun p hp => (hDen1 hDR).1 p (List.mem_of_mem_take hp), hTreeInit hDR⟩⟩
        (by dsimp only [Mem2]; framecalc using hml1))
    (fun J2 ⟨curP, nxtP, iDum, cnt, st2, ar2', cs2, cPs, nPs⟩ ml2
      ⟨hcntGe1, hcntLe, hcPsLen, hnPsLen, hStep2, hwfC2, hwfN2, hDen2⟩ hml2 ih2 => ?_)
  have hcntNat : (BitVec.ofNat 64 cnt).toNat = cnt := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; fbranch hcntGt1 hcntLe1
  · have hcntGt : 1 < cnt := by rw [hcntNat] at hcntGt1; exact hcntGt1
    -- Inner loop: `while (i + 1 < count)`
    let InvIn : Nat × Nat × PoolState × ArenaState × CaCtxState ×
        List (List CaElemRef) → Prop :=
      fun ⟨ii, oc, stJ, arJ, csJ, nPsJ⟩ =>
        ii ≤ cnt ∧ ii = 2 * oc ∧ nPsJ.length = n.toNat ∧ CaStep st stJ ar arJ cs csJ ∧
        cs2.Extends csJ ∧ st2.Extends stJ ∧
        (∀ p ∈ nPsJ, ∀ c ∈ p, CaElemWf csJ c ∧ caFieldScale csJ (caElemFieldIdx c) = 1) ∧
        ((∀ r ∈ roots, ∃ v, caDen cs.toRef r = some v) →
          (∀ p ∈ nPsJ.take oc, ∀ c ∈ p, ∃ v, caDen csJ.toRef c = some v) ∧
          ∀ z, (nPsJ.take oc ++ (cPs.take cnt).drop ii).foldl
            (fun a p => CComplex.cMul a (evalCaPolyD csJ.toRef p z)) (1, 0) = target z)
    let MemIn : Nat × Nat × PoolState × ArenaState × CaCtxState ×
        List (List CaElemRef) → Mem 64 → Prop :=
      fun ⟨_, _, stJ, arJ, csJ, nPsJ⟩ =>
        CaCtxFullAt L ctx stJ arJ csJ ⋆ CaPolyArrayAt stJ curP cPs ⋆
        CaPolyArrayAt stJ nxtP nPsJ ⋆ CaPolyFullAt stJ resPtr csRes ⋆
        CaFullArrayAt stJ rootsPtr roots ⋆ R
    refine wp_while_record
      (α := Nat × Nat × PoolState × ArenaState × CaCtxState × List (List CaElemRef))
      (proj := fun s => (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2.1, ()))
      (μ := fun s => cnt - s.1) InvIn MemIn emp
      (fun Jin hJin => by
        wp_unfold
        exact hJin (0, 0, st2, ar2', cs2, nPs) ml2
          ⟨by omega, rfl, hnPsLen, hStep2, CaCtxState.Extends.refl cs2,
           PoolState.Extends.refl st2, hwfN2,
           fun hDR => ⟨fun _ h => by simp at h, fun z => by
             simp only [List.take_zero, List.drop_zero, List.nil_append]
             exact (hDen2 hDR).2 z⟩⟩
          (by dsimp only [MemIn]; dsimp only [Mem2] at hml2; framecalc using hml2))
      (fun Jin ⟨ii, oc, stJ, arJ, csJ, nPsJ⟩ mlJ
        ⟨hiiLe, hii2oc, hnPsJLen, hStepJ, hcs2J, hst2J, hwfNJ, hDenJ⟩ hmlJ ihJ => ?_)
    have hiiNat : (BitVec.ofNat 64 ii).toNat = ii := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hocNat : (BitVec.ofNat 64 oc).toNat = oc := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hii1Bv : BitVec.ofNat 64 ii + 1 = BitVec.ofNat 64 (ii + 1) :=
      bv64_ofNat_add_one (by omega)
    have hcs2Wf : cs2.Wf L := (caCtxFullAt_unpack
      (by dsimp only [Mem2] at hml2; framecalc using hml2 :
        (CaCtxFullAt L ctx st2 ar2' cs2 ⋆ _) ml2)).1
    have hcsJWf : csJ.Wf L := (caCtxFullAt_unpack
      (by dsimp only [MemIn] at hmlJ; framecalc using hmlJ :
        (CaCtxFullAt L ctx stJ arJ csJ ⋆ _) mlJ)).1
    simp only [Blocks.get]; wp_unfold; rw [hii1Bv]; fbranch hpairLt hpairGe
    · have hpair : ii + 1 < cnt := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hcntNat] at hpairLt
        exact hpairLt
      rw [show BitVec.ofNat 64 oc * 24 = BitVec.ofNat 64 (24 * oc) from bv64_mul_24_eq oc,
        show BitVec.ofNat 64 ii * 24 = BitVec.ofNat 64 (24 * ii) from bv64_mul_24_eq ii,
        show BitVec.ofNat 64 (ii + 1) * 24 =
          BitVec.ofNat 64 (24 * (ii + 1)) from bv64_mul_24_eq (ii + 1)]
      dsimp only [MemIn] at hmlJ
      rw [caPolyArrayAt_split_elem (by omega : oc < nPsJ.length),
        caPolyArrayAt_split_pair (by omega : ii + 1 < cPs.length)] at hmlJ
      have hne1 : nxtP + BitVec.ofNat 64 (24 * oc) ≠ curP + BitVec.ofNat 64 (24 * ii) :=
        caPolyFullAt_ptr_ne (m := mlJ) (by framecalc using hmlJ)
      have hne2 : nxtP + BitVec.ofNat 64 (24 * oc) ≠ curP + BitVec.ofNat 64 (24 * (ii + 1)) :=
        caPolyFullAt_ptr_ne (m := mlJ) (by framecalc using hmlJ)
      have hne3 : curP + BitVec.ofNat 64 (24 * ii) ≠ curP + BitVec.ofNat 64 (24 * (ii + 1)) :=
        caPolyFullAt_ptr_ne (m := mlJ) (by framecalc using hmlJ)
      refine wp_call_spec hPMul ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stJ, arJ, csJ, nPsJ[oc]'(by omega), cPs[ii]'(by omega),
        cPs[ii + 1]'(by omega),
        CaPolyArrayAt stJ nxtP (nPsJ.take oc) ⋆
        CaPolyArrayAt stJ (nxtP + BitVec.ofNat 64 (24 * (oc + 1))) (nPsJ.drop (oc + 1)) ⋆
        CaPolyArrayAt stJ curP (cPs.take ii) ⋆
        CaPolyArrayAt stJ (curP + BitVec.ofNat 64 (24 * (ii + 2))) (cPs.drop (ii + 2)) ⋆
        CaPolyFullAt stJ resPtr csRes ⋆ CaFullArrayAt stJ rootsPtr roots ⋆ R,
        hStepJ.1, hStepJ.2.2.1,
        fun c hc => (hwfNJ _ (List.getElem_mem (by omega)) c hc).1,
        fun c hc => caElemWf_mono_ctx hcs2J (hwfC2 _ (List.getElem_mem (by omega)) c hc).1,
        fun c hc => caElemWf_mono_ctx hcs2J (hwfC2 _ (List.getElem_mem (by omega)) c hc).1,
        fun c hc => by
          have h0 := hwfC2 _ (List.getElem_mem (by omega)) c hc
          rw [caFieldScale_elem_mono hcs2Wf hcs2J h0.1]; exact h0.2,
        fun c hc => by
          have h0 := hwfC2 _ (List.getElem_mem (by omega)) c hc
          rw [caFieldScale_elem_mono hcs2Wf hcs2J h0.1]; exact h0.2,
        by simp only [hne1, hne2, hne3, ↓reduceIte]; framecalc using hmlJ,
        fun rcM stM arM csM csOut mM hrcM hStepM => ?_⟩
      dsimp only; simp only [hne1, hne2, hne3, ↓reduceIte]
      refine ⟨fun h1M hwfOut hDenOut hmM => ?_, fun h0M hmM => ?_⟩
      · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
        wp_unfold
        rw [bv64_ofNat_add_one (by omega), show BitVec.ofNat 64 ii + 2 =
          BitVec.ofNat 64 (ii + 2) by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hiiNat, show (2 : BitVec 64).toNat = 2 from rfl,
            BitVec.toNat_ofNat]]
        have hMemM : (MemIn (ii + 2, oc + 1, stM, arM, csM, nPsJ.set oc csOut) ⋆ emp) mM := by
          have hTot := caPolySetRoots_mul_succ_repack (mM := mM) hStepM.2.1
            (by omega : oc < nPsJ.length) (by omega : ii + 1 < cPs.length)
            (by framecalc using hmM)
          dsimp only [MemIn]; framecalc using hTot
        refine ihJ (ii + 2, oc + 1, stM, arM, csM, nPsJ.set oc csOut) mM (by omega)
          ⟨by omega, by omega, by simp [hnPsJLen], CaStep.trans hStepJ hStepM,
           CaCtxState.Extends.trans hcs2J hStepM.2.2.2.2.1,
           PoolState.Extends.trans hst2J hStepM.2.1,
           fun p hp c hc => ?_, fun hDR => ⟨fun p hp c hc => ?_, fun z => ?_⟩⟩ hMemM
        · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
          by_cases hkeq : k = oc
          · subst hkeq; rw [List.getElem_set_self] at hc; exact hwfOut c hc
          · rw [List.getElem_set_ne (by omega)] at hc
            have h0 := hwfNJ _ (List.getElem_mem (by simp at hk; omega)) c hc
            exact ⟨caElemWf_mono_ctx hStepM.2.2.2.2.1 h0.1, by
              rw [caFieldScale_elem_mono hcsJWf hStepM.2.2.2.2.1 h0.1]; exact h0.2⟩
        · have htkSet : (nPsJ.set oc csOut).take (oc + 1) = nPsJ.take oc ++ [csOut] := by
            rw [List.take_succ_eq_append_getElem (by simp [hnPsJLen]; omega),
              List.getElem_set_self, List.take_set_of_le (Nat.le_refl _)]
          rw [htkSet] at hp
          rcases List.mem_append.mp hp with hp0 | hp1
          · obtain ⟨v, hv⟩ := (hDenJ hDR).1 p hp0 c hc
            exact ⟨v, caDen_mono_ctx hcsJWf hStepM.2.2.2.2.1 hv⟩
          · simp at hp1; subst hp1
            have hD1 : ∀ x ∈ cPs[ii]'(by omega), ∃ v, caDen csJ.toRef x = some v :=
              fun x hx =>
              let ⟨v, hv⟩ := (hDen2 hDR).1 _ (by
                have hm' :=
                  List.getElem_mem (l := cPs.take cnt) (n := ii) (by simp [hcPsLen]; omega)
                simpa [List.getElem_take] using hm') x hx
              ⟨v, caDen_mono_ctx hcs2Wf hcs2J hv⟩
            have hD2 : ∀ x ∈ cPs[ii + 1]'(by omega), ∃ v, caDen csJ.toRef x = some v :=
              fun x hx =>
              let ⟨v, hv⟩ := (hDen2 hDR).1 _ (by
                have hm' := List.getElem_mem (l := cPs.take cnt) (n := ii + 1)
                  (by simp [hcPsLen]; omega)
                simpa [List.getElem_take] using hm') x hx
              ⟨v, caDen_mono_ctx hcs2Wf hcs2J hv⟩
            exact (hDenOut hD1 hD2).1 c hc
        · exact caPolySetRoots_pair_den_step hcs2Wf hcsJWf hcs2J hStepM.2.2.2.2.1
            (by omega) (by omega) hpair (by omega) (hDen2 hDR).1 (hDenJ hDR).1
            (fun h1 h2 => (hDenOut h1 h2).2 z) ((hDenJ hDR).2 z)
      · subst h0M; fbranch _hokM hbadM
        · wp_unfold
          have hReC := caPolySetRoots_mul_fail_repack (mM := mM) hStepM.2.1
            (by omega : ii + 1 < cPs.length) (by framecalc using hmM)
          obtain ⟨arR, harR, hRa, hmR⟩ := caPolySetRoots_tree_retire_split (m := mM)
            (R := CaFullArrayAt stM rootsPtr roots ⋆ R) hStepM.2.2.1 (by framecalc using hReC)
          exact (hQ 0#64 stM arR csM [] mM (Or.inl rfl)
            (CaStep.trans hStepJ (CaStep.trans hStepM
              (CaStep.of_arena hStepM.1 harR hRa)))).2 rfl (by framecalc using hmR)
        · exact absurd rfl hbadM
    · -- Inner loop done (`ii + 1 ≥ cnt`): optional odd tail copy `if (ii < cnt)`
      have hpairDone : cnt ≤ ii + 1 := by
        simp only [BitVec.toNat_ofNat] at hpairGe; omega
      refine wp_join_state1
        (α := Nat × ArenaState × List (List CaElemRef))
        (proj := fun s => BitVec.ofNat 64 s.1)
        (fun ⟨oc', ar', nPs'⟩ m' =>
          1 ≤ oc' ∧ oc' < cnt ∧ nPs'.length = n.toNat ∧ ar'.Wf ∧ arJ.Extends ar' ∧
          (∀ p ∈ nPs', ∀ c ∈ p, CaElemWf csJ c ∧ caFieldScale csJ (caElemFieldIdx c) = 1) ∧
          ((∀ r ∈ roots, ∃ v, caDen cs.toRef r = some v) →
            (∀ p ∈ nPs'.take oc', ∀ c ∈ p, ∃ v, caDen csJ.toRef c = some v) ∧
            ∀ z, (nPs'.take oc').foldl
              (fun a p => CComplex.cMul a (evalCaPolyD csJ.toRef p z)) (1, 0) = target z) ∧
          (CaCtxFullAt L ctx stJ ar' csJ ⋆ CaPolyArrayAt stJ curP cPs ⋆
           CaPolyArrayAt stJ nxtP nPs' ⋆ CaPolyFullAt stJ resPtr csRes ⋆
           CaFullArrayAt stJ rootsPtr roots ⋆ R) m')
        (fun _ ⟨oc', ar', nPs'⟩ m'
          ⟨hocGe1, hocLt, hnPs'Len, har', hExt', hwfN', hDen', hm'⟩ => by
          simp only [Blocks.get]; wp_unfold
          exact ih2 (nxtP, curP, BitVec.ofNat 64 ii, oc', stJ, ar', csJ, nPs', cPs) m' hocLt
            ⟨hocGe1, by omega, hnPs'Len, hcPsLen,
             CaStep.trans hStepJ (CaStep.of_arena hStepJ.1 har' hExt'), hwfN',
             fun p hp c hc => by
               have h0 := hwfC2 p hp c hc
               exact ⟨caElemWf_mono_ctx hcs2J h0.1, by
                 rw [caFieldScale_elem_mono hcs2Wf hcs2J h0.1]; exact h0.2⟩,
             hDen'⟩ (by dsimp only [Mem2]; framecalc using hm'))
        (fun Jtail hJtail => ?_)
      wp_unfold; fbranch hoddLt hoddGe
      · have hodd : ii < cnt := by rw [hiiNat, hcntNat] at hoddLt; exact hoddLt
        have hEqOdd : ii + 1 = cnt := by omega
        rw [show BitVec.ofNat 64 oc * 24 = BitVec.ofNat 64 (24 * oc) from bv64_mul_24_eq oc,
          show BitVec.ofNat 64 ii * 24 = BitVec.ofNat 64 (24 * ii) from bv64_mul_24_eq ii]
        dsimp only [MemIn] at hmlJ
        rw [caPolyArrayAt_split_elem (by omega : oc < nPsJ.length),
          caPolyArrayAt_split_elem (by omega : ii < cPs.length)] at hmlJ
        have hneOdd : nxtP + BitVec.ofNat 64 (24 * oc) ≠ curP + BitVec.ofNat 64 (24 * ii) :=
          caPolyFullAt_ptr_ne (m := mlJ) (by framecalc using hmlJ)
        refine wp_call_spec hPSet ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stJ, arJ, csJ, nPsJ[oc]'(by omega), cPs[ii]'(by omega),
          CaPolyArrayAt stJ nxtP (nPsJ.take oc) ⋆
          CaPolyArrayAt stJ (nxtP + BitVec.ofNat 64 (24 * (oc + 1))) (nPsJ.drop (oc + 1)) ⋆
          CaPolyArrayAt stJ curP (cPs.take ii) ⋆
          CaPolyArrayAt stJ (curP + BitVec.ofNat 64 (24 * (ii + 1))) (cPs.drop (ii + 1)) ⋆
          CaPolyFullAt stJ resPtr csRes ⋆ CaFullArrayAt stJ rootsPtr roots ⋆ R,
          hStepJ.1, hStepJ.2.2.1,
          fun c hc => (hwfNJ _ (List.getElem_mem (by omega)) c hc).1,
          fun c hc => caElemWf_mono_ctx hcs2J (hwfC2 _ (List.getElem_mem (by omega)) c hc).1,
          by simp only [hneOdd, ↓reduceIte]; framecalc using hmlJ,
          fun rcS arS mS hrcS harS hExtS => ?_⟩
        dsimp only; simp only [hneOdd, ↓reduceIte]
        refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
        · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
          wp_unfold; rw [bv64_ofNat_add_one (by omega)]
          obtain ⟨mN, mR1, hu1, hd1, hN, hR1⟩ := sep_iff.mp
            (by framecalc using hmS :
              ((CaPolyArrayAt stJ nxtP (nPsJ.take oc) ⋆
                CaPolyFullAt stJ (nxtP + BitVec.ofNat 64 (24 * oc)) (cPs[ii]'(by omega)) ⋆
                CaPolyArrayAt stJ (nxtP + BitVec.ofNat 64 (24 * (oc + 1)))
                  (nPsJ.drop (oc + 1))) ⋆
               (CaCtxFullAt L ctx stJ arS csJ ⋆ CaPolyArrayAt stJ curP (cPs.take ii) ⋆
                CaPolyFullAt stJ (curP + BitVec.ofNat 64 (24 * ii)) (cPs[ii]'(by omega)) ⋆
                CaPolyArrayAt stJ (curP + BitVec.ofNat 64 (24 * (ii + 1)))
                  (cPs.drop (ii + 1)) ⋆
                CaPolyFullAt stJ resPtr csRes ⋆ CaFullArrayAt stJ rootsPtr roots ⋆ R)) mS)
          have hN' := caPolyArrayAt_set (by omega : oc < nPsJ.length) (cPs[ii]'(by omega)) hN
          have hTot1 := sep_iff.mpr ⟨mN, mR1, hu1, hd1, hN', hR1⟩
          have hMemS : (CaCtxFullAt L ctx stJ arS csJ ⋆ CaPolyArrayAt stJ curP cPs ⋆
              CaPolyArrayAt stJ nxtP (nPsJ.set oc (cPs[ii]'(by omega))) ⋆
              CaPolyFullAt stJ resPtr csRes ⋆ CaFullArrayAt stJ rootsPtr roots ⋆ R) mS := by
            rw [caPolyArrayAt_split_elem (by omega : ii < cPs.length)]
            framecalc using hTot1
          have htkSet : (nPsJ.set oc (cPs[ii]'(by omega))).take (oc + 1) =
              nPsJ.take oc ++ [cPs[ii]'(by omega)] := by
            rw [List.take_succ_eq_append_getElem (by simp [hnPsJLen]; omega),
              List.getElem_set_self, List.take_set_of_le (Nat.le_refl _)]
          refine hJtail (oc + 1, arS, nPsJ.set oc (cPs[ii]'(by omega))) mS
            ⟨by omega, by omega, by simp [hnPsJLen], harS, hExtS,
             fun p hp c hc => ?_, fun hDR => ⟨fun p hp c hc => ?_, fun z => ?_⟩, hMemS⟩
          · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
            by_cases hkeq : k = oc
            · subst hkeq; rw [List.getElem_set_self] at hc
              have h0 := hwfC2 _ (List.getElem_mem (by omega)) c hc
              exact ⟨caElemWf_mono_ctx hcs2J h0.1, by
                rw [caFieldScale_elem_mono hcs2Wf hcs2J h0.1]; exact h0.2⟩
            · rw [List.getElem_set_ne (by omega)] at hc
              exact hwfNJ _ (List.getElem_mem (by simp at hk; omega)) c hc
          · rw [htkSet] at hp
            rcases List.mem_append.mp hp with hp0 | hp1
            · exact (hDenJ hDR).1 p hp0 c hc
            · simp at hp1; subst hp1
              have hm' := List.getElem_mem (l := cPs.take cnt) (n := ii)
                (by simp [hcPsLen]; omega)
              have hm'' : cPs[ii]'(by omega) ∈ cPs.take cnt := by
                simpa [List.getElem_take] using hm'
              obtain ⟨v, hv⟩ := (hDen2 hDR).1 _ hm'' c hc
              exact ⟨v, caDen_mono_ctx hcs2Wf hcs2J hv⟩
          · rw [htkSet]
            have hDrop1 : (cPs.take cnt).drop ii = [cPs[ii]'(by omega)] := by
              rw [List.drop_eq_getElem_cons (by simp [hcPsLen]; omega),
                List.drop_of_length_le (by simp [hcPsLen]; omega)]
              simp only [List.getElem_take]
            rw [← hDrop1]; exact (hDenJ hDR).2 z
        · subst h0S; fbranch _hokS hbadS
          · wp_unfold
            have hReC : (CaCtxFullAt L ctx stJ arS csJ ⋆ CaPolyArrayAt stJ curP cPs ⋆
                CaPolyArrayAt stJ nxtP (nPsJ.take oc) ⋆
                CaPolySlot (nxtP + BitVec.ofNat 64 (24 * oc)) ⋆
                CaPolyArrayAt stJ (nxtP + BitVec.ofNat 64 (24 * (oc + 1)))
                  (nPsJ.drop (oc + 1)) ⋆
                CaPolyFullAt stJ resPtr csRes ⋆ CaFullArrayAt stJ rootsPtr roots ⋆ R) mS := by
              rw [caPolyArrayAt_split_elem (by omega : ii < cPs.length)]
              framecalc using hmS
            obtain ⟨arR, harR, hRa, hmR⟩ := caPolySetRoots_tree_retire_split (m := mS)
              (R := CaFullArrayAt stJ rootsPtr roots ⋆ R) harS (by framecalc using hReC)
            exact (hQ 0#64 stJ arR csJ [] mS (Or.inl rfl)
              (CaStep.trans hStepJ (CaStep.of_arena hStepJ.1 harR
                (ArenaState.Extends.trans hExtS hRa)))).2 rfl (by framecalc using hmR)
          · exact absurd rfl hbadS
      · have hiiEqCnt : ii = cnt := by rw [hiiNat, hcntNat] at hoddGe; omega
        dsimp only [MemIn] at hmlJ
        refine hJtail (oc, arJ, nPsJ) mlJ
          ⟨by omega, by omega, hnPsJLen, hStepJ.2.2.1, ArenaState.Extends.refl arJ,
           hwfNJ, fun hDR => ⟨(hDenJ hDR).1, fun z => ?_⟩, by framecalc using hmlJ⟩
        have hDrop0 : (cPs.take cnt).drop ii = [] :=
          List.drop_of_length_le (by simp [hcPsLen]; omega)
        simpa only [hDrop0, List.append_nil] using (hDenJ hDR).2 z
  · -- Outer Loop 2 done (`cnt = 1`): `return ca_poly_set(ctx, res, &cur[0])`
    have hcntEq1 : cnt = 1 := by
      rw [hcntNat, show (1 : BitVec 64).toNat = 1 from rfl] at hcntLe1; omega
    subst hcntEq1; dsimp only [Mem2] at hml2
    rw [show (0 : BitVec 64) * 24 = 0#64 by decide, BitVec.add_zero]
    rw [caPolyArrayAt_split_elem (by omega : 0 < cPs.length)] at hml2
    simp only [List.take_zero, CaPolyArrayAt, Nat.mul_zero, BitVec.add_zero] at hml2
    have hneRes : resPtr ≠ curP := caPolyFullAt_ptr_ne (m := ml2) (by framecalc using hml2)
    refine wp_call_spec hPSet ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st2, ar2', cs2, csRes, cPs[0]'(by omega),
      CaPolyArrayAt st2 (curP + 24#64) (cPs.drop 1) ⋆ CaPolyArrayAt st2 nxtP nPs ⋆
      CaFullArrayAt st2 rootsPtr roots ⋆ R,
      hStep2.1, hStep2.2.2.1, fun c hc => caElemWf_mono_ctx hStep2.2.2.2.2.1 (hwfR c hc),
      fun c hc => (hwfC2 _ (List.getElem_mem (by omega)) c hc).1,
      by simp only [hneRes, ↓reduceIte]; framecalc using hml2,
      fun rcF arF mF hrcF harF hExtF => ?_⟩
    dsimp only; simp only [hneRes, ↓reduceIte]
    refine ⟨fun h1F hmF => ?_, fun h0F hmF => ?_⟩
    · subst h1F; wp_unfold
      obtain ⟨arB, harB, hAB, hmB⟩ := caPolySetRoots_retire_final (curP := curP) (nxtP := nxtP)
        (m := mF) harF (by omega : 0 < cPs.length) (by framecalc using hmF)
      refine (hQ 1#64 st2 arB cs2 (cPs[0]'(by omega)) mF (Or.inr rfl)
        (CaStep.trans hStep2 (CaStep.of_arena hStep2.1 harB
          (ArenaState.Extends.trans hExtF hAB)))).1 rfl
        (fun c hc => (hwfC2 _ (List.getElem_mem (by omega)) c hc).1) (fun hDR z => ?_)
        (by framecalc using hmB)
      have hTk1 : cPs.take 1 = [cPs[0]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by omega), List.take_zero, List.nil_append]
      have hF := (hDen2 hDR).2 z
      rw [hTk1] at hF
      simp only [List.foldl_cons, List.foldl_nil] at hF
      have h1 : CComplex.cMul (1, 0) (evalCaPolyD cs2.toRef (cPs[0]'(by omega)) z) =
          evalCaPolyD cs2.toRef (cPs[0]'(by omega)) z := by
        simp only [CComplex.cMul]; ext <;> grind
      rwa [h1] at hF
    · subst h0F; wp_unfold
      obtain ⟨arB, harB, hAB, hmB⟩ := caPolySetRoots_retire_final (curP := curP) (nxtP := nxtP)
        (m := mF) harF (by omega : 0 < cPs.length) (by framecalc using hmF)
      exact (hQ 0#64 st2 arB cs2 [] mF (Or.inl rfl)
        (CaStep.trans hStep2 (CaStep.of_arena hStep2.1 harB
          (ArenaState.Extends.trans hExtF hAB)))).2 rfl
        (by framecalc using hmB)

private theorem caPolySetRoots_neg_pre {L : CaCtxLayout} {ctx cI rootsPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {i : Nat} {roots : List CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64} (hi : i < roots.length)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot cI ⋆ CaFullArrayAt st rootsPtr roots ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆
      CaUnaryPre L st cs cI (rootsPtr + BitVec.ofNat 64 (144 * i)) (roots[i]'hi)
        (CaFullArrayAt st rootsPtr roots ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullSlot cI ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun _ hR => caFullArrayAt_getElem_reads hi (R := F) (by framecalc using hR))⟩

theorem ca_poly_set_roots_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hOne : Γ.Has "ca_one" caOneFullSpec)
    (hNeg : Γ.Has "ca_neg" caNegFullSpec)
    (hFit : Γ.Has "ca_poly_fit_length" caPolyFitLengthFullSpec)
    (hPOne : Γ.Has "ca_poly_one" caPolyOneFullSpec)
    (hPSet : Γ.Has "ca_poly_set" caPolySetFullSpec)
    (hPMul : Γ.Has "ca_poly_mul" caPolyMulFullSpec) :
    ∀ xs m Q X, caPolySetRootsFullSpec xs m Q X → Func.wp Γ ca_poly_set_roots.body xs m Q X := by
  rintro ⟨ctx, resPtr, rootsPtr, n, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, csRes, roots, R, hst, har, hrLen, hwfR, hwfRoots, hscRoots, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  dsimp only [Func.wp, ca_poly_set_roots, ca_poly_set_roots_body]
  wp_unfold; fbranch hn0 hnNz
  · -- Case `n == 0`: return `ca_poly_one(ctx, res)`
    have hrNil : roots = [] := List.eq_nil_of_length_eq_zero (by rw [hrLen, hn0]; rfl)
    subst hrNil
    refine wp_call_spec hPOne ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar, cs, csRes, CaFullArrayAt st rootsPtr [] ⋆ R, hst, har, hwfR,
      by framecalc using hm, fun rc ar1 m1 hrc har1 hExt1 => ?_⟩
    dsimp only; refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; wp_unfold
      refine (hQ 1#64 st ar1 cs [.rat 1] m1 (Or.inr rfl) (CaStep.of_arena hst har1 hExt1)).1 rfl
        (fun c hc => by simp at hc; subst hc; trivial) (fun _ z => ?_) (by framecalc using hm1)
      simp only [evalCaPolyD, caDen, CReal.ofRat_one, Option.getD_some, List.foldl_nil]
      simp only [CComplex.cAdd, CComplex.cMul]; ext <;> simp <;> grind
    · subst h0; wp_unfold
      have hS := sep_mono (P' := CaPolySlot resPtr) (fun _ h => caPolyFullAt_to_caPolySlot h)
        (by framecalc using hm1 : (CaPolyFullAt st resPtr csRes ⋆
          (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullArrayAt st rootsPtr [] ⋆ R)) m1)
      exact (hQ 0#64 st ar1 cs [] m1 (Or.inl rfl) (CaStep.of_arena hst har1 hExt1)).2 rfl
        (by framecalc using hS)
  · -- Case `n > 0`
    have hnPos : 0 < n.toNat := by
      cases h : n.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hnNz
      | succ _ => exact Nat.zero_lt_succ _
    have hnBound : n.toNat ≤ 128102389400760776 := by
      obtain ⟨mArr, _, _, _, hArr, _⟩ := sep_iff.mp
        (by framecalc using hm : (CaFullArrayAt st rootsPtr roots ⋆
          (CaCtxFullAt L ctx st ar cs ⋆ CaPolyFullAt st resPtr csRes ⋆ R)) m)
      have := caFullArrayAt_length_bound hArr; omega
    have hnBv : BitVec.ofNat 64 n.toNat = n :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt n.isLt])
    have hmul24 : n * 24 = BitVec.ofNat 64 (24 * n.toNat) := by
      conv => lhs; rw [← hnBv]
      exact bv64_mul_24_eq n.toNat
    have hal24 : ((if (BitVec.ofNat 64 (24 * n.toNat)).toNat = 0 then 8
        else (BitVec.ofNat 64 (24 * n.toNat)).toNat) + 7) / 8 * 8 = 24 * n.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
    have hmCtx0 : (CaCtxFullAt L ctx st ar cs ⋆
        (CaPolyFullAt st resPtr csRes ⋆ CaFullArrayAt st rootsPtr roots ⋆ R)) m := by
      framecalc using hm
    refine ⟨L.polyPtr, caCtxFullAt_load_poly hmCtx0, L.arenaPtr, caCtxFullAt_load_arena hmCtx0, ?_⟩
    rw [hmul24]
    have hFailRes : ∀ (ar' : ArenaState) (m' : Mem 64), ar'.Wf → ar.Extends ar' →
        (CaCtxFullAt L ctx st ar' cs ⋆
         (CaPolyFullAt st resPtr csRes ⋆ CaFullArrayAt st rootsPtr roots ⋆ R)) m' →
        Q (0#64, ()) m' := fun ar' m' har' hExt' hm' => by
      have hS := sep_mono (P' := CaPolySlot resPtr) (fun _ h => caPolyFullAt_to_caPolySlot h)
        (by framecalc using hm' : (CaPolyFullAt st resPtr csRes ⋆
          (CaCtxFullAt L ctx st ar' cs ⋆ CaFullArrayAt st rootsPtr roots ⋆ R)) m')
      exact (hQ 0#64 st ar' cs [] m' (Or.inl rfl) (CaStep.of_arena hst har' hExt')).2 rfl
        (by framecalc using hS)
    refine wp_ca_arena_alloc (bytes := BitVec.ofNat 64 (24 * n.toNat)) (al := 24 * n.toNat)
      hAlloc har rfl rfl hal24 hmCtx0 (fun m1 hm1 => ?_)
      (fun cur ar1 m1 hcurNe har1 hExt1 hm1 => ?_)
    · wp_unfold; rw [hmul24]
      refine wp_ca_arena_alloc (bytes := BitVec.ofNat 64 (24 * n.toNat)) (al := 24 * n.toNat)
        hAlloc har rfl rfl hal24 hm1
        (fun m2 hm2 => by
          fbranch _h hne
          · wp_unfold; exact hFailRes ar m2 har (ArenaState.Extends.refl ar) hm2
          · exact absurd rfl hne)
        (fun nxt ar2 m2 _ har2 hExt2 hm2 => by
          fbranch _h hne
          · wp_unfold
            obtain ⟨ar3, har3, h3, hm3⟩ := caCtxFullAt_retire_region har2 (by omega)
              (by framecalc using hm2 : (CaCtxFullAt L ctx st ar2 cs ⋆
                region nxt (24 * n.toNat) ⋆
                (CaPolyFullAt st resPtr csRes ⋆ CaFullArrayAt st rootsPtr roots ⋆ R)) m2)
            exact hFailRes ar3 m2 har3 (ArenaState.Extends.trans hExt2 h3) hm3
          · exact absurd rfl hne)
    · wp_unfold; rw [hmul24]
      refine wp_ca_arena_alloc (bytes := BitVec.ofNat 64 (24 * n.toNat)) (al := 24 * n.toNat)
        hAlloc har1 rfl rfl hal24
        (by framecalc using hm1 : (CaCtxFullAt L ctx st ar1 cs ⋆
          (region cur (24 * n.toNat) ⋆ CaPolyFullAt st resPtr csRes ⋆
           CaFullArrayAt st rootsPtr roots ⋆ R)) m1)
        (fun m2 hm2 => by
          fbranch h0 _hne; · exact absurd h0 hcurNe
          fbranch _h hne
          · wp_unfold
            obtain ⟨ar3, har3, h3, hm3⟩ := caCtxFullAt_retire_region har1 (by omega)
              (by framecalc using hm2 : (CaCtxFullAt L ctx st ar1 cs ⋆
                region cur (24 * n.toNat) ⋆
                (CaPolyFullAt st resPtr csRes ⋆ CaFullArrayAt st rootsPtr roots ⋆ R)) m2)
            exact hFailRes ar3 m2 har3 (ArenaState.Extends.trans hExt1 h3) hm3
          · exact absurd rfl hne)
        (fun nxt ar2 m2 hnxtNe har2 hExt2 hm2 => ?_)
      fbranch h0 _hne; · exact absurd h0 hcurNe
      fbranch h0' _hne'; · exact absurd h0' hnxtNe
      have hExt02 := ArenaState.Extends.trans hExt1 hExt2
      -- Loop 1: initialize `cur[i] = (x - roots[i])`, `nxt[i] = 0` for `i < n`
      let target : CComplex → CComplex := fun z =>
        roots.foldl (fun acc r =>
          CComplex.cMul acc (CComplex.cSub z ((caDen cs.toRef r).getD (0, 0)))) (1, 0)
      let Inv1 : Nat × PoolState × ArenaState × CaCtxState × List (List CaElemRef) → Prop :=
        fun ⟨i, sti, ari, csi, curPs⟩ =>
          i ≤ n.toNat ∧ curPs.length = i ∧ CaStep st sti ar ari cs csi ∧
          (∀ p ∈ curPs, ∀ c ∈ p, CaElemWf csi c ∧ caFieldScale csi (caElemFieldIdx c) = 1) ∧
          ((∀ r ∈ roots, ∃ v, caDen cs.toRef r = some v) →
            (∀ p ∈ curPs, ∀ c ∈ p, ∃ v, caDen csi.toRef c = some v) ∧
            ∀ k (hk : k < curPs.length) (hkr : k < roots.length) z,
              evalCaPolyD csi.toRef (curPs[k]'hk) z =
                CComplex.cSub z ((caDen cs.toRef (roots[k]'hkr)).getD (0, 0)))
      let Mem1 : Nat × PoolState × ArenaState × CaCtxState × List (List CaElemRef) → Mem 64 →
        Prop :=
        fun ⟨i, sti, ari, csi, curPs⟩ =>
          CaCtxFullAt L ctx sti ari csi ⋆ CaPolyArrayAt sti cur curPs ⋆
          region (cur + BitVec.ofNat 64 (24 * i)) (24 * (n.toNat - i)) ⋆
          CaPolyArrayAt sti nxt (List.replicate i []) ⋆
          region (nxt + BitVec.ofNat 64 (24 * i)) (24 * (n.toNat - i)) ⋆
          CaPolyFullAt sti resPtr csRes ⋆ CaFullArrayAt sti rootsPtr roots ⋆ R
      refine wp_while_record
        (α := Nat × PoolState × ArenaState × CaCtxState × List (List CaElemRef))
        (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => n.toNat - s.1) Inv1 Mem1 emp
        (fun J1 hJ1 => by
          wp_unfold
          refine hJ1 (0, st, ar2, cs, []) m2
            ⟨Nat.zero_le _, rfl, CaStep.of_arena hst har2 hExt02,
             (fun _ h => nomatch h),
             fun _ => ⟨(fun _ h => nomatch h), fun _ hk => nomatch hk⟩⟩ ?_
          dsimp only [Mem1]; simp only [CaPolyArrayAt, List.replicate_zero, Nat.mul_zero,
            Nat.sub_zero, BitVec.add_zero]; framecalc using hm2)
        (fun J1 ⟨i, sti, ari, csi, curPs⟩ ml1 ⟨hiLe, hcurLen, hStep1, hwf1, hDen1⟩ hml1 ih1 => ?_)
      have hiNat : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
      · have hiLtN : i < n.toNat := by rw [hiNat] at hiLt; exact hiLt
        have hcsiWf : csi.Wf L := (caCtxFullAt_unpack
          (by dsimp only [Mem1] at hml1; framecalc using hml1 :
            (CaCtxFullAt L ctx sti ari csi ⋆ _) ml1)).1
        rw [show BitVec.ofNat 64 i * 24 = BitVec.ofNat 64 (24 * i) from bv64_mul_24_eq i]
        -- Split off `region (cur + 24*i) 24` and `region (nxt + 24*i) 24`
        have hSp1 : (region (cur + BitVec.ofNat 64 (24 * i)) 24 ⋆
            (region (nxt + BitVec.ofNat 64 (24 * i)) 24 ⋆
             CaCtxFullAt L ctx sti ari csi ⋆ CaPolyArrayAt sti cur curPs ⋆
             region (cur + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
             CaPolyArrayAt sti nxt (List.replicate i []) ⋆
             region (nxt + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
             CaPolyFullAt sti resPtr csRes ⋆ CaFullArrayAt sti rootsPtr roots ⋆ R)) ml1 := by
          dsimp only [Mem1] at hml1
          rw [show 24 * (n.toNat - i) = 24 + 24 * (n.toNat - (i + 1)) by omega,
            region_split (by omega), bv64_mul_24_succ, region_split (by omega),
            bv64_mul_24_succ] at hml1
          framecalc using hml1
        obtain ⟨hokC0, hokC1, hokC2, hCur0⟩ := store_region24_zero hSp1
        rw [show (0 : BitVec 64) = 0#64 from rfl, show (8 : BitVec 64) = 8#64 from rfl,
          show (16 : BitVec 64) = 16#64 from rfl]
        refine ⟨hokC0, hokC1, hokC2, ?_⟩
        let mC := storeMem (storeMem (storeMem ml1 i64 (cur + BitVec.ofNat 64 (24 * i)) 0#64)
          i64 (cur + BitVec.ofNat 64 (24 * i) + 8#64) 0#64)
          i64 (cur + BitVec.ofNat 64 (24 * i) + 16#64) 0#64
        have hmC : (region (nxt + BitVec.ofNat 64 (24 * i)) 24 ⋆
            (CaPolyFullAt sti (cur + BitVec.ofNat 64 (24 * i)) [] ⋆
             CaCtxFullAt L ctx sti ari csi ⋆ CaPolyArrayAt sti cur curPs ⋆
             region (cur + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
             CaPolyArrayAt sti nxt (List.replicate i []) ⋆
             region (nxt + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
             CaPolyFullAt sti resPtr csRes ⋆ CaFullArrayAt sti rootsPtr roots ⋆ R)) mC := by
          have h : (CaPolyFullAt sti (cur + BitVec.ofNat 64 (24 * i)) [] ⋆ _) mC := hCur0 sti
          framecalc using h
        obtain ⟨hokN0, hokN1, hokN2, hNxt0⟩ := store_region24_zero hmC
        refine ⟨hokN0, hokN1, hokN2, ?_⟩
        let mN := storeMem (storeMem (storeMem mC i64 (nxt + BitVec.ofNat 64 (24 * i)) 0#64)
          i64 (nxt + BitVec.ofNat 64 (24 * i) + 8#64) 0#64)
          i64 (nxt + BitVec.ofNat 64 (24 * i) + 16#64) 0#64
        have hmN : (CaCtxFullAt L ctx sti ari csi ⋆
            CaPolyFullAt sti (cur + BitVec.ofNat 64 (24 * i)) [] ⋆
            (CaPolyArrayAt sti cur curPs ⋆
             region (cur + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
             CaPolyArrayAt sti nxt (List.replicate (i + 1) []) ⋆
             region (nxt + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
             CaPolyFullAt sti resPtr csRes ⋆ CaFullArrayAt sti rootsPtr roots ⋆ R)) mN := by
          have h : (CaPolyFullAt sti (nxt + BitVec.ofNat 64 (24 * i)) [] ⋆ _) mN := hNxt0 sti
          rw [show List.replicate (i + 1) ([] : List CaElemRef) =
                List.replicate i [] ++ [[]] by simp [List.replicate_succ'],
            caPolyArrayAt_append_eq, List.length_replicate]
          simp only [CaPolyArrayAt]; framecalc using h
        -- Call `ca_poly_fit_length(ctx, &cur[i], 2)`
        refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
        refine ⟨L, sti, ari, csi, [], _, hStep1.1, hStep1.2.2.1, (fun _ h => nomatch h), hmN,
          fun rcF arF mF hrcF harF hExtF => ?_⟩
        dsimp only; refine ⟨fun h1 ⟨cI, allocI, hleI, h2Le, hltI, hmF⟩ => ?_, fun h0 hmF => ?_⟩
        · subst h1; fbranch hbad _hok; · exact absurd hbad (by decide)
          have h2LeN : 2 ≤ allocI := by simpa using h2Le
          have hRawF : (CaPolyRaw sti (cur + BitVec.ofNat 64 (24 * i)) cI 0 allocI [] ⋆
              (CaCtxFullAt L ctx sti arF csi ⋆ CaPolyArrayAt sti cur curPs ⋆
               region (cur + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
               CaPolyArrayAt sti nxt (List.replicate (i + 1) []) ⋆
               region (nxt + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
               CaPolyFullAt sti resPtr csRes ⋆ CaFullArrayAt sti rootsPtr roots ⋆ R)) mF := by
            unfold CaPolyRaw; simp only [List.length_nil] at hmF ⊢; framecalc using hmF
          have hSlF := caPolyRaw_to_slots (by omega) hRawF
          rw [show allocI = 1 + (1 + (allocI - 2)) by omega,
            caFullSlotsAt_add_eq, caFullSlotsAt_add_eq,
            show 144 * 1 = 144 by decide, show cI + 144#64 + 144#64 = cI + 288#64 by
              rw [BitVec.add_assoc]; rfl] at hSlF
          simp only [CaFullSlotsAt] at hSlF
          wp_unfold
          refine ⟨cI, loadVal_cell64 (by framecalc using hSlF), ?_⟩
          rw [show cI + 0#64 * 144 = cI by bv_normalize,
            show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
          have hNegPre := caPolySetRoots_neg_pre (m := mF) (by omega : i < roots.length)
            (F := cell64 (cur + BitVec.ofNat 64 (24 * i)) cI ⋆
              cell64 (cur + BitVec.ofNat 64 (24 * i) + 8#64) 0#64 ⋆
              cell64 (cur + BitVec.ofNat 64 (24 * i) + 16#64) (BitVec.ofNat 64 allocI) ⋆
              CaFullSlot (cI + 144#64) ⋆ CaFullSlotsAt (cI + 288#64) (allocI - 2) ⋆
              CaPolyArrayAt sti cur curPs ⋆
              region (cur + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
              CaPolyArrayAt sti nxt (List.replicate (i + 1) []) ⋆
              region (nxt + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
              CaPolyFullAt sti resPtr csRes ⋆ R) (by framecalc using hSlF)
          have hwfRi := caElemWf_mono_ctx hStep1.2.2.2.2.1
            (hwfRoots _ (List.getElem_mem (l := roots) (n := i) (by omega)))
          have hscRi : caFieldScale csi (caElemFieldIdx (roots[i]'(by omega))) = 1 := by
            rw [caFieldScale_elem_mono hcsWf hStep1.2.2.2.2.1
              (hwfRoots _ (List.getElem_mem (l := roots) (n := i) (by omega)))]
            exact hscRoots _ (List.getElem_mem (l := roots) (n := i) (by omega))
          refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨L, sti, arF, csi, roots[i]'(by omega), _, hStep1.1, harF, hwfRi, hNegPre,
            fun rcN stN arN csN negR mNeg hrcN hStepN => ?_⟩
          dsimp only; refine ⟨fun h1N hwfNeg hscNeg hDenNeg _ hmNeg => ?_, fun h0N hmNeg => ?_⟩
          · subst h1N; fbranch hbadN _hokN; · exact absurd hbadN (by decide)
            wp_unfold
            refine ⟨cI, loadVal_cell64 (by framecalc using hmNeg), ?_⟩
            rw [show cI + (1 : BitVec 64) * 144 = cI + 144#64 by bv_normalize]
            -- Call `ca_one(ctx, cI + 144)`
            refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stN, arN, csN, _, hStepN.1, hStepN.2.2.1,
              by framecalc using hmNeg, fun arO mO harO hExtO hmO => ?_⟩
            dsimp only; wp_unfold
            obtain ⟨hstL, hmL⟩ := store_cell64 (m := mO) 2#64
              (by framecalc using hmO : (cell64 (cur + BitVec.ofNat 64 (24 * i) + 8#64) 0#64 ⋆
                (CaCtxFullAt L ctx stN arO csN ⋆ CaFullAt stN cI negR ⋆
                 CaFullAt stN (cI + 144#64) (.rat 1) ⋆ cell64 (cur + BitVec.ofNat 64 (24 * i)) cI ⋆
                 cell64 (cur + BitVec.ofNat 64 (24 * i) + 16#64) (BitVec.ofNat 64 allocI) ⋆
                 CaFullSlotsAt (cI + 288#64) (allocI - 2) ⋆ CaPolyArrayAt sti cur curPs ⋆
                 region (cur + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
                 CaPolyArrayAt sti nxt (List.replicate (i + 1) []) ⋆
                 region (nxt + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
                 CaPolyFullAt sti resPtr csRes ⋆ CaFullArrayAt sti rootsPtr roots ⋆ R)) mO)
            rw [show BitVec.ofNat 64 i * 24 = BitVec.ofNat 64 (24 * i) from bv64_mul_24_eq i,
              show (2 : BitVec 64) = 2#64 from rfl]
            refine ⟨hstL, ?_⟩
            rw [bv64_ofNat_add_one (by omega)]
            let mL := storeMem mO i64 (cur + BitVec.ofNat 64 (24 * i) + 8#64) 2#64
            have hmL0 : (cell64 (cur + BitVec.ofNat 64 (24 * i) + 8#64) 2#64 ⋆
                (CaCtxFullAt L ctx stN arO csN ⋆ CaFullAt stN cI negR ⋆
                 CaFullAt stN (cI + 144#64) (.rat 1) ⋆ cell64 (cur + BitVec.ofNat 64 (24 * i)) cI ⋆
                 cell64 (cur + BitVec.ofNat 64 (24 * i) + 16#64) (BitVec.ofNat 64 allocI) ⋆
                 CaFullSlotsAt (cI + 288#64) (allocI - 2) ⋆ CaPolyArrayAt sti cur curPs ⋆
                 region (cur + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
                 CaPolyArrayAt sti nxt (List.replicate (i + 1) []) ⋆
                 region (nxt + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
                 CaPolyFullAt sti resPtr csRes ⋆ CaFullArrayAt sti rootsPtr roots ⋆ R)) mL := hmL
            have hStep1O : CaStep st stN ar arO cs csN :=
              CaStep.trans hStep1 (CaStep.trans (CaStep.of_arena hStep1.1 harF hExtF)
                (CaStep.trans hStepN (CaStep.of_arena hStepN.1 harO hExtO)))
            have hcsNWf : csN.Wf L := (caCtxFullAt_unpack
              (by framecalc using hmL0 : (CaCtxFullAt L ctx stN arO csN ⋆ _) mL)).1
            have hMem1' : (Mem1 (i + 1, stN, arO, csN, curPs ++ [[negR, .rat 1]]) ⋆ emp) mL := by
              have hM1 := sep_mono (P' := CaPolyArrayAt stN cur curPs)
                (fun _ h => CaPolyArrayAt.mono hStepN.2.1 h)
                (by framecalc using hmL0 : (CaPolyArrayAt sti cur curPs ⋆ _) mL)
              have hM2 := sep_mono (P' := CaPolyArrayAt stN nxt (List.replicate (i + 1) []))
                (fun _ h => CaPolyArrayAt.mono hStepN.2.1 h)
                (by framecalc using hM1 :
                  (CaPolyArrayAt sti nxt (List.replicate (i + 1) []) ⋆ _) mL)
              have hM3 := sep_mono (P' := CaPolyFullAt stN resPtr csRes)
                (fun _ h => CaPolyFullAt.mono hStepN.2.1 h)
                (by framecalc using hM2 : (CaPolyFullAt sti resPtr csRes ⋆ _) mL)
              have hM4 := sep_mono (P' := CaFullArrayAt stN rootsPtr roots)
                (fun _ h => CaFullArrayAt.mono hStepN.2.1 h)
                (by framecalc using hM3 : (CaFullArrayAt sti rootsPtr roots ⋆ _) mL)
              obtain ⟨mP, mRest, hu, hd, hP, hRest⟩ := sep_iff.mp
                (by framecalc using hM4 :
                  ((cell64 (cur + BitVec.ofNat 64 (24 * i)) cI ⋆
                    cell64 (cur + BitVec.ofNat 64 (24 * i) + 8#64) 2#64 ⋆
                    cell64 (cur + BitVec.ofNat 64 (24 * i) + 16#64) (BitVec.ofNat 64 allocI) ⋆
                    CaFullAt stN cI negR ⋆ CaFullAt stN (cI + 144#64) (.rat 1) ⋆
                    CaFullSlotsAt (cI + 288#64) (allocI - 2)) ⋆
                   (CaCtxFullAt L ctx stN arO csN ⋆ CaPolyArrayAt stN cur curPs ⋆
                    region (cur + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
                    CaPolyArrayAt stN nxt (List.replicate (i + 1) []) ⋆
                    region (nxt + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
                    CaPolyFullAt stN resPtr csRes ⋆ CaFullArrayAt stN rootsPtr roots ⋆ R)) mL)
              have hPF : CaPolyFullAt stN (cur + BitVec.ofNat 64 (24 * i)) [negR, .rat 1] mP :=
                ⟨cI, allocI, by simp; omega, hltI, by
                  simp only [List.length_cons, List.length_nil, CaFullArrayAt,
                    show 144 * 2 = 288 by decide]
                  framecalc using hP⟩
              have hTot := sep_iff.mpr ⟨mP, mRest, hu, hd, hPF, hRest⟩
              dsimp only [Mem1]
              rw [caPolyArrayAt_append_eq, hcurLen]
              simp only [CaPolyArrayAt]; framecalc using hTot
            refine ih1 (i + 1, stN, arO, csN, curPs ++ [[negR, .rat 1]]) mL (by omega)
              ⟨by omega, by simp [hcurLen], hStep1O, fun p hp c hc => ?_,
               fun hDR => ⟨fun p hp c hc => ?_, fun k hk hkr z => ?_⟩⟩ hMem1'
            · rcases List.mem_append.mp hp with hp0 | hp1
              · have h0 := hwf1 p hp0 c hc
                exact ⟨caElemWf_mono_ctx hStepN.2.2.2.2.1 h0.1, by
                  rw [caFieldScale_elem_mono hcsiWf hStepN.2.2.2.2.1 h0.1]; exact h0.2⟩
              · simp at hp1; subst hp1; simp at hc
                rcases hc with rfl | rfl
                · exact ⟨hwfNeg, hscNeg hscRi⟩
                · exact ⟨trivial, caFieldScale_zero hcsNWf⟩
            · rcases List.mem_append.mp hp with hp0 | hp1
              · obtain ⟨v, hv⟩ := (hDen1 hDR).1 p hp0 c hc
                exact ⟨v, caDen_mono_ctx hcsiWf hStepN.2.2.2.2.1 hv⟩
              · simp at hp1; subst hp1; simp at hc
                rcases hc with rfl | rfl
                · obtain ⟨vr, hvr⟩ := hDR _ (List.getElem_mem (by omega : i < roots.length))
                  exact ⟨caCNeg vr, hDenNeg vr (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hvr) trivial⟩
                · exact ⟨(1, 0), by simp [caDen, CReal.ofRat_one]⟩
            · by_cases hki : k < i
              · rw [List.getElem_append_left (by omega)]
                have hpDef := (hDen1 hDR).1 _ (List.getElem_mem (by omega : k < curPs.length))
                have hEq : evalCaPolyD csN.toRef (curPs[k]'(by omega)) z =
                    evalCaPolyD csi.toRef (curPs[k]'(by omega)) z := by
                  have hF := polyProdFold_mono hcsiWf hStepN.2.2.2.2.1 (ps := [curPs[k]'(by omega)])
                    (fun q hq => by simp at hq; subst hq; exact hpDef) z (1, 0)
                  simp only [List.foldl_cons, List.foldl_nil] at hF
                  have h1 : ∀ w : CComplex, CComplex.cMul (1, 0) w = w := fun w => by
                    simp only [CComplex.cMul]; ext <;> grind
                  rwa [h1, h1] at hF
                rw [hEq]; exact (hDen1 hDR).2 k (by omega) hkr z
              · have hkEq : k = i := by simp [hcurLen] at hk; omega
                subst k
                rw [List.getElem_append_right (by omega)]
                simp only [List.getElem_singleton]
                obtain ⟨vr, hvr⟩ := hDR _ (List.getElem_mem (by omega : i < roots.length))
                rw [hvr, Option.getD_some]
                exact evalCaPolyD_linear_neg csN.toRef
                  (hDenNeg vr (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hvr) trivial) z
          · subst h0N; fbranch _hokN hbadN
            · wp_unfold
              have hM1 := sep_mono (P' := CaPolyArrayAt stN cur curPs)
                (fun _ h => CaPolyArrayAt.mono hStepN.2.1 h)
                (by framecalc using hmNeg : (CaPolyArrayAt sti cur curPs ⋆ _) mNeg)
              have hM2 := sep_mono (P' := CaPolyArrayAt stN nxt (List.replicate (i + 1) []))
                (fun _ h => CaPolyArrayAt.mono hStepN.2.1 h)
                (by framecalc using hM1 :
                  (CaPolyArrayAt sti nxt (List.replicate (i + 1) []) ⋆ _) mNeg)
              have hM3 := sep_mono (P' := CaPolyFullAt stN resPtr csRes)
                (fun _ h => CaPolyFullAt.mono hStepN.2.1 h)
                (by framecalc using hM2 : (CaPolyFullAt sti resPtr csRes ⋆ _) mNeg)
              have hM4 := sep_mono (P' := CaFullArrayAt stN rootsPtr roots)
                (fun _ h => CaFullArrayAt.mono hStepN.2.1 h)
                (by framecalc using hM3 : (CaFullArrayAt sti rootsPtr roots ⋆ _) mNeg)
              obtain ⟨mP, mRest, hu, hd, hP, hRest⟩ := sep_iff.mp
                (by framecalc using hM4 :
                  ((cell64 (cur + BitVec.ofNat 64 (24 * i)) cI ⋆
                    cell64 (cur + BitVec.ofNat 64 (24 * i) + 8#64) 0#64 ⋆
                    cell64 (cur + BitVec.ofNat 64 (24 * i) + 16#64) (BitVec.ofNat 64 allocI) ⋆
                    CaFullSlot cI ⋆ CaFullSlot (cI + 144#64) ⋆
                    CaFullSlotsAt (cI + 288#64) (allocI - 2)) ⋆
                   (CaCtxFullAt L ctx stN arN csN ⋆ CaPolyArrayAt stN cur curPs ⋆
                    region (cur + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
                    CaPolyArrayAt stN nxt (List.replicate (i + 1) []) ⋆
                    region (nxt + BitVec.ofNat 64 (24 * (i + 1))) (24 * (n.toNat - (i + 1))) ⋆
                    CaPolyFullAt stN resPtr csRes ⋆ CaFullArrayAt stN rootsPtr roots ⋆ R)) mNeg)
              have hPSl : CaPolySlot (cur + BitVec.ofNat 64 (24 * i)) mP := by
                refine ⟨cI, 0, allocI, by omega, hltI, ?_⟩
                rw [show allocI = 1 + (1 + (allocI - 2)) by omega,
                  caFullSlotsAt_add_eq, caFullSlotsAt_add_eq,
                  show 144 * 1 = 144 by decide, show cI + 144#64 + 144#64 = cI + 288#64 by
                    rw [BitVec.add_assoc]; rfl]
                simp only [CaFullSlotsAt]; framecalc using hP
              have hTot := sep_iff.mpr ⟨mP, mRest, hu, hd, hPSl, hRest⟩
              obtain ⟨arA, harA, hAa, hmA⟩ := caCtxFullAt_retire_polySlot hStepN.2.2.1
                (by framecalc using hTot : (CaCtxFullAt L ctx stN arN csN ⋆
                  CaPolySlot (cur + BitVec.ofNat 64 (24 * i)) ⋆ _) mNeg)
              obtain ⟨arB, harB, hBa, hmB⟩ := caPolySetRoots_retire_init_fail (m := mNeg)
                (remC := 24 * (n.toNat - (i + 1))) (remN := 24 * (n.toNat - (i + 1)))
                (R := CaFullArrayAt stN rootsPtr roots ⋆ R) harA (by omega) (by omega)
                (by framecalc using hmA)
              exact (hQ 0#64 stN arB csN [] mNeg (Or.inl rfl)
                (CaStep.trans hStep1 (CaStep.trans (CaStep.of_arena hStep1.1 harF hExtF)
                  (CaStep.trans hStepN (CaStep.of_arena hStepN.1 harB
                    (ArenaState.Extends.trans hAa hBa)))))).2 rfl (by framecalc using hmB)
            · exact absurd rfl hbadN
        · subst h0; fbranch _hok hbad
          · wp_unfold
            obtain ⟨arA, harA, hAa, hmA⟩ := caCtxFullAt_retire_polyFull harF
              (by framecalc using hmF : (CaCtxFullAt L ctx sti arF csi ⋆
                CaPolyFullAt sti (cur + BitVec.ofNat 64 (24 * i)) [] ⋆ _) mF)
            obtain ⟨arB, harB, hBa, hmB⟩ := caPolySetRoots_retire_init_fail (m := mF)
              (remC := 24 * (n.toNat - (i + 1))) (remN := 24 * (n.toNat - (i + 1)))
              (R := CaFullArrayAt sti rootsPtr roots ⋆ R) harA (by omega) (by omega)
              (by framecalc using hmA)
            exact (hQ 0#64 sti arB csi [] mF (Or.inl rfl)
              (CaStep.trans hStep1 (CaStep.of_arena hStep1.1 harB
                (ArenaState.Extends.trans hExtF (ArenaState.Extends.trans hAa hBa))))).2 rfl
              (by framecalc using hmB)
          · exact absurd rfl hbad
      · -- Loop 1 done (`i = n.toNat`): enter Loop 2 (balanced product tree)
        have hiEq : i = n.toNat := by rw [hiNat] at hiGe; omega
        subst hiEq; dsimp only [Mem1] at hml1
        simp only [Nat.sub_self, Nat.mul_zero, region_zero] at hml1
        have hTreeInit : (∀ r ∈ roots, ∃ v, caDen cs.toRef r = some v) →
            ∀ z, (curPs.take n.toNat).foldl
              (fun a p => CComplex.cMul a (evalCaPolyD csi.toRef p z)) (1, 0) = target z := by
          intro hDR z
          rw [List.take_of_length_le (by omega)]
          suffices hgen : ∀ (k : Nat) (hk : k ≤ n.toNat),
              (curPs.take k).foldl (fun a p => CComplex.cMul a (evalCaPolyD csi.toRef p z)) (1, 0) =
              (roots.take k).foldl (fun acc r =>
                CComplex.cMul acc (CComplex.cSub z ((caDen cs.toRef r).getD (0, 0)))) (1, 0) by
            have := hgen n.toNat (Nat.le_refl _)
            rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at this
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ihk =>
            intro hk
            rw [List.take_succ_eq_append_getElem (by omega : k < curPs.length),
              List.take_succ_eq_append_getElem (by omega : k < roots.length),
              List.foldl_append, List.foldl_append]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [ihk (by omega), (hDen1 hDR).2 k (by omega) (by omega) z]
        exact caPolySetRoots_tree_wp (ml1 := ml1) Γ hPSet hPMul hnPos hnBound hcurLen hStep1
          hwfR hwf1 (fun hDR => ⟨(hDen1 hDR).1, hTreeInit hDR⟩) (by framecalc using hml1) hQ

#assert_std3 ca_poly_mul_wp
#assert_std3 ca_poly_set_roots_wp

end

end LeanQbe.T.Examples.Flint.Proofs
