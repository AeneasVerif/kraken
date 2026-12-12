/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaMat
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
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
# FrameCalc WP Soundness Proof for `ca_mat_dft` (`Flint/Proofs/CaMatDft.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_mat_dft` (Fn 99) of `Flint/Src/CaMat.lean`.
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
open LeanQbe.T.Examples.Flint.Src.CaMat
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

private theorem list_ofFn_succ_append_dft {α : Type _} {n : Nat} (f : Nat → α) :
    List.ofFn (fun idx : Fin (n + 1) => f idx.1) =
      List.ofFn (fun idx : Fin n => f idx.1) ++ [f n] := by
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  rw [List.getElem_ofFn]
  by_cases hkn : k < n
  · rw [List.getElem_append_left (by simp; exact hkn), List.getElem_ofFn]
  · have hke : k = n := by simp at hk1; omega
    subst hke; rw [List.getElem_append_right (by simp)]; simp

private theorem caMatDft_retire_fail {L : CaCtxLayout} {ctx matPtr ePtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {N : Nat}
    {P R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf) (hN : N < 2 ^ 16)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ P ⋆ cell64 matPtr ePtr ⋆
      cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆ cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆
      CaFullSlotsAt ePtr (N * N) ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctx st ar' cs ⋆ CaMatFullSlot matPtr N N ⋆ R) m := by
  obtain ⟨ar1, har1, hExt1, hm1⟩ := caCtxFullAt_retire_any (m := m) (P := P) har
    (by framecalc using hm)
  obtain ⟨mM, mO, hu, hd, hM, hO⟩ := sep_iff.mp
    (by framecalc using hm1 :
      ((cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
        cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆ CaFullSlotsAt ePtr (N * N)) ⋆
       (CaCtxFullAt L ctx st ar1 cs ⋆ R)) m)
  have hSl : CaMatFullSlot matPtr N N mM := ⟨ePtr, hN, hN, hM⟩
  have hTot := sep_iff.mpr ⟨mM, mO, hu, hd, hSl, hO⟩
  exact ⟨ar1, har1, hExt1, by framecalc using hTot⟩

/-- Tail of `ca_mat_dft`: fill `mat[i * N + j] = pows[idx]` after `pows[0..N)` are ready. -/
private theorem caMatDft_fill_mat (Γ : Env) (hSet : Γ.Has "ca_set" caSetFullSpec)
    {L : CaCtxLayout} {ctx matPtr ePtr pows zeta qz nBv dir : BitVec 64}
    {st stD : PoolState} {ar arD : ArenaState} {cs csD : CaCtxState}
    {PR : FmpzPoly} {zeE : CaElemRef} {psD : List CaElemRef} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {mD : Mem 64}
    (hNPos : 1 ≤ nBv.toNat) (hr : nBv.toNat < 2 ^ 16) (hnNz : nBv ≠ 0#64)
    (hpsDLen : psD.length = nBv.toNat) (hPSD : CaPolyStep st stD ar arD)
    (hcsD : cs.Extends csD) (hLND : cs.LogNonzero → csD.LogNonzero)
    (hwfD : ∀ e ∈ psD, CaElemWf csD e)
    (hDenD : ∀ idx (hidx : idx < psD.length),
      let N := nBv.toNat
      let ζ := caComplexExp (0, CReal.ofRat (2 / (N : Rat)) * cPi)
      caDen csD.toRef (psD[idx]'hidx) = some (if 0 < dir.toInt then
        caComplexDiv (caComplexPow ζ idx) (CReal.ofRat (N : Rat), 0)
      else caComplexPow ζ idx))
    (hmD : (CaCtxFullAt L ctx stD arD csD ⋆ CaFullArrayAt stD pows psD ⋆
      CaFullAt stD zeta zeE ⋆
      QqbarQSepAt stD qz PR (caComplexExp (0, CReal.ofRat (2 / (nBv.toNat : Rat)) * cPi)) ⋆
      cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 nBv.toNat) ⋆
      cell64 (matPtr + 16#64) (BitVec.ofNat 64 nBv.toNat) ⋆
      CaFullSlotsAt ePtr (nBv.toNat * nBv.toNat) ⋆ R) mD)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (es : List CaElemRef) (m' : Mem 64),
      let N := nBv.toNat
      let ζ := caComplexExp (0, CReal.ofRat (2 / (N : Rat)) * cPi)
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → cs.Extends cs' →
      (cs.LogNonzero → cs'.LogNonzero) →
      (rc = 1#64 → 1 ≤ N → N = N → N = N → es.length = N * N →
        (∀ e ∈ es, CaElemWf cs' e) →
        (∀ i j, i < N → j < N →
          let rem := (i * j) % N
          let want : CComplex :=
            if 0 < dir.toInt then caComplexDiv (caComplexPow ζ rem) (CReal.ofRat (N : Rat), 0)
            else caComplexPow ζ (if rem = 0 then 0 else N - rem)
          caDen cs'.toRef (es.getD (i * N + j) (.rat 0)) = some want) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaMatFullAt st' matPtr N N es ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaMatFullSlot matPtr N N ⋆ R) m' →
          Q (0#64, ()) m')) :
    wp Γ Q X (.group (sig := [[i64]]) (fun Ji => Blocks.cons (fun pi =>
      .let_ { code := .cmp .ult i64 .bool rfl, args := (Arg.var pi.1, Arg.var nBv, ()) } fun ci =>
      .jnz (Arg.var ci.1)
        (.group (sig := [[i64]]) (fun Jj => Blocks.cons (fun pj =>
          .let_
            { code := .cmp .ult i64 .bool rfl, args := (Arg.var pj.1, Arg.var nBv, ()) } fun cj =>
          .jnz (Arg.var cj.1)
            (.let_ { code := .mul i64, args := (Arg.var pi.1, Arg.var pj.1, ()) } fun prod =>
             .let_ { code := .urem 64, args := (Arg.var prod.1, Arg.var nBv, ()) } fun prem =>
             .group (sig := [[i64]]) (fun _Jidx => Blocks.cons (fun pidx =>
               .load i64 (Arg.var matPtr) fun ld =>
               .let_ { code := .mul i64, args := (Arg.var pi.1, Arg.var nBv, ()) } fun p1 =>
               .let_ { code := .add i64, args := (Arg.var p1.1, Arg.var pj.1, ()) } fun p2 =>
               .let_ { code := .mul i64, args := (Arg.var p2.1, Arg.imm 144, ()) } fun p3 =>
               .let_ { code := .add i64, args := (Arg.var ld, Arg.var p3.1, ()) } fun p4 =>
               .let_ { code := .mul i64, args := (Arg.var pidx.1, Arg.imm 144, ()) } fun p5 =>
               .let_ { code := .add i64, args := (Arg.var pows, Arg.var p5.1, ()) } fun p6 =>
               .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set"
                 (Arg.var ctx, Arg.var p4.1, Arg.var p6.1, ()) fun rS =>
               .let_
                 { code := .cmp .eq i64 .bool rfl, args := (Arg.var rS.1, Arg.imm 0, ()) } fun cS =>
               .jnz (Arg.var cS.1) (.ret (Arg.imm 0, ()))
                 (.let_ { code := .add i64, args := (Arg.var pj.1, Arg.imm 1, ()) } fun pj1 =>
                  .jump Jj.1 (Arg.var pj1.1, ()))) Blocks.nil) fun Jidx =>
             .let_ { code := .sext 32 64, args := (Arg.imm 0, ()) } fun z0 =>
             .let_
               { code := .cmp .sgt i64 .bool rfl, args := (Arg.var dir, Arg.var z0.1, ()) }
                 fun cd =>
             .jnz (Arg.var cd.1) (.jump Jidx.1 (Arg.var prem.1, ()))
               (.group (sig := [[i64]]) (fun _Jrem => Blocks.cons (fun pr =>
                  .jump Jidx.1 (Arg.var pr.1, ())) Blocks.nil) fun Jrem =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var prem.1, Arg.imm 0, ()) }
                    fun cr0 =>
                .jnz (Arg.var cr0.1) (.jump Jrem.1 (Arg.imm 0, ()))
                  (.let_ { code := .sub i64, args := (Arg.var nBv, Arg.var prem.1, ()) } fun psub =>
                   .jump Jrem.1 (Arg.var psub.1, ()))))
            (.let_ { code := .add i64, args := (Arg.var pi.1, Arg.imm 1, ()) } fun pi1 =>
             .jump Ji.1 (Arg.var pi1.1, ()))) Blocks.nil) fun Jj => .jump Jj.1 (Arg.imm 0, ()))
        (.ret (Arg.imm 1, ()))) Blocks.nil) fun Ji => .jump Ji.1 (Arg.imm 0, ())) mD := by
  let N := nBv.toNat
  let ζ := caComplexExp (0, CReal.ofRat (2 / (N : Rat)) * cPi)
  have hNPosN : 1 ≤ N := hNPos
  have hNltN : N < 2 ^ 16 := hr
  have hNBv : BitVec.ofNat 64 N = nBv :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nBv.isLt])
  let fOut : Nat → CaElemRef := fun pos =>
    let rem := ((pos / N) * (pos % N)) % N
    let idx := if 0 < dir.toInt then rem else if rem = 0 then 0 else N - rem
    psD.getD idx (.rat 0)
  let prefM : Nat → List CaElemRef := fun cnt => List.ofFn fun idx : Fin cnt => fOut idx.1
  let InvI : Nat × ArenaState → Prop := fun ⟨i, ari⟩ => i ≤ N ∧ ari.Wf ∧ arD.Extends ari
  let MemI : Nat × ArenaState → Mem 64 → Prop := fun ⟨i, ari⟩ =>
    CaCtxFullAt L ctx stD ari csD ⋆ CaFullArrayAt stD pows psD ⋆
    CaFullAt stD zeta zeE ⋆ QqbarQSepAt stD qz PR ζ ⋆
    cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
    cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆
    CaFullArrayAt stD ePtr (prefM (i * N)) ⋆
    CaFullSlotsAt (ePtr + BitVec.ofNat 64 (144 * (i * N))) (N * N - i * N) ⋆ R
  refine wp_while_record (α := Nat × ArenaState)
    (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => N - s.1) InvI MemI emp
    (fun Ji hJi => by
      wp_unfold
      refine hJi (0, arD) mD ⟨Nat.zero_le _, hPSD.2.2.1, ArenaState.Extends.refl arD⟩ ?_
      dsimp only [MemI, prefM]; rw [Nat.zero_mul]
      simp only [List.ofFn_zero, CaFullArrayAt, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
      framecalc using hmD)
    (fun Ji ⟨i, ari⟩ mlI ⟨hiLe, hari, hExtI⟩ hmlI ihI => ?_)
  have hiNat : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
  · have hiLtN : i < N := by rw [hiNat] at hiLt; exact hiLt
    let InvJ : Nat × ArenaState → Prop := fun ⟨j, arj⟩ => j ≤ N ∧ arj.Wf ∧ arD.Extends arj
    let MemJ : Nat × ArenaState → Mem 64 → Prop := fun ⟨j, arj⟩ =>
      CaCtxFullAt L ctx stD arj csD ⋆ CaFullArrayAt stD pows psD ⋆
      CaFullAt stD zeta zeE ⋆ QqbarQSepAt stD qz PR ζ ⋆
      cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
      cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆
      CaFullArrayAt stD ePtr (prefM (i * N + j)) ⋆
      CaFullSlotsAt (ePtr + BitVec.ofNat 64 (144 * (i * N + j))) (N * N - (i * N + j)) ⋆ R
    refine wp_while_record (α := Nat × ArenaState)
      (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => N - s.1) InvJ MemJ emp
      (fun Jj hJj => by
        wp_unfold
        exact hJj (0, ari) mlI ⟨Nat.zero_le _, hari, hExtI⟩
          (by dsimp only [MemJ]; dsimp only [MemI] at hmlI; simp only [Nat.add_zero]
              framecalc using hmlI))
      (fun Jj ⟨j, arj⟩ mlJ ⟨hjLe, harj, hExtJ⟩ hmlJ ihJ => ?_)
    have hjNat : (BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [Blocks.get]; wp_unfold; fbranch hjLt hjGe
    · have hjLtN : j < N := by rw [hjNat] at hjLt; exact hjLt
      have hposLt : i * N + j < N * N := by
        calc i * N + j < i * N + N := by omega
          _ = (i + 1) * N := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ N * N := Nat.mul_le_mul_right N (by omega)
      have hremBv : BitVec.ofNat 64 i * BitVec.ofNat 64 j % nBv =
          BitVec.ofNat 64 ((i * j) % N) := by
        rw [caTail_bv64_mul_nat (by omega) (by omega), ← hNBv]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_umod, BitVec.toNat_ofNat]
        have hijLt := caTail_nat_mul_lt_pow32 (by omega : i < 2 ^ 16) (by omega : j < 2 ^ 16)
        have hmodLt := Nat.mod_lt (i * j) hNPosN
        rw [Nat.mod_eq_of_lt (by omega : i * j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : N < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (i * j) % N < 2 ^ 64)]
      let rem := (i * j) % N
      have hremLt : rem < N := Nat.mod_lt _ hNPosN
      let idxWant := if 0 < dir.toInt then rem else if rem = 0 then 0 else N - rem
      have hidxWantLt : idxWant < N := by
        dsimp only [idxWant]; split
        · exact hremLt
        · split <;> omega
      rw [wp_let_urem_eq]; refine ⟨hnNz, ?_⟩
      dsimp only [Arg.val]; rw [hremBv]
      refine wp_join_state1 (α := Unit) (proj := fun _ => BitVec.ofNat 64 idxWant)
        (fun _ m' => m' = mlJ)
        (fun _ _ m' hm' => by
          subst m'; simp only [Blocks.get]; wp_unfold
          dsimp only [MemJ] at hmlJ
          refine ⟨ePtr, loadVal_cell64 (by framecalc using hmlJ), ?_⟩
          rw [← hNBv, caTail_bv64_mul_add_nat (by omega) hr (by omega),
            show BitVec.ofNat 64 (i * N + j) * 144 =
              BitVec.ofNat 64 (144 * (i * N + j)) from bv64_mul_144_eq _,
            show BitVec.ofNat 64 idxWant * 144 =
              BitVec.ofNat 64 (144 * idxWant) from bv64_mul_144_eq _]
          rw [show N * N - (i * N + j) = 1 + (N * N - (i * N + j + 1)) by omega,
            caFullSlotsAt_add_eq (a := 1), show 144 * 1 = 144 by decide, bv64_mul_144_succ] at hmlJ
          simp only [CaFullSlotsAt] at hmlJ
          have hUp : (CaCtxFullAt L ctx stD arj csD ⋆
              CaUnaryPre L stD csD (ePtr + BitVec.ofNat 64 (144 * (i * N + j)))
                (pows + BitVec.ofNat 64 (144 * idxWant)) (psD[idxWant]'(by omega))
                (CaFullArrayAt stD pows psD ⋆ CaFullAt stD zeta zeE ⋆
                 QqbarQSepAt stD qz PR ζ ⋆ cell64 matPtr ePtr ⋆
                 cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
                 cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆
                 CaFullArrayAt stD ePtr (prefM (i * N + j)) ⋆
                 CaFullSlotsAt (ePtr + BitVec.ofNat 64 (144 * (i * N + j + 1)))
                   (N * N - (i * N + j + 1)) ⋆ R)) mlJ := by
            obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
              (by framecalc using hmlJ : (CaCtxFullAt L ctx stD arj csD ⋆
                (CaFullSlot (ePtr + BitVec.ofNat 64 (144 * (i * N + j))) ⋆ _)) mlJ)
            exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
              caFullSlot_caReads_to_unaryPre (L := L) (st := stD) (cs := csD)
                (by dsimp only [prefM, fOut, N, ζ]; framecalc using hB)
                (fun mR hR => caFullArrayAt_getElem_reads (by omega)
                  (R := CaFullAt stD zeta zeE ⋆ QqbarQSepAt stD qz PR ζ ⋆
                    cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
                    cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆
                    CaFullArrayAt stD ePtr (prefM (i * N + j)) ⋆
                    CaFullSlotsAt (ePtr + BitVec.ofNat 64 (144 * (i * N + j + 1)))
                      (N * N - (i * N + j + 1)) ⋆ R)
                  (by framecalc using hR))⟩
          refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stD, arj, csD, psD[idxWant]'(by omega), _, hPSD.1, harj,
            hwfD _ (List.getElem_mem (l := psD) (n := idxWant) (by omega)), hUp,
            fun rcS arS mS hrcS harS hExtS => ?_⟩
          dsimp only; refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
          · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
            wp_unfold; rw [bv64_ofNat_add_one (by omega)]
            have hdiv : (i * N + j) / N = i := by
              rw [Nat.mul_comm, Nat.mul_add_div hNPosN, Nat.div_eq_of_lt hjLtN, Nat.add_zero]
            have hmod : (i * N + j) % N = j := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjLtN]
            have hf : fOut (i * N + j) = psD[idxWant]'(by omega) := by
              dsimp only [fOut]; rw [hdiv, hmod]
              have hlt : (if 0 < dir.toInt then i * j % N
                  else if i * j % N = 0 then 0 else N - i * j % N) < psD.length := by
                rw [hpsDLen]; exact hidxWantLt
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            refine ihJ (j + 1, arS) mS (by omega)
              ⟨by omega, harS, ArenaState.Extends.trans hExtJ hExtS⟩ ?_
            dsimp only [MemJ]
            rw [show i * N + (j + 1) = (i * N + j) + 1 by omega,
              show prefM (i * N + j + 1) = prefM (i * N + j) ++ [psD[idxWant]'(by omega)] by
                rw [← hf]; exact list_ofFn_succ_append_dft fOut,
              caFullArrayAt_append_eq,
              show (prefM (i * N + j)).length = i * N + j by simp [prefM]]
            simp only [CaFullArrayAt]; dsimp only [prefM, fOut] at hmS ⊢
            framecalc using hmS
          · subst h0S; fbranch _hokS hbadS
            · wp_unfold
              have hS := sep_mono (P' := CaFullSlotsAt ePtr (prefM (i * N + j)).length)
                (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
                (by dsimp only [prefM, fOut] at hmS ⊢; framecalc using hmS :
                  (CaFullArrayAt stD ePtr (prefM (i * N + j)) ⋆ _) mS)
              rw [show (prefM (i * N + j)).length = i * N + j by simp [prefM]] at hS
              have hSlAll : (CaCtxFullAt L ctx stD arS csD ⋆
                  (CaFullArrayAt stD pows psD ⋆ CaFullAt stD zeta zeE ⋆
                   QqbarQSepAt stD qz PR ζ) ⋆
                  cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
                  cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆
                  CaFullSlotsAt ePtr (N * N) ⋆ R) mS := by
                rw [show N * N = (i * N + j) + (1 + (N * N - (i * N + j + 1))) by omega,
                  caFullSlotsAt_add_eq (a := i * N + j), caFullSlotsAt_add_eq (a := 1),
                  show 144 * 1 = 144 by decide, bv64_mul_144_succ]
                simp only [CaFullSlotsAt]; framecalc using hS
              obtain ⟨arF, harF, hExtF, hmF⟩ := caMatDft_retire_fail (m := mS) harS hr hSlAll
              exact (hQ 0#64 stD arF csD [] mS (Or.inl rfl)
                ⟨hPSD.1, hPSD.2.1, harF, ArenaState.Extends.trans hPSD.2.2.2
                  (ArenaState.Extends.trans hExtJ (ArenaState.Extends.trans hExtS hExtF))⟩
                hcsD hLND).2 rfl hmF
            · exact absurd rfl hbadS)
        (fun Jidx hJidx => ?_)
      wp_unfold; fbranch hdirPos hdirLe
      · have hgt : 0 < dir.toInt := by simpa using hdirPos
        have heq : idxWant = i * j % N := by
          dsimp only [idxWant, rem]; rw [ite_eq_left_iff.mpr (fun h => absurd hgt h)]
        rw [← heq]; exact hJidx () mlJ rfl
      · have hle : ¬ 0 < dir.toInt := by simpa using hdirLe
        refine wp_join_state1 (α := Unit) (proj := fun _ => BitVec.ofNat 64 idxWant)
          (fun _ m' => m' = mlJ)
          (fun _ _ m' hm' => by subst m'; simp only [Blocks.get]; wp_unfold; exact hJidx () mlJ rfl)
          (fun Jrem hJrem => ?_)
        wp_unfold; fbranch hrem0 hremNz
        · have hr0 : rem = 0 := by
            have := congrArg BitVec.toNat hrem0
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          have heq : idxWant = 0 := by
            dsimp only [idxWant]; rw [ite_eq_right_iff.mpr (fun h => absurd h hle), hr0]
            simp only [↓reduceIte]
          rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ← heq]; exact hJrem () mlJ rfl
        · have hrNz : rem ≠ 0 := fun h => hremNz (by dsimp only [rem] at h; rw [h]; rfl)
          have heq : idxWant = N - rem := by
            dsimp only [idxWant]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hle),
              ite_eq_right_iff.mpr (fun h => absurd h hrNz)]
          have hsub : nBv - BitVec.ofNat 64 (i * j % N) = BitVec.ofNat 64 (N - rem) := by
            rw [← hNBv]; apply BitVec.eq_of_toNat_eq
            have hremN : i * j % N < N := hremLt
            rw [BitVec.toNat_sub_of_le (by
              rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : N < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : i * j % N < 2 ^ 64)]; omega)]
            simp only [BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : N < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : i * j % N < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : N - rem < 2 ^ 64)]
          rw [hsub, ← heq]; exact hJrem () mlJ rfl
    · have hjEq : j = N := by rw [hjNat] at hjGe; omega
      subst j; rw [bv64_ofNat_add_one (by omega)]
      refine ihI (i + 1, arj) mlJ (by omega) ⟨by omega, harj, hExtJ⟩ ?_
      dsimp only [MemI]; dsimp only [MemJ] at hmlJ
      rw [show (i + 1) * N = i * N + N by rw [Nat.add_mul, Nat.one_mul]]; framecalc using hmlJ
  · have hiEq : i = N := by rw [hiNat] at hiGe; omega
    subst i; dsimp only [MemI] at hmlI
    simp only [Nat.sub_self, CaFullSlotsAt] at hmlI
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mlI)
      (P := CaFullArrayAt stD pows psD ⋆ CaFullAt stD zeta zeE ⋆
        QqbarQSepAt stD qz PR ζ) hari (by framecalc using hmlI)
    have hMatF : (CaCtxFullAt L ctx stD arF csD ⋆
        CaMatFullAt stD matPtr N N (prefM (N * N)) ⋆ R) mlI := by
      have hR : (CaMatRaw stD matPtr ePtr N N (prefM (N * N)) ⋆
          (CaCtxFullAt L ctx stD arF csD ⋆ R)) mlI := by
        unfold CaMatRaw; framecalc using hmF
      have hF := caMatRaw_to_full (m := mlI)
        (by simp only [prefM, List.length_ofFn]; rfl) hr hr hR
      framecalc using hF
    refine (hQ 1#64 stD arF csD (prefM (N * N)) mlI (Or.inr rfl)
      ⟨hPSD.1, hPSD.2.1, harF, ArenaState.Extends.trans hPSD.2.2.2
        (ArenaState.Extends.trans hExtI hExtF)⟩ hcsD hLND).1
      rfl hNPosN rfl rfl (by simp only [prefM, List.length_ofFn]; rfl)
      (fun e he => ?_) (fun i j hi hj => ?_) hMatF
    · rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, rfl⟩
      simp only [prefM, List.getElem_ofFn]; dsimp only [fOut]
      have hidxLt : (if 0 < dir.toInt then idx / N * (idx % N) % N
          else if idx / N * (idx % N) % N = 0 then 0
          else N - idx / N * (idx % N) % N) < psD.length := by
        have := Nat.mod_lt (idx / N * (idx % N)) hNPosN
        split
        · omega
        · split <;> omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt, Option.getD_some]
      exact hwfD _ (List.getElem_mem hidxLt)
    · have hposLt : i * N + j < N * N := by
        calc i * N + j < i * N + N := by omega
          _ = (i + 1) * N := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ N * N := Nat.mul_le_mul_right N (by omega)
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp only [prefM, List.length_ofFn]; exact hposLt),
        Option.getD_some]
      simp only [prefM, List.getElem_ofFn]; dsimp only [fOut]
      have hdiv : (i * N + j) / N = i := by
        rw [Nat.mul_comm, Nat.mul_add_div hNPosN, Nat.div_eq_of_lt hj, Nat.add_zero]
      have hmod : (i * N + j) % N = j := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rw [hdiv, hmod]
      have hremLt : i * j % N < N := Nat.mod_lt (i * j) hNPosN
      by_cases hdp : 0 < dir.toInt
      · rw [ite_eq_left_iff.mpr (fun h => absurd hdp h),
          ite_eq_left_iff.mpr (fun h => absurd hdp h),
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i * j % N < psD.length),
          Option.getD_some, hDenD _ (by omega)]
        rw [ite_eq_left_iff.mpr (fun h => absurd hdp h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hdp),
          ite_eq_right_iff.mpr (fun h => absurd h hdp)]
        have hidxLt : (if i * j % N = 0 then 0 else N - i * j % N) < psD.length := by
          split <;> omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt,
          Option.getD_some, hDenD _ hidxLt]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hdp)]

private theorem caMatDft_unary_pre {L : CaCtxLayout} {ctx p : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs p p e F) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p e ⋆ F)) m)
  obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp hB
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx, by
    unfold CaUnaryPre; simp only [↓reduceIte]
    exact sep_iff.mpr ⟨m1, m2, hu1, hd1, h1, ⟨fun h => absurd rfl h, by framecalc using h2⟩⟩⟩

private theorem caMatDft_div_step_repack {pows zeta qz : BitVec 64} {kd : Nat}
    {stD stV : PoolState} {psD : List CaElemRef} {xr zeE : CaElemRef} {PR : FmpzPoly}
    {ζ : CComplex} {F : Mem 64 → Prop} {m : Mem 64}
    (hExt : stD.Extends stV) (hkd : kd < psD.length)
    (hm : (CaFullAt stV (pows + BitVec.ofNat 64 (144 * kd)) xr ⋆
      CaFullArrayAt stD pows (psD.take kd) ⋆
      CaFullArrayAt stD (pows + BitVec.ofNat 64 (144 * (kd + 1))) (psD.drop (kd + 1)) ⋆
      CaFullAt stD zeta zeE ⋆ QqbarQSepAt stD qz PR ζ ⋆ F) m) :
    (CaFullArrayAt stV pows (psD.set kd xr) ⋆
      CaFullAt stV zeta zeE ⋆ QqbarQSepAt stV qz PR ζ ⋆ F) m := by
  have h1 := sep_mono (P' := CaFullArrayAt stV pows (psD.take kd))
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using hm : (CaFullArrayAt stD pows (psD.take kd) ⋆ _) m)
  have h2 := sep_mono (P' := CaFullArrayAt stV
      (pows + BitVec.ofNat 64 (144 * (kd + 1))) (psD.drop (kd + 1)))
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using h1 : (CaFullArrayAt stD
      (pows + BitVec.ofNat 64 (144 * (kd + 1))) (psD.drop (kd + 1)) ⋆ _) m)
  have h3 := sep_mono (P' := CaFullAt stV zeta zeE) (fun _ h => CaFullAt.mono hExt h)
    (by framecalc using h2 : (CaFullAt stD zeta zeE ⋆ _) m)
  have h4 := sep_mono (P' := QqbarQSepAt stV qz PR ζ)
    (fun _ h => LeanQbe.T.Examples.Flint.Proofs.CaDeps.QqbarQSepAt.mono hExt h)
    (by framecalc using h3 : (QqbarQSepAt stD qz PR ζ ⋆ _) m)
  obtain ⟨mA, mO, hu, hd, hA, hO⟩ := sep_iff.mp
    (by framecalc using h4 : ((CaFullArrayAt stV pows (psD.take kd) ⋆
      CaFullAt stV (pows + BitVec.ofNat 64 (144 * kd)) xr ⋆
      CaFullArrayAt stV (pows + BitVec.ofNat 64 (144 * (kd + 1))) (psD.drop (kd + 1))) ⋆ _) m)
  have hTot := sep_iff.mpr ⟨mA, mO, hu, hd, caFullArrayAt_set hkd xr hA, hO⟩
  framecalc using hTot

theorem ca_mat_dft_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hQInit : Γ.Has "qqbar_init" qqbarInitHdrSpec)
    (hQRoot : Γ.Has "qqbar_root_of_unity" qqbarRootOfUnityCtxSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hOne : Γ.Has "ca_one" caOneFullSpec)
    (hSet : Γ.Has "ca_set" caSetFullSpec)
    (hSetQ : Γ.Has "ca_set_qqbar" caSetQqbarFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec) :
    ∀ xs m Q X, caMatDftFullSpec xs m Q X → Func.wp Γ ca_mat_dft.body xs m Q X := by
  rintro ⟨ctx, matPtr, nBv, dir, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, r, c, R, hst, har, hm, hQ⟩
  obtain ⟨ePtr, hr, hc, hmRaw⟩ := caMatFullSlot_to_raw
    (by framecalc using hm : (CaMatFullSlot matPtr r c ⋆ (CaCtxFullAt L ctx st ar cs ⋆ R)) m)
  have hFail0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (m' : Mem 64),
      CaPolyStep st st' ar ar' → cs.Extends cs' → (cs.LogNonzero → cs'.LogNonzero) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaMatFullSlot matPtr r c ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' m' hPS hExt hLN hm' =>
      (hQ 0#64 st' ar' cs' [] m' (Or.inl rfl) hPS hExt hLN).2 rfl hm'
  dsimp only [Func.wp, ca_mat_dft, ca_mat_dft_body]
  wp_unfold; fbranch hn0 hnNz
  · exact hFail0 st ar cs m ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩
      (CaCtxState.Extends.refl cs) id hm
  · refine ⟨BitVec.ofNat 64 r, loadVal_cell64 (by framecalc using hmRaw), ?_⟩
    fbranch hrNe hrEq
    · exact hFail0 st ar cs m ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩
        (CaCtxState.Extends.refl cs) id hm
    · refine ⟨BitVec.ofNat 64 c, loadVal_cell64 (by framecalc using hmRaw), ?_⟩
      fbranch hcNe hcEq
      · exact hFail0 st ar cs m ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩
          (CaCtxState.Extends.refl cs) id hm
      · have hNPos : 1 ≤ nBv.toNat := by
          cases h : nBv.toNat with
          | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hnNz
          | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hrN : r = nBv.toNat := by
          have := congrArg BitVec.toNat hrEq
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        have hcN : c = nBv.toNat := by
          have := congrArg BitVec.toNat hcEq
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        subst hrN; subst hcN
        let N := nBv.toNat
        have hNBv : BitVec.ofNat 64 N = nBv :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nBv.isLt])
        have hNmul144 : nBv * 144 = BitVec.ofNat 64 (144 * N) := by
          conv => lhs; rw [← hNBv]
          exact bv64_mul_144_eq N
        have halPows : ((if (BitVec.ofNat 64 (144 * N)).toNat = 0 then 8
            else (BitVec.ofNat 64 (144 * N)).toNat) + 7) / 8 * 8 = 144 * N := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
        have hmCtx0 : (CaCtxFullAt L ctx st ar cs ⋆
            (cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
             cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆ CaFullSlotsAt ePtr (N * N) ⋆ R)) m := by
          framecalc using hmRaw
        refine ⟨L.polyPtr, caCtxFullAt_load_poly hmCtx0,
          L.arenaPtr, caCtxFullAt_load_arena hmCtx0, ?_⟩
        refine wp_ca_arena_alloc_opt (al := 104) hAlloc har rfl 104#64 rfl (by decide) hmCtx0
          (fun qz ar1 m1 har1 hExt1 hm1 => ?_)
        refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
          (by framecalc using hm1) (fun zeta ar2 m2 har2 hExt2 hm2 => ?_)
        wp_unfold; rw [hNmul144]
        refine wp_ca_arena_alloc_opt (al := 144 * N) hAlloc har2 rfl
          (BitVec.ofNat 64 (144 * N)) rfl halPows
          (by framecalc using hm2) (fun pows ar3 m3 har3 hExt3 hm3 => ?_)
        have hExt03 := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)
        have hFailAlloc : Q (0#64, ()) m3 := by
          obtain ⟨arF, harF, hExtF, hmF⟩ := caMatDft_retire_fail (m := m3)
            (P := (if qz = 0#64 then emp else region qz 104) ⋆
                  (if zeta = 0#64 then emp else region zeta 144) ⋆
                  (if pows = 0#64 then emp else region pows (144 * N)))
            har3 hr (by framecalc using hm3)
          exact hFail0 st arF cs m3
            ⟨hst, PoolState.Extends.refl st, harF, ArenaState.Extends.trans hExt03 hExtF⟩
            (CaCtxState.Extends.refl cs) id hmF
        fbranch hqz0 hqzNz; · exact hFailAlloc
        fbranch hze0 hzeNz; · exact hFailAlloc
        fbranch hp0 hpNz; · exact hFailAlloc
        simp only [show qz ≠ 0#64 from hqzNz, show zeta ≠ 0#64 from hzeNz,
          show pows ≠ 0#64 from hpNz, ↓reduceIte] at hm3
        have hQzHdr := sep_mono (P' := QqbarHdrSlot qz) (fun _ h => region104_to_qqbarHdrSlot h)
          (by framecalc using hm3 : (region qz 104 ⋆ _) m3)
        refine wp_call_spec hQInit ?_; dsimp only [vals, Arg.val]
        refine ⟨_, by framecalc using hQzHdr, fun m4 hm4 => ?_⟩
        dsimp only; wp_unfold
        refine ⟨L.qctxPtr, caCtxFullAt_load_qctx (by framecalc using hm4), ?_⟩
        obtain ⟨Fq, hSpQ, hMonoQ, hReQ⟩ := caCtxFullAt_split_qctx
          (by framecalc using hm4 : (CaCtxFullAt L ctx st ar3 cs ⋆ _) m4)
        refine wp_call_spec hQRoot ?_; dsimp only [vals, Arg.val]
        refine ⟨L.polyPtr, L.arbPtr, L.poolPtr, L.arenaPtr, L.scrPtr, L.scrCap, st, ar3, _,
          hst, har3, hNPos, by framecalc using hSpQ, fun rcR stR arR PR m5 hrcR hPSR => ?_⟩
        dsimp only
        have hPack5 : ∀ (PQ : Mem 64 → Prop),
            (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
              stR arR ⋆ PQ ⋆ Fq st ⋆
              (region zeta 144 ⋆ region pows (144 * N) ⋆ cell64 matPtr ePtr ⋆
               cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
               cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆ CaFullSlotsAt ePtr (N * N) ⋆ R)) m5 →
            (CaCtxFullAt L ctx stR arR cs ⋆ PQ ⋆ region zeta 144 ⋆ region pows (144 * N) ⋆
             cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
             cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆ CaFullSlotsAt ePtr (N * N) ⋆ R) m5 :=
          fun PQ h => by
            have h1 := sep_mono (P' := Fq stR) (fun _ hx => hMonoQ st stR _ hPSR.2.1 hx)
              (by framecalc using h : (Fq st ⋆ _) m5)
            have h2 := hReQ stR arR _ m5 (by framecalc using h1); framecalc using h2
        refine ⟨fun h1R hm5 => ?_, fun h0R hm5 => ?_⟩
        · subst h1R; fbranch hbad _hok; · exact absurd hbad (by decide)
          have hm5' := hPack5 _ (by framecalc using hm5)
          have hZeSl := sep_mono (P' := CaFullSlot zeta) (fun _ h => caHdrSlot_to_caFullSlot h)
            (by framecalc using hm5' : (region zeta 144 ⋆ _) m5)
          have hZetaEq : caComplexExp
              (0, CReal.ofRat
                (2 * ((BitVec.signExtend 64 (1 : BitVec 32)).toInt : Rat) / (nBv.toNat : Rat)) *
                  cPi) =
              caComplexExp (0, CReal.ofRat (2 / (N : Rat)) * cPi) := by
            congr 1; congr 1; congr 1; congr 1
            have : (BitVec.signExtend 64 (1 : BitVec 32)).toInt = 1 := by decide
            rw [this]; simp [N]
          rw [hZetaEq] at hZeSl
          let ζ := caComplexExp (0, CReal.ofRat (2 / (N : Rat)) * cPi)
          refine wp_call_spec hSetQ ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stR, arR, cs, PR, ζ, _, hPSR.1, hPSR.2.2.1, by framecalc using hZeSl,
            fun rcQ stQ arQ csQ zeE m6 hrcQ hPSQ hcsQ hLNQ _ => ?_⟩
          dsimp only; refine ⟨fun h1Q hwfZe hscZe hDenZe hm6 => ?_, fun h0Q hm6 => ?_⟩
          · subst h1Q; fbranch hbadQ _hokQ; · exact absurd hbadQ (by decide)
            have hPS06 : CaPolyStep st stQ ar arQ :=
              ⟨hPSQ.1, PoolState.Extends.trans hPSR.2.1 hPSQ.2.1, hPSQ.2.2.1,
                ArenaState.Extends.trans hExt03 (ArenaState.Extends.trans hPSR.2.2.2 hPSQ.2.2.2)⟩
            wp_unfold; rw [show pows + (0 : BitVec 64) * 144 = pows by bv_normalize]
            rw [show 144 * N = 144 + 144 * (N - 1) by omega, region_split (by omega)] at hm6
            have hP0Sl := sep_mono (P' := CaFullSlot pows) (fun _ h => caHdrSlot_to_caFullSlot h)
              (by framecalc using hm6 : (region pows 144 ⋆ _) m6)
            refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stQ, arQ, csQ, _, hPSQ.1, hPSQ.2.2.1, by framecalc using hP0Sl,
              fun ar7 m7 har7 hExt7 hm7 => ?_⟩
            dsimp only
            have hPS07 : CaPolyStep st stQ ar ar7 :=
              ⟨hPS06.1, hPS06.2.1, har7, ArenaState.Extends.trans hPS06.2.2.2 hExt7⟩
            have hcsQWf : csQ.Wf L := (caCtxFullAt_unpack
              (by framecalc using hm7 : (CaCtxFullAt L ctx stQ ar7 csQ ⋆ _) m7)).1
            let InvP : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Prop :=
              fun ⟨k, stk, ark, csk, ps⟩ =>
                1 ≤ k ∧ k ≤ N ∧ ps.length = k ∧ CaPolyStep st stk ar ark ∧
                csQ.Extends csk ∧ (cs.LogNonzero → csk.LogNonzero) ∧
                (∀ e ∈ ps, CaElemWf csk e ∧ caFieldScale csk (caElemFieldIdx e) = 1) ∧
                (∀ idx (hidx : idx < ps.length),
                  caDen csk.toRef (ps[idx]'hidx) = some (caComplexPow ζ idx))
            let MemP : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Mem 64 → Prop :=
              fun ⟨k, stk, ark, csk, ps⟩ =>
                CaCtxFullAt L ctx stk ark csk ⋆ CaFullArrayAt stk pows ps ⋆
                region (pows + BitVec.ofNat 64 (144 * k)) (144 * (N - k)) ⋆
                CaFullAt stk zeta zeE ⋆ QqbarQSepAt stk qz PR ζ ⋆
                cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
                cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆ CaFullSlotsAt ePtr (N * N) ⋆ R
            refine wp_while_record
              (α := Nat × PoolState × ArenaState × CaCtxState × List CaElemRef)
              (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => N - s.1) InvP MemP emp
              (fun Jp hJp => by
                wp_unfold
                refine hJp (1, stQ, ar7, csQ, [.rat 1]) m7
                  ⟨Nat.le_refl 1, hNPos, rfl, hPS07, CaCtxState.Extends.refl csQ, hLNQ,
                   fun e he => by simp at he; subst he; exact ⟨trivial, caFieldScale_zero hcsQWf⟩,
                   fun idx hidx => by
                     have h0 : idx = 0 := by simp at hidx; omega
                     subst h0; simp [caDen, CReal.ofRat_one, caComplexPow]⟩ ?_
                dsimp only [MemP]; simp only [CaFullArrayAt, Nat.mul_one]; framecalc using hm7)
              (fun Jp ⟨k, stk, ark, csk, ps⟩ mlP
                ⟨hkGe1, hkLe, hpsLen, hPSk, hcsQk, hLNk, hwfP, hDenP⟩
                hmlP ihP => ?_)
            have hkNat : (BitVec.ofNat 64 k).toNat = k := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hcskWf : csk.Wf L := (caCtxFullAt_unpack
              (by dsimp only [MemP] at hmlP; framecalc using hmlP :
                (CaCtxFullAt L ctx stk ark csk ⋆ _) mlP)).1
            simp only [Blocks.get]; wp_unfold; fbranch hkLt hkGe
            · have hkLtN : k < N := by rw [hkNat] at hkLt; exact hkLt
              rw [show BitVec.ofNat 64 k * 144 = BitVec.ofNat 64 (144 * k) from bv64_mul_144_eq k]
              dsimp only [MemP] at hmlP
              rw [show 144 * (N - k) = 144 + 144 * (N - (k + 1)) by omega,
                region_split (by omega), bv64_mul_144_succ] at hmlP
              refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
              refine ⟨stk, _, hPSk.1, by unfold CaHdrSlot; framecalc using hmlP, fun mI hmI => ?_⟩
              dsimp only; wp_unfold
              rw [show BitVec.ofNat 64 k * 144 = BitVec.ofNat 64 (144 * k) from bv64_mul_144_eq k,
                bv64_ofNat_sub_one hkGe1 (by omega),
                show BitVec.ofNat 64 (k - 1) * 144 =
                  BitVec.ofNat 64 (144 * (k - 1)) from bv64_mul_144_eq _]
              have hmISl := sep_mono (P' := CaFullSlot (pows + BitVec.ofNat 64 (144 * k)))
                (fun _ h => caFullAt_to_caFullSlot (caInitAt_to_rat0 h))
                (by framecalc using hmI : (CaInitAt stk (pows + BitVec.ofNat 64 (144 * k)) ⋆ _) mI)
              have hMulPre : (CaCtxFullAt L ctx stk ark csk ⋆
                  CaBinPre L stk csk (pows + BitVec.ofNat 64 (144 * k))
                    (pows + BitVec.ofNat 64 (144 * (k - 1))) zeta (ps[k - 1]'(by omega)) zeE
                    (CaFullArrayAt stk pows ps ⋆
                     region (pows + BitVec.ofNat 64 (144 * (k + 1))) (144 * (N - (k + 1))) ⋆
                     CaFullAt stk zeta zeE ⋆ QqbarQSepAt stk qz PR ζ ⋆
                     cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
                     cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆ CaFullSlotsAt ePtr (N * N) ⋆
                       R)) mI := by
                obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
                  (by framecalc using hmISl : (CaCtxFullAt L ctx stk ark csk ⋆
                    (CaFullSlot (pows + BitVec.ofNat 64 (144 * k)) ⋆ _)) mI)
                exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
                  caFullSlot_caReads_to_binPre_disj (L := L) (st := stk) (cs := csk)
                    (by framecalc using hB)
                    (fun mR hR => caFullArrayAt_getElem_reads (by omega : k - 1 < ps.length)
                      (R := region (pows + BitVec.ofNat 64 (144 * (k + 1))) (144 * (N - (k + 1))) ⋆
                        CaFullAt stk zeta zeE ⋆ QqbarQSepAt stk qz PR ζ ⋆ cell64 matPtr ePtr ⋆
                        cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
                        cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆ CaFullSlotsAt ePtr (N * N) ⋆
                          R)
                      (by framecalc using hR))
                    (fun mR hR => caFullAt_to_caReads
                      (R := CaFullArrayAt stk pows ps ⋆
                        region (pows + BitVec.ofNat 64 (144 * (k + 1))) (144 * (N - (k + 1))) ⋆
                        QqbarQSepAt stk qz PR ζ ⋆ cell64 matPtr ePtr ⋆
                        cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
                        cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆ CaFullSlotsAt ePtr (N * N) ⋆
                          R)
                      (by framecalc using hR))⟩
              have hwfPrev := hwfP _ (List.getElem_mem (l := ps) (n := k - 1) (by omega))
              have hwfZeK := caElemWf_mono_ctx hcsQk hwfZe
              have hscZeK : caFieldScale csk (caElemFieldIdx zeE) = 1 := by
                rw [caFieldScale_elem_mono hcsQWf hcsQk hwfZe]; exact hscZe
              refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
              refine ⟨L, stk, ark, csk, ps[k - 1]'(by omega), zeE, _, hPSk.1, hPSk.2.2.1,
                hwfPrev.1, hwfZeK, hMulPre, fun rcM stM arM csM pe mM hrcM hStepM => ?_⟩
              dsimp only; refine ⟨fun h1M hwfPe hscPe hDenPe _ hmM => ?_, fun h0M hmM => ?_⟩
              · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
                wp_unfold; rw [bv64_ofNat_add_one (by omega)]
                have hM1 := sep_mono (P' := CaFullArrayAt stM pows ps)
                  (fun _ h => CaFullArrayAt.mono hStepM.2.1 h)
                  (by framecalc using hmM : (CaFullArrayAt stk pows ps ⋆ _) mM)
                have hM2 := sep_mono (P' := CaFullAt stM zeta zeE)
                  (fun _ h => CaFullAt.mono hStepM.2.1 h)
                  (by framecalc using hM1 : (CaFullAt stk zeta zeE ⋆ _) mM)
                have hM3 := sep_mono (P' := QqbarQSepAt stM qz PR ζ)
                  (fun _ h => LeanQbe.T.Examples.Flint.Proofs.CaDeps.QqbarQSepAt.mono hStepM.2.1 h)
                  (by framecalc using hM2 : (QqbarQSepAt stk qz PR ζ ⋆ _) mM)
                have hMemP' : (MemP (k + 1, stM, arM, csM, ps ++ [pe]) ⋆ emp) mM := by
                  dsimp only [MemP]; rw [caFullArrayAt_append_eq, hpsLen]
                  simp only [CaFullArrayAt]; framecalc using hM3
                refine ihP (k + 1, stM, arM, csM, ps ++ [pe]) mM (by omega)
                  ⟨by omega, by omega, by simp [hpsLen],
                   ⟨hStepM.1, PoolState.Extends.trans hPSk.2.1 hStepM.2.1, hStepM.2.2.1,
                    ArenaState.Extends.trans hPSk.2.2.2 hStepM.2.2.2.1⟩,
                   CaCtxState.Extends.trans hcsQk hStepM.2.2.2.2.1,
                   fun h => hStepM.2.2.2.2.2.2 (hLNk h),
                   fun e he => ?_, fun idx hidx => ?_⟩ hMemP'
                · rcases List.mem_append.mp he with he0 | he1
                  · have h0 := hwfP e he0
                    exact ⟨caElemWf_mono_ctx hStepM.2.2.2.2.1 h0.1, by
                      rw [caFieldScale_elem_mono hcskWf hStepM.2.2.2.2.1 h0.1]; exact h0.2⟩
                  · simp at he1; subst he1; exact ⟨hwfPe, hscPe hwfPrev.2 hscZeK⟩
                · by_cases hlt : idx < k
                  · rw [List.getElem_append_left (by omega)]
                    exact caDen_mono_ctx hcskWf hStepM.2.2.2.2.1 (hDenP idx (by omega))
                  · have heq : idx = k := by simp [hpsLen] at hidx; omega
                    subst idx; rw [List.getElem_append_right (by omega)]
                    simp only [List.getElem_singleton]
                    have hP := (hDenPe (caFieldCompatible_of_scale_one hwfPrev.2 hscZeK)).1 _ _
                      (hDenP (k - 1) (by omega)) (caDen_mono_ctx hcsQWf hcsQk hDenZe)
                    rw [hP, show k = (k - 1) + 1 by omega]; rfl
              · subst h0M; fbranch _hokM hbadM
                · wp_unfold
                  obtain ⟨arF, harF, hExtF, hmF⟩ := caMatDft_retire_fail (m := mM)
                    (P :=
                      CaFullSlot (pows + BitVec.ofNat 64 (144 * k)) ⋆ CaFullArrayAt stk pows ps ⋆
                      region (pows + BitVec.ofNat 64 (144 * (k + 1))) (144 * (N - (k + 1))) ⋆
                      CaFullAt stk zeta zeE ⋆ QqbarQSepAt stk qz PR ζ)
                    hStepM.2.2.1 hr (by framecalc using hmM)
                  exact hFail0 stM arF csM mM
                    ⟨hStepM.1, PoolState.Extends.trans hPSk.2.1 hStepM.2.1, harF,
                     ArenaState.Extends.trans hPSk.2.2.2
                       (ArenaState.Extends.trans hStepM.2.2.2.1 hExtF)⟩
                    (CaCtxState.Extends.trans hcsQ
                      (CaCtxState.Extends.trans hcsQk hStepM.2.2.2.2.1))
                    (fun h => hStepM.2.2.2.2.2.2 (hLNk h)) hmF
                · exact absurd rfl hbadM
            · have hkEq : k = N := by rw [hkNat] at hkGe; omega
              subst hkEq; dsimp only [MemP] at hmlP
              simp only [Nat.sub_self, Nat.mul_zero, region_zero] at hmlP
              let wantPow : Nat → CComplex := fun idx =>
                if 0 < dir.toInt then caComplexDiv (caComplexPow ζ idx) (CReal.ofRat (N : Rat), 0)
                else caComplexPow ζ idx
              refine wp_join_state1
                (α := PoolState × ArenaState × CaCtxState × List CaElemRef)
                (proj := fun _ => BitVec.ofNat 64 N)
                (fun ⟨stD, arD, csD, psD⟩ mD =>
                  psD.length = N ∧ CaPolyStep st stD ar arD ∧ cs.Extends csD ∧
                  (cs.LogNonzero → csD.LogNonzero) ∧ (∀ e ∈ psD, CaElemWf csD e) ∧
                  (∀ idx (hidx : idx < psD.length),
                    caDen csD.toRef (psD[idx]'hidx) = some (wantPow idx)) ∧
                  (CaCtxFullAt L ctx stD arD csD ⋆ CaFullArrayAt stD pows psD ⋆
                   CaFullAt stD zeta zeE ⋆ QqbarQSepAt stD qz PR ζ ⋆
                   cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
                   cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆ CaFullSlotsAt ePtr (N * N) ⋆ R) mD)
                (fun _ ⟨stD, arD, csD, psD⟩ mD ⟨hpsDLen, hPSD, hcsD, hLND, hwfD, hDenD, hmD⟩ => by
                  simp only [Blocks.get]
                  exact caMatDft_fill_mat Γ hSet hNPos hr (show nBv ≠ 0#64 from hnNz)
                    hpsDLen hPSD hcsD hLND hwfD hDenD hmD hQ)
                (fun Jdir hJdir => ?_)
              fbranch hdirPos hdirLe
              · have hgt : 0 < dir.toInt := by simpa using hdirPos
                have hNInt : nBv.toInt = (N : Int) := by
                  rw [BitVec.toInt_eq_toNat_cond, ite_eq_left_iff.mpr (fun h =>
                    absurd (by omega : 2 * nBv.toNat < 2 ^ 64) h)]
                let InvD : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Prop :=
                  fun ⟨kd, stD, arD, csD, psD⟩ =>
                    kd ≤ N ∧ psD.length = N ∧ CaPolyStep st stD ar arD ∧
                    cs.Extends csD ∧ (cs.LogNonzero → csD.LogNonzero) ∧
                    (∀ e ∈ psD, CaElemWf csD e) ∧
                    (∀ idx (hidx : idx < psD.length), caDen csD.toRef (psD[idx]'hidx) =
                      some (if idx < kd then
                        caComplexDiv (caComplexPow ζ idx) (CReal.ofRat (N : Rat), 0)
                      else caComplexPow ζ idx))
                let MemD : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Mem 64 →
                  Prop :=
                  fun ⟨_, stD, arD, csD, psD⟩ =>
                    CaCtxFullAt L ctx stD arD csD ⋆ CaFullArrayAt stD pows psD ⋆
                    CaFullAt stD zeta zeE ⋆ QqbarQSepAt stD qz PR ζ ⋆
                    cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
                    cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆ CaFullSlotsAt ePtr (N * N) ⋆ R
                refine wp_while_record
                  (α := Nat × PoolState × ArenaState × CaCtxState × List CaElemRef)
                  (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => N - s.1) InvD MemD emp
                  (fun Jd hJd => by
                    wp_unfold
                    exact hJd (0, stk, ark, csk, ps) mlP
                      ⟨Nat.zero_le _, hpsLen, hPSk, CaCtxState.Extends.trans hcsQ hcsQk, hLNk,
                       fun e he => (hwfP e he).1, fun idx hidx => by simp [hDenP idx hidx]⟩
                      (by dsimp only [MemD]; framecalc using hmlP))
                  (fun Jd ⟨kd, stD, arD, csD, psD⟩ mlD
                    ⟨hkdLe, hpsDLen, hPSD, hcsD, hLND, hwfD, hDenD⟩ hmlD ihD => ?_)
                have hkdNat : (BitVec.ofNat 64 kd).toNat = kd := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hcsDWf : csD.Wf L := (caCtxFullAt_unpack
                  (by dsimp only [MemD] at hmlD; framecalc using hmlD :
                    (CaCtxFullAt L ctx stD arD csD ⋆ _) mlD)).1
                simp only [Blocks.get]; wp_unfold; fbranch hkdLt hkdGe
                · have hkdLtN : kd < N := by rw [hkdNat] at hkdLt; exact hkdLt
                  rw [show BitVec.ofNat 64 kd * 144 =
                    BitVec.ofNat 64 (144 * kd) from bv64_mul_144_eq kd]
                  dsimp only [MemD] at hmlD
                  rw [caFullArrayAt_split_elem (by omega : kd < psD.length)] at hmlD
                  have hDivPre := caMatDft_unary_pre (m := mlD)
                    (F := CaFullArrayAt stD pows (psD.take kd) ⋆
                      CaFullArrayAt stD (pows + BitVec.ofNat 64 (144 * (kd + 1)))
                        (psD.drop (kd + 1)) ⋆
                      CaFullAt stD zeta zeE ⋆ QqbarQSepAt stD qz PR ζ ⋆
                      cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 N) ⋆
                      cell64 (matPtr + 16#64) (BitVec.ofNat 64 N) ⋆ CaFullSlotsAt ePtr (N * N) ⋆ R)
                    (by framecalc using hmlD)
                  refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
                  refine ⟨L, stD, arD, csD, psD[kd]'(by omega), _, hPSD.1, hPSD.2.2.1,
                    hwfD _ (List.getElem_mem (l := psD) (n := kd) (by omega)),
                    by rw [hNInt]; omega, hDivPre, fun rcV stV arV csV xr mV hrcV hStepV => ?_⟩
                  dsimp only; refine ⟨fun h1V hwfXr _ hDenXr _ hmV => ?_, fun h0V hmV => ?_⟩
                  · subst h1V; fbranch hbadV _hokV; · exact absurd hbadV (by decide)
                    wp_unfold; rw [bv64_ofNat_add_one (by omega)]
                    have hTot := caMatDft_div_step_repack (m := mV) hStepV.2.1
                      (by omega : kd < psD.length) (by framecalc using hmV)
                    refine ihD (kd + 1, stV, arV, csV, psD.set kd xr) mV (by omega)
                      ⟨by omega, by simp [hpsDLen],
                       ⟨hStepV.1, PoolState.Extends.trans hPSD.2.1 hStepV.2.1, hStepV.2.2.1,
                        ArenaState.Extends.trans hPSD.2.2.2 hStepV.2.2.2.1⟩,
                       CaCtxState.Extends.trans hcsD hStepV.2.2.2.2.1,
                       fun h => hStepV.2.2.2.2.2.2 (hLND h),
                       fun e he => ?_, fun idx hidx =>
                         ?_⟩ (by dsimp only [MemD]; framecalc using hTot)
                    · rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
                      by_cases hjk : j = kd
                      · subst hjk; rw [List.getElem_set_self]; exact hwfXr
                      · rw [List.getElem_set_ne (by omega)]
                        exact caElemWf_mono_ctx hStepV.2.2.2.2.1
                          (hwfD _ (List.getElem_mem (by simp at hj; omega)))
                    · by_cases hjk : idx = kd
                      · subst idx; rw [List.getElem_set_self]
                        have hPrev := hDenD kd (by omega)
                        rw [ite_eq_right_iff.mpr (by omega)] at hPrev
                        rw [hDenXr _ hPrev (by rw [hNInt]; omega), hNInt]
                        simp only [Nat.lt_succ_self, ↓reduceIte]; rfl
                      · rw [List.getElem_set_ne (by omega)]
                        have hiff : (idx < kd + 1) ↔ (idx < kd) := by omega
                        simp only [hiff]
                        exact caDen_mono_ctx hcsDWf hStepV.2.2.2.2.1
                          (hDenD idx (by simp at hidx; omega))
                  · subst h0V; fbranch _hokV hbadV
                    · wp_unfold
                      obtain ⟨arF, harF, hExtF, hmF⟩ := caMatDft_retire_fail (m := mV)
                        (P := CaFullSlot (pows + BitVec.ofNat 64 (144 * kd)) ⋆
                          CaFullArrayAt stD pows (psD.take kd) ⋆
                          CaFullArrayAt stD (pows + BitVec.ofNat 64 (144 * (kd + 1)))
                            (psD.drop (kd + 1)) ⋆
                          CaFullAt stD zeta zeE ⋆ QqbarQSepAt stD qz PR ζ)
                        hStepV.2.2.1 hr (by framecalc using hmV)
                      exact hFail0 stV arF csV mV
                        ⟨hStepV.1, PoolState.Extends.trans hPSD.2.1 hStepV.2.1, harF,
                         ArenaState.Extends.trans hPSD.2.2.2
                           (ArenaState.Extends.trans hStepV.2.2.2.1 hExtF)⟩
                        (CaCtxState.Extends.trans hcsD hStepV.2.2.2.2.1)
                        (fun h => hStepV.2.2.2.2.2.2 (hLND h)) hmF
                    · exact absurd rfl hbadV
                · have hkdEq : kd = N := by rw [hkdNat] at hkdGe; omega
                  subst kd; dsimp only [MemD] at hmlD
                  refine hJdir (stD, arD, csD, psD) mlD ⟨hpsDLen, hPSD, hcsD, hLND, hwfD,
                    fun idx hidx => ?_, by framecalc using hmlD⟩
                  rw [hDenD idx hidx]; congr 1; dsimp only [wantPow]
                  rw [ite_eq_left_iff.mpr (fun h => absurd hgt h), ite_eq_left_iff.mpr (by omega)]
              · have hle : ¬ 0 < dir.toInt := by simpa using hdirLe
                refine hJdir (stk, ark, csk, ps) mlP ⟨hpsLen, hPSk,
                  CaCtxState.Extends.trans hcsQ hcsQk, hLNk, fun e he => (hwfP e he).1,
                  fun idx hidx => ?_, by framecalc using hmlP⟩
                rw [hDenP idx hidx]; congr 1; dsimp only [wantPow]
                rw [ite_eq_right_iff.mpr (fun h => absurd h hle)]
          · subst h0Q; fbranch _hokQ hbadQ
            · wp_unfold
              obtain ⟨arF, harF, hExtF, hmF⟩ := caMatDft_retire_fail (m := m6)
                (P := CaFullSlot zeta ⋆ QqbarQSepAt stQ qz PR ζ ⋆ region pows (144 * N))
                hPSQ.2.2.1 hr (by framecalc using hm6)
              exact hFail0 stQ arF csQ m6
                ⟨hPSQ.1, PoolState.Extends.trans hPSR.2.1 hPSQ.2.1, harF,
                 ArenaState.Extends.trans hExt03
                   (ArenaState.Extends.trans hPSR.2.2.2
                     (ArenaState.Extends.trans hPSQ.2.2.2 hExtF))⟩
                hcsQ hLNQ hmF
            · exact absurd rfl hbadQ
        · subst h0R; fbranch _hok hbad
          · wp_unfold
            have hm5' := hPack5 _ (by framecalc using hm5)
            obtain ⟨arF, harF, hExtF, hmF⟩ := caMatDft_retire_fail (m := m5)
              (P := QqbarSlot qz ⋆ region zeta 144 ⋆ region pows (144 * N))
              hPSR.2.2.1 hr (by framecalc using hm5')
            exact hFail0 stR arF cs m5
              ⟨hPSR.1, hPSR.2.1, harF,
               ArenaState.Extends.trans hExt03 (ArenaState.Extends.trans hPSR.2.2.2 hExtF)⟩
              (CaCtxState.Extends.refl cs) id hmF
          · exact absurd rfl hbad

#assert_std3 ca_mat_dft_wp

end

end LeanQbe.T.Examples.Flint.Proofs
