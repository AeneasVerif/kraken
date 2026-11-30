/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.lcnf_c0_kissat_solve_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.lcnf_c0_kissat_raw
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_bytes_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_bytes_ptr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FfiPilot
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.Basic
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_c0_kissat_solve_nat`
  (`Runtime.Proofs.FfiPilot.lcnf_c0_kissat_solve_nat`)

Proves `lcnf_c0_kissat_solve_nat_wp` for `lcnf_c0_kissat_solve_nat.body` against
`pilotKissatSolveNatSpec` (`Γ`-parametric, `set_option framecalc.check true`, zero
`public section`, zero legacy or hub imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC

local macro "fp_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hfast))
local macro "fp_call " h:ident : tactic =>
  `(tactic| refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_))

/-- WP soundness proof for `lcnf_c0_kissat_solve_nat` against `pilotKissatSolveNatSpec`. -/
public theorem lcnf_c0_kissat_solve_nat_wp (Γ : Env)
    (hNatLen : Γ.Has "lcnf_ffi_nat_bytes_len" ffiNatBytesLenSpec)
    (hNatPtr : Γ.Has "lcnf_ffi_nat_bytes_ptr" ffiNatBytesPtrSpec)
    (hRaw : Γ.Has "lcnf_c0_kissat_raw" pilotKissatRawSpec) :
    ∀ xs m Q X, pilotKissatSolveNatSpec xs m Q X →
      Func.wp Γ lcnf_c0_kissat_solve_nat.body xs m Q X := by
  intro ⟨rt, a, workReq, fuel, ⟨⟩⟩ m Q X
    ⟨st, scr, scrLimbs, val, objs, R, hscrLt, hrep, hm, hPost⟩
  dsimp only [Func.wp, lcnf_c0_kissat_solve_nat, lcnf_c0_kissat_solve_nat_body]
  fp_steps
  fp_call hNatLen
  dsimp only [ffiNatBytesLenSpec, vals, Tup.map, Arg.val]
  refine ⟨val, objs, rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrLimbs ⋆ R,
    hrep, sep_ac hm, ?_⟩
  cases hbs : bytesOfNatS val with
  | none =>
    rw [hbs] at hPost
    dsimp only at hPost ⊢
    fp_steps <;> first
      | exact hPost
      | (exfalso; exact ‹ffiInvalidLen ≠ 18446744073709551615#64› rfl)
  | some bs =>
    rw [hbs] at hPost
    dsimp only at hPost ⊢
    have hbsMax := bytesOfNatS_len_le hrep hbs
    have hbsNeInv := natBytesLen_ne_invalid hbsMax
    fp_steps <;> first
      | (exfalso; exact hbsNeInv (by assumption))
      | (fp_call hNatPtr
         dsimp only [ffiNatBytesPtrSpec, vals, Tup.map, Arg.val]
         by_cases hodd : (a &&& 1#64) ≠ 0#64
         · rw [ite_eq_left hodd]
           refine ⟨scr, scrLimbs, rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R, hscrLt, sep_ac hm, ?_⟩
           by_cases hnoScr : scr = 0#64 ∨ scrLimbs.length = 0
           · rw [ite_eq_left hnoScr]
             rw [ite_eq_left ⟨hodd, hnoScr⟩] at hPost
             fp_steps <;> first
               | exact hPost
               | (exfalso; exact ‹(0#64 : BitVec 64) ≠ 0#64› rfl)
           · rw [ite_eq_right hnoScr]
             rw [ite_eq_right (fun ⟨_, h⟩ => hnoScr h)] at hPost
             rcases hPost with ⟨hscrFit, _, hRawPost⟩
             have hscrNe : scr ≠ 0#64 := fun h => hnoScr (Or.inl h)
             have hscrPos : 0 < scrLimbs.length := Nat.pos_of_ne_zero fun h => hnoScr (Or.inr h)
             obtain ⟨hle7, hash⟩ := nat_tagged_props hrep hbs hodd
             intro m1 hm1
             let scrLimbs' := scrLimbs.set 0 (a >>> 1)
             have hlenSet : scrLimbs'.length = scrLimbs.length := List.length_set
             have hsplitCons : scrLimbs' = (a >>> 1) :: scrLimbs'.tail := by
               cases hL : scrLimbs with
               | nil => simp [hL] at hscrPos
               | cons hd tl => simp [scrLimbs', hL]
             fp_steps <;> first
               | (exfalso; exact hscrNe (by assumption))
               | (fp_call hRaw
                  dsimp only [pilotKissatRawSpec, vals, Tup.map, Arg.val]
                  have hTag := tagged_eq_fc hle7 (scr := scr) (tl := scrLimbs'.tail)
                  rw [← hash, ← hsplitCons] at hTag
                  rw [hTag] at hm1
                  refine ⟨st, bs, taggedScrTail scr bs scrLimbs'.tail ⋆
                    cell64 (rt + 33672#64) scr ⋆
                    cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ lcnfHeap objs ⋆ R,
                    rfl, by have := hscrFit hodd; omega, (by framecalc [-FC.region_open]), ?_⟩
                  by_cases hok : ffiCarveOk st workReq
                  · rw [ite_eq_left hok] at hRawPost ⊢
                    intro r st' m2 hr hu hs hunsW hsatW hpres hend hrem hm2
                    exact hRawPost r st' scrLimbs' m2 hr hlenSet hu hs hunsW hsatW
                      hpres hend hrem (by rw [hlenSet, hTag]; framecalc [-FC.region_open])
                  · rw [ite_eq_right hok] at hRawPost ⊢
                    exact hRawPost scrLimbs' m1 hlenSet
                      (by rw [hlenSet, hTag]; framecalc [-FC.region_open]))
         · have heven : (a &&& 1#64) = 0#64 := Classical.not_not.mp hodd
           rw [ite_eq_right hodd]
           rw [ite_eq_right (fun ⟨h, _⟩ => hodd h)] at hPost
           rcases hPost with ⟨_, hmpzFit, hRawPost⟩
           obtain ⟨idx, hidx, obj, hobjEq, hobjAddr, hcanonBs, ha16Nz, ha16Fit⟩ :=
             nat_mpz_props hrep hbs heven (hmpzFit heven)
           fp_steps <;> first
             | (exfalso; exact ha16Nz (by assumption))
             | (fp_call hRaw
                dsimp only [pilotKissatRawSpec, vals, Tup.map, Arg.val]
                have hMpz := mpz_eq_fc hidx hobjEq hobjAddr hcanonBs
                rw [hMpz] at hm
                refine ⟨st, bs, mpzHeapShell objs idx a obj bs ⋆
                  cell64 (rt + 33672#64) scr ⋆
                  cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                  array64 scr scrLimbs ⋆ R, rfl, ha16Fit,
                  (by framecalc [-FC.region_open]), ?_⟩
                by_cases hok : ffiCarveOk st workReq
                · rw [ite_eq_left hok] at hRawPost ⊢
                  intro r st' m2 hr hu hs hunsW hsatW hpres hend hrem hm2
                  exact hRawPost r st' scrLimbs m2 hr rfl hu hs hunsW hsatW
                    hpres hend hrem (by rw [hMpz]; framecalc [-FC.region_open])
                · rw [ite_eq_right hok] at hRawPost ⊢
                  exact hRawPost scrLimbs m rfl (by rw [hMpz]; framecalc [-FC.region_open])))

end LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot
