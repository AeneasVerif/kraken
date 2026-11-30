/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.lcnf_c0_kissat_solve_ba
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.lcnf_c0_kissat_raw
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_ptr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FfiPilot
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.Basic
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_c0_kissat_solve_ba`
  (`Runtime.Proofs.FfiPilot.lcnf_c0_kissat_solve_ba`)

Proves `lcnf_c0_kissat_solve_ba_wp` for `lcnf_c0_kissat_solve_ba.body` against
`pilotKissatSolveBASpec` (`Γ`-parametric, `set_option framecalc.check true`, zero `public section`,
zero legacy or hub imports).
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
local macro "fp_straight" : tactic =>
  `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hstraight))
local macro "fp_call " h:ident : tactic =>
  `(tactic| refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_))

/-- WP soundness proof for `lcnf_c0_kissat_solve_ba` against `pilotKissatSolveBASpec`. -/
public theorem lcnf_c0_kissat_solve_ba_wp (Γ : Env)
    (hBaLen : Γ.Has "lcnf_ffi_ba_len" ffiBaLenSpec)
    (hBaPtr : Γ.Has "lcnf_ffi_ba_ptr" ffiBaPtrSpec)
    (hRaw : Γ.Has "lcnf_c0_kissat_raw" pilotKissatRawSpec) :
    ∀ xs m Q X, pilotKissatSolveBASpec xs m Q X →
      Func.wp Γ lcnf_c0_kissat_solve_ba.body xs m Q X := by
  intro ⟨rt, ba, workReq, fuel, ⟨⟩⟩ m Q X
    ⟨st, baObj, R, haddr, hcanon, hm, hPost⟩
  dsimp only [Func.wp, lcnf_c0_kissat_solve_ba, lcnf_c0_kissat_solve_ba_body]
  subst haddr
  have hlenMax : baObj.scalarData.length ≤ ffiBaMaxCap := ba_len_le_max hcanon
  fp_steps
  fp_call hBaLen
  dsimp only [ffiBaLenSpec, vals, Tup.map, Arg.val]
  refine ⟨baObj, rtC0Inv rt st ⋆ R, rfl, hcanon, sep_ac hm, ?_⟩
  fp_straight
  refine LeanQbe.T.C0HeadStep.head_wp_jnz rfl ?_ ?_
  · intro hlt24
    dsimp only [Arg.val] at hlt24
    have hsub24 : ((18446744073709551615 : BitVec 64) - 24).toNat = 2 ^ 64 - 25 := by decide
    rw [BitVec.ult_eq_decide, decide_eq_true_iff, hsub24] at hlt24
    rw [ite_eq_right (fun h => by omega)] at hPost
    fp_straight; exact hPost
  · intro hge24f
    dsimp only [Arg.val] at hge24f
    have hsub24 : ((18446744073709551615 : BitVec 64) - 24).toNat = 2 ^ 64 - 25 := by decide
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hsub24] at hge24f
    have h24Fit : baObj.addr.toNat + 24 < 2 ^ 64 := by omega
    fp_straight
    fp_call hBaPtr
    dsimp only [ffiBaPtrSpec, vals, Tup.map, Arg.val]
    have hptrNat : (baObj.addr + 24#64).toNat = baObj.addr.toNat + 24 := by
      rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt h24Fit]
    have hlenToNat : (BitVec.ofNat 64 baObj.scalarData.length).toNat = baObj.scalarData.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ffiBaMaxCap at hlenMax; omega)]
    fp_straight
    refine LeanQbe.T.C0HeadStep.head_wp_jnz rfl ?_ ?_
    · intro hltLen
      dsimp only [Arg.val] at hltLen
      change (0xffffffffffffffff#64 - (baObj.addr + 24#64)).ult
        (BitVec.ofNat 64 baObj.scalarData.length) = true at hltLen
      rw [BitVec.ult_eq_decide, decide_eq_true_iff, bv64_sub_max_lt_iff,
        hptrNat, hlenToNat] at hltLen
      rw [ite_eq_right (fun h => by omega)] at hPost
      fp_straight; exact hPost
    · intro hlenf
      dsimp only [Arg.val] at hlenf
      change (0xffffffffffffffff#64 - (baObj.addr + 24#64)).ult
        (BitVec.ofNat 64 baObj.scalarData.length) = false at hlenf
      have h24 : (baObj.addr + 24#64).toNat + baObj.scalarData.length < 2 ^ 64 := by
        have := bv64_jnz_sub_lt_false hlenf; rwa [hlenToNat] at this
      have hfitAll : baObj.addr.toNat + 24 + baObj.scalarData.length < 2 ^ 64 := by
        rwa [hptrNat] at h24
      fp_straight
      fp_call hRaw
      dsimp only [pilotKissatRawSpec, vals, Tup.map, Arg.val]
      rw [baObj_eq_fc hcanon] at hm
      refine ⟨st, baObj.scalarData, baObjShell baObj ⋆ R, rfl, h24,
        (by framecalc [-FC.region_open]), ?_⟩
      by_cases hok : ffiCarveOk st workReq
      · rw [ite_eq_left hok]
        rw [ite_eq_left ⟨hfitAll, hok⟩] at hPost
        intro r st' m' hr hu hs hunsW hsatW hpres hend hrem hm'
        exact hPost r st' m' hr hu hs hunsW hsatW hpres hend hrem
          (by rw [baObj_eq_fc hcanon]; framecalc [-FC.region_open])
      · rw [ite_eq_right hok]
        rw [ite_eq_right (fun h => hok h.2)] at hPost
        exact hPost

end LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot
