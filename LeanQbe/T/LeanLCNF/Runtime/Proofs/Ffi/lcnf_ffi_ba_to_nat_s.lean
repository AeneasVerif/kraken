/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_to_nat_s
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_wrap_ok
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_ffi_ba_to_nat_s` (`Runtime.Proofs.Ffi.lcnf_ffi_ba_to_nat_s`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open scoped LeanQbe.T.FC LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FcRec
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_to_nat_s`. -/
public theorem lcnf_ffi_ba_to_nat_s_wp (Γ : Env)
    (hBaLen : Γ.Has "lcnf_ffi_ba_len" ffiBaLenSpec)
    (hNatWrapOk : Γ.Has "lcnf_ffi_nat_wrap_ok" ffiNatWrapOkSpec) :
    ∀ xs m Q X, ffiBaToNatSSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_to_nat_s_body xs m Q X := by
  intro ⟨rt, ba, ⟨⟩⟩ m Q X ⟨st, baObj, R, haddr, hcanon, hm, hPost⟩
  subst haddr
  dsimp only [Func.wp, lcnf_ffi_ba_to_nat_s_body]
  change LeanQbe.T.wp _ _ _ _ _
  refine wp_call_of_spec _ _ (hBaLen _ _ _ _ ?_)
  dsimp only [ffiBaLenSpec, vals, Tup.map, Arg.val]
  refine ⟨baObj, rtC0Inv rt st ⋆ R, rfl, hcanon, by framecalc, ?_⟩
  sym =>
    fsteps
    ftactic =>
      refine wp_call_of_spec _ _ (hNatWrapOk _ _ _ _ ?_)
      dsimp only [ffiNatWrapOkSpec, vals, Tup.map, Arg.val]
      have hbaEq := lcnfObjMem_sarray_eq hcanon.2.2.2.2.2.1
      let objFrame : Mem 64 → Prop :=
        cell64 baObj.addr baObj.header ⋆
        cell64 (baObj.addr + 8#64) (BitVec.ofNat 64 baObj.arrSize) ⋆
        cell64 (baObj.addr + 16#64) (BitVec.ofNat 64 baObj.cap) ⋆
        region (baObj.addr + BitVec.ofNat 64 (24 + baObj.scalarData.length))
          (baObj.totalBytes - (24 + baObj.scalarData.length)) ⋆ R
      have hcapLt : baObj.scalarData.length ≤ ffiBaMaxCap := by
        have h1 := hcanon.2.2.2.2.2.2.1
        have h2 := hcanon.2.2.2.2.2.2.2.1
        have h3 := hcanon.2.2.2.2.2.2.2.2
        unfold baMaxCap ffiBaMaxCap at *
        omega
      have hlenNatMax : (BitVec.ofNat 64 baObj.scalarData.length).toNat ≤ ffiNatMaxBytes := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ffiBaMaxCap at hcapLt; omega)]
        unfold ffiBaMaxCap ffiNatMaxBytes at *
        omega
      have hlenToNat : (BitVec.ofNat 64 baObj.scalarData.length).toNat =
          baObj.scalarData.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ffiBaMaxCap at hcapLt; omega)]
      refine ⟨st, baObj.scalarData, objFrame, hlenToNat.symm,
        (by rw [hbaEq] at hm
            dsimp only [objFrame]; framecalc [-FC.cell64_eq_bytes, -FC.region_open]), ?_⟩
      rw [hlenToNat]
      dsimp only at hPost
      by_cases hle7 : baObj.scalarData.length ≤ 7
      · rw [ite_eq_left hle7] at hPost ⊢
        by_cases hrem : 16 ≤ st.rem
        · rw [ite_eq_left hrem] at hPost ⊢
          intro p st' m' hp0 hp8 hpr hremLe hremLo hokCanon hm'
          exact hPost p st' m' hp0 hp8 hpr hremLe hremLo hokCanon
            (by rw [hbaEq]; dsimp only [objFrame] at hm'
                framecalc [-FC.cell64_eq_bytes, -FC.region_open])
        · rw [ite_eq_right hrem] at hPost ⊢
          exact hPost
      · rw [ite_eq_right hle7] at hPost ⊢
        by_cases hrem : natSAllocBytes baObj.scalarData.length + 16 ≤ st.rem
        · have hvalid : baObj.scalarData.length ≤ ffiNatMaxBytes ∧
              natSAllocBytes baObj.scalarData.length + 16 ≤ st.rem := by
            rw [hlenToNat] at hlenNatMax
            exact ⟨hlenNatMax, hrem⟩
          rw [ite_eq_left hrem] at hPost
          rw [ite_eq_left hvalid]
          intro p natP st' newObj m' hp0 hp8 hnat0 hnat8 hnatEven hpr hremLe hremLo haddr hrtCan
            hmpzCan hokCanon hm'
          exact hPost p natP st' newObj m' hp0 hp8 hnat0 hnat8 hnatEven hpr hremLe hremLo
            haddr hrtCan hmpzCan hokCanon
            (by rw [hbaEq]; dsimp only [objFrame] at hm'
                framecalc [-FC.cell64_eq_bytes, -FC.region_open])
        · have hnot : ¬ (baObj.scalarData.length ≤ ffiNatMaxBytes ∧
              natSAllocBytes baObj.scalarData.length + 16 ≤ st.rem) := fun h => hrem h.2
          rw [ite_eq_right hrem] at hPost
          rw [ite_eq_right hnot]
          exact hPost

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
