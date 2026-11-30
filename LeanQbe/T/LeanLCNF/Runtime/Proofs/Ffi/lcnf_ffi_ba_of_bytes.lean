/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_of_bytes
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_mem_copy_bytes
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_ffi_ba_of_bytes` (`Runtime.Proofs.Ffi.lcnf_ffi_ba_of_bytes`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local macro "ffi_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hsteps))
local macro "ffi_call" h:ident : tactic =>
  `(tactic| (refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_); try c0_let_simp))

private theorem fc_mkBaObj (r : BitVec 64) (cap : Nat) (data : List UInt8) (m : Mem 64)
    (hm : (cell64 r baHeaderWord ⋆
      cell64 (r + 8#64) (BitVec.ofNat 64 data.length) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 cap) ⋆
      bytes (r + 24#64) data ⋆
      region (r + 24#64 + BitVec.ofNat 64 data.length)
        (baAllocBytes cap - 24 - data.length)) m) :
    lcnfObjMem (mkBaObj r 1#32 cap data) m := by
  simpa only [sep_emp] using
    mkBaObj_mem_of_parts (R := emp) (by simpa only [sep_emp] using hm)

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_ba_of_bytes`. -/
public theorem lcnf_ffi_ba_of_bytes_wp (Γ : Env)
    (hAlloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec)
    (hCopy : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec) :
    ∀ xs m Q X, ffiBaOfBytesSpec xs m Q X →
      Func.wp Γ lcnf_ffi_ba_of_bytes_body xs m Q X := by
  intro ⟨rt, srcPtr, len, ⟨⟩⟩ m Q X ⟨st, srcData, R, hlen, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_ba_of_bytes_body]
  by_cases hvalid : len.toNat ≤ ffiBaMaxCap ∧ baAllocBytes len.toNat ≤ st.rem
  · rw [ite_eq_left hvalid] at hPost
    have hbaEq := ffi_ba_sz_mask_toNat len hvalid.1
    have hbaLe := ffi_ba_sz_mask_lt len hvalid.1
    have hbounds := ffi_ba_alloc_bytes_bounds len.toNat hvalid.1
    have hbaBv : ((24 + len + 7 &&& 18446744073709551608 : BitVec 64)) =
        BitVec.ofNat 64 (baAllocBytes len.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [hbaEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hid : align8 (baAllocBytes len.toNat) = baAllocBytes len.toNat :=
      align8_idemp (24 + len.toNat)
    ffi_steps
    · exfalso; unfold ffiBaMaxCap at hvalid
      have : (268435416 : BitVec 64).toNat = 268435416 := rfl; omega
    · exfalso; have := st.curLeEnd; omega
    · exfalso; have := ffi_sub_rem st; rw [← hbaEq] at hvalid; omega
    · ffi_call hAlloc
      dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
      rw [hbaEq, hid]
      refine ⟨st, bytes srcPtr srcData ⋆ R, by rw [← hbaEq]; exact hbaLe, hbounds.1, hbounds.2.1,
        Or.inr hvalid.2, (by framecalc : (rtC0Inv rt st ⋆ (bytes srcPtr srcData ⋆ R)) m),
        fun p st' m1 hp0 hp8 hpr hremLe hremLo hm1 => ?_⟩
      obtain ⟨w0, w1, w2, hp3⟩ := region_to_3cells_rem hbounds.2.2.1 hbounds.2.2.2.1
        (by framecalc using hm1 :
          (region p (baAllocBytes len.toNat) ⋆ (rtC0Inv rt st' ⋆ bytes srcPtr srcData ⋆ R)) m1)
      clear hm1
      have hhdr : baHeaderWord = 17870564796382838785#64 := rfl
      have hlenbv : BitVec.ofNat 64 len.toNat = len := by simp
      have hbaCan : BaCanon (mkBaObj p 1#32 len.toNat srcData) :=
        mkBaObj_canon hp0 hp8 (by decide) (by omega)
          (by unfold ffiBaMaxCap baMaxCap at *; exact hvalid.1)
      change LeanQbe.T.wp _ _ _ _ _
      sym =>
        fsteps
        · ftactic =>
            ffi_call hCopy
            dsimp only [r2MemCopyBytesSpec, vals, Tup.map, Arg.val]
            refine ⟨srcData, baAllocBytes len.toNat - 24, _, hlen,
              by unfold baAllocBytes align8 at *; omega,
              by unfold baAllocBytes align8 ffiBaMaxCap at *; omega,
              by framecalc [-FC.cell64_eq_bytes, -FC.region_open], fun m5 hm5 => ?_⟩
            clear hp3
            sym =>
              fsteps
              ftactic =>
                refine hPost p st' m5 hp0 hp8 hpr hremLe hremLo hbaCan ?_
                framecalc [← fc_mkBaObj, -FC.cell64_eq_bytes, -FC.region_open]
        · ftactic =>
            have hlen0 : len.toNat = 0 := by have hc0 : (0 : BitVec 64).toNat = 0 := rfl; omega
            have hlenz : len = 0#64 := BitVec.eq_of_toNat_eq hlen0
            have hnil : srcData = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hnil
            refine hPost p st' _ hp0 hp8 hpr hremLe hremLo hbaCan ?_
            framecalc [← fc_mkBaObj, -FC.cell64_eq_bytes]
  · rw [ite_eq_right hvalid] at hPost
    by_cases hcap : len.toNat ≤ ffiBaMaxCap
    · have hbaEq := ffi_ba_sz_mask_toNat len hcap
      ffi_steps <;> first
        | exact hPost
        | (exfalso; unfold ffiBaMaxCap at hcap
           have : (268435416 : BitVec 64).toNat = 268435416 := rfl; omega)
        | (exfalso; have := ffi_sub_rem st; rw [← hbaEq] at hvalid
           exact hvalid ⟨hcap, by omega⟩)
    · ffi_steps <;> first
        | exact hPost
        | (exfalso; unfold ffiBaMaxCap at hcap
           have : (268435416 : BitVec 64).toNat = 268435416 := rfl; omega)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
