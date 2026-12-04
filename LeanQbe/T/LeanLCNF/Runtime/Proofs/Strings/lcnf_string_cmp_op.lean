/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_string_cmp_op
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_cmp_byte_slices
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_string_cmp_op` (`Runtime.Proofs.Strings.lcnf_string_cmp_op`)

Proves the `Γ`-parametric contract `lcnf_string_cmp_op_wp` against `lcnfStringCmpOpSpec` over any
environment `Γ` supplying `r2_cmp_byte_slices`.

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
zero hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem cmp_call_bytes (Γ : Env)
    (hr2_cmp_byte_slices : Γ.Has "r2_cmp_byte_slices" r2CmpByteSlicesSpec)
    {s1Obj s2Obj : LcnfObj} {Rest : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hc1 : StrCanon s1Obj) (hc2 : StrCanon s2Obj)
    (hm : (bytes (s1Obj.addr + 32#64) (strPayload s1Obj) ⋆
      bytes (s2Obj.addr + 32#64) (strPayload s2Obj) ⋆ Rest) m)
    (hcont : wp Γ Q X (k (cmpByteSlices (strPayload s1Obj) (strPayload s2Obj), ())) m) :
    wp Γ Q X
      (Expr.call "r2_cmp_byte_slices" (as := [i64, i64, i64, i64]) (bs := [i64])
        (Arg.var (s1Obj.addr + 32#64), Arg.var (BitVec.ofNat 64 (strPayload s1Obj).length),
          Arg.var (s2Obj.addr + 32#64), Arg.var (BitVec.ofNat 64 (strPayload s2Obj).length), ())
        k) m := by
  have hp1Lt := str_payload_lt_max s1Obj hc1
  have hp2Lt := str_payload_lt_max s2Obj hc2
  have hp1To : (BitVec.ofNat 64 (strPayload s1Obj).length).toNat = (strPayload s1Obj).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold strMaxCap at hp1Lt; omega)]
  have hp2To : (BitVec.ofNat 64 (strPayload s2Obj).length).toNat = (strPayload s2Obj).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold strMaxCap at hp2Lt; omega)]
  refine LeanQbe.T.wp_call_of_spec _ _ (hr2_cmp_byte_slices _ _ _ _ ?_)
  dsimp only [r2CmpByteSlicesSpec, vals, Tup.map, Arg.val]
  exact ⟨strPayload s1Obj, strPayload s2Obj,
    bytes (s2Obj.addr + 32#64) (strPayload s2Obj) ⋆ Rest,
    bytes (s1Obj.addr + 32#64) (strPayload s1Obj) ⋆ Rest,
    hp1To.symm, hp2To.symm,
    by framecalc using hm, by framecalc using hm,
    hcont⟩

/-- `Γ`-parametric WP soundness proof for `lcnf_string_cmp_op` against `lcnfStringCmpOpSpec`. -/
public theorem lcnf_string_cmp_op_wp (Γ : Env)
    (hr2_cmp_byte_slices : Γ.Has "r2_cmp_byte_slices" r2CmpByteSlicesSpec) :
    ∀ xs m Q X,
      lcnfStringCmpOpSpec xs m Q X → Func.wp Γ lcnf_string_cmp_op_body xs m Q X := by
  intro ⟨rt, op, s1, s2, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_string_cmp_op_body, lcnfStringCmpOpSpec] at hPre ⊢
  by_cases hop : op = 0#64 ∨ op = 1#64 ∨ op = 2#64
  · rw [ite_eq_left hop] at hPre
    have hnotGt2 : ¬ (2#64 : BitVec 64).toNat < op.toNat := by
      rcases hop with rfl | rfl | rfl <;> decide
    by_cases hs : s1 = s2
    · subst hs
      rw [ite_eq_left rfl] at hPre
      rcases hop with rfl | rfl | rfl <;> (sym => fsteps) <;>
        first
        | exact absurd ‹_› hnotGt2
        | exact absurd rfl ‹s1 ≠ s1›
        | simpa [strCmpOpVal, cmpByteSlices] using hPre
    · rw [ite_eq_right hs] at hPre
      rcases hPre with ⟨s1Obj, s2Obj, R, hs1Addr, hc1, hs2Addr, hc2, hm, hPost⟩
      subst hs1Addr; subst hs2Addr
      have hm1 : (lcnfObjMem s1Obj ⋆ lcnfObjMem s2Obj ⋆ R) m := hm
      have hm2 : (lcnfObjMem s2Obj ⋆ (lcnfObjMem s1Obj ⋆ R)) m := by framecalc using hm1
      have hmE2 := lcnfObjMem_string_elim hc2 hm2
      have hmE1 : (lcnfObjMem s1Obj ⋆
          (cell64 s2Obj.addr s2Obj.header ⋆
            cell64 (s2Obj.addr + 8#64) (BitVec.ofNat 64 ((strPayload s2Obj).length + 1)) ⋆
            cell64 (s2Obj.addr + 16#64) (BitVec.ofNat 64 s2Obj.cap) ⋆
            cell64 (s2Obj.addr + 24#64) (BitVec.ofNat 64 s2Obj.strLen) ⋆
            bytes (s2Obj.addr + 32#64) (strPayload s2Obj) ⋆
            bytes (s2Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s2Obj).length) [(0 : UInt8)] ⋆
            region (s2Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s2Obj).length + 1#64)
              (strAllocBytes s2Obj.cap - (32 + (strPayload s2Obj).length + 1)) ⋆ R)) m := by
        framecalc using hmE2
      have hmE := lcnfObjMem_string_elim hc1 hmE1
      clear hm hm1 hm2 hmE2 hmE1
      have hmC : (bytes (s1Obj.addr + 32#64) (strPayload s1Obj) ⋆
          bytes (s2Obj.addr + 32#64) (strPayload s2Obj) ⋆
          (cell64 s1Obj.addr s1Obj.header ⋆
            cell64 (s1Obj.addr + 8#64) (BitVec.ofNat 64 ((strPayload s1Obj).length + 1)) ⋆
            cell64 (s1Obj.addr + 16#64) (BitVec.ofNat 64 s1Obj.cap) ⋆
            cell64 (s1Obj.addr + 24#64) (BitVec.ofNat 64 s1Obj.strLen) ⋆
            bytes (s1Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s1Obj).length) [(0 : UInt8)] ⋆
            region (s1Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s1Obj).length + 1#64)
              (strAllocBytes s1Obj.cap - (32 + (strPayload s1Obj).length + 1)) ⋆
            cell64 s2Obj.addr s2Obj.header ⋆
            cell64 (s2Obj.addr + 8#64) (BitVec.ofNat 64 ((strPayload s2Obj).length + 1)) ⋆
            cell64 (s2Obj.addr + 16#64) (BitVec.ofNat 64 s2Obj.cap) ⋆
            cell64 (s2Obj.addr + 24#64) (BitVec.ofNat 64 s2Obj.strLen) ⋆
            bytes (s2Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s2Obj).length) [(0 : UInt8)] ⋆
            region (s2Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s2Obj).length + 1#64)
              (strAllocBytes s2Obj.cap - (32 + (strPayload s2Obj).length + 1)) ⋆ R)) m :=
        sep_cast hmE (by ac_rfl)
      clear hmE
      rcases hop with rfl | rfl | rfl
      · sym =>
          fsteps
          · tactic =>
              have hne : BitVec.ofNat 64 ((strPayload s1Obj).length + 1) - 1#64 ≠
                  BitVec.ofNat 64 ((strPayload s2Obj).length + 1) - 1#64 := ‹_›
              rw [show (1#64 : BitVec 64) = (1 : BitVec 64) from rfl,
                str_sz_sub1_eq s1Obj hc1, str_sz_sub1_eq s2Obj hc2] at hne
              have hneN : (strPayload s1Obj).length ≠ (strPayload s2Obj).length :=
                fun h => hne (by rw [h])
              have hcmpNe : cmpByteSlices (strPayload s1Obj) (strPayload s2Obj) ≠ 1#64 :=
                fun heq => hneN (cmpByteSlices_eq_one_len _ _ heq)
              simpa [strCmpOpVal, hcmpNe] using hPost
          · ftactic =>
              rw [str_sz_sub1_eq s1Obj hc1, str_sz_sub1_eq s2Obj hc2]
              refine cmp_call_bytes Γ hr2_cmp_byte_slices hc1 hc2 hmC ?_
              sym =>
                fsteps
                · tactic =>
                    have h1 : cmpByteSlices (strPayload s1Obj) (strPayload s2Obj) = 1#64 := ‹_›
                    simpa [strCmpOpVal, h1] using hPost
                · tactic =>
                    have hn1 : cmpByteSlices (strPayload s1Obj) (strPayload s2Obj) ≠ 1#64 := ‹_›
                    simpa [strCmpOpVal, hn1] using hPost
      · sym =>
          fsteps
          ftactic =>
            rw [str_sz_sub1_eq s1Obj hc1, str_sz_sub1_eq s2Obj hc2]
            refine cmp_call_bytes Γ hr2_cmp_byte_slices hc1 hc2 hmC ?_
            sym =>
              fsteps
              · tactic =>
                  have h0 : cmpByteSlices (strPayload s1Obj) (strPayload s2Obj) = 0#64 := ‹_›
                  simpa [strCmpOpVal, h0] using hPost
              · tactic =>
                  have hn0 : cmpByteSlices (strPayload s1Obj) (strPayload s2Obj) ≠ 0#64 := ‹_›
                  simpa [strCmpOpVal, hn0] using hPost
      · sym =>
          fsteps
          ftactic =>
            rw [str_sz_sub1_eq s1Obj hc1, str_sz_sub1_eq s2Obj hc2]
            refine cmp_call_bytes Γ hr2_cmp_byte_slices hc1 hc2 hmC ?_
            sym => fsteps
  · rw [ite_eq_right hop] at hPre
    have hgt2 : 2 < op.toNat := by
      have hn0 : op.toNat ≠ 0 := fun hn => hop (Or.inl (BitVec.eq_of_toNat_eq hn))
      have hn1 : op.toNat ≠ 1 := fun hn => hop (Or.inr (Or.inl (BitVec.eq_of_toNat_eq hn)))
      have hn2 : op.toNat ≠ 2 := fun hn => hop (Or.inr (Or.inr (BitVec.eq_of_toNat_eq hn)))
      omega
    (sym => fsteps) <;> first
      | exact hPre
      | exact absurd hgt2 ‹_›

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
