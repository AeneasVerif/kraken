/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional & DOIT CT Proofs for `bssl_store_u64_be`

Proves `bssl_store_u64_be_wp` against `Spec.Crypto.Mem.bsslStoreU64BeSpec`, plus
`bssl_store_u64_be_ct_frame`, `bssl_store_u64_be_ct` (`Func.IsCTRo`), and
`bssl_store_u64_be_nonvacuous`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- `bssl_store_u64_be(p, v)` writes `encodeU64BE v.toNat` into `region p 8`. -/
public theorem bssl_store_u64_be_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslStoreU64BeSpec a m Q X → Func.wpRoInd ro Γ Ψ bssl_store_u64_be_body a m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨bs, hbsL, hm0⟩ := region_sep_elim hm; clear hm
  unfold Func.wpRoInd bssl_store_u64_be_body
  sym => fsteps; tactic =>
    refine sep_eq_target (by framecalc) ?_; fold_pk
    have h8 := write_8_eq bs 0
      (((v >>> 56) &&& 255#64).setWidth 8) (((v >>> 48) &&& 255#64).setWidth 8)
      (((v >>> 40) &&& 255#64).setWidth 8) (((v >>> 32) &&& 255#64).setWidth 8)
      (((v >>> 24) &&& 255#64).setWidth 8) (((v >>> 16) &&& 255#64).setWidth 8)
      (((v >>> 8) &&& 255#64).setWidth 8) ((v &&& 255#64).setWidth 8) (by omega)
    simp only [List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (by omega : bs.length ≤ 8), List.append_nil] at h8
    rw [h8, bv_byte_shr_and v 56 (by decide), bv_byte_shr_and v 48 (by decide),
      bv_byte_shr_and v 40 (by decide), bv_byte_shr_and v 32 (by decide),
      bv_byte_shr_and v 24 (by decide), bv_byte_shr_and v 16 (by decide),
      bv_byte_shr_and v 8 (by decide), bv_low_byte v (by decide)]; rfl

/-- Frame-preserving `ObsSem.ct` spec for `bssl_store_u64_be(p, v)`. -/
public theorem bssl_store_u64_be_ct_frame (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) (p v : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (tr₀ : LeakTrace) (hlen : bs.length = 8)
    (hm : (Eq (bs.At p) ⋆ R) m) (Q : PostG LeakTrace [])
    (hQ : ∀ (bs' : List UInt8) m', bs'.length = 8 → (Eq (bs'.At p) ⋆ R) m' →
      Q () m' (tr₀ ++ storeU64BeLeak p)) :
    Func.wpGenRo ro ObsSem.ct Γ Ψ bssl_store_u64_be_body (p, v, ()) m tr₀ Q
      (fun _ _ _ _ _ => False) := by
  dsimp only [Func.wpGenRo, bssl_store_u64_be_body, wpGenRo, ObsSem.ct, Op.wp, op1, op2,
    OpCode.wp, OpCode.isDoitSafe, vals, Arg.val, lift1, lift2, i8, i32, i64, Ty.hasFloat]
  simp only [Bool.not_false, true_and]
  let sb := fun k b8 bs' m' hl' hlt hm' => store_byte_off p bs' 8 k b8 R m' hl' hlt (by decide) hm'
  have h0 := sb 0 (((v >>> 56) &&& 255#64).setWidth 8) bs m hlen (by omega) hm
  have h1 := sb 1 (((v >>> 48) &&& 255#64).setWidth 8) _ _ (by simp [hlen]) (by omega) h0.2
  have h2 := sb 2 (((v >>> 40) &&& 255#64).setWidth 8) _ _ (by simp [hlen]) (by omega) h1.2
  have h3 := sb 3 (((v >>> 32) &&& 255#64).setWidth 8) _ _ (by simp [hlen]) (by omega) h2.2
  have h4 := sb 4 (((v >>> 24) &&& 255#64).setWidth 8) _ _ (by simp [hlen]) (by omega) h3.2
  have h5 := sb 5 (((v >>> 16) &&& 255#64).setWidth 8) _ _ (by simp [hlen]) (by omega) h4.2
  have h6 := sb 6 (((v >>> 8) &&& 255#64).setWidth 8) _ _ (by simp [hlen]) (by omega) h5.2
  have h7 := sb 7 ((v &&& 255#64).setWidth 8) _ _ (by simp [hlen]) (by omega) h6.2
  have ha : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 ∧
      BitVec.signExtend 64 (1 : BitVec 32) = 1#64 ∧ BitVec.signExtend 64 (2 : BitVec 32) = 2#64 ∧
      BitVec.signExtend 64 (3 : BitVec 32) = 3#64 ∧ BitVec.signExtend 64 (4 : BitVec 32) = 4#64 ∧
      BitVec.signExtend 64 (5 : BitVec 32) = 5#64 ∧ BitVec.signExtend 64 (6 : BitVec 32) = 6#64 ∧
      BitVec.signExtend 64 (7 : BitVec 32) = 7#64 := by decide
  rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2]
  refine ⟨h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, ?_⟩
  simpa [storeU64BeLeak, i8, List.append_assoc] using hQ _ _ (by simp [hlen]) h7.2

/-- `bssl_store_u64_be(p, v)` satisfies `Func.IsCTRo`: trace depends ONLY on `p`. -/
public theorem bssl_store_u64_be_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ bssl_store_u64_be_body
      (Pub := BitVec 64) (Sec := BitVec 64 × List UInt8 × Mem 64)
      (fun p sec => (p, sec.1, ())) (fun _ sec => sec.2.2)
      (fun p sec => sec.2.1.length = 8 ∧ (Eq (sec.2.1.At p) ⋆ fun _ => True) sec.2.2)
      storeU64BeLeak :=
  fun p ⟨v, bs, m⟩ tr₀ ⟨hl, hm⟩ =>
    bssl_store_u64_be_ct_frame ro Γ Ψ p v bs (fun _ => True) m tr₀ hl hm _ (fun _ _ _ _ => rfl)

/-- Non-vacuous witness: `bssl_store_u64_be` encodes `0x0102030405060708#64` big-endian. -/
public theorem bssl_store_u64_be_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    Func.wpRoInd ro Γ Ψ bssl_store_u64_be_body (0x20000#64, 0x0102030405060708#64, ())
      ((List.replicate 8 (0 : UInt8)).At 0x20000#64)
      (fun () m' => m' = ([1, 2, 3, 4, 5, 6, 7, 8] : List UInt8).At 0x20000#64)
      (fun _ _ _ _ => False) := by
  refine bssl_store_u64_be_wp ro Γ Ψ _ _ _ _
    ⟨emp, by rw [sep_emp]; exact ⟨List.replicate 8 0, rfl, rfl⟩,
      fun m' hm' => by simp only [sep_emp, encodeU64BE] at hm'; exact hm'.symm⟩

#assert_std3 bssl_store_u64_be_wp
#assert_std3 bssl_store_u64_be_ct_frame
#assert_std3 bssl_store_u64_be_ct
#assert_std3 bssl_store_u64_be_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
