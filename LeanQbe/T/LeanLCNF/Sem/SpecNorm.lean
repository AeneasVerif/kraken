module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
public import LeanQbe.T.Logic.MemLemmas

/-!
# Runtime Spec Normalization (`G-R2`) for `LeanLCNF` Tier-H Semantics

Provides coercions between R1's canonical `natRep` and R2b's `NatInHeap` (`G-R2`) using only
`Runtime.Spec.*` and `Runtime.Proofs.Lib.BigNumMath` (zero `Runtime.Proofs.{Full,Containers}`
imports), so `Sem/HBase..Perceus*` elaborate in parallel with `Runtime/Proofs/*`.

The `rtC0CoreEnv` lifting lemmas (`G-R1`, `*Spec_le_rtC0CoreEnv`) live in `Sem/SpecNormEnv.lean`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open Std.ExtHashMap

theorem mpzLimbsVal_eq_limbsVal : ∀ xs : List (BitVec 64), mpzLimbsVal xs = limbsVal xs
  | [] => rfl
  | x :: xs => by
    unfold mpzLimbsVal
    simp only [List.foldr_cons, limbsVal_cons]
    congr 2
    exact mpzLimbsVal_eq_limbsVal xs

/-! ## Unified `Nat` Coercions (`natRep ↔ NatInHeap`, `G-R2`) -/

private theorem ofNat64_box_and1_ne {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 (2 * n + 1) &&& 1#64) ≠ 0#64 := by
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have hmod : (2 * n + 1) % 2 ^ 64 = 2 * n + 1 := Nat.mod_eq_of_lt (by omega)
  have hand : (BitVec.ofNat 64 (2 * n + 1) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, h1, Nat.and_one_is_mod, BitVec.toNat_ofNat, hmod]
    omega
  rw [hand]; decide

private theorem ofNat64_box_shr1 {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 (2 * n + 1) >>> 1).toNat = n := by
  have hmod : (2 * n + 1) % 2 ^ 64 = 2 * n + 1 := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hmod, Nat.shiftRight_eq_div_pow,
    show (2 ^ 1 : Nat) = 2 by decide]
  omega

theorem natRep_to_natInHeap_small {w : BitVec 64} {n : Nat} {objs : List LcnfObj}
    (hs : n < 2 ^ 63) (hrep : natRep w n objs) : NatInHeap w n objs := by
  have hw : w = BitVec.ofNat 64 (2 * n + 1) := by
    simpa [natRep, hs] using hrep
  subst hw
  rw [NatInHeap, ite_eq_left (ofNat64_box_and1_ne hs), ofNat64_box_shr1 hs]

theorem mpzNatCanon_to_mpzCanon {obj : LcnfObj} {n : Nat}
    (hc : mpzNatCanon obj n) (hcs0 : obj.csSz = 0) :
    MpzCanon obj ∧ mpzLimbsVal (obj.limbs.take obj.arrSize) = n := by
  rcases hc with ⟨hwf, htag, hoth, harr, _, _, _, hval, _⟩
  rcases hwf with ⟨h0, h8, hrc, _, _, _, _, _, _, hkind⟩
  simp only [htag, show mpzTag = 250 from rfl, closureTag, arrayTag, sarrayTag, stringTag] at hkind
  rcases hkind with ⟨hlcap, hcap, _⟩
  have harrcap : obj.arrSize ≤ obj.cap := by omega
  refine ⟨⟨h0, h8, hrc, hcs0, hoth, htag, hlcap, harrcap, hcap⟩, ?_⟩
  rw [harr, List.take_length, mpzLimbsVal_eq_limbsVal, hval]

theorem natRep_to_natInHeap {w : BitVec 64} {n : Nat} {objs : List LcnfObj}
    (hrep : natRep w n objs) (hcs0 : ∀ o ∈ objs, o.addr = w → o.csSz = 0) :
    NatInHeap w n objs := by
  by_cases hs : n < 2 ^ 63
  · exact natRep_to_natInHeap_small hs hrep
  · simp only [natRep, hs, ↓reduceIte] at hrep
    rcases hrep with ⟨hw0, obj, hmem, had, hc⟩
    have hnot : ¬ ((w &&& 1#64) ≠ 0#64) := fun h => h hw0
    rw [NatInHeap, ite_eq_right hnot]
    obtain ⟨hmc, hval⟩ := mpzNatCanon_to_mpzCanon hc (hcs0 obj hmem had)
    exact ⟨obj, hmem, had, hmc, hval.symm⟩

theorem natInHeap_to_natRep_small {w : BitVec 64} {n : Nat} {objs : List LcnfObj}
    (hodd : (w &&& 1#64) ≠ 0#64) (hnih : NatInHeap w n objs) : natRep w n objs := by
  rw [NatInHeap, ite_eq_left hodd] at hnih
  have hsh : n = w.toNat / 2 := by
    rw [hnih, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (2 ^ 1 : Nat) = 2 by decide]
  have hlt : n < 2 ^ 63 := by
    have := w.isLt
    omega
  have hmod : w.toNat % 2 = 1 := by
    by_cases hm : w.toNat % 2 = 1
    · exact hm
    · exfalso
      apply hodd
      apply BitVec.eq_of_getElem_eq
      intro i hi
      cases i with
      | zero =>
        simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_and, BitVec.toNat_ofNat,
          Nat.testBit_zero]
        have hm0 : w.toNat % 2 = 0 := by omega
        simp [hm0]
      | succ k =>
        simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_and, BitVec.toNat_ofNat]
        rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        have h1bit : (1 : Nat).testBit (k + 1) = false := by simp [Nat.testBit_succ]
        have h0bit : (0 : Nat).testBit (k + 1) = false := by simp
        simp [h1bit, h0bit]
  simp only [natRep, hlt, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem natInHeap_to_natRep {w : BitVec 64} {n : Nat} {objs : List LcnfObj}
    (hnih : NatInHeap w n objs)
    (hcanon : (w &&& 1#64) = 0#64 →
      ∃ obj ∈ objs, obj.addr = w ∧ MpzCanon obj ∧
        obj.arrSize = obj.limbs.length ∧ 1 ≤ obj.limbs.length ∧
        obj.limbs.getLast! ≠ 0#64 ∧ mpzLimbsVal obj.limbs = n ∧ 2 ^ 63 ≤ n) :
    natRep w n objs := by
  by_cases hodd : (w &&& 1#64) ≠ 0#64
  · exact natInHeap_to_natRep_small hodd hnih
  · have hw0 : (w &&& 1#64) = 0#64 := Decidable.not_not.mp hodd
    obtain ⟨obj, hmem, had, hmc, harr, hlen, hlast, hval, hge⟩ := hcanon hw0
    have hnot : ¬(n < 2 ^ 63) := Nat.not_lt.mpr hge
    simp only [natRep, hnot, ↓reduceIte]
    have hcapMax : obj.limbs.length ≤ mpzMaxLimbs := by
      have := hmc.2.2.2.2.2.2.1
      have := hmc.2.2.2.2.2.2.2.2
      unfold mpzMaxLimbs
      omega
    have hwf : obj.Wf := by
      rcases hmc with ⟨h0, h8, hrc, hcs, ho, htag, hl, hac, hcap⟩
      have htb : obj.totalBytes = 16 + 8 * obj.cap := by
        unfold LcnfObj.totalBytes; simp [htag, arrayTag, sarrayTag, stringTag, mpzTag]
      refine ⟨h0, h8, hrc, by omega, by omega, by rw [htag]; decide, ?_, ?_, ?_, ?_⟩
      · rw [htb]; unfold rtMinObjBytes; omega
      · rw [htb]; unfold rtMaxObjBytes; omega
      · rw [htb]; omega
      · simp [htag, closureTag, arrayTag, sarrayTag, stringTag, mpzTag]
        exact ⟨hl, hcap, by omega⟩
    refine ⟨hw0, obj, hmem, had, hwf, hmc.2.2.2.2.2.1, hmc.2.2.2.2.1,
      harr, hlen, hcapMax, hlast, ?_, hge⟩
    rw [← mpzLimbsVal_eq_limbsVal, hval]

end LeanQbe.T.LeanLCNF.Sem
