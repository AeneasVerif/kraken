/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_s_to_ba
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_bytes_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_bytes_ptr
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_wrap_ok
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_ffi_nat_s_to_ba` (`Runtime.Proofs.Ffi.lcnf_ffi_nat_s_to_ba`)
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

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_s_to_ba`. -/
public theorem lcnf_ffi_nat_s_to_ba_wp (Γ : Env)
    (hNatBytesLen : Γ.Has "lcnf_ffi_nat_bytes_len" ffiNatBytesLenSpec)
    (hNatBytesPtr : Γ.Has "lcnf_ffi_nat_bytes_ptr" ffiNatBytesPtrSpec)
    (hBaWrapOk : Γ.Has "lcnf_ffi_ba_wrap_ok" ffiBaWrapOkSpec) :
    ∀ xs m Q X, ffiNatSToBaSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_s_to_ba_body xs m Q X := by
  intro ⟨rt, a, ⟨⟩⟩ m Q X ⟨st, scr, scrLimbs, val, objs, R, hcapLt, hrep, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_nat_s_to_ba_body]
  change LeanQbe.T.wp _ _ _ _ _
  refine wp_call_of_spec _ _ (hNatBytesLen _ _ _ _ ?_)
  dsimp only [ffiNatBytesLenSpec, vals, Tup.map, Arg.val]
  refine ⟨val, objs,
    rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrLimbs ⋆ R,
    hrep, by framecalc [-FC.cell64_eq_bytes], ?_⟩
  cases hbs : bytesOfNatS val with
  | none =>
    rw [hbs] at hPost
    dsimp only at hPost ⊢
    sym =>
      fsteps
      all_goals ftactic =>
        first
          | exact hPost
          | (exfalso
             have hc : ffiInvalidLen ≠ 18446744073709551615 := by assumption
             exact hc rfl)
  | some bs =>
    rw [hbs] at hPost
    dsimp only at hPost ⊢
    have hnatEq : natOfBytesS bs = val := natOfBytesS_of_bytesOfNatS hbs
    have hbsMax : bs.length ≤ ffiNatMaxBytes := by
      by_cases hsmall : val < 2 ^ 63
      · have := (natOfBytesS_lt_2p63_iff bs).mp (by rwa [hnatEq])
        unfold ffiNatMaxBytes; omega
      · rw [RtNatRep, ite_eq_right hsmall] at hrep
        rcases hrep with ⟨_, obj, _, _, hcanon⟩
        rw [← hnatEq] at hcanon
        have hlimbs := (mpzNatCanon_natOfBytesS_bytesN8 hcanon).2.1
        have hmax := hcanon.2.2.2.2.2.1
        unfold natSLimbCount ffiMpzMaxLimbs ffiNatMaxBytes at *
        omega
    have hbsNeInv : BitVec.ofNat 64 bs.length ≠ (18446744073709551615 : BitVec 64) := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ffiNatMaxBytes at hbsMax; omega),
        show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 from by decide] at this
      unfold ffiNatMaxBytes at hbsMax
      omega
    sym =>
      fsteps
      all_goals ftactic =>
        first
          | (exfalso; exact hbsNeInv (by assumption))
          | (refine wp_call_of_spec _ _ (hNatBytesPtr _ _ _ _ ?_)
             dsimp only [ffiNatBytesPtrSpec, vals, Tup.map, Arg.val]
             by_cases hsmall : val < 2 ^ 63
             · have hle7 : bs.length ≤ 7 := (natOfBytesS_lt_2p63_iff bs).mp (by rwa [hnatEq])
               rw [RtNatRep, ite_eq_left hsmall] at hrep
               have hand1 : (a &&& 1#64) = 1#64 := by
                 rw [hrep]; apply BitVec.eq_of_toNat_eq; simp [Nat.and_one_is_mod]
               have hodd : (a &&& 1#64) ≠ 0#64 := by rw [hand1]; decide
               have hshr1 : (a >>> 1) = BitVec.ofNat 64 (natOfBytesS bs) := by
                 rw [hrep, hnatEq]
                 apply BitVec.eq_of_toNat_eq
                 rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                   Nat.shiftRight_eq_div_pow, Nat.pow_one,
                   Nat.mod_eq_of_lt (by omega : 2 * val + 1 < 2 ^ 64),
                   Nat.mod_eq_of_lt (by omega : val < 2 ^ 64)]
                 omega
               rw [ite_eq_left hodd]
               refine ⟨scr, scrLimbs, rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R, hcapLt,
                 by framecalc [-FC.cell64_eq_bytes], ?_⟩
               by_cases hmiss : scr = 0#64 ∨ scrLimbs.length = 0
               · have hcond : bs.length ≤ 7 ∧ (scr = 0#64 ∨ scrLimbs.length = 0) := ⟨hle7, hmiss⟩
                 rw [ite_eq_left hmiss]
                 rw [ite_eq_left hcond] at hPost
                 sym =>
                   fsteps
                   all_goals ftactic =>
                     first
                       | exact hPost
                       | (exfalso; c0_grind)
               · have hscrNz : scr ≠ 0#64 := fun h => hmiss (Or.inl h)
                 have hlenPos : 0 < scrLimbs.length := Nat.pos_of_ne_zero fun h => hmiss (Or.inr h)
                 have hnotCond : ¬ (bs.length ≤ 7 ∧ (scr = 0#64 ∨ scrLimbs.length = 0)) :=
                   fun h => hmiss h.2
                 rw [ite_eq_right hmiss]
                 rw [ite_eq_right hnotCond] at hPost
                 intro m1 hm1
                 rw [hshr1] at hm1
                 rw [ite_eq_left hle7] at hPost
                 sym =>
                   fsteps
                   all_goals ftactic =>
                     first
                       | (exfalso; c0_grind)
                       | (rcases scrLimbs with _ | ⟨_, tl⟩
                          · simp at hlenPos
                          · simp only [List.set_cons_zero] at hm1 hPost
                            have hcellSplit := taggedNat_natOfBytesS_cell64_split scr hle7
                            refine wp_call_of_spec _ _ (hBaWrapOk _ _ _ _ ?_)
                            dsimp only [ffiBaWrapOkSpec, vals, Tup.map, Arg.val]
                            let frame' : Mem 64 → Prop :=
                              bytes (scr + BitVec.ofNat 64 bs.length)
                                ([1] ++ List.replicate (7 - bs.length) 0) ⋆
                              array64 (scr + 8#64) tl ⋆ cell64 (rt + 33672#64) scr ⋆
                              cell64 (rt + 33680#64) (BitVec.ofNat 64 (tl.length + 1)) ⋆
                              lcnfHeap objs ⋆ R
                            have hbsToNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            refine ⟨st, bs, frame', hbsToNat.symm,
                              (by rw [array64_cons, hcellSplit] at hm1
                                  dsimp only [frame']; framecalc [-FC.cell64_eq_bytes]), ?_⟩
                            rw [hbsToNat]
                            by_cases hfit :
                                bs.length ≤ ffiBaMaxCap ∧ baAllocBytes bs.length + 16 ≤ st.rem
                            · rw [ite_eq_left hfit] at hPost ⊢
                              intro p ba st' m2 hp0 hp8 hba0 hba8 hpr hremLe hremLo
                                hbaCan hokCan hm2
                              exact hPost p ba st' m2 hp0 hp8 hba0 hba8 hpr hremLe hremLo
                                hbaCan hokCan
                                (by rw [array64_cons, hcellSplit]; dsimp only [frame'] at hm2
                                    framecalc [-FC.cell64_eq_bytes])
                            · rw [ite_eq_right hfit] at hPost ⊢
                              exact hPost m1 (by framecalc [-FC.cell64_eq_bytes]))
             · have hge8 : 8 ≤ bs.length := Nat.le_of_not_lt fun hlt =>
                 hsmall (by rw [← hnatEq]; exact natOfBytesS_lt_2p63 (by omega))
               have hnotLe7 : ¬ bs.length ≤ 7 := by omega
               have hnotCond : ¬ (bs.length ≤ 7 ∧ (scr = 0#64 ∨ scrLimbs.length = 0)) :=
                 fun h => hnotLe7 h.1
               rw [RtNatRep, ite_eq_right hsmall] at hrep
               rcases hrep with ⟨heven, obj, hmem, haddr, hcanon⟩
               subst haddr
               have hnotOdd : ¬ (obj.addr &&& 1#64) ≠ 0#64 := fun h => h heven
               rw [ite_eq_right hnotOdd]
               rw [ite_eq_right hnotCond] at hPost
               rw [ite_eq_right hnotLe7] at hPost
               sym =>
                 fsteps
                 all_goals ftactic =>
                   first
                     | (exfalso; c0_grind)
                     | (obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
                        have hcanonS : RtMpzNatCanon objs[idx] (natOfBytesS bs) := hnatEq ▸ hcanon
                        let tailBytes : Mem 64 → Prop :=
                          bytes (objs[idx].addr + 16#64 + BitVec.ofNat 64 bs.length)
                            ([1] ++ List.replicate (8 * objs[idx].limbs.length - bs.length - 1) 0)
                        refine wp_call_of_spec _ _ (hBaWrapOk _ _ _ _ ?_)
                        dsimp only [ffiBaWrapOkSpec, vals, Tup.map, Arg.val]
                        let frame' : Mem 64 → Prop :=
                          tailBytes ⋆ cell64 objs[idx].addr objs[idx].header ⋆
                          cell64 (objs[idx].addr + 8#64) objs[idx].mpzMeta ⋆
                          lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1)) ⋆
                          cell64 (rt + 33672#64) scr ⋆
                          cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                          array64 scr scrLimbs ⋆ R
                        have hbsToNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
                          rw [BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by unfold ffiNatMaxBytes at hbsMax; omega)]
                        refine ⟨st, bs, frame', hbsToNat.symm,
                          (by rw [lcnfHeap_focus objs hidx, lcnfObjMem_mpz_eq hcanonS.2.1,
                                mpzNatCanon_natOfBytesS_split hcanonS] at hm
                              dsimp only [frame', tailBytes]; framecalc [-FC.cell64_eq_bytes]), ?_⟩
                        rw [hbsToNat]
                        by_cases hfit :
                            bs.length ≤ ffiBaMaxCap ∧ baAllocBytes bs.length + 16 ≤ st.rem
                        · rw [ite_eq_left hfit] at hPost ⊢
                          intro p ba st' m2 hp0 hp8 hba0 hba8 hpr hremLe hremLo hbaCan hokCan hm2
                          exact hPost p ba st' m2 hp0 hp8 hba0 hba8 hpr hremLe hremLo hbaCan hokCan
                            (by rw [lcnfHeap_focus objs hidx, lcnfObjMem_mpz_eq hcanonS.2.1,
                                  mpzNatCanon_natOfBytesS_split hcanonS]
                                dsimp only [frame', tailBytes] at hm2
                                framecalc [-FC.cell64_eq_bytes])
                        · rw [ite_eq_right hfit] at hPost ⊢
                          exact hPost m hm))

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
