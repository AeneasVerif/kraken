/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0FfiPilot
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.lcnf_c0_xor_ba
public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.c0_xor_bytes
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_wrap_ok
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_ba_ptr
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_get_end
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_carve_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_restore_scratch
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FfiPilot
import LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot.Basic
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# WP Soundness Proof for `lcnf_c0_xor_ba` (`Runtime.Proofs.FfiPilot.lcnf_c0_xor_ba`)

Proves `lcnf_c0_xor_ba_wp` for `lcnf_c0_xor_ba.body` against `pilotXorBASpec`
(`Γ`-parametric, `set_option framecalc.check true`, zero `public section`, zero legacy or hub
imports).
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

local macro "fp_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hfast))
local macro "fp_straight" : tactic =>
  `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hstraight))
local macro "fp_call " h:ident : tactic =>
  `(tactic| refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_))

/-- WP soundness proof for `lcnf_c0_xor_ba` against `pilotXorBASpec`. -/
public theorem lcnf_c0_xor_ba_wp (Γ : Env)
    (hBaLen : Γ.Has "lcnf_ffi_ba_len" ffiBaLenSpec)
    (hBaWrapOk : Γ.Has "lcnf_ffi_ba_wrap_ok" ffiBaWrapOkSpec)
    (hBaPtr : Γ.Has "lcnf_ffi_ba_ptr" ffiBaPtrSpec)
    (hGetEnd : Γ.Has "lcnf_ffi_get_end" ffiGetEndSpec)
    (hCarve : Γ.Has "lcnf_ffi_carve_scratch" ffiCarveScratchSpec)
    (hXor : Γ.Has "c0_xor_bytes" c0XorBytesSpec)
    (hRestore : Γ.Has "lcnf_ffi_restore_scratch" ffiRestoreScratchSpec) :
    ∀ xs m Q X, pilotXorBASpec xs m Q X → Func.wp Γ lcnf_c0_xor_ba.body xs m Q X := by
  intro ⟨rt, ba, key, ⟨⟩⟩ m Q X ⟨st, baObj, R, haddr, hcanon, hfit, hm, hPost⟩
  dsimp only [Func.wp, lcnf_c0_xor_ba, lcnf_c0_xor_ba_body]
  subst haddr
  let len := baObj.scalarData.length
  let outData := baObj.scalarData.map (· ^^^ UInt8.ofNat key.toNat)
  have hbaMax : len ≤ ffiBaMaxCap := ba_len_le_max hcanon
  have hlt56 : len ≤ 0x00ffffffffffffff := by unfold ffiBaMaxCap at hbaMax; omega
  fp_steps
  fp_call hBaLen
  dsimp only [ffiBaLenSpec, vals, Tup.map, Arg.val]
  refine ⟨baObj, rtC0Inv rt st ⋆ R, rfl, hcanon, sep_ac hm, ?_⟩
  by_cases hzero : len = 0
  · have hlenBv0 : BitVec.ofNat 64 len = 0#64 := by simp [hzero]
    rw [hlenBv0]
    fp_steps
    · fp_call hBaWrapOk
      dsimp only [ffiBaWrapOkSpec, vals, Tup.map, Arg.val]
      refine ⟨st, [], lcnfObjMem baObj ⋆ R, rfl, ?_, ?_⟩
      · rw [bytes_nil_eq, Std.ExtHashMap.sep_emp]
        exact sep_ac hm
      · have hzeroOk : (0 ≤ ffiBaMaxCap ∧ baAllocBytes 0 + 16 ≤ st.rem) ↔
            pilotXorBaOk st len := by
          simp [pilotXorBaOk, hzero]
        rw [show (0 : BitVec 64).toNat = 0 from rfl]
        simp only [bytes_nil_eq, Std.ExtHashMap.sep_emp]
        by_cases hok : pilotXorBaOk st len
        · rw [ite_eq_left hok] at hPost
          rw [ite_eq_left (hzeroOk.mpr hok)]
          intro p baNew st' m1 hp0 hp8 hba0 hba8 hpres hle hrem hbC hokC hm1
          have hnil : outData = [] := by
            have h0 : baObj.scalarData = [] := List.eq_nil_of_length_eq_zero hzero
            simp [outData, h0]
          have hlen0 : baObj.scalarData.length = 0 := hzero
          rw [hlen0] at hPost
          have hm1' : (rtC0Inv rt st' ⋆
              lcnfObjMem (mkFfiResOkObj p baNew) ⋆
              lcnfObjMem (mkBaObj baNew 1#32 0 outData) ⋆
              lcnfObjMem baObj ⋆ R) m1 := by
            rw [hnil]
            exact sep_ac hm1
          have hbC' : BaCanon (mkBaObj baNew 1#32 0 outData) := by rw [hnil]; exact hbC
          exact hPost p baNew st' m1 hp0 hp8 hba0 hba8 hpres.toExceptEnd hpres.2.2.2.1.symm
            hle hrem hbC' hokC hm1'
        · rw [ite_eq_right hok] at hPost
          rw [ite_eq_right (fun h => hok (hzeroOk.mp h))]
          exact hPost st m (RtC0State.PreservesMetaExceptEnd.refl st) rfl rfl hm
    · exfalso; exact (by assumption : (0#64 : BitVec 64) ≠ 0#64) rfl
  · have hlenPos : 0 < len := Nat.pos_of_ne_zero hzero
    have hlenBvNz : BitVec.ofNat 64 len ≠ 0#64 := fun h => by
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
        show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
      omega
    fp_steps
    · exfalso; exact hlenBvNz (by assumption)
    · fp_call hBaPtr
      dsimp only [ffiBaPtrSpec, vals, Tup.map, Arg.val]
      fp_steps
      fp_call hGetEnd
      dsimp only [ffiGetEndSpec, vals, Tup.map, Arg.val]
      refine ⟨st, lcnfObjMem baObj ⋆ R, sep_ac hm, ?_⟩
      fp_steps
      fp_call hCarve
      dsimp only [ffiCarveScratchSpec, vals, Tup.map, Arg.val]
      refine ⟨st, lcnfObjMem baObj ⋆ R, sep_ac hm, ?_⟩
      by_cases hcarve : ffiCarveOk st (BitVec.ofNat 64 len)
      · rw [dite_eq_left hcarve]
        intro m1 hwptrNz hwptrMod hwcapGe hpresEnd hmidEnd hm1
        have hwprops := ffiCarveWptr_props hcarve
        let wptr := ffiCarveWptr st (BitVec.ofNat 64 len)
        let wend := ffiCarveWend st.hdr.s_end
        let wcap := ffiCarveWcap (BitVec.ofNat 64 len)
        let tailPad := st.hdr.s_end.toNat - wend.toNat
        let stCarved := st.withEnd wptr hwprops.2.2.2.2.1
        have hhi : (BitVec.ofNat 64 len).toNat ≤ 2 ^ 64 - 8 := hcarve.2.1
        have hwcapBv := ffiCarveWcap_bv_eq hhi
        have hwcapLt : wcap < 2 ^ 64 := hwprops.2.2.1
        have hlenLeWcap : len ≤ wcap := by
          have hc := hwcapGe
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at hc
        have hwcapLeEnd : wcap ≤ wend.toNat := Nat.le_trans hcarve.2.2.2 (Nat.sub_le _ _)
        have hwptrNat : wptr.toNat = wend.toNat - wcap := hwprops.2.2.2.1
        have hwfit : wptr.toNat + wcap < 2 ^ 64 := by
          have := wend.isLt; omega
        have hinFit : (baObj.addr + 24#64).toNat + len < 2 ^ 64 := by
          rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
            Nat.mod_eq_of_lt (by omega : baObj.addr.toNat + 24 < 2 ^ 64)]
          exact hfit
        have hKeyExt : (BitVec.setWidth 64 key).toNat = key.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans key.isLt (by decide))]
        fp_steps
        · exfalso; exact hwptrNz (by assumption)
        rw [show (7 : BitVec 64) = 7#64 from rfl,
          show (18446744073709551608 : BitVec 64) = 0xfffffffffffffff8#64 from rfl, hwcapBv]
        fp_call hXor
        dsimp only [c0XorBytesSpec, vals, Tup.map, Arg.val]
        have hnotBad : ¬ ((BitVec.ofNat 64 len).toNat > 0x00ffffffffffffff ∨
            (BitVec.ofNat 64 len).toNat > (BitVec.ofNat 64 wcap).toNat ∨
            (baObj.addr + 24#64).toNat + (BitVec.ofNat 64 len).toNat ≥ 2 ^ 64 ∨
            wptr.toNat + (BitVec.ofNat 64 wcap).toNat ≥ 2 ^ 64) := by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
            Nat.mod_eq_of_lt hwcapLt]
          omega
        rw [ite_eq_right (by decide), ite_eq_right hnotBad]
        let xorFrame := rtC0Inv rt stCarved ⋆ region wend tailPad ⋆ R
        have hm1Obj : (lcnfObjMem baObj ⋆ (region wptr wcap ⋆ xorFrame)) m1 := by
          dsimp only [xorFrame, wptr, wend, wcap, tailPad, stCarved, len]
          exact sep_ac hm1
        have hm1Split : (bytes (baObj.addr + 24#64) baObj.scalarData ⋆
            region wptr (BitVec.ofNat 64 wcap).toNat ⋆
            (baObjShell baObj ⋆ xorFrame)) m1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwcapLt]
          exact sep_ac (baObj_payload_split hcanon (R := region wptr wcap ⋆ xorFrame) hm1Obj)
        refine ⟨baObj.scalarData, baObjShell baObj ⋆ xorFrame,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], hm1Split, fun m2 hm2 => ?_⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwcapLt,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at hm2
        have hm2Obj : (lcnfObjMem baObj ⋆
            (bytes wptr outData ⋆ region (wptr + BitVec.ofNat 64 len) (wcap - len) ⋆
              xorFrame)) m2 := by
          have hm2' : (bytes (baObj.addr + 24#64) baObj.scalarData ⋆ (baObjShell baObj ⋆
              (bytes wptr outData ⋆ region (wptr + BitVec.ofNat 64 len) (wcap - len) ⋆
                xorFrame))) m2 := by
            dsimp only [wptr, len] at hm2 ⊢
            try rw [BitVec.add_comm (BitVec.ofNat 64 baObj.scalarData.length)
              (ffiCarveWptr st (BitVec.ofNat 64 baObj.scalarData.length))] at hm2
            simpa only [outData, hKeyExt] using sep_ac hm2
          exact baObj_payload_merge hcanon hm2'
        fp_straight
        dsimp only [len] at hlt56
        rw [bv64_len_shr56_eq_zero baObj.scalarData.length hlt56,
          show (72057594037927935 : BitVec 64) = 0x00ffffffffffffff#64 from rfl,
          bv64_len_and_mask56_eq baObj.scalarData.length hlt56]
        fp_steps
        · exfalso; exact (by assumption : (0#64 : BitVec 64) ≠ 0#64) rfl
        · fp_call hBaWrapOk
          dsimp only [ffiBaWrapOkSpec, vals, Tup.map, Arg.val]
          let scratchRest := region (wptr + BitVec.ofNat 64 len) (wcap - len) ⋆
            region wend tailPad ⋆ lcnfObjMem baObj ⋆ R
          have hm2Wrap : (rtC0Inv rt stCarved ⋆ bytes wptr outData ⋆ scratchRest) m2 := by
            dsimp only [scratchRest]
            dsimp only [xorFrame] at hm2Obj
            exact sep_ac hm2Obj
          refine ⟨stCarved, outData, scratchRest,
            by rw [List.length_map, BitVec.toNat_ofNat,
                 Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)],
            hm2Wrap, ?_⟩
          have hwrapOkIff : ((BitVec.ofNat 64 len).toNat ≤ ffiBaMaxCap ∧
                baAllocBytes (BitVec.ofNat 64 len).toNat + 16 ≤ stCarved.rem) ↔
                pilotXorBaOk st len := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
            rw [ffiCarve_stCarved_rem hcarve, pilotXorBaOk, ite_eq_right hzero]
            constructor
            · intro h; exact ⟨h.1, hcarve, h.2⟩
            · intro h; exact ⟨h.1, h.2.2⟩
          by_cases hok : pilotXorBaOk st len
          · rw [ite_eq_left (hwrapOkIff.mpr hok)]
            rw [ite_eq_left hok] at hPost
            intro p baNew stMid m3 hp0 hp8 hba0 hba8 hpresM hleM hremM hbC hokC hm3
            fp_steps
            let okTail := lcnfObjMem (mkFfiResOkObj p baNew) ⋆
              lcnfObjMem (mkBaObj baNew 1#32 (BitVec.ofNat 64 len).toNat outData) ⋆
              lcnfObjMem baObj ⋆ R
            have hm3Reg : (rtC0Inv rt stMid ⋆ region wptr wcap ⋆
                region wend tailPad ⋆ okTail) m3 := by
              have h3a : (bytes wptr outData ⋆
                  region (wptr + BitVec.ofNat 64 len) (wcap - len) ⋆
                  (rtC0Inv rt stMid ⋆ region wend tailPad ⋆ okTail)) m3 := by
                dsimp only [scratchRest, okTail] at hm3 ⊢
                exact sep_ac hm3
              have h3r := restore_xor_scratch_region
                (by rw [List.length_map]) hlenLeWcap (by omega) h3a
              exact sep_ac h3r
            fp_call hRestore
            dsimp only [ffiRestoreScratchSpec, vals, Tup.map, Arg.val]
            have hmidEndM : stMid.hdr.s_end = wptr := by
              rw [← hpresM.2.2.2.1]; exact hmidEnd
            have hm3Reg' : (rtC0Inv rt stMid ⋆ region wptr wcap ⋆
                region wend tailPad ⋆ okTail) m3 := hm3Reg
            refine ⟨stMid, wptr, wend, wcap, tailPad, okTail,
              hmidEndM, hwprops.2.2.2.2.2.2.2.2,
              ffiCarve_wptr_add_wcap hcarve, ffiCarve_wend_add_tail st,
              sep_cast hm3Reg' (by ac_rfl), fun stRestored m4 hpresR hendR hremR hm4 => ?_⟩
            fp_steps
            have hremC : stCarved.rem + wcap + tailPad = st.rem := ffiCarve_rem_reclaim hcarve
            have hlenEq : (BitVec.ofNat 64 len).toNat = len := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
            have hremLe : stRestored.rem ≤ st.rem := by omega
            have hremLo : st.rem - (baAllocBytes len + 16) ≤ stRestored.rem := by
              rw [hlenEq] at hremM; omega
            rw [hlenEq] at hbC
            have hm4Out : (rtC0Inv rt stRestored ⋆ lcnfObjMem (mkFfiResOkObj p baNew) ⋆
                lcnfObjMem (mkBaObj baNew 1#32 len outData) ⋆ lcnfObjMem baObj ⋆ R) m4 := by
              dsimp only [okTail] at hm4
              rw [hlenEq] at hm4
              exact sep_ac hm4
            exact hPost p baNew stRestored m4 hp0 hp8 hba0 hba8
              (hpresEnd.trans (hpresM.toExceptEnd.trans hpresR)) hendR hremLe hremLo
              hbC hokC hm4Out
          · rw [ite_eq_right (fun h => hok (hwrapOkIff.mp h))]
            rw [ite_eq_right hok] at hPost
            fp_steps
            have hm2Reg : (rtC0Inv rt stCarved ⋆ region wptr wcap ⋆
                region wend tailPad ⋆ lcnfObjMem baObj ⋆ R) m2 := by
              have h2a : (bytes wptr outData ⋆
                  region (wptr + BitVec.ofNat 64 len) (wcap - len) ⋆
                  (rtC0Inv rt stCarved ⋆ region wend tailPad ⋆
                    lcnfObjMem baObj ⋆ R)) m2 := by
                dsimp only [scratchRest] at hm2Wrap
                exact sep_ac hm2Wrap
              exact sep_ac (restore_xor_scratch_region (wcap := wcap) (len := len)
                (by rw [List.length_map]) hlenLeWcap (by omega) h2a)
            fp_call hRestore
            dsimp only [ffiRestoreScratchSpec, vals, Tup.map, Arg.val]
            have hm2Reg' : (rtC0Inv rt stCarved ⋆ region wptr wcap ⋆
                region wend tailPad ⋆ lcnfObjMem baObj ⋆ R) m2 := hm2Reg
            refine ⟨stCarved, wptr, wend, wcap, tailPad,
              lcnfObjMem baObj ⋆ R, hmidEnd, hwprops.2.2.2.2.2.2.2.2,
              ffiCarve_wptr_add_wcap hcarve, ffiCarve_wend_add_tail st,
              sep_cast hm2Reg' (by ac_rfl), fun stRestored m3 hpresR hendR hremR hm3 => ?_⟩
            fp_steps
            have hremC : stCarved.rem + wcap + tailPad = st.rem := ffiCarve_rem_reclaim hcarve
            have hremEq : stRestored.rem = st.rem := by omega
            exact hPost stRestored m3 (hpresEnd.trans hpresR) hendR hremEq (sep_ac hm3)
      · rw [dite_eq_right hcarve]
        have hnotOk : ¬ pilotXorBaOk st len := fun h => by
          rw [pilotXorBaOk, ite_eq_right hzero] at h
          exact hcarve h.2.1
        rw [ite_eq_right hnotOk] at hPost
        fp_steps
        · exact hPost st m (RtC0State.PreservesMetaExceptEnd.refl st) rfl rfl hm
        · exfalso; exact (by assumption : (0#64 : BitVec 64) ≠ 0#64) rfl

end LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot
