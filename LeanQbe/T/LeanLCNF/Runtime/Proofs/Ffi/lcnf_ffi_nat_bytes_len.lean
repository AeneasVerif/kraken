/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_nat_bytes_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_sentinel_byte_idx
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_ffi_nat_bytes_len` (`Runtime.Proofs.Ffi.lcnf_ffi_nat_bytes_len`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open LeanQbe.T.C0HeadStep
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local macro "ffi2_steps" : tactic =>
  `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_hsteps))
local macro "ffi2_call" h:ident : tactic =>
  `(tactic| (refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_); try c0_let_simp))

private theorem mpzMeta_shr32_of_obj (o : LcnfObj) (hcap : o.cap < 2 ^ 32)
    (harr : o.arrSize < 2 ^ 32) :
    (o.mpzMeta >>> 32) = BitVec.ofNat 64 o.arrSize := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  have hm : o.mpzMeta = BitVec.ofNat 64 o.cap ||| (BitVec.ofNat 64 o.arrSize <<< 32) := rfl
  rw [hm]
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat]
  by_cases hi32 : i < 32
  · have hcf : o.cap.testBit (32 + i) = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hcap (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [show i < 64 by omega, show 32 + i < 64 by omega, hcf]
  · have haf : o.arrSize.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le harr (Nat.pow_le_pow_right (by decide) (by omega)))
    have hnot : ¬ (32 + i < 64) := by omega
    by_cases hi64 : i < 64 <;> simp [hi64, haf, hnot]

private theorem sentinelByteIdx_le_8 (w : BitVec 64) : sentinelByteIdx w ≤ 8 := by
  unfold sentinelByteIdx
  split
  · decide
  · next hne =>
    have hnz : w.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
    have hlog : w.toNat.log2 < 64 := (Nat.log2_lt hnz).mpr w.isLt
    split <;> omega

private theorem sentinelByteIdx_tagged_iff {val : Nat} (hlt : val < 2 ^ 63) :
    let k := sentinelByteIdx (BitVec.ofNat 64 val)
    match bytesOfNatS val with
    | some bs => k < 8 ∧ k = bs.length
    | none => 8 ≤ k := by
  by_cases h0 : val = 0
  · subst h0
    simp [sentinelByteIdx, bytesOfNatS]
  · have hpos : 0 < val := Nat.pos_of_ne_zero h0
    have hbv : BitVec.ofNat 64 val ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact h0 this
    have hlogLt : val.log2 < 63 := (Nat.log2_lt h0).mpr hlt
    have htoNat : (BitVec.ofNat 64 val).toNat = val :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold sentinelByteIdx bytesOfNatS
    rw [ite_eq_right hbv, htoNat]
    by_cases hmod : val.log2 % 8 = 0
    · rw [ite_eq_left hmod, ite_eq_left ⟨hpos, hmod⟩]
      simp [natToBytesLE_length]
      omega
    · have hnot : ¬ (0 < val ∧ val.log2 % 8 = 0) := fun ⟨_, hm⟩ => hmod hm
      rw [ite_eq_right hmod, ite_eq_right hnot]
      omega

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_nat_bytes_len`. -/
public theorem lcnf_ffi_nat_bytes_len_wp (Γ : Env)
    (hSent : Γ.Has "lcnf_ffi_sentinel_byte_idx" ffiSentinelByteIdxSpec) :
    ∀ xs m Q X, ffiNatBytesLenSpec xs m Q X →
      Func.wp Γ lcnf_ffi_nat_bytes_len_body xs m Q X := by
  intro ⟨a, ⟨⟩⟩ m Q X ⟨val, objs, R, hrep, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_nat_bytes_len_body]
  by_cases hsmall : val < 2 ^ 63
  · rw [RtNatRep, ite_eq_left hsmall] at hrep
    subst hrep
    have hand1 : (BitVec.ofNat 64 (2 * val + 1) &&& 1#64) = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (1 : Nat) % 2 ^ 64 = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : 2 * val + 1 < 2 ^ 64)]
      change (2 * val + 1) &&& (2 ^ 1 - 1) = 1
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
      omega
    have hshr1 : (BitVec.ofNat 64 (2 * val + 1) >>> 1) = BitVec.ofNat 64 val := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, Nat.pow_one,
        Nat.mod_eq_of_lt (by omega : 2 * val + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : val < 2 ^ 64)]
      omega
    ffi2_steps
    ffi2_call hSent
    dsimp only [ffiSentinelByteIdxSpec, vals, Tup.map, Arg.val]
    rw [hshr1]
    have hspec := sentinelByteIdx_tagged_iff hsmall
    have hle8 := sentinelByteIdx_le_8 (BitVec.ofNat 64 val)
    cases hbs : bytesOfNatS val with
    | none =>
      rw [hbs] at hspec hPost
      dsimp only at hspec hPost
      ffi2_steps <;> first
        | exact hPost
        | (exfalso
           simp only [show (8 : BitVec 64).toNat = 8 from rfl] at *
           rw [Nat.mod_eq_of_lt (by omega : sentinelByteIdx (BitVec.ofNat 64 val) < 2 ^ 64)] at *
           omega)
    | some bs =>
      rw [hbs] at hspec hPost
      dsimp only at hspec hPost
      ffi2_steps <;> first
        | (rw [hspec.2]; exact hPost)
        | (exfalso
           simp only [show (8 : BitVec 64).toNat = 8 from rfl] at *
           rw [Nat.mod_eq_of_lt (by omega : sentinelByteIdx (BitVec.ofNat 64 val) < 2 ^ 64)] at *
           omega)
  · rw [RtNatRep, ite_eq_right hsmall] at hrep
    rcases hrep with ⟨heven, obj, hmem, haddr, hcanon⟩
    subst haddr
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
    rw [lcnfHeap_focus objs hidx] at hm
    have hwf := hcanon.1
    have htag : objs[idx].tag = mpzTag := hcanon.2.1
    have harrLen : objs[idx].arrSize = objs[idx].limbs.length := hcanon.2.2.2.1
    have hge1 : 1 ≤ objs[idx].limbs.length := hcanon.2.2.2.2.1
    have hleMax : objs[idx].limbs.length ≤ ffiMpzMaxLimbs := hcanon.2.2.2.2.2.1
    have hcap32 : objs[idx].cap < 2 ^ 32 := by
      have := hwf.2.2.2.2.2.2.2.2.2
      simp only [htag, mpzTag, closureTag, arrayTag, sarrayTag, stringTag,
        show (250 : Nat) ≠ 245 by decide, show (250 : Nat) ≠ 246 by decide,
        show (250 : Nat) ≠ 248 by decide, show (250 : Nat) ≠ 249 by decide, ↓reduceIte] at this
      have hcapMax : objs[idx].cap ≤ 33554429 := by rcases this with ⟨_, hc, _⟩; exact hc
      omega
    have harr32 : objs[idx].arrSize < 2 ^ 32 := by
      rw [harrLen]; unfold ffiMpzMaxLimbs at hleMax; omega
    have hmeta : (objs[idx].mpzMeta >>> 32) = BitVec.ofNat 64 objs[idx].limbs.length := by
      rw [← harrLen]; exact mpzMeta_shr32_of_obj objs[idx] hcap32 harr32
    have hlimLt : objs[idx].limbs.length < 2 ^ 64 := by unfold ffiMpzMaxLimbs at hleMax; omega
    have hne : objs[idx].limbs ≠ [] := fun h => by simp [h] at hge1
    have htopEq : objs[idx].limbs[objs[idx].limbs.length - 1]'(by omega) =
        objs[idx].limbs.getLast! := by
      rw [list_getLast!_eq_getLast _ hne, List.getLast_eq_getElem]
    have hspec := sentinelByteIdx_mpz_spec hcanon
    rw [lcnfObjMem_mpz_eq htag] at hm
    have hmeta' : objs[idx].mpzMeta >>> (OfNat.ofNat 32 : Nat) =
        BitVec.ofNat 64 objs[idx].limbs.length := hmeta
    have hdiv : objs[idx].mpzMeta.toNat / 2 ^ (OfNat.ofNat 32 : Nat) = objs[idx].limbs.length := by
      rw [show (OfNat.ofNat 32 : Nat) = 32 from rfl, ← Nat.shiftRight_eq_div_pow,
        ← BitVec.toNat_ushiftRight, hmeta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlimLt]
    have hdivLe :
        objs[idx].mpzMeta.toNat / 2 ^ (OfNat.ofNat 32 : Nat) ≤ (33554429 : BitVec 64).toNat := by
      rw [hdiv, show (33554429 : BitVec 64).toNat = 33554429 from rfl]
      unfold ffiMpzMaxLimbs at hleMax
      exact hleMax
    have hidxEq : ((objs[idx].mpzMeta >>> 32 - 1#64) * 8#64).toNat / 8 =
        objs[idx].limbs.length - 1 := by
      rw [hmeta]
      have hleBv : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 objs[idx].limbs.length := by
        rw [BitVec.le_def, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlimLt]
        exact hge1
      have hsub : (BitVec.ofNat 64 objs[idx].limbs.length - 1#64 : BitVec 64).toNat =
          objs[idx].limbs.length - 1 := by
        rw [BitVec.toNat_sub_of_le hleBv, show (1#64 : BitVec 64).toNat = 1 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlimLt]
      rw [BitVec.toNat_mul, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by unfold ffiMpzMaxLimbs at hleMax; omega)]
      omega
    sym =>
      fsteps
      ftactic =>
        ffi2_call hSent
        dsimp only [ffiSentinelByteIdxSpec, vals, Tup.map, Arg.val]
        simp only [hidxEq, htopEq]
        have hle8 := sentinelByteIdx_le_8 objs[idx].limbs.getLast!
        cases hbs : bytesOfNatS val with
        | none =>
          rw [hbs] at hPost
          dsimp only at hPost
          have hge8 : 8 ≤ sentinelByteIdx objs[idx].limbs.getLast! := by
            by_cases hlt : sentinelByteIdx objs[idx].limbs.getLast! < 8
            · obtain ⟨bs, hbs'⟩ := hspec.1.mp hlt
              rw [hbs] at hbs'; nomatch hbs'
            · omega
          have huge : (8 : BitVec 64).toNat ≤
              (BitVec.ofNat 64 (sentinelByteIdx objs[idx].limbs.getLast!)).toNat := by
            rw [show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : sentinelByteIdx objs[idx].limbs.getLast! < 2 ^ 64)]
            exact hge8
          sym => fsteps
        | some bs =>
          rw [hbs] at hPost
          dsimp only at hPost
          obtain ⟨hlt8, hlenEq⟩ := hspec.2 bs hbs
          have hlt64 : (BitVec.ofNat 64 (sentinelByteIdx objs[idx].limbs.getLast!)).toNat <
              (8 : BitVec 64).toNat := by
            rw [show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : sentinelByteIdx objs[idx].limbs.getLast! < 2 ^ 64)]
            exact hlt8
          have hsum : 8 * (BitVec.ofNat 64 objs[idx].limbs.length - 1) +
                BitVec.ofNat 64 (sentinelByteIdx objs[idx].limbs.getLast!) =
                BitVec.ofNat 64 bs.length := by
            apply BitVec.eq_of_toNat_eq
            have hsub : (BitVec.ofNat 64 objs[idx].limbs.length - 1 : BitVec 64).toNat =
                objs[idx].limbs.length - 1 := by
              have hleBv : (1 : BitVec 64) ≤ BitVec.ofNat 64 objs[idx].limbs.length := by
                rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlimLt]
                exact hge1
              rw [BitVec.toNat_sub_of_le hleBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlimLt]
              rfl
            have hbsLt : bs.length < 2 ^ 64 := by unfold ffiMpzMaxLimbs at hleMax; omega
            have hmulLt : 8 * (objs[idx].limbs.length - 1) < 2 ^ 64 := by
              unfold ffiMpzMaxLimbs at hleMax; omega
            rw [BitVec.toNat_add, BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
              hsub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : sentinelByteIdx objs[idx].limbs.getLast! < 2 ^ 64),
              Nat.mod_eq_of_lt hbsLt, Nat.mod_eq_of_lt hmulLt]
            change (8 * (objs[idx].limbs.length - 1) +
              sentinelByteIdx objs[idx].limbs.getLast!) % 2 ^ 64 = bs.length
            rw [hlenEq, Nat.mod_eq_of_lt hbsLt]
          sym =>
            fsteps
            ftactic =>
              rw [hmeta', hsum]
              exact hPost

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
