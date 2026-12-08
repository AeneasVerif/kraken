/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Validate
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proofs: Certificate Node & Step Validators (`HelpersValidate3`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the two `CERT`
structural loop validators in `Sundance/Check/Validate.lean`:
- `sc_validate_cert_nodes`
- `sc_validate_steps`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.Validate
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

private theorem rd32Bv64_and_65535_toNat' (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off &&& 65535#64).toNat = (rd32Bs bs off).toUInt16.toNat := by
  rw [BitVec.toNat_and, rd32Bv64_toNat, show (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  exact (UInt32.toNat_toUInt16 (rd32Bs bs off)).symm

private theorem rd32Bv64_shr16_toNat' (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off >>> (16 : BitVec 64)).toNat = ((rd32Bs bs off) >>> 16).toUInt16.toNat := by
  have hlt : (rd32Bs bs off).toNat < 2 ^ 32 := rd32Bs_toNat_lt bs off
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, rd32Bv64_toNat,
      show (16 : BitVec 64).toNat = 16 from rfl, Nat.shiftRight_eq_div_pow,
      UInt32.toNat_toUInt16, UInt32.toNat_shiftRight]
  have h1 : (rd32Bs bs off).toNat >>> ((16 : UInt32).toNat % 32) =
      (rd32Bs bs off).toNat / 2 ^ 16 := by
    rw [show (16 : UInt32).toNat % 32 = 16 by decide, Nat.shiftRight_eq_div_pow]
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem rd32Bs_eq_noneId_of_bv' (bs : List UInt8) (off : Nat)
    (h : rd32Bv64 bs off = 0xFFFFFFFF#64) : rd32Bs bs off = noneId := by
  have ht := congrArg BitVec.toNat h
  rw [rd32Bv64_toNat] at ht
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simpa [noneId] using ht

private theorem cn_ar_eq {bs : List UInt8} {m roff v : Nat} (hm : m = roff + 8)
    (hv : v < 2 ^ 64) (h1 : rd32Bv64 bs m >>> (16 : BitVec 64) = BitVec.ofNat 64 v) :
    ((rd32Bs bs (roff + 8)) >>> 16).toUInt16.toNat = v := by
  have h := congrArg BitVec.toNat h1
  rw [rd32Bv64_shr16_toNat', hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h
  exact h

private theorem cn_op_eq {bs : List UInt8} {m roff v : Nat} (hm : m = roff + 8)
    (hv : v < 2 ^ 64) (h1 : rd32Bv64 bs m &&& 65535#64 = BitVec.ofNat 64 v) :
    (rd32Bs bs (roff + 8)).toUInt16.toNat = v := by
  have h := congrArg BitVec.toNat h1
  rw [rd32Bv64_and_65535_toNat', hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h
  exact h

private theorem cn_sum_le {bs : List UInt8} {m0 m4 roff totP totPm : Nat}
    (hm0 : m0 = roff) (hm4 : m4 = roff + 4) (htot : totPm = totP) (htotLt : totP < 2 ^ 60)
    (h0 : ¬ totPm < (rd32Bv64 bs m0).toNat)
    (h1 : ¬ (2 ^ 64 - (rd32Bv64 bs m0).toNat + totPm) % 2 ^ 64 < (rd32Bv64 bs m4).toNat) :
    (rd32Bs bs roff).toNat + (rd32Bs bs (roff + 4)).toNat ≤ totP := by
  rw [htot, hm0, rd32Bv64_toNat] at h0 h1
  rw [hm4, rd32Bv64_toNat] at h1
  have hsub : (2 ^ 64 - (rd32Bs bs roff).toNat + totP) % 2 ^ 64 =
      totP - (rd32Bs bs roff).toNat := by omega
  rw [hsub] at h1; omega

private theorem cn_ar_ne {bs : List UInt8} {m roff v : Nat} (hm : m = roff + 8)
    (hv : v < 2 ^ 64) (h1 : ¬ rd32Bv64 bs m >>> (16 : BitVec 64) = BitVec.ofNat 64 v) :
    ((rd32Bs bs (roff + 8)) >>> 16).toUInt16.toNat ≠ v := by
  intro heq; apply h1; apply BitVec.eq_of_toNat_eq
  rw [rd32Bv64_shr16_toNat', hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]; exact heq

private theorem cn_op_ne {bs : List UInt8} {m roff v : Nat} (hm : m = roff + 8)
    (hv : v < 2 ^ 64) (h1 : ¬ rd32Bv64 bs m &&& 65535#64 = BitVec.ofNat 64 v) :
    (rd32Bs bs (roff + 8)).toUInt16.toNat ≠ v := by
  intro heq; apply h1; apply BitVec.eq_of_toNat_eq
  rw [rd32Bv64_and_65535_toNat', hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]; exact heq

private theorem wp_skip_join {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {J1 : Cont []} {entry : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ (J : Cont []), (∀ xs m', J1 xs m' → J xs m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => .jump J1 ()) .nil) entry) m :=
  wp_join_group J1 (fun _ _ _ hj => hj) h

private def certReadPool (probBs certBs : List UInt8) (ppOff pxOff nPPool pidx : Nat) : Nat :=
  if pidx < nPPool then (rd32Bs probBs (ppOff + 4 * pidx)).toNat
  else (rd32Bs certBs (pxOff + 4 * (pidx - nPPool))).toNat

/-- Reusable WP proof for the ternary `(pidx < n_ppool) ? sc_rd32(prob_ptr, pp + 4*pidx) :
sc_rd32(cert_ptr, px + 4*(pidx - n_ppool))` followed by `if (cid >= gid) return 0; J ()`. -/
private theorem wp_cert_read_pool_lt {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {probPtr certPtr ppOff pxOff nPPool pidx gid : BitVec 64}
    {probBs certBs : List UInt8} {R : Mem 64 → Prop} {ml : Mem 64}
    {nPx : Nat} {J : Cont []}
    (hm : (bytes probPtr probBs ⋆ bytes certPtr certBs ⋆ R) ml)
    (hp60 : probBs.length < 2 ^ 60) (hc60 : certBs.length < 2 ^ 60)
    (hppFit : ppOff.toNat + 4 * nPPool.toNat ≤ probBs.length)
    (hpxFit : pxOff.toNat + 4 * nPx ≤ certBs.length)
    (hpidxLt : pidx.toNat < nPPool.toNat + nPx)
    (hret0 : Q (0#64, ()) ml)
    (hcont : certReadPool probBs certBs ppOff.toNat pxOff.toNat nPPool.toNat pidx.toNat <
        gid.toNat → J () ml) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _ => .cons (fun ⟨cid, ⟨⟩⟩ =>
          .let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var cid, Arg.var gid, ()))
            fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) (.jump J ())) .nil)
        (fun ⟨Jc, ⟨⟩⟩ =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var pidx, Arg.var nPPool, ()))
            fun ⟨c, ⟨⟩⟩ =>
              .jnz (Arg.var c)
                (.let_ (Op.mk (.mul i64) (Arg.var pidx, Arg.imm 4, ())) fun ⟨o, ⟨⟩⟩ =>
                  .let_ (Op.mk (.add i64) (Arg.var ppOff, Arg.var o, ())) fun ⟨a, ⟨⟩⟩ =>
                    .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                      (Arg.var probPtr, Arg.var a, ()) fun ⟨v, ⟨⟩⟩ => .jump Jc (Arg.var v, ()))
                (.let_ (Op.mk (.sub i64) (Arg.var pidx, Arg.var nPPool, ())) fun ⟨d, ⟨⟩⟩ =>
                  .let_ (Op.mk (.mul i64) (Arg.var d, Arg.imm 4, ())) fun ⟨o, ⟨⟩⟩ =>
                    .let_ (Op.mk (.add i64) (Arg.var pxOff, Arg.var o, ())) fun ⟨a, ⟨⟩⟩ =>
                      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                        (Arg.var certPtr, Arg.var a, ()) fun ⟨v, ⟨⟩⟩ =>
                          .jump Jc (Arg.var v, ())))) ml := by
  refine wp_join_group
    (fun (cid, ()) m1 => m1 = ml ∧
      cid.toNat = certReadPool probBs certBs ppOff.toNat pxOff.toNat nPPool.toNat pidx.toNat)
    (fun _ (cid, ()) m1 ⟨hm1, hcd⟩ => ?_) (fun Jc hJc => ?_)
  · subst m1
    dsimp only [Blocks.get]
    sym =>
      fsteps
      tactic => bv_omega
  · sym =>
      fsteps_nogrp
      · fcall hRd32
        fsteps
        tactic =>
          have hltP : pidx.toNat < nPPool.toNat := by bv_omega
          have hoff : (ppOff + pidx * 4).toNat = ppOff.toNat + 4 * pidx.toNat := by bv_omega
          refine ⟨rfl, ?_⟩
          rw [hoff, rd32Bv64_toNat]
          simp only [certReadPool, hltP, ↓reduceIte]
      · fcall hRd32
        fsteps
        tactic =>
          have hgeP : ¬ pidx.toNat < nPPool.toNat := by bv_omega
          have hoff : (pxOff + (pidx - nPPool) * 4).toNat =
              pxOff.toNat + 4 * (pidx.toNat - nPPool.toNat) := by bv_omega
          refine ⟨rfl, ?_⟩
          rw [hoff, rd32Bv64_toNat]
          simp only [certReadPool, hgeP, ↓reduceIte]

/-- Reusable WP proof for `while (k < a1) { pidx = a0 + k; cid = readPool(pidx);
if (cid >= gid) return 0; k = k + 1; }` starting from `k0` (`0` for pooled, `1` for symApp). -/
private theorem wp_cert_pool_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {probPtr certPtr ppOff pxOff nPPool a0Bv a1Bv gid k0 : BitVec 64}
    {probBs certBs : List UInt8} {R : Mem 64 → Prop} {ml : Mem 64}
    {nPx : Nat} {J : Cont []}
    (hm : (bytes probPtr probBs ⋆ bytes certPtr certBs ⋆ R) ml)
    (hp60 : probBs.length < 2 ^ 60) (hc60 : certBs.length < 2 ^ 60)
    (hppFit : ppOff.toNat + 4 * nPPool.toNat ≤ probBs.length)
    (hpxFit : pxOff.toNat + 4 * nPx ≤ certBs.length)
    (hsumLe : a0Bv.toNat + a1Bv.toNat ≤ nPPool.toNat + nPx)
    (_hk0Le : k0.toNat ≤ 1)
    (hret0 : Q (0#64, ()) ml)
    (hdone : (∀ t, k0.toNat ≤ t → t < a1Bv.toNat →
      certReadPool probBs certBs ppOff.toNat pxOff.toNat nPPool.toNat (a0Bv.toNat + t) <
        gid.toNat) → J () ml) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun ⟨Jl, ⟨⟩⟩ => .cons (fun ⟨k, ⟨⟩⟩ =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var k, Arg.var a1Bv, ()))
            fun ⟨c, ⟨⟩⟩ =>
              .jnz (Arg.var c)
                (.let_ (Op.mk (.add i64) (Arg.var a0Bv, Arg.var k, ())) fun ⟨pidx, ⟨⟩⟩ =>
                  .group (sig := [[i64]])
                    (fun _ => .cons (fun ⟨cid, ⟨⟩⟩ =>
                      .let_ (Op.mk (.cmp .uge i64 .bool (by decide))
                        (Arg.var cid, Arg.var gid, ())) fun ⟨c2, ⟨⟩⟩ =>
                        .jnz (Arg.var c2) (.ret (Arg.imm 0, ()))
                          (.let_ (Op.mk (.add i64) (Arg.var k, Arg.imm 1, ()))
                            fun ⟨k1, ⟨⟩⟩ => .jump Jl (Arg.var k1, ()))) .nil)
                    (fun ⟨Jc, ⟨⟩⟩ =>
                      .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
                        (Arg.var pidx, Arg.var nPPool, ())) fun ⟨c3, ⟨⟩⟩ =>
                        .jnz (Arg.var c3)
                          (.let_ (Op.mk (.mul i64) (Arg.var pidx, Arg.imm 4, ())) fun ⟨o, ⟨⟩⟩ =>
                            .let_ (Op.mk (.add i64) (Arg.var ppOff, Arg.var o, ())) fun ⟨a, ⟨⟩⟩ =>
                              .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                (Arg.var probPtr, Arg.var a, ()) fun ⟨v, ⟨⟩⟩ =>
                                  .jump Jc (Arg.var v, ()))
                          (.let_ (Op.mk (.sub i64) (Arg.var pidx, Arg.var nPPool, ()))
                            fun ⟨d, ⟨⟩⟩ =>
                            .let_ (Op.mk (.mul i64) (Arg.var d, Arg.imm 4, ())) fun ⟨o, ⟨⟩⟩ =>
                              .let_ (Op.mk (.add i64) (Arg.var pxOff, Arg.var o, ()))
                                fun ⟨a, ⟨⟩⟩ =>
                                .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                  (Arg.var certPtr, Arg.var a, ()) fun ⟨v, ⟨⟩⟩ =>
                                    .jump Jc (Arg.var v, ()))))
                (.jump J ())) .nil)
        (fun ⟨Jl, ⟨⟩⟩ => .jump Jl (Arg.var k0, ()))) ml := by
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) m1 => m1 = ml ∧ k0.toNat ≤ k.toNat ∧
      (a1Bv.toNat < k0.toNat ∨ k.toNat ≤ a1Bv.toNat) ∧
      ∀ t, k0.toNat ≤ t → t < k.toNat →
        certReadPool probBs certBs ppOff.toNat pxOff.toNat nPPool.toNat (a0Bv.toNat + t) <
          gid.toNat)
    (fun (k, ()) _ => a1Bv.toNat - k.toNat)
    (fun Jl hJl => ?_) (fun Jl (k, ()) m1 hi ih => ?_)
  · sym =>
      fsteps
      tactic =>
        refine ⟨rfl, Nat.le_refl _, ?_, fun _ h1 h2 => by omega⟩
        by_cases hlt : a1Bv.toNat < k0.toNat
        · exact Or.inl hlt
        · exact Or.inr (by omega)
  · rcases hi with ⟨rfl, hkge, hkle, hkprev⟩
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hkLt : k.toNat < a1Bv.toNat := by bv_omega
          have hpidx : (a0Bv + k).toNat = a0Bv.toNat + k.toNat := by bv_omega
          refine wp_join_group
            (fun (cid, ()) m2 => m2 = m1 ∧
              cid.toNat = certReadPool probBs certBs ppOff.toNat pxOff.toNat nPPool.toNat
                (a0Bv.toNat + k.toNat))
            (fun _ (cid, ()) m2 ⟨hm2, hcd⟩ => ?_) (fun Jc hJc => ?_)
          · subst m2
            dsimp only [Blocks.get]
            sym =>
              fsteps
              · tactic => bv_omega
              · tactic =>
                  have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                  have hlt : certReadPool probBs certBs ppOff.toNat pxOff.toNat nPPool.toNat
                      (a0Bv.toNat + k.toNat) < gid.toNat := by bv_omega
                  refine ⟨rfl, by omega, Or.inr (by omega), fun t ht1 ht => ?_⟩
                  rw [hk1] at ht
                  by_cases htk : t < k.toNat
                  · exact hkprev t ht1 htk
                  · have hteq : t = k.toNat := by omega
                    subst hteq; exact hlt
          · sym =>
              fsteps_nogrp
              · fcall hRd32
                fsteps
                tactic =>
                  have hltP : a0Bv.toNat + k.toNat < nPPool.toNat := by bv_omega
                  have hoff : (ppOff + (a0Bv + k) * 4).toNat =
                      ppOff.toNat + 4 * (a0Bv.toNat + k.toNat) := by bv_omega
                  refine ⟨rfl, ?_⟩
                  rw [hoff, rd32Bv64_toNat]
                  simp only [certReadPool, hltP, ↓reduceIte]
              · fcall hRd32
                fsteps
                tactic =>
                  have hgeP : ¬ a0Bv.toNat + k.toNat < nPPool.toNat := by bv_omega
                  have hoff : (pxOff + (a0Bv + k - nPPool) * 4).toNat =
                      pxOff.toNat + 4 * (a0Bv.toNat + k.toNat - nPPool.toNat) := by bv_omega
                  refine ⟨rfl, ?_⟩
                  rw [hoff, rd32Bv64_toNat]
                  simp only [certReadPool, hgeP, ↓reduceIte]
      · tactic =>
          have hge : a1Bv.toNat ≤ k.toNat := by bv_omega
          exact fun t ht1 ht => hkprev t ht1 (by omega)

/-- `sc_validate_cert_nodes` satisfies `scValidateCertNodesSpec`. -/
theorem sc_validate_cert_nodes_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hOp : Γ.Has "sc_is_valid_node_op" scIsValidNodeOpSpec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec) :
    ∀ xs m Q X, scValidateCertNodesSpec xs m Q X →
      Func.wp Γ sc_validate_cert_nodes_body xs m Q X := by
  rintro ⟨probPtr, certPtr, nPNodes, nPPool, totSorts, ⟨⟩⟩ mem Q X
    ⟨probBs, certBs, R, hm, hp64, hc64, hp60, hc60, hCNx, hCPx,
     hppFit, hnxFit, hpxFit, hnpMax, hnppMax, htsMax, hQ⟩
  unfold Func.wp sc_validate_cert_nodes_body
  let ph := probHdrFromBs probBs
  let ch := certHdrFromBs certBs
  have hCNx : ch.nNodesX.toNat ≤ 0x4000000 := hCNx
  have hCPx : ch.nPoolX.toNat ≤ 0x4000000 := hCPx
  have hppFit : ph.layout.poolOff + 4 * nPPool.toNat ≤ probBs.length := hppFit
  have hnxFit : ch.layout.nodeXOff + 16 * ch.nNodesX.toNat ≤ certBs.length := hnxFit
  have hpxFit : ch.layout.poolXOff + 4 * ch.nPoolX.toNat ≤ certBs.length := hpxFit
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    · tactic => exact Or.inr rfl
    · tactic =>
        intro _ j hj
        have h0 : (rd32Bv64 certBs 16).toNat = 0 := by
          have h1 : rd32Bv64 certBs 16 = 0#64 := by assumption
          rw [h1]; rfl
        rw [rd32Bv64_toNat] at h0
        change j < (rd32Bs certBs 16).toNat at hj
        omega
    · fcall hRd32
      fsteps_nogrp
      fcall hCertSec
      fsteps_nogrp
      fcall hCertSec
      fsteps_nogrp
      fcall hProbSec
      fsteps_nogrp
      ftactic =>
        have hnx_off0 : (BitVec.ofNat 64
            (certSecOff (certHdrFromBs certBs).layout (2 : BitVec 64).toNat)).toNat =
            ch.layout.nodeXOff := by
          change (BitVec.ofNat 64 ch.layout.nodeXOff).toNat = ch.layout.nodeXOff
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hpx_off0 : (BitVec.ofNat 64
            (certSecOff (certHdrFromBs certBs).layout (3 : BitVec 64).toNat)).toNat =
            ch.layout.poolXOff := by
          change (BitVec.ofNat 64 ch.layout.poolXOff).toNat = ch.layout.poolXOff
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hpp_off0 : (BitVec.ofNat 64
            (probSecOff (probHdrFromBs probBs).layout (3 : BitVec 64).toNat)).toNat =
            ph.layout.poolOff := by
          change (BitVec.ofNat 64 ph.layout.poolOff).toNat = ph.layout.poolOff
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hnx_eq0 : (rd32Bv64 certBs (16 : BitVec 64).toNat).toNat = ch.nNodesX.toNat :=
          rd32Bv64_toNat certBs 16
        have hpx_eq0 : (rd32Bv64 certBs (20 : BitVec 64).toNat).toNat = ch.nPoolX.toNat :=
          rd32Bv64_toNat certBs 20
        generalize hnx_bv :
          BitVec.ofNat 64 (certSecOff (certHdrFromBs certBs).layout (2 : BitVec 64).toNat) = nxOff
        generalize hpx_bv :
          BitVec.ofNat 64 (certSecOff (certHdrFromBs certBs).layout (3 : BitVec 64).toNat) = pxOff
        generalize hpp_bv :
          BitVec.ofNat 64 (probSecOff (probHdrFromBs probBs).layout (3 : BitVec 64).toNat) = ppOff
        generalize hnx_v : rd32Bv64 certBs (16 : BitVec 64).toNat = nNx
        generalize hpx_v : rd32Bv64 certBs (20 : BitVec 64).toNat = nPx
        rw [hnx_bv] at hnx_off0; rw [hpx_bv] at hpx_off0; rw [hpp_bv] at hpp_off0
        rw [hnx_v] at hnx_eq0; rw [hpx_v] at hpx_eq0
        clear hnx_bv hpx_bv hpp_bv hnx_v hpx_v hp64 hc64
        refine wp_loop_inv (ts := [i64])
          (fun (j, ()) ml =>
            ml = mem ∧ j.toNat ≤ ch.nNodesX.toNat ∧
            CertNodesWireValid probBs certBs ch.layout.nodeXOff ch.layout.poolXOff
              ph.layout.poolOff nPNodes.toNat nPPool.toNat j.toNat ch.nPoolX.toNat totSorts.toNat)
          (fun (j, ()) _ => ch.nNodesX.toNat - j.toNat)
          (fun J hJ => ?_) (fun J (j, ()) ml hi ih => ?_)
        · sym =>
            fsteps
            tactic => exact ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
        · rcases hi with ⟨rfl, hjle, hprev⟩
          sym =>
            fsteps_nogrp
            · fcall hRd32
              fsteps_nogrp
              fcall hRd32
              fsteps_nogrp
              fcall hRd32
              fsteps_nogrp
              fcall hRd32
              fsteps_nogrp
              · tactic => exact Or.inl rfl
              · tactic => exact fun h => absurd h (by decide)
              · fcall hOp
                fsteps_nogrp
                · tactic => exact Or.inl rfl
                · tactic => exact fun h => absurd h (by decide)
                · tactic => exact Or.inl rfl
                · tactic => exact fun h => absurd h (by decide)
                · ftactic =>
                    have hjLt : j.toNat < ch.nNodesX.toNat := by bv_omega
                    have hr0 : (nxOff + j * 16).toNat = ch.layout.nodeXOff + 16 * j.toNat :=
                      by bv_omega
                    have hr4 : (nxOff + j * 16 + 4).toNat =
                        ch.layout.nodeXOff + 16 * j.toNat + 4 := by bv_omega
                    have hr8 : (nxOff + j * 16 + 8).toNat =
                        ch.layout.nodeXOff + 16 * j.toNat + 8 := by bv_omega
                    have hm8 : (nxOff.toNat + j.toNat * (16 : BitVec 64).toNat +
                        (8 : BitVec 64).toNat) % 2 ^ 64 =
                        ch.layout.nodeXOff + 16 * j.toNat + 8 := by bv_omega
                    have hm12 : (nxOff.toNat + j.toNat * (16 : BitVec 64).toNat +
                        (12 : BitVec 64).toNat) % 2 ^ 64 =
                        ch.layout.nodeXOff + 16 * j.toNat + 12 := by bv_omega
                    let roff := ch.layout.nodeXOff + 16 * j.toNat
                    let a0 := (rd32Bs certBs roff).toNat
                    let a1 := (rd32Bs certBs (roff + 4)).toNat
                    let w2 := rd32Bs certBs (roff + 8)
                    let op := w2.toUInt16.toNat
                    let ar := (w2 >>> 16).toUInt16.toNat
                    let sid := (rd32Bs certBs (roff + 12)).toNat
                    have ha0_eq : (rd32Bv64 certBs (nxOff + j * 16).toNat).toNat = a0 := by
                      rw [hr0, rd32Bv64_toNat]
                    have ha1_eq : (rd32Bv64 certBs (nxOff + j * 16 + 4).toNat).toNat = a1 := by
                      rw [hr4, rd32Bv64_toNat]
                    have hop_eq : (rd32Bv64 certBs (nxOff + j * 16 + 8).toNat &&&
                        65535#64).toNat = op := by
                      rw [rd32Bv64_and_65535_toNat', hr8]
                    have har_eq : (rd32Bv64 certBs (nxOff + j * 16 + 8).toNat >>>
                        (16 : BitVec 64)).toNat = ar := by
                      rw [rd32Bv64_shr16_toNat', hr8]
                    have harLe : ar ≤ 6 := by
                      have h1 : ¬ (6 : BitVec 64).toNat <
                          (rd32Bv64 certBs ((nxOff.toNat + j.toNat * (16 : BitVec 64).toNat +
                            (8 : BitVec 64).toNat) % 2 ^ 64) >>> (16 : BitVec 64)).toNat :=
                        by assumption
                      rw [rd32Bv64_shr16_toNat', hm8] at h1
                      have h6 : (6 : BitVec 64).toNat = 6 := rfl; rw [h6] at h1
                      dsimp only [ar, w2, roff]; omega
                    have hopOk : scValidNodeOp op = true := by
                      have h1 : ¬ (if scValidNodeOp (rd32Bv64 certBs ((nxOff.toNat +
                          j.toNat * (16 : BitVec 64).toNat + (8 : BitVec 64).toNat) % 2 ^ 64) &&&
                          65535#64).toNat then 1#64 else 0#64) = 0#64 := by assumption
                      rw [rd32Bv64_and_65535_toNat', hm8] at h1
                      cases hc : scValidNodeOp op
                      · rw [hc] at h1; exact absurd rfl h1
                      · rfl
                    have hsidLt : sid < totSorts.toNat := by
                      have h1 : ¬ totSorts.toNat ≤
                          (rd32Bv64 certBs ((nxOff.toNat + j.toNat * (16 : BitVec 64).toNat +
                            (12 : BitVec 64).toNat) % 2 ^ 64)).toNat := by assumption
                      rw [hm12, rd32Bv64_toNat] at h1
                      dsimp only [sid, roff]; omega
                    have hret0 : Q (0#64, ()) ml :=
                      hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
                    generalize ha0_bv : rd32Bv64 certBs (nxOff + j * 16).toNat = a0Bv
                    generalize ha1_bv : rd32Bv64 certBs (nxOff + j * 16 + 4).toNat = a1Bv
                    generalize hw2_bv : rd32Bv64 certBs (nxOff + j * 16 + 8).toNat = w2Bv
                    rw [ha0_bv] at ha0_eq; rw [ha1_bv] at ha1_eq
                    rw [hw2_bv] at hop_eq har_eq
                    clear ha0_bv ha1_bv hw2_bv hr0 hr4 hr8 hm8 hm12
                    refine wp_join_group
                      (fun _ m1 => m1 = ml ∧
                        (ar = 1 → a0 < nPNodes.toNat + j.toNat) ∧
                        (ar = 2 → a0 < nPNodes.toNat + j.toNat ∧ a1 < nPNodes.toNat + j.toNat) ∧
                        (ar = 3 → a0 + a1 ≤ nPPool.toNat + ch.nPoolX.toNat ∧
                          ((op = 0x00A0 ∨ op = 0x00A1) →
                            0 < a1 → certReadPool probBs certBs ph.layout.poolOff ch.layout.poolXOff
                              nPPool.toNat (a0 + a1 - 1) < nPNodes.toNat + j.toNat) ∧
                          ((op ≠ 0x00A0 ∧ op ≠ 0x00A1) →
                            ∀ k < a1, certReadPool probBs certBs ph.layout.poolOff
                              ch.layout.poolXOff nPPool.toNat (a0 + k) < nPNodes.toNat + j.toNat)) ∧
                        (ar = 6 → a0 + a1 ≤ nPPool.toNat + ch.nPoolX.toNat ∧
                          ∀ k, 1 ≤ k → k < a1 → certReadPool probBs certBs ph.layout.poolOff
                            ch.layout.poolXOff nPPool.toNat (a0 + k) < nPNodes.toNat + j.toNat))
                      (fun _ _ m1 ⟨hm1, h1, h2, h3, h6⟩ => ?_) (fun J1 hJ1 => ?_)
                    · subst m1
                      sym =>
                        fsteps
                        · tactic => bv_omega
                        · tactic =>
                            have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                            refine ⟨rfl, by omega, fun k hk => ?_⟩
                            rw [hj1] at hk
                            by_cases hkj : k < j.toNat
                            · exact hprev k hkj
                            · have hkeq : k = j.toNat := by omega
                              subst hkeq
                              exact ⟨harLe, hopOk, hsidLt, h1, h2, h3, h6⟩
                    · sym =>
                        fsteps_nogrp
                        · tactic => exact hret0
                        · tactic =>
                            have har1 : ar = 1 := by
                              have h1 : w2Bv >>> (16 : BitVec 64) = 1#64 := by assumption
                              rw [← har_eq, h1]; rfl
                            exact ⟨rfl, fun _ => by bv_omega, fun h => by omega,
                              fun h => by omega, fun h => by omega⟩
                        · ftactic =>
                            refine wp_skip_join fun J2 hJ2 => ?_
                            sym =>
                              fsteps_nogrp
                              · tactic => exact hret0
                              · tactic => exact hret0
                              · tactic =>
                                  have har2 : ar = 2 := by
                                    have h1 : w2Bv >>> (16 : BitVec 64) = 2#64 := by assumption
                                    rw [← har_eq, h1]; rfl
                                  exact ⟨rfl, fun h => by omega,
                                    fun _ => ⟨by bv_omega, by bv_omega⟩,
                                    fun h => by omega, fun h => by omega⟩
                              · ftactic =>
                                  refine wp_skip_join fun J3 hJ3 => ?_
                                  sym =>
                                    fsteps_nogrp
                                    · tactic => exact hret0
                                    · tactic => exact hret0
                                    · ftactic =>
                                        have har3 : ar = 3 := by
                                          have h1 : w2Bv >>> (16 : BitVec 64) = 3#64 :=
                                            by assumption
                                          rw [← har_eq, h1]; rfl
                                        have hsumLe : a0 + a1 ≤ nPPool.toNat + ch.nPoolX.toNat :=
                                          by bv_omega
                                        refine wp_skip_join fun J4 hJ4 => ?_
                                        refine wp_join_group
                                          (fun _ m2 => m2 = ml ∧ (op = 0x00A0 ∨ op = 0x00A1))
                                          (fun _ _ m2 ⟨hm2, hq⟩ => ?_) (fun Jq hJq => ?_)
                                        · subst m2
                                          dsimp only [Blocks.get]
                                          refine wp_skip_join fun J5 hJ5 => ?_
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have ha1Pos : 0 < a1 := by bv_omega
                                                have hpidx : (a0Bv + a1Bv - 1).toNat =
                                                    a0 + a1 - 1 := by bv_omega
                                                have hgid : (nPNodes + j).toNat =
                                                    nPNodes.toNat + j.toNat := by bv_omega
                                                refine wp_cert_read_pool_lt hRd32 hm hp60 hc60
                                                  (hpp_off0 ▸ hppFit) (hpx_off0 ▸ hpxFit)
                                                  (by rw [hpidx]; omega) hret0 fun hlt =>
                                                    hJ5 () ml (hJ4 () ml (hJ3 () ml (hJ2 () ml
                                                      (hJ1 () ml ?_))))
                                                rw [hpp_off0, hpx_off0, hpidx, hgid] at hlt
                                                exact ⟨rfl, fun h => by omega, fun h => by omega,
                                                  fun _ => ⟨hsumLe, fun _ _ => hlt,
                                                    fun hno => by omega⟩,
                                                  fun h => by omega⟩
                                            · tactic =>
                                                have ha10 : a1 = 0 := by bv_omega
                                                exact ⟨rfl, fun h => by omega, fun h => by omega,
                                                  fun _ => ⟨hsumLe, fun _ hp => by omega,
                                                    fun hno => by omega⟩,
                                                  fun h => by omega⟩
                                        · sym =>
                                            fsteps_nogrp
                                            · tactic =>
                                                have h1 : w2Bv &&& 65535#64 = 160#64 :=
                                                  by assumption
                                                exact ⟨rfl, Or.inl (by rw [← hop_eq, h1]; rfl)⟩
                                            · tactic =>
                                                have h1 : w2Bv &&& 65535#64 = 161#64 :=
                                                  by assumption
                                                exact ⟨rfl, Or.inr (by rw [← hop_eq, h1]; rfl)⟩
                                            · ftactic =>
                                                have hnoq : op ≠ 0x00A0 ∧ op ≠ 0x00A1 := by
                                                  have h1 : ¬ w2Bv &&& 65535#64 = 160#64 :=
                                                    by assumption
                                                  have h2 : ¬ w2Bv &&& 65535#64 = 161#64 :=
                                                    by assumption
                                                  constructor
                                                  · intro heq; apply h1; apply BitVec.eq_of_toNat_eq
                                                    rw [hop_eq]; exact heq
                                                  · intro heq; apply h2; apply BitVec.eq_of_toNat_eq
                                                    rw [hop_eq]; exact heq
                                                have hgid : (nPNodes + j).toNat =
                                                    nPNodes.toNat + j.toNat := by bv_omega
                                                refine wp_cert_pool_loop (k0 := 0#64) hRd32 hm
                                                  hp60 hc60 (hpp_off0 ▸ hppFit) (hpx_off0 ▸ hpxFit)
                                                  (by omega) (by decide) hret0 fun hall =>
                                                    hJ4 () ml (hJ3 () ml (hJ2 () ml (hJ1 () ml ?_)))
                                                refine ⟨rfl, fun h => by omega, fun h => by omega,
                                                  fun _ => ⟨hsumLe, fun hq => by omega,
                                                    fun _ k hk => ?_⟩, fun h => by omega⟩
                                                have hlt := hall k (Nat.zero_le _) (by omega)
                                                rwa [hpp_off0, hpx_off0, ha0_eq, hgid] at hlt
                                    · ftactic =>
                                        refine wp_skip_join fun J4 hJ4 => ?_
                                        sym =>
                                          fsteps_nogrp
                                          · tactic => exact hret0
                                          · tactic => exact hret0
                                          · ftactic =>
                                              have har6 : ar = 6 := by
                                                have h1 : w2Bv >>> (16 : BitVec 64) = 6#64 :=
                                                  by assumption
                                                rw [← har_eq, h1]; rfl
                                              have hsumLe :
                                                  a0 + a1 ≤ nPPool.toNat + ch.nPoolX.toNat :=
                                                by bv_omega
                                              have hgid : (nPNodes + j).toNat =
                                                  nPNodes.toNat + j.toNat := by bv_omega
                                              refine wp_cert_pool_loop (k0 := 1#64) hRd32 hm
                                                hp60 hc60 (hpp_off0 ▸ hppFit) (hpx_off0 ▸ hpxFit)
                                                (by omega) (by decide) hret0 fun hall =>
                                                  hJ4 () ml (hJ3 () ml (hJ2 () ml (hJ1 () ml ?_)))
                                              refine ⟨rfl, fun h => by omega, fun h => by omega,
                                                fun h => by omega,
                                                fun _ => ⟨hsumLe, fun k hk1 hk => ?_⟩⟩
                                              have hlt := hall k hk1 (by omega)
                                              rwa [hpp_off0, hpx_off0, ha0_eq, hgid] at hlt
                                          · tactic =>
                                              have hne : ∀ v : Nat, v < 2 ^ 64 →
                                                  ¬ w2Bv >>> (16 : BitVec 64) = BitVec.ofNat 64 v →
                                                  ar ≠ v := by
                                                intro v hv h1 heq; apply h1
                                                apply BitVec.eq_of_toNat_eq
                                                rw [har_eq, BitVec.toNat_ofNat,
                                                    Nat.mod_eq_of_lt hv]; exact heq
                                              have h1 := hne 1 (by decide) (by assumption)
                                              have h2 := hne 2 (by decide) (by assumption)
                                              have h3 := hne 3 (by decide) (by assumption)
                                              have h6 := hne 6 (by decide) (by assumption)
                                              exact ⟨rfl, fun h => absurd h h1,
                                                fun h => absurd h h2, fun h => absurd h h3,
                                                fun h => absurd h h6⟩
            · tactic => exact Or.inr rfl
            · tactic =>
                have hjeq : j.toNat = ch.nNodesX.toNat := by bv_omega
                rw [hjeq] at hprev; exact fun _ => hprev

/-- `sc_validate_steps` satisfies `scValidateStepsSpec`. -/
theorem sc_validate_steps_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hOp : Γ.Has "sc_is_valid_step_op" scIsValidStepOpSpec)
    (hIds : Γ.Has "sc_validate_ids_lt" scValidateIdsLtSpec) :
    ∀ xs m Q X, scValidateStepsSpec xs m Q X → Func.wp Γ sc_validate_steps_body xs m Q X := by
  rintro ⟨certPtr, stepOff, stepWords, nSteps, totNodes, ⟨⟩⟩ mem Q X
    ⟨bs, stepWs, R, hm, hfit, hswMax, hnsMax, htnMax, hlen60, hdec, hQ⟩
  obtain ⟨_, hsz, hget⟩ := decodeU32Array?_elim hdec
  have hgetD : ∀ k < stepWords.toNat, stepWs.getD k 0 = rd32Bs bs (stepOff.toNat + 4 * k) := by
    intro k hk
    have h1 := hget k hk
    have hk' : k < stepWs.size := by omega
    rw [Array.getElem?_eq_getElem hk', Option.some.injEq] at h1
    simpa [Array.getD, hk'] using h1
  unfold Func.wp sc_validate_steps_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (pos, s, ()) ml =>
          ml = mem ∧ s.toNat ≤ nSteps.toNat ∧ pos.toNat ≤ stepWords.toNat ∧
          (StepsValidFrom stepWs totNodes.toNat (nSteps.toNat - s.toNat) pos.toNat s.toNat →
            StepsValidFrom stepWs totNodes.toNat nSteps.toNat 0 0))
        (fun (_, s, ()) _ => nSteps.toNat - s.toNat)
        (fun J hJ => ?_) (fun J (pos, s, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun h => by simpa using h⟩
      · rcases hi with ⟨rfl, hsle, hple, hcont⟩
        sym =>
          fsteps_nogrp
          · tactic => exact Or.inl rfl
          · tactic => exact fun h => absurd h (by decide)
          · fcall hRd32
            fsteps_nogrp
            fcall hRd32
            fsteps_nogrp
            fcall hRd32
            fsteps_nogrp
            fcall hRd32
            fsteps_nogrp
            fcall hOp
            fsteps_nogrp
            · tactic => exact Or.inl rfl
            · tactic => exact fun h => absurd h (by decide)
            · ftactic =>
                have hsLt : s.toNat < nSteps.toNat := by bv_omega
                have hp4 : pos.toNat + 4 ≤ stepWords.toNat := by bv_omega
                have ho2 : (stepOff + (pos + 2) * 4).toNat =
                    stepOff.toNat + 4 * (pos.toNat + 2) := by bv_omega
                have ho3 : (stepOff + (pos + 3) * 4).toNat =
                    stepOff.toNat + 4 * (pos.toNat + 3) := by bv_omega
                have hm0 : (stepOff.toNat + pos.toNat * (4 : BitVec 64).toNat) % 2 ^ 64 =
                    stepOff.toNat + 4 * pos.toNat := by bv_omega
                have hm1 : (stepOff.toNat + (pos.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 *
                    (4 : BitVec 64).toNat) % 2 ^ 64 =
                    stepOff.toNat + 4 * (pos.toNat + 1) := by bv_omega
                have hm2 : (stepOff.toNat + (pos.toNat + (2 : BitVec 64).toNat) % 2 ^ 64 *
                    (4 : BitVec 64).toNat) % 2 ^ 64 =
                    stepOff.toNat + 4 * (pos.toNat + 2) := by bv_omega
                have hm3 : (stepOff.toNat + (pos.toNat + (3 : BitVec 64).toNat) % 2 ^ 64 *
                    (4 : BitVec 64).toNat) % 2 ^ 64 =
                    stepOff.toNat + 4 * (pos.toNat + 3) := by bv_omega
                have hw0 : stepWs.getD pos.toNat 0 = rd32Bs bs (stepOff.toNat + 4 * pos.toNat) := by
                  unfold Array.getD; exact hgetD pos.toNat (by omega)
                have hw1 : stepWs.getD (pos.toNat + 1) 0 =
                    rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 1)) := by
                  unfold Array.getD; exact hgetD (pos.toNat + 1) (by omega)
                have hw2 : stepWs.getD (pos.toNat + 2) 0 =
                    rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 2)) := by
                  unfold Array.getD; exact hgetD (pos.toNat + 2) (by omega)
                have hw3 : stepWs.getD (pos.toNat + 3) 0 =
                    rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 3)) := by
                  unfold Array.getD; exact hgetD (pos.toNat + 3) (by omega)
                have hopOk :
                    (StepOp.ofUInt16? (stepWs.getD pos.toNat 0).toUInt16).isSome = true := by
                  have h1 : ¬ (if scValidStepOp (rd32Bv64 bs ((stepOff.toNat +
                      pos.toNat * (4 : BitVec 64).toNat) % 2 ^ 64) &&& 65535#64).toNat then
                      1#64 else 0#64) = 0#64 := by assumption
                  rw [rd32Bv64_and_65535_toNat', hm0, ← hw0] at h1
                  have h2 : scValidStepOp (stepWs.getD pos.toNat 0).toUInt16.toNat = true := by
                    cases hc : scValidStepOp (stepWs.getD pos.toNat 0).toUInt16.toNat
                    · rw [hc] at h1; exact absurd rfl h1
                    · rfl
                  exact scValidStepOp_imp_isSome h2
                refine wp_join_group
                  (fun _ m1 => m1 = ml ∧
                    (stepWs.getD (pos.toNat + 1) 0 = noneId ∨
                     (stepWs.getD (pos.toNat + 1) 0).toNat < totNodes.toNat))
                  (fun _ _ m1 ⟨hm1', hconcl⟩ => ?_) (fun J1 hJ1 => ?_)
                · subst m1
                  sym =>
                    fsteps_nogrp
                    · tactic => exact Or.inl rfl
                    · tactic => exact fun h => absurd h (by decide)
                    · tactic => exact Or.inl rfl
                    · tactic => exact fun h => absurd h (by decide)
                    · tactic => exact Or.inl rfl
                    · tactic => exact fun h => absurd h (by decide)
                    · fcall hIds
                      rename_i rcIds hrc01 hrcOk
                      fsteps
                      · tactic => exact Or.inl rfl
                      · tactic => exact fun h => absurd h (by decide)
                      · tactic => bv_omega
                      · tactic =>
                          have hnpVal : (rd32Bv64 bs (stepOff + (pos + 2) * 4).toNat).toNat =
                              (stepWs.getD (pos.toNat + 2) 0).toNat := by
                            rw [ho2, rd32Bv64_toNat]; unfold Array.getD
                            rw [hgetD (pos.toNat + 2) (by omega)]
                          have hnaVal : (rd32Bv64 bs (stepOff + (pos + 3) * 4).toNat).toNat =
                              (stepWs.getD (pos.toNat + 3) 0).toNat := by
                            rw [ho3, rd32Bv64_toNat]; unfold Array.getD
                            rw [hgetD (pos.toNat + 3) (by omega)]
                          have hnpLe : (stepWs.getD (pos.toNat + 2) 0).toNat ≤
                              stepWords.toNat := by
                            have h1 : ¬ stepWords.toNat <
                                (rd32Bv64 bs ((stepOff.toNat +
                                  (pos.toNat + (2 : BitVec 64).toNat) % 2 ^ 64 *
                                    (4 : BitVec 64).toNat) % 2 ^ 64)).toNat := by assumption
                            rw [hm2, rd32Bv64_toNat] at h1
                            have : (stepWs.getD (pos.toNat + 2) 0).toNat =
                                (rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 2))).toNat := by
                              unfold Array.getD; rw [hgetD (pos.toNat + 2) (by omega)]
                            omega
                          have hnaLe : (stepWs.getD (pos.toNat + 3) 0).toNat ≤
                              stepWords.toNat := by
                            have h1 : ¬ stepWords.toNat <
                                (rd32Bv64 bs ((stepOff.toNat +
                                  (pos.toNat + (3 : BitVec 64).toNat) % 2 ^ 64 *
                                    (4 : BitVec 64).toNat) % 2 ^ 64)).toNat := by assumption
                            rw [hm3, rd32Bv64_toNat] at h1
                            have : (stepWs.getD (pos.toNat + 3) 0).toNat =
                                (rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 3))).toNat := by
                              unfold Array.getD; rw [hgetD (pos.toNat + 3) (by omega)]
                            omega
                          have hsumLe : pos.toNat + 4 + (stepWs.getD (pos.toNat + 2) 0).toNat +
                              (stepWs.getD (pos.toNat + 3) 0).toNat ≤ stepWords.toNat := by
                            have h1 : ¬ stepWords.toNat <
                                (pos.toNat + (4 : BitVec 64).toNat +
                                  (rd32Bv64 bs ((stepOff.toNat +
                                    (pos.toNat + (2 : BitVec 64).toNat) % 2 ^ 64 *
                                      (4 : BitVec 64).toNat) % 2 ^ 64)).toNat +
                                  (rd32Bv64 bs ((stepOff.toNat +
                                    (pos.toNat + (3 : BitVec 64).toNat) % 2 ^ 64 *
                                      (4 : BitVec 64).toNat) % 2 ^ 64)).toNat) % 2 ^ 64 :=
                              by assumption
                            rw [hm2, hm3, rd32Bv64_toNat, rd32Bv64_toNat] at h1
                            have e2 : (stepWs.getD (pos.toNat + 2) 0).toNat =
                                (rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 2))).toNat := by
                              unfold Array.getD; rw [hgetD (pos.toNat + 2) (by omega)]
                            have e3 : (stepWs.getD (pos.toNat + 3) 0).toNat =
                                (rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 3))).toNat := by
                              unfold Array.getD; rw [hgetD (pos.toNat + 3) (by omega)]
                            have h4 : (4 : BitVec 64).toNat = 4 := rfl; rw [h4] at h1
                            have hlt64 : pos.toNat + 4 + (stepWs.getD (pos.toNat + 2) 0).toNat +
                                (stepWs.getD (pos.toNat + 3) 0).toNat < 2 ^ 64 := by omega
                            rw [← e2, ← e3, Nat.mod_eq_of_lt hlt64] at h1; omega
                          have hrc1 : rcIds = 1#64 := by
                            rcases hrc01 with rfl | rfl
                            · exfalso; exact absurd rfl (by assumption)
                            · rfl
                          have hprem := hrcOk hrc1
                          have hpoff : (stepOff + (pos + 4) * 4).toNat =
                              stepOff.toNat + 4 * (pos.toNat + 4) := by bv_omega
                          have hs1 : (s + 1).toNat = s.toNat + 1 := by bv_omega
                          have hpNext : (pos + 4 + rd32Bv64 bs (stepOff + (pos + 2) * 4).toNat +
                              rd32Bv64 bs (stepOff + (pos + 3) * 4).toNat).toNat =
                              pos.toNat + 4 + (stepWs.getD (pos.toNat + 2) 0).toNat +
                              (stepWs.getD (pos.toNat + 3) 0).toNat := by
                            rw [← hnpVal, ← hnaVal]; bv_omega
                          refine ⟨rfl, by omega, by omega, fun hrest => ?_⟩
                          rw [hs1, hpNext] at hrest
                          apply hcont
                          have hsub : nSteps.toNat - s.toNat =
                              (nSteps.toNat - (s.toNat + 1)) + 1 := by omega
                          rw [hsub]
                          refine ⟨by omega, hopOk, hconcl, by omega, fun p hp => ?_, hrest⟩
                          have hp' : p < (rd32Bv64 bs (stepOff + (pos + 2) * 4).toNat).toNat := by
                            rw [hnpVal]; exact hp
                          have hlt := hprem p hp'
                          rw [hpoff] at hlt
                          have hg : stepWs.getD (pos.toNat + 4 + p) 0 =
                              rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 4 + p)) := by
                            unfold Array.getD; exact hgetD (pos.toNat + 4 + p) (by omega)
                          rw [hg]
                          rwa [show stepOff.toNat + 4 * (pos.toNat + 4) + 4 * p =
                            stepOff.toNat + 4 * (pos.toNat + 4 + p) by omega] at hlt
                · sym =>
                    fsteps
                    · tactic => exact Or.inl rfl
                    · tactic => exact fun h => absurd h (by decide)
                    · tactic =>
                        refine ⟨rfl, Or.inr ?_⟩
                        have h1 : ¬ totNodes.toNat ≤ (rd32Bv64 bs ((stepOff.toNat +
                            (pos.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 *
                              (4 : BitVec 64).toNat) % 2 ^ 64)).toNat := by assumption
                        rw [hm1, rd32Bv64_toNat, ← hw1] at h1; omega
                    · tactic =>
                        refine ⟨rfl, Or.inl ?_⟩
                        have h1 : rd32Bv64 bs ((stepOff.toNat +
                            (pos.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 *
                              (4 : BitVec 64).toNat) % 2 ^ 64) = 0xFFFFFFFF#64 := by assumption
                        rw [hm1] at h1
                        rw [hw1]
                        exact rd32Bs_eq_noneId_of_bv' bs (stepOff.toNat + 4 * (pos.toNat + 1)) h1
          · tactic => exact Or.inl rfl
          · tactic => exact fun h => absurd h (by decide)
          · tactic => exact Or.inr rfl
          · tactic =>
              intro _
              have hseq : s.toNat = nSteps.toNat := by bv_omega
              have hpeq : pos.toNat = stepWords.toNat := by bv_omega
              apply hcont
              rw [hseq, Nat.sub_self, hpeq]
              simp [StepsValidFrom, hsz]

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
