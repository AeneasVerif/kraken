/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.PropSls.Proofs1
public import LeanQbe.T.Examples.Bitblast.Spec.Validate
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `Bitblast.PropSls.Proofs2`: WP Proofs for `ev_copy_bytes`, `ev_validate_bvp1`, & `ev_load_bvm1`

Proves `Func.wp` (`set_option framecalc.check true`, `<= std3`) for:
- `ev_copy_bytes_wp`
- `ev_validate_bvp1_wp` (composing directly with already-verified
  `Bitblast.Spec.Validate.bvValidateSpec`!)
- `ev_load_bvm1_wp` (validating `BVM1` header, unpacking masked `var_vals`, and verifying
  duplicate-`bvIdx` consistency!)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.PropSls

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Rewrite
open LeanQbe.T.Examples.Bitblast.PropSls.Host

public section

@[expose] def evCopyBytesSpec : Spec [i64, i64, i64] [] :=
  fun ⟨dst, src, n, ⟨⟩⟩ mem Q _ =>
    ∃ (ds ss : List UInt8) (R : Mem 64 → Prop),
      (bytes dst ds ⋆ bytes src ss ⋆ R) mem ∧
      n.toNat = ds.length ∧
      n.toNat = ss.length ∧
      n.toNat < 2 ^ 60 ∧
      ∀ mem', (bytes dst ss ⋆ bytes src ss ⋆ R) mem' → Q () mem'

end

/-! ## 1. Helper Lemmas -/

private theorem bv32_u32At_toNat (bs : List UInt8) (idx : Nat) :
    (BitVec.ofNat 32 (u32At bs idx)).toNat = u32At bs idx := by
  have hlt : u32At bs idx < 2 ^ 32 := by simpa [u32Bound] using u32At_lt bs idx
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem ofInt8_take1 (bs : List UInt8) (k : Nat) (hk : k < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop k bs))) =
      BitVec.ofNat 8 (bs[k]'hk).toNat := by
  rw [List.drop_eq_getElem_cons hk]
  simp only [List.take_succ_cons, List.take_zero]
  apply BitVec.eq_of_toNat_eq
  simp [Int.ofBytes]

private theorem toBytes_bv8 (b : UInt8) :
    Int.toBytes 1 (BitVec.ofNat 8 b.toNat).toInt = [b] := by
  have hlt := b.toNat_lt
  have hbv : BitVec.ofNat 8 b.toNat = b.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hbv]
  simp only [Int.toBytes]
  congr 1
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  change (b.toBitVec.toInt % 256).toNat % 256 = b.toNat
  have hbt : b.toBitVec.toNat = b.toNat := rfl
  have hmod : b.toBitVec.toInt % 256 = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hbt]
    split <;> omega
  rw [hmod]; omega

private theorem idx64_bv (i : BitVec 64) (h : i.toNat < 2 ^ 59) :
    (i * 8#64).toNat / 8 = i.toNat := by
  bv_omega

private theorem idx64_u32 (i : BitVec 32) :
    (BitVec.setWidth 64 i * 8#64).toNat / 8 = i.toNat := by
  bv_omega

/-! ## 2. WP Proof for `ev_copy_bytes` -/

public theorem ev_copy_bytes_wp (Γ : Env) :
    ∀ xs m Q X, evCopyBytesSpec xs m Q X → Func.wp Γ ev_copy_bytes_body xs m Q X := by
  rintro ⟨dst, src, n, ⟨⟩⟩ mem Q X ⟨ds, ss, R, hm, hnds, hnss, hfit, hQ⟩
  unfold Func.wp ev_copy_bytes_body
  sym => fsteps_nogrp; ftactic =>
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => ∃ ds' : List UInt8,
      ds'.length = ds.length ∧
      i.toNat ≤ n.toNat ∧
      ds'.take i.toNat = ss.take i.toNat ∧
      (bytes dst ds' ⋆ bytes src ss ⋆ R) ml)
    (fun (i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
  · sym =>
      fsteps
      tactic => exact ⟨ds, rfl, Nat.zero_le _, rfl, hm⟩
  · rcases hi with ⟨ds', hdl, hle, htk, hml⟩
    sym =>
      fsteps
      · tactic => bv_omega
      · tactic =>
        rename_i hlt ld mm pk hpkeq hpk hmem
        have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
        have hiss : i.toNat < ss.length := by omega
        have hids : i.toNat < ds'.length := by omega
        have hld : ld = BitVec.ofNat 8 (ss[i.toNat]'hiss).toNat :=
          ofInt8_take1 ss i.toNat hiss
        have htb := toBytes_bv8 (ss[i.toNat]'hiss)
        refine ⟨pk, by omega, by rw [hi1]; omega, ?_, by framecalc⟩
        rw [hi1, hpkeq, hld, htb]
        have htake_drop : (ds'.take i.toNat ++ [ss[i.toNat]'hiss] ++
            ds'.drop (i.toNat + 1)).take (i.toNat + 1) =
            ds'.take i.toNat ++ [ss[i.toNat]'hiss] := by
          have hlen1 : (ds'.take i.toNat ++ [ss[i.toNat]'hiss]).length = i.toNat + 1 := by
            simp; omega
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        rw [htake_drop, htk, List.take_add_one, List.getElem?_eq_getElem hiss,
          Option.toList_some]
      · tactic =>
        have heq : i.toNat = n.toNat := by bv_omega
        have hds_eq : ds' = ss := by
          have h1 : ds'.take ds'.length = ds' := List.take_length
          have h2 : ss.take ss.length = ss := List.take_length
          rw [← h1, ← h2, hdl, ← hnds, ← hnss, ← heq]; exact htk
        subst hds_eq
        exact hml

/-! ## 3. WP Proof for `ev_validate_bvp1` (Composing with `bvValidateSpec`) -/

public theorem ev_validate_bvp1_wp (Γ : Env)
    (hVal : Γ.Has "bv_validate" bvValidateSpec)
    (hRd : Γ.Has "ev_rd32" evRd32Spec) :
    ∀ xs m Q X, evValidateBvp1Spec xs m Q X → Func.wp Γ ev_validate_bvp1_body xs m Q X := by
  rintro ⟨progPtr, progLen, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hplen, hlen, hQ⟩
  unfold Func.wp ev_validate_bvp1_body
  have hfalse : Q (false, ()) mem := hQ false (fun h => by cases h)
  sym => fsteps_nogrp; ftactic =>
  refine wp_call_of_spec _ _ (hVal (progPtr, progLen, ()) mem _ X
    ⟨bs, R, hplen, hm, fun r hr => ?_⟩)
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hrt : r = true := by assumption
      have ⟨_, _, hvalid⟩ := hr.mp hrt
      have htot := hvalid.total_len
      have hge32 := hvalid.len_ge
      refine wp_call_of_spec _ _ (hRd (progPtr, 2, ()) mem _ X
        ⟨bs, R, hm, by change 4 * 2 + 4 ≤ _; omega, by omega, ?_⟩)
      sym => fsteps_nogrp; ftactic =>
      refine wp_call_of_spec _ _ (hRd (progPtr, 3, ()) mem _ X
        ⟨bs, R, hm, by change 4 * 3 + 4 ≤ _; omega, by omega, ?_⟩)
      sym => fsteps_nogrp; ftactic =>
      refine wp_call_of_spec _ _ (hRd (progPtr, 4, ()) mem _ X
        ⟨bs, R, hm, by change 4 * 4 + 4 ≤ _; omega, by omega, ?_⟩)
      have h2m : (2 : BitVec 64).toNat = 2 := rfl
      have h3m : (3 : BitVec 64).toNat = 3 := rfl
      have h4m : (4 : BitVec 64).toNat = 4 := rfl
      simp only [h2m, h3m, h4m]
      let nv := u32At bs 2
      let nn := u32At bs 3
      let nc := u32At bs 4
      have hnv_toNat := bv32_u32At_toNat bs 2
      have hnn_toNat := bv32_u32At_toNat bs 3
      have hnc_toNat := bv32_u32At_toNat bs 4
      sym => fsteps_nogrp; ftactic =>
      -- Loop 1: check vw <= 64 for k < n_vars
      refine wp_loop_inv (ts := [i32])
        (fun (k, ()) ml => mem = ml ∧ k.toNat ≤ nv ∧
          ∀ j < k.toNat, u32At bs (8 + 2 * j + 1) ≤ 64)
        (fun (k, ()) _ => nv - k.toNat)
        (fun J hJ => ?_) (fun J (k, ()) ml hi ih => ?_)
      · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩
      · rcases hi with ⟨rfl, hkle, hvars⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hklt : k.toNat < nv := by
              change k.toNat < u32At bs 2; rw [← hnv_toNat]; bv_omega
            have hsh1 : (BitVec.setWidth 64 k <<< (1 : Nat)).toNat = 2 * k.toNat := by
              rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
                Nat.mod_eq_of_lt (by omega : k.toNat < 2 ^ 64), Nat.shiftLeft_eq]
              have : 2 * k.toNat < 2 ^ 64 := by omega
              rw [Nat.mul_comm, Nat.mod_eq_of_lt this]
            have hidx : (8 + (BitVec.setWidth 64 k <<< (1 : Nat)) + 1 : BitVec 64).toNat =
                8 + 2 * k.toNat + 1 := by
              rw [BitVec.toNat_add, BitVec.toNat_add, hsh1]
              change ((8 + 2 * k.toNat) % 2 ^ 64 + 1) % 2 ^ 64 = _; omega
            refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X
              ⟨bs, R, hm, by
                change 4 * (8 + (BitVec.setWidth 64 k <<< (1 : Nat)) + 1 : BitVec 64).toNat +
                  4 ≤ _
                rw [hidx]; omega, by omega, ?_⟩)
            have hidx' : ((8 : BitVec 64) + (BitVec.setWidth 64 k <<< OfNat.ofNat 1) + 1).toNat =
                8 + 2 * k.toNat + 1 := hidx
            sym =>
              fsteps
              · tactic => exact hfalse
              · tactic =>
                have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                rw [hk1]; omega
              · tactic =>
                have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                have hvw64 : u32At bs (8 + 2 * k.toNat + 1) ≤ 64 := by
                  rw [hidx'] at hc
                  have := bv32_u32At_toNat bs (8 + 2 * k.toNat + 1)
                  have h64 : (64 : BitVec 32).toNat = 64 := rfl
                  omega
                refine ⟨rfl, by rw [hk1]; omega, fun j hj => ?_⟩
                rw [hk1] at hj
                by_cases hjk : j = k.toNat
                · subst hjk; exact hvw64
                · exact hvars j (by omega)
          · ftactic =>
            have hkeq : k.toNat = nv := by
              change k.toNat = u32At bs 2; rw [← hnv_toNat]; bv_omega
            have hvarsAll : ∀ j < nv, u32At bs (8 + 2 * j + 1) ≤ 64 :=
              hkeq ▸ hvars
            have hsh_nv : (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (1 : Nat)).toNat =
                2 * nv := by
              rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hnv_toNat,
                Nat.mod_eq_of_lt (by omega : nv < 2 ^ 64), Nat.shiftLeft_eq]
              have : 2 * nv < 2 ^ 64 := by omega
              rw [Nat.mul_comm, Nat.mod_eq_of_lt this]
            have hnc64 : (BitVec.setWidth 64 (BitVec.ofNat 32 nc)).toNat = nc := by
              rw [BitVec.toNat_setWidth, hnc_toNat, Nat.mod_eq_of_lt (by omega)]
            have hnw_toNat : (8 + (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (1 : Nat)) +
                BitVec.setWidth 64 (BitVec.ofNat 32 nc) : BitVec 64).toNat = nodesOff nv nc := by
              unfold nodesOff
              rw [BitVec.toNat_add, BitVec.toNat_add, hsh_nv, hnc64]
              change ((8 + 2 * nv) % 2 ^ 64 + nc) % 2 ^ 64 = _; omega
            sym => fsteps_nogrp; ftactic =>
            refine wp_loop_inv (ts := [i32])
              (fun (i, ()) ml2 => mem = ml2 ∧ i.toNat ≤ nn ∧
                ∀ j < i.toNat,
                  u32At bs (nodesOff nv nc + 5 * j) < opEq →
                  u32At bs (nodesOff nv nc + 5 * j + 1) ≤ 64)
              (fun (i, ()) _ => nn - i.toNat)
              (fun J2 hJ2 => ?_) (fun J2 (i, ()) ml2 hi2 ih2 => ?_)
            · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩
            · rcases hi2 with ⟨rfl, hile, hnds⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hilt : i.toNat < nn := by
                    change i.toNat < u32At bs 3; rw [← hnn_toNat]; bv_omega
                  have hbase : (8 + (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (1 : Nat)) +
                      BitVec.setWidth 64 (BitVec.ofNat 32 nc) +
                      BitVec.setWidth 64 i * 5 : BitVec 64).toNat =
                      nodesOff nv nc + 5 * i.toNat := by
                    have hmul : (BitVec.setWidth 64 i * 5 : BitVec 64).toNat = 5 * i.toNat := by
                      have : i.toNat < 2 ^ 40 := by omega
                      bv_omega
                    rw [BitVec.toNat_add, hnw_toNat, hmul,
                      Nat.mod_eq_of_lt (by unfold nodesOff at *; omega)]
                  have hbase1 : (8 + (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (1 : Nat)) +
                      BitVec.setWidth 64 (BitVec.ofNat 32 nc) +
                      BitVec.setWidth 64 i * 5 + 1 : BitVec 64).toNat =
                      nodesOff nv nc + 5 * i.toNat + 1 := by
                    rw [BitVec.toNat_add, hbase]
                    change (nodesOff nv nc + 5 * i.toNat + 1) % 2 ^ 64 = _
                    unfold nodesOff at *; omega
                  refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X
                    ⟨bs, R, hm, by
                      change 4 * (8 + (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (1 : Nat)) +
                        BitVec.setWidth 64 (BitVec.ofNat 32 nc) +
                        BitVec.setWidth 64 i * 5 : BitVec 64).toNat + 4 ≤ _
                      rw [hbase]; unfold nodesOff at *; omega, by omega, ?_⟩)
                  sym => fsteps_nogrp; ftactic =>
                  refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) mem _ X
                    ⟨bs, R, hm, by
                      change 4 * (8 + (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (1 : Nat)) +
                        BitVec.setWidth 64 (BitVec.ofNat 32 nc) +
                        BitVec.setWidth 64 i * 5 + 1 : BitVec 64).toNat + 4 ≤ _
                      rw [hbase1]; unfold nodesOff at *; omega, by omega, ?_⟩)
                  have hbase' : ((8 : BitVec 64) +
                      (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< OfNat.ofNat 1) +
                      BitVec.setWidth 64 (BitVec.ofNat 32 nc) +
                      BitVec.setWidth 64 i * 5).toNat =
                      nodesOff nv nc + 5 * i.toNat := hbase
                  have hbase1' : ((8 : BitVec 64) +
                      (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< OfNat.ofNat 1) +
                      BitVec.setWidth 64 (BitVec.ofNat 32 nc) +
                      BitVec.setWidth 64 i * 5 + 1).toNat =
                      nodesOff nv nc + 5 * i.toNat + 1 := hbase1
                  have hop_toNat := bv32_u32At_toNat bs (nodesOff nv nc + 5 * i.toNat)
                  have hw_toNat := bv32_u32At_toNat bs (nodesOff nv nc + 5 * i.toNat + 1)
                  have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                  sym =>
                    fsteps
                    · tactic => exact hfalse
                    · tactic => rw [hi1]; omega
                    · tactic =>
                      have hw64 : u32At bs (nodesOff nv nc + 5 * i.toNat + 1) ≤ 64 := by
                        rw [hbase1'] at hc
                        have h64 : (64 : BitVec 32).toNat = 64 := rfl
                        omega
                      refine ⟨rfl, by rw [hi1]; omega, fun j hj hop => ?_⟩
                      rw [hi1] at hj
                      by_cases hji : j = i.toNat
                      · subst hji; exact hw64
                      · exact hnds j (by omega) hop
                    · tactic => rw [hi1]; omega
                    · tactic =>
                      have hge : opEq ≤ u32At bs (nodesOff nv nc + 5 * i.toNat) := by
                        rw [hbase'] at hc
                        have h22 : (22 : BitVec 32).toNat = 22 := rfl
                        unfold opEq; omega
                      refine ⟨rfl, by rw [hi1]; omega, fun j hj hop => ?_⟩
                      rw [hi1] at hj
                      by_cases hji : j = i.toNat
                      · subst hji; omega
                      · exact hnds j (by omega) hop
                · ftactic =>
                  have hieq : i.toNat = nn := by
                    change i.toNat = u32At bs 3; rw [← hnn_toNat]; bv_omega
                  sym =>
                    fsteps
                    tactic =>
                      apply hQ; intro _
                      exact ⟨hvalid, hvarsAll, fun j hj => hnds j (by omega)⟩
    · ftactic => exact hfalse

/-! ## 4. WP Proof for `ev_load_bvm1` -/

set_option maxHeartbeats 400000 in
public theorem ev_load_bvm1_wp (Γ : Env)
    (hRd : Γ.Has "ev_rd32" evRd32Spec)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evLoadBvm1Spec xs m Q X → Func.wp Γ ev_load_bvm1_body xs m Q X := by
  rintro ⟨progPtr, nVars, modelPtr, modelLen, varValsPtr, ⟨⟩⟩ mem Q X
    ⟨progBs, modelBs, vs0, R, hm, hvalid, hnv, hmlen, hmfit, hpfit, hvsLen, hQ⟩
  unfold Func.wp ev_load_bvm1_body
  have hfalse : ∀ vs' m', vs'.length = vs0.length →
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ array (t := i64) varValsPtr vs' ⋆ R) m' →
      Q (false, ()) m' := fun vs' m' hl hm' => hQ false vs' m' hl hm' (fun h => by cases h)
  have htotP := hvalid.valid.total_len
  sym =>
    fsteps_nogrp
    · ftactic => exact hfalse vs0 mem rfl hm
    · ftactic => exact hfalse vs0 mem rfl hm
    · ftactic => exact hfalse vs0 mem rfl hm
    · ftactic => exact hfalse vs0 mem rfl hm
    · ftactic =>
      have hge16 : 16 ≤ modelBs.length := by bv_omega
      refine wp_call_of_spec _ _ (hRd (modelPtr, 0, ()) mem _ X
        ⟨modelBs, bytes progPtr progBs ⋆ array (t := i64) varValsPtr vs0 ⋆ R,
          by framecalc, by change 4 * 0 + 4 ≤ _; omega, by omega, ?_⟩)
      sym =>
        fsteps_nogrp
        · ftactic => exact hfalse vs0 mem rfl hm
        · ftactic =>
          refine wp_call_of_spec _ _ (hRd (modelPtr, 1, ()) mem _ X
            ⟨modelBs, bytes progPtr progBs ⋆ array (t := i64) varValsPtr vs0 ⋆ R,
              by framecalc, by change 4 * 1 + 4 ≤ _; omega, by omega, ?_⟩)
          sym =>
            fsteps_nogrp
            · ftactic => exact hfalse vs0 mem rfl hm
            · ftactic =>
              refine wp_call_of_spec _ _ (hRd (modelPtr, 2, ()) mem _ X
                ⟨modelBs, bytes progPtr progBs ⋆ array (t := i64) varValsPtr vs0 ⋆ R,
                  by framecalc, by change 4 * 2 + 4 ≤ _; omega, by omega, ?_⟩)
              sym =>
                fsteps_nogrp
                · ftactic => exact hfalse vs0 mem rfl hm
                · ftactic =>
                  refine wp_call_of_spec _ _ (hRd (modelPtr, 3, ()) mem _ X
                    ⟨modelBs, bytes progPtr progBs ⋆ array (t := i64) varValsPtr vs0 ⋆ R,
                      by framecalc, by change 4 * 3 + 4 ≤ _; omega, by omega, ?_⟩)
                  have h3m : (3 : BitVec 64).toNat = 3 := rfl
                  simp only [h3m]
                  let tw := u32At modelBs 3
                  have htw_toNat := bv32_u32At_toNat modelBs 3
                  have htw_lt : tw < 2 ^ 32 := by simpa [u32Bound] using u32At_lt modelBs 3
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hfalse vs0 mem rfl hm
                    · ftactic =>
                      have hadd4 : (4 + BitVec.setWidth 64 (BitVec.ofNat 32 tw) : BitVec 64).toNat =
                          4 + tw := by
                        rw [BitVec.toNat_add, BitVec.toNat_setWidth, htw_toNat]
                        change (4 + tw % 2 ^ 64) % 2 ^ 64 = _; omega
                      have hsh4 : ((4 + BitVec.setWidth 64 (BitVec.ofNat 32 tw)) <<<
                          (2 : Nat) : BitVec 64).toNat = 4 * (4 + tw) := by
                        rw [BitVec.toNat_shiftLeft, hadd4, Nat.shiftLeft_eq]
                        have : (4 + tw) * 4 < 2 ^ 64 := by omega
                        rw [Nat.mod_eq_of_lt this]; omega
                      have hmlen_eq : 4 * (4 + tw) = modelBs.length := by
                        have h1 : ((4 + BitVec.setWidth 64 (BitVec.ofNat 32 tw)) <<<
                            (2 : Nat) : BitVec 64) = modelLen := by assumption
                        have h2 := congrArg BitVec.toNat h1
                        rw [hsh4, hmlen] at h2; exact h2
                      -- Loop 1: unpack var_vals[0..n_vars) masked by ev_mask64(vw)
                      refine wp_loop_inv (ts := [i64, i32])
                        (fun (pos, k, ()) ml => ∃ vs' : List (BitVec 64),
                          vs'.length = vs0.length ∧
                          k.toNat ≤ nVars.toNat ∧
                          pos.toNat ≤ 4 + tw ∧
                          (∀ j < k.toNat,
                            (vs'.getD j 0#64) &&& mask64 (u32At progBs (8 + 2 * j + 1)) =
                              vs'.getD j 0#64) ∧
                          (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆
                            array (t := i64) varValsPtr vs' ⋆ R) ml)
                        (fun (_, k, ()) _ => nVars.toNat - k.toNat)
                        (fun J hJ => ?_) (fun J (pos, k, ()) ml hi ih => ?_)
                      · sym =>
                          fsteps
                          tactic =>
                            exact ⟨vs0, rfl, Nat.zero_le _,
                              by simp only [show (4 : BitVec 64).toNat = 4 by rfl]; omega,
                              fun _ h => by simp at h, hm⟩
                      · rcases hi with ⟨vs', hvsl, hkle, hposle, hmasked, hml⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have hklt : k.toNat < nVars.toNat := by bv_omega
                            have hshk :
                                (BitVec.setWidth 64 k <<< (1 : Nat)).toNat = 2 * k.toNat := by
                              rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
                                Nat.mod_eq_of_lt (by omega : k.toNat < 2 ^ 64), Nat.shiftLeft_eq]
                              have : 2 * k.toNat < 2 ^ 64 := by omega
                              rw [Nat.mul_comm, Nat.mod_eq_of_lt this]
                            have hvw_idx :
                                (8 + (BitVec.setWidth 64 k <<< (1 : Nat)) + 1 : BitVec 64).toNat =
                                  8 + 2 * k.toNat + 1 := by
                              rw [BitVec.toNat_add, BitVec.toNat_add, hshk]
                              change ((8 + 2 * k.toNat) % 2 ^ 64 + 1) % 2 ^ 64 = _; omega
                            refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) ml _ X
                              ⟨progBs, bytes modelPtr modelBs ⋆
                                array (t := i64) varValsPtr vs' ⋆ R,
                                by framecalc, by
                                  change 4 * (8 + (BitVec.setWidth 64 k <<< (1 : Nat)) + 1 :
                                    BitVec 64).toNat + 4 ≤ _
                                  rw [hvw_idx]; omega, by omega, ?_⟩)
                            let vw := u32At progBs (8 + 2 * k.toNat + 1)
                            have hvw_le64 : vw ≤ 64 := hvalid.vars_le64 k.toNat (by omega)
                            have hvw_toNat := bv32_u32At_toNat progBs (8 + 2 * k.toNat + 1)
                            have hnw_toNat :
                                ((BitVec.setWidth 64 (BitVec.ofNat 32 vw) + 31) >>> (5 : Nat) :
                                  BitVec 64).toNat = (vw + 31) / 32 := by
                              rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_setWidth,
                                hvw_toNat, Nat.shiftRight_eq_div_pow]
                              change ((vw % 2 ^ 64 + 31) % 2 ^ 64) / 32 = _; omega
                            have hvw_idx' :
                                ((8 : BitVec 64) + (BitVec.setWidth 64 k <<< OfNat.ofNat 1) +
                                  1).toNat = 8 + 2 * k.toNat + 1 := hvw_idx
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact hfalse vs' ml hvsl hml
                              · ftactic =>
                                have hnw_eq' :
                                    ((BitVec.setWidth 64
                                      (BitVec.ofNat 32 (u32At progBs (8 + 2 * k.toNat + 1))) + 31)
                                      >>> OfNat.ofNat 5 : BitVec 64).toNat =
                                    (vw + 31) / 32 := hnw_toNat
                                have hpos_nw : pos.toNat + (vw + 31) / 32 ≤ 4 + tw := by
                                  have h4n : (4 : BitVec 64).toNat = 4 := rfl
                                  rw [hvw_idx', hnw_eq', h4n, Nat.mod_eq_of_lt htw_lt] at hc
                                  omega
                                -- Join after optional word 0 read
                                refine wp_join_state (ts := [i64]) (fun v1 : BitVec 64 => (v1, ()))
                                  (fun _ m1 => ml = m1) ?_ ?_
                                · intro _J1 v1 m1 rfl
                                  -- Join after optional word 1 read
                                  refine wp_join_state (ts := [i64])
                                    (fun v2 : BitVec 64 => (v2, ()))
                                    (fun _ m2 => ml = m2) ?_ ?_
                                  · intro _J2 v2 m2 rfl
                                    sym => fsteps_nogrp; ftactic =>
                                    refine wp_call_of_spec _ _
                                      (hMask (BitVec.ofNat 32 (u32At progBs
                                        ((8 : BitVec 64) +
                                          (BitVec.setWidth 64 k <<< OfNat.ofNat 1) + 1).toNat),
                                        ()) ml _ X ?_)
                                    dsimp only [evMask64Spec]; rw [hvw_idx']
                                    sym =>
                                      fsteps
                                      · tactic =>
                                        have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                                        rw [hk1]; omega
                                      · tactic =>
                                        rename_i mm pk hpkeq hpk hmem
                                        have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                                        have hpos1 :
                                            (pos + ((BitVec.setWidth 64 (BitVec.ofNat 32 vw) + 31)
                                              >>> OfNat.ofNat 5)).toNat =
                                            pos.toNat + (vw + 31) / 32 := by
                                          rw [BitVec.toNat_add, hnw_eq',
                                            Nat.mod_eq_of_lt (by omega)]
                                        refine ⟨pk, by omega, by rw [hk1]; omega,
                                          by rw [hvw_idx', hpos1]; omega,
                                          fun j hj => ?_, by framecalc⟩
                                        rw [hk1] at hj
                                        have hget_pk : pk.getD j 0#64 =
                                            if j = k.toNat then v2 &&& mask64 vw
                                            else vs'.getD j 0#64 := by
                                          rw [hpkeq]
                                          by_cases hjk : j = k.toNat
                                          · subst hjk
                                            simp only [List.getD_eq_getElem?_getD,
                                              List.getElem?_set_self
                                                (by omega : k.toNat < vs'.length),
                                              Option.getD_some, hvw_toNat]
                                            rfl
                                          · simp [List.getD_eq_getElem?_getD,
                                              List.getElem?_set_ne (by omega : k.toNat ≠ j), hjk]
                                        rw [hget_pk]
                                        by_cases hjk : j = k.toNat
                                        · subst hjk
                                          simp only [↓reduceIte, BitVec.and_assoc]
                                          exact congrArg (v2 &&& ·) BitVec.and_self
                                        · simp only [hjk, ↓reduceIte]
                                          exact hmasked j (by omega)
                                  · intro J2 hJ2
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        have hnw2 : 2 ≤ (vw + 31) / 32 := by
                                          have h2n : (2 : BitVec 64).toNat = 2 := rfl
                                          rw [hvw_idx', hnw_eq', h2n] at hc; omega
                                        have hpos1 : (pos + 1).toNat = pos.toNat + 1 := by bv_omega
                                        refine wp_call_of_spec _ _
                                          (hRd (modelPtr, pos + 1, ()) ml _ X
                                          ⟨modelBs, bytes progPtr progBs ⋆
                                            array (t := i64) varValsPtr vs' ⋆ R,
                                            by framecalc, by rw [hpos1]; omega, by omega, ?_⟩)
                                        sym => fsteps; tactic => rfl
                                      · ftactic => sym => fsteps; tactic => rfl
                                · intro J1 hJ1
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      have hnw1 : 1 ≤ (vw + 31) / 32 := by
                                        have h1n : (1 : BitVec 64).toNat = 1 := rfl
                                        rw [hvw_idx', hnw_eq', h1n] at hc; omega
                                      refine wp_call_of_spec _ _ (hRd (modelPtr, pos, ()) ml _ X
                                        ⟨modelBs, bytes progPtr progBs ⋆
                                          array (t := i64) varValsPtr vs' ⋆ R,
                                          by framecalc, by omega, by omega, ?_⟩)
                                      sym => fsteps; tactic => rfl
                                    · ftactic => sym => fsteps; tactic => rfl
                          · ftactic => exact hfalse vs' ml hvsl hml
                          · ftactic =>
                            have hkeq : k.toNat = nVars.toNat := by bv_omega
                            have hmaskedAll : ∀ j < u32At progBs 2,
                                (vs'.getD j 0#64) &&& mask64 (u32At progBs (8 + 2 * j + 1)) =
                                  vs'.getD j 0#64 := fun j hj => hmasked j (by omega)
                            -- Loop 2: verify duplicate bvIdx consistency
                            refine wp_loop_inv (ts := [i32])
                              (fun (i, ()) ml2 => ml = ml2 ∧ i.toNat ≤ nVars.toNat ∧
                                ∀ p < i.toNat, ∀ q < p,
                                  u32At progBs (8 + 2 * q) = u32At progBs (8 + 2 * p) →
                                  u32At progBs (8 + 2 * q + 1) = u32At progBs (8 + 2 * p + 1) ∧
                                  vs'.getD q 0#64 = vs'.getD p 0#64)
                              (fun (i, ()) _ => nVars.toNat - i.toNat)
                              (fun J2 hJ2 => ?_) (fun J2 (i, ()) ml2 hi2 ih2 => ?_)
                            · sym =>
                                fsteps
                                tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩
                            · rcases hi2 with ⟨rfl, hile, hdup⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  have hilt : i.toNat < nVars.toNat := by bv_omega
                                  have hshi :
                                      (BitVec.setWidth 64 i <<< (1 : Nat)).toNat = 2 * i.toNat := by
                                    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
                                      Nat.mod_eq_of_lt (by omega : i.toNat < 2 ^ 64),
                                      Nat.shiftLeft_eq]
                                    have : 2 * i.toNat < 2 ^ 64 := by omega
                                    rw [Nat.mul_comm, Nat.mod_eq_of_lt this]
                                  have hbi_idx :
                                      ((8 : BitVec 64) +
                                        (BitVec.setWidth 64 i <<< (1 : Nat))).toNat =
                                      8 + 2 * i.toNat := by
                                    rw [BitVec.toNat_add, hshi]
                                    change (8 + 2 * i.toNat) % 2 ^ 64 = _; omega
                                  have hwi_idx :
                                      ((8 : BitVec 64) +
                                        (BitVec.setWidth 64 i <<< (1 : Nat)) + 1).toNat =
                                      8 + 2 * i.toNat + 1 := by
                                    rw [BitVec.toNat_add, hbi_idx]
                                    change (8 + 2 * i.toNat + 1) % 2 ^ 64 = _; omega
                                  refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) ml _ X
                                    ⟨progBs, bytes modelPtr modelBs ⋆
                                      array (t := i64) varValsPtr vs' ⋆ R,
                                      by framecalc, by
                                        change 4 * ((8 : BitVec 64) +
                                          (BitVec.setWidth 64 i <<< (1 : Nat))).toNat + 4 ≤ _
                                        rw [hbi_idx]; omega, by omega, ?_⟩)
                                  sym => fsteps_nogrp; ftactic =>
                                  refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) ml _ X
                                    ⟨progBs, bytes modelPtr modelBs ⋆
                                      array (t := i64) varValsPtr vs' ⋆ R,
                                      by framecalc, by
                                        change 4 * ((8 : BitVec 64) +
                                          (BitVec.setWidth 64 i <<< (1 : Nat)) + 1).toNat + 4 ≤ _
                                        rw [hwi_idx]; omega, by omega, ?_⟩)
                                  have hbi_idx' :
                                      ((8 : BitVec 64) +
                                        (BitVec.setWidth 64 i <<< OfNat.ofNat 1)).toNat =
                                      8 + 2 * i.toNat := hbi_idx
                                  have hwi_idx' :
                                      ((8 : BitVec 64) +
                                        (BitVec.setWidth 64 i <<< OfNat.ofNat 1) + 1).toNat =
                                      8 + 2 * i.toNat + 1 := hwi_idx
                                  -- Inner loop j < i
                                  sym => fsteps_nogrp; ftactic =>
                                  refine wp_loop_inv (ts := [i32])
                                    (fun (j, ()) ml3 => ml = ml3 ∧ j.toNat ≤ i.toNat ∧
                                      ∀ q < j.toNat,
                                        u32At progBs (8 + 2 * q) = u32At progBs (8 + 2 * i.toNat) →
                                        u32At progBs (8 + 2 * q + 1) =
                                          u32At progBs (8 + 2 * i.toNat + 1) ∧
                                        vs'.getD q 0#64 = vs'.getD i.toNat 0#64)
                                    (fun (j, ()) _ => i.toNat - j.toNat)
                                    (fun J3 hJ3 => ?_) (fun J3 (j, ()) ml3 hi3 ih3 => ?_)
                                  · sym =>
                                      fsteps
                                      tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩
                                  · rcases hi3 with ⟨rfl, hjle, hjdup⟩
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        have hjlt : j.toNat < i.toNat := by bv_omega
                                        have hshj :
                                            (BitVec.setWidth 64 j <<< (1 : Nat)).toNat =
                                              2 * j.toNat := by
                                          rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
                                            Nat.mod_eq_of_lt (by omega : j.toNat < 2 ^ 64),
                                            Nat.shiftLeft_eq]
                                          have : 2 * j.toNat < 2 ^ 64 := by omega
                                          rw [Nat.mul_comm, Nat.mod_eq_of_lt this]
                                        have hbj_idx :
                                            ((8 : BitVec 64) +
                                              (BitVec.setWidth 64 j <<< (1 : Nat))).toNat =
                                            8 + 2 * j.toNat := by
                                          rw [BitVec.toNat_add, hshj]
                                          change (8 + 2 * j.toNat) % 2 ^ 64 = _; omega
                                        have hwj_idx :
                                            ((8 : BitVec 64) +
                                              (BitVec.setWidth 64 j <<< (1 : Nat)) + 1).toNat =
                                            8 + 2 * j.toNat + 1 := by
                                          rw [BitVec.toNat_add, hbj_idx]
                                          change (8 + 2 * j.toNat + 1) % 2 ^ 64 = _; omega
                                        have hbj_idx' :
                                            ((8 : BitVec 64) +
                                              (BitVec.setWidth 64 j <<< OfNat.ofNat 1)).toNat =
                                            8 + 2 * j.toNat := hbj_idx
                                        have hwj_idx' :
                                            ((8 : BitVec 64) +
                                              (BitVec.setWidth 64 j <<< OfNat.ofNat 1) + 1).toNat =
                                            8 + 2 * j.toNat + 1 := hwj_idx
                                        refine wp_call_of_spec _ _ (hRd (progPtr, _, ()) ml _ X
                                          ⟨progBs, bytes modelPtr modelBs ⋆
                                            array (t := i64) varValsPtr vs' ⋆ R,
                                            by framecalc, by
                                              change 4 * ((8 : BitVec 64) +
                                                (BitVec.setWidth 64 j <<< (1 : Nat))).toNat + 4 ≤ _
                                              rw [hbj_idx]; omega, by omega, ?_⟩)
                                        have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                                        sym => fsteps_nogrp; ftactic =>
                                        refine wp_join_state (ts := []) (fun _ : Unit => ())
                                          (fun _ mJ => ml = mJ ∧
                                            (u32At progBs (8 + 2 * j.toNat) =
                                                u32At progBs (8 + 2 * i.toNat) →
                                              u32At progBs (8 + 2 * j.toNat + 1) =
                                                u32At progBs (8 + 2 * i.toNat + 1) ∧
                                              vs'.getD j.toNat 0#64 =
                                                vs'.getD i.toNat 0#64)) ?_ ?_
                                        · intro _J _ mJ ⟨rfl, hcur⟩
                                          sym =>
                                            fsteps
                                            · tactic => rw [hj1]; omega
                                            · tactic =>
                                              refine ⟨rfl, by rw [hj1]; omega, fun q hq heqb => ?_⟩
                                              rw [hj1] at hq
                                              by_cases hqj : q = j.toNat
                                              · subst hqj; exact hcur heqb
                                              · exact hjdup q (by omega) heqb
                                        · intro J4 hJ4
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                              refine wp_call_of_spec _ _
                                                (hRd (progPtr, _, ()) ml _ X
                                                ⟨progBs, bytes modelPtr modelBs ⋆
                                                  array (t := i64) varValsPtr vs' ⋆ R,
                                                  by framecalc, by
                                                    change 4 * ((8 : BitVec 64) +
                                                      (BitVec.setWidth 64 j <<< (1 : Nat)) +
                                                        1).toNat + 4 ≤ _
                                                    rw [hwj_idx]; omega, by omega, ?_⟩)
                                              sym =>
                                                fsteps
                                                · tactic => exact hfalse vs' ml hvsl hml
                                                · tactic => exact hfalse vs' ml hvsl hml
                                                · tactic =>
                                                  have hwj_eq :
                                                      u32At progBs (8 + 2 * j.toNat + 1) =
                                                        u32At progBs (8 + 2 * i.toNat + 1) := by
                                                    rename_i hw_eq
                                                    rw [hwj_idx', hwi_idx'] at hw_eq
                                                    have h1 := bv32_u32At_toNat progBs
                                                      (8 + 2 * j.toNat + 1)
                                                    have h2 := bv32_u32At_toNat progBs
                                                      (8 + 2 * i.toNat + 1)
                                                    have := congrArg BitVec.toNat hw_eq; omega
                                                  have hvj_eq :
                                                      vs'.getD j.toNat 0#64 =
                                                        vs'.getD i.toNat 0#64 := by
                                                    simp only [List.getD_eq_getElem?_getD,
                                                      List.getElem?_eq_getElem
                                                        (by omega : j.toNat < vs'.length),
                                                      List.getElem?_eq_getElem
                                                        (by omega : i.toNat < vs'.length),
                                                      Option.getD_some]
                                                    assumption
                                                  exact hJ4 () ml ⟨rfl, fun _ => ⟨hwj_eq, hvj_eq⟩⟩
                                            · ftactic =>
                                              have hneq : u32At progBs (8 + 2 * j.toNat) ≠
                                                  u32At progBs (8 + 2 * i.toNat) := by
                                                rw [hbj_idx', hbi_idx'] at hc
                                                intro heq; apply hc; rw [heq]
                                              sym =>
                                                fsteps
                                                tactic =>
                                                  exact hJ4 () ml
                                                    ⟨rfl, fun heq => absurd heq hneq⟩
                                      · ftactic =>
                                        have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                                        rw [hi1]; omega
                                      · ftactic =>
                                        have hjeq : j.toNat = i.toNat := by bv_omega
                                        have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                                        refine ⟨rfl, by rw [hi1]; omega, fun p hp q hq heqb => ?_⟩
                                        rw [hi1] at hp
                                        by_cases hpi : p = i.toNat
                                        · subst hpi; exact hjdup q (by omega) heqb
                                        · exact hdup p (by omega) q hq heqb
                                · ftactic =>
                                  have hieq : i.toNat = nVars.toNat := by bv_omega
                                  sym =>
                                    fsteps
                                    tactic =>
                                      apply hQ true vs' ml hvsl hml
                                      intro _
                                      exact ⟨by omega, hmaskedAll,
                                        fun p hp q hq heqb => hdup p (by omega) q hq heqb⟩

end LeanQbe.T.Examples.Bitblast.PropSls
