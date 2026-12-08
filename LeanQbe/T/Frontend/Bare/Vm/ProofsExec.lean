/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.ProofsVmOpcs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Bare.Vm.ProofsExec`: FrameCalc WP Proofs for Universal `BareVM` Engine & Wrappers (`<= std3`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the final 4
top-level VM execution and public API functions of `barevm_module`:
* `bare_vm_exec_wp`
* `bare_validate_exact_wp`
* `bare_validate_tid_wp`
* `bare_decode_tape_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Frontend.Bare.Vm

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.Bare
open scoped LeanQbe.T.FC

public section

/-! ## 1. Bit-Packing Arithmetic Lemmas for `cfg` & `tid_wlen` (`<= std3`) -/

private theorem bv64_and_mask_toNat (x : BitVec 64) {k : Nat} (hk : k ≤ 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk; omega)]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat k

private theorem bv64_or_disjoint_toNat {a b : BitVec 64} (h : a &&& b = 0)
    (hlt : a.toNat + b.toNat < 2 ^ 64) : (a ||| b).toNat = a.toNat + b.toNat := by
  rw [(BitVec.add_eq_or_of_and_eq_zero a b h).symm, BitVec.toNat_add, Nat.mod_eq_of_lt hlt]

private theorem bv64_cfg_fields (cfg : BitVec 64) :
    (cfg &&& 0xFFFFFFFF).toNat = cfg.toNat % 2 ^ 32 ∧
    ((cfg >>> (32 : Nat)) &&& 0x7FFFFFFF).toNat = (cfg.toNat / 2 ^ 32) % 2 ^ 31 ∧
    (cfg >>> (63 : Nat)).toNat = cfg.toNat / 2 ^ 63 := by
  have h1 : (cfg &&& 0xFFFFFFFF).toNat = cfg.toNat % 2 ^ 32 :=
    bv64_and_mask_toNat cfg (k := 32) (by decide)
  have h2 : ((cfg >>> (32 : Nat)) &&& 0x7FFFFFFF).toNat = (cfg.toNat / 2 ^ 32) % 2 ^ 31 := by
    change ((cfg >>> (32 : Nat)) &&& BitVec.ofNat 64 (2 ^ 31 - 1)).toNat = _
    rw [bv64_and_mask_toNat (cfg >>> (32 : Nat)) (k := 31) (by decide),
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h3 : (cfg >>> (63 : Nat)).toNat = cfg.toNat / 2 ^ 63 := by bv_omega
  exact ⟨h1, h2, h3⟩

private theorem bv64_pack_validate_exact {ww : BitVec 64} (hww : ww.toNat ≤ 0xFFFFFFFF) :
    let cfg := ((0x7FFFFFFF : BitVec 64) <<< (32 : Nat)) ||| ww
    cfg.toNat % 2 ^ 32 = ww.toNat ∧
    (cfg.toNat / 2 ^ 32) % 2 ^ 31 = 0x7FFFFFFF ∧
    cfg.toNat / 2 ^ 63 = 0 := by
  have hdisj : ((0x7FFFFFFF : BitVec 64) <<< (32 : Nat)) &&& ww = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases h32 : i < 32
    · simp [h32]
    · have hww0 : ww.getLsbD i = false := by
        rw [BitVec.getLsbD, Nat.testBit_lt_two_pow]
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 32 ≤ i by omega); omega
      simp [hww0]
  have hsum : ((0x7FFFFFFF : BitVec 64) <<< (32 : Nat) ||| ww).toNat =
      0x7FFFFFFF * 2 ^ 32 + ww.toNat := by
    have hsh : ((0x7FFFFFFF : BitVec 64) <<< (32 : Nat)).toNat = 0x7FFFFFFF * 2 ^ 32 := by decide
    rw [bv64_or_disjoint_toNat hdisj (by rw [hsh]; omega), hsh]
  dsimp only; rw [hsum]; omega

private theorem bv64_pack_validate_tid {tid ww : BitVec 64}
    (htid : tid.toNat < 0x7FFFFFFF) (hww : ww.toNat < 2 ^ 32) :
    let cfg := (tid <<< (32 : Nat)) ||| ww
    cfg.toNat % 2 ^ 32 = ww.toNat ∧
    (cfg.toNat / 2 ^ 32) % 2 ^ 31 = tid.toNat ∧
    cfg.toNat / 2 ^ 63 = 0 := by
  have hdisj : (tid <<< (32 : Nat)) &&& ww = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases h32 : i < 32
    · simp [h32]
    · have hww0 : ww.getLsbD i = false := by
        rw [BitVec.getLsbD, Nat.testBit_lt_two_pow]
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 32 ≤ i by omega); omega
      simp [hww0]
  have hsh : (tid <<< (32 : Nat)).toNat = tid.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hsum : ((tid <<< (32 : Nat)) ||| ww).toNat = tid.toNat * 2 ^ 32 + ww.toNat := by
    rw [bv64_or_disjoint_toNat hdisj (by rw [hsh]; omega), hsh]
  dsimp only; rw [hsum]; omega

private theorem bv64_pack_decode_tape {ww : BitVec 64} (hww : ww.toNat ≤ 0xFFFFFFFF) :
    let cfg :=
      (((1 : BitVec 64) <<< (63 : Nat)) ||| ((0x7FFFFFFF : BitVec 64) <<< (32 : Nat))) ||| ww
    cfg.toNat % 2 ^ 32 = ww.toNat ∧
    (cfg.toNat / 2 ^ 32) % 2 ^ 31 = 0x7FFFFFFF ∧
    cfg.toNat / 2 ^ 63 ≠ 0 := by
  have hhi : (((1 : BitVec 64) <<< (63 : Nat)) ||| ((0x7FFFFFFF : BitVec 64) <<< (32 : Nat))) =
      BitVec.ofNat 64 (2 ^ 63 + 0x7FFFFFFF * 2 ^ 32) := by decide
  have hdisj : BitVec.ofNat 64 (2 ^ 63 + 0x7FFFFFFF * 2 ^ 32) &&& ww = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases h32 : i < 32
    · have h0 : (BitVec.ofNat 64 (2 ^ 63 + 0x7FFFFFFF * 2 ^ 32)).getLsbD i = false := by
        have : (2 ^ 63 + 0x7FFFFFFF * 2 ^ 32) = (2 ^ 31 + 0x7FFFFFFF) * 2 ^ 32 := by decide
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 2 ^ 63 + 0x7FFFFFFF * 2 ^ 32 < 2 ^ 64)]
        rw [this, Nat.testBit_mul_two_pow]
        simp [show ¬ (32 ≤ i) by omega]
      simp [h0]
    · have hww0 : ww.getLsbD i = false := by
        rw [BitVec.getLsbD, Nat.testBit_lt_two_pow]
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 32 ≤ i by omega); omega
      simp [hww0]
  dsimp only; rw [hhi]
  have hsum : (BitVec.ofNat 64 (2 ^ 63 + 0x7FFFFFFF * 2 ^ 32) ||| ww).toNat =
      2 ^ 63 + 0x7FFFFFFF * 2 ^ 32 + ww.toNat := by
    have hsh : (BitVec.ofNat 64 (2 ^ 63 + 0x7FFFFFFF * 2 ^ 32)).toNat =
        2 ^ 63 + 0x7FFFFFFF * 2 ^ 32 := by decide
    rw [bv64_or_disjoint_toNat hdisj (by rw [hsh]; omega), hsh]
  rw [hsum]; omega

private theorem bv64_ofNat_toNat_id (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

/-! ## 2. WP Proofs for Top-Level Wrappers (`bare_validate_exact`, `_tid`, `bare_decode_tape`) -/

theorem bare_validate_exact_wp (Γ : Env) (hVM : Γ.Has "bare_vm_exec" vmExecSpec) :
    ∀ xs m Q X, validateExactSpec xs m Q X → Func.wp Γ bare_validate_exact_body xs m Q X := by
  rintro ⟨rom, romLen, wire, wireLen, work, workLen, ⟨⟩⟩ mem Q X
    ⟨romBs, wbs, wb, R, hm, hrLen, hwLen, hwbLen, hfitR, hfitW, hfitB, hQ⟩
  unfold Func.wp bare_validate_exact_body
  wp_unfold
  have hshr : (workLen >>> (3 : Nat)).toNat = wb.length / 8 := by bv_omega
  rintro ⟨Jww, ⟨⟩⟩ ⟨hJww, ⟨⟩⟩
  have hAfterWw : ∀ ww : Val i64, ww.toNat = min (wb.length / 8) 0xFFFFFFFF →
      Jww (ww, ()) mem := fun ww hwwEq => by
    refine hJww (ww, ()) mem ?_; wp_unfold
    have hwwLe : ww.toNat ≤ 0xFFFFFFFF := by omega
    have h8ww : 8 * ww.toNat ≤ wb.length := by omega
    obtain ⟨ws, hwsLen, hmSp⟩ := bytes_to_array64_split (m := mem)
      (R := bytes rom romBs ⋆ bytes wire wbs ⋆ R) (by framecalc using hm) h8ww hfitB
    obtain ⟨hcfg0, hcfg1, hcfg2⟩ := bv64_pack_validate_exact hwwLe
    refine call_vm_exec hVM (R := bytes (work + BitVec.ofNat 64 (8 * ww.toNat))
        (wb.drop (8 * ww.toNat)) ⋆ R) (by framecalc using hmSp) hrLen hwLen hfitR hfitW
      (by rw [hcfg0, hwsLen]; exact Nat.le_refl _) (by omega) ?_
    dsimp only
    intro rc ws' m1 hws'Len hm1 hSound hComp
    wp_unfold
    obtain ⟨hwb'Len, hmJoin⟩ := array64_to_bytes_join (work := work) (ws' := ws') (m := m1)
      (tail := wb.drop (8 * ww.toNat)) (ww := ww.toNat) (by omega)
      (by rw [List.length_drop]; omega) (R := bytes rom romBs ⋆ bytes wire wbs ⋆ R)
      (by framecalc using hm1)
    have hwb'Eq : (bytesOf (t := i64) ws' ++ wb.drop (8 * ww.toNat)).length = wb.length := by
      rw [hwb'Len, List.length_drop]; omega
    refine ⟨fun hrcMax => ?_, fun hrcNe => ?_⟩
    · refine hQ 0#64 _ m1 hwb'Eq (by framecalc using hmJoin) (Or.inl rfl)
        (fun h => absurd h (by decide)) ?_
      intro r ty hdec hty hwLe
      dsimp only
      intro hnLe hscrLe _
      have hroot : r.nodes.size - 1 < r.nodes.size := by
        have hpos := (romWf_sizes_lt r (encodeRom_of_decodeRom hdec).1).1; omega
      have hrootEq : (if (0x7FFFFFFF : Nat) = 0x7FFFFFFF then r.nodes.size - 1 else 0x7FFFFFFF) =
          r.nodes.size - 1 := rfl
      refine hComp r ty hdec (by rw [hcfg1, hrootEq]; exact hroot)
        (by rw [hcfg1, hrootEq]; exact hty) hwLe (by rw [hcfg0, hwwEq]; exact hnLe)
        (by rw [hcfg0, hwwEq]; exact hscrLe) (fun _ _ h => absurd rfl (by rw [hcfg2] at h; exact h))
        hrcMax
    · obtain ⟨r, rootTid, ty, tape, v, hdec, hrtEq, _, hty, _, hde, henc, _, _⟩ :=
        hSound hrcNe
      rw [hcfg1] at hrtEq; simp only [↓reduceIte] at hrtEq; subst hrtEq
      exact hQ 1#64 _ m1 hwb'Eq (by framecalc using hmJoin) (Or.inr rfl)
        (fun _ => ⟨r, ty, v, hdec, hty, hde, henc⟩)
        (fun _ _ _ _ _ _ _ h => absurd h (by decide))
  wp_unfold
  refine ⟨fun hgt => ?_, fun hle => ?_⟩
  · have hgt' : 0xFFFFFFFF < wb.length / 8 := by
      simp only [BitVec.ult, hshr] at hgt; exact of_decide_eq_true hgt
    exact hAfterWw 0xFFFFFFFF#64 (by show (0xFFFFFFFF : Nat) = _; omega)
  · have hle' : wb.length / 8 ≤ 0xFFFFFFFF := by
      simp only [BitVec.ult, hshr] at hle; have := of_decide_eq_false hle
      have hc : (0xFFFFFFFF : BitVec 64).toNat = 0xFFFFFFFF := by decide
      omega
    exact hAfterWw (workLen >>> (3 : Nat)) (by rw [hshr]; omega)

theorem bare_validate_tid_wp (Γ : Env) (hVM : Γ.Has "bare_vm_exec" vmExecSpec) :
    ∀ xs m Q X, validateTidSpec xs m Q X → Func.wp Γ bare_validate_tid_body xs m Q X := by
  rintro ⟨rom, romLen, wire, wireLen, work, tidWlen, ⟨⟩⟩ mem Q X
    ⟨romBs, wbs, wb, R, hm, hrLen, hwLen, hwlLe, hfitR, hfitW, hfitB, hQ⟩
  unfold Func.wp bare_validate_tid_body
  wp_unfold
  have htidEq : (tidWlen >>> (32 : Nat)).toNat = tidWlen.toNat / 2 ^ 32 := by bv_omega
  have hwlenEq : (tidWlen &&& 0xFFFFFFFF).toNat = tidWlen.toNat % 2 ^ 32 :=
    bv64_and_mask_toNat tidWlen (k := 32) (by decide)
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · have hge' : 0x7FFFFFFF ≤ tidWlen.toNat / 2 ^ 32 := by
      simp only [BitVec.ule, htidEq] at hge; have := of_decide_eq_true hge
      have hc : (0x7FFFFFFF : BitVec 64).toNat = 0x7FFFFFFF := by decide
      omega
    exact hQ 0#64 wb mem rfl hm (Or.inl rfl) (fun h => absurd h (by decide))
      (fun _ _ _ hlt' => by omega)
  · have hlt' : tidWlen.toNat / 2 ^ 32 < 0x7FFFFFFF := by
      simp only [BitVec.ule, htidEq] at hlt; have := of_decide_eq_false hlt
      have hc : (0x7FFFFFFF : BitVec 64).toNat = 0x7FFFFFFF := by decide
      omega
    have hwwEq : ((tidWlen &&& 0xFFFFFFFF) >>> (3 : Nat)).toNat =
        (tidWlen.toNat % 2 ^ 32) / 8 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hwlenEq,
          show (2 : Nat) ^ 3 = 8 from rfl]
    have h8ww : 8 * ((tidWlen &&& 0xFFFFFFFF) >>> (3 : Nat)).toNat ≤ wb.length := by omega
    obtain ⟨ws, hwsLen, hmSp⟩ := bytes_to_array64_split (m := mem)
      (R := bytes rom romBs ⋆ bytes wire wbs ⋆ R) (by framecalc using hm) h8ww hfitB
    obtain ⟨hcfg0, hcfg1, hcfg2⟩ := bv64_pack_validate_tid
      (tid := tidWlen >>> (32 : Nat)) (ww := (tidWlen &&& 0xFFFFFFFF) >>> (3 : Nat))
      (by omega) (by omega)
    refine call_vm_exec hVM (R := bytes (work + BitVec.ofNat 64
        (8 * ((tidWlen &&& 0xFFFFFFFF) >>> (3 : Nat)).toNat))
        (wb.drop (8 * ((tidWlen &&& 0xFFFFFFFF) >>> (3 : Nat)).toNat)) ⋆ R)
      (by framecalc using hmSp) hrLen hwLen hfitR hfitW
      (by rw [hcfg0, hwsLen]; exact Nat.le_refl _) (by omega) ?_
    dsimp only
    intro rc ws' m1 hws'Len hm1 hSound hComp
    wp_unfold
    obtain ⟨hwb'Len, hmJoin⟩ := array64_to_bytes_join (work := work) (ws' := ws') (m := m1)
      (tail := wb.drop (8 * ((tidWlen &&& 0xFFFFFFFF) >>> (3 : Nat)).toNat))
      (ww := ((tidWlen &&& 0xFFFFFFFF) >>> (3 : Nat)).toNat) (by omega)
      (by rw [List.length_drop]; omega) (R := bytes rom romBs ⋆ bytes wire wbs ⋆ R)
      (by framecalc using hm1)
    have hwb'Eq : (bytesOf (t := i64) ws' ++
        wb.drop (8 * ((tidWlen &&& 0xFFFFFFFF) >>> (3 : Nat)).toNat)).length = wb.length := by
      rw [hwb'Len, List.length_drop]; omega
    have hne7f : ¬ (tidWlen.toNat / 2 ^ 32 = 0x7FFFFFFF) := by omega
    refine ⟨fun hrcMax => ?_, fun hrcNe => ?_⟩
    · refine hQ 0#64 _ m1 hwb'Eq (by framecalc using hmJoin) (Or.inl rfl)
        (fun h => absurd h (by decide)) ?_
      intro r ty hdec _ htidR hty hwLe hnLe hscrLe _
      refine hComp r ty hdec
        (by rw [hcfg1, htidEq, ite_eq_right_iff.mpr (fun h => absurd h hne7f)]; exact htidR)
        (by rw [hcfg1, htidEq, ite_eq_right_iff.mpr (fun h => absurd h hne7f)]; exact hty) hwLe
        (by rw [hcfg0, hwwEq]; exact hnLe) (by rw [hcfg0, hwwEq]; exact hscrLe)
        (fun _ _ h => absurd rfl (by rw [hcfg2] at h; exact h)) hrcMax
    · obtain ⟨r, rootTid, ty, tape, v, hdec, hrtEq, hrtLt, hty, _, hde, henc, _, _⟩ :=
        hSound hrcNe
      rw [hcfg1, htidEq, ite_eq_right_iff.mpr (fun h => absurd h hne7f)] at hrtEq; subst hrtEq
      exact hQ 1#64 _ m1 hwb'Eq (by framecalc using hmJoin) (Or.inr rfl)
        (fun _ => ⟨r, ty, v, hdec, hrtLt, hty, hde, henc⟩)
        (fun _ _ _ _ _ _ _ _ _ h => absurd h (by decide))

theorem bare_decode_tape_wp (Γ : Env) (hVM : Γ.Has "bare_vm_exec" vmExecSpec) :
    ∀ xs m Q X, decodeTapeSpec xs m Q X → Func.wp Γ bare_decode_tape_body xs m Q X := by
  rintro ⟨rom, romLen, wire, wireLen, work, workLen, ⟨⟩⟩ mem Q X
    ⟨romBs, wbs, wb, R, hm, hrLen, hwLen, hwbLen, hfitR, hfitW, hfitB, hQ⟩
  unfold Func.wp bare_decode_tape_body
  wp_unfold
  have hshr : (workLen >>> (3 : Nat)).toNat = wb.length / 8 := by bv_omega
  rintro ⟨Jww, ⟨⟩⟩ ⟨hJww, ⟨⟩⟩
  have hAfterWw : ∀ ww : Val i64, ww.toNat = min (wb.length / 8) 0xFFFFFFFF →
      Jww (ww, ()) mem := fun ww hwwEq => by
    refine hJww (ww, ()) mem ?_; wp_unfold
    have hwwLe : ww.toNat ≤ 0xFFFFFFFF := by omega
    have h8ww : 8 * ww.toNat ≤ wb.length := by omega
    obtain ⟨ws, hwsLen, hmSp⟩ := bytes_to_array64_split (m := mem)
      (R := bytes rom romBs ⋆ bytes wire wbs ⋆ R) (by framecalc using hm) h8ww hfitB
    obtain ⟨hcfg0, hcfg1, hcfg2⟩ := bv64_pack_decode_tape hwwLe
    refine call_vm_exec hVM (R := bytes (work + BitVec.ofNat 64 (8 * ww.toNat))
        (wb.drop (8 * ww.toNat)) ⋆ R) (by framecalc using hmSp) hrLen hwLen hfitR hfitW
      (by rw [hcfg0, hwsLen]; exact Nat.le_refl _) (by omega) ?_
    dsimp only
    intro rc ws' m1 hws'Len hm1 hSound hComp
    wp_unfold
    obtain ⟨hwb'Len, hmJoin⟩ := array64_to_bytes_join (work := work) (ws' := ws') (m := m1)
      (tail := wb.drop (8 * ww.toNat)) (ww := ww.toNat) (by omega)
      (by rw [List.length_drop]; omega) (R := bytes rom romBs ⋆ bytes wire wbs ⋆ R)
      (by framecalc using hm1)
    have hwb'Eq : (bytesOf (t := i64) ws' ++ wb.drop (8 * ww.toNat)).length = wb.length := by
      rw [hwb'Len, List.length_drop]; omega
    refine hQ rc _ m1 hwb'Eq (by framecalc using hmJoin) ?_ ?_
    · intro hrcNe
      obtain ⟨r, rootTid, ty, tape, v, hdec, hrtEq, _, hty, hrun, hde, henc, hencT, hEm⟩ :=
        hSound hrcNe
      rw [hcfg1] at hrtEq; simp only [↓reduceIte] at hrtEq; subst hrtEq
      simp only [eq_true hcfg2, ↓reduceIte] at hEm
      rcases hEm with ⟨hrcLen, h3Le, hbytesEq⟩
      refine ⟨r, ty, tape, v, hdec, hty, hrun, hde, henc, hencT, hrcLen, by omega, ?_⟩
      rw [show 24 * tape.length = 8 * (3 * tape.length) by omega,
          bytesOf64_take_eq (by omega), hbytesEq]
    · intro r ty hdec hty hwLe
      dsimp only
      intro hnLe hscrLe hcapT hrcMax
      have hroot : r.nodes.size - 1 < r.nodes.size := by
        have hpos := (romWf_sizes_lt r (encodeRom_of_decodeRom hdec).1).1; omega
      have hrootEq : (if (0x7FFFFFFF : Nat) = 0x7FFFFFFF then r.nodes.size - 1 else 0x7FFFFFFF) =
          r.nodes.size - 1 := rfl
      refine hComp r ty hdec (by rw [hcfg1, hrootEq]; exact hroot)
        (by rw [hcfg1, hrootEq]; exact hty) hwLe (by rw [hcfg0, hwwEq]; exact hnLe)
        (by rw [hcfg0, hwwEq]; exact hscrLe)
        (fun tape hex _ => by
          rw [hcfg1, hrootEq] at hex; rw [hcfg0, hwwEq]; exact hcapT tape hex) hrcMax
  wp_unfold
  refine ⟨fun hgt => ?_, fun hle => ?_⟩
  · have hgt' : 0xFFFFFFFF < wb.length / 8 := by
      simp only [BitVec.ult, hshr] at hgt; exact of_decide_eq_true hgt
    exact hAfterWw 0xFFFFFFFF#64 (by show (0xFFFFFFFF : Nat) = _; omega)
  · have hle' : wb.length / 8 ≤ 0xFFFFFFFF := by
      simp only [BitVec.ult, hshr] at hle; have := of_decide_eq_false hle
      have hc : (0xFFFFFFFF : BitVec 64).toNat = 0xFFFFFFFF := by decide
      omega
    exact hAfterWw (workLen >>> (3 : Nat)) (by rw [hshr]; omega)

/-! ## 3. WP Proof for Universal `BareVM` Driver (`bare_vm_exec_wp`) (`<= std3`) -/

private theorem vm_exec_exit_ok {c : VmConst} {Q : Post [i64]}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {ks : List (Nat × Nat)} {emitted : List TapeNode} {fuel : Nat}
    {pos twpos tnodes : Val i64} {m : Mem 64}
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks []).map fun (ep, rest) => (ep, emitted ++ rest))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (hSucc : ∀ rc ws' m', ws'.length = c.totalLen →
      (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
        array (t := i64) c.work ws' ⋆ c.R) m' →
      rc ≠ 0xFFFFFFFFFFFFFFFF#64 →
      (∃ (ty : ResolvedTy) (v : BareVal),
        romToResolvedTy? c.r c.rootTid = some ty ∧
        vmRunExact c.r (toBA c.wbs) c.rootTid = some emitted ∧
        decodeExact ty (toBA c.wbs) = some v ∧
        encode ty v = toBA c.wbs ∧
        encodeTapeNodes (toBA c.wbs) emitted = some (toBA c.wbs) ∧
        (if c.emitTapeVal ≠ 0 then
          rc.toNat = emitted.length ∧ 3 * emitted.length ≤ ws'.length ∧
          bytesOf (t := i64) (ws'.take (3 * emitted.length)) =
            (tapeNodesToBytes emitted).data.toList
         else rc = 0#64)) →
      Q (rc, ()) m') :
    (pos ≠ c.wireLen → Q (0xFFFFFFFFFFFFFFFF#64, ()) m) ∧
    (pos = c.wireLen →
      (c.emitTapeVal ≠ 0 → Q (tnodes, ()) m) ∧ (c.emitTapeVal = 0 → Q (0, ()) m)) := by
  have hfitW := vmConst_fitW hc
  have hrun0 : vmRunAt c.r (toBA c.wbs) c.rootTid 0 = some (pos.toNat, emitted) := by
    rw [hrun]; cases fuel <;> simp [vmRunFuel]
  obtain ⟨hwsLen, hwsTake, hmRe⟩ := vmHeap_reassemble hc hh
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · refine hRF _ m hwsLen hmRe fun ty hty _ => ?_
    have hneNat : pos.toNat ≠ c.wbs.length := fun h =>
      hne (BitVec.eq_of_toNat_eq (by rw [hc.2.2.1, h]))
    have hnone : vmRunExact c.r (toBA c.wbs) c.rootTid = none := by
      unfold vmRunExact; rw [hrun0]; simp [toBA_size, beq_false_of_ne hneNat]
    exact (vmRunExact_refines_decodeExact hc.1 hc.2.2.2.2.1 hty (toBA c.wbs)
      (by rw [toBA_size]; omega)).2.mp hnone
  · have heqNat : pos.toNat = c.wbs.length := by rw [← hc.2.2.1, heq]
    have hexact : vmRunExact c.r (toBA c.wbs) c.rootTid = some emitted := by
      unfold vmRunExact; rw [hrun0, heqNat]; simp [toBA_size]
    obtain ⟨ty, hty, _, _, _⟩ := romToResolvedTy?_wf hc.1 c.rootTid hc.2.2.2.2.1
    obtain ⟨hencT, v, hde, henc⟩ := (vmRunExact_refines_decodeExact hc.1 hc.2.2.2.2.1 hty
      (toBA c.wbs) (by rw [toBA_size]; omega)).1 emitted hexact
    refine ⟨fun hemNe => ?_, fun hemEq => ?_⟩
    · unfold VmEmitInv at hEmit
      simp only [eq_true hemNe, ↓reduceIte] at hEmit
      rcases hEmit with ⟨htnEq, htwEq, htwLe, hbytesEq⟩
      have hrcNe : tnodes ≠ 0xFFFFFFFFFFFFFFFF#64 := by
        intro h; have hc1 := congrArg BitVec.toNat h
        have hc2 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
        have htot := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hbd := hc.2.2.2.2.2.2.2.2.2.2.2.1
        omega
      refine hSucc tnodes _ m hwsLen hmRe hrcNe ⟨ty, v, hty, hexact, hde, henc, hencT, ?_⟩
      simp only [eq_true hemNe, ↓reduceIte]
      have h3le : 3 * emitted.length ≤ c.tapeWlim := by omega
      have hbd := hc.2.2.2.2.2.2.2.2.2.2.2.1
      refine ⟨htnEq, by omega, ?_⟩
      have htake3 : (wsTape ++ wsTmp4 ++ wsStk ++ wsKdescs ++ wsStmp ++ c.wsTail).take
          (3 * emitted.length) = wsTape.take (3 * emitted.length) :=
        calc (wsTape ++ wsTmp4 ++ wsStk ++ wsKdescs ++ wsStmp ++ c.wsTail).take
              (3 * emitted.length)
            = ((wsTape ++ wsTmp4 ++ wsStk ++ wsKdescs ++ wsStmp ++ c.wsTail).take
                c.tapeWlim).take (3 * emitted.length) := by
              rw [List.take_take, Nat.min_eq_left h3le]
          _ = wsTape.take (3 * emitted.length) := by rw [hwsTake]
      rw [htake3]; exact hbytesEq
    · refine hSucc 0#64 _ m hwsLen hmRe (by decide) ⟨ty, v, hty, hexact, hde, henc, hencT, ?_⟩
      have hneg : ¬ (c.emitTapeVal ≠ 0) := fun h => h hemEq
      simp only [eq_false hneg, ↓reduceIte]

private theorem vm_exec_init_inv {c : VmConst}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)} {m : Mem 64}
    (hc : VmConstOk c)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m) :
    let m4 := storeMem (storeMem (storeMem (storeMem m i64 (c.stk + 0 * 8) 0)
      i64 (c.stk + 1 * 8) (BitVec.ofNat 64 c.rootTid)) i64 (c.stk + 2 * 8) 0)
      i64 (c.stk + 3 * 8) 0
    storeOk m i64 (c.stk + 0 * 8) ∧
    storeOk (storeMem m i64 (c.stk + 0 * 8) 0) i64 (c.stk + 1 * 8) ∧
    storeOk (storeMem (storeMem m i64 (c.stk + 0 * 8) 0) i64 (c.stk + 1 * 8)
      (BitVec.ofNat 64 c.rootTid)) i64 (c.stk + 2 * 8) ∧
    storeOk (storeMem (storeMem (storeMem m i64 (c.stk + 0 * 8) 0) i64 (c.stk + 1 * 8)
      (BitVec.ofNat 64 c.rootTid)) i64 (c.stk + 2 * 8) 0) i64 (c.stk + 3 * 8) ∧
    VmLoopInv c (stackWeight c.B c.r [.val c.rootTid]) (1, 0, 0, 0, 0, ()) m4 := by
  rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
  have hscPos : 1 ≤ c.stackCap := by rw [hc.2.2.2.2.2.1]; omega
  have hmStk : (array64 c.stk wsStk ⋆
      (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
        array64 c.tmp4 wsTmp4 ⋆ array64 c.kdescs wsKdescs ⋆ array64 c.stmp wsStmp ⋆
        array64 c.tail c.wsTail ⋆ c.R)) m := by framecalc using hm
  obtain ⟨hs0, hs1, hs2, hs3, hlen', hm4⟩ := array64_store4_at (top := 0#64) (v0 := 0#64)
    (v1 := BitVec.ofNat 64 c.rootTid) (v2 := 0#64) (v3 := 0#64) (by simp [h3]; omega)
    (by decide) hmStk
  simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_add] at hlen' hm4
  refine ⟨hs0, hs1, hs2, hs3, ?_⟩
  have hdepLe : nodeDepth c.r c.rootTid ≤ c.r.maxDepth.toNat := by
    have hwf := hc.1; unfold BareRom.Wf romWfB at hwf
    simp only [Bool.and_eq_true] at hwf
    exact allRomNodesDepthLeB_at c.r.nodes.size c.rootTid hc.2.2.2.2.1 hwf.2
  have hst0 : VmStateWf c.r (toBA c.wbs) 0 [] [.val c.rootTid] :=
    ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => by simp at h, trivial, trivial,
     fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact ⟨hc.2.2.2.2.1, hdepLe⟩⟩
  refine ⟨wsTape, wsTmp4,
    (((wsStk.set 0 0#64).set 1 (BitVec.ofNat 64 c.rootTid)).set 2 0#64).set 3 0#64,
    wsKdescs, wsStmp, [.val c.rootTid], [], [],
    stackWeight c.B c.r [.val c.rootTid] + 1,
    ⟨h1, h2, by rw [hlen', h3], h4, h5, by framecalc using hm4⟩,
    hst0, rfl, rfl, stkEnc_init (by rw [h3]; omega), rfl, rfl, Nat.lt_succ_self _, ?_, ?_⟩
  · change vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) (stackWeight c.B c.r [.val c.rootTid] + 1) 0 []
        [.val c.rootTid]).map fun (ep, rest) => (ep, [] ++ rest)
    unfold vmRunAt VmConst.B; rw [toBA_size]
    cases vmRunFuel c.r (toBA c.wbs) (stackWeight (c.wbs.length + c.r.fields.size + 2) c.r
      [.val c.rootTid] + 1) 0 [] [.val c.rootTid] <;> rfl
  · unfold VmEmitInv
    by_cases he : c.emitTapeVal ≠ 0
    · simp only [eq_true he, ↓reduceIte]; exact ⟨rfl, rfl, Nat.zero_le _, rfl⟩
    · simp only [eq_false he, ↓reduceIte]; exact ⟨rfl, rfl⟩

private theorem vm_exec_load_frame {c : VmConst}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {fs : List VmFrame} {sp : Val i64} {m : Mem 64}
    (hc : VmConstOk c)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hsp : sp.toNat = fs.length) (hstk : StkEnc wsStk fs) (hpos : 0 < sp.toNat) :
    ∃ f rest, fs = f :: rest ∧
      let top := (sp - 1) <<< (2 : Nat)
      let fw := frameWords f
      top.toNat = 4 * rest.length ∧
      loadVal m i64 (c.stk + top * 8) = some fw.1 ∧
      loadVal m i64 (c.stk + (top + 1) * 8) = some fw.2.1 ∧
      loadVal m i64 (c.stk + (top + 2) * 8) = some fw.2.2.1 ∧
      loadVal m i64 (c.stk + (top + 3) * 8) = some fw.2.2.2 := by
  cases fs with
  | nil => simp at hsp; omega
  | cons f rest =>
    refine ⟨f, rest, rfl, ?_⟩
    have hscLt := vmConst_stackCap_lt hc
    have hstkLen : 4 * (rest.length + 1) ≤ wsStk.length := by simpa using hstk.1
    rcases hh with ⟨_, _, h3, _, _, hm⟩
    have htopNat : ((sp - 1) <<< (2 : Nat)).toNat = 4 * rest.length := by
      have hsp1 : (sp - 1).toNat = rest.length := by simp at hsp; bv_omega
      rw [bv64_shl2_toNat (by omega), hsp1]
    have htop := stkEnc_top hstk
    have hmStk : (array64 c.stk wsStk ⋆
        (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
          array64 c.work wsTape ⋆ array64 c.tmp4 wsTmp4 ⋆ array64 c.kdescs wsKdescs ⋆
          array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)) m := by framecalc using hm
    have hl0 := loadVal_array64 (i := 4 * rest.length) (by omega) hmStk
    have hl1 := loadVal_array64 (i := 4 * rest.length + 1) (by omega) hmStk
    have hl2 := loadVal_array64 (i := 4 * rest.length + 2) (by omega) hmStk
    have hl3 := loadVal_array64 (i := 4 * rest.length + 3) (by omega) hmStk
    dsimp only at htop
    have h0g : wsStk.getD (4 * rest.length) 0#64 = wsStk[4 * rest.length]'(by omega) := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 4 * rest.length < wsStk.length)]
    have h1g : wsStk.getD (4 * rest.length + 1) 0#64 = wsStk[4 * rest.length + 1]'(by omega) := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 4 * rest.length + 1 < wsStk.length)]
    have h2g : wsStk.getD (4 * rest.length + 2) 0#64 = wsStk[4 * rest.length + 2]'(by omega) := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 4 * rest.length + 2 < wsStk.length)]
    have h3g : wsStk.getD (4 * rest.length + 3) 0#64 = wsStk[4 * rest.length + 3]'(by omega) := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 4 * rest.length + 3 < wsStk.length)]
    rw [h0g, h1g, h2g, h3g] at htop
    have ha0 : c.stk + BitVec.ofNat 64 (8 * (4 * rest.length)) =
        c.stk + ((sp - 1) <<< (2 : Nat)) * 8 := by
      congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
    have ha1 : c.stk + BitVec.ofNat 64 (8 * (4 * rest.length + 1)) =
        c.stk + (((sp - 1) <<< (2 : Nat)) + 1) * 8 := by
      congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
    have ha2 : c.stk + BitVec.ofNat 64 (8 * (4 * rest.length + 2)) =
        c.stk + (((sp - 1) <<< (2 : Nat)) + 2) * 8 := by
      congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
    have ha3 : c.stk + BitVec.ofNat 64 (8 * (4 * rest.length + 3)) =
        c.stk + (((sp - 1) <<< (2 : Nat)) + 3) * 8 := by
      congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
    rw [ha0, htop.2.1] at hl0; rw [ha1, htop.2.2.1] at hl1
    rw [ha2, htop.2.2.2.1] at hl2; rw [ha3, htop.2.2.2.2] at hl3
    exact ⟨htopNat, hl0, hl1, hl2, hl3⟩

private theorem vm_exec_load_opc {c : VmConst}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {tid : Nat} {m : Mem 64}
    (hc : VmConstOk c)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (htid : tid < c.r.nodes.size) :
    let fa := BitVec.ofNat 64 tid
    let no := 24 + (fa <<< (4 : Nat))
    loadVal m i8 (c.rom + no) = some (c.r.nodes[tid]'htid).opc.toBitVec ∧
    ∀ k : UInt8, (BitVec.setWidth 64 (c.r.nodes[tid]'htid).opc.toBitVec = BitVec.ofNat 64 k.toNat) ↔
      (c.r.nodes[tid]'htid).opc = k := by
  have hN32 : c.r.nodes.size < 2 ^ 32 := (romWf_sizes_lt c.r hc.1).2.1
  have hlenR : (encodeRom c.r).data.toList.length =
      24 + 16 * c.r.nodes.size + 8 * c.r.tags.size + 4 * c.r.fields.size :=
    encodeRom_toList_length c.r
  have hfitRL : (encodeRom c.r).data.toList.length < 2 ^ 60 := hc.2.1
  have htidNat : (BitVec.ofNat 64 tid).toNat = tid := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnoNat : (24 + (BitVec.ofNat 64 tid <<< (4 : Nat))).toNat = 24 + 16 * tid := by
    have hsh : (BitVec.ofNat 64 tid <<< (4 : Nat)).toNat = 16 * tid := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 from rfl, htidNat,
        Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl, hsh,
      Nat.mod_eq_of_lt (by omega)]
  rcases hh with ⟨_, _, _, _, _, hm⟩
  have hld := load_bytes_at (base := c.rom) (bs := (encodeRom c.r).data.toList) (m := m)
    (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆ array64 c.tmp4 wsTmp4 ⋆
      array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆ array64 c.stmp wsStmp ⋆
      array64 c.tail c.wsTail ⋆ c.R)
    (i := 24 + 16 * tid) (by omega) (by omega) (by framecalc using hm)
  have ha : c.rom + BitVec.ofNat 64 (24 + 16 * tid) =
      c.rom + (24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [hnoNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hget : (encodeRom c.r).data.toList[24 + 16 * tid]'(by omega) =
      (c.r.nodes[tid]'htid).opc := encodeRom_node_opc c.r htid
  have hbv : BitVec.ofNat 8 (c.r.nodes[tid]'htid).opc.toNat =
      (c.r.nodes[tid]'htid).opc.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt8.toNat_toBitVec,
      Nat.mod_eq_of_lt (c.r.nodes[tid]'htid).opc.toNat_lt]
  rw [ha, hget, hbv] at hld
  refine ⟨hld, fun k => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (c.r.nodes[tid]'htid).opc.toBitVec.isLt
        (show (2 : Nat) ^ 8 < 2 ^ 64 by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans k.toNat_lt (show (2 : Nat) ^ 8 < 2 ^ 64 by decide))] at h1
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
  · subst h; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec,
      Nat.mod_eq_of_lt (Nat.lt_trans (c.r.nodes[tid]'htid).opc.toNat_lt
        (show (2 : Nat) ^ 8 < 2 ^ 64 by decide))]

private theorem vm_exec_hdr_arith {r : BareRom} (hwf : r.Wf) :
    (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat).toNat = r.nodes.size ∧
    (BitVec.ofNat 64 r.maxDepth.toNat).toNat = r.maxDepth.toNat ∧
    (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat).toNat = r.tags.size ∧
    (24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat))).toNat =
      24 + 16 * r.nodes.size ∧
    ((24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat))) +
      (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat <<< (3 : Nat))).toNat =
      24 + 16 * r.nodes.size + 8 * r.tags.size := by
  obtain ⟨_, hN32, hT32, _, _⟩ := romWf_sizes_lt r hwf
  have hnTBv : (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat).toNat = r.nodes.size := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hN32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmDBv : (BitVec.ofNat 64 r.maxDepth.toNat).toNat = r.maxDepth.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans r.maxDepth.toNat_lt (by decide))]
  have hnGBv : (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat).toNat = r.tags.size := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hT32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htbEq : (24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat))).toNat =
      24 + 16 * r.nodes.size := by
    have hsh : (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat)).toNat =
        16 * r.nodes.size := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 from rfl, hnTBv,
        Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl, hsh,
      Nat.mod_eq_of_lt (by omega)]
  have hfbEq : ((24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat))) +
      (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat <<< (3 : Nat))).toNat =
      24 + 16 * r.nodes.size + 8 * r.tags.size := by
    have hsh : (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat <<< (3 : Nat)).toNat =
        8 * r.tags.size := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl, hnGBv,
        Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, htbEq, hsh, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hnTBv, hmDBv, hnGBv, htbEq, hfbEq⟩

private theorem vm_exec_scratch_arith {r : BareRom} {wbs : List UInt8} {wireLen : Val i64}
    (hwLen : wireLen.toNat = wbs.length) (hleW : wbs.length ≤ 0x0FFFFFFF) :
    (BitVec.ofNat 64 r.maxDepth.toNat + 1).toNat = r.maxDepth.toNat + 1 ∧
    ((BitVec.ofNat 64 r.maxDepth.toNat + 1) <<< (2 : Nat)).toNat = 4 * (r.maxDepth.toNat + 1) ∧
    (wireLen <<< (2 : Nat)).toNat = 4 * wbs.length ∧
    (4 + ((BitVec.ofNat 64 r.maxDepth.toNat + 1) <<< (2 : Nat)) +
      (wireLen <<< (2 : Nat))).toNat = vmScratchWords r wbs.length := by
  have hmd32 : r.maxDepth.toNat < 2 ^ 32 := r.maxDepth.toNat_lt
  have hmDBv : (BitVec.ofNat 64 r.maxDepth.toNat).toNat = r.maxDepth.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hscEq : (BitVec.ofNat 64 r.maxDepth.toNat + 1).toNat = r.maxDepth.toNat + 1 := by
    rw [BitVec.toNat_add, hmDBv, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hsh1 : ((BitVec.ofNat 64 r.maxDepth.toNat + 1) <<< (2 : Nat)).toNat =
      4 * (r.maxDepth.toNat + 1) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl, hscEq,
      Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hsh2 : (wireLen <<< (2 : Nat)).toNat = 4 * wbs.length := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl, hwLen,
      Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hsnEq : (4 + ((BitVec.ofNat 64 r.maxDepth.toNat + 1) <<< (2 : Nat)) +
      (wireLen <<< (2 : Nat))).toNat = vmScratchWords r wbs.length := by
    unfold vmScratchWords
    have ha1 : (4 + ((BitVec.ofNat 64 r.maxDepth.toNat + 1) <<< (2 : Nat))).toNat =
        4 + 4 * (r.maxDepth.toNat + 1) := by
      rw [BitVec.toNat_add, show (4 : BitVec 64).toNat = 4 from rfl, hsh1,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, ha1, hsh2, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hscEq, hsh1, hsh2, hsnEq⟩

private theorem vm_exec_ptr_eqs (c : VmConst)
    (hmd : c.r.maxDepth.toNat + 1 < 2 ^ 30)
    (hwl : c.wbs.length < 2 ^ 30)
    (h1 : c.tapeWlim = c.twlim.toNat) (h2 : c.stackCap = c.r.maxDepth.toNat + 1)
    (h3 : c.wireLen.toNat = c.wbs.length) :
    let sc := BitVec.ofNat 64 c.r.maxDepth.toNat + 1
    c.work + c.twlim * 8 = c.tmp4 ∧
    c.work + c.twlim * 8 + 4 * 8 = c.stk ∧
    c.work + c.twlim * 8 + 4 * 8 + (sc <<< (2 : Nat)) * 8 = c.kdescs ∧
    c.work + c.twlim * 8 + 4 * 8 + (sc <<< (2 : Nat)) * 8 +
      (c.wireLen <<< (1 : Nat)) * 8 = c.stmp := by
  have hmDBv : (BitVec.ofNat 64 c.r.maxDepth.toNat).toNat = c.r.maxDepth.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans c.r.maxDepth.toNat_lt (by decide))]
  have hscEq : (BitVec.ofNat 64 c.r.maxDepth.toNat + 1).toNat = c.r.maxDepth.toNat + 1 := by
    rw [BitVec.toNat_add, hmDBv, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hTmp : c.work + c.twlim * 8 = c.tmp4 := by
    unfold VmConst.tmp4
    exact congrArg (c.work + ·) (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat, h1,
        Nat.mul_comm]))
  have hStk : c.work + c.twlim * 8 + 4 * 8 = c.stk := by rw [hTmp]; rfl
  have hKd : c.work + c.twlim * 8 + 4 * 8 +
      ((BitVec.ofNat 64 c.r.maxDepth.toNat + 1) <<< (2 : Nat)) * 8 = c.kdescs := by
    rw [hStk]; unfold VmConst.kdescs
    have h := bv64_mul8_shl2 (x := BitVec.ofNat 64 c.r.maxDepth.toNat + 1) (by omega)
    rw [hscEq, ← h2] at h; exact congrArg (c.stk + ·) h
  have hStmp : c.work + c.twlim * 8 + 4 * 8 +
      ((BitVec.ofNat 64 c.r.maxDepth.toNat + 1) <<< (2 : Nat)) * 8 +
      (c.wireLen <<< (1 : Nat)) * 8 = c.stmp := by
    rw [hKd]; unfold VmConst.stmp
    have h := bv64_shl1_mul8 (x := c.wireLen) (by omega)
    rw [h3] at h; exact congrArg (c.kdescs + ·) h
  exact ⟨hTmp, hStk, hKd, hStmp⟩

private theorem vm_exec_opc8_fail_oob {c : VmConst} {Q : Post [i64]}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {tid : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat} {pos : Val i64} {m : Mem 64}
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.val tid :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (htid : tid < c.r.nodes.size) (hopc : (c.r.nodes[tid]'htid).opc = opOpt)
    (hge : c.wireLen.toNat ≤ pos.toNat) : Q (0xFFFFFFFFFFFFFFFF#64, ()) m := by
  have hstepN : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) = none := by
    unfold vmStep
    simp only [htid, ↓reduceDIte, hopc, beq_self_eq_true, ↓reduceIte, toBA_size]
    have : ¬ pos.toNat < c.wbs.length := by rw [← hc.2.2.1]; omega
    simp [this]
  exact vmHeap_fail_none hc hRF hh (by omega) (List.cons_ne_nil _ _) hrun hstepN

private theorem vm_exec_opc8_load {c : VmConst}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {pos : Val i64} {m : Mem 64} (hc : VmConstOk c)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hlt : pos.toNat < c.wireLen.toNat) :
    ∃ hposLt : pos.toNat < c.wbs.length,
      loadVal m i8 (c.wire + pos) = some (c.wbs[pos.toNat]'hposLt).toBitVec := by
  have hfitW := vmConst_fitW hc
  have hposLt : pos.toNat < c.wbs.length := by rw [← hc.2.2.1]; exact hlt
  rcases hh with ⟨_, _, _, _, _, hm⟩
  have hld := load_bytes_at (base := c.wire) (bs := c.wbs) (m := m)
    (R := bytes c.rom (encodeRom c.r).data.toList ⋆ array64 c.work wsTape ⋆
      array64 c.tmp4 wsTmp4 ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
      array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)
    hposLt (by omega) (by framecalc using hm)
  have haW : c.wire + BitVec.ofNat 64 pos.toNat = c.wire + pos := by
    congr 1; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt pos.isLt])
  have hbvEq : BitVec.ofNat 8 (c.wbs[pos.toNat]'hposLt).toNat =
      (c.wbs[pos.toNat]'hposLt).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt8.toNat_toBitVec,
      Nat.mod_eq_of_lt (c.wbs[pos.toNat]'hposLt).toNat_lt]
  rw [haW, hbvEq] at hld
  exact ⟨hposLt, hld⟩

private theorem vm_exec_opc8_none {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {tid : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat}
    {sp pos ktop twpos tnodes : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    {kEmit0 : Tup Val [i64] → Expr Val Cont [i64]}
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec)
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest))
    (hsp : sp.toNat = rest.length + 1) (hktop : ktop.toNat = ks.length)
    (hstk : StkEnc wsStk (.val tid :: rest)) (hks : pairsSlice wsKdescs 0 ks.length = ks)
    (hw : stackWeight c.B c.r (.val tid :: rest) = w) (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.val tid :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (htid : tid < c.r.nodes.size) (hopc : (c.r.nodes[tid]'htid).opc = opOpt)
    (hposLt : pos.toNat < c.wbs.length)
    (hbv0 : BitVec.setWidth 64 (c.wbs[pos.toNat]'hposLt).toBitVec = 0#64)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m')
    (hkEmit0 : ∀ res m',
      ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
       (res ≠ 0xFFFFFFFFFFFFFFFF#64 → J (sp - 1, pos + 1, ktop, res, tnodes + 1, ()) m')) →
      wp Γ Q X (kEmit0 (res, ())) m') :
    (c.emitTapeVal ≠ 0 →
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bare_emit_tape"
        (Arg.var c.work, Arg.var twpos, Arg.var c.twlim,
          Arg.var (9#64), Arg.var (0#64), Arg.var (0#64), ()) kEmit0) m) ∧
    (c.emitTapeVal = 0 → J (sp - 1, pos + 1, ktop, twpos, tnodes, ()) m) := by
  have hb0 : (c.wbs[pos.toNat]'hposLt) = 0 := by
    have h1 := congrArg BitVec.toNat hbv0
    simp only [BitVec.toNat_setWidth, show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (c.wbs[pos.toNat]'hposLt).toBitVec.isLt
        (show (2 : Nat) ^ 8 < 2 ^ 64 by decide))] at h1
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
  have hget : (toBA c.wbs)[pos.toNat]'(by rw [toBA_size]; exact hposLt) = 0 := hb0
  have hpos1 : (pos + 1).toNat = pos.toNat + 1 := by have := hc.2.2.2.1; bv_omega
  have hsp1 : (sp - 1).toNat = rest.length := by bv_omega
  have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) =
      some ((pos + 1).toNat, ks, rest, some ⟨tapeKindOpt, 0, 0⟩) := by
    unfold vmStep
    simp only [htid, ↓reduceDIte, hopc, beq_self_eq_true, ↓reduceIte, toBA_size, hposLt,
      hget, hpos1]
  exact vm_emit_from_loop hET hc hRF hh hst hw hfuel (List.cons_ne_nil _ _) hrun hstep
    hsp1 hktop (stkEnc_pop hstk) hks hEmit ih
    (Jemit := fun xs m' => J (sp - 1, pos + 1, ktop, xs.1, xs.2.1, ()) m')
    (fun _ _ _ h => h) hkEmit0

private theorem vm_exec_opc8_none_noemit {c : VmConst}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {tid : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat}
    {sp pos ktop twpos tnodes : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    (hc : VmConstOk c)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest))
    (hsp : sp.toNat = rest.length + 1) (hktop : ktop.toNat = ks.length)
    (hstk : StkEnc wsStk (.val tid :: rest)) (hks : pairsSlice wsKdescs 0 ks.length = ks)
    (hw : stackWeight c.B c.r (.val tid :: rest) = w) (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.val tid :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (htid : tid < c.r.nodes.size) (hopc : (c.r.nodes[tid]'htid).opc = opOpt)
    (hposLt : pos.toNat < c.wbs.length)
    (hbv0 : BitVec.setWidth 64 (c.wbs[pos.toNat]'hposLt).toBitVec = 0#64)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m')
    (hem0 : c.emitTapeVal = 0) :
    J (sp - 1, pos + 1, ktop, twpos, tnodes, ()) m := by
  have hb0 : (c.wbs[pos.toNat]'hposLt) = 0 := by
    have h1 := congrArg BitVec.toNat hbv0
    simp only [BitVec.toNat_setWidth, show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (c.wbs[pos.toNat]'hposLt).toBitVec.isLt
        (show (2 : Nat) ^ 8 < 2 ^ 64 by decide))] at h1
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
  have hget : (toBA c.wbs)[pos.toNat]'(by rw [toBA_size]; exact hposLt) = 0 := hb0
  have hpos1 : (pos + 1).toNat = pos.toNat + 1 := by have := hc.2.2.2.1; bv_omega
  have hsp1 : (sp - 1).toNat = rest.length := by bv_omega
  have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) =
      some ((pos + 1).toNat, ks, rest, some ⟨tapeKindOpt, 0, 0⟩) := by
    unfold vmStep
    simp only [htid, ↓reduceDIte, hopc, beq_self_eq_true, ↓reduceIte, toBA_size, hposLt,
      hget, hpos1]
  obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 (vmConst_fitW hc) hst
    (by unfold VmConst.B at hw; omega) (List.cons_ne_nil _ _) hrun hstep
  have hEmit' : VmEmitInv c wsTape twpos tnodes (emitted ++ [⟨tapeKindOpt, 0, 0⟩]) := by
    unfold VmEmitInv at hEmit ⊢
    have hneg : ¬ (c.emitTapeVal ≠ 0) := fun h => h hem0
    simp only [eq_false hneg, ↓reduceIte] at hEmit ⊢; exact hEmit
  exact ih _ (by unfold VmConst.B at hw ⊢; omega) _ m
    ⟨wsTape, wsTmp4, wsStk, wsKdescs, wsStmp, rest, ks, emitted ++ [⟨tapeKindOpt, 0, 0⟩],
     fuel - 1, hh, hst', hsp1, hktop, stkEnc_pop hstk, hks, rfl, hf', hrun', hEmit'⟩

private theorem vm_exec_opc8_some {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {tid : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat}
    {sp pos ktop twpos tnodes top : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    {kRd : Tup Val [i64] → Expr Val Cont [i64]}
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec)
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest))
    (hsp : sp.toNat = rest.length + 1) (htop : top.toNat = 4 * rest.length)
    (hktop : ktop.toNat = ks.length)
    (hstk : StkEnc wsStk (.val tid :: rest)) (hks : pairsSlice wsKdescs 0 ks.length = ks)
    (hw : stackWeight c.B c.r (.val tid :: rest) = w) (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.val tid :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (htid : tid < c.r.nodes.size) (hopc : (c.r.nodes[tid]'htid).opc = opOpt)
    (hposLt : pos.toNat < c.wbs.length)
    (hbv1 : BitVec.setWidth 64 (c.wbs[pos.toNat]'hposLt).toBitVec = 1#64)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m')
    (hkRd : ∀ innerTid,
      (storeOk m i64 (c.stk + (top + 1) * 8) ∧
       let m1 := storeMem m i64 (c.stk + (top + 1) * 8) innerTid
       (∀ (kEmit1 : Tup Val [i64] → Expr Val Cont [i64]),
         (∀ res m',
           ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
            (res ≠ 0xFFFFFFFFFFFFFFFF#64 → J (sp, pos + 1, ktop, res, tnodes + 1, ()) m')) →
           wp Γ Q X (kEmit1 (res, ())) m') →
         c.emitTapeVal ≠ 0 →
         wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bare_emit_tape"
           (Arg.var c.work, Arg.var twpos, Arg.var c.twlim,
             Arg.var (9#64), Arg.var (1#64), Arg.var (0#64), ()) kEmit1) m1) ∧
       (c.emitTapeVal = 0 → J (sp, pos + 1, ktop, twpos, tnodes, ()) m1)) →
      wp Γ Q X (kRd (innerTid, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u32"
      (Arg.var c.rom, Arg.var ((24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) + 4), ()) kRd) m := by
  have hN32 : c.r.nodes.size < 2 ^ 32 := (romWf_sizes_lt c.r hc.1).2.1
  have hscLt := vmConst_stackCap_lt hc
  have hlenR : (encodeRom c.r).data.toList.length =
      24 + 16 * c.r.nodes.size + 8 * c.r.tags.size + 4 * c.r.fields.size :=
    encodeRom_toList_length c.r
  have hfitRL : (encodeRom c.r).data.toList.length < 2 ^ 60 := hc.2.1
  have hstkLen : 4 * (rest.length + 1) ≤ wsStk.length := by simpa using hstk.1
  have hb1 : (c.wbs[pos.toNat]'hposLt) = 1 := by
    have h1 := congrArg BitVec.toNat hbv1
    simp only [BitVec.toNat_setWidth, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (c.wbs[pos.toNat]'hposLt).toBitVec.isLt
        (show (2 : Nat) ^ 8 < 2 ^ 64 by decide))] at h1
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
  have hget : (toBA c.wbs)[pos.toNat]'(by rw [toBA_size]; exact hposLt) = 1 := hb1
  have htidNat : (BitVec.ofNat 64 tid).toNat = tid := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hoff : ((24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) + 4).toNat = 24 + 16 * tid + 4 := by
    have hsh : (BitVec.ofNat 64 tid <<< (4 : Nat)).toNat = 16 * tid := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 from rfl, htidNat,
        Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    have hno : (24 + (BitVec.ofNat 64 tid <<< (4 : Nat))).toNat = 24 + 16 * tid := by
      rw [BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl, hsh,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hno, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
  refine call_rd_u32 hRD32 (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
      array64 c.tmp4 wsTmp4 ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
      array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)
    (by framecalc using hm) hoff (by omega) hfitRL
    (by rw [toBA_encodeRom]; exact encodeRom_node_a c.r htid) ?_
  refine hkRd _ ?_
  have hmStk : (array64 c.stk wsStk ⋆
      (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
        array64 c.work wsTape ⋆ array64 c.tmp4 wsTmp4 ⋆ array64 c.kdescs wsKdescs ⋆
        array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)) m := by framecalc using hm
  obtain ⟨hs1, hm1⟩ := store_array64 (BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat)
    (i := 4 * rest.length + 1) (by omega) hmStk
  have ha1 : c.stk + BitVec.ofNat 64 (8 * (4 * rest.length + 1)) = c.stk + (top + 1) * 8 := by
    congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
  rw [ha1] at hs1 hm1
  refine ⟨hs1, ?_⟩
  have hpos1 : (pos + 1).toNat = pos.toNat + 1 := by have := hc.2.2.2.1; bv_omega
  have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) =
      some ((pos + 1).toNat, ks, .val (c.r.nodes[tid]'htid).a.toNat :: rest,
        some ⟨tapeKindOpt, 1, 0⟩) := by
    unfold vmStep
    simp only [htid, ↓reduceDIte, hopc, beq_self_eq_true, ↓reduceIte, toBA_size, hposLt,
      hget, show ((1 : UInt8) == 0) = false by decide, Bool.false_eq_true, hpos1]
  have hstk' : StkEnc (wsStk.set (4 * rest.length + 1)
      (BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat))
      (.val (c.r.nodes[tid]'htid).a.toNat :: rest) :=
    stkEnc_set_top_field1 (f' := .val (c.r.nodes[tid]'htid).a.toNat) hstk rfl rfl rfl
  refine ⟨fun kEmit1 hkEmit1 =>
    (vm_emit_from_loop hET hc hRF
      ⟨h1, h2, by rw [List.length_set, h3], h4, h5, by framecalc using hm1⟩
      hst hw hfuel (List.cons_ne_nil _ _) hrun hstep
      hsp hktop hstk' hks hEmit ih
      (Jemit := fun xs m' => J (sp, pos + 1, ktop, xs.1, xs.2.1, ()) m')
      (fun _ _ _ h => h) hkEmit1).1,
    fun hem0 => ?_⟩
  obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 (vmConst_fitW hc) hst
    (by unfold VmConst.B at hw; omega) (List.cons_ne_nil _ _) hrun hstep
  have hEmit' : VmEmitInv c wsTape twpos tnodes (emitted ++ [⟨tapeKindOpt, 1, 0⟩]) := by
    unfold VmEmitInv at hEmit ⊢
    have hneg : ¬ (c.emitTapeVal ≠ 0) := fun h => h hem0
    simp only [eq_false hneg, ↓reduceIte] at hEmit ⊢; exact hEmit
  exact ih _ (by unfold VmConst.B at hw ⊢; omega) _ _
    ⟨wsTape, wsTmp4, wsStk.set (4 * rest.length + 1)
      (BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat), wsKdescs, wsStmp,
     .val (c.r.nodes[tid]'htid).a.toNat :: rest, ks, emitted ++ [⟨tapeKindOpt, 1, 0⟩],
     fuel - 1, ⟨h1, h2, by rw [List.length_set, h3], h4, h5, by framecalc using hm1⟩,
     hst', hsp, hktop, hstk', hks, rfl, hf', hrun', hEmit'⟩

private theorem vm_exec_opc8_bad {c : VmConst} {Q : Post [i64]}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {tid : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat} {pos : Val i64} {m : Mem 64}
    (hc : VmConstOk c) (hRF : VmRetFail c Q)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.val tid :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (htid : tid < c.r.nodes.size) (hopc : (c.r.nodes[tid]'htid).opc = opOpt)
    (hposLt : pos.toNat < c.wbs.length)
    (hne0 : BitVec.setWidth 64 (c.wbs[pos.toNat]'hposLt).toBitVec ≠ 0#64)
    (hne1 : BitVec.setWidth 64 (c.wbs[pos.toNat]'hposLt).toBitVec ≠ 1#64) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) m := by
  have hbn0 : (c.wbs[pos.toNat]'hposLt) ≠ 0 := fun h => hne0 (by simp [h])
  have hbn1 : (c.wbs[pos.toNat]'hposLt) ≠ 1 := fun h => hne1 (by simp [h])
  have hget0 : ((toBA c.wbs)[pos.toNat]'(by rw [toBA_size]; exact hposLt) == 0) = false :=
    beq_false_of_ne hbn0
  have hget1 : ((toBA c.wbs)[pos.toNat]'(by rw [toBA_size]; exact hposLt) == 1) = false :=
    beq_false_of_ne hbn1
  have hstepN : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) = none := by
    unfold vmStep
    simp only [htid, ↓reduceDIte, hopc, beq_self_eq_true, ↓reduceIte, toBA_size, hposLt,
      hget0, hget1, Bool.false_eq_true]
  exact vmHeap_fail_none hc hRF hh (by omega) (List.cons_ne_nil _ _) hrun hstepN

private theorem vm_exec_ftag2_zero {c : VmConst}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp : List (BitVec 64)}
    {stid foff rem : Nat} {rest : List VmFrame} {ks : List (Nat × Nat)}
    {emitted : List TapeNode} {fuel w : Nat}
    {sp pos ktop twpos tnodes : Val i64} {m : Mem 64}
    {J : Cont [i64, i64, i64, i64, i64]}
    (hc : VmConstOk c)
    (hh : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m)
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.struct_ stid foff rem :: rest))
    (hsp : sp.toNat = rest.length + 1) (hktop : ktop.toNat = ks.length)
    (hstk : StkEnc wsStk (.struct_ stid foff rem :: rest))
    (hks : pairsSlice wsKdescs 0 ks.length = ks)
    (hw : stackWeight c.B c.r (.struct_ stid foff rem :: rest) = w) (hfuel : w < fuel)
    (hrun : vmRunAt c.r (toBA c.wbs) c.rootTid 0 =
      (vmRunFuel c.r (toBA c.wbs) fuel pos.toNat ks (.struct_ stid foff rem :: rest)).map
        fun (ep, r') => (ep, emitted ++ r'))
    (hEmit : VmEmitInv c wsTape twpos tnodes emitted)
    (ih : ∀ w', w' < w → ∀ xs m', VmLoopInv c w' xs m' → J xs m')
    (hfb0 : BitVec.ofNat 64 rem = 0#64) :
    J (sp - 1, pos, ktop, twpos, tnodes, ()) m := by
  have hF32 : c.r.fields.size < 2 ^ 32 := (romWf_sizes_lt c.r hc.1).2.2.2.1
  have hwfS := (hst.2.2.2.2.2 (.struct_ stid foff rem) List.mem_cons_self).1
  rcases hwfS with ⟨_, _, _, _, hfoBd⟩
  have hfbNat : (BitVec.ofNat 64 rem).toNat = rem := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hr0 : rem = 0 := by rw [← hfbNat, hfb0]; rfl
  subst hr0
  have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.struct_ stid foff 0 :: rest) =
      some (pos.toNat, ks, rest, none) := rfl
  obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 (vmConst_fitW hc) hst
    (by unfold VmConst.B at hw; omega) (List.cons_ne_nil _ _) hrun hstep
  have hsp1 : (sp - 1).toNat = rest.length := by bv_omega
  exact ih _ (by unfold VmConst.B at hw ⊢; omega) _ m ⟨wsTape, wsTmp4, wsStk, wsKdescs, wsStmp,
    rest, ks, emitted, fuel - 1, hh, hst', hsp1, hktop, stkEnc_pop hstk, hks, rfl, hf', hrun',
    hEmit⟩

private theorem vm_exec_twlim_eq {cfg wireLen : Val i64} {r : BareRom} {wbs : List UInt8}
    (hcfgW : (cfg &&& 0xFFFFFFFF).toNat = cfg.toNat % 2 ^ 32)
    (hsnEq : (4 + ((BitVec.ofNat 64 r.maxDepth.toNat + 1) <<< (2 : Nat)) +
      (wireLen <<< (2 : Nat))).toNat = vmScratchWords r wbs.length)
    (hgeScr : vmScratchWords r wbs.length ≤ cfg.toNat % 2 ^ 32) :
    (cfg >>> (63 : Nat) ≠ 0 →
      ((cfg &&& 0xFFFFFFFF) -
        (4 + ((BitVec.ofNat 64 r.maxDepth.toNat + 1) <<< (2 : Nat)) +
          (wireLen <<< (2 : Nat)))).toNat =
        (if cfg >>> (63 : Nat) ≠ 0 then cfg.toNat % 2 ^ 32 - vmScratchWords r wbs.length
         else 0)) ∧
    (cfg >>> (63 : Nat) = 0 →
      (0#64 : BitVec 64).toNat =
        (if cfg >>> (63 : Nat) ≠ 0 then cfg.toNat % 2 ^ 32 - vmScratchWords r wbs.length
         else 0)) := by
  refine ⟨fun heNe => ?_, fun heEq => ?_⟩
  · have hsub : ((cfg &&& 0xFFFFFFFF) -
        (4 + ((BitVec.ofNat 64 r.maxDepth.toNat + 1) <<< (2 : Nat)) +
          (wireLen <<< (2 : Nat)))).toNat =
        cfg.toNat % 2 ^ 32 - vmScratchWords r wbs.length := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcfgW, hsnEq]; exact hgeScr), hcfgW, hsnEq]
    rw [hsub, ite_eq_left_iff.mpr (fun h => absurd heNe h)]
  · have hneg : ¬ (cfg >>> (63 : Nat) ≠ 0) := fun h => h heEq
    rw [ite_eq_right_iff.mpr (fun h => absurd h hneg)]; rfl

private theorem vm_exec_root_eq {cfg : Val i64} {r : BareRom}
    (hcfgR : ((cfg >>> (32 : Nat)) &&& 0x7FFFFFFF).toNat = (cfg.toNat / 2 ^ 32) % 2 ^ 31)
    (hnTBv : (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat).toNat = r.nodes.size)
    (hNpos : 0 < r.nodes.size) :
    (((cfg >>> (32 : Nat)) &&& 0x7FFFFFFF) = 0x7FFFFFFF →
      (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat - 1).toNat =
        (if (cfg.toNat / 2 ^ 32) % 2 ^ 31 = 0x7FFFFFFF then r.nodes.size - 1
         else (cfg.toNat / 2 ^ 32) % 2 ^ 31)) ∧
    (((cfg >>> (32 : Nat)) &&& 0x7FFFFFFF) ≠ 0x7FFFFFFF →
      ((cfg >>> (32 : Nat)) &&& 0x7FFFFFFF).toNat =
        (if (cfg.toNat / 2 ^ 32) % 2 ^ 31 = 0x7FFFFFFF then r.nodes.size - 1
         else (cfg.toNat / 2 ^ 32) % 2 ^ 31)) := by
  refine ⟨fun h7f => ?_, fun hn7f => ?_⟩
  · have h7f' : (cfg.toNat / 2 ^ 32) % 2 ^ 31 = 0x7FFFFFFF := by rw [← hcfgR, h7f]; decide
    have hsub1 : (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat - 1).toNat =
        r.nodes.size - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hnTBv]; exact hNpos), hnTBv]; rfl
    rw [hsub1, ite_eq_left_iff.mpr (fun h => absurd h7f' h)]
  · have hn7f' : (cfg.toNat / 2 ^ 32) % 2 ^ 31 ≠ 0x7FFFFFFF := fun h =>
      hn7f (BitVec.eq_of_toNat_eq (by rw [hcfgR, h]; decide))
    rw [hcfgR, ite_eq_right_iff.mpr (fun h => absurd h hn7f')]

private theorem vm_exec_carve_setup {r : BareRom} {wbs : List UInt8} {ws ws0 : List (BitVec 64)}
    {rom wire wireLen work cfg rootTidVal twlim : Val i64} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hwf : r.Wf) (hfitR : (encodeRom r).data.toList.length < 2 ^ 60)
    (hwLen : wireLen.toNat = wbs.length) (hleW : wbs.length ≤ 0x0FFFFFFF)
    (hltN : rootTidVal.toNat < r.nodes.size)
    (htbEq : (24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat))).toNat =
      24 + 16 * r.nodes.size)
    (hfbEq : ((24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat))) +
      (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat <<< (3 : Nat))).toNat =
      24 + 16 * r.nodes.size + 8 * r.tags.size)
    (hgeScr : vmScratchWords r wbs.length ≤ cfg.toNat % 2 ^ 32)
    (hwwLe : cfg.toNat % 2 ^ 32 ≤ ws.length) (hwsLen : ws.length < 2 ^ 32)
    (hws0Len : ws0.length = ws.length)
    (htwlimEq : twlim.toNat =
      (if cfg >>> (63 : Nat) ≠ 0 then cfg.toNat % 2 ^ 32 - vmScratchWords r wbs.length else 0))
    (hm0 : (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) work ws0 ⋆
      (bytes wire wbs ⋆ R)) m0) :
    ∃ (wsTail' : List (BitVec 64)),
      let c : VmConst := {
        r := r, wbs := wbs, wsTail := wsTail',
        rom := rom, wire := wire, wireLen := wireLen, work := work, twlim := twlim,
        emitTapeVal := cfg >>> (63 : Nat),
        tagsBoff := 24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat)),
        fieldsBoff :=
          (24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat))) +
          (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat <<< (3 : Nat)),
        workWords := cfg.toNat % 2 ^ 32, rootTid := rootTidVal.toNat,
        stackCap := r.maxDepth.toNat + 1, tapeWlim := twlim.toNat,
        totalLen := ws.length, R := R
      }
      VmConstOk c ∧
      (let sc := BitVec.ofNat 64 r.maxDepth.toNat + 1
       work + twlim * 8 = c.tmp4 ∧
       work + twlim * 8 + 4 * 8 = c.stk ∧
       work + twlim * 8 + 4 * 8 + (sc <<< (2 : Nat)) * 8 = c.kdescs ∧
       work + twlim * 8 + 4 * 8 + (sc <<< (2 : Nat)) * 8 + (wireLen <<< (1 : Nat)) * 8 = c.stmp) ∧
      let stk := work + twlim * 8 + 4 * 8
      let m4 := storeMem (storeMem (storeMem (storeMem m0 i64 (stk + 0 * 8) 0)
        i64 (stk + 1 * 8) rootTidVal) i64 (stk + 2 * 8) 0) i64 (stk + 3 * 8) 0
      storeOk m0 i64 (stk + 0 * 8) ∧
      storeOk (storeMem m0 i64 (stk + 0 * 8) 0) i64 (stk + 1 * 8) ∧
      storeOk (storeMem (storeMem m0 i64 (stk + 0 * 8) 0) i64 (stk + 1 * 8) rootTidVal)
        i64 (stk + 2 * 8) ∧
      storeOk (storeMem (storeMem (storeMem m0 i64 (stk + 0 * 8) 0) i64 (stk + 1 * 8) rootTidVal)
        i64 (stk + 2 * 8) 0) i64 (stk + 3 * 8) ∧
      VmLoopInv c (stackWeight c.B c.r [.val c.rootTid]) (1, 0, 0, 0, 0, ()) m4 := by
  have htwBd : twlim.toNat + vmScratchWords r wbs.length ≤ ws.length := by
    by_cases he : cfg >>> (63 : Nat) ≠ 0
    · rw [htwlimEq, ite_eq_left_iff.mpr (fun h => absurd he h)]; omega
    · rw [htwlimEq, ite_eq_right_iff.mpr (fun h => absurd h he)]; omega
  obtain ⟨wsTape, wsTmp4, wsStk, wsKdescs, wsStmp, wsTail', h1, h2, h3, h4, h5, h6, hmCarve⟩ :=
    work_carve (work := work) (ws := ws0) (tapeWlim := twlim.toNat)
      (stackCap := r.maxDepth.toNat + 1) (wireLen := wbs.length) (m := m0)
      (R := bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆ R)
      (by framecalc using hm0) (by unfold vmScratchWords at htwBd; omega)
  refine ⟨wsTail', ?_⟩
  let c : VmConst := {
    r := r, wbs := wbs, wsTail := wsTail',
    rom := rom, wire := wire, wireLen := wireLen, work := work, twlim := twlim,
    emitTapeVal := cfg >>> (63 : Nat),
    tagsBoff := 24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat)),
    fieldsBoff :=
      (24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat))) +
      (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat <<< (3 : Nat)),
    workWords := cfg.toNat % 2 ^ 32, rootTid := rootTidVal.toNat,
    stackCap := r.maxDepth.toNat + 1, tapeWlim := twlim.toNat,
    totalLen := ws.length, R := R
  }
  have hcOk : VmConstOk c :=
    ⟨hwf, hfitR, hwLen, hleW, hltN, rfl, htbEq, hfbEq, rfl, hgeScr,
      htwlimEq, htwBd, hwsLen, by simp only [c, h6, hws0Len, vmScratchWords]⟩
  have hHeap0 : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m0 := by
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    dsimp only [c, VmConst.tmp4, VmConst.stk, VmConst.kdescs, VmConst.stmp, VmConst.tail]
    framecalc using hmCarve
  obtain ⟨hTmp4Eq, hStkEq, hKdEq, hStmpEq⟩ := vm_exec_ptr_eqs c
    (by dsimp only [c]; unfold vmScratchWords at htwBd; omega)
    (by dsimp only [c]; omega) rfl rfl hwLen
  have hRtEq : rootTidVal = BitVec.ofNat 64 c.rootTid := BitVec.eq_of_toNat_eq (by simp [c])
  obtain ⟨hs0, hs1, hs2, hs3, hInv0⟩ := vm_exec_init_inv hcOk hHeap0
  rw [← hStkEq] at hs0 hs1 hs2 hs3 hInv0
  rw [← hRtEq] at hs2 hs3 hInv0
  exact ⟨hcOk, ⟨hTmp4Eq, hStkEq, hKdEq, hStmpEq⟩, hs0, hs1, hs2, hs3, hInv0⟩

private theorem vm_exec_fail0 {rom wire work cfg : Val i64} {romBs wbs : List UInt8}
    {ws ws' : List (BitVec 64)} {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : ∀ rc ws' m', ws'.length = ws.length →
      (bytes rom romBs ⋆ bytes wire wbs ⋆ array (t := i64) work ws' ⋆ R) m' →
      (rc ≠ 0xFFFFFFFFFFFFFFFF#64 →
        ∃ (r : BareRom) (rootTid : Nat) (ty : ResolvedTy) (tape : List TapeNode) (v : BareVal),
          decodeRom (toBA romBs) = some r ∧
          rootTid = (if (cfg.toNat / 2 ^ 32) % 2 ^ 31 = 0x7FFFFFFF then r.nodes.size - 1
            else (cfg.toNat / 2 ^ 32) % 2 ^ 31) ∧
          rootTid < r.nodes.size ∧ romToResolvedTy? r rootTid = some ty ∧
          vmRunExact r (toBA wbs) rootTid = some tape ∧ decodeExact ty (toBA wbs) = some v ∧
          encode ty v = toBA wbs ∧
          encodeTapeNodes (toBA wbs) tape = some (toBA wbs) ∧
          (if cfg.toNat / 2 ^ 63 ≠ 0 then
            rc.toNat = tape.length ∧ 3 * tape.length ≤ ws'.length ∧
            bytesOf (t := i64) (ws'.take (3 * tape.length)) = (tapeNodesToBytes tape).data.toList
           else rc = 0#64)) →
      (∀ (r : BareRom) (ty : ResolvedTy), decodeRom (toBA romBs) = some r →
        let rootTid := if (cfg.toNat / 2 ^ 32) % 2 ^ 31 = 0x7FFFFFFF then r.nodes.size - 1
          else (cfg.toNat / 2 ^ 32) % 2 ^ 31
        rootTid < r.nodes.size → romToResolvedTy? r rootTid = some ty →
        wbs.length ≤ 0x0FFFFFFF → r.nodes.size ≤ cfg.toNat % 2 ^ 32 →
        vmScratchWords r wbs.length ≤ cfg.toNat % 2 ^ 32 →
        (∀ tape, vmRunExact r (toBA wbs) rootTid = some tape → cfg.toNat / 2 ^ 63 ≠ 0 →
          vmScratchWords r wbs.length + 3 * tape.length ≤ cfg.toNat % 2 ^ 32) →
        rc = 0xFFFFFFFFFFFFFFFF#64 → decodeExact ty (toBA wbs) = none) →
      Q (rc, ()) m')
    (hl : ws'.length = ws.length)
    (hm' : (bytes rom romBs ⋆ bytes wire wbs ⋆ array (t := i64) work ws' ⋆ R) m')
    (hcomp : ∀ (r : BareRom) (ty : ResolvedTy), decodeRom (toBA romBs) = some r →
      let rootTid := if (cfg.toNat / 2 ^ 32) % 2 ^ 31 = 0x7FFFFFFF then r.nodes.size - 1
        else (cfg.toNat / 2 ^ 32) % 2 ^ 31
      rootTid < r.nodes.size → romToResolvedTy? r rootTid = some ty →
      wbs.length ≤ 0x0FFFFFFF → r.nodes.size ≤ cfg.toNat % 2 ^ 32 →
      vmScratchWords r wbs.length ≤ cfg.toNat % 2 ^ 32 →
      (∀ tape, vmRunExact r (toBA wbs) rootTid = some tape → cfg.toNat / 2 ^ 63 ≠ 0 →
        vmScratchWords r wbs.length + 3 * tape.length ≤ cfg.toNat % 2 ^ 32) →
      decodeExact ty (toBA wbs) = none) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) m' :=
  hQ 0xFFFFFFFFFFFFFFFF#64 ws' m' hl hm' (fun h => absurd rfl h)
    (fun r ty hd hr hty hw hn hsc hct _ => hcomp r ty hd hr hty hw hn hsc hct)

private theorem vm_exec_emit_k_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {res tnodes : Val i64} {m' : Mem 64} {Je : Cont [i64, i64]}
    (h : (res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
         (res ≠ 0xFFFFFFFFFFFFFFFF#64 → Je (res, tnodes + 1, ()) m')) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.cmp .eq i64 Ty.bool rfl)
          (Arg.var res, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun p =>
       Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.var res, ()))
         (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tnodes, Arg.imm 1#64, ())) fun p =>
           Expr.jump Je (Arg.var res, Arg.var p.fst, ()))) m' := by
  c0_hsplit_nobound
  · c0_hstraight; exact h.1 hc
  · c0_hstraight; exact h.2 hc

private theorem vm_exec_emit_opt_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {emit work twpos twlim tnodes : Val i64} {a0 a1 a2 : Arg Val i64} {m : Mem 64}
    {kJump : Tup Val [i64, i64] → Expr Val Cont [i64]}
    {P : Val i64 → Val i64 → Mem 64 → Prop}
    (h1 : ∀ kEmit : Tup Val [i64] → Expr Val Cont [i64],
      (∀ res m',
        ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
         (res ≠ 0xFFFFFFFFFFFFFFFF#64 → P res (tnodes + 1) m')) →
        wp Γ Q X (kEmit (res, ())) m') →
      emit ≠ 0 →
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        "bare_emit_tape"
        (Arg.var work, Arg.var twpos, Arg.var twlim, a0, a1, a2, ()) kEmit) m)
    (h2 : emit = 0 → P twpos tnodes m)
    (hJump : ∀ a b m', P a b m' → wp Γ Q X (kJump (a, b, ())) m') :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons kJump Blocks.nil) fun Js =>
       Expr.let_ (Op.mk (OpCode.cmp .ne i64 Ty.bool rfl) (Arg.var emit, Arg.imm 0#64, ())) fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bare_emit_tape"
           (Arg.var work, Arg.var twpos, Arg.var twlim, a0, a1, a2, ()) fun p =>
           Expr.let_ (Op.mk (OpCode.cmp .eq i64 Ty.bool rfl)
             (Arg.var p.fst, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun p_1 =>
           Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.var p.fst, ()))
             (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tnodes, Arg.imm 1#64, ())) fun p_2 =>
               Expr.jump Js.fst (Arg.var p.fst, Arg.var p_2.fst, ())))
         (Expr.jump Js.fst (Arg.var twpos, Arg.var tnodes, ()))) m := by
  refine wp_unroll_group fun Je hJe => ?_; c0_hsplit_nobound
  · c0_hstraight
    refine h1 _ (fun res m' hr =>
      vm_exec_emit_k_wp ⟨hr.1, fun hne => hJe _ m' (hJump _ _ _ (hr.2 hne))⟩) hc
  · c0_hstraight; exact hJump _ _ _ (h2 hc)

private theorem vm_exec_emit_load3_opt_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {emit tmp4 work twpos twlim tnodes : Val i64} {m : Mem 64}
    {kJump : Tup Val [i64, i64] → Expr Val Cont [i64]}
    {P : Val i64 → Val i64 → Mem 64 → Prop}
    (h1 : ∃ t0 t1 t2,
      loadVal m i64 (tmp4 + 0 * 8) = some t0 ∧
      loadVal m i64 (tmp4 + 1 * 8) = some t1 ∧
      loadVal m i64 (tmp4 + 2 * 8) = some t2 ∧
      ∀ kEmit : Tup Val [i64] → Expr Val Cont [i64],
        (∀ res m',
          ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
           (res ≠ 0xFFFFFFFFFFFFFFFF#64 → P res (tnodes + 1) m')) →
          wp Γ Q X (kEmit (res, ())) m') →
        emit ≠ 0 →
        wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
          "bare_emit_tape"
          (Arg.var work, Arg.var twpos, Arg.var twlim,
            Arg.var t0, Arg.var t1, Arg.var t2, ()) kEmit) m)
    (h2 : emit = 0 → P twpos tnodes m)
    (hJump : ∀ a b m', P a b m' → wp Γ Q X (kJump (a, b, ())) m') :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons kJump Blocks.nil) fun Js =>
       Expr.let_ (Op.mk (OpCode.cmp .ne i64 Ty.bool rfl) (Arg.var emit, Arg.imm 0#64, ())) fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm 0#64, Arg.imm 8#64, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp4, Arg.var p.fst, ())) fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm 1#64, Arg.imm 8#64, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp4, Arg.var p.fst, ())) fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld_1 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm 2#64, Arg.imm 8#64, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp4, Arg.var p.fst, ())) fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld_2 =>
          Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bare_emit_tape"
            (Arg.var work, Arg.var twpos, Arg.var twlim,
              Arg.var ld, Arg.var ld_1, Arg.var ld_2, ()) fun p =>
            Expr.let_ (Op.mk (OpCode.cmp .eq i64 Ty.bool rfl)
              (Arg.var p.fst, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun p_1 =>
            Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.var p.fst, ()))
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tnodes, Arg.imm 1#64, ())) fun p_2 =>
                Expr.jump Js.fst (Arg.var p.fst, Arg.var p_2.fst, ())))
         (Expr.jump Js.fst (Arg.var twpos, Arg.var tnodes, ()))) m := by
  refine wp_unroll_group fun Je hJe => ?_; c0_hsplit_nobound
  · obtain ⟨t0, t1, t2, hl0, hl1, hl2, hEmitC⟩ := h1
    c0_hstraight; refine ⟨_, hl0, ?_⟩; c0_hstraight
    refine ⟨_, hl1, ?_⟩; c0_hstraight; refine ⟨_, hl2, ?_⟩; c0_hstraight
    refine hEmitC _ (fun res m' hr =>
      vm_exec_emit_k_wp ⟨hr.1, fun hne => hJe _ m' (hJump _ _ _ (hr.2 hne))⟩) hc
  · c0_hstraight; exact hJump _ _ _ (h2 hc)

private theorem vm_exec_exit_arm_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {c : VmConst} {cfg : Val i64} {r : BareRom} {rootTidVal : Val i64}
    {ws : List (BitVec 64)} {w : Nat} {sp pos ktop twpos tnodes : Val i64} {m : Mem 64}
    (hcOk : VmConstOk c) (hRF : VmRetFail c Q)
    (hdecR : decodeRom (toBA (encodeRom r).data.toList) = some r)
    (hrtValEq : rootTidVal.toNat =
      (if (cfg.toNat / 2 ^ 32) % 2 ^ 31 = 0x7FFFFFFF then r.nodes.size - 1
       else (cfg.toNat / 2 ^ 32) % 2 ^ 31))
    (hltN' : rootTidVal.toNat < r.nodes.size)
    (hEmIff : (c.emitTapeVal ≠ 0) ↔ (cfg.toNat / 2 ^ 63 ≠ 0))
    (hrEq : c.r = r) (hrootEq : c.rootTid = rootTidVal.toNat)
    (hemEq : c.emitTapeVal = cfg >>> (63 : Nat))
    (hsp0 : sp = 0#64) (hInv : VmLoopInv c w (sp, pos, ktop, twpos, tnodes, ()) m)
    (hQ : ∀ rc ws' m', ws'.length = ws.length →
      (bytes c.rom (encodeRom r).data.toList ⋆ bytes c.wire c.wbs ⋆
        array (t := i64) c.work ws' ⋆ c.R) m' →
      (rc ≠ 0xFFFFFFFFFFFFFFFF#64 →
        ∃ (r : BareRom) (rootTid : Nat) (ty : ResolvedTy) (tape : List TapeNode) (v : BareVal),
          decodeRom (toBA (encodeRom c.r).data.toList) = some r ∧
          rootTid = (if (cfg.toNat / 2 ^ 32) % 2 ^ 31 = 0x7FFFFFFF then r.nodes.size - 1
            else (cfg.toNat / 2 ^ 32) % 2 ^ 31) ∧
          rootTid < r.nodes.size ∧ romToResolvedTy? r rootTid = some ty ∧
          vmRunExact r (toBA c.wbs) rootTid = some tape ∧ decodeExact ty (toBA c.wbs) = some v ∧
          encode ty v = toBA c.wbs ∧
          encodeTapeNodes (toBA c.wbs) tape = some (toBA c.wbs) ∧
          (if cfg.toNat / 2 ^ 63 ≠ 0 then
            rc.toNat = tape.length ∧ 3 * tape.length ≤ ws'.length ∧
            bytesOf (t := i64) (ws'.take (3 * tape.length)) = (tapeNodesToBytes tape).data.toList
           else rc = 0#64)) →
      (∀ (r : BareRom) (ty : ResolvedTy),
        decodeRom (toBA (encodeRom c.r).data.toList) = some r →
        let rootTid := if (cfg.toNat / 2 ^ 32) % 2 ^ 31 = 0x7FFFFFFF then r.nodes.size - 1
          else (cfg.toNat / 2 ^ 32) % 2 ^ 31
        rootTid < r.nodes.size → romToResolvedTy? r rootTid = some ty →
        c.wbs.length ≤ 0x0FFFFFFF → r.nodes.size ≤ cfg.toNat % 2 ^ 32 →
        vmScratchWords r c.wbs.length ≤ cfg.toNat % 2 ^ 32 →
        (∀ tape, vmRunExact r (toBA c.wbs) rootTid = some tape → cfg.toNat / 2 ^ 63 ≠ 0 →
          vmScratchWords r c.wbs.length + 3 * tape.length ≤ cfg.toNat % 2 ^ 32) →
        rc = 0xFFFFFFFFFFFFFFFF#64 → decodeExact ty (toBA c.wbs) = none) →
      Q (rc, ()) m')
    (htotEq : c.totalLen = ws.length) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.cmp .ne i64 Ty.bool rfl) (Arg.var pos, Arg.var c.wireLen, ()))
         fun p =>
       Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
         (Expr.group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) =>
             Expr.ret (Arg.var p.fst, ())) Blocks.nil) fun Js =>
          Expr.let_ (Op.mk (OpCode.cmp .ne i64 Ty.bool rfl)
            (Arg.var (cfg >>> (63 : Nat)), Arg.imm 0#64, ())) fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.var tnodes, ()))
            (Expr.jump Js.fst (Arg.imm 0#64, ())))) m := by
  rcases hInv with ⟨wsTape, wsTmp4, wsStk, wsKdescs, wsStmp, fs, ks, emitted, fuel,
    hh, hst, hsp, hktop, hstk, hks, hwEq, hfuel, hrun, hEmit⟩
  have hfsNil : fs = [] := List.eq_nil_of_length_eq_zero (by rw [← hsp, hsp0]; rfl)
  subst hfsNil
  have hExit := vm_exec_exit_ok hcOk hRF hh hrun hEmit
    (fun rc ws' m' hl hm' hrcNe hex => by
      refine hQ rc ws' m' (htotEq ▸ hl) (hrEq ▸ hm') (fun _ => ?_)
        (fun _ _ _ _ _ _ _ _ _ h => absurd h hrcNe)
      rcases hex with ⟨ty, v, hty, hexact, hde, henc, hencT, hpost⟩
      refine ⟨c.r, c.rootTid, ty, emitted, v, hrEq ▸ hdecR, hrootEq ▸ hrEq ▸ hrtValEq,
        hrootEq ▸ hrEq ▸ hltN', hty, hexact, hde, henc, hencT, ?_⟩
      by_cases he : cfg.toNat / 2 ^ 63 ≠ 0
      · simp only [eq_true he, ↓reduceIte]
        have he' : c.emitTapeVal ≠ 0 := hEmIff.mpr he
        simp only [eq_true he', ↓reduceIte] at hpost; exact hpost
      · simp only [eq_false he, ↓reduceIte]
        have he' : ¬ (c.emitTapeVal ≠ 0) := fun h => he (hEmIff.mp h)
        simp only [eq_false he', ↓reduceIte] at hpost; exact hpost)
  c0_hsplit_nobound
  · have hne : pos ≠ c.wireLen := hc; clear hc; c0_hstraight; exact hExit.1 hne
  · have heq : pos = c.wireLen := hc; clear hc; c0_hstraight
    refine wp_unroll_group fun Jret hJret => ?_; c0_hsplit_nobound
    · have hem : c.emitTapeVal ≠ 0 := hemEq ▸ hc; clear hc
      c0_hstraight; exact (hExit.2 heq).1 hem
    · have hem : c.emitTapeVal = 0 := hemEq ▸ hc; clear hc
      c0_hstraight; exact (hExit.2 heq).2 hem

private abbrev mkExecVmConst (r : BareRom) (wbs : List UInt8) (wsTail : List (BitVec 64))
    (rom wire wireLen work twlim cfg rootTidVal : Val i64)
    (totalLen : Nat) (R : Mem 64 → Prop) : VmConst := {
  r := r, wbs := wbs, wsTail := wsTail,
  rom := rom, wire := wire, wireLen := wireLen, work := work, twlim := twlim,
  emitTapeVal := cfg >>> (63 : Nat),
  tagsBoff := 24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat)),
  fieldsBoff :=
    (24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat))) +
    (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat <<< (3 : Nat)),
  workWords := cfg.toNat % 2 ^ 32, rootTid := rootTidVal.toNat,
  stackCap := r.maxDepth.toNat + 1, tapeWlim := twlim.toNat,
  totalLen := totalLen, R := R
}

private theorem vm_exec_emit_iff {cfg : Val i64}
    (hcfgE : (cfg >>> (63 : Nat)).toNat = cfg.toNat / 2 ^ 63) :
    (cfg >>> (63 : Nat) ≠ 0) ↔ (cfg.toNat / 2 ^ 63 ≠ 0) := by
  constructor
  · intro h h0; exact h (BitVec.eq_of_toNat_eq (by rw [hcfgE, h0]; rfl))
  · intro h h0; exact h (by rw [← hcfgE, h0]; rfl)

private theorem vm_exec_map_rem_zero {c : VmConst} (hcOk : VmConstOk c)
    {pos : Val i64} {ks : List (Nat × Nat)} {mtid foff rem kbase : Nat} {rest : List VmFrame}
    (hst : VmStateWf c.r (toBA c.wbs) pos.toNat ks (.map mtid foff rem kbase :: rest))
    (hc : (frameWords (.map mtid foff rem kbase)).2.2.1 = 0#64) : rem = 0 := by
  have hwfM := (hst.2.2.2.2.2 (.map mtid foff rem kbase) List.mem_cons_self).1
  have hleW : rem ≤ c.wbs.length := by have := hwfM.2.2.2.2; rw [toBA_size] at this; exact this
  have hleW' : c.wbs.length ≤ 0x0FFFFFFF := hcOk.2.2.2.1
  have h1 := congrArg BitVec.toNat hc
  simp only [frameWords, BitVec.toNat_ofNat] at h1
  omega

theorem bare_vm_exec_wp (Γ : Env)
    (hRV : Γ.Has "bare_rom_validate" romValidateSpec)
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    (hRU : Γ.Has "bare_read_uint" readUintSpec)
    (hUF : Γ.Has "bare_union_find_tag" unionFindTagSpec)
    (hDUP : Γ.Has "bare_check_no_dup_keys" checkNoDupKeysSpec)
    (hEL : Γ.Has "bare_eval_leaf" evalLeafSpec)
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec) :
    ∀ xs m Q X, vmExecSpec xs m Q X → Func.wp Γ bare_vm_exec_body xs m Q X := by
  rintro ⟨rom, romLen, wire, wireLen, work, cfg, ⟨⟩⟩ mem Q X
    ⟨romBs, wbs, ws, R, hm, hrLen, hwLen, hfitR, hfitW, hwwLe, hwsLen, hQ⟩
  dsimp only at hQ
  obtain ⟨hcfgW, hcfgR, hcfgE⟩ := bv64_cfg_fields cfg
  have hFail0 := fun ws' m' => @vm_exec_fail0 rom wire work cfg romBs wbs ws ws' R Q m' hQ
  unfold Func.wp bare_vm_exec_body
  c0_hstraight
  refine call_rom_validate hRV (R := bytes wire wbs ⋆ R) (by framecalc using hm)
    hrLen hfitR (by rw [hcfgW]; exact hwwLe) hwsLen ?_
  intro rv ws0 m0 hws0Len hm0 hrv01 hrv1 hrvComp
  c0_hsplit_nobound
  · have hrv0 : rv = 0#64 := hc; clear hc; c0_hstraight
    refine hFail0 ws0 m0 hws0Len (by framecalc using hm0) fun r _ hd _ _ _ hnLe _ _ => ?_
    have h1 := hrvComp r hd (by rw [hcfgW]; exact hnLe)
    rw [hrv0] at h1; cases h1
  · have hrvNe : rv ≠ 0#64 := hc; clear hc
    have hrvEq1 : rv = 1#64 := by rcases hrv01 with h | h; exact absurd h hrvNe; exact h
    obtain ⟨r, hdecR, hrNodesLe⟩ := hrv1 hrvEq1
    obtain ⟨hwf, hencR⟩ := encodeRom_of_decodeRom hdecR
    have hromEq : romBs = (encodeRom r).data.toList := by
      have := congrArg (fun ba : ByteArray => ba.data.toList) hencR; exact this.symm
    subst hromEq
    have hfitRL : (encodeRom r).data.toList.length < 2 ^ 60 := hfitR
    have hlenR : (encodeRom r).data.toList.length =
        24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * r.fields.size := encodeRom_toList_length r
    obtain ⟨hNpos, hN32, hT32, hF32, hRom32⟩ := romWf_sizes_lt r hwf
    have hR0 : (bytes rom (encodeRom r).data.toList ⋆
        (bytes wire wbs ⋆ array (t := i64) work ws0 ⋆ R)) m0 := by framecalc using hm0
    c0_hstraight
    refine call_rd_u32 hRD32 hR0 (n := 4) rfl (by omega) hfitRL
      (by rw [toBA_encodeRom]; exact encodeRom_header_nTypes r) ?_; c0_hstraight
    refine call_rd_u32 hRD32 hR0 (n := 8) rfl (by omega) hfitRL
      (by rw [toBA_encodeRom]; exact encodeRom_header_maxDepth r) ?_; c0_hstraight
    refine call_rd_u32 hRD32 hR0 (n := 16) rfl (by omega) hfitRL
      (by rw [toBA_encodeRom]; exact encodeRom_header_nTags r) ?_; c0_hstraight
    obtain ⟨hnTBv, hmDBv, hnGBv, htbEq, hfbEq⟩ := vm_exec_hdr_arith hwf
    refine wp_unroll_group fun Jroot hJroot => ?_
    have hAfterRoot : ∀ rootTidVal : Val i64,
        rootTidVal.toNat =
          (if (cfg.toNat / 2 ^ 32) % 2 ^ 31 = 0x7FFFFFFF then r.nodes.size - 1
           else (cfg.toNat / 2 ^ 32) % 2 ^ 31) →
        Jroot (rootTidVal, ()) m0 := fun rootTidVal hrtValEq => by
      refine hJroot (rootTidVal, ()) m0 ?_; clear hJroot; c0_hsplit_nobound
      · have hgeN' : r.nodes.size ≤ rootTidVal.toNat := by
          have := hc; rw [← BitVec.toNat_ofNat, hnTBv] at this; exact this
        clear hc; c0_hstraight
        refine hFail0 ws0 m0 hws0Len (by framecalc using hm0) fun r' _ hd' hrt' _ _ _ _ _ => ?_
        rw [hdecR, Option.some.injEq] at hd'; subst hd'; omega
      · have hltN' : rootTidVal.toNat < r.nodes.size := by
          have := hc; rw [← BitVec.toNat_ofNat, hnTBv] at this; omega
        clear hc
        c0_hsplit_nobound
        · have hgtW' : 0x0FFFFFFF < wbs.length := by
            have := hc; rw [hwLen] at this; exact this
          clear hc; c0_hstraight
          refine hFail0 ws0 m0 hws0Len (by framecalc using hm0) fun _ _ _ _ _ hwLe _ _ _ => ?_
          omega
        · have hleW' : wbs.length ≤ 0x0FFFFFFF := by
            have := hc; rw [hwLen] at this
            have h0f : (0x0FFFFFFF : BitVec 64).toNat = 0x0FFFFFFF := by decide
            omega
          clear hc
          obtain ⟨hscEq, hsh1, hsh2, hsnEq⟩ := vm_exec_scratch_arith hwLen hleW'
          have hmd32 : r.maxDepth.toNat < 2 ^ 32 := r.maxDepth.toNat_lt
          have h4n : (4 : BitVec 64).toNat = 4 := rfl
          c0_hsplit_nobound
          · have hltScr' : cfg.toNat % 2 ^ 32 < vmScratchWords r wbs.length := by
              have := hc; rw [hcfgW, hsh1, hsh2, h4n] at this
              unfold vmScratchWords; omega
            clear hc; c0_hstraight
            refine hFail0 ws0 m0 hws0Len (by framecalc using hm0)
              fun r' _ hd' _ _ _ _ hscr' _ => ?_
            rw [hdecR, Option.some.injEq] at hd'; subst hd'; omega
          · have hgeScr' : vmScratchWords r wbs.length ≤ cfg.toNat % 2 ^ 32 := by
              have := hc; rw [hcfgW, hsh1, hsh2, h4n] at this
              unfold vmScratchWords; omega
            clear hc; c0_hstraight
            refine wp_unroll_group fun Jtw hJtw => ?_
            have hAfterTw : ∀ twlim : Val i64,
                twlim.toNat = (if cfg >>> (63 : Nat) ≠ 0 then
                  cfg.toNat % 2 ^ 32 - vmScratchWords r wbs.length else 0) →
                Jtw (twlim, ()) m0 := fun twlim htwlimEq => by
              refine hJtw (twlim, ()) m0 ?_; clear hJtw; c0_hstraight
              obtain ⟨wsTail', hcOk, ⟨hTmp4Eq, hStkEq, hKdEq, hStmpEq⟩, hs0, hs1, hs2, hs3,
                hInv0⟩ := vm_exec_carve_setup hwf hfitR hwLen hleW' hltN' htbEq hfbEq hgeScr'
                hwwLe hwsLen hws0Len htwlimEq hm0
              let c : VmConst :=
                mkExecVmConst r wbs wsTail' rom wire wireLen work twlim cfg rootTidVal ws.length R
              change VmConstOk c at hcOk
              change VmLoopInv c (stackWeight c.B c.r [.val c.rootTid])
                (1, 0, 0, 0, 0, ()) _ at hInv0
              have hEmIff : (c.emitTapeVal ≠ 0) ↔ (cfg.toNat / 2 ^ 63 ≠ 0) :=
                vm_exec_emit_iff hcfgE
              have hRF : VmRetFail c Q := fun ws' m' hl hm' hcomp =>
                hFail0 ws' m' hl hm' fun r' ty hd' _ hty _ _ _ hcapT => by
                  rw [hdecR, Option.some.injEq] at hd'; subst hd'
                  rw [← hrtValEq] at hty hcapT
                  exact hcomp ty hty (fun tape hex he => hcapT tape hex (hEmIff.mp he))
              refine ⟨hs0, ?_⟩; c0_hstraight; refine ⟨hs1, ?_⟩; c0_hstraight
              refine ⟨hs2, ?_⟩; c0_hstraight; refine ⟨hs3, ?_⟩; c0_hstraight
              refine wp_unroll_group fun J hJ => ?_
              suffices hLoop : ∀ w xs m, VmLoopInv c w xs m → J xs m from hLoop _ _ _ hInv0
              intro w
              refine Nat.strongRecOn w fun w ih => ?_
              rintro ⟨sp, pos, ktop, twpos, tnodes, ⟨⟩⟩ m hInv
              refine hJ (sp, pos, ktop, twpos, tnodes, ()) m ?_
              c0_hsplit_nobound
              · have hspPos : 0 < sp.toNat := by
                  have := hc; have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
                clear hc hJ
                rcases hInv with ⟨wsTape, wsTmp4, wsStk, wsKdescs, wsStmp, fs, ks, emitted, fuel,
                  hh, hst, hsp, hktop, hstk, hks, hwEq, hfuel, hrun, hEmit⟩
                obtain ⟨f, rest, rfl, htopNat, hl0, hl1, hl2, hl3⟩ :=
                  vm_exec_load_frame hcOk hh hsp hstk hspPos
                have hsp' : sp.toNat = rest.length + 1 := by simpa using hsp
                rw [← hStkEq] at hl0 hl1 hl2 hl3
                c0_hstraight; refine ⟨_, hl0, ?_⟩
                c0_hstraight; refine ⟨_, hl1, ?_⟩
                c0_hstraight; refine ⟨_, hl2, ?_⟩
                c0_hstraight; refine ⟨_, hl3, ?_⟩
                c0_hstraight
                refine wp_unroll_group fun J0 hJ0 => ?_
                c0_hsplit_nobound
                · have hfVal : ∃ tid, f = .val tid := by
                    cases f <;> first | exact ⟨_, rfl⟩ | simp [frameWords] at hc
                  rcases hfVal with ⟨tid, rfl⟩; clear hc
                  have htid : tid < c.r.nodes.size :=
                    (hst.2.2.2.2.2 (.val tid) List.mem_cons_self).1
                  obtain ⟨hlOpc, hopcIff⟩ := vm_exec_load_opc hcOk hh htid
                  c0_hstraight; refine ⟨_, hlOpc, ?_⟩; c0_hstraight
                  refine wp_unroll_group fun Jo8 hJo8 => ?_
                  c0_hsplit_nobound
                  · have hopc : (c.r.nodes[tid]'htid).opc = opOpt := (hopcIff opOpt).mp hc
                    clear hc; c0_hsplit_nobound
                    · c0_hstraight
                      exact vm_exec_opc8_fail_oob hcOk hRF hh hfuel hrun htid hopc hc
                    · have hlt : pos.toNat < c.wireLen.toNat := by dsimp only [c]; omega
                      clear hc; c0_hstraight
                      obtain ⟨hposLt, hlb⟩ := vm_exec_opc8_load hcOk hh hlt
                      refine ⟨_, hlb, ?_⟩; c0_hstraight
                      refine wp_unroll_group fun Jb0 hJb0 => ?_; c0_hsplit_nobound
                      · have hb0 := hc; clear hc; c0_hstraight
                        refine wp_unroll_group fun Je hJe => ?_; c0_hsplit_nobound
                        · c0_hstraight
                          refine (vm_exec_opc8_none hET hcOk hRF hh hst hsp' hktop hstk hks hwEq
                            hfuel hrun hEmit htid hopc hposLt hb0 ih
                            (fun _ _ h => vm_exec_emit_k_wp ⟨h.1, fun hne => by
                              apply hJe; c0_hstraight; exact h.2 hne⟩)).1 hc
                        · c0_hstraight
                          exact vm_exec_opc8_none_noemit hcOk hh hst hsp' hktop hstk hks hwEq
                            hfuel hrun hEmit htid hopc hposLt hb0 ih hc
                      · have hne0 := hc; clear hc; c0_hsplit_nobound
                        · have hb1 := hc; clear hc; c0_hstraight; rw [hStkEq]
                          refine vm_exec_opc8_some (top := (sp - 1) <<< (2 : Nat)) (J := J)
                            hRD32 hET hcOk hRF hh hst hsp' htopNat hktop hstk hks hwEq hfuel hrun
                            hEmit htid hopc hposLt hb1 ih ?_
                          intro innerTid h; refine ⟨h.1, ?_⟩; c0_hstraight
                          exact vm_exec_emit_opt_wp h.2.1 h.2.2
                            (fun _ _ _ hp => by c0_hstraight; exact hp)
                        · c0_hstraight
                          exact vm_exec_opc8_bad hcOk hRF hh hfuel hrun htid hopc hposLt hne0 hc
                  · have hne8 : (c.r.nodes[tid]'htid).opc ≠ opOpt := fun h =>
                      hc ((hopcIff opOpt).mpr h)
                    clear hc; refine wp_unroll_group fun Jo9 hJo9 => ?_; c0_hsplit_nobound
                    · have hopc : (c.r.nodes[tid]'htid).opc = opListVar :=
                        (hopcIff opListVar).mp hc
                      clear hc; c0_hstraight; rw [hStkEq, hTmp4Eq]
                      refine vm_branch_opc9_list_var (top := (sp - 1) <<< (2 : Nat)) (J := J)
                        hRU hRD32 hET hcOk hRF hh hst hsp' htopNat hktop hstk hks hwEq hfuel hrun
                        hEmit htid hopc ih ?_
                      intro ip m1 h; c0_hsplit_nobound
                      · c0_hstraight; exact h.1 hc
                      · obtain ⟨cnt, hlc, hgt, hle⟩ := h.2 hc; clear hc
                        c0_hstraight; refine ⟨_, hlc, ?_⟩; c0_hsplit_nobound
                        · c0_hstraight; exact hgt hc
                        · have hle' := hle (by dsimp only [c]; bv_omega); clear hc
                          c0_hstraight; refine ⟨hle'.1, ?_⟩; c0_hstraight
                          refine hle'.2 _ fun elemTid h2 => ?_
                          refine ⟨h2.1, ?_⟩; c0_hstraight; refine ⟨h2.2.1, ?_⟩
                          c0_hstraight; refine ⟨h2.2.2.1, ?_⟩; c0_hstraight
                          exact vm_exec_emit_opt_wp h2.2.2.2.1 h2.2.2.2.2
                            (fun _ _ _ hp => by c0_hstraight; exact hp)
                    · have hne9 : (c.r.nodes[tid]'htid).opc ≠ opListVar := fun h =>
                        hc ((hopcIff opListVar).mpr h)
                      clear hc; refine wp_unroll_group fun Jo10 hJo10 => ?_; c0_hsplit_nobound
                      · have hopc : (c.r.nodes[tid]'htid).opc = opListFixed :=
                          (hopcIff opListFixed).mp hc
                        clear hc; c0_hstraight; rw [hStkEq]
                        refine vm_branch_opc10_list_fixed (top := (sp - 1) <<< (2 : Nat)) (J := J)
                          hRD32 hRD64 hET hcOk hRF hh hst hsp' htopNat hktop hstk hks hwEq hfuel
                          hrun hEmit htid hopc ih ?_
                        intro cnt h; c0_hsplit_nobound
                        · c0_hstraight; exact h.1 hc
                        · have hle := h.2 (by dsimp only [c]; bv_omega); clear hc
                          c0_hstraight; refine ⟨hle.1, ?_⟩; c0_hstraight
                          refine hle.2 _ fun elemTid h2 => ?_
                          refine ⟨h2.1, ?_⟩; c0_hstraight; refine ⟨h2.2.1, ?_⟩
                          c0_hstraight; refine ⟨h2.2.2.1, ?_⟩; c0_hstraight
                          exact vm_exec_emit_opt_wp h2.2.2.2.1 h2.2.2.2.2
                            (fun _ _ _ hp => by c0_hstraight; exact hp)
                      · have hne10 : (c.r.nodes[tid]'htid).opc ≠ opListFixed := fun h =>
                          hc ((hopcIff opListFixed).mpr h)
                        clear hc; refine wp_unroll_group fun Jo11 hJo11 => ?_; c0_hsplit_nobound
                        · have hopc : (c.r.nodes[tid]'htid).opc = opMap := (hopcIff opMap).mp hc
                          clear hc; c0_hstraight; rw [hStkEq, hTmp4Eq]
                          refine vm_branch_opc11_map (top := (sp - 1) <<< (2 : Nat)) (J := J)
                            hRU hRD32 hET hcOk hRF hh hst hsp' htopNat hktop hstk hks hwEq hfuel
                            hrun hEmit htid hopc ih ?_
                          intro ip m1 h; c0_hsplit_nobound
                          · c0_hstraight; exact h.1 hc
                          · obtain ⟨cnt, hlc, hgt, hle⟩ := h.2 hc; clear hc
                            c0_hstraight; refine ⟨_, hlc, ?_⟩; c0_hsplit_nobound
                            · c0_hstraight; exact hgt hc
                            · have hle' := hle (by dsimp only [c]; bv_omega); clear hc
                              c0_hstraight; refine ⟨hle'.1, ?_⟩; c0_hstraight
                              refine hle'.2 _ fun foff h2 => ?_
                              refine ⟨h2.1, ?_⟩; c0_hstraight; refine ⟨h2.2.1, ?_⟩
                              c0_hstraight; refine ⟨h2.2.2.1, ?_⟩; c0_hstraight
                              exact vm_exec_emit_opt_wp h2.2.2.2.1 h2.2.2.2.2
                                (fun _ _ _ hp => by c0_hstraight; exact hp)
                        · have hne11 : (c.r.nodes[tid]'htid).opc ≠ opMap := fun h =>
                            hc ((hopcIff opMap).mpr h)
                          clear hc; refine wp_unroll_group fun Jo12 hJo12 => ?_; c0_hsplit_nobound
                          · have hopc : (c.r.nodes[tid]'htid).opc = opUnion :=
                              (hopcIff opUnion).mp hc
                            clear hc; c0_hstraight; rw [hStkEq, hTmp4Eq]
                            refine vm_branch_opc12_union (top := (sp - 1) <<< (2 : Nat)) (J := J)
                              hRU hRD32 hRD64 hUF hET hcOk hRF hh hst hsp' htopNat hktop hstk hks
                              hwEq hfuel hrun hEmit htid hopc ih ?_
                            intro ap m1 h; c0_hsplit_nobound
                            · c0_hstraight; exact h.1 hc
                            · obtain ⟨utag, hlc, hRd32⟩ := h.2 hc; clear hc
                              c0_hstraight; refine ⟨_, hlc, ?_⟩; c0_hstraight
                              refine hRd32 _ fun aoff hRd64 => ?_; c0_hstraight
                              refine hRd64 _ fun acnt hUFc => ?_; c0_hstraight
                              refine hUFc _ fun armTid h2 => ?_; c0_hsplit_nobound
                              · c0_hstraight; exact h2.1 hc
                              · have h3 := h2.2 hc; clear hc
                                c0_hstraight; refine ⟨h3.1, ?_⟩; c0_hstraight
                                exact vm_exec_emit_opt_wp h3.2.1 h3.2.2
                                  (fun _ _ _ hp => by c0_hstraight; exact hp)
                          · have hne12 : (c.r.nodes[tid]'htid).opc ≠ opUnion := fun h =>
                              hc ((hopcIff opUnion).mpr h)
                            clear hc; refine wp_unroll_group fun Jo13 hJo13 => ?_; c0_hsplit_nobound
                            · have hopc : (c.r.nodes[tid]'htid).opc = opStruct :=
                                (hopcIff opStruct).mp hc
                              clear hc; c0_hstraight; rw [hStkEq]
                              refine vm_branch_opc13_struct (top := (sp - 1) <<< (2 : Nat)) (J := J)
                                hRD32 hRD64 hET hcOk hRF hh hst hsp' htopNat hktop hstk hks hwEq
                                hfuel hrun hEmit htid hopc ih ?_
                              intro foff hRd64; c0_hstraight
                              refine hRd64 _ fun fcnt h => ?_
                              c0_hstraight; refine ⟨h.1, ?_⟩; c0_hstraight; refine ⟨h.2.1, ?_⟩
                              c0_hstraight; refine ⟨h.2.2.1, ?_⟩; c0_hstraight
                              refine ⟨h.2.2.2.1, ?_⟩; c0_hstraight
                              exact vm_exec_emit_opt_wp h.2.2.2.2.1 h.2.2.2.2.2
                                (fun _ _ _ hp => by c0_hstraight; exact hp)
                            · have hne13 : (c.r.nodes[tid]'htid).opc ≠ opStruct := fun h =>
                                hc ((hopcIff opStruct).mpr h)
                              clear hc; c0_hstraight; rw [hTmp4Eq]
                              refine vm_branch_leaf (J := J) hEL hET hcOk hRF hh hst hsp' hktop
                                hstk hks hwEq hfuel hrun hEmit htid
                                ⟨hne8, hne9, hne10, hne11, hne12, hne13⟩ ih ?_
                              intro ep m1 h; c0_hsplit_nobound
                              · c0_hstraight; exact h.1 hc
                              · have h2 := h.2 hc; clear hc; c0_hstraight
                                exact vm_exec_emit_load3_opt_wp h2.1 h2.2
                                  (fun _ _ _ hp => by c0_hstraight; exact hp)
                · have hne0 := hc; clear hc
                  refine wp_unroll_group fun J1 hJ1 => ?_; c0_hsplit_nobound
                  · have hfList : ∃ etid rem, f = .list etid rem := by
                      cases f <;> first | exact ⟨_, _, rfl⟩ | simp [frameWords] at hc
                    rcases hfList with ⟨etid, rem, rfl⟩; clear hc
                    have hB := vm_branch_ftag1_list (Q := Q) (top := (sp - 1) <<< (2 : Nat))
                      (J := J) hcOk hh hst hsp' hktop htopNat hstk hks hwEq hfuel hrun hEmit ih
                    rw [← hStkEq] at hB
                    refine wp_unroll_group fun Jfb hJfb => ?_; c0_hsplit_nobound
                    · c0_hstraight; exact hB.1 hc
                    · have h2 := hB.2 hc; clear hc
                      c0_hstraight; refine ⟨h2.1, ?_⟩; c0_hstraight; refine ⟨h2.2.1, ?_⟩
                      c0_hstraight; refine ⟨h2.2.2.1, ?_⟩; c0_hstraight; refine ⟨h2.2.2.2.1, ?_⟩
                      c0_hstraight; refine ⟨h2.2.2.2.2.1, ?_⟩; c0_hstraight; exact h2.2.2.2.2.2
                  · have hne1 := hc; clear hc
                    refine wp_unroll_group fun J2 hJ2 => ?_; c0_hsplit_nobound
                    · have hfSt : ∃ stid foff rem, f = .struct_ stid foff rem := by
                        cases f <;> first | exact ⟨_, _, _, rfl⟩ | simp [frameWords] at hc
                      rcases hfSt with ⟨stid, foff, rem, rfl⟩; clear hc
                      refine wp_unroll_group fun Jfb hJfb => ?_; c0_hsplit_nobound
                      · c0_hstraight
                        exact vm_exec_ftag2_zero hcOk hh hst hsp' hktop hstk hks hwEq hfuel hrun
                          hEmit ih hc
                      · have hfbNe := hc; clear hc; c0_hstraight; rw [hStkEq]
                        refine (vm_branch_ftag2_struct (top := (sp - 1) <<< (2 : Nat)) (J := J)
                          hRD32 hcOk hh hst hsp' hktop htopNat hstk hks hwEq hfuel hrun hEmit ih
                          ?_).2 hfbNe
                        intro ftid h
                        c0_hstraight; refine ⟨h.1, ?_⟩; c0_hstraight; refine ⟨h.2.1, ?_⟩
                        c0_hstraight; refine ⟨h.2.2.1, ?_⟩; c0_hstraight; refine ⟨h.2.2.2.1, ?_⟩
                        c0_hstraight; refine ⟨h.2.2.2.2.1, ?_⟩; c0_hstraight
                        refine ⟨h.2.2.2.2.2.1, ?_⟩; c0_hstraight; exact h.2.2.2.2.2.2
                    · have hfMap : ∃ mtid foff rem kbase, f = .map mtid foff rem kbase := by
                        cases f with
                        | map mt fo r kb => exact ⟨mt, fo, r, kb, rfl⟩
                        | val _ => simp [frameWords] at hne0
                        | list _ _ => simp [frameWords] at hne1
                        | struct_ _ _ _ => simp [frameWords] at hc
                      rcases hfMap with ⟨mtid, foff, rem, kbase, rfl⟩; clear hc hne0 hne1
                      refine wp_unroll_group fun Jfb hJfb => ?_; c0_hsplit_nobound
                      · have hrem0 : rem = 0 := vm_exec_map_rem_zero hcOk hst hc
                        subst hrem0; clear hc; c0_hstraight; rw [hStmpEq, hKdEq]
                        refine vm_branch_ftag3_map_done (J := J) hDUP hcOk hRF hh hst hsp'
                          hktop hstk hks hwEq hfuel hrun hEmit ih ?_
                        intro _ _ h; c0_hsplit_nobound
                        · c0_hstraight; exact h.1 hc
                        · c0_hstraight; exact h.2 hc
                      · have hremPos : 0 < rem := by
                          by_cases h0 : rem = 0
                          · subst h0; exact absurd rfl hc
                          · omega
                        obtain ⟨k, rfl⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
                        clear hc; c0_hstraight; rw [hKdEq, hStkEq, hTmp4Eq]
                        refine vm_branch_ftag3_map_step (top := (sp - 1) <<< (2 : Nat)) (J := J)
                          hRD32 hEL hET hcOk hRF hh hst hsp' htopNat hktop hstk hks hwEq hfuel hrun
                          hEmit ih ?_
                        intro ktid hRd2; c0_hstraight
                        refine hRd2 _ fun vtid hLeaf => ?_; c0_hstraight
                        refine hLeaf _ fun kend m1 h => ?_; c0_hsplit_nobound
                        · c0_hstraight; exact h.1 hc
                        · have h2 := h.2 hc; clear hc
                          c0_hstraight; refine ⟨h2.1, ?_⟩; c0_hstraight; refine ⟨h2.2.1, ?_⟩
                          c0_hstraight; refine ⟨h2.2.2.1, ?_⟩; c0_hstraight; refine ⟨h2.2.2.2.1, ?_⟩
                          c0_hstraight; refine ⟨h2.2.2.2.2.1, ?_⟩; c0_hstraight
                          refine ⟨h2.2.2.2.2.2.1, ?_⟩; c0_hstraight
                          refine ⟨h2.2.2.2.2.2.2.1, ?_⟩; c0_hstraight
                          exact vm_exec_emit_load3_opt_wp
                            (P := fun a b m' => J (sp + 1, kend, ktop + 1, a, b, ()) m')
                            h2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2
                            (fun _ _ _ hp => by c0_hstraight; exact hp)
              · have hsp0 : sp = 0#64 := BitVec.eq_of_toNat_eq (by
                  change sp.toNat = 0
                  have := hc; have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega)
                clear hc
                exact vm_exec_exit_arm_wp hcOk hRF hdecR hrtValEq hltN' hEmIff rfl rfl rfl
                  hsp0 hInv hQ rfl
            clear hJtw
            have hTw := vm_exec_twlim_eq hcfgW hsnEq hgeScr'
            c0_hsplit_nobound
            · have heNe := hc; clear hc; c0_hstraight; exact hAfterTw _ (hTw.1 heNe)
            · have heEq := hc; clear hc; c0_hstraight; exact hAfterTw 0#64 (hTw.2 heEq)
    clear hJroot
    have hRt := vm_exec_root_eq hcfgR hnTBv hNpos
    c0_hsplit_nobound
    · have h7f := hc; clear hc; c0_hstraight; exact hAfterRoot _ (hRt.1 h7f)
    · have hn7f := hc; clear hc; c0_hstraight; exact hAfterRoot _ (hRt.2 hn7f)

end

end LeanQbe.T.Frontend.Bare.Vm
