/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.ProofsVmOpcs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BvBits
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

/-! ## 1. Bit-Packing Arithmetic Lemmas for `cfg` & `tid_wlen` (`<= std3`) -/

private theorem bv64_or_disjoint_toNat {a b : BitVec 64} (h : a &&& b = 0)
    (hlt : a.toNat + b.toNat < 2 ^ 64) : (a ||| b).toNat = a.toNat + b.toNat := by
  rw [(BitVec.add_eq_or_of_and_eq_zero a b h).symm, BitVec.toNat_add, Nat.mod_eq_of_lt hlt]

private theorem bv64_ushiftRight_toNat (x : BitVec 64) (s : Nat) :
    (x >>> s).toNat = x.toNat / 2 ^ s := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_shl_toNat_of_lt {x : BitVec 64} {s : Nat} (h : x.toNat * 2 ^ s < 2 ^ 64) :
    (x <<< s).toNat = x.toNat * 2 ^ s := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

private theorem bv64_node_off_toNat {tid : Nat} (htid : tid < 2 ^ 32) :
    (24 + (BitVec.ofNat 64 tid <<< (4 : Nat))).toNat = 24 + 16 * tid := by
  have ht : (BitVec.ofNat 64 tid).toNat = tid := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans htid (by decide))]
  have h := rom_node_off_toNat (tid := BitVec.ofNat 64 tid) (by rw [ht]; exact htid)
  rwa [ht] at h

private theorem bv64_stk_slot_addr (base top : BitVec 64) {n : Nat} (k : Nat)
    (htop : top.toNat = 4 * n) (hbd : 4 * n + k < 2 ^ 32) :
    base + BitVec.ofNat 64 (8 * (4 * n + k)) = base + (top + BitVec.ofNat 64 k) * 8 := by
  have hk32 : k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left k (4 * n)) hbd
  have hk64 : k < 2 ^ 64 := Nat.lt_trans hk32 (by decide)
  have hm64 : (4 * n + k) * 8 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hbd (by decide)) (by decide)
  have h864 : 8 * (4 * n + k) < 2 ^ 64 := Nat.mul_comm (4 * n + k) 8 ▸ hm64
  have hk : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have hadd64 : top.toNat + (BitVec.ofNat 64 k).toNat < 2 ^ 64 := by
    rw [htop, hk]; exact Nat.lt_trans hbd (by decide)
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h864,
    BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
    bv64_add_bv_toNat hadd64, htop, hk, Nat.mod_eq_of_lt hm64, Nat.mul_comm 8]

private theorem bv64_stk_slot_addr0 (base top : BitVec 64) {n : Nat}
    (htop : top.toNat = 4 * n) (hbd : 4 * n < 2 ^ 32) :
    base + BitVec.ofNat 64 (8 * (4 * n)) = base + top * 8 := by
  simpa only [Nat.add_zero, BitVec.add_zero] using bv64_stk_slot_addr base top 0 htop hbd

private theorem uint8_of_setWidth64_eq {b k : UInt8}
    (h : BitVec.setWidth 64 b.toBitVec = BitVec.ofNat 64 k.toNat) : b = k := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (by decide)),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans k.toNat_lt (by decide))] at h1
  exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)

private theorem bv64_cfg_fields (cfg : BitVec 64) :
    (cfg &&& 0xFFFFFFFF).toNat = cfg.toNat % 2 ^ 32 ∧
    ((cfg >>> (32 : Nat)) &&& 0x7FFFFFFF).toNat = (cfg.toNat / 2 ^ 32) % 2 ^ 31 ∧
    (cfg >>> (63 : Nat)).toNat = cfg.toNat / 2 ^ 63 := by
  have h1 : (cfg &&& 0xFFFFFFFF).toNat = cfg.toNat % 2 ^ 32 :=
    BvBits.bv_mask_low_bits_toNat cfg (k := 32) (by decide)
  have h2 : ((cfg >>> (32 : Nat)) &&& 0x7FFFFFFF).toNat = (cfg.toNat / 2 ^ 32) % 2 ^ 31 := by
    change ((cfg >>> (32 : Nat)) &&& BitVec.ofNat 64 (2 ^ 31 - 1)).toNat = _
    rw [BvBits.bv_mask_low_bits_toNat (cfg >>> (32 : Nat)) (k := 31) (by decide),
      bv64_ushiftRight_toNat]
  exact ⟨h1, h2, bv64_ushiftRight_toNat cfg 63⟩

private theorem bv64_pack32_fields {hi ww : BitVec 64}
    (hhi : hi.toNat < 2 ^ 32) (hww : ww.toNat < 2 ^ 32) :
    let cfg := (hi <<< (32 : Nat)) ||| ww
    cfg.toNat % 2 ^ 32 = ww.toNat ∧
    (cfg.toNat / 2 ^ 32) % 2 ^ 31 = hi.toNat % 2 ^ 31 ∧
    cfg.toNat / 2 ^ 63 = hi.toNat / 2 ^ 31 := by
  have hdisj : (hi <<< (32 : Nat)) &&& ww = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, show (0 : BitVec 64) = 0#64 from rfl,
      BitVec.getLsbD_zero]
    by_cases h32 : i < 32
    · simp only [h32, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
    · have hww0 : ww.getLsbD i = false := by
        rw [BitVec.getLsbD, Nat.testBit_lt_two_pow]
        exact Nat.lt_of_lt_of_le hww
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_of_not_lt h32))
      simp only [hww0, Bool.and_false]
  have hsh : (hi <<< (32 : Nat)).toNat = hi.toNat * 2 ^ 32 := by
    rw [bv64_shl_toNat_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hhi (by decide))
      (by decide))]
  have hsumLt : (hi <<< (32 : Nat)).toNat + ww.toNat < 2 ^ 64 := by
    rw [hsh]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hhi))
      (Nat.le_pred_of_lt hww)) (by decide)
  have hsum : ((hi <<< (32 : Nat)) ||| ww).toNat = hi.toNat * 2 ^ 32 + ww.toNat := by
    rw [bv64_or_disjoint_toNat hdisj hsumLt, hsh]
  have hdiv : (hi.toNat * 2 ^ 32 + ww.toNat) / 2 ^ 32 = hi.toNat := by
    rw [Nat.mul_comm hi.toNat _, Nat.mul_add_div (by decide : 0 < 2 ^ 32),
      Nat.div_eq_of_lt hww, Nat.add_zero]
  dsimp only; rw [hsum]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_comm hi.toNat _, Nat.mul_add_mod, Nat.mod_eq_of_lt hww]
  · rw [hdiv]
  · rw [show (2 ^ 63 : Nat) = 2 ^ 32 * 2 ^ 31 from by decide, ← Nat.div_div_eq_div_mul, hdiv]

private theorem bv64_pack_validate_exact {ww : BitVec 64} (hww : ww.toNat ≤ 0xFFFFFFFF) :
    let cfg := ((0x7FFFFFFF : BitVec 64) <<< (32 : Nat)) ||| ww
    cfg.toNat % 2 ^ 32 = ww.toNat ∧
    (cfg.toNat / 2 ^ 32) % 2 ^ 31 = 0x7FFFFFFF ∧
    cfg.toNat / 2 ^ 63 = 0 :=
  bv64_pack32_fields (hi := 0x7FFFFFFF) (ww := ww) (by decide) (Nat.lt_of_le_of_lt hww (by decide))

private theorem bv64_pack_validate_tid {tid ww : BitVec 64}
    (htid : tid.toNat < 0x7FFFFFFF) (hww : ww.toNat < 2 ^ 32) :
    let cfg := (tid <<< (32 : Nat)) ||| ww
    cfg.toNat % 2 ^ 32 = ww.toNat ∧
    (cfg.toNat / 2 ^ 32) % 2 ^ 31 = tid.toNat ∧
    cfg.toNat / 2 ^ 63 = 0 := by
  have htid31 : tid.toNat < 2 ^ 31 := Nat.lt_trans htid (by decide)
  have hp := bv64_pack32_fields (Nat.lt_trans htid (by decide)) hww
  dsimp only at hp ⊢
  rw [Nat.mod_eq_of_lt htid31, Nat.div_eq_of_lt htid31] at hp
  exact hp

private theorem bv64_pack_decode_tape {ww : BitVec 64} (hww : ww.toNat ≤ 0xFFFFFFFF) :
    let cfg :=
      (((1 : BitVec 64) <<< (63 : Nat)) ||| ((0x7FFFFFFF : BitVec 64) <<< (32 : Nat))) ||| ww
    cfg.toNat % 2 ^ 32 = ww.toNat ∧
    (cfg.toNat / 2 ^ 32) % 2 ^ 31 = 0x7FFFFFFF ∧
    cfg.toNat / 2 ^ 63 ≠ 0 := by
  have hhi : (((1 : BitVec 64) <<< (63 : Nat)) ||| ((0x7FFFFFFF : BitVec 64) <<< (32 : Nat))) =
      ((BitVec.ofNat 64 (2 ^ 31 + 0x7FFFFFFF)) <<< (32 : Nat)) := by decide
  have hp := bv64_pack32_fields (hi := BitVec.ofNat 64 (2 ^ 31 + 0x7FFFFFFF)) (ww := ww)
    (by decide) (Nat.lt_of_le_of_lt hww (by decide))
  dsimp only at hp ⊢
  rw [hhi]
  have ⟨h0, h1, h2⟩ := hp
  refine ⟨h0, ?_, ?_⟩
  · simpa only [show (BitVec.ofNat 64 (2 ^ 31 + 0x7FFFFFFF)).toNat % 2 ^ 31 = 0x7FFFFFFF
      from by decide] using h1
  · simp only [show (BitVec.ofNat 64 (2 ^ 31 + 0x7FFFFFFF)).toNat / 2 ^ 31 = 1 from by decide]
      at h2
    exact h2 ▸ Nat.one_ne_zero

/-! ## 2. WP Proofs for Top-Level Wrappers (`bare_validate_exact`, `_tid`, `bare_decode_tape`) -/

private theorem vm_wrap_min_ww {wb : List UInt8} {workLen : Val i64}
    {Jww : Cont [i64]} {mem : Mem 64} (hwbLen : workLen.toNat = wb.length)
    (hJ : ∀ ww : Val i64, ww.toNat = min (wb.length / 8) 0xFFFFFFFF →
      ww.toNat ≤ 0xFFFFFFFF → ww.toNat < 2 ^ 32 → 8 * ww.toNat ≤ wb.length →
      Jww (ww, ()) mem) :
    (0xFFFFFFFF < (workLen >>> (3 : Nat)).toNat → Jww (0xFFFFFFFF, ()) mem) ∧
    (¬ (0xFFFFFFFF < (workLen >>> (3 : Nat)).toNat) →
      Jww (workLen >>> (3 : Nat), ()) mem) := by
  have hshr : (workLen >>> (3 : Nat)).toNat = wb.length / 8 := by
    rw [bv64_ushiftRight_toNat, hwbLen]
  have hc64 : (0xFFFFFFFF : BitVec 64).toNat = 0xFFFFFFFF := rfl
  refine ⟨fun hgt => ?_, fun hle => ?_⟩
  · have hgt' : 0xFFFFFFFF < wb.length / 8 := hshr ▸ hgt
    have h8le : 8 * 0xFFFFFFFF ≤ wb.length :=
      Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_of_lt hgt')) (Nat.mul_div_le wb.length 8)
    exact hJ 0xFFFFFFFF (by rw [hc64]; exact (Nat.min_eq_right (Nat.le_of_lt hgt')).symm)
      (by rw [hc64]; exact Nat.le_refl _) (by rw [hc64]; decide) (by rw [hc64]; exact h8le)
  · have hle' : wb.length / 8 ≤ 0xFFFFFFFF := Nat.le_of_not_lt (hshr ▸ hle)
    exact hJ (workLen >>> (3 : Nat)) (by rw [hshr]; exact (Nat.min_eq_left hle').symm)
      (by rw [hshr]; exact hle') (by rw [hshr]; exact Nat.lt_of_le_of_lt hle' (by decide))
      (by rw [hshr]; exact Nat.mul_div_le wb.length 8)

private theorem vm_wrap_call_exec_bytes {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rom romLen wire wireLen work cfg : Val i64} {romBs wbs wb : List UInt8}
    {ww : Val i64} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hVM : Γ.Has "bare_vm_exec" vmExecSpec)
    (hm : (bytes rom romBs ⋆ bytes wire wbs ⋆ bytes work wb ⋆ R) mem)
    (hrLen : romLen.toNat = romBs.length) (hwLen : wireLen.toNat = wbs.length)
    (hfitR : romBs.length < 2 ^ 60) (hfitW : wbs.length < 2 ^ 60) (hfitB : wb.length < 2 ^ 60)
    (h8ww : 8 * ww.toNat ≤ wb.length) (hcfg0 : cfg.toNat % 2 ^ 32 = ww.toNat)
    (hwwLt : ww.toNat < 2 ^ 32)
    (hPost : ∀ rc (ws' : List (BitVec 64)) (m1 : Mem 64),
      ws'.length = ww.toNat →
      (bytesOf (t := i64) ws' ++ wb.drop (8 * ww.toNat)).length = wb.length →
      (bytes rom romBs ⋆ bytes wire wbs ⋆
        bytes work (bytesOf (t := i64) ws' ++ wb.drop (8 * ww.toNat)) ⋆ R) m1 →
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
      wp Γ Q X (k (rc, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bare_vm_exec"
      (Arg.var rom, Arg.var romLen, Arg.var wire, Arg.var wireLen,
        Arg.var work, Arg.var cfg, ()) k) mem := by
  obtain ⟨ws, hwsLen, hmSp⟩ := bytes_to_array64_split (m := mem)
    (R := bytes rom romBs ⋆ bytes wire wbs ⋆ R) (by fperm hm) h8ww hfitB
  refine call_vm_exec hVM (R := bytes (work + BitVec.ofNat 64 (8 * ww.toNat))
      (wb.drop (8 * ww.toNat)) ⋆ R) (by fperm hmSp) hrLen hwLen hfitR hfitW
    (by rw [hcfg0, hwsLen]; exact Nat.le_refl _) (by rw [hwsLen]; exact hwwLt) ?_
  dsimp only
  intro rc ws' m1 hws'Len hm1 hSound hComp
  have hws'Ww : ws'.length = ww.toNat := by rw [hws'Len, hwsLen]
  obtain ⟨hwb'Len, hmJoin⟩ := array64_to_bytes_join (work := work) (ws' := ws') (m := m1)
    (tail := wb.drop (8 * ww.toNat)) (ww := ww.toNat) hws'Ww
    (by rw [List.length_drop, Nat.add_sub_of_le h8ww]; exact hfitB)
    (R := bytes rom romBs ⋆ bytes wire wbs ⋆ R) (by fperm hm1)
  have hwb'Eq : (bytesOf (t := i64) ws' ++ wb.drop (8 * ww.toNat)).length = wb.length := by
    rw [hwb'Len, List.length_drop, Nat.add_sub_of_le h8ww]
  exact hPost rc ws' m1 hws'Ww hwb'Eq (by fperm hmJoin) hSound hComp

public theorem bare_validate_exact_wp (Γ : Env) (hVM : Γ.Has "bare_vm_exec" vmExecSpec) :
    ∀ xs m Q X, validateExactSpec xs m Q X → Func.wp Γ bare_validate_exact_body xs m Q X := by
  rintro ⟨rom, romLen, wire, wireLen, work, workLen, ⟨⟩⟩ mem Q X
    ⟨romBs, wbs, wb, R, hm, hrLen, hwLen, hwbLen, hfitR, hfitW, hfitB, hQ⟩
  unfold Func.wp bare_validate_exact_body
  c0_hsteps_nogrp_nobound
  refine wp_unroll_group fun Jww hJww => ?_
  have hMin := vm_wrap_min_ww hwbLen fun ww hwwEq hwwLe hwwLt h8ww => by
    refine hJww (ww, ()) mem ?_; c0_hsteps_nogrp_nobound
    obtain ⟨hcfg0, hcfg1, hcfg2⟩ := bv64_pack_validate_exact hwwLe
    refine vm_wrap_call_exec_bytes hVM hm hrLen hwLen hfitR hfitW hfitB h8ww hcfg0 hwwLt
      fun rc ws' m1 _ hwb'Eq hmJoin hSound hComp => ?_
    c0_hsplit_nobound
    · have hrcMax := hc; clear hc; c0_hsteps_nogrp_nobound
      refine hQ 0#64 _ m1 hwb'Eq hmJoin (Or.inl rfl) (fun h => absurd h (by decide)) ?_
      intro r ty hdec hty hwLe; dsimp only; intro hnLe hscrLe _
      have hroot : r.nodes.size - 1 < r.nodes.size :=
        Nat.sub_lt (romWf_sizes_lt r (encodeRom_of_decodeRom hdec).1).1 (by decide)
      have hrootEq : (if (0x7FFFFFFF : Nat) = 0x7FFFFFFF then r.nodes.size - 1 else 0x7FFFFFFF) =
          r.nodes.size - 1 := rfl
      exact hComp r ty hdec (by rw [hcfg1, hrootEq]; exact hroot)
        (by rw [hcfg1, hrootEq]; exact hty) hwLe (by rw [hcfg0, hwwEq]; exact hnLe)
        (by rw [hcfg0, hwwEq]; exact hscrLe)
        (fun _ _ h => absurd rfl (by rw [hcfg2] at h; exact h)) hrcMax
    · have hrcNe := hc; clear hc; c0_hsteps_nogrp_nobound
      obtain ⟨r, rootTid, ty, tape, v, hdec, hrtEq, _, hty, _, hde, henc, _, _⟩ := hSound hrcNe
      rw [hcfg1] at hrtEq; simp only [↓reduceIte] at hrtEq; subst hrtEq
      exact hQ 1#64 _ m1 hwb'Eq hmJoin (Or.inr rfl)
        (fun _ => ⟨r, ty, v, hdec, hty, hde, henc⟩)
        (fun _ _ _ _ _ _ _ h => absurd h (by decide))
  clear hJww; c0_hsplit_nobound
  · frecipe vmRet (hMin.1 hc)
  · frecipe vmRet (hMin.2 hc)

public theorem bare_validate_tid_wp (Γ : Env) (hVM : Γ.Has "bare_vm_exec" vmExecSpec) :
    ∀ xs m Q X, validateTidSpec xs m Q X → Func.wp Γ bare_validate_tid_body xs m Q X := by
  rintro ⟨rom, romLen, wire, wireLen, work, tidWlen, ⟨⟩⟩ mem Q X
    ⟨romBs, wbs, wb, R, hm, hrLen, hwLen, hwlLe, hfitR, hfitW, hfitB, hQ⟩
  unfold Func.wp bare_validate_tid_body
  have htidEq : (tidWlen >>> (32 : Nat)).toNat = tidWlen.toNat / 2 ^ 32 :=
    bv64_ushiftRight_toNat tidWlen 32
  have hwlenEq : (tidWlen &&& 0xFFFFFFFF).toNat = tidWlen.toNat % 2 ^ 32 :=
    BvBits.bv_mask_low_bits_toNat tidWlen (k := 32) (by decide)
  c0_hsplit_nobound
  · have hge' : 0x7FFFFFFF ≤ tidWlen.toNat / 2 ^ 32 := htidEq ▸ hc
    clear hc; c0_hsteps_nogrp_nobound
    exact hQ 0#64 wb mem rfl hm (Or.inl rfl) (fun h => absurd h (by decide))
      (fun _ _ _ hlt' => absurd hlt' (Nat.not_lt_of_ge hge'))
  · have hlt' : tidWlen.toNat / 2 ^ 32 < 0x7FFFFFFF := Nat.lt_of_not_le (htidEq ▸ hc)
    clear hc; c0_hsteps_nogrp_nobound
    have hwwEq : ((tidWlen &&& 0xFFFFFFFF) >>> (3 : Nat)).toNat =
        (tidWlen.toNat % 2 ^ 32) / 8 := by
      rw [bv64_ushiftRight_toNat, hwlenEq]
    have h8ww : 8 * ((tidWlen &&& 0xFFFFFFFF) >>> (3 : Nat)).toNat ≤ wb.length := by
      rw [hwwEq]; exact Nat.le_trans (Nat.mul_div_le _ 8) hwlLe
    have hwwLt : ((tidWlen &&& 0xFFFFFFFF) >>> (3 : Nat)).toNat < 2 ^ 32 := by
      rw [hwwEq]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ 8) (Nat.mod_lt _ (by decide))
    obtain ⟨hcfg0, hcfg1, hcfg2⟩ := bv64_pack_validate_tid
      (tid := tidWlen >>> (32 : Nat)) (ww := (tidWlen &&& 0xFFFFFFFF) >>> (3 : Nat))
      (htidEq ▸ hlt') hwwLt
    have hne7f : ¬ (tidWlen.toNat / 2 ^ 32 = 0x7FFFFFFF) := Nat.ne_of_lt hlt'
    refine vm_wrap_call_exec_bytes hVM hm hrLen hwLen hfitR hfitW hfitB h8ww hcfg0 hwwLt
      fun rc ws' m1 _ hwb'Eq hmJoin hSound hComp => ?_
    c0_hsplit_nobound
    · have hrcMax := hc; clear hc; c0_hsteps_nogrp_nobound
      refine hQ 0#64 _ m1 hwb'Eq hmJoin (Or.inl rfl) (fun h => absurd h (by decide)) ?_
      intro r ty hdec _ htidR hty hwLe hnLe hscrLe _
      exact hComp r ty hdec
        (by rw [hcfg1, htidEq, ite_eq_right_iff.mpr (fun h => absurd h hne7f)]; exact htidR)
        (by rw [hcfg1, htidEq, ite_eq_right_iff.mpr (fun h => absurd h hne7f)]; exact hty) hwLe
        (by rw [hcfg0, hwwEq]; exact hnLe) (by rw [hcfg0, hwwEq]; exact hscrLe)
        (fun _ _ h => absurd rfl (by rw [hcfg2] at h; exact h)) hrcMax
    · have hrcNe := hc; clear hc; c0_hsteps_nogrp_nobound
      obtain ⟨r, rootTid, ty, tape, v, hdec, hrtEq, hrtLt, hty, _, hde, henc, _, _⟩ :=
        hSound hrcNe
      rw [hcfg1, htidEq, ite_eq_right_iff.mpr (fun h => absurd h hne7f)] at hrtEq; subst hrtEq
      exact hQ 1#64 _ m1 hwb'Eq hmJoin (Or.inr rfl)
        (fun _ => ⟨r, ty, v, hdec, hrtLt, hty, hde, henc⟩)
        (fun _ _ _ _ _ _ _ _ _ h => absurd h (by decide))

public theorem bare_decode_tape_wp (Γ : Env) (hVM : Γ.Has "bare_vm_exec" vmExecSpec) :
    ∀ xs m Q X, decodeTapeSpec xs m Q X → Func.wp Γ bare_decode_tape_body xs m Q X := by
  rintro ⟨rom, romLen, wire, wireLen, work, workLen, ⟨⟩⟩ mem Q X
    ⟨romBs, wbs, wb, R, hm, hrLen, hwLen, hwbLen, hfitR, hfitW, hfitB, hQ⟩
  unfold Func.wp bare_decode_tape_body
  c0_hsteps_nogrp_nobound
  refine wp_unroll_group fun Jww hJww => ?_
  have hMin := vm_wrap_min_ww hwbLen fun ww hwwEq hwwLe hwwLt h8ww => by
    refine hJww (ww, ()) mem ?_; c0_hsteps_nogrp_nobound
    obtain ⟨hcfg0, hcfg1, hcfg2⟩ := bv64_pack_decode_tape hwwLe
    refine vm_wrap_call_exec_bytes hVM hm hrLen hwLen hfitR hfitW hfitB h8ww hcfg0 hwwLt
      fun rc ws' m1 _ hwb'Eq hmJoin hSound hComp => ?_
    c0_hsteps_nogrp_nobound
    refine hQ rc _ m1 hwb'Eq hmJoin ?_ ?_
    · intro hrcNe
      obtain ⟨r, rootTid, ty, tape, v, hdec, hrtEq, _, hty, hrun, hde, henc, hencT, hEm⟩ :=
        hSound hrcNe
      rw [hcfg1] at hrtEq; simp only [↓reduceIte] at hrtEq; subst hrtEq
      simp only [eq_true hcfg2, ↓reduceIte] at hEm
      rcases hEm with ⟨hrcLen, h3Le, hbytesEq⟩
      refine ⟨r, ty, tape, v, hdec, hty, hrun, hde, henc, hencT, hrcLen, ?_, ?_⟩
      · rw [List.length_append]
        refine Nat.le_trans ?_ (Nat.le_add_right _ _)
        rw [bytesOf64_length, show 24 * tape.length = 8 * (3 * tape.length) from
          Nat.mul_assoc 8 3 tape.length ▸ rfl]
        exact Nat.mul_le_mul_left 8 h3Le
      · rw [show 24 * tape.length = 8 * (3 * tape.length) from
            Nat.mul_assoc 8 3 tape.length ▸ rfl,
          bytesOf64_take_eq h3Le, hbytesEq]
    · intro r ty hdec hty hwLe; dsimp only; intro hnLe hscrLe hcapT hrcMax
      have hroot : r.nodes.size - 1 < r.nodes.size :=
        Nat.sub_lt (romWf_sizes_lt r (encodeRom_of_decodeRom hdec).1).1 (by decide)
      have hrootEq : (if (0x7FFFFFFF : Nat) = 0x7FFFFFFF then r.nodes.size - 1 else 0x7FFFFFFF) =
          r.nodes.size - 1 := rfl
      exact hComp r ty hdec (by rw [hcfg1, hrootEq]; exact hroot)
        (by rw [hcfg1, hrootEq]; exact hty) hwLe (by rw [hcfg0, hwwEq]; exact hnLe)
        (by rw [hcfg0, hwwEq]; exact hscrLe)
        (fun tape hex _ => by
          rw [hcfg1, hrootEq] at hex; rw [hcfg0, hwwEq]; exact hcapT tape hex) hrcMax
  clear hJww; c0_hsplit_nobound
  · frecipe vmRet (hMin.1 hc)
  · frecipe vmRet (hMin.2 hc)

/-! ## 3. WP Proof for Universal `BareVM` Driver (`bare_vm_exec_wp`) (`<= std3`) -/

private theorem exit_ok_ne_allOnes {tnodes : Val i64} {emlen lim tot : Nat}
    (htn : tnodes.toNat = emlen) (hle : 3 * emlen ≤ lim) (hbd : lim ≤ tot)
    (htot : tot < 2 ^ 32) : tnodes ≠ 0xFFFFFFFFFFFFFFFF#64 := by
  intro h
  have h2 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  have hlt : emlen < 2 ^ 32 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_mul_of_pos_left emlen (by decide : 0 < 3)) (Nat.le_trans hle hbd)) htot
  rw [← htn, h, h2] at hlt
  exact Nat.not_lt_of_ge (by decide : 2 ^ 32 ≤ 2 ^ 64 - 1) hlt

private theorem load_frame_bounds {n len cap : Nat}
    (h1 : 4 * (n + 1) ≤ len) (h2 : len = 4 * cap) (h3 : cap < 2 ^ 30) :
    4 * n < len ∧ 4 * n + 1 < len ∧ 4 * n + 2 < len ∧ 4 * n + 3 < len ∧
    4 * n < 2 ^ 32 ∧ 4 * n + 1 < 2 ^ 32 ∧ 4 * n + 2 < 2 ^ 32 ∧
    4 * n + 3 < 2 ^ 32 ∧ n < 2 ^ 30 := by
  have h1' : 4 * n + 4 ≤ len := by rw [Nat.mul_add, Nat.mul_one] at h1; exact h1
  have h3l : 4 * n + 3 < len := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h1'
  have hcap4 : 4 * cap < 2 ^ 32 := Nat.mul_lt_mul_of_pos_left h3 (by decide)
  have h3_32 : 4 * n + 3 < 2 ^ 32 := Nat.lt_trans (h2 ▸ h3l) hcap4
  have h4n : 4 * n < 4 * cap := Nat.lt_of_le_of_lt (Nat.le_add_right (4 * n) 3) (h2 ▸ h3l)
  have hnc : n < cap := Nat.lt_of_mul_lt_mul_left h4n
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) h3l,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) h3l,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) h3l, h3l,
    Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) h3_32,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) h3_32,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) h3_32, h3_32, Nat.lt_trans hnc h3⟩

private theorem load_opc_bounds {tid N T F len : Nat}
    (htid : tid < N) (hN : N < 2 ^ 32)
    (hlen : len = 24 + 16 * N + 8 * T + 4 * F) :
    tid < 2 ^ 32 ∧ 24 + 16 * tid < len ∧ 24 + 16 * tid < 2 ^ 64 := by
  have h1 : 24 + 16 * tid < 24 + 16 * N :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left htid (by decide)) 24
  have h2 : 24 + 16 * N ≤ len := by
    rw [hlen]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have htid32 : tid < 2 ^ 32 := Nat.lt_trans htid hN
  exact ⟨htid32, Nat.lt_of_lt_of_le h1 h2,
    Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left htid32 (by decide)) 24)
      (by decide)⟩

private theorem hdr_arith_bounds {N T : Nat} (hN : N < 2 ^ 32) (hT : T < 2 ^ 32) :
    N < 2 ^ 64 ∧ T < 2 ^ 64 ∧ 16 * N < 2 ^ 64 ∧ 24 + 16 * N < 2 ^ 64 ∧
    8 * T < 2 ^ 64 ∧ (24 + 16 * N) + 8 * T < 2 ^ 64 := by
  have h16 : 16 * N < 16 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hN (by decide)
  have h24 : 24 + 16 * N < 24 + 16 * 2 ^ 32 := Nat.add_lt_add_left h16 24
  have h8 : 8 * T < 8 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hT (by decide)
  exact ⟨Nat.lt_trans hN (by decide), Nat.lt_trans hT (by decide),
    Nat.lt_trans h16 (by decide), Nat.lt_trans h24 (by decide),
    Nat.lt_trans h8 (by decide), Nat.lt_trans (Nat.add_lt_add h24 h8) (by decide)⟩

private theorem encodeRom_hdr_bounds {N T F : Nat} :
    4 + 4 ≤ 24 + 16 * N + 8 * T + 4 * F ∧
    8 + 4 ≤ 24 + 16 * N + 8 * T + 4 * F ∧
    16 + 4 ≤ 24 + 16 * N + 8 * T + 4 * F := by
  have h24 : 24 ≤ 24 + 16 * N + 8 * T + 4 * F := Nat.le_trans (Nat.le_add_right 24 _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  exact ⟨Nat.le_trans (by decide) h24, Nat.le_trans (by decide) h24, Nat.le_trans (by decide) h24⟩

private theorem scratch_arith_bounds {md wl : Nat} (hmd : md < 2 ^ 32) (hwl : wl ≤ 0x0FFFFFFF) :
    md < 2 ^ 64 ∧ md + 1 < 2 ^ 64 ∧ (md + 1) * 4 < 2 ^ 64 ∧ wl * 4 < 2 ^ 64 ∧
    4 + 4 * (md + 1) < 2 ^ 64 ∧ 4 + 4 * (md + 1) + 4 * wl < 2 ^ 64 := by
  have hsc : md + 1 ≤ 2 ^ 32 := hmd
  have h4sc : 4 * (md + 1) ≤ 4 * 2 ^ 32 := Nat.mul_le_mul_left 4 hsc
  have ha : 4 + 4 * (md + 1) ≤ 4 + 4 * 2 ^ 32 := Nat.add_le_add_left h4sc 4
  have h4w : 4 * wl ≤ 4 * 0x0FFFFFFF := Nat.mul_le_mul_left 4 hwl
  exact ⟨Nat.lt_trans hmd (by decide), Nat.lt_of_le_of_lt hsc (by decide),
    Nat.lt_of_le_of_lt (Nat.mul_comm 4 _ ▸ h4sc) (by decide),
    Nat.lt_of_le_of_lt (Nat.mul_comm 4 _ ▸ h4w) (by decide),
    Nat.lt_of_le_of_lt ha (by decide),
    Nat.lt_of_le_of_lt (Nat.add_le_add ha h4w) (by decide)⟩

private theorem carve_setup_bounds {twlim md wl wsLen : Nat}
    (htwBd : twlim + (4 + 4 * (md + 1) + 4 * wl) ≤ wsLen) (hwsLen : wsLen < 2 ^ 32) :
    md + 1 < 2 ^ 30 ∧ wl < 2 ^ 30 := by
  have hscr : 4 + 4 * (md + 1) + 4 * wl < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ twlim) htwBd) hwsLen
  have h4md : 4 * (md + 1) < 4 * 2 ^ 30 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ 4) (Nat.le_add_right _ _)) hscr
  have h4wl : 4 * wl < 4 * 2 ^ 30 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hscr
  exact ⟨Nat.lt_of_mul_lt_mul_left h4md, Nat.lt_of_mul_lt_mul_left h4wl⟩

private theorem opc8_some_bounds {tid N T F len remLen cap wpLen pos : Nat}
    (htid : tid < N) (hN : N < 2 ^ 32) (hlen : len = 24 + 16 * N + 8 * T + 4 * F)
    (hstk : 4 * (remLen + 1) ≤ 4 * cap) (hcap : cap < 2 ^ 30)
    (hw : wpLen ≤ 0x0FFFFFFF) (hpos : pos < wpLen) :
    tid < 2 ^ 32 ∧ 24 + 16 * tid + 4 + 4 ≤ len ∧ 24 + 16 * tid + 4 < 2 ^ 64 ∧
    4 * remLen + 1 < 4 * cap ∧ 4 * remLen + 1 < 2 ^ 32 ∧ pos + 1 < 2 ^ 64 := by
  have htid32 : tid < 2 ^ 32 := Nat.lt_trans htid hN
  have h16le : 24 + 16 * tid + 8 ≤ 24 + 16 * N := by
    have hmul : 16 * (tid + 1) ≤ 16 * N := Nat.mul_le_mul_left 16 htid
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have h8 : 24 + 16 * tid + 8 ≤ 24 + (16 * tid + 16) := by
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_left (by decide : 8 ≤ 16) _
    exact Nat.le_trans h8 (Nat.add_le_add_left hmul 24)
  have hlenLe : 24 + 16 * tid + 4 + 4 ≤ len := by
    rw [hlen]; exact Nat.le_trans h16le
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hoff64 : 24 + 16 * tid + 4 < 2 ^ 64 := Nat.lt_trans
    (Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left htid32 (by decide))
      24) 4) (by decide)
  have hstk' : 4 * remLen + 4 ≤ 4 * cap := by rw [Nat.mul_add, Nat.mul_one] at hstk; exact hstk
  have hslotLt : 4 * remLen + 1 < 4 * cap :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hstk'
  have hslot32 : 4 * remLen + 1 < 2 ^ 32 :=
    Nat.lt_trans hslotLt (Nat.mul_lt_mul_of_pos_left hcap (by decide))
  have hpos64 : pos + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.succ_lt_succ hpos) (Nat.lt_of_le_of_lt (Nat.succ_le_succ hw) (by decide))
  exact ⟨htid32, hlenLe, hoff64, hslotLt, hslot32, hpos64⟩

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
    rw [hrun]; cases fuel <;> simp only [vmRunFuel, Option.map_some, List.append_nil]
  obtain ⟨hwsLen, hwsTake, hmRe⟩ := vmHeap_reassemble hc hh
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · refine hRF _ m hwsLen hmRe fun ty hty _ => ?_
    have hneNat : pos.toNat ≠ c.wbs.length := fun h =>
      hne (BitVec.eq_of_toNat_eq (by rw [hc.2.2.1, h]))
    have hnone : vmRunExact c.r (toBA c.wbs) c.rootTid = none := by
      unfold vmRunExact; rw [hrun0]; simp only [toBA_size, beq_false_of_ne hneNat]; rfl
    exact (vmRunExact_refines_decodeExact hc.1 hc.2.2.2.2.1 hty (toBA c.wbs)
      (by rw [toBA_size]; exact Nat.lt_of_le_of_lt hc.2.2.2.1 (by decide))).2.mp hnone
  · have heqNat : pos.toNat = c.wbs.length := by rw [← hc.2.2.1, heq]
    have hexact : vmRunExact c.r (toBA c.wbs) c.rootTid = some emitted := by
      unfold vmRunExact; rw [hrun0, heqNat]; simp only [toBA_size, beq_self_eq_true]; rfl
    obtain ⟨ty, hty, _, _, _⟩ := romToResolvedTy?_wf hc.1 c.rootTid hc.2.2.2.2.1
    obtain ⟨hencT, v, hde, henc⟩ := (vmRunExact_refines_decodeExact hc.1 hc.2.2.2.2.1 hty
      (toBA c.wbs)
      (by rw [toBA_size]; exact Nat.lt_of_le_of_lt hc.2.2.2.1 (by decide))).1 emitted hexact
    refine ⟨fun hemNe => ?_, fun hemEq => ?_⟩
    · unfold VmEmitInv at hEmit
      simp only [eq_true hemNe, ↓reduceIte] at hEmit
      rcases hEmit with ⟨htnEq, htwEq, htwLe, hbytesEq⟩
      have htot := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hbd := hc.2.2.2.2.2.2.2.2.2.2.2.1
      have h3le : 3 * emitted.length ≤ c.tapeWlim := htwEq ▸ htwLe
      have hbdLim : c.tapeWlim ≤ c.totalLen := Nat.le_trans (Nat.le_add_right _ _) hbd
      have hrcNe : tnodes ≠ 0xFFFFFFFFFFFFFFFF#64 := exit_ok_ne_allOnes htnEq h3le hbdLim htot
      refine hSucc tnodes _ m hwsLen hmRe hrcNe ⟨ty, v, hty, hexact, hde, henc, hencT, ?_⟩
      simp only [eq_true hemNe, ↓reduceIte]
      refine ⟨htnEq, by rw [hwsLen]; exact Nat.le_trans h3le hbdLim, ?_⟩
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
  have hscPos : 1 ≤ c.stackCap := hc.2.2.2.2.2.1 ▸ Nat.succ_pos _
  have hstk4 : 4 ≤ wsStk.length := h3 ▸ Nat.mul_le_mul_left 4 hscPos
  have hmStk : (array64 c.stk wsStk ⋆
      (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
        array64 c.tmp4 wsTmp4 ⋆ array64 c.kdescs wsKdescs ⋆ array64 c.stmp wsStmp ⋆
        array64 c.tail c.wsTail ⋆ c.R)) m := by fperm hm
  obtain ⟨hs0, hs1, hs2, hs3, hlen', hm4⟩ := array64_store4_at (top := 0#64) (v0 := 0#64)
    (v1 := BitVec.ofNat 64 c.rootTid) (v2 := 0#64) (v3 := 0#64)
    (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_add]; exact hstk4)
    (by decide) hmStk
  simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_add] at hlen' hm4
  have hm4' : (array64 c.stk
        ((((wsStk.set 0 0#64).set 1 (BitVec.ofNat 64 c.rootTid)).set 2 0#64).set 3 0#64) ⋆
      (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
        array64 c.tmp4 wsTmp4 ⋆ array64 c.kdescs wsKdescs ⋆ array64 c.stmp wsStmp ⋆
        array64 c.tail c.wsTail ⋆ c.R))
      (storeMem (storeMem (storeMem (storeMem m i64 (c.stk + 0 * 8) 0)
        i64 (c.stk + 1 * 8) (BitVec.ofNat 64 c.rootTid)) i64 (c.stk + 2 * 8) 0)
        i64 (c.stk + 3 * 8) 0) := hm4
  refine ⟨hs0, hs1, hs2, hs3, ?_⟩
  have hdepLe : nodeDepth c.r c.rootTid ≤ c.r.maxDepth.toNat := by
    have hwf := hc.1; unfold BareRom.Wf romWfB at hwf
    simp only [Bool.and_eq_true] at hwf
    exact allRomNodesDepthLeB_at c.r.nodes.size c.rootTid hc.2.2.2.2.1 hwf.2
  have hst0 : VmStateWf c.r (toBA c.wbs) 0 [] [.val c.rootTid] :=
    ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h),
     trivial, trivial,
     fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact ⟨hc.2.2.2.2.1, hdepLe⟩⟩
  refine ⟨wsTape, wsTmp4,
    (((wsStk.set 0 0#64).set 1 (BitVec.ofNat 64 c.rootTid)).set 2 0#64).set 3 0#64,
    wsKdescs, wsStmp, [.val c.rootTid], [], [],
    stackWeight c.B c.r [.val c.rootTid] + 1,
    ⟨h1, h2, by rw [hlen', h3], h4, h5, by fperm hm4'⟩,
    hst0, rfl, rfl, stkEnc_init hstk4, rfl, rfl, Nat.lt_succ_self _, ?_, ?_⟩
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
  | nil => exact absurd hpos (by rw [hsp]; exact Nat.lt_irrefl 0)
  | cons f rest =>
    refine ⟨f, rest, rfl, ?_⟩
    have hscLt := vmConst_stackCap_lt hc
    have hstkLen : 4 * (rest.length + 1) ≤ wsStk.length := hstk.1
    rcases hh with ⟨_, _, h3, _, _, hm⟩
    obtain ⟨hb0, hb1, hb2, hb3, hbd0, hbd1, hbd2, hbd3, hn60⟩ :=
      load_frame_bounds hstkLen h3 hscLt
    have htopNat : ((sp - 1) <<< (2 : Nat)).toNat = 4 * rest.length := by
      have hsp1 : (sp - 1).toNat = rest.length := by
        rw [bv64_sub1_toNat (by rw [hsp]; exact Nat.succ_pos _), hsp]; rfl
      rw [bv64_shl2_toNat (hsp1 ▸ hn60), hsp1]
    have htop := stkEnc_top hstk
    have hmStk : (array64 c.stk wsStk ⋆
        (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
          array64 c.work wsTape ⋆ array64 c.tmp4 wsTmp4 ⋆ array64 c.kdescs wsKdescs ⋆
          array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)) m := by fperm hm
    have hl0 := loadVal_array64 (i := 4 * rest.length) hb0 hmStk
    have hl1 := loadVal_array64 (i := 4 * rest.length + 1) hb1 hmStk
    have hl2 := loadVal_array64 (i := 4 * rest.length + 2) hb2 hmStk
    have hl3 := loadVal_array64 (i := 4 * rest.length + 3) hb3 hmStk
    dsimp only at htop
    have h0g : wsStk.getD (4 * rest.length) 0#64 = wsStk[4 * rest.length]'hb0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb0]; rfl
    have h1g : wsStk.getD (4 * rest.length + 1) 0#64 = wsStk[4 * rest.length + 1]'hb1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb1]; rfl
    have h2g : wsStk.getD (4 * rest.length + 2) 0#64 = wsStk[4 * rest.length + 2]'hb2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb2]; rfl
    have h3g : wsStk.getD (4 * rest.length + 3) 0#64 = wsStk[4 * rest.length + 3]'hb3 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb3]; rfl
    rw [h0g, h1g, h2g, h3g] at htop
    have ha0 := bv64_stk_slot_addr0 c.stk ((sp - 1) <<< (2 : Nat)) htopNat hbd0
    have ha1 := bv64_stk_slot_addr c.stk ((sp - 1) <<< (2 : Nat)) 1 htopNat hbd1
    have ha2 := bv64_stk_slot_addr c.stk ((sp - 1) <<< (2 : Nat)) 2 htopNat hbd2
    have ha3 := bv64_stk_slot_addr c.stk ((sp - 1) <<< (2 : Nat)) 3 htopNat hbd3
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
  obtain ⟨htid32, hltLen, hno64⟩ := load_opc_bounds htid hN32 hlenR
  have hnoNat : (24 + (BitVec.ofNat 64 tid <<< (4 : Nat))).toNat = 24 + 16 * tid :=
    bv64_node_off_toNat htid32
  rcases hh with ⟨_, _, _, _, _, hm⟩
  have hld := load_bytes_at (base := c.rom) (bs := (encodeRom c.r).data.toList) (m := m)
    (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆ array64 c.tmp4 wsTmp4 ⋆
      array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆ array64 c.stmp wsStmp ⋆
      array64 c.tail c.wsTail ⋆ c.R)
    (i := 24 + 16 * tid) hltLen (Nat.le_of_lt (Nat.lt_trans hfitRL (by decide)))
    (by fperm hm)
  have ha : c.rom + BitVec.ofNat 64 (24 + 16 * tid) =
      c.rom + (24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [hnoNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hno64]
  have hget := encodeRom_node_opc c.r htid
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
  obtain ⟨hN64, hT64, h16N, h24N, h8T, hsum64⟩ := hdr_arith_bounds hN32 hT32
  have hnTBv : (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat).toNat = r.nodes.size := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hN32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN64]
  have hmDBv : (BitVec.ofNat 64 r.maxDepth.toNat).toNat = r.maxDepth.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans r.maxDepth.toNat_lt (by decide))]
  have hnGBv : (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat).toNat = r.tags.size := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hT32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT64]
  have htbEq : (24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat))).toNat =
      24 + 16 * r.nodes.size := by
    have hsh : (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat)).toNat =
        16 * r.nodes.size := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 from rfl, hnTBv,
        Nat.mul_comm, Nat.mod_eq_of_lt h16N]
    rw [bv64_add_bv_toNat (by rw [show (24 : BitVec 64).toNat = 24 from rfl, hsh]; exact h24N),
      show (24 : BitVec 64).toNat = 24 from rfl, hsh]
  have hfbEq : ((24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat))) +
      (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat <<< (3 : Nat))).toNat =
      24 + 16 * r.nodes.size + 8 * r.tags.size := by
    have hsh : (BitVec.ofNat 64 (UInt32.ofNat r.tags.size).toNat <<< (3 : Nat)).toNat =
        8 * r.tags.size := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl, hnGBv,
        Nat.mul_comm, Nat.mod_eq_of_lt h8T]
    rw [bv64_add_bv_toNat (by rw [htbEq, hsh]; exact hsum64), htbEq, hsh]
  exact ⟨hnTBv, hmDBv, hnGBv, htbEq, hfbEq⟩

private theorem vm_exec_scratch_arith {r : BareRom} {wbs : List UInt8} {wireLen : Val i64}
    (hwLen : wireLen.toNat = wbs.length) (hleW : wbs.length ≤ 0x0FFFFFFF) :
    (BitVec.ofNat 64 r.maxDepth.toNat + 1).toNat = r.maxDepth.toNat + 1 ∧
    ((BitVec.ofNat 64 r.maxDepth.toNat + 1) <<< (2 : Nat)).toNat = 4 * (r.maxDepth.toNat + 1) ∧
    (wireLen <<< (2 : Nat)).toNat = 4 * wbs.length ∧
    (4 + ((BitVec.ofNat 64 r.maxDepth.toNat + 1) <<< (2 : Nat)) +
      (wireLen <<< (2 : Nat))).toNat = vmScratchWords r wbs.length := by
  obtain ⟨hmd64, hsc64, h4sc64, h4wl64, ha64, hsn64⟩ :=
    scratch_arith_bounds r.maxDepth.toNat_lt hleW
  have hmDBv : (BitVec.ofNat 64 r.maxDepth.toNat).toNat = r.maxDepth.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmd64]
  have hscEq : (BitVec.ofNat 64 r.maxDepth.toNat + 1).toNat = r.maxDepth.toNat + 1 := by
    rw [bv64_add1_toNat (by rw [hmDBv]; exact hsc64), hmDBv]
  have hsh1 : ((BitVec.ofNat 64 r.maxDepth.toNat + 1) <<< (2 : Nat)).toNat =
      4 * (r.maxDepth.toNat + 1) := by
    rw [bv64_shl_toNat_of_lt (by rw [hscEq, show (2 : Nat) ^ 2 = 4 from rfl]; exact h4sc64),
      hscEq, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]
  have hsh2 : (wireLen <<< (2 : Nat)).toNat = 4 * wbs.length := by
    rw [bv64_shl_toNat_of_lt (by rw [hwLen, show (2 : Nat) ^ 2 = 4 from rfl]; exact h4wl64),
      hwLen, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]
  have hsnEq : (4 + ((BitVec.ofNat 64 r.maxDepth.toNat + 1) <<< (2 : Nat)) +
      (wireLen <<< (2 : Nat))).toNat = vmScratchWords r wbs.length := by
    unfold vmScratchWords
    have ha1 : (4 + ((BitVec.ofNat 64 r.maxDepth.toNat + 1) <<< (2 : Nat))).toNat =
        4 + 4 * (r.maxDepth.toNat + 1) := by
      rw [bv64_add_bv_toNat (by rw [show (4 : BitVec 64).toNat = 4 from rfl, hsh1]; exact ha64),
        show (4 : BitVec 64).toNat = 4 from rfl, hsh1]
    rw [bv64_add_bv_toNat (by rw [ha1, hsh2]; exact hsn64), ha1, hsh2]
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
    rw [bv64_add1_toNat (by rw [hmDBv]; exact Nat.lt_trans hmd (by decide)), hmDBv]
  have hTmp : c.work + c.twlim * 8 = c.tmp4 := by
    unfold VmConst.tmp4
    exact congrArg (c.work + ·) (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat, h1,
        Nat.mul_comm]))
  have hStk : c.work + c.twlim * 8 + 4 * 8 = c.stk := by rw [hTmp]; rfl
  have hKd : c.work + c.twlim * 8 + 4 * 8 +
      ((BitVec.ofNat 64 c.r.maxDepth.toNat + 1) <<< (2 : Nat)) * 8 = c.kdescs := by
    rw [hStk]; unfold VmConst.kdescs
    have h := bv64_mul8_shl2 (x := BitVec.ofNat 64 c.r.maxDepth.toNat + 1) (hscEq ▸ hmd)
    rw [hscEq, ← h2] at h; exact congrArg (c.stk + ·) h
  have hStmp : c.work + c.twlim * 8 + 4 * 8 +
      ((BitVec.ofNat 64 c.r.maxDepth.toNat + 1) <<< (2 : Nat)) * 8 +
      (c.wireLen <<< (1 : Nat)) * 8 = c.stmp := by
    rw [hKd]; unfold VmConst.stmp
    have h := bv64_shl1_mul8 (x := c.wireLen) (h3 ▸ hwl)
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
    have : ¬ pos.toNat < c.wbs.length := Nat.not_lt_of_ge (hc.2.2.1 ▸ hge)
    simp only [this, ↓reduceDIte]
  exact vmHeap_fail_none hc hRF hh (Nat.lt_of_le_of_lt (Nat.zero_le w) hfuel)
    (List.cons_ne_nil _ _) hrun hstepN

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
    hposLt (Nat.le_of_lt (Nat.lt_trans hfitW (by decide))) (by fperm hm)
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
  have hb0 : (c.wbs[pos.toNat]'hposLt) = 0 := uint8_of_setWidth64_eq hbv0
  have hget : (toBA c.wbs)[pos.toNat]'(by rw [toBA_size]; exact hposLt) = 0 := hb0
  have hpos1 : (pos + 1).toNat = pos.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hposLt)
      (Nat.lt_of_le_of_lt hc.2.2.2.1 (by decide)))
  have hsp1 : (sp - 1).toNat = rest.length := by
    rw [bv64_sub1_toNat (by rw [hsp]; exact Nat.succ_pos _), hsp]; rfl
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
  have hb0 : (c.wbs[pos.toNat]'hposLt) = 0 := uint8_of_setWidth64_eq hbv0
  have hget : (toBA c.wbs)[pos.toNat]'(by rw [toBA_size]; exact hposLt) = 0 := hb0
  have hpos1 : (pos + 1).toNat = pos.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hposLt)
      (Nat.lt_of_le_of_lt hc.2.2.2.1 (by decide)))
  have hsp1 : (sp - 1).toNat = rest.length := by
    rw [bv64_sub1_toNat (by rw [hsp]; exact Nat.succ_pos _), hsp]; rfl
  have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) =
      some ((pos + 1).toNat, ks, rest, some ⟨tapeKindOpt, 0, 0⟩) := by
    unfold vmStep
    simp only [htid, ↓reduceDIte, hopc, beq_self_eq_true, ↓reduceIte, toBA_size, hposLt,
      hget, hpos1]
  have hfuelB : stackWeight (c.wbs.length + c.r.fields.size + 2) c.r (.val tid :: rest) < fuel := by
    unfold VmConst.B at hw; exact hw ▸ hfuel
  obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 (vmConst_fitW hc) hst
    hfuelB (List.cons_ne_nil _ _) hrun hstep
  have hEmit' : VmEmitInv c wsTape twpos tnodes (emitted ++ [⟨tapeKindOpt, 0, 0⟩]) := by
    unfold VmEmitInv at hEmit ⊢
    have hneg : ¬ (c.emitTapeVal ≠ 0) := fun h => h hem0
    simp only [eq_false hneg, ↓reduceIte] at hEmit ⊢; exact hEmit
  exact ih _ (by unfold VmConst.B at hw ⊢; exact hw ▸ hlt) _ m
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
  have hstkLen : 4 * (rest.length + 1) ≤ wsStk.length := hstk.1
  rcases hh with ⟨h1, h2, h3, h4, h5, hm⟩
  obtain ⟨htid32, hltLen4, hoff64, hslotLt, hslot32, hpos64⟩ :=
    opc8_some_bounds htid hN32 hlenR (h3 ▸ hstkLen) hscLt hc.2.2.2.1 hposLt
  have hb1 : (c.wbs[pos.toNat]'hposLt) = 1 := uint8_of_setWidth64_eq hbv1
  have hget : (toBA c.wbs)[pos.toNat]'(by rw [toBA_size]; exact hposLt) = 1 := hb1
  have hoff : ((24 + (BitVec.ofNat 64 tid <<< (4 : Nat))) + 4).toNat = 24 + 16 * tid + 4 := by
    have hno := bv64_node_off_toNat htid32
    rw [bv64_add_bv_toNat (by rw [hno, show (4 : BitVec 64).toNat = 4 from rfl]; exact hoff64),
      hno]; rfl
  refine call_rd_u32 hRD32 (R := bytes c.wire c.wbs ⋆ array64 c.work wsTape ⋆
      array64 c.tmp4 wsTmp4 ⋆ array64 c.stk wsStk ⋆ array64 c.kdescs wsKdescs ⋆
      array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)
    (by fperm hm) hoff hltLen4 hfitRL
    (by rw [toBA_encodeRom]; exact encodeRom_node_a c.r htid) ?_
  refine hkRd _ ?_
  have hmStk : (array64 c.stk wsStk ⋆
      (bytes c.rom (encodeRom c.r).data.toList ⋆ bytes c.wire c.wbs ⋆
        array64 c.work wsTape ⋆ array64 c.tmp4 wsTmp4 ⋆ array64 c.kdescs wsKdescs ⋆
        array64 c.stmp wsStmp ⋆ array64 c.tail c.wsTail ⋆ c.R)) m := by fperm hm
  obtain ⟨hs1, hm1⟩ := store_array64 (BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat)
    (i := 4 * rest.length + 1) (h3.symm ▸ hslotLt) hmStk
  have ha1 := bv64_stk_slot_addr c.stk top 1 htop hslot32
  rw [ha1] at hs1 hm1
  refine ⟨hs1, ?_⟩
  have hpos1 : (pos + 1).toNat = pos.toNat + 1 := bv64_add1_toNat hpos64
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
      ⟨h1, h2, by rw [List.length_set, h3], h4, h5, by fperm hm1⟩
      hst hw hfuel (List.cons_ne_nil _ _) hrun hstep
      hsp hktop hstk' hks hEmit ih
      (Jemit := fun xs m' => J (sp, pos + 1, ktop, xs.1, xs.2.1, ()) m')
      (fun _ _ _ h => h) hkEmit1).1,
    fun hem0 => ?_⟩
  have hfuelB : stackWeight (c.wbs.length + c.r.fields.size + 2) c.r (.val tid :: rest) < fuel := by
    unfold VmConst.B at hw; exact hw ▸ hfuel
  obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 (vmConst_fitW hc) hst
    hfuelB (List.cons_ne_nil _ _) hrun hstep
  have hEmit' : VmEmitInv c wsTape twpos tnodes (emitted ++ [⟨tapeKindOpt, 1, 0⟩]) := by
    unfold VmEmitInv at hEmit ⊢
    have hneg : ¬ (c.emitTapeVal ≠ 0) := fun h => h hem0
    simp only [eq_false hneg, ↓reduceIte] at hEmit ⊢; exact hEmit
  exact ih _ (by unfold VmConst.B at hw ⊢; exact hw ▸ hlt) _ _
    ⟨wsTape, wsTmp4, wsStk.set (4 * rest.length + 1)
      (BitVec.ofNat 64 (c.r.nodes[tid]'htid).a.toNat), wsKdescs, wsStmp,
     .val (c.r.nodes[tid]'htid).a.toNat :: rest, ks, emitted ++ [⟨tapeKindOpt, 1, 0⟩],
     fuel - 1, ⟨h1, h2, by rw [List.length_set, h3], h4, h5, by fperm hm1⟩,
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
  have hbn0 : (c.wbs[pos.toNat]'hposLt) ≠ 0 := fun h => hne0 (by rw [h]; rfl)
  have hbn1 : (c.wbs[pos.toNat]'hposLt) ≠ 1 := fun h => hne1 (by rw [h]; rfl)
  have hget0 : ((toBA c.wbs)[pos.toNat]'(by rw [toBA_size]; exact hposLt) == 0) = false :=
    beq_false_of_ne hbn0
  have hget1 : ((toBA c.wbs)[pos.toNat]'(by rw [toBA_size]; exact hposLt) == 1) = false :=
    beq_false_of_ne hbn1
  have hstepN : vmStep c.r (toBA c.wbs) pos.toNat ks (.val tid :: rest) = none := by
    unfold vmStep
    simp only [htid, ↓reduceDIte, hopc, beq_self_eq_true, ↓reduceIte, toBA_size, hposLt,
      hget0, hget1, Bool.false_eq_true]
  exact vmHeap_fail_none hc hRF hh (Nat.lt_of_le_of_lt (Nat.zero_le w) hfuel)
    (List.cons_ne_nil _ _) hrun hstepN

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
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left rem foff) hfoBd) hF32)
        (by decide))]
  have hr0 : rem = 0 := by rw [← hfbNat, hfb0]; rfl
  subst hr0
  have hstep : vmStep c.r (toBA c.wbs) pos.toNat ks (.struct_ stid foff 0 :: rest) =
      some (pos.toNat, ks, rest, none) := rfl
  have hfuelB : stackWeight (c.wbs.length + c.r.fields.size + 2) c.r
      (.struct_ stid foff 0 :: rest) < fuel := by unfold VmConst.B at hw; exact hw ▸ hfuel
  obtain ⟨hst', hlt, hf', hrun'⟩ := vm_step_advance hc.1 (vmConst_fitW hc) hst
    hfuelB (List.cons_ne_nil _ _) hrun hstep
  have hsp1 : (sp - 1).toNat = rest.length := by
    rw [bv64_sub1_toNat (by rw [hsp]; exact Nat.succ_pos _), hsp]; rfl
  exact ih _ (by unfold VmConst.B at hw ⊢; exact hw ▸ hlt) _ m
    ⟨wsTape, wsTmp4, wsStk, wsKdescs, wsStmp,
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
      let c := mkExecVmConst r wbs wsTail' rom wire wireLen work twlim cfg rootTidVal ws.length R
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
    · rw [htwlimEq, ite_eq_left_iff.mpr (fun h => absurd he h), Nat.sub_add_cancel hgeScr]
      exact hwwLe
    · rw [htwlimEq, ite_eq_right_iff.mpr (fun h => absurd h he), Nat.zero_add]
      exact Nat.le_trans hgeScr hwwLe
  obtain ⟨hmd30, hwl30⟩ := carve_setup_bounds
    (by unfold vmScratchWords at htwBd; exact htwBd) hwsLen
  obtain ⟨wsTape, wsTmp4, wsStk, wsKdescs, wsStmp, wsTail', h1, h2, h3, h4, h5, h6, hmCarve⟩ :=
    work_carve (work := work) (ws := ws0) (tapeWlim := twlim.toNat)
      (stackCap := r.maxDepth.toNat + 1) (wireLen := wbs.length) (m := m0)
      (R := bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆ R)
      (by fperm hm0) (by unfold vmScratchWords at htwBd; rw [hws0Len]; exact htwBd)
  refine ⟨wsTail', ?_⟩
  let c := mkExecVmConst r wbs wsTail' rom wire wireLen work twlim cfg rootTidVal ws.length R
  have hcOk : VmConstOk c :=
    ⟨hwf, hfitR, hwLen, hleW, hltN, rfl, htbEq, hfbEq, rfl, hgeScr,
      htwlimEq, htwBd, hwsLen, by simp only [c, h6, hws0Len, vmScratchWords]⟩
  have hHeap0 : VmHeap c wsTape wsTmp4 wsStk wsKdescs wsStmp m0 := by
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    dsimp only [c, mkExecVmConst, VmConst.tmp4, VmConst.stk, VmConst.kdescs, VmConst.stmp,
      VmConst.tail]
    fperm hmCarve
  obtain ⟨hTmp4Eq, hStkEq, hKdEq, hStmpEq⟩ := vm_exec_ptr_eqs c hmd30 hwl30 rfl rfl hwLen
  have hRtEq : rootTidVal = BitVec.ofNat 64 c.rootTid := (bv64_ofNat_toNat rootTidVal).symm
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

private theorem wp_raw_load64_idx {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {base : Val i64} {idx : Arg Val i64} {v : BitVec 64}
    {k : Val i64 → Expr Val Cont rs}
    (hl : loadVal m i64 (base + idx.val * 8) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, Arg.imm 8, ())) fun p0 =>
      .let_ (Op.mk (.add i64) (Arg.var base, Arg.var p0.fst, ())) fun p1 =>
      .load i64 (Arg.var p1.fst) k) m :=
  ⟨v, hl, hk⟩

private theorem wp_raw_load64_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {base : Val i64} {off d : Arg Val i64} {v : BitVec 64}
    {k : Val i64 → Expr Val Cont rs}
    (hl : loadVal m i64 (base + (off.val + d.val) * 8) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (off, d, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (Arg.var p0.fst, Arg.imm 8, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (Arg.var base, Arg.var p1.fst, ())) fun p2 =>
      .load i64 (Arg.var p2.fst) k) m :=
  ⟨v, hl, hk⟩

private theorem wp_raw_store64_idx {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {base : Val i64} {idx val : Arg Val i64} {k : Expr Val Cont rs}
    (hs : storeOk m i64 (base + idx.val * 8))
    (hk : wp Γ Q X k (storeMem m i64 (base + idx.val * 8) val.val)) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, Arg.imm 8, ())) fun p0 =>
      .let_ (Op.mk (.add i64) (Arg.var base, Arg.var p0.fst, ())) fun p1 =>
      .store val (Arg.var p1.fst) k) m :=
  ⟨hs, hk⟩

private theorem wp_raw_store64_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {base : Val i64} {off d val : Arg Val i64} {k : Expr Val Cont rs}
    (hs : storeOk m i64 (base + (off.val + d.val) * 8))
    (hk : wp Γ Q X k (storeMem m i64 (base + (off.val + d.val) * 8) val.val)) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (off, d, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (Arg.var p0.fst, Arg.imm 8, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (Arg.var base, Arg.var p1.fst, ())) fun p2 =>
      .store val (Arg.var p2.fst) k) m :=
  ⟨hs, hk⟩

private theorem wp_raw_store4_after0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {stk : Val i64} {base a0 v0 v1 v2 v3 : Arg Val i64}
    {k : Expr Val Cont rs}
    (hs0 : storeOk m i64 a0.val)
    (hs1 : storeOk (storeMem m i64 a0.val v0.val) i64 (stk + (base.val + 1) * 8))
    (hs2 : storeOk (storeMem (storeMem m i64 a0.val v0.val)
      i64 (stk + (base.val + 1) * 8) v1.val) i64 (stk + (base.val + 2) * 8))
    (hs3 : storeOk (storeMem (storeMem (storeMem m i64 a0.val v0.val)
      i64 (stk + (base.val + 1) * 8) v1.val) i64 (stk + (base.val + 2) * 8) v2.val)
      i64 (stk + (base.val + 3) * 8))
    (hk : wp Γ Q X k (storeMem (storeMem (storeMem (storeMem m i64 a0.val v0.val)
      i64 (stk + (base.val + 1) * 8) v1.val) i64 (stk + (base.val + 2) * 8) v2.val)
      i64 (stk + (base.val + 3) * 8) v3.val)) :
    wp Γ Q X
      (.store v0 a0
      (.let_ (Op.mk (.add i64) (base, Arg.imm 1, ())) fun p2 =>
       .let_ (Op.mk (.mul i64) (Arg.var p2.fst, Arg.imm 8, ())) fun p3 =>
       .let_ (Op.mk (.add i64) (Arg.var stk, Arg.var p3.fst, ())) fun p4 =>
       .store v1 (Arg.var p4.fst)
      (.let_ (Op.mk (.add i64) (base, Arg.imm 2, ())) fun p5 =>
       .let_ (Op.mk (.mul i64) (Arg.var p5.fst, Arg.imm 8, ())) fun p6 =>
       .let_ (Op.mk (.add i64) (Arg.var stk, Arg.var p6.fst, ())) fun p7 =>
       .store v2 (Arg.var p7.fst)
      (.let_ (Op.mk (.add i64) (base, Arg.imm 3, ())) fun p8 =>
       .let_ (Op.mk (.mul i64) (Arg.var p8.fst, Arg.imm 8, ())) fun p9 =>
       .let_ (Op.mk (.add i64) (Arg.var stk, Arg.var p9.fst, ())) fun p10 =>
       .store v3 (Arg.var p10.fst) k)))) m :=
  ⟨hs0, hs1, hs2, hs3, hk⟩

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
  · frecipe vmRet (h.1 hc)
  · frecipe vmRet (h.2 hc)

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
  · refine h1 _ (fun res m' hr =>
      vm_exec_emit_k_wp ⟨hr.1, fun hne => hJe _ m' (hJump _ _ _ (hr.2 hne))⟩) hc
  · exact hJe _ m (hJump _ _ _ (h2 hc))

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
    exact wp_raw_load64_idx hl0 (wp_raw_load64_idx hl1 (wp_raw_load64_idx hl2
      (hEmitC _ (fun res m' hr =>
        vm_exec_emit_k_wp ⟨hr.1, fun hne => hJe _ m' (hJump _ _ _ (hr.2 hne))⟩) hc)))
  · exact hJe _ m (hJump _ _ _ (h2 hc))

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
  · have hne : pos ≠ c.wireLen := hc; clear hc; frecipe vmRet (hExit.1 hne)
  · have heq : pos = c.wireLen := hc; clear hc
    refine wp_unroll_group fun Jret hJret => ?_; c0_hsplit_nobound
    · have hem : c.emitTapeVal ≠ 0 := hemEq ▸ hc; clear hc
      frecipe vmRet ((hExit.2 heq).1 hem)
    · have hem : c.emitTapeVal = 0 := hemEq ▸ hc; clear hc
      frecipe vmRet ((hExit.2 heq).2 hem)

private theorem vmFrame_eq_val_of_tag0 {f : VmFrame} (h : (frameWords f).1 = 0#64) :
    ∃ tid, f = .val tid := by
  cases f <;> first | exact ⟨_, rfl⟩ | (dsimp only [frameWords] at h; exact absurd h (by decide))

private theorem vmFrame_eq_list_of_tag1 {f : VmFrame} (h : (frameWords f).1 = 1#64) :
    ∃ etid rem, f = .list etid rem := by
  cases f <;> first | exact ⟨_, _, rfl⟩ | (dsimp only [frameWords] at h; exact absurd h (by decide))

private theorem vmFrame_eq_struct_of_tag2 {f : VmFrame} (h : (frameWords f).1 = 2#64) :
    ∃ stid foff rem, f = .struct_ stid foff rem := by
  cases f <;> first
    | exact ⟨_, _, _, rfl⟩ | (dsimp only [frameWords] at h; exact absurd h (by decide))

private theorem vmFrame_eq_map_of_ne {f : VmFrame}
    (h0 : (frameWords f).1 ≠ 0#64) (h1 : (frameWords f).1 ≠ 1#64)
    (h2 : (frameWords f).1 ≠ 2#64) :
    ∃ mtid foff rem kbase, f = .map mtid foff rem kbase := by
  cases f with
  | map mt fo r kb => exact ⟨mt, fo, r, kb, rfl⟩
  | val _ => dsimp only [frameWords] at h0; exact absurd rfl h0
  | list _ _ => dsimp only [frameWords] at h1; exact absurd rfl h1
  | struct_ _ _ _ => dsimp only [frameWords] at h2; exact absurd rfl h2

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
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hleW hleW') (by decide))] at h1
  exact h1

local fc_recipe! vmEmitOpt (h1 h2) := "
  exact vm_exec_emit_opt_wp $h1 $h2 fun _ _ _ hp => by frecipe vmRet hp
"

public theorem bare_vm_exec_wp (Γ : Env)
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
  c0_hsteps_nogrp_nobound
  refine call_rom_validate hRV (R := bytes wire wbs ⋆ R) (by fperm hm)
    hrLen hfitR (by rw [hcfgW]; exact hwwLe) hwsLen ?_
  intro rv ws0 m0 hws0Len hm0 hrv01 hrv1 hrvComp
  c0_hsplit_nobound
  · have hrv0 : rv = 0#64 := hc; clear hc; c0_hsteps_nogrp_nobound
    refine hFail0 ws0 m0 hws0Len (by fperm hm0) fun r _ hd _ _ _ hnLe _ _ => ?_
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
    obtain ⟨h4le, h8le, h16le⟩ := encodeRom_hdr_bounds (N := r.nodes.size) (T := r.tags.size)
      (F := r.fields.size)
    have hR0 : (bytes rom (encodeRom r).data.toList ⋆
        (bytes wire wbs ⋆ array (t := i64) work ws0 ⋆ R)) m0 := by fperm hm0
    c0_hsteps_nogrp_nobound
    refine call_rd_u32 hRD32 hR0 (n := 4) rfl (hlenR ▸ h4le) hfitRL
      (by rw [toBA_encodeRom]; exact encodeRom_header_nTypes r) ?_; c0_hsteps_nogrp_nobound
    refine call_rd_u32 hRD32 hR0 (n := 8) rfl (hlenR ▸ h8le) hfitRL
      (by rw [toBA_encodeRom]; exact encodeRom_header_maxDepth r) ?_; c0_hsteps_nogrp_nobound
    refine call_rd_u32 hRD32 hR0 (n := 16) rfl (hlenR ▸ h16le) hfitRL
      (by rw [toBA_encodeRom]; exact encodeRom_header_nTags r) ?_; c0_hsteps_nogrp_nobound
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
        clear hc; c0_hsteps_nogrp_nobound
        refine hFail0 ws0 m0 hws0Len (by fperm hm0) fun r' _ hd' hrt' _ _ _ _ _ => ?_
        rw [hdecR, Option.some.injEq] at hd'; subst hd'
        rw [← hrtValEq] at hrt'
        exact absurd hrt' (Nat.not_lt_of_ge hgeN')
      · have hltN' : rootTidVal.toNat < r.nodes.size := by
          have := hc; rw [← BitVec.toNat_ofNat, hnTBv] at this; exact Nat.lt_of_not_le this
        clear hc
        c0_hsplit_nobound
        · have hgtW' : 0x0FFFFFFF < wbs.length := by
            have := hc; rw [hwLen] at this; exact this
          clear hc; c0_hsteps_nogrp_nobound
          refine hFail0 ws0 m0 hws0Len (by fperm hm0) fun _ _ _ _ _ hwLe _ _ _ => ?_
          exact absurd hwLe (Nat.not_le_of_gt hgtW')
        · have hleW' : wbs.length ≤ 0x0FFFFFFF := by
            have := hc
            rw [hwLen, show (0x0FFFFFFF : BitVec 64).toNat = 0x0FFFFFFF from rfl] at this
            exact Nat.le_of_not_lt this
          clear hc
          obtain ⟨hscEq, hsh1, hsh2, hsnEq⟩ := vm_exec_scratch_arith hwLen hleW'
          have hmd32 : r.maxDepth.toNat < 2 ^ 32 := r.maxDepth.toNat_lt
          have h4n : (4 : BitVec 64).toNat = 4 := rfl
          have hscrLt64 := (scratch_arith_bounds hmd32 hleW').2.2.2.2.2
          c0_hsplit_nobound
          · have hltScr' : cfg.toNat % 2 ^ 32 < vmScratchWords r wbs.length := by
              have := hc; rw [hcfgW, hsh1, hsh2, h4n, Nat.mod_eq_of_lt hscrLt64] at this
              exact this
            clear hc; c0_hsteps_nogrp_nobound
            refine hFail0 ws0 m0 hws0Len (by fperm hm0)
              fun r' _ hd' _ _ _ _ hscr' _ => ?_
            rw [hdecR, Option.some.injEq] at hd'; subst hd'
            exact absurd hscr' (Nat.not_le_of_gt hltScr')
          · have hgeScr' : vmScratchWords r wbs.length ≤ cfg.toNat % 2 ^ 32 := by
              have := hc; rw [hcfgW, hsh1, hsh2, h4n, Nat.mod_eq_of_lt hscrLt64] at this
              exact Nat.le_of_not_lt this
            clear hc; c0_hsteps_nogrp_nobound
            refine wp_unroll_group fun Jtw hJtw => ?_
            have hAfterTw : ∀ twlim : Val i64,
                twlim.toNat = (if cfg >>> (63 : Nat) ≠ 0 then
                  cfg.toNat % 2 ^ 32 - vmScratchWords r wbs.length else 0) →
                Jtw (twlim, ()) m0 := fun twlim htwlimEq => by
              refine hJtw (twlim, ()) m0 ?_; clear hJtw; c0_hsteps_nogrp_nobound
              obtain ⟨wsTail', hcOk, ⟨hTmp4Eq, hStkEq, hKdEq, hStmpEq⟩, hs0, hs1, hs2, hs3,
                hInv0⟩ := vm_exec_carve_setup hwf hfitR hwLen hleW' hltN' htbEq hfbEq hgeScr'
                hwwLe hwsLen hws0Len htwlimEq hm0
              let c := mkExecVmConst r wbs wsTail' rom wire wireLen work twlim cfg
                rootTidVal ws.length R
              change VmConstOk c at hcOk
              have hcWireLen : c.wireLen = wireLen := rfl
              have hEmIff : (c.emitTapeVal ≠ 0) ↔ (cfg.toNat / 2 ^ 63 ≠ 0) :=
                vm_exec_emit_iff hcfgE
              have hRF : VmRetFail c Q := fun ws' m' hl hm' hcomp =>
                hFail0 ws' m' hl hm' fun r' ty hd' _ hty _ _ _ hcapT => by
                  rw [hdecR, Option.some.injEq] at hd'; subst hd'
                  rw [← hrtValEq] at hty hcapT
                  exact hcomp ty hty (fun tape hex he => hcapT tape hex (hEmIff.mp he))
              refine ⟨hs0, wp_raw_store64_idx hs1 (wp_raw_store64_idx hs2
                (wp_raw_store64_idx hs3 ?_))⟩
              c0_hsteps_nogrp_nobound
              refine wp_unroll_group fun J hJ => ?_
              suffices hLoop : ∀ w xs m, VmLoopInv c w xs m → J xs m from hLoop _ _ _ hInv0
              intro w
              refine Nat.strongRecOn w fun w ih => ?_
              rintro ⟨sp, pos, ktop, twpos, tnodes, ⟨⟩⟩ m hInv
              refine hJ (sp, pos, ktop, twpos, tnodes, ()) m ?_
              c0_hsplit_nobound
              · have hspPos : 0 < sp.toNat := hc
                clear hc hJ
                rcases hInv with ⟨wsTape, wsTmp4, wsStk, wsKdescs, wsStmp, fs, ks, emitted, fuel,
                  hh, hst, hsp, hktop, hstk, hks, hwEq, hfuel, hrun, hEmit⟩
                obtain ⟨f, rest, rfl, htopNat, hl0, hl1, hl2, hl3⟩ :=
                  vm_exec_load_frame hcOk hh hsp hstk hspPos
                have hsp' : sp.toNat = rest.length + 1 := hsp
                rw [← hStkEq] at hl0 hl1 hl2 hl3
                c0_hsteps_nogrp_nobound
                refine ⟨_, hl0, wp_raw_load64_add hl1 (wp_raw_load64_add hl2
                  (wp_raw_load64_add hl3 ?_))⟩
                refine wp_unroll_group fun J0 hJ0 => ?_
                c0_hsplit_nobound
                · obtain ⟨tid, rfl⟩ := vmFrame_eq_val_of_tag0 hc
                  clear hc
                  have htid : tid < c.r.nodes.size :=
                    (hst.2.2.2.2.2 (.val tid) List.mem_cons_self).1
                  obtain ⟨hlOpc, hopcIff⟩ := vm_exec_load_opc hcOk hh htid
                  c0_hsteps_nogrp_nobound; refine ⟨_, hlOpc, ?_⟩; c0_hsteps_nogrp_nobound
                  refine wp_unroll_group fun Jo8 hJo8 => ?_
                  c0_hsplit_nobound
                  · have hopc : (c.r.nodes[tid]'htid).opc = opOpt := (hopcIff opOpt).mp hc
                    clear hc; c0_hsplit_nobound
                    · frecipe vmRet (vm_exec_opc8_fail_oob hcOk hRF hh hfuel hrun htid hopc hc)
                    · have hlt : pos.toNat < c.wireLen.toNat := by
                        rw [hcWireLen]; exact Nat.lt_of_not_le hc
                      clear hc; c0_hsteps_nogrp_nobound
                      obtain ⟨hposLt, hlb⟩ := vm_exec_opc8_load hcOk hh hlt
                      refine ⟨_, hlb, ?_⟩; c0_hsteps_nogrp_nobound
                      refine wp_unroll_group fun Jb0 hJb0 => ?_; c0_hsplit_nobound
                      · have hb0 := hc; clear hc; c0_hsteps_nogrp_nobound
                        refine wp_unroll_group fun Je hJe => ?_; c0_hsplit_nobound
                        · c0_hsteps_nogrp_nobound
                          refine (vm_exec_opc8_none hET hcOk hRF hh hst hsp' hktop hstk hks hwEq
                            hfuel hrun hEmit htid hopc hposLt hb0 ih
                            (fun _ _ h => vm_exec_emit_k_wp ⟨h.1, fun hne => by
                              apply hJe; frecipe vmRet (h.2 hne)⟩)).1 hc
                        · frecipe vmRet (vm_exec_opc8_none_noemit hcOk hh hst hsp' hktop hstk hks
                            hwEq hfuel hrun hEmit htid hopc hposLt hb0 ih hc)
                      · have hne0 := hc; clear hc; c0_hsplit_nobound
                        · have hb1 := hc; clear hc; c0_hsteps_nogrp_nobound; rw [hStkEq]
                          refine vm_exec_opc8_some (top := (sp - 1) <<< (2 : Nat)) (J := J)
                            hRD32 hET hcOk hRF hh hst hsp' htopNat hktop hstk hks hwEq hfuel hrun
                            hEmit htid hopc hposLt hb1 ih fun innerTid h => ⟨h.1, ?_⟩
                          frecipe vmEmitOpt (h.2.1) (h.2.2)
                        · frecipe vmRet (vm_exec_opc8_bad hcOk hRF hh hfuel hrun htid hopc hposLt
                            hne0 hc)
                  · have hne8 : (c.r.nodes[tid]'htid).opc ≠ opOpt := fun h =>
                      hc ((hopcIff opOpt).mpr h)
                    clear hc; refine wp_unroll_group fun Jo9 hJo9 => ?_; c0_hsplit_nobound
                    · have hopc : (c.r.nodes[tid]'htid).opc = opListVar :=
                        (hopcIff opListVar).mp hc
                      clear hc; rw [hStkEq, hTmp4Eq]
                      refine vm_branch_opc9_list_var (top := (sp - 1) <<< (2 : Nat)) (J := J)
                        hRU hRD32 hET hcOk hRF hh hst hsp' htopNat hktop hstk hks hwEq hfuel hrun
                        hEmit htid hopc ih fun ip m1 h => ?_
                      c0_hsplit_nobound
                      · frecipe vmRet (h.1 hc)
                      · obtain ⟨cnt, hlc, hgt, hle⟩ := h.2 hc; clear hc
                        refine wp_raw_load64_idx hlc ?_; c0_hsplit_nobound
                        · frecipe vmRet (hgt hc)
                        · have hle' := hle (by
                            rw [hcWireLen, BitVec.toNat_sub]; exact Nat.le_of_not_lt hc)
                          clear hc
                          refine wp_raw_store64_idx hle'.1 ?_; c0_hsteps_nogrp_nobound
                          refine hle'.2 _ fun elemTid h2 =>
                            ⟨h2.1, wp_raw_store64_add h2.2.1 (wp_raw_store64_add h2.2.2.1 ?_)⟩
                          frecipe vmEmitOpt (h2.2.2.2.1) (h2.2.2.2.2)
                    · have hne9 : (c.r.nodes[tid]'htid).opc ≠ opListVar := fun h =>
                        hc ((hopcIff opListVar).mpr h)
                      clear hc; refine wp_unroll_group fun Jo10 hJo10 => ?_; c0_hsplit_nobound
                      · have hopc : (c.r.nodes[tid]'htid).opc = opListFixed :=
                          (hopcIff opListFixed).mp hc
                        clear hc; c0_hsteps_nogrp_nobound; rw [hStkEq]
                        refine vm_branch_opc10_list_fixed (top := (sp - 1) <<< (2 : Nat)) (J := J)
                          hRD32 hRD64 hET hcOk hRF hh hst hsp' htopNat hktop hstk hks hwEq hfuel
                          hrun hEmit htid hopc ih fun cnt h => ?_
                        c0_hsplit_nobound
                        · frecipe vmRet (h.1 hc)
                        · have hle := h.2 (by
                            rw [hcWireLen, BitVec.toNat_sub]; exact Nat.le_of_not_lt hc)
                          clear hc
                          refine wp_raw_store64_idx hle.1 ?_; c0_hsteps_nogrp_nobound
                          refine hle.2 _ fun elemTid h2 =>
                            ⟨h2.1, wp_raw_store64_add h2.2.1 (wp_raw_store64_add h2.2.2.1 ?_)⟩
                          frecipe vmEmitOpt (h2.2.2.2.1) (h2.2.2.2.2)
                      · have hne10 : (c.r.nodes[tid]'htid).opc ≠ opListFixed := fun h =>
                          hc ((hopcIff opListFixed).mpr h)
                        clear hc; refine wp_unroll_group fun Jo11 hJo11 => ?_; c0_hsplit_nobound
                        · have hopc : (c.r.nodes[tid]'htid).opc = opMap := (hopcIff opMap).mp hc
                          clear hc; rw [hStkEq, hTmp4Eq]
                          refine vm_branch_opc11_map (top := (sp - 1) <<< (2 : Nat)) (J := J)
                            hRU hRD32 hET hcOk hRF hh hst hsp' htopNat hktop hstk hks hwEq hfuel
                            hrun hEmit htid hopc ih fun ip m1 h => ?_
                          c0_hsplit_nobound
                          · frecipe vmRet (h.1 hc)
                          · obtain ⟨cnt, hlc, hgt, hle⟩ := h.2 hc; clear hc
                            refine wp_raw_load64_idx hlc ?_; c0_hsplit_nobound
                            · frecipe vmRet (hgt hc)
                            · have hle' := hle (by
                                rw [hcWireLen, BitVec.toNat_sub]; exact Nat.le_of_not_lt hc)
                              clear hc
                              refine wp_raw_store64_idx hle'.1 ?_; c0_hsteps_nogrp_nobound
                              refine hle'.2 _ fun foff h2 =>
                                ⟨h2.1, wp_raw_store64_add h2.2.1 (wp_raw_store64_add h2.2.2.1 ?_)⟩
                              frecipe vmEmitOpt (h2.2.2.2.1) (h2.2.2.2.2)
                        · have hne11 : (c.r.nodes[tid]'htid).opc ≠ opMap := fun h =>
                            hc ((hopcIff opMap).mpr h)
                          clear hc; refine wp_unroll_group fun Jo12 hJo12 => ?_; c0_hsplit_nobound
                          · have hopc : (c.r.nodes[tid]'htid).opc = opUnion :=
                              (hopcIff opUnion).mp hc
                            clear hc; rw [hStkEq, hTmp4Eq]
                            refine vm_branch_opc12_union (top := (sp - 1) <<< (2 : Nat)) (J := J)
                              hRU hRD32 hRD64 hUF hET hcOk hRF hh hst hsp' htopNat hktop hstk hks
                              hwEq hfuel hrun hEmit htid hopc ih fun ap m1 h => ?_
                            c0_hsplit_nobound
                            · frecipe vmRet (h.1 hc)
                            · obtain ⟨utag, hlc, hRd32⟩ := h.2 hc; clear hc
                              refine wp_raw_load64_idx hlc ?_; c0_hsteps_nogrp_nobound
                              refine hRd32 _ fun aoff hRd64 => ?_; c0_hsteps_nogrp_nobound
                              refine hRd64 _ fun acnt hUFc => ?_
                              refine hUFc _ fun armTid h2 => ?_; c0_hsplit_nobound
                              · frecipe vmRet (h2.1 hc)
                              · have h3 := h2.2 hc; clear hc
                                refine wp_raw_store64_add h3.1 ?_
                                frecipe vmEmitOpt (h3.2.1) (h3.2.2)
                          · have hne12 : (c.r.nodes[tid]'htid).opc ≠ opUnion := fun h =>
                              hc ((hopcIff opUnion).mpr h)
                            clear hc; refine wp_unroll_group fun Jo13 hJo13 => ?_; c0_hsplit_nobound
                            · have hopc : (c.r.nodes[tid]'htid).opc = opStruct :=
                                (hopcIff opStruct).mp hc
                              clear hc; c0_hsteps_nogrp_nobound; rw [hStkEq]
                              refine vm_branch_opc13_struct (top := (sp - 1) <<< (2 : Nat)) (J := J)
                                hRD32 hRD64 hET hcOk hRF hh hst hsp' htopNat hktop hstk hks hwEq
                                hfuel hrun hEmit htid hopc ih fun foff hRd64 => ?_
                              c0_hsteps_nogrp_nobound
                              refine hRd64 _ fun fcnt h => ?_; c0_hsteps_nogrp_nobound
                              refine wp_raw_store4_after0 h.1 h.2.1 h.2.2.1 h.2.2.2.1 ?_
                              frecipe vmEmitOpt (h.2.2.2.2.1) (h.2.2.2.2.2)
                            · have hne13 : (c.r.nodes[tid]'htid).opc ≠ opStruct := fun h =>
                                hc ((hopcIff opStruct).mpr h)
                              clear hc; rw [hTmp4Eq]
                              refine vm_branch_leaf (J := J) hEL hET hcOk hRF hh hst hsp' hktop
                                hstk hks hwEq hfuel hrun hEmit htid
                                ⟨hne8, hne9, hne10, hne11, hne12, hne13⟩ ih fun ep m1 h => ?_
                              c0_hsplit_nobound
                              · frecipe vmRet (h.1 hc)
                              · have h2 := h.2 hc; clear hc; c0_hsteps_nogrp_nobound
                                exact vm_exec_emit_load3_opt_wp h2.1 h2.2
                                  fun _ _ _ hp => by frecipe vmRet hp
                · have hne0 := hc; clear hc
                  refine wp_unroll_group fun J1 hJ1 => ?_; c0_hsplit_nobound
                  · obtain ⟨etid, rem, rfl⟩ := vmFrame_eq_list_of_tag1 hc
                    clear hc
                    have hB := vm_branch_ftag1_list (Q := Q) (top := (sp - 1) <<< (2 : Nat))
                      (J := J) hcOk hh hst hsp' hktop htopNat hstk hks hwEq hfuel hrun hEmit ih
                    rw [← hStkEq] at hB
                    refine wp_unroll_group fun Jfb hJfb => ?_; c0_hsplit_nobound
                    · frecipe vmRet (hB.1 hc)
                    · have h2 := hB.2 hc; clear hc
                      c0_hsteps_nogrp_nobound; refine ⟨h2.1, ?_⟩
                      c0_hsteps_nogrp_nobound
                      refine wp_raw_store4_after0 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 ?_
                      frecipe vmRet (h2.2.2.2.2.2)
                  · have hne1 := hc; clear hc
                    refine wp_unroll_group fun J2 hJ2 => ?_; c0_hsplit_nobound
                    · obtain ⟨stid, foff, rem, rfl⟩ := vmFrame_eq_struct_of_tag2 hc
                      clear hc
                      refine wp_unroll_group fun Jfb hJfb => ?_; c0_hsplit_nobound
                      · frecipe vmRet (vm_exec_ftag2_zero hcOk hh hst hsp' hktop hstk hks hwEq
                          hfuel hrun hEmit ih hc)
                      · have hfbNe := hc; clear hc; c0_hsteps_nogrp_nobound; rw [hStkEq]
                        refine (vm_branch_ftag2_struct (top := (sp - 1) <<< (2 : Nat)) (J := J)
                          hRD32 hcOk hh hst hsp' hktop htopNat hstk hks hwEq hfuel hrun hEmit ih
                          fun ftid h => ?_).2 hfbNe
                        c0_hsteps_nogrp_nobound; refine ⟨h.1, ?_⟩
                        c0_hsteps_nogrp_nobound; refine ⟨h.2.1, ?_⟩
                        c0_hsteps_nogrp_nobound
                        refine wp_raw_store4_after0 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 ?_
                        frecipe vmRet (h.2.2.2.2.2.2)
                    · obtain ⟨mtid, foff, rem, kbase, rfl⟩ := vmFrame_eq_map_of_ne hne0 hne1 hc
                      clear hc hne0 hne1
                      refine wp_unroll_group fun Jfb hJfb => ?_; c0_hsplit_nobound
                      · have hrem0 : rem = 0 := vm_exec_map_rem_zero hcOk hst hc
                        subst hrem0; clear hc; c0_hsteps_nogrp_nobound; rw [hStmpEq, hKdEq]
                        refine vm_branch_ftag3_map_done (J := J) hDUP hcOk hRF hh hst hsp'
                          hktop hstk hks hwEq hfuel hrun hEmit ih fun _ _ h => ?_
                        c0_hsplit_nobound
                        · frecipe vmRet (h.1 hc)
                        · frecipe vmRet (h.2 hc)
                      · have hremPos : 0 < rem :=
                          Nat.pos_of_ne_zero (fun h => by subst h; exact absurd rfl hc)
                        obtain ⟨k, rfl⟩ : ∃ k, rem = k + 1 :=
                          ⟨rem - 1, (Nat.sub_add_cancel hremPos).symm⟩
                        clear hc; c0_hsteps_nogrp_nobound; rw [hKdEq, hStkEq, hTmp4Eq]
                        refine vm_branch_ftag3_map_step (top := (sp - 1) <<< (2 : Nat)) (J := J)
                          hRD32 hEL hET hcOk hRF hh hst hsp' htopNat hktop hstk hks hwEq hfuel hrun
                          hEmit ih fun ktid hRd2 => ?_
                        c0_hsteps_nogrp_nobound
                        refine hRd2 _ fun vtid hLeaf => ?_
                        refine hLeaf _ fun kend m1 h => ?_; c0_hsplit_nobound
                        · frecipe vmRet (h.1 hc)
                        · have h2 := h.2 hc; clear hc
                          c0_hsteps_nogrp_nobound; refine ⟨h2.1, ?_⟩
                          c0_hsteps_nogrp_nobound; refine ⟨h2.2.1, ?_⟩
                          c0_hsteps_nogrp_nobound; refine ⟨h2.2.2.1, ?_⟩
                          c0_hsteps_nogrp_nobound
                          refine wp_raw_store4_after0 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2.1
                            h2.2.2.2.2.2.2.1 ?_
                          c0_hsteps_nogrp_nobound
                          exact vm_exec_emit_load3_opt_wp
                            (P := fun a b m' => J (sp + 1, kend, ktop + 1, a, b, ()) m')
                            h2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2
                            fun _ _ _ hp => by frecipe vmRet hp
              · have hsp0 : sp = 0#64 := BitVec.eq_of_toNat_eq (Nat.eq_zero_of_not_pos hc)
                clear hc
                exact vm_exec_exit_arm_wp hcOk hRF hdecR hrtValEq hltN' hEmIff rfl rfl rfl
                  hsp0 hInv hQ rfl
            clear hJtw
            have hTw := vm_exec_twlim_eq hcfgW hsnEq hgeScr'
            c0_hsplit_nobound
            · have heNe := hc; clear hc; frecipe vmRet (hAfterTw _ (hTw.1 heNe))
            · have heEq := hc; clear hc; frecipe vmRet (hAfterTw 0#64 (hTw.2 heEq))
    clear hJroot
    have hRt := vm_exec_root_eq hcfgR hnTBv hNpos
    c0_hsplit_nobound
    · have h7f := hc; clear hc; frecipe vmRet (hAfterRoot _ (hRt.1 h7f))
    · have hn7f := hc; clear hc; frecipe vmRet (hAfterRoot _ (hRt.2 hn7f))

end LeanQbe.T.Frontend.Bare.Vm
