/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
import Init.Omega

/-!
# Sort, Symbol, Pool-Bound, and Bool-ID Table WP Proofs (`Cpc.Proofs.Validate.SortSym`)

Proves `<= std3` (`set_option framecalc.check true`, `0` `maxHeartbeats` bumps) WP soundness for:
- `cpc_check_one_sort`
- `cpc_check_sort_table`
- `cpc_check_pool_lt`
- `cpc_check_one_sym`
- `cpc_check_sym_table`
- `cpc_check_bool_ids`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

private theorem idx_shl4_nat_eq (idx : BitVec 32) :
    BitVec.setWidth 64 idx <<< (4 : Nat) = BitVec.ofNat 64 (16 * idx.toNat) := by
  rw [← show BitVec.setWidth 64 idx <<< 4#64 = BitVec.setWidth 64 idx <<< (4 : Nat) from
    BitVec.shiftLeft_eq']
  exact bv32_sw64_shl4_eq idx

public theorem cpc_check_one_sort_wp (Γ : Env) :
    ∀ xs m Q X, cpcCheckOneSortSpec xs m Q X → Func.wp Γ cpc_check_one_sort_body xs m Q X := by
  rintro ⟨sortBase, idx, baseId, ⟨⟩⟩ m Q X
    ⟨base, bs, sortOff, R, hsb, hfit, hbid, hlen, hm, hQ⟩
  subst hsb
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hbidMax : baseId.toNat + idx.toNat < 4294967295 := by simpa [noneId] using hbid
  have hmSr := bytes_focus_sortRec (off := sortOff + 16 * idx.toNat)
    (by omega) (by omega) hm
  clear hm
  unfold Func.wp cpc_check_one_sort_body
  sym =>
    fstep; fstep; fstep
    ftactic =>
      simp only [idx_shl4_nat_eq, ptr_add_ofNat_assoc]
      sym =>
        fsteps
        all_goals ftactic => try exact herr0
        all_goals ftactic =>
          have hselfEq : (sortRecAt bs (sortOff + 16 * idx.toNat)).self_id = baseId + idx := by
            assumption
          have hselfNat :
              (sortRecAt bs (sortOff + 16 * idx.toNat)).self_id.toNat =
                baseId.toNat + idx.toNat := by
            rw [hselfEq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          have hb0 : (sortRecAt bs (sortOff + 16 * idx.toNat)).b = 0#32 := by assumption
          apply hQ 1#64 (Or.inr rfl)
          intro _
          refine ⟨hselfNat, hb0, ?_⟩
        · tactic => exact Or.inl ⟨by assumption, by assumption⟩
        · tactic => exact Or.inr (Or.inl ⟨by assumption, by assumption⟩)
        · tactic =>
            refine Or.inr (Or.inr (Or.inl ⟨by assumption, ?_, ?_⟩))
            · bv_omega
            · change (sortRecAt bs (sortOff + 16 * idx.toNat)).a.toNat < 268435456
              bv_omega
        · tactic => exact Or.inr (Or.inr (Or.inr (by assumption)))

public theorem cpc_check_sort_table_wp (Γ : Env)
    (hOne : Γ.Has "cpc_check_one_sort" cpcCheckOneSortSpec) :
    ∀ xs m Q X, cpcCheckSortTableSpec xs m Q X →
      Func.wp Γ cpc_check_sort_table_body xs m Q X := by
  rintro ⟨sortBase, count, baseId, ⟨⟩⟩ m Q X
    ⟨base, bs, sortOff, R, hsb, hfit, hbid, hlen, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hbidMax : baseId.toNat + count.toNat < 4294967295 := by simpa [noneId] using hbid
  unfold Func.wp cpc_check_sort_table_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i32])
        (fun (i, ()) =>
          i.toNat ≤ count.toNat ∧
          RawSortTableOk bs sortOff i.toNat baseId.toNat)
        (fun (i, ()) => count.toNat - i.toNat)
        (fun _j0 _hJ => ?_) (fun _jL (i, ()) hinv _ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      · rcases hinv with ⟨hi_le, hok⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i.toNat < count.toNat := by bv_omega
              apply wp_call_of_spec
              dsimp only [vals, Arg.val]
              apply hOne
              refine ⟨base, bs, sortOff, R, hsb, hfit, by simpa [noneId] using by omega,
                by omega, hm, fun r hr01 hr1 => ?_⟩
              sym =>
                fsteps
                · tactic => exact herr0
                · tactic =>
                    have hs1 : (i + (1 : Val i32)).toNat = i.toNat + 1 := by
                      change (i + 1#32).toNat = i.toNat + 1
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    rw [hs1]; omega
                · tactic =>
                    have hrEq1 : r = 1#64 := by bv_omega
                    have hOneOk := hr1 hrEq1
                    have hs1 : (i + (1 : Val i32)).toNat = i.toNat + 1 := by
                      change (i + 1#32).toNat = i.toNat + 1
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    rw [hs1]
                    refine ⟨by omega, fun k hk => ?_⟩
                    by_cases hki : k = i.toNat
                    · subst hki; exact hOneOk
                    · exact hok k (by omega)
          · tactic =>
              have hi_eq : i.toNat = count.toNat := by bv_omega
              exact hQ 1#64 (Or.inr rfl) (fun _ => hi_eq ▸ hok)

public theorem cpc_check_pool_lt_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcCheckPoolLtSpec xs m Q X → Func.wp Γ cpc_check_pool_lt_body xs m Q X := by
  rintro ⟨poolBase, off, count, bound, ⟨⟩⟩ m Q X
    ⟨base, bs, poolWordOff, R, hpb, hfit, hcnt, hlen, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hcntMax : count.toNat ≤ 4294967295 := by simpa [noneId] using hcnt
  unfold Func.wp cpc_check_pool_lt_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i32])
        (fun (j, ()) =>
          j.toNat ≤ count.toNat ∧
          RawPoolLt bs (poolWordOff + off.toNat) j.toNat bound.toNat)
        (fun (j, ()) => count.toNat - j.toNat)
        (fun _j0 _hJ => ?_) (fun _jL (j, ()) hinv _ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      · rcases hinv with ⟨hj_le, hok⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j.toNat < count.toNat := by bv_omega
              have hidxEq :
                  (BitVec.setWidth 64 off + BitVec.setWidth 64 j).toNat =
                    off.toNat + j.toNat := by
                have := off.isLt; have := j.isLt
                rw [BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
                  Nat.mod_eq_of_lt (by omega)]
              apply wp_call_of_spec
              dsimp only [vals, Arg.val]
              apply hRd32
              refine ⟨base, bs, poolWordOff, R, hpb, hfit, ?_, hm, ?_⟩
              · rw [hidxEq]; omega
              · rw [hidxEq, ← Nat.add_assoc]
                sym =>
                  fsteps
                  · tactic => exact herr0
                  · tactic =>
                      have hs1 : (j + (1 : Val i32)).toNat = j.toNat + 1 := by
                        change (j + 1#32).toNat = j.toNat + 1
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      rw [hs1]; omega
                  · tactic =>
                      have hs1 : (j + (1 : Val i32)).toNat = j.toNat + 1 := by
                        change (j + 1#32).toNat = j.toNat + 1
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have hwLtB :
                          (BitVec.ofNat 32
                            (u32AtBytes bs (poolWordOff + off.toNat + j.toNat))).toNat <
                            bound.toNat := by bv_omega
                      have hlt32 := u32AtBytes_lt bs (poolWordOff + off.toNat + j.toNat)
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32] at hwLtB
                      rw [hs1]
                      refine ⟨by omega, fun k hk => ?_⟩
                      by_cases hkj : k = j.toNat
                      · subst hkj; exact hwLtB
                      · exact hok k (by omega)
          · tactic =>
              have hj_eq : j.toNat = count.toNat := by bv_omega
              exact hQ 1#64 (Or.inr rfl) (fun _ => hj_eq ▸ hok)

public theorem cpc_check_one_sym_wp (Γ : Env)
    (hPool : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec) :
    ∀ xs m Q X, cpcCheckOneSymSpec xs m Q X → Func.wp Γ cpc_check_one_sym_body xs m Q X := by
  rintro ⟨symBase, idx, baseId, sortBound, poolBase, nPool, ⟨⟩⟩ m Q X
    ⟨base, bs, symOff, poolWordOff, R, hsb, hpb, hfit, hbid, hlenSym, hlenPool, hm, hQ⟩
  subst hsb
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hbidMax : baseId.toNat + idx.toNat < 4294967295 := by simpa [noneId] using hbid
  have hmYr := bytes_focus_symRec (off := symOff + 16 * idx.toNat)
    (by omega) (by omega) hm
  have hhm : CtxBox ((bytes base bs ⋆ R) m) := hm
  clear hm
  unfold Func.wp cpc_check_one_sym_body
  sym =>
    fstep; fstep; fstep
    ftactic =>
      simp only [idx_shl4_nat_eq, ptr_add_ofNat_assoc]
      sym =>
        fsteps_nogrp
        all_goals ftactic => try exact herr0
        ftactic =>
          have hselfEq : (symRecAt bs (symOff + 16 * idx.toNat)).self_id = baseId + idx := by
            assumption
          have hselfNat :
              (symRecAt bs (symOff + 16 * idx.toNat)).self_id.toNat =
                baseId.toNat + idx.toNat := by
            rw [hselfEq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          have hkind0 :
              (symRecAt bs (symOff + 16 * idx.toNat)).kind_arity &&& 0xFF#32 = 0#32 := by
            assumption
          have hretLt :
              (symRecAt bs (symOff + 16 * idx.toNat)).ret_sort.toNat < sortBound.toNat := by
            bv_omega
          have harLt :
              ((symRecAt bs (symOff + 16 * idx.toNat)).kind_arity >>> 8).toNat < noneId.toNat := by
            have h1 := (symRecAt bs (symOff + 16 * idx.toNat)).kind_arity.isLt
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
            have : noneId.toNat = 4294967295 := rfl
            have : 2 ^ 8 = 256 := rfl
            omega
          have hpoolSum :
              (symRecAt bs (symOff + 16 * idx.toNat)).arg_pool_off.toNat +
                ((symRecAt bs (symOff + 16 * idx.toNat)).kind_arity >>> 8).toNat ≤ nPool.toNat := by
            have hno : ¬ nPool.toNat % 2 ^ 64 <
                ((symRecAt bs (symOff + 16 * idx.toNat)).arg_pool_off.toNat +
                  ((symRecAt bs (symOff + 16 * idx.toNat)).kind_arity >>> 8).toNat) % 2 ^ 64 := by
              assumption
            have h1 := (symRecAt bs (symOff + 16 * idx.toNat)).arg_pool_off.isLt
            have h2 := ((symRecAt bs (symOff + 16 * idx.toNat)).kind_arity >>> 8).isLt
            have h3 := nPool.isLt
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hno
            exact Nat.not_lt.mp hno
          apply wp_call_of_spec
          dsimp only [vals, Arg.val]
          apply hPool
          refine ⟨base, bs, poolWordOff, R, hpb, hfit, Nat.le_of_lt harLt, by omega, hhm.elim,
            fun r hr01 hr1 => ?_⟩
          sym =>
            fsteps
            tactic =>
              exact hQ r hr01 fun h1 => ⟨hselfNat, hkind0, hretLt, hpoolSum, hr1 h1⟩

public theorem cpc_check_sym_table_wp (Γ : Env)
    (hOne : Γ.Has "cpc_check_one_sym" cpcCheckOneSymSpec) :
    ∀ xs m Q X, cpcCheckSymTableSpec xs m Q X →
      Func.wp Γ cpc_check_sym_table_body xs m Q X := by
  rintro ⟨symBase, count, baseId, sortBound, poolBase, nPool, ⟨⟩⟩ m Q X
    ⟨base, bs, symOff, poolWordOff, R, hsb, hpb, hfit, hbid, hlenSym, hlenPool, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hbidMax : baseId.toNat + count.toNat < 4294967295 := by simpa [noneId] using hbid
  unfold Func.wp cpc_check_sym_table_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i32])
        (fun (i, ()) =>
          i.toNat ≤ count.toNat ∧
          RawSymTableOk bs symOff i.toNat baseId.toNat sortBound.toNat poolWordOff nPool.toNat)
        (fun (i, ()) => count.toNat - i.toNat)
        (fun _j0 _hJ => ?_) (fun _jL (i, ()) hinv _ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      · rcases hinv with ⟨hi_le, hok⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i.toNat < count.toNat := by bv_omega
              apply wp_call_of_spec
              dsimp only [vals, Arg.val]
              apply hOne
              refine ⟨base, bs, symOff, poolWordOff, R, hsb, hpb, hfit,
                by simpa [noneId] using by omega, by omega, hlenPool, hm,
                fun r hr01 hr1 => ?_⟩
              sym =>
                fsteps
                · tactic => exact herr0
                · tactic =>
                    have hs1 : (i + (1 : Val i32)).toNat = i.toNat + 1 := by
                      change (i + 1#32).toNat = i.toNat + 1
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    rw [hs1]; omega
                · tactic =>
                    have hrEq1 : r = 1#64 := by bv_omega
                    have hOneOk := hr1 hrEq1
                    have hs1 : (i + (1 : Val i32)).toNat = i.toNat + 1 := by
                      change (i + 1#32).toNat = i.toNat + 1
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    rw [hs1]
                    refine ⟨by omega, fun k hk => ?_⟩
                    by_cases hki : k = i.toNat
                    · subst hki; exact hOneOk
                    · exact hok k (by omega)
          · tactic =>
              have hi_eq : i.toNat = count.toNat := by bv_omega
              exact hQ 1#64 (Or.inr rfl) (fun _ => hi_eq ▸ hok)

public theorem cpc_check_bool_ids_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) :
    ∀ xs m Q X, cpcCheckBoolIdsSpec xs m Q X →
      Func.wp Γ cpc_check_bool_ids_body xs m Q X := by
  rintro ⟨in0Ptr, idsBase, count, nNodes, ⟨⟩⟩ m Q X
    ⟨in0, idsWordOff, R, hdag, hNodeSorts, hnn, hidsBase, hcnt, hlen, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hcntMax : count.toNat < 4294967295 := by simpa [noneId] using hcnt
  have hfit : in0Ptr.toNat + in0.length < 2 ^ 64 := hdag.2.1
  unfold Func.wp cpc_check_bool_ids_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i32])
        (fun (k, ()) =>
          k.toNat ≤ count.toNat ∧
          RawBoolIdsOk in0 idsWordOff k.toNat nNodes.toNat)
        (fun (k, ()) => count.toNat - k.toNat)
        (fun _j0 _hJ => ?_) (fun _jL (k, ()) hinv _ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      · rcases hinv with ⟨hk_le, hok⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hk_lt : k.toNat < count.toNat := by bv_omega
              apply wp_call_of_spec
              dsimp only [vals, Arg.val]
              apply hRd32
              refine ⟨in0Ptr, in0, idsWordOff, R, hidsBase, hfit, ?_, hm, ?_⟩
              · rw [bv32_setWidth64_toNat]; omega
              · rw [bv32_setWidth64_toNat]
                let tid := u32AtBytes in0 (idsWordOff + k.toNat)
                have htidMod : (BitVec.ofNat 32 tid).toNat = tid := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt in0 _)]
                sym =>
                  fsteps_nogrp
                  · tactic => exact herr0
                  · ftactic =>
                      have htidLt : tid < nNodes.toNat := by
                        have : (BitVec.ofNat 32 tid).toNat < nNodes.toNat := by bv_omega
                        rwa [htidMod] at this
                      have htidPh : tid < (probHdrAt in0).toWire.nNodes.toNat := by
                        rwa [← hnn]
                      apply wp_call_of_spec
                      dsimp only [vals, Arg.val]
                      apply hSpack
                      refine ⟨false, in0, [], R, hdag, ?_, ?_, ?_, ?_⟩
                      · rw [htidMod]; simpa [rawNodeBound] using htidPh
                      · rw [htidMod]; simpa [rawSortBound] using hNodeSorts tid htidPh
                      · simpa [cpcBufs] using hm
                      · rw [htidMod]
                        sym =>
                          fsteps
                          · tactic => exact herr0
                          · tactic =>
                              have hs1 : (k + (1 : Val i32)).toNat = k.toNat + 1 := by
                                change (k + 1#32).toNat = k.toNat + 1
                                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (by omega)]
                              rw [hs1]; omega
                          · tactic =>
                              have hsp0 : rawNodeSpack in0 [] tid = 0#64 := by assumption
                              have hs1 : (k + (1 : Val i32)).toNat = k.toNat + 1 := by
                                change (k + 1#32).toNat = k.toNat + 1
                                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (by omega)]
                              rw [hs1]
                              refine ⟨by omega, fun j hj => ?_⟩
                              by_cases hjk : j = k.toNat
                              · subst hjk; exact ⟨htidLt, hsp0⟩
                              · exact hok j (by omega)
          · tactic =>
              have hk_eq : k.toNat = count.toNat := by bv_omega
              exact hQ 1#64 (Or.inr rfl) (fun _ => hk_eq ▸ hok)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
