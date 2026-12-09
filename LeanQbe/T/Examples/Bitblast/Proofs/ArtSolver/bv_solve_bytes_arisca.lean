/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_solve_bytes_arisca
public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_check_miter_root
public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_eval_miter_with_retry
public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_fill_miter_olit
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_validate
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Arisca.Spec.Module.arisca_full_solve_and_check_aig
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Arisca.Proofs.Module.Basic
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `bv_solve_bytes_arisca` (`Proofs.ArtSolver.bv_solve_bytes_arisca`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_solve_bytes_arisca` against
`bvSolveBytesAriscaSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Wasm
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Module
open LeanQbe.T.Examples.Arisca.Proofs.Module

open scoped LeanQbe.T.C0Grind

/-! ## 1. Local Memory / `WasmMemInv` Framing & Bridge Helpers -/

@[local framecalc] private theorem arAigDescMem_fc_eq
    (p aigPtr olitPtr : BitVec 64) (M I A O : BitVec 32) :
    arAigDescMem p aigPtr olitPtr M I A O =
      (cell64 p aigPtr ⋆ cell64 (p + 8#64) olitPtr ⋆
       cell (t := i32) (p + 16#64) M ⋆ cell (t := i32) (p + 20#64) I ⋆
       cell (t := i32) (p + 24#64) A ⋆ cell (t := i32) (p + 28#64) O) := rfl

private def wasmHostFrame (vmCtx memBase memLen memCap : BitVec 64) : Mem 64 → Prop :=
  cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆ cell64 (vmCtx + 16#64) memCap ⋆
    region memBase memCap.toNat

private theorem wasmMemInv_split_host {vmCtx memBase memLen memCap : BitVec 64}
    {Rhost : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmMemInv true vmCtx memBase memLen memCap Rhost mem) :
    memLen.toNat ≤ memCap.toNat ∧ (Rhost ⋆ wasmHostFrame vmCtx memBase memLen memCap) mem := by
  unfold WasmMemInv at hm; simp only [↓reduceIte] at hm
  exact ⟨hm.1, by unfold wasmHostFrame; exact sep_ac hm.2⟩

private theorem wasmMemInv_pack_host {vmCtx memBase memLen memCap : BitVec 64}
    {Rhost : Mem 64 → Prop} {mem : Mem 64} (hle : memLen.toNat ≤ memCap.toNat)
    (hm : (Rhost ⋆ wasmHostFrame vmCtx memBase memLen memCap) mem) :
    WasmMemInv true vmCtx memBase memLen memCap Rhost mem :=
  ⟨hle, by unfold wasmHostFrame at hm; exact sep_ac hm⟩

private theorem ba_split_pad {P R : Mem 64 → Prop} {workPtr : BitVec 64}
    {workCapNat padNat : Nat} {m : Mem 64} (hpad : padNat ≤ workCapNat)
    (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hm : (P ⋆ region workPtr workCapNat ⋆ R) m) :
    (P ⋆ (region (workPtr + BitVec.ofNat 64 padNat) (workCapNat - padNat) ⋆
      region workPtr padNat) ⋆ R) m := by
  framecalc

private theorem ba_restore_pad {P R : Mem 64 → Prop} {workPtr : BitVec 64}
    {workCapNat padNat : Nat} {m : Mem 64} (hpad : padNat ≤ workCapNat)
    (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hm : (P ⋆ (region (workPtr + BitVec.ofNat 64 padNat) (workCapNat - padNat) ⋆
      region workPtr padNat) ⋆ R) m) :
    (P ⋆ region workPtr workCapNat ⋆ R) m := by
  framecalc

private theorem ba_collapse_maxbb_reject {P R : Mem 64 → Prop}
    {workPtr workBase maxBb : BitVec 64} {avail padNat workCapNat : Nat} {m : Mem 64}
    (hwb : workBase = workPtr + BitVec.ofNat 64 padNat)
    (hmax_le : maxBb.toNat ≤ avail) (hpad : padNat ≤ workCapNat)
    (hav : avail = workCapNat - padNat) (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hm : (P ⋆ region workBase maxBb.toNat ⋆
      region (workBase + maxBb) (avail - maxBb.toNat) ⋆ region workPtr padNat ⋆ R) m) :
    (P ⋆ region workPtr workCapNat ⋆ R) m := by
  rw [show workBase + maxBb = workBase + BitVec.ofNat 64 maxBb.toNat by simp] at hm
  have hm1 : ((region workBase maxBb.toNat ⋆
      region (workBase + BitVec.ofNat 64 maxBb.toNat) (avail - maxBb.toNat)) ⋆
      region workPtr padNat ⋆ P ⋆ R) m := sep_ac hm
  rw [region_merge_eq (n := avail) (by c0_grind) (by c0_grind)] at hm1
  have hm2 : ((region workPtr padNat ⋆ region (workPtr + BitVec.ofNat 64 padNat) avail) ⋆
      P ⋆ R) m := by rw [hwb] at hm1; exact sep_ac hm1
  rw [region_merge_eq (n := workCapNat) (by c0_grind) hcap_64] at hm2
  exact sep_ac hm2

private theorem mod_sub_cancel {M a b : Nat} (hle : b ≤ a) (ha : a < M) :
    (M - b + a) % M = a - b := by
  rw [show M - b + a = M + (a - b) by c0_grind, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by c0_grind)]

private theorem u64max_sub_bv (p : BitVec 64) :
    (18446744073709551615 : BitVec 64) - p = BitVec.ofNat 64 (2 ^ 64 - 1 - p.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hp := p.isLt
  have hmax : (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
  have hle : p ≤ (18446744073709551615 : BitVec 64) := by
    rw [BitVec.le_def, hmax]; generalize (2 ^ 64 : Nat) = M at *; c0_grind
  have hlt : 2 ^ 64 - 1 - p.toNat < 2 ^ 64 := by generalize (2 ^ 64 : Nat) = M at *; c0_grind
  rw [BitVec.toNat_sub_of_le hle, hmax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem ba_nodeWord_eq' (nv nc idx : BitVec 32) :
    (((8 : BitVec 64) + (nv.setWidth 64 <<< (OfNat.ofNat 1 : Nat)) + nc.setWidth 64) +
      idx.setWidth 64 * (5 : BitVec 64)).toNat = nodesOff nv.toNat nc.toNat + 5 * idx.toNat := by
  unfold nodesOff
  have hnv := nv.isLt; have hnc := nc.isLt; have hi := idx.isLt
  have hsh : (nv.setWidth 64 <<< (OfNat.ofNat 1 : Nat)).toNat = 2 * nv.toNat := by
    rw [BitVec.toNat_shiftLeft, Proofs.Lib.bv32_setWidth64_toNat, Nat.shiftLeft_eq]
    change (nv.toNat * 2 ^ 1) % 2 ^ 64 = 2 * nv.toNat
    rw [Nat.pow_one, Nat.mod_eq_of_lt (by c0_grind)]; c0_grind
  have hm : (idx.setWidth 64 * (5 : BitVec 64)).toNat = 5 * idx.toNat := by
    rw [BitVec.toNat_mul, Proofs.Lib.bv32_setWidth64_toNat,
      show (5 : BitVec 64).toNat = 5 from rfl, Nat.mod_eq_of_lt (by c0_grind)]; c0_grind
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    show (8 : BitVec 64).toNat = 8 from rfl, hsh, Proofs.Lib.bv32_setWidth64_toNat, hm,
    Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind)]

private theorem ba_aigArraysRep_build {g : Bitblast.Ref.Aig} {aigAll : List (BitVec 64)}
    {olitBuf litsPool : List (BitVec 32)} {aigLen ew lhsOff rhsOff : Nat}
    {lsA lsB : List UInt32}
    (hlen : aigLen = g.A + 1 + g.nodes.size) (hcap : aigLen ≤ aigAll.length)
    (hwm : AigWordsMatch g aigAll)
    (hol_len : olitBuf.length = 2 * ew)
    (hlsA : lsA = litsSlice litsPool lhsOff ew) (hlsB : lsB = litsSlice litsPool rhsOff ew)
    (hlhs_bound : lhsOff + ew ≤ litsPool.length) (hrhs_bound : rhsOff + ew ≤ litsPool.length)
    (hmatch : ∀ j < ew,
      olitBuf.getD j 0#32 = litsPool.getD (lhsOff + j) 0#32 ∧
      olitBuf.getD (ew + j) 0#32 = litsPool.getD (rhsOff + j) 0#32) :
    AigArraysRep (ariscaAigOfBitblast g (lsA ++ lsB)) (aigAll.take aigLen) olitBuf := by
  have hlenA : lsA.length = ew := by
    rw [hlsA]; simp [litsSlice, List.length_take, List.length_drop]; c0_grind
  have hlenB : lsB.length = ew := by
    rw [hlsB]; simp [litsSlice, List.length_take, List.length_drop]; c0_grind
  refine ariscaAigOfBitblast_arraysRep g (lsA ++ lsB) (aigAll.take aigLen) olitBuf
    (by rw [List.length_take_of_le hcap, hlen]) (by simp [hol_len, hlenA, hlenB]; c0_grind) ?_ ?_
  · intro j hj
    have hg := hwm.gate_eq j hj
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_take_of_le hcap]; c0_grind),
      Option.getD_some, List.getElem_take, hg]
    unfold packAigGate
    have hof : ∀ x : UInt32, x.toBitVec.setWidth 64 = BitVec.ofNat 64 x.toNat := fun x =>
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl)
    rw [hof, hof]
  · intro j hj
    by_cases hlt : j < ew
    · rw [(hmatch j hlt).1, List.getElem_append_left (by c0_grind : j < lsA.length)]
      have helem : lsA[j]'(by c0_grind) = UInt32.ofBitVec (litsPool.getD (lhsOff + j) 0#32) := by
        subst hlsA
        simp only [litsSlice, List.getElem_map, List.getElem_take, List.getElem_drop,
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by c0_grind : lhsOff + j < litsPool.length), Option.getD_some]
      rw [helem]; rfl
    · have hk : j - ew < ew := by rw [List.length_append, hlenA, hlenB] at hj; c0_grind
      have hm := (hmatch (j - ew) hk).2
      rw [show ew + (j - ew) = j by c0_grind] at hm
      rw [hm, List.getElem_append_right (by c0_grind : lsA.length ≤ j)]
      have helem : lsB[j - lsA.length]'(by c0_grind) =
          UInt32.ofBitVec (litsPool.getD (rhsOff + (j - ew)) 0#32) := by
        subst hlsB
        simp only [hlenA, litsSlice, List.getElem_map, List.getElem_take, List.getElem_drop,
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by c0_grind : rhsOff + (j - ew) < litsPool.length),
          Option.getD_some]
      rw [helem]; rfl

private def baArTail (cfg : BVWorkspaceCfg) (hdr' : BVHdrState)
    (ab so' : List (BitVec 32)) (aw' : List (BitVec 64)) (ht' : List (BitVec 32))
    (workPtr workBase usedBb : BitVec 64) (padNat : Nat) (progPtr : BitVec 64)
    (progBytes : List UInt8) : Mem 64 → Prop :=
  array64 (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat))
    (aw'.drop hdr'.aig_len.toNat) ⋆
  region (workBase + usedBb) (((usedBb + 7#64) &&& ~~~7#64).toNat - usedBb.toNat) ⋆
  array (t := i32) (cfg.work_base + 128) ab ⋆
  region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
    (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
  array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so' ⋆
  region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
    (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
  array (t := i32) cfg.ht_ptr ht' ⋆
  region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap)) (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆
  region workPtr padNat ⋆ bytes progPtr progBytes

private abbrev baRtail (cfg : BVWorkspaceCfg) (hdr' : BVHdrState)
    (ab so' : List (BitVec 32)) (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32))
    (workPtr workBase usedBb : BitVec 64) (padNat : Nat) (progPtr : BitVec 64)
    (progBytes : List UInt8) : Mem 64 → Prop :=
  baArTail cfg hdr' ab so' aw' ht' workPtr workBase usedBb padNat progPtr progBytes ⋆
  bvHdrMem cfg.work_base hdr' ⋆
  array (t := i32) cfg.lits_ptr lp'

private theorem ba_split_arisca_tail
    {workBase usedBb maxBb descPtr olitPtr arWork : BitVec 64}
    {avail arAvail ew : Nat} {m : Mem 64}
    (hused_le : usedBb.toNat ≤ maxBb.toNat) (hmax_le : maxBb.toNat ≤ avail)
    (hbb_aligned : usedBb.toNat ≤ ((usedBb + 7#64) &&& ~~~7#64).toNat)
    (halign_le : ((usedBb + 7#64) &&& ~~~7#64).toNat + (32 + 8 * ew) ≤ avail)
    (hdesc_eq : descPtr = workBase + BitVec.ofNat 64 ((usedBb + 7#64) &&& ~~~7#64).toNat)
    (holit_eq : olitPtr = descPtr + 32#64)
    (har_eq : arWork = descPtr + BitVec.ofNat 64 (32 + 8 * ew))
    (har_avail : arAvail = avail - ((usedBb + 7#64) &&& ~~~7#64).toNat - (32 + 8 * ew))
    (hwb_fit : workBase.toNat + avail < 2 ^ 64)
    (hm : (region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
      region (workBase + maxBb) (avail - maxBb.toNat)) m) :
    (region descPtr 32 ⋆ region olitPtr (8 * ew) ⋆ region arWork arAvail ⋆
      region (workBase + usedBb) (((usedBb + 7#64) &&& ~~~7#64).toNat - usedBb.toNat)) m := by
  have hubv : workBase + usedBb = workBase + BitVec.ofNat 64 usedBb.toNat := by simp
  have hmax_eq : workBase + maxBb =
      (workBase + usedBb) + BitVec.ofNat 64 (maxBb.toNat - usedBb.toNat) := by
    rw [hubv, ptr_add_ofNat, show usedBb.toNat + (maxBb.toNat - usedBb.toNat) = maxBb.toNat by
      c0_grind]; simp
  rw [hmax_eq, region_merge_eq (n := avail - usedBb.toNat) (by c0_grind) (by c0_grind)] at hm
  have hdesc_add : descPtr =
      (workBase + usedBb) + BitVec.ofNat 64 (((usedBb + 7#64) &&& ~~~7#64).toNat - usedBb.toNat) :=
    by rw [hubv, ptr_add_ofNat,
      show usedBb.toNat + (((usedBb + 7#64) &&& ~~~7#64).toNat - usedBb.toNat) =
        ((usedBb + 7#64) &&& ~~~7#64).toNat by c0_grind, hdesc_eq]
  rw [← region_merge_eq (n1 := ((usedBb + 7#64) &&& ~~~7#64).toNat - usedBb.toNat)
      (n2 := avail - ((usedBb + 7#64) &&& ~~~7#64).toNat) (by c0_grind) (by c0_grind),
    ← hdesc_add] at hm
  have har_add : arWork = olitPtr + BitVec.ofNat 64 (8 * ew) := by
    rw [har_eq, holit_eq, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ptr_add_ofNat]
  have hsub : region descPtr (avail - ((usedBb + 7#64) &&& ~~~7#64).toNat) =
      (region descPtr 32 ⋆ (region olitPtr (8 * ew) ⋆ region arWork arAvail)) := by
    rw [har_add, holit_eq, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
      region_merge_eq (n := 8 * ew + arAvail) rfl (by c0_grind),
      region_merge_eq (n := avail - ((usedBb + 7#64) &&& ~~~7#64).toNat) (by c0_grind) (by
        c0_grind)]
  rw [hsub] at hm
  exact sep_ac hm

private theorem ba_blast_to_arisca_mem {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {workPtr workBase usedBb maxBb descPtr olitPtr arWork : BitVec 64}
    {avail padNat arAvail ew : Nat}
    {progPtr : BitVec 64} {progBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hused_le : usedBb.toNat ≤ maxBb.toNat) (hmax_le : maxBb.toNat ≤ avail)
    (hbb_aligned : usedBb.toNat ≤ ((usedBb + 7#64) &&& ~~~7#64).toNat)
    (halign_le : ((usedBb + 7#64) &&& ~~~7#64).toNat + (32 + 8 * ew) ≤ avail)
    (hdesc_eq : descPtr = workBase + BitVec.ofNat 64 ((usedBb + 7#64) &&& ~~~7#64).toNat)
    (holit_eq : olitPtr = descPtr + 32#64)
    (har_eq : arWork = descPtr + BitVec.ofNat 64 (32 + 8 * ew))
    (har_avail : arAvail = avail - ((usedBb + 7#64) &&& ~~~7#64).toNat - (32 + 8 * ew))
    (haig_le : hdr.aig_len.toNat ≤ aw.length) (hew : ew ≤ 128)
    (hwb_fit : workBase.toNat + avail < 2 ^ 64)
    (hm : (bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
      region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
      region (workBase + maxBb) (avail - maxBb.toNat) ⋆
      region workPtr padNat ⋆ R) m) :
    ∃ (olit0 : List (BitVec 32)) (aigPtr0 olitPtr0 : BitVec 64) (M0 I0 A0 O0 : BitVec 32),
      olit0.length = 2 * ew ∧
      (array (t := i32) olitPtr olit0 ⋆ array (t := i32) cfg.lits_ptr lp ⋆
        arAigDescMem descPtr aigPtr0 olitPtr0 M0 I0 A0 O0 ⋆
        bvHdrMem cfg.work_base hdr ⋆
        array64 cfg.aig_ptr (aw.take hdr.aig_len.toNat) ⋆
        region arWork arAvail ⋆
        baArTail cfg hdr ab so aw ht workPtr workBase usedBb padNat progPtr progBytes ⋆ R) m := by
  let bbAligned := ((usedBb + 7#64) &&& ~~~7#64).toNat
  have hm0 : ((region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
      region (workBase + maxBb) (avail - maxBb.toNat)) ⋆
      (bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
        region workPtr padNat ⋆ R)) m := sep_ac hm
  have hm0' : ((region descPtr 32 ⋆ region olitPtr (8 * ew) ⋆ region arWork arAvail ⋆
      region (workBase + usedBb) (bbAligned - usedBb.toNat)) ⋆
      (bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
        region workPtr padNat ⋆ R)) m :=
    sep_mono (fun _ => ba_split_arisca_tail hused_le hmax_le hbb_aligned halign_le
      hdesc_eq holit_eq har_eq har_avail hwb_fit) hm0
  have hm3 : (region descPtr 32 ⋆
      (region olitPtr (8 * ew) ⋆ region arWork arAvail ⋆
        region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
        region workPtr padNat ⋆ R)) m := sep_ac hm0'
  obtain ⟨m_d, m_rest1, hu1, hd1, hd_reg, hrest1⟩ := sep_iff.mp hm3
  obtain ⟨aigPtr0, olitPtr0, M0, I0, A0, O0, hdesc_mem⟩ := region32_to_arAigDescMem hd_reg
  have hm4 : (region olitPtr (8 * ew) ⋆
      (arAigDescMem descPtr aigPtr0 olitPtr0 M0 I0 A0 O0 ⋆
        region arWork arAvail ⋆
        region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
        region workPtr padNat ⋆ R)) m :=
    sep_ac (sep_iff.mpr ⟨m_d, m_rest1, hu1, hd1, hdesc_mem, hrest1⟩)
  obtain ⟨m_o, m_rest2, hu2, hd2, ho_reg, hrest2⟩ := sep_iff.mp hm4
  obtain ⟨olit0, holit0_len, holit0_mem⟩ := region_to_array32_2ew hew ho_reg
  have hm5 := sep_iff.mpr ⟨m_o, m_rest2, hu2, hd2, holit0_mem, hrest2⟩
  refine ⟨olit0, aigPtr0, olitPtr0, M0, I0, A0, O0, holit0_len, ?_⟩
  unfold bvBlastMem at hm5
  rw [array64_split_take_drop haig_le] at hm5
  dsimp only [bbAligned] at hm5
  unfold baArTail
  exact sep_ac hm5

private theorem ba_merge_work_regions
    {workPtr workBase usedBb descPtr olitPtr arWork : BitVec 64}
    {avail padNat workCapNat arAvail ew : Nat} {m : Mem 64}
    (hwb_eq : workBase = workPtr + BitVec.ofNat 64 padNat)
    (_hused_le : usedBb.toNat ≤ avail)
    (hbb_aligned : usedBb.toNat ≤ ((usedBb + 7#64) &&& ~~~7#64).toNat)
    (halign_le : ((usedBb + 7#64) &&& ~~~7#64).toNat + (32 + 8 * ew) ≤ avail)
    (hdesc_eq : descPtr = workBase + BitVec.ofNat 64 ((usedBb + 7#64) &&& ~~~7#64).toNat)
    (holit_eq : olitPtr = descPtr + 32#64)
    (har_eq : arWork = descPtr + BitVec.ofNat 64 (32 + 8 * ew))
    (har_avail : arAvail = avail - ((usedBb + 7#64) &&& ~~~7#64).toNat - (32 + 8 * ew))
    (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hav_eq : avail = workCapNat - padNat) (hpad : padNat ≤ workCapNat)
    (_hwb_fit : workBase.toNat + avail < 2 ^ 64)
    (hm : ((region descPtr 32 ⋆ region olitPtr (8 * ew) ⋆ region arWork arAvail) ⋆
      (region workBase usedBb.toNat ⋆
        region (workBase + usedBb) (((usedBb + 7#64) &&& ~~~7#64).toNat - usedBb.toNat) ⋆
        region workPtr padNat)) m) :
    region workPtr workCapNat m := by
  let bbAligned := ((usedBb + 7#64) &&& ~~~7#64).toNat
  have h1 : ∀ m1, (region descPtr 32 ⋆ region olitPtr (8 * ew) ⋆ region arWork arAvail) m1 →
      region descPtr (avail - bbAligned) m1 := fun m1 hm1 => by
    have ha : ((region descPtr 32 ⋆ region (descPtr + BitVec.ofNat 64 32) (8 * ew)) ⋆
        region arWork arAvail) m1 := by
      rw [holit_eq] at hm1; exact sep_ac hm1
    rw [region_merge_eq (n := 32 + 8 * ew) rfl (by c0_grind), har_eq,
      region_merge_eq (n := avail - bbAligned) (by dsimp only [bbAligned]; c0_grind)
        (by dsimp only [bbAligned]; c0_grind)] at ha
    exact ha
  have hm2 := sep_mono h1 hm
  dsimp only [bbAligned] at hm2
  rw [show workBase + usedBb = workBase + BitVec.ofNat 64 usedBb.toNat by simp] at hm2
  have hm3 : ((region workBase usedBb.toNat ⋆
      region (workBase + BitVec.ofNat 64 usedBb.toNat)
        (((usedBb + 7#64) &&& ~~~7#64).toNat - usedBb.toNat)) ⋆
      region descPtr (avail - ((usedBb + 7#64) &&& ~~~7#64).toNat) ⋆
      region workPtr padNat) m := sep_ac hm2
  rw [region_merge_eq (n := ((usedBb + 7#64) &&& ~~~7#64).toNat) (by c0_grind) (by c0_grind),
    hdesc_eq] at hm3
  have hm4 : ((region workBase ((usedBb + 7#64) &&& ~~~7#64).toNat ⋆
      region (workBase + BitVec.ofNat 64 ((usedBb + 7#64) &&& ~~~7#64).toNat)
        (avail - ((usedBb + 7#64) &&& ~~~7#64).toNat)) ⋆
      region workPtr padNat) m := sep_ac hm3
  rw [region_merge_eq (n := avail) (by c0_grind) (by c0_grind), hwb_eq] at hm4
  have hm5 : (region workPtr padNat ⋆ region (workPtr + BitVec.ofNat 64 padNat) avail) m :=
    sep_ac hm4
  rwa [region_merge_eq (n := workCapNat) (by c0_grind) hcap_64] at hm5

private theorem ba_collapse_after_arisca {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {olit1 : List (BitVec 32)}
    {workPtr workBase usedBb descPtr olitPtr arWork aigPtr1 olitPtr1 : BitVec 64}
    {M1 I1 A1 O1 : BitVec 32}
    {avail padNat workCapNat arAvail ew : Nat}
    {progPtr : BitVec 64} {progBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr ab so aw ht lp)
    (hwb : cfg.work_base = workBase) (hav : cfg.avail = usedBb.toNat)
    (hwb_eq : workBase = workPtr + BitVec.ofNat 64 padNat)
    (hused_le : usedBb.toNat ≤ avail)
    (hbb_aligned : usedBb.toNat ≤ ((usedBb + 7#64) &&& ~~~7#64).toNat)
    (halign_le : ((usedBb + 7#64) &&& ~~~7#64).toNat + (32 + 8 * ew) ≤ avail)
    (hdesc_eq : descPtr = workBase + BitVec.ofNat 64 ((usedBb + 7#64) &&& ~~~7#64).toNat)
    (holit_eq : olitPtr = descPtr + 32#64)
    (har_eq : arWork = descPtr + BitVec.ofNat 64 (32 + 8 * ew))
    (har_avail : arAvail = avail - ((usedBb + 7#64) &&& ~~~7#64).toNat - (32 + 8 * ew))
    (haig_le : hdr.aig_len.toNat ≤ aw.length) (_hew : ew ≤ 128) (hol_len : olit1.length = 2 * ew)
    (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hav_eq : avail = workCapNat - padNat) (hpad : padNat ≤ workCapNat)
    (hwb_fit : workBase.toNat + avail < 2 ^ 64)
    (hm : (arAigDescMem descPtr aigPtr1 olitPtr1 M1 I1 A1 O1 ⋆
      array64 cfg.aig_ptr (aw.take hdr.aig_len.toNat) ⋆
      array (t := i32) olitPtr olit1 ⋆
      region arWork arAvail ⋆
      baArTail cfg hdr ab so aw ht workPtr workBase usedBb padNat progPtr progBytes ⋆
      bvHdrMem cfg.work_base hdr ⋆
      array (t := i32) cfg.lits_ptr lp ⋆ R) m) :
    (bytes progPtr progBytes ⋆ region workPtr workCapNat ⋆ R) m := by
  let bbAligned := ((usedBb + 7#64) &&& ~~~7#64).toNat
  have hm_blast : (bvBlastMem cfg hdr ab so aw ht lp ⋆
      (arAigDescMem descPtr aigPtr1 olitPtr1 M1 I1 A1 O1 ⋆
        array (t := i32) olitPtr olit1 ⋆ region arWork arAvail ⋆
        region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        region workPtr padNat ⋆ bytes progPtr progBytes ⋆ R)) m := by
    unfold baArTail at hm
    unfold bvBlastMem
    rw [array64_split_take_drop haig_le]
    dsimp only [bbAligned]
    exact sep_ac hm
  have hm_bb : (region workBase usedBb.toNat ⋆
      (arAigDescMem descPtr aigPtr1 olitPtr1 M1 I1 A1 O1 ⋆
        array (t := i32) olitPtr olit1 ⋆ region arWork arAvail ⋆
        region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        region workPtr padNat ⋆ bytes progPtr progBytes ⋆ R)) m :=
    sep_mono (fun _ hx => hwb ▸ hav ▸ bvBlastMem_to_region hok hx) hm_blast
  have hol_reg : ∀ mx, array (t := i32) olitPtr olit1 mx → region olitPtr (8 * ew) mx := by
    intro mx hx
    have hr := array_to_region (t := i32) (by show 4 * olit1.length ≤ 2 ^ 64; c0_grind) hx
    rwa [show (i32 : Ty).bytes * olit1.length = 8 * ew by
      change 4 * olit1.length = 8 * ew; c0_grind] at hr
  have hm_regs1 : (region descPtr 32 ⋆
      (array (t := i32) olitPtr olit1 ⋆ region arWork arAvail ⋆
        region workBase usedBb.toNat ⋆
        region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        region workPtr padNat ⋆ bytes progPtr progBytes ⋆ R)) m :=
    sep_mono (fun _ => arAigDescMem_to_region) (sep_ac hm_bb)
  have hm_regs2 : (region olitPtr (8 * ew) ⋆
      (region descPtr 32 ⋆ region arWork arAvail ⋆
        region workBase usedBb.toNat ⋆
        region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        region workPtr padNat ⋆ bytes progPtr progBytes ⋆ R)) m :=
    sep_mono hol_reg (sep_ac hm_regs1)
  have hm_grouped : (((region descPtr 32 ⋆ region olitPtr (8 * ew) ⋆ region arWork arAvail) ⋆
      (region workBase usedBb.toNat ⋆
        region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        region workPtr padNat)) ⋆ (bytes progPtr progBytes ⋆ R)) m :=
    sep_ac hm_regs2
  dsimp only [bbAligned] at hm_grouped
  exact sep_ac (sep_mono (fun _ => ba_merge_work_regions hwb_eq hused_le hbb_aligned
    halign_le hdesc_eq holit_eq har_eq har_avail hcap_64 hav_eq hpad hwb_fit) hm_grouped)

/-! ## 2. `bv_solve_bytes_arisca_wp` -/

private theorem ba_read_word_fit {bs : List UInt8} {base kv : BitVec 64} {k w : Nat}
    (hb : base.toNat = w) (hkv : kv.toNat = k)
    (hk : 4 * (w + k + 1) ≤ bs.length) (hl : bs.length < 2 ^ 64) :
    (base + kv).toNat = w + k ∧ 4 * ((base + kv).toNat + 1) ≤ bs.length := by
  have h1 : (base + kv).toNat = w + k := by
    rw [BitVec.toNat_add, hb, hkv, Nat.mod_eq_of_lt (by c0_grind)]
  exact ⟨h1, h1 ▸ hk⟩

private theorem ba_arisca_dims {g : Bitblast.Ref.Aig} {I32 A32 : BitVec 32} {ew : Nat}
    (hI : I32.toNat = g.A) (hA : A32.toNat = g.nodes.size)
    (hM : g.A + g.nodes.size ≤ 0x3FFFFFF0) (hew : ew ≤ 128) :
    (I32 + A32).toNat = g.A + g.nodes.size ∧
    (2#32 * BitVec.ofNat 32 ew).toNat = 2 * ew := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_add, hI, hA, Nat.mod_eq_of_lt (by c0_grind)]
  · rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by c0_grind : ew < 2 ^ 32), Nat.mod_eq_of_lt (by c0_grind : 2 * ew < 2 ^
        32)]

private theorem ba_haig_ge_I1 (na al : BitVec 32)
    (h : ¬ al.toNat % 2 ^ 64 < (na.toNat + (1 : BitVec 64).toNat) % 2 ^ 64) :
    na.toNat + 1 ≤ al.toNat := by
  have hna := na.isLt; have hal := al.isLt
  rw [show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by c0_grind : al.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by c0_grind : na.toNat + 1 < 2 ^ 64)] at h
  c0_grind

private theorem ba_hM_le (I32 al : BitVec 32) (hI : I32.toNat + 1 ≤ al.toNat)
    (h : ¬ (1073741808 : BitVec 64).toNat <
      (I32.toNat +
        (2 ^ 32 - (I32.toNat + (1 : BitVec 32).toNat) % 2 ^ 32 + al.toNat) % 2 ^ 32) %
      2 ^ 64) :
    I32.toNat + (al - (I32 + 1#32)).toNat ≤ 0x3FFFFFF0 := by
  have h1 := I32.isLt; have h2 := al.isLt
  have hsub : (al - (I32 + 1#32)).toNat = al.toNat - (I32.toNat + 1) := by
    have hadd : (I32 + 1#32).toNat = I32.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by c0_grind)]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hadd]; c0_grind)), hadd]
  rw [show (1073741808 : BitVec 64).toNat = 0x3FFFFFF0 from rfl,
    show (1 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by c0_grind : I32.toNat + 1 < 2 ^ 32),
    mod_sub_cancel hI h2, Nat.mod_eq_of_lt (by c0_grind)] at h
  rw [hsub]; c0_grind

private theorem ba_hle_av (avail : Nat) (bbAlignedBv : BitVec 64) (hav : avail < 2 ^ 64)
    (h : ¬ avail % 2 ^ 64 < bbAlignedBv.toNat) :
    bbAlignedBv.toNat ≤ avail := by
  rw [Nat.mod_eq_of_lt hav] at h; c0_grind

private theorem ba_avail_sub_bv (avail : Nat) (bbAlignedBv : BitVec 64)
    (hav : avail < 2 ^ 64) (hle : bbAlignedBv.toNat ≤ avail) :
    BitVec.ofNat 64 avail - bbAlignedBv = BitVec.ofNat 64 (avail - bbAlignedBv.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hle_bv : bbAlignedBv ≤ BitVec.ofNat 64 avail := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav]; exact hle
  rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hav, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hav)]

private theorem ba_halign_le (avail ew : Nat) (bbAlignedBv : BitVec 64) (hav : avail < 2 ^ 64)
    (_hle : bbAlignedBv.toNat ≤ avail) (hew : ew ≤ 128)
    (h : ¬ (avail - bbAlignedBv.toNat) % 2 ^ 64 <
      ((32 : BitVec 64).toNat + (8 : BitVec 64).toNat * (ew % 2 ^ 32)) % 2 ^ 64) :
    bbAlignedBv.toNat + (32 + 8 * ew) ≤ avail := by
  rw [show (32 : BitVec 64).toNat = 32 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by c0_grind : ew < 2 ^ 32),
    Nat.mod_eq_of_lt (by c0_grind : 32 + 8 * ew < 2 ^ 64),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hav)] at h
  c0_grind

private theorem ba_getElem_eq_getD (so : List (BitVec 32)) (n : Nat) {i : Nat}
    (hi : i < so.length) (heq : i = n) :
    so[i]'hi = so.getD n 0#32 := by
  subst heq; simp [List.getD_eq_getElem?_getD, hi]

private theorem ba_pad_bv (workPtr : BitVec 64) :
    (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64))) &&& (7 : BitVec 64)) =
      BitVec.ofNat 64 ((8 - workPtr.toNat % 8) % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_pad8_eq, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by c0_grind : (8 - workPtr.toNat % 8) % 8 < 2 ^ 64)).symm

private theorem ba_pad_facts (workPtr workCap : BitVec 64)
    (hwc_fit : workPtr.toNat + workCap.toNat < 2 ^ 64)
    (hwc_ge : (8 - workPtr.toNat % 8) % 8 + 128 ≤ workCap.toNat) :
    let padNat := (8 - workPtr.toNat % 8) % 8
    (workPtr + BitVec.ofNat 64 padNat).toNat = workPtr.toNat + padNat ∧
    workCap - BitVec.ofNat 64 padNat = BitVec.ofNat 64 (workCap.toNat - padNat) := by
  intro padNat
  have hpad_lt8 : padNat < 8 := by dsimp only [padNat]; c0_grind
  have hwb_toNat : (workPtr + BitVec.ofNat 64 padNat).toNat = workPtr.toNat + padNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by c0_grind : padNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by c0_grind)]
  have hav_bv : workCap - BitVec.ofNat 64 padNat = BitVec.ofNat 64 (workCap.toNat - padNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by c0_grind : padNat < 2 ^ 64)]; c0_grind)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by c0_grind : padNat < 2 ^ 64), Nat.mod_eq_of_lt (by c0_grind)]
  exact ⟨hwb_toNat, hav_bv⟩

private theorem ba_collapse_after_arisca_wasm {cfg : BVWorkspaceCfg} {hdr' : BVHdrState}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' olit1 : List (BitVec 32)}
    {workPtr workBase usedBb descPtr olitPtr arWork : BitVec 64}
    {vmCtx memBase memCap memLen' : BitVec 64}
    {M32 I32 A32 O32 : BitVec 32}
    {avail padNat workCapNat arAvail ew : Nat}
    {progPtr : BitVec 64} {progBytes : List UInt8} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hok : BVWorkspaceOk cfg hdr' ab so' aw' ht' lp')
    (hwb : cfg.work_base = workBase) (hav : cfg.avail = usedBb.toNat)
    (hwb_eq : workBase = workPtr + BitVec.ofNat 64 padNat)
    (hused_le : usedBb.toNat ≤ avail)
    (hbb_aligned : usedBb.toNat ≤ ((usedBb + 7#64) &&& ~~~7#64).toNat)
    (halign_le : ((usedBb + 7#64) &&& ~~~7#64).toNat + (32 + 8 * ew) ≤ avail)
    (hdesc_eq : descPtr = workBase + BitVec.ofNat 64 ((usedBb + 7#64) &&& ~~~7#64).toNat)
    (holit_eq : olitPtr = descPtr + 32#64)
    (har_eq : arWork = descPtr + BitVec.ofNat 64 (32 + 8 * ew))
    (har_avail : arAvail = avail - ((usedBb + 7#64) &&& ~~~7#64).toNat - (32 + 8 * ew))
    (haig_le : hdr'.aig_len.toNat ≤ aw'.length)
    (hew : ew ≤ 128) (hol_len : olit1.length = 2 * ew)
    (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hav_eq : avail = workCapNat - padNat) (hpad : padNat ≤ workCapNat)
    (hwb_fit : workBase.toNat + avail < 2 ^ 64)
    (hwmem4 : WasmMemInv true vmCtx memBase memLen' memCap
      (arAigDescMem descPtr cfg.aig_ptr olitPtr M32 I32 A32 O32 ⋆
        array64 cfg.aig_ptr (aw'.take hdr'.aig_len.toNat) ⋆ array (t := i32) olitPtr olit1 ⋆
        region arWork arAvail ⋆
        (baRtail cfg hdr' ab so' aw' ht' lp' workPtr workBase usedBb padNat progPtr
          progBytes ⋆ R)) m4) :
    WasmMemInv true vmCtx memBase memLen' memCap
      (bytes progPtr progBytes ⋆ region workPtr workCapNat ⋆ R) m4 := by
  obtain ⟨hlen'_cap, hm4_sp⟩ := wasmMemInv_split_host hwmem4
  let Rw' := R ⋆ wasmHostFrame vmCtx memBase memLen' memCap
  have hm4_sp' : (arAigDescMem descPtr cfg.aig_ptr olitPtr M32 I32 A32 O32 ⋆
      array64 cfg.aig_ptr (aw'.take hdr'.aig_len.toNat) ⋆
      array (t := i32) olitPtr olit1 ⋆ region arWork arAvail ⋆
      baArTail cfg hdr' ab so' aw' ht' workPtr workBase usedBb padNat progPtr progBytes ⋆
      bvHdrMem cfg.work_base hdr' ⋆ array (t := i32) cfg.lits_ptr lp' ⋆ Rw') m4 := by
    dsimp only [baRtail, Rw'] at hm4_sp ⊢; exact sep_ac hm4_sp
  have hm4_col := ba_collapse_after_arisca hok hwb hav hwb_eq hused_le hbb_aligned halign_le
    hdesc_eq holit_eq har_eq har_avail haig_le hew hol_len hcap_64 hav_eq hpad hwb_fit hm4_sp'
  refine wasmMemInv_pack_host hlen'_cap ?_
  dsimp only [Rw'] at hm4_col; exact sep_ac hm4_col

private theorem ba_hew_eq (progBytes : List UInt8) (hw128 : miterWidth progBytes ≤ 128) :
    (BitVec.ofNat 32 (miterWidth progBytes)).toNat = miterWidth progBytes := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by c0_grind : miterWidth progBytes < 2 ^ 32)]

private theorem ba_ar_work_avail_eq (workBase bbAlignedBv : BitVec 64) (avail ew : Nat)
    (hav : avail < 2 ^ 64) (hew : ew ≤ 128)
    (halign_le : bbAlignedBv.toNat + (32 + 8 * ew) ≤ avail) :
    let dpo : BitVec 64 := (32 : BitVec 64) + (8 : BitVec 64) * (BitVec.ofNat 32 ew).setWidth 64
    (workBase + bbAlignedBv) + dpo = (workBase + bbAlignedBv) + BitVec.ofNat 64 (32 + 8 * ew) ∧
    (BitVec.ofNat 64 avail - bbAlignedBv - dpo).toNat =
      avail - bbAlignedBv.toNat - (32 + 8 * ew) := by
  intro dpo
  have hdpo_nat : dpo.toNat = 32 + 8 * ew := by
    dsimp only [dpo]
    rw [BitVec.toNat_add, BitVec.toNat_mul, Proofs.Lib.bv32_setWidth64_toNat, BitVec.toNat_ofNat,
      show (32 : BitVec 64).toNat = 32 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by c0_grind : ew < 2 ^ 32),
      Nat.mod_eq_of_lt (by c0_grind : 8 * ew < 2 ^ 64),
      Nat.mod_eq_of_lt (by c0_grind : 32 + 8 * ew < 2 ^ 64)]
  have hdpo_bv : dpo = BitVec.ofNat 64 (32 + 8 * ew) :=
    BitVec.eq_of_toNat_eq (by rw [hdpo_nat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by c0_grind : 32 + 8 * ew < 2 ^ 64)])
  refine ⟨by rw [hdpo_bv], ?_⟩
  have h1 : (BitVec.ofNat 64 avail - bbAlignedBv).toNat = avail - bbAlignedBv.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav]; c0_grind)),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1, hdpo_nat]; c0_grind)), h1, hdpo_nat]

private theorem ba_node_read4_idxs {nVars nCwords rootNode : BitVec 32} {progBytes : List UInt8}
    (hnv : nVars.toNat = u32At progBytes 2) (hnc : nCwords.toNat = u32At progBytes 4)
    (hrt : rootNode.toNat = u32At progBytes 5)
    (heq_lt_r : miterEqNode progBytes < u32At progBytes 5)
    (hrt_lt : u32At progBytes 5 < u32At progBytes 3)
    (hlhs_lt : miterLhsNode progBytes < miterEqNode progBytes)
    (htot : 4 * (8 + 2 * u32At progBytes 2 + u32At progBytes 4 + 5 * u32At progBytes 3) =
      progBytes.length)
    (hprog_fit : progBytes.length < 2 ^ 64) :
    let baseR := (8 : BitVec 64) + (nVars.setWidth 64 <<< (OfNat.ofNat 1 : Nat)) +
      nCwords.setWidth 64 + rootNode.setWidth 64 * (5 : BitVec 64)
    let baseE := (8 : BitVec 64) + (nVars.setWidth 64 <<< (OfNat.ofNat 1 : Nat)) +
      nCwords.setWidth 64 + (BitVec.ofNat 32 (miterEqNode progBytes)).setWidth 64 * (5 : BitVec 64)
    let baseL := (8 : BitVec 64) + (nVars.setWidth 64 <<< (OfNat.ofNat 1 : Nat)) +
      nCwords.setWidth 64 +
      (BitVec.ofNat 32 (miterLhsNode progBytes)).setWidth 64 * (5 : BitVec 64)
    ((baseR + 2).toNat = nodesOff (u32At progBytes 2) (u32At progBytes 4) +
      5 * u32At progBytes 5 + 2 ∧ 4 * ((baseR + 2).toNat + 1) ≤ progBytes.length) ∧
    ((baseE + 2).toNat = nodesOff (u32At progBytes 2) (u32At progBytes 4) +
      5 * miterEqNode progBytes + 2 ∧ 4 * ((baseE + 2).toNat + 1) ≤ progBytes.length) ∧
    ((baseE + 3).toNat = nodesOff (u32At progBytes 2) (u32At progBytes 4) +
      5 * miterEqNode progBytes + 3 ∧ 4 * ((baseE + 3).toNat + 1) ≤ progBytes.length) ∧
    ((baseL + 1).toNat = nodesOff (u32At progBytes 2) (u32At progBytes 4) +
      5 * miterLhsNode progBytes + 1 ∧ 4 * ((baseL + 1).toNat + 1) ≤ progBytes.length) := by
  have heq_idx := ba_nodeWord_eq' nVars nCwords rootNode
  rw [hnv, hnc, hrt] at heq_idx
  have hebase_idx := ba_nodeWord_eq' nVars nCwords (BitVec.ofNat 32 (miterEqNode progBytes))
  rw [hnv, hnc, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold miterEqNode; exact u32At_lt progBytes _)] at hebase_idx
  have hlbase_idx := ba_nodeWord_eq' nVars nCwords (BitVec.ofNat 32 (miterLhsNode progBytes))
  rw [hnv, hnc, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold miterLhsNode; exact u32At_lt progBytes _)] at hlbase_idx
  exact ⟨ba_read_word_fit (bs := progBytes) heq_idx
      (show (2 : BitVec 64).toNat = 2 from rfl) (by unfold nodesOff at *; c0_grind) hprog_fit,
    ba_read_word_fit (bs := progBytes) hebase_idx
      (show (2 : BitVec 64).toNat = 2 from rfl) (by unfold nodesOff at *; c0_grind) hprog_fit,
    ba_read_word_fit (bs := progBytes) hebase_idx
      (show (3 : BitVec 64).toNat = 3 from rfl) (by unfold nodesOff at *; c0_grind) hprog_fit,
    ba_read_word_fit (bs := progBytes) hlbase_idx
      (show (1 : BitVec 64).toNat = 1 from rfl) (by unfold nodesOff at *; c0_grind) hprog_fit⟩

private theorem ba_hm_max_split {workPtr workBase maxBb : BitVec 64}
    {avail padNat : Nat} {progPtr : BitVec 64} {progBytes : List UInt8}
    {Rw : Mem 64 → Prop} {mem : Mem 64}
    (hmax_le : maxBb.toNat ≤ avail) (hmax_64 : avail ≤ 2 ^ 64)
    (hm_pad : (bytes progPtr progBytes ⋆
      (region workBase avail ⋆ region workPtr padNat) ⋆ Rw) mem) :
    (bytes progPtr progBytes ⋆ region workBase maxBb.toNat ⋆
      (region (workBase + maxBb) (avail - maxBb.toNat) ⋆
        region workPtr padNat ⋆ Rw)) mem := by
  rw [show workBase + maxBb = workBase + BitVec.ofNat 64 maxBb.toNat by simp]
  framecalc

private theorem ba_read_u32_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    {progPtr : BitVec 64} {progBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a0 a1 : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont [i64]} {w w' : Nat}
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hp : a0.val = progPtr)
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hw : a1.val.toNat = w ∧ 4 * (a1.val.toNat + 1) ≤ progBytes.length)
    (hw_val : u32At progBytes w = w')
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 w', ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "bv_read_u32" (a0, a1, ()) k) m := by
  refine wp_call_of_spec _ _ (hRead _ _ _ _ ?_)
  dsimp only [vals]
  rw [hp]
  exact ⟨progBytes, R, hfit, hw.2, hm, by rw [hw.1, hw_val]; exact hk⟩

private theorem ba_root_zero_unsat {cfg : BVWorkspaceCfg} {hdr' : BVHdrState}
    {g' : Bitblast.Ref.Aig} {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)}
    {ht' lp' : List (BitVec 32)}
    {progPtr workPtr workBase workCap vmCtx memBase memLen memCap usedBb maxBb : BitVec 64}
    {avail padNat : Nat} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {R : Mem 64 → Prop} {Q : Post [i64]} {m2 : Mem 64}
    {hi : hdr'.root_node.toNat < so'.length}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hinv' : BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr' g' ab so' aw' ht' lp'
      cfg.n_nodes)
    (hoom' : hdr'.oom = 0#32)
    (hc : so'[hdr'.root_node.toNat]'hi = 0#32)
    (hcfg_wb : cfg.work_base = workBase) (hcfg_av : cfg.avail = usedBb.toNat)
    (hwb_eq : workBase = workPtr + BitVec.ofNat 64 padNat)
    (hub_le_max : usedBb.toNat ≤ maxBb.toNat) (hmax_le : maxBb.toNat ≤ avail)
    (hpad : padNat ≤ workCap.toNat) (hav_eq : avail = workCap.toNat - padNat)
    (hcap_64 : workCap.toNat ≤ 2 ^ 64) (hlen_cap : memLen.toNat ≤ memCap.toNat)
    (hm2_in : (bytes progPtr progBytes ⋆ bvBlastMem cfg hdr' ab so' aw' ht' lp' ⋆
      region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
      region (workBase + maxBb) (avail - maxBb.toNat) ⋆
      region workPtr padNat ⋆ (R ⋆ wasmHostFrame vmCtx memBase memLen memCap)) m2)
    (hQ : ∀ (ret : BitVec 64) (m' : Mem 64),
      (ret = 20#64 → ∀ prog' : BVLogicalExpr, BVProg.parse progBytes = some prog' → prog'.Unsat) →
      (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
        WasmMemInv true vmCtx memBase memLen' memCap
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m') →
      Q (ret, ()) m') :
    Q (20#64, ()) m2 := by
  have hr0 : so'.getD hdr'.root_node.toNat 0#32 = 0#32 := by
    rw [← ba_getElem_eq_getD so' _ hi rfl]; exact hc
  have hroot_nd : NodeDenotes progBytes nodes g' so' lp'
      hdr'.lits_len.toNat (u32At progBytes 5) :=
    hinv'.prefix_ok hoom' _ (by rw [hinv'.nn_eq]; exact hp.valid.root_lt)
  have hm_col := ba_collapse_blast_to_work hinv'.ws_ok hcfg_wb hcfg_av hwb_eq
    hub_le_max hmax_le hpad hav_eq hcap_64 hm2_in
  exact hQ 20#64 m2
    (fun _ => prog_unsat_of_root_false hp hroot_nd (fun ρ => by
      rw [← hinv'.root_eq, hr0]; exact Aig.evalLit_zero g' ρ))
    ⟨memLen, le_refl _, wasmMemInv_pack_host hlen_cap (sep_ac hm_col)⟩

private theorem ba_fill_olit_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cfg : BVWorkspaceCfg} {hdr' : BVHdrState} {g' : Bitblast.Ref.Aig}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' : List (BitVec 32)}
    {progPtr workPtr workBase workCap vmCtx memBase memLen memCap usedBb maxBb : BitVec 64}
    {padNat avail : Nat} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {lhsExpr rhsExpr : BVExpr (miterWidth progBytes)}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    {a0 a1 : Arg Val i64} {a2 a3 a4 : Arg Val i32}
    {k : Tup Val [] → Expr Val Cont [i64]}
    (hFill : Γ.Has "bv_fill_miter_olit" bvFillMiterOlitSpec)
    (hcfg_wb : cfg.work_base = workBase) (hcfg_av : cfg.avail = usedBb.toNat)
    (hoom' : hdr'.oom = 0#32)
    (hinv' : BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr' g' ab so' aw' ht' lp'
      cfg.n_nodes)
    (hlhs_lt_nn : miterLhsNode progBytes < u32At progBytes 3)
    (hrhs_lt_nn : miterRhsNode progBytes < u32At progBytes 3)
    (hw128 : miterWidth progBytes ≤ 128)
    (hga : nodes.get? (miterLhsNode progBytes) = some (.bv (miterWidth progBytes) lhsExpr))
    (hgb : nodes.get? (miterRhsNode progBytes) = some (.bv (miterWidth progBytes) rhsExpr))
    (hprog_eq : prog = BVLogicalExpr.not (.literal (.bin lhsExpr .eq rhsExpr)))
    (hwc_ge : padNat + 128 ≤ workCap.toNat) (hcap_64 : workCap.toNat ≤ 2 ^ 64)
    (hwb_fit : workBase.toNat + avail < 2 ^ 64)
    (hmax_nat : maxBb.toNat = avail / 4) (hmax_le : maxBb.toNat ≤ avail)
    (hub_le_max : usedBb.toNat ≤ maxBb.toNat)
    (hwb_def : workBase = workPtr + BitVec.ofNat 64 padNat)
    (hav_def : avail = workCap.toNat - padNat)
    (haig_ge_I1 : hdr'.num_atoms.toNat + 1 ≤ hdr'.aig_len.toNat)
    (hM_le : hdr'.num_atoms.toNat + (hdr'.aig_len - (hdr'.num_atoms + 1#32)).toNat ≤ 0x3FFFFFF0)
    (hle_av : ((usedBb + 7#64) &&& ~~~7#64).toNat ≤ avail)
    (hc4 : ¬ (avail - ((usedBb + 7#64) &&& ~~~7#64).toNat) % 2 ^ 64 <
      ((32 : BitVec 64).toNat + (8 : BitVec 64).toNat * (miterWidth progBytes % 2 ^ 32)) %
        2 ^ 64)
    (ha0 : a0.val = (workBase + ((usedBb + 7#64) &&& ~~~7#64)) + 32#64)
    (ha1 : a1.val = hdr'.lits_ptr)
    (ha2 : a2.val = so'.getD (miterLhsNode progBytes) 0#32)
    (ha3 : a3.val = so'.getD (miterRhsNode progBytes) 0#32)
    (ha4 : a4.val = BitVec.ofNat 32 (miterWidth progBytes))
    (hm2_in : (bytes progPtr progBytes ⋆ bvBlastMem cfg hdr' ab so' aw' ht' lp' ⋆
      region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
      region (workBase + maxBb) (avail - maxBb.toNat) ⋆
      region workPtr padNat ⋆ (R ⋆ wasmHostFrame vmCtx memBase memLen memCap)) m2)
    (hk : ∀ (arAig : Arisca.Aig) (olit1 : List (BitVec 32))
        (aigP0 olitP0 : BitVec 64) (M0 I0 A0 O0 : BitVec 32)
        (arWork : BitVec 64) (arAvail : Nat) (m3 : Mem 64),
      (workBase + ((usedBb + 7#64) &&& ~~~7#64)) +
        ((32 : BitVec 64) +
          (8 : BitVec 64) * (BitVec.ofNat 32 (miterWidth progBytes)).setWidth 64) = arWork →
      (BitVec.ofNat 64 avail - ((usedBb + 7#64) &&& ~~~7#64) -
        ((32 : BitVec 64) +
          (8 : BitVec 64) * (BitVec.ofNat 32 (miterWidth progBytes)).setWidth 64)).toNat =
        arAvail →
      AigArraysRep arAig (aw'.take hdr'.aig_len.toNat) olit1 →
      (hdr'.num_atoms + (hdr'.aig_len - (hdr'.num_atoms + 1#32))).toNat = arAig.M →
      hdr'.num_atoms.toNat = arAig.I →
      (hdr'.aig_len - (hdr'.num_atoms + 1#32)).toNat = arAig.ands.length →
      (2#32 * BitVec.ofNat 32 (miterWidth progBytes)).toNat = arAig.outs.length →
      (ariscaCircuitProp 2#32 arAig → prog.Unsat) →
      (∀ {m4 : Mem 64} {memLen' : BitVec 64},
        WasmMemInv true vmCtx memBase memLen' memCap
          (arAigDescMem (workBase + ((usedBb + 7#64) &&& ~~~7#64)) cfg.aig_ptr
              ((workBase + ((usedBb + 7#64) &&& ~~~7#64)) + 32#64)
              (hdr'.num_atoms + (hdr'.aig_len - (hdr'.num_atoms + 1#32)))
              hdr'.num_atoms (hdr'.aig_len - (hdr'.num_atoms + 1#32))
              (2#32 * BitVec.ofNat 32 (miterWidth progBytes)) ⋆
            array64 cfg.aig_ptr (aw'.take hdr'.aig_len.toNat) ⋆
            array (t := i32) ((workBase + ((usedBb + 7#64) &&& ~~~7#64)) + 32#64) olit1 ⋆
            region arWork arAvail ⋆
            (baRtail cfg hdr' ab so' aw' ht' lp' workPtr workBase usedBb padNat
              progPtr progBytes ⋆ R)) m4 →
        WasmMemInv true vmCtx memBase memLen' memCap
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m4) →
      (array (t := i32) ((workBase + ((usedBb + 7#64) &&& ~~~7#64)) + 32#64) olit1 ⋆
        array (t := i32) cfg.lits_ptr lp' ⋆
        arAigDescMem (workBase + ((usedBb + 7#64) &&& ~~~7#64)) aigP0 olitP0 M0 I0 A0 O0 ⋆
        bvHdrMem workBase hdr' ⋆
        array64 cfg.aig_ptr (aw'.take hdr'.aig_len.toNat) ⋆ region arWork arAvail ⋆
        baArTail cfg hdr' ab so' aw' ht' workPtr workBase usedBb padNat progPtr progBytes ⋆
        (R ⋆ wasmHostFrame vmCtx memBase memLen memCap)) m3 →
      wp Γ Q X (k ()) m3) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32, i32])
      "bv_fill_miter_olit" (a0, a1, a2, a3, a4, ()) k) m2 := by
  have hav_lt64 : avail < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left avail workBase.toNat) hwb_fit
  let I32 := hdr'.num_atoms
  let A32 := hdr'.aig_len - (I32 + 1#32)
  let bbAlignedBv := (usedBb + 7#64) &&& ~~~7#64
  have halign_le := ba_halign_le avail (miterWidth progBytes) bbAlignedBv hav_lt64 hle_av hw128 hc4
  clear hc4
  have hA_nat : A32.toNat = hdr'.aig_len.toNat - (hdr'.num_atoms.toNat + 1) := by
    dsimp only [A32, I32]
    have hadd : (hdr'.num_atoms + 1#32).toNat = hdr'.num_atoms.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt haig_ge_I1 hdr'.aig_len.isLt)]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hadd]; exact haig_ge_I1)), hadd]
  have hbb_ge : usedBb.toNat ≤ bbAlignedBv.toNat := by
    have h1 := ArtSolver.bv64_align8_toNat usedBb (by rw [hmax_nat] at hub_le_max; c0_grind)
    show usedBb.toNat ≤ ((usedBb + 7#64) &&& ~~~7#64).toNat
    rw [h1]; c0_grind
  let descPtr := workBase + bbAlignedBv
  let olitPtr := descPtr + 32#64
  let arWork := descPtr + BitVec.ofNat 64 (32 + 8 * miterWidth progBytes)
  let arAvail := avail - bbAlignedBv.toNat - (32 + 8 * miterWidth progBytes)
  have hdesc_eq : descPtr = workBase + BitVec.ofNat 64 bbAlignedBv.toNat := by
    dsimp only [descPtr]; simp [BitVec.ofNat_toNat]
  have hnd_lhs := hinv'.prefix_ok hoom' _ (by rw [hinv'.nn_eq]; exact hlhs_lt_nn)
  have hnd_rhs := hinv'.prefix_ok hoom' _ (by rw [hinv'.nn_eq]; exact hrhs_lt_nn)
  unfold NodeDenotes at hnd_lhs hnd_rhs
  rw [hga] at hnd_lhs; rw [hgb] at hnd_rhs
  rcases hnd_lhs with ⟨hlhs_lits, _, hA_den⟩
  rcases hnd_rhs with ⟨hrhs_lits, _, hB_den⟩
  have haig_len_eq : hdr'.aig_len.toNat = g'.A + 1 + g'.nodes.size := hinv'.aig_inv.aig_len_eq
  have haig_le_aw : hdr'.aig_len.toNat ≤ aw'.length :=
    haig_len_eq ▸ hinv'.aig_inv.aig_len_le_cap
  obtain ⟨olit0, aigP0, olitP0, M0, I0, A0, O0, holit0_len, hm_ar⟩ :=
    ba_blast_to_arisca_mem hub_le_max hmax_le hbb_ge halign_le hdesc_eq rfl rfl rfl
      haig_le_aw hw128 hwb_fit hm2_in
  let lhsOff := so'.getD (miterLhsNode progBytes) 0#32
  let rhsOff := so'.getD (miterRhsNode progBytes) 0#32
  have hlhs_lp : lhsOff.toNat + miterWidth progBytes ≤ lp'.length :=
    Nat.le_trans hlhs_lits (hinv'.ws_ok.lits_len ▸ hinv'.lits_le_cap)
  have hrhs_lp : rhsOff.toNat + miterWidth progBytes ≤ lp'.length :=
    Nat.le_trans hrhs_lits (hinv'.ws_ok.lits_len ▸ hinv'.lits_le_cap)
  let R_fill :=
    arAigDescMem descPtr aigP0 olitP0 M0 I0 A0 O0 ⋆ bvHdrMem cfg.work_base hdr' ⋆
    array64 cfg.aig_ptr (aw'.take hdr'.aig_len.toNat) ⋆ region arWork arAvail ⋆
    baArTail cfg hdr' ab so' aw' ht' workPtr workBase usedBb padNat progPtr progBytes ⋆
    (R ⋆ wasmHostFrame vmCtx memBase memLen memCap)
  have hew_eq := ba_hew_eq progBytes hw128
  refine wp_call_of_spec _ _ (hFill _ _ _ _ ?_)
  dsimp only [vals]
  rw [ha0, ha1, ha2, ha3, ha4, hinv'.ws_ok.hdr_lits]
  refine ⟨olit0, lp', R_fill, by c0_grind,
    by have := hinv'.ws_ok.lcap_lt; rw [hinv'.ws_ok.lits_len]; c0_grind,
    by rw [hew_eq]; c0_grind, by rw [hew_eq]; exact hlhs_lp, by rw [hew_eq]; exact hrhs_lp,
    by dsimp only [R_fill, olitPtr, descPtr, arWork, arAvail, bbAlignedBv] at hm_ar ⊢
       simpa only [sep_assoc] using hm_ar,
    fun olit1 m3 hol1_len _ hol1_match hm3 => ?_⟩
  rw [hew_eq] at hol1_match
  have hA_toNat : A32.toNat = g'.nodes.size := by
    rw [hA_nat, haig_len_eq, hinv'.aig_inv.num_atoms_eq]; c0_grind
  have hdims := ba_arisca_dims hinv'.aig_inv.num_atoms_eq hA_toNat
    (by rw [← hinv'.aig_inv.num_atoms_eq, ← hA_toNat]; exact hM_le) hw128
  let lsA := litsSlice lp' lhsOff.toNat (miterWidth progBytes)
  let lsB := litsSlice lp' rhsOff.toNat (miterWidth progBytes)
  have hlenA : lsA.length = miterWidth progBytes := by
    dsimp only [lsA]; simp [litsSlice, List.length_take, List.length_drop]; c0_grind
  have hlenB : lsB.length = miterWidth progBytes := by
    dsimp only [lsB]; simp [litsSlice, List.length_take, List.length_drop]; c0_grind
  have har_eqs := ba_ar_work_avail_eq workBase bbAlignedBv avail (miterWidth progBytes)
    hav_lt64 hw128 halign_le
  have hm3_out : (array (t := i32) olitPtr olit1 ⋆ array (t := i32) cfg.lits_ptr lp' ⋆
      arAigDescMem descPtr aigP0 olitP0 M0 I0 A0 O0 ⋆ bvHdrMem workBase hdr' ⋆
      array64 cfg.aig_ptr (aw'.take hdr'.aig_len.toNat) ⋆ region arWork arAvail ⋆
      baArTail cfg hdr' ab so' aw' ht' workPtr workBase usedBb padNat progPtr progBytes ⋆
      (R ⋆ wasmHostFrame vmCtx memBase memLen memCap)) m3 := by
    dsimp only [R_fill, olitPtr, descPtr, arWork, arAvail, bbAlignedBv] at hm3 ⊢
    rw [hcfg_wb] at hm3
    simpa only [sep_assoc] using hm3
  exact hk (ariscaAigOfBitblast g' (lsA ++ lsB)) olit1 aigP0 olitP0 M0 I0 A0 O0 arWork arAvail m3
    har_eqs.1 har_eqs.2
    (ba_aigArraysRep_build haig_len_eq haig_le_aw hinv'.aig_inv.words_match
      (hol1_len.trans holit0_len) rfl rfl hlhs_lp hrhs_lp hol1_match)
    hdims.1 hinv'.aig_inv.num_atoms_eq
    (by simp [ariscaAigOfBitblast]; exact hA_toNat)
    (by rw [hdims.2]; simp [ariscaAigOfBitblast, hlenA, hlenB]; c0_grind)
    (fun hprop => hprog_eq ▸
      bv_miter_unsat_of_ariscaCircuitProp hinv'.aig_inv.wf lhsExpr rhsExpr progBytes
        hA_den hB_den hprop)
    (fun hwmem4 => ba_collapse_after_arisca_wasm hinv'.ws_ok hcfg_wb hcfg_av hwb_def
      (Nat.le_trans hub_le_max hmax_le) hbb_ge halign_le hdesc_eq rfl rfl rfl haig_le_aw
      hw128 (hol1_len.trans holit0_len) hcap_64 hav_def (by c0_grind) hwb_fit hwmem4)
    hm3_out

private theorem ba_arisca_solve_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arAig : Arisca.Aig} {aigSlice : List (BitVec 64)} {olit1 : List (BitVec 32)}
    {descPtr aigPtr olitPtr vmCtx memBase memLen memCap arWork : BitVec 64}
    {arAvail : Nat} {M32 I32 A32 O32 : BitVec 32}
    {progPtr workPtr workCap : BitVec 64} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {R Rtail : Mem 64 → Prop} {m_cur : Mem 64}
    {a0 a1 a2 a3 a4 a5 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hArisca : Γ.Has "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (ha0 : a0.val = descPtr) (ha1 : a1.val = 2#64) (ha2 : a2.val = vmCtx)
    (ha4 : a4.val = arWork) (ha5 : a5.val.toNat = arAvail)
    (hrep : AigArraysRep arAig aigSlice olit1)
    (hM : M32.toNat = arAig.M) (hI : I32.toNat = arAig.I)
    (hA : A32.toNat = arAig.ands.length) (hO : O32.toNat = arAig.outs.length)
    (hunsat : ariscaCircuitProp 2#32 arAig → prog.Unsat)
    (hlen_cap : memLen.toNat ≤ memCap.toNat)
    (hcol : ∀ {m4 : Mem 64} {memLen' : BitVec 64},
      WasmMemInv true vmCtx memBase memLen' memCap
        (arAigDescMem descPtr aigPtr olitPtr M32 I32 A32 O32 ⋆
          array64 aigPtr aigSlice ⋆ array (t := i32) olitPtr olit1 ⋆
          region arWork arAvail ⋆ (Rtail ⋆ R)) m4 →
      WasmMemInv true vmCtx memBase memLen' memCap
        (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m4)
    (hQ : ∀ (ret : BitVec 64) (m4 : Mem 64),
      (ret = 20#64 → ∀ prog' : BVLogicalExpr, BVProg.parse progBytes = some prog' → prog'.Unsat) →
      (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
        WasmMemInv true vmCtx memBase memLen' memCap
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m4) →
      Q (ret, ()) m4)
    (hm_cur : (arAigDescMem descPtr aigPtr olitPtr M32 I32 A32 O32 ⋆
      array64 aigPtr aigSlice ⋆ array (t := i32) olitPtr olit1 ⋆
      region arWork arAvail ⋆ Rtail ⋆ R ⋆ wasmHostFrame vmCtx memBase memLen memCap) m_cur)
    (hk : ∀ ret m4, Q (ret, ()) m4 → wp Γ Q X (k (ret, ())) m4) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64])
      "arisca_full_solve_and_check_aig" (a0, a1, a2, a3, a4, a5, ()) k) m_cur := by
  refine wp_call_of_spec _ _ (hArisca _ _ _ _ ?_)
  dsimp only [vals]
  rw [ha0, ha1, ha2, ha4]
  refine ⟨arAig, aigSlice, olit1, aigPtr, olitPtr, memBase, memLen, memCap,
    M32, I32, A32, O32, Rtail ⋆ R, hrep, hM, hI, hA, hO, ?_,
    fun ret m4 hret_prop ⟨memLen', hlen_grow, hwmem4⟩ => ?_⟩
  · rw [ha5]
    exact wasmMemInv_pack_host hlen_cap (sep_ac hm_cur)
  · rw [ha5] at hwmem4
    refine hk ret m4 (hQ ret m4 (fun hr20 prog' hp' => ?_) ⟨memLen', hlen_grow, hcol hwmem4⟩)
    rw [hp.parse_eq] at hp'; cases hp'
    exact hunsat (hret_prop hr20).2

c0_subexpr! baPostRetrySub from bv_solve_bytes_arisca_body at
  [letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF,
   letSkip 2, jnzF, letSkip 2, jnzF, letSkip 5, jnzF, letSkip 2,
   callSkip 1, jnzT, callSkip 1, jnzT, letSkip 4, jnzF, callSkip 1, letSkip 1, jnzF]

private def baPostHold (P : Mem 64 → Prop) (m : Mem 64) : Prop := P m

private theorem ba_hdr_so_view {cfg : BVWorkspaceCfg} {hdr' : BVHdrState}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' : List (BitVec 32)}
    {workBase : BitVec 64} {P Q : Mem 64 → Prop} {m : Mem 64}
    (hwb : cfg.work_base = workBase)
    (hso : hdr'.slice_off_ptr = cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes))
    (hm : (P ⋆ (bvBlastMem cfg hdr' ab so' aw' ht' lp' ⋆ Q)) m) :
    ∃ F : Mem 64 → Prop,
      (bvHdrMem workBase hdr' ⋆ array (t := i32) hdr'.slice_off_ptr so' ⋆ F) m := by
  refine ⟨P ⋆ array (t := i32) (cfg.work_base + 128) ab ⋆
    region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
      (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
    region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
      (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
    array64 cfg.aig_ptr aw' ⋆ array (t := i32) cfg.ht_ptr ht' ⋆
    array (t := i32) cfg.lits_ptr lp' ⋆
    region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
      (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆ Q, ?_⟩
  rw [hso, ← hwb]; framecalc [-FC.region_open]

private theorem ba_post_retry_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cfg : BVWorkspaceCfg} {hdr' : BVHdrState} {g' : Bitblast.Ref.Aig}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' : List (BitVec 32)}
    {progPtr vmCtx fuel workPtr workBase workCap : BitVec 64}
    {memBase memLen memCap usedBb maxBb : BitVec 64}
    {padNat avail : Nat} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {lhsExpr rhsExpr : BVExpr (miterWidth progBytes)}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hFill : Γ.Has "bv_fill_miter_olit" bvFillMiterOlitSpec)
    (hArisca : Γ.Has "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hinv' : BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr' g' ab so' aw' ht' lp'
      cfg.n_nodes)
    (hoom' : hdr'.oom = 0#32)
    (hcfg_wb : cfg.work_base = workBase) (hcfg_av : cfg.avail = usedBb.toNat)
    (heq_lt_r : miterEqNode progBytes < u32At progBytes 5)
    (hlhs_lt : miterLhsNode progBytes < miterEqNode progBytes)
    (hlhs_lt_nn : miterLhsNode progBytes < u32At progBytes 3)
    (hrhs_lt_nn : miterRhsNode progBytes < u32At progBytes 3)
    (hw128 : miterWidth progBytes ≤ 128)
    (hga : nodes.get? (miterLhsNode progBytes) = some (.bv (miterWidth progBytes) lhsExpr))
    (hgb : nodes.get? (miterRhsNode progBytes) = some (.bv (miterWidth progBytes) rhsExpr))
    (hprog_eq : prog = BVLogicalExpr.not (.literal (.bin lhsExpr .eq rhsExpr)))
    (hprog_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hwc_ge : padNat + 128 ≤ workCap.toNat) (hcap_64 : workCap.toNat ≤ 2 ^ 64)
    (hwb_fit : workBase.toNat + avail < 2 ^ 64)
    (hmax_nat : maxBb.toNat = avail / 4) (hmax_le : maxBb.toNat ≤ avail)
    (hub_le_max : usedBb.toNat ≤ maxBb.toNat)
    (hlen_cap : memLen.toNat ≤ memCap.toNat)
    (hwb_def : workBase = workPtr + BitVec.ofNat 64 padNat)
    (hav_def : avail = workCap.toNat - padNat)
    (hm2_in : (bytes progPtr progBytes ⋆ bvBlastMem cfg hdr' ab so' aw' ht' lp' ⋆
      region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
      region (workBase + maxBb) (avail - maxBb.toNat) ⋆
      region workPtr padNat ⋆ (R ⋆ wasmHostFrame vmCtx memBase memLen memCap)) m2)
    (hQ : ∀ (ret : BitVec 64) (m' : Mem 64),
      (ret = 20#64 → ∀ prog' : BVLogicalExpr, BVProg.parse progBytes = some prog' → prog'.Unsat) →
      (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
        WasmMemInv true vmCtx memBase memLen' memCap
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m') →
      Q (ret, ()) m') :
    wp Γ Q X (baPostRetrySub progPtr vmCtx fuel workBase
      (BitVec.ofNat 64 avail) usedBb) m2 := by
  have hfail_col : Q (0#64, ()) m2 :=
    have hm_col := ba_collapse_blast_to_work hinv'.ws_ok hcfg_wb hcfg_av hwb_def
      hub_le_max hmax_le (by c0_grind) hav_def hcap_64 hm2_in
    hQ 0#64 m2 (fun h => absurd h (by decide))
      ⟨memLen, le_refl _, wasmMemInv_pack_host hlen_cap (sep_ac hm_col)⟩
  have hrt_len : hdr'.root_node.toNat < so'.length := by
    rw [hinv'.ws_ok.so_len, hinv'.root_eq, hinv'.nn_eq]; exact hp.valid.root_lt
  have hso_ptr : hdr'.slice_off_ptr =
      cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes) :=
    hinv'.ws_ok.hdr_so
  obtain ⟨F_hs, hm_hs⟩ := ba_hdr_so_view hcfg_wb hso_ptr (by simpa only [sep_assoc] using hm2_in)
  have hm2_hold : baPostHold (bytes progPtr progBytes ⋆ bvBlastMem cfg hdr' ab so' aw' ht' lp' ⋆
    region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
    region (workBase + maxBb) (avail - maxBb.toNat) ⋆
    region workPtr padNat ⋆ (R ⋆ wasmHostFrame vmCtx memBase memLen memCap)) m2 := hm2_in
  clear hm2_in hso_ptr
  dsimp only [baPostRetrySub]
  sym =>
    fsteps
    · ftactic =>
        exact ba_root_zero_unsat hp hinv' hoom' hc hcfg_wb hcfg_av hwb_def
          hub_le_max hmax_le (by c0_grind) hav_def hcap_64 hlen_cap hm2_hold hQ
    · ftactic =>
        clear hc hrt_len
        have hnv_eq : hdr'.n_vars.toNat = u32At progBytes 2 := by
          rw [hinv'.ws_ok.hdr_nv, BitVec.toNat_ofNat, hinv'.nv_eq]
          simpa [u32Bound] using u32At_lt progBytes 2
        let R_read := bvBlastMem cfg hdr' ab so' aw' ht' lp' ⋆
          region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
          region (workBase + maxBb) (avail - maxBb.toNat) ⋆
          region workPtr padNat ⋆ (R ⋆ wasmHostFrame vmCtx memBase memLen memCap)
        have hread_m : Unit → (bytes progPtr progBytes ⋆ R_read) m2 := fun _ => by
          dsimp only [baPostHold, R_read] at hm2_hold ⊢; exact sep_ac hm2_hold
        obtain ⟨hrb, heb2, heb3, hlb1⟩ := ba_node_read4_idxs hnv_eq
          hinv'.nc_eq hinv'.root_eq heq_lt_r hp.valid.root_lt hlhs_lt
          hp.valid.total_len (by c0_grind)
        clear hnv_eq heq_lt_r hlhs_lt
        refine ba_read_u32_step hRead rfl hprog_fit hrb
          (w' := miterEqNode progBytes) rfl (hread_m ()) ?_
        clear hrb
        sym =>
          fsteps
          ftactic =>
            refine ba_read_u32_step hRead rfl hprog_fit heb2
              (w' := miterLhsNode progBytes) rfl (hread_m ()) ?_
            clear heb2
            sym =>
              fsteps
              ftactic =>
                refine ba_read_u32_step hRead rfl hprog_fit heb3
                  (w' := miterRhsNode progBytes) rfl (hread_m ()) ?_
                clear heb3
                sym =>
                  fsteps
                  ftactic =>
                    refine ba_read_u32_step hRead rfl hprog_fit hlb1
                      (w' := miterWidth progBytes) rfl (hread_m ()) ?_
                    clear hlb1 hread_m
                    sym =>
                      fstep; fstep; fstep; fstep; fstep
                      fstep; fstep; fstep; fstep
                      · fsteps; ftactic => exact hfail_col
                      · fstep; fstep; fstep; fstep; fstep
                        fstep; fstep; fstep; fstep
                        · fsteps; ftactic => exact hfail_col
                        · fstep; fstep; fstep; fstep
                          fstep; fstep; fstep; fstep
                          · fsteps; ftactic => exact hfail_col
                          · fstep
                            ftactic =>
                              rename_i hc1 hc2
                              have hav_lt64 : avail < 2 ^ 64 :=
                                Nat.lt_of_le_of_lt (Nat.le_add_left avail workBase.toNat) hwb_fit
                              have haig_ge_I1 := ba_haig_ge_I1 hdr'.num_atoms hdr'.aig_len hc1
                              have hM_le := ba_hM_le hdr'.num_atoms hdr'.aig_len haig_ge_I1 hc2
                              have hle_av := ba_hle_av avail
                                ((usedBb + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)) hav_lt64 hc
                              clear hc1 hc2 hc
                              rw [ba_avail_sub_bv avail
                                ((usedBb + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)) hav_lt64 hle_av]
                              have hlhs_32 : miterLhsNode progBytes < 2 ^ 32 := by
                                unfold miterLhsNode; exact u32At_lt progBytes _
                              have hrhs_32 : miterRhsNode progBytes < 2 ^ 32 := by
                                unfold miterRhsNode; exact u32At_lt progBytes _
                              have hlhs_bv_lt :
                                  (BitVec.ofNat 32 (miterLhsNode progBytes)).toNat < so'.length :=
                                by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlhs_32,
                                     hinv'.ws_ok.so_len, hinv'.nn_eq]
                                   exact hlhs_lt_nn
                              have hrhs_bv_lt :
                                  (BitVec.ofNat 32 (miterRhsNode progBytes)).toNat < so'.length :=
                                by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrhs_32,
                                     hinv'.ws_ok.so_len, hinv'.nn_eq]
                                   exact hrhs_lt_nn
                              sym =>
                                fsteps
                                · ftactic => exact hfail_col
                                · ftactic =>
                                    clear hfail_col hm_hs
                                    refine ba_fill_olit_step hFill hcfg_wb hcfg_av hoom' hinv'
                                      hlhs_lt_nn hrhs_lt_nn hw128 hga hgb hprog_eq hwc_ge hcap_64
                                      hwb_fit hmax_nat hmax_le hub_le_max hwb_def hav_def
                                      haig_ge_I1 hM_le hle_av
                                      (by rwa [Nat.mod_eq_of_lt (Nat.lt_trans
                                        (Nat.mod_lt _ (by decide))
                                        (by decide : 2 ^ 32 < 2 ^ 64))] at hc)
                                      rfl rfl
                                      (by dsimp only [Arg.val, Prod.fst, Prod.snd]
                                          exact ba_getElem_eq_getD so' _ _ rfl)
                                      (by dsimp only [Arg.val, Prod.fst, Prod.snd]
                                          exact ba_getElem_eq_getD so' _ _ rfl)
                                      rfl hm2_hold fun arAig olit1 aigP0 olitP0 M0 I0 A0 O0
                                        arWork arAvail m3 ha4 ha5 hrep hM hI hA hO
                                        hunsat hcol hm3 => ?_
                                    clear hc hm2_hold hlhs_32 hrhs_32 hlhs_bv_lt hrhs_bv_lt
                                    rw [show (~~~(7#64) : BitVec 64) =
                                      18446744073709551608#64 from rfl] at *
                                    sym =>
                                      fsteps
                                      ftactic =>
                                        refine ba_arisca_solve_step hArisca hp rfl rfl rfl
                                          ha4 ha5 hrep hM hI hA hO hunsat hlen_cap hcol hQ
                                          (by dsimp only [baRtail, Arg.val, Prod.fst, Prod.snd] at *
                                              simp only [BitVec.ofNat_eq_ofNat] at *
                                              try rw [hinv'.ws_ok.hdr_aig] at *
                                              try rw [hcfg_wb]
                                              framecalc [-FC.region_open])
                                          (fun _ _ h => by
                                            dsimp only [wp, vals, Arg.val, Prod.fst, Prod.snd]
                                            exact h)

/-- FrameCalc WP soundness proof for `bv_solve_bytes_arisca` against
`bvSolveBytesAriscaSpec`. -/
public theorem bv_solve_bytes_arisca_wp (Γ : Env)
    (hValidate : Γ.Has "bv_validate" bvValidateSpec)
    (hCheck : Γ.Has "bv_check_miter_root" bvCheckMiterRootSpec)
    (hRetry : Γ.Has "bv_eval_miter_with_retry" bvEvalMiterWithRetrySpec)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hFill : Γ.Has "bv_fill_miter_olit" bvFillMiterOlitSpec)
    (hArisca : Γ.Has "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec) :
    bvSolveBytesAriscaSpec.Le (Func.wp Γ bv_solve_bytes_arisca_body) := by
  rintro ⟨progPtr, _progLen, vmCtx, fuel, workPtr, workCap, ⟨⟩⟩ mem Q X
    ⟨progBytes, memBase, memLen, memCap, R, hplen, hwmem, hQ⟩
  obtain ⟨hlen_cap, hm⟩ := wasmMemInv_split_host hwmem
  let Rw := R ⋆ wasmHostFrame vmCtx memBase memLen memCap
  have hm_rw : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rw) mem := by
    dsimp only [Rw]; exact sep_ac hm
  have hret0 : ∀ m', (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rw) m' →
      Q (0#64, ()) m' := fun m' hm' => hQ 0#64 m' (fun h => absurd h (by decide))
    ⟨memLen, le_refl _, wasmMemInv_pack_host hlen_cap (by dsimp only [Rw] at hm'; exact sep_ac hm')⟩
  unfold Func.wp bv_solve_bytes_arisca_body
  sym =>
    fstep; fstep
    · fsteps; ftactic => exact hret0 mem hm_rw
    · fstep; fstep
      · fsteps; ftactic => exact hret0 mem hm_rw
      · fstep; fstep
        · fsteps; ftactic => exact hret0 mem hm_rw
        · fstep
          ftactic =>
            rename_i hc_p0 hc_v0; clear hc_p0 hc_v0 hc
            rw [u64max_sub_bv progPtr]
          fstep; fstep
          · fsteps; ftactic => exact hret0 mem hm_rw
          · fstep
            ftactic =>
              have hprog_fit : progPtr.toNat + progBytes.length < 2 ^ 64 := by
                have hp := progPtr.isLt
                have hsub : 2 ^ 64 - 1 - progPtr.toNat < 2 ^ 64 := by
                  generalize (2 ^ 64 : Nat) = M at *; c0_grind
                rw [Nat.mod_eq_of_lt hsub, hplen] at hc
                generalize (2 ^ 64 : Nat) = M at hp hc ⊢; c0_grind
              clear hc; rw [u64max_sub_bv workPtr]
            fstep; fstep
            · fsteps; ftactic => exact hret0 mem hm_rw
            · fstep; fstep; fstep
              ftactic =>
                have hwc_fit : workPtr.toNat + workCap.toNat < 2 ^ 64 := by
                  have hw := workPtr.isLt
                  have hsub : 2 ^ 64 - 1 - workPtr.toNat < 2 ^ 64 := by
                    generalize (2 ^ 64 : Nat) = M at *; c0_grind
                  rw [Nat.mod_eq_of_lt hsub] at hc
                  generalize (2 ^ 64 : Nat) = M at hw hc ⊢; c0_grind
                clear hc; rw [ba_pad_bv workPtr]
              fsteps
              · ftactic => exact hret0 mem hm_rw
              · ftactic =>
                  have hcap_64 : workCap.toNat ≤ 2 ^ 64 := Nat.le_of_lt workCap.isLt
                  have hlt8 : (8 - workPtr.toNat % 8) % 8 < 8 := Nat.mod_lt _ (by decide)
                  have hlt128 : (8 - workPtr.toNat % 8) % 8 + 128 < 2 ^ 64 :=
                    Nat.lt_trans (Nat.add_lt_add_right hlt8 128) (by decide)
                  simp only [BitVec.reduceToNat] at hc
                  rw [Nat.mod_eq_of_lt hlt128] at hc
                  have hwc_ge : (8 - workPtr.toNat % 8) % 8 + 128 ≤ workCap.toNat :=
                    Nat.le_of_not_lt hc
                  clear hc hlt128
                  obtain ⟨hwb_toNat, hav_bv⟩ := ba_pad_facts workPtr workCap hwc_fit hwc_ge
                  let padNat := (8 - workPtr.toNat % 8) % 8
                  let workBase := workPtr + BitVec.ofNat 64 padNat
                  let avail := workCap.toNat - padNat
                  have hwb_fit : workBase.toNat + avail < 2 ^ 64 := by
                    dsimp only [workBase]; rw [hwb_toNat]; c0_grind
                  have hm_pad := ba_split_pad (by c0_grind : padNat ≤ workCap.toNat) hcap_64 hm_rw
                  rw [hav_bv]
                  refine wp_call_of_spec _ _ (hValidate _ _ _ _ ?_)
                  refine ⟨progBytes, region workBase avail ⋆ region workPtr padNat ⋆ Rw,
                    hplen, sep_ac hm_pad, fun rVal hrVal => ?_⟩
                  sym =>
                    fsteps
                    · ftactic =>
                        obtain ⟨_, _, hv⟩ := hrVal.mp hc; clear hc
                        obtain ⟨vars, cwords, nodes, prog, hp⟩ := validBVP1_parse hv
                        refine wp_call_of_spec _ _ (hCheck _ _ _ _ ?_)
                        refine ⟨progBytes, region workBase avail ⋆ region workPtr padNat ⋆ Rw,
                          hv, hprog_fit, sep_ac hm_pad, fun rMit hrMit => ?_⟩
                        let maxBb := BitVec.ofNat 64 avail >>> (2 : Nat)
                        have hmax_nat : maxBb.toNat = avail / 4 := by
                          dsimp only [maxBb]
                          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by c0_grind : avail < 2 ^ 64),
                            Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 from rfl]
                        have hmax_le : maxBb.toNat ≤ avail := by rw [hmax_nat]; c0_grind
                        sym =>
                          fsteps
                          · ftactic =>
                              clear hc
                              exact hret0 mem (ba_restore_pad (by c0_grind) hcap_64 hm_pad)
                          · ftactic =>
                              rename_i hc_mit
                              obtain ⟨heq_lt_r, _, hlhs_lt, _, hlhs_lt_nn, hrhs_lt_nn,
                                  _, hw128, lhsExpr, rhsExpr, hga, hgb, hprog_eq⟩ :=
                                parsedBVP1_miter_inv hp (hrMit.mp hc_mit)
                              clear hc_mit hc
                              refine wp_call_of_spec _ _ (hRetry _ _ _ _ ?_)
                              refine ⟨progBytes, vars, cwords, nodes, prog,
                                region (workBase + maxBb) (avail - maxBb.toNat) ⋆
                                  region workPtr padNat ⋆ Rw,
                                hp, hprog_fit,
                                Nat.lt_of_le_of_lt (Nat.add_le_add_left hmax_le _) hwb_fit,
                                ba_hm_max_split hmax_le (by c0_grind) hm_pad,
                                fun usedBb m2 => ⟨?_, ?_⟩⟩
                              · rintro rfl hm2_rej
                                dsimp only [vals, Arg.val, Prod.fst, Prod.snd] at hm2_rej
                                rw [show workPtr + BitVec.ofNat 64 padNat = workBase from rfl,
                                  show (BitVec.ofNat 64 avail >>> OfNat.ofNat 2) = maxBb
                                    from rfl] at hm2_rej
                                sym =>
                                  fsteps
                                  ftactic =>
                                    try clear hc
                                    exact hret0 m2 (ba_collapse_maxbb_reject
                                      (workBase := workBase) rfl hmax_le (by c0_grind) rfl hcap_64
                                      (sep_ac hm2_rej))
                              · intro hub_ne0 hub_128 hub_le_max cfg hdr' g' ab so' aw' ht' lp'
                                  hcfg_wb hcfg_av hoom' hinv' hm2
                                dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
                                  at hcfg_wb hcfg_av hinv' hm2
                                have hm2_in : (bytes progPtr progBytes ⋆
                                    bvBlastMem cfg hdr' ab so' aw' ht' lp' ⋆
                                    region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
                                    region (workBase + maxBb) (avail - maxBb.toNat) ⋆
                                    region workPtr padNat ⋆
                                    (R ⋆ wasmHostFrame vmCtx memBase memLen memCap)) m2 := by
                                  dsimp only [Rw] at hm2
                                  rw [show workPtr + BitVec.ofNat 64 padNat = workBase from rfl,
                                    show (BitVec.ofNat 64 avail >>> OfNat.ofNat 2) = maxBb
                                      from rfl] at hm2
                                  exact sep_ac hm2
                                clear hm2 hm_pad hm_rw hm
                                sym =>
                                  fstep; fstep
                                  ftactic =>
                                    clear hc hub_ne0 hub_128
                                    exact ba_post_retry_wp hRead hFill
                                      hArisca hp hinv' hoom' hcfg_wb hcfg_av heq_lt_r hlhs_lt
                                      hlhs_lt_nn hrhs_lt_nn hw128 hga hgb hprog_eq hprog_fit
                                      hwc_ge hcap_64 hwb_fit hmax_nat hmax_le hub_le_max hlen_cap
                                      rfl rfl hm2_in hQ
                          · ftactic =>
                              clear hc
                              exact hret0 mem (ba_restore_pad (by c0_grind) hcap_64 hm_pad)
                    · ftactic =>
                        clear hc
                        exact hret0 mem (ba_restore_pad (by c0_grind) hcap_64 hm_pad)

end LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
