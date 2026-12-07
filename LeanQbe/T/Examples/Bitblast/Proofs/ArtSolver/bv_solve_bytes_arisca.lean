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
import LeanQbe.T.Examples.Arisca.Proofs.Module.Basic
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# WP Soundness Proof for `bv_solve_bytes_arisca` (`Proofs.ArtSolver.bv_solve_bytes_arisca`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_solve_bytes_arisca` against
`bvSolveBytesAriscaSpec` (`set_option framecalc.check true`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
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

/-! ## 1. Local Memory / `WasmMemInv` Framing & Bridge Helpers -/

private def wasmHostFrame (vmCtx memBase memLen memCap : BitVec 64) : Mem 64 → Prop :=
  cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆ cell64 (vmCtx + 16#64) memCap ⋆
    region memBase memCap.toNat

private theorem wasmMemInv_split_host {vmCtx memBase memLen memCap : BitVec 64}
    {Rhost : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmMemInv true vmCtx memBase memLen memCap Rhost mem) :
    memLen.toNat ≤ memCap.toNat ∧ (Rhost ⋆ wasmHostFrame vmCtx memBase memLen memCap) mem := by
  refine ⟨hm.1, ?_⟩
  unfold WasmMemInv at hm
  simp only [↓reduceIte] at hm
  unfold wasmHostFrame
  exact sep_ac hm.2

private theorem wasmMemInv_pack_host {vmCtx memBase memLen memCap : BitVec 64}
    {Rhost : Mem 64 → Prop} {mem : Mem 64} (hle : memLen.toNat ≤ memCap.toNat)
    (hm : (Rhost ⋆ wasmHostFrame vmCtx memBase memLen memCap) mem) :
    WasmMemInv true vmCtx memBase memLen memCap Rhost mem := by
  refine ⟨hle, ?_⟩
  unfold wasmHostFrame at hm
  exact sep_ac hm

private theorem ba_bv32_mul4_add_eq (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4 = base + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hi := idx.isLt
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : idx.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : idx.toNat * 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * idx.toNat < 2 ^ 64)]
  omega

private theorem ba_load_array32_mul4 {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m) :
    loadVal m i32 (base + idx.setWidth 64 * 4) = some (xs.getD idx.toNat 0#32) := by
  rw [ba_bv32_mul4_add_eq]
  have hr := loadVal_array (t := i32) (by decide) hi hm
  simpa [Ty.bytes, Ty.size, list_getD_eq_getElem xs 0#32 hi] using hr

private theorem ba_blast_focus_so_fc {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hso : hdr.slice_off_ptr = cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes))
    (hm : (bvBlastMem cfg hdr ab so aw ht lp ⋆ R) m) :
    (array (t := i32) hdr.slice_off_ptr so ⋆
      (bvHdrMem cfg.work_base hdr ⋆
        array (t := i32) (cfg.work_base + 128) ab ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
          (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
          (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
        array64 cfg.aig_ptr aw ⋆
        array (t := i32) cfg.ht_ptr ht ⋆
        array (t := i32) cfg.lits_ptr lp ⋆
        region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
          (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆ R)) m := by
  rw [bvBlastMem_so_focus] at hm
  rw [hso]
  exact sep_ac hm

private theorem ba_blast_focus_hdr_fc {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bvBlastMem cfg hdr ab so aw ht lp ⋆ R) m) :
    (bvHdrMem cfg.work_base hdr ⋆
      (array (t := i32) (cfg.work_base + 128) ab ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
          (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
        array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
          (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
        array64 cfg.aig_ptr aw ⋆
        array (t := i32) cfg.ht_ptr ht ⋆
        array (t := i32) cfg.lits_ptr lp ⋆
        region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
          (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆ R)) m := by
  rw [bvBlastMem_hdr_left] at hm
  exact sep_ac hm

private theorem ba_split_pad {P R : Mem 64 → Prop} {workPtr : BitVec 64}
    {workCapNat padNat : Nat} {m : Mem 64} (hpad : padNat ≤ workCapNat)
    (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hm : (P ⋆ region workPtr workCapNat ⋆ R) m) :
    (P ⋆ (region (workPtr + BitVec.ofNat 64 padNat) (workCapNat - padNat) ⋆
      region workPtr padNat) ⋆ R) m := by
  have h1 : (region workPtr workCapNat ⋆ (P ⋆ R)) m := sep_ac hm
  have h2 := sep_mono (fun _ hx => region_split_at hpad hcap_64 hx) h1
  exact sep_ac h2

private theorem ba_restore_pad {P R : Mem 64 → Prop} {workPtr : BitVec 64}
    {workCapNat padNat : Nat} {m : Mem 64} (hpad : padNat ≤ workCapNat)
    (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hm : (P ⋆ (region (workPtr + BitVec.ofNat 64 padNat) (workCapNat - padNat) ⋆
      region workPtr padNat) ⋆ R) m) :
    (P ⋆ region workPtr workCapNat ⋆ R) m := by
  have h1 : ((region workPtr padNat ⋆
      region (workPtr + BitVec.ofNat 64 padNat) (workCapNat - padNat)) ⋆ (P ⋆ R)) m := sep_ac hm
  have h2 := sep_mono (fun _ hx => region_join_at hpad hcap_64 hx) h1
  exact sep_ac h2

private theorem ba_collapse_maxbb_reject {P R : Mem 64 → Prop}
    {workPtr workBase maxBb : BitVec 64} {avail padNat workCapNat : Nat} {m : Mem 64}
    (hwb : workBase = workPtr + BitVec.ofNat 64 padNat)
    (hmax_le : maxBb.toNat ≤ avail) (hpad : padNat ≤ workCapNat) (hav : avail = workCapNat - padNat)
    (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hm : (P ⋆ region workBase maxBb.toNat ⋆
      region (workBase + maxBb) (avail - maxBb.toNat) ⋆ region workPtr padNat ⋆ R) m) :
    (P ⋆ region workPtr workCapNat ⋆ R) m := by
  have hmbv : workBase + maxBb = workBase + BitVec.ofNat 64 maxBb.toNat := by
    simp [BitVec.ofNat_toNat]
  have h1 : ((region workBase maxBb.toNat ⋆
      region (workBase + BitVec.ofNat 64 maxBb.toNat) (avail - maxBb.toNat)) ⋆
      (P ⋆ region workPtr padNat ⋆ R)) m := by
    rw [← hmbv]; exact sep_ac hm
  have h2 : (region workBase avail ⋆ (P ⋆ region workPtr padNat ⋆ R)) m :=
    sep_mono (fun _ hx => region_join_at hmax_le (by omega) hx) h1
  have h3 : ((region workPtr padNat ⋆
      region (workPtr + BitVec.ofNat 64 padNat) (workCapNat - padNat)) ⋆ (P ⋆ R)) m := by
    rw [← hav, ← hwb]; exact sep_ac h2
  exact sep_ac (sep_mono (fun _ hx => region_join_at hpad hcap_64 hx) h3)

private theorem ba_nodesOff_eq (nv nc : BitVec 32) :
    (8#64 + (nv.setWidth 64 <<< (1 : Nat)) + nc.setWidth 64).toNat =
      nodesOff nv.toNat nc.toNat := by
  unfold nodesOff
  have h1 : (nv.setWidth 64).toNat = nv.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := nv.isLt; omega)]
  have h2 : (nc.setWidth 64).toNat = nc.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := nc.isLt; omega)]
  have hsh : (nv.setWidth 64 <<< (1 : Nat)).toNat = 2 * nv.toNat := by
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mod_eq_of_lt (by have := nv.isLt; omega)]
    omega
  rw [BitVec.toNat_add, BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, hsh, h2,
    Nat.mod_eq_of_lt (by have := nv.isLt; omega),
    Nat.mod_eq_of_lt (by have := nv.isLt; have := nc.isLt; omega)]

private theorem ba_nodeWord_eq (nv nc idx : BitVec 32) :
    ((8#64 + (nv.setWidth 64 <<< (1 : Nat)) + nc.setWidth 64) +
      idx.setWidth 64 * 5#64).toNat = nodesOff nv.toNat nc.toNat + 5 * idx.toNat := by
  have hi : (idx.setWidth 64).toNat = idx.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := idx.isLt; omega)]
  have h5 : (idx.setWidth 64 * 5#64).toNat = 5 * idx.toNat := by
    rw [BitVec.toNat_mul, hi, show (5#64 : BitVec 64).toNat = 5 from rfl,
      Nat.mod_eq_of_lt (by have := idx.isLt; omega)]
    omega
  rw [BitVec.toNat_add, ba_nodesOff_eq, h5, Nat.mod_eq_of_lt
    (by unfold nodesOff; have := nv.isLt; have := nc.isLt; have := idx.isLt; omega)]

private theorem ba_nodeWord_eq' (nv nc idx : BitVec 32) :
    (((8 : BitVec 64) + (nv.setWidth 64 <<< (OfNat.ofNat 1 : Nat)) + nc.setWidth 64) +
      idx.setWidth 64 * (5 : BitVec 64)).toNat = nodesOff nv.toNat nc.toNat + 5 * idx.toNat :=
  ba_nodeWord_eq nv nc idx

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
    rw [hlsA]; simp [litsSlice, List.length_take, List.length_drop]; omega
  have hlenB : lsB.length = ew := by
    rw [hlsB]; simp [litsSlice, List.length_take, List.length_drop]; omega
  refine ariscaAigOfBitblast_arraysRep g (lsA ++ lsB) (aigAll.take aigLen) olitBuf
    (by rw [List.length_take_of_le hcap, hlen]) (by simp [hol_len, hlenA, hlenB]; omega) ?_ ?_
  · intro j hj
    have hg := hwm.gate_eq j hj
    have hidx : g.A + 1 + j < aigLen := by omega
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_take_of_le hcap]; omega),
      Option.getD_some, List.getElem_take, hg]
    unfold packAigGate
    have hof : ∀ x : UInt32, x.toBitVec.setWidth 64 = BitVec.ofNat 64 x.toNat := by
      intro x; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl
    rw [hof, hof]
  · intro j hj
    have hj' : j < 2 * ew := by
      have hj0 := hj
      rw [List.length_append, hlenA, hlenB] at hj0
      omega
    by_cases hlt : j < ew
    · have hm := (hmatch j hlt).1
      rw [hm]
      have hget : (lsA ++ lsB)[j]'hj = UInt32.ofBitVec (litsPool.getD (lhsOff + j) 0#32) := by
        rw [List.getElem_append_left (by omega : j < lsA.length)]
        have helem : lsA[j]'(by omega) = UInt32.ofBitVec (litsPool.getD (lhsOff + j) 0#32) := by
          subst hlsA
          simp only [litsSlice, List.getElem_map, List.getElem_take, List.getElem_drop,
            List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : lhsOff + j < litsPool.length),
            Option.getD_some]
        exact helem
      rw [hget]; rfl
    · have hk : j - ew < ew := by omega
      have hm := (hmatch (j - ew) hk).2
      rw [show ew + (j - ew) = j by omega] at hm
      rw [hm]
      have hget : (lsA ++ lsB)[j]'hj =
          UInt32.ofBitVec (litsPool.getD (rhsOff + (j - ew)) 0#32) := by
        rw [List.getElem_append_right (by omega : lsA.length ≤ j)]
        have helem : lsB[j - lsA.length]'(by omega) =
            UInt32.ofBitVec (litsPool.getD (rhsOff + (j - ew)) 0#32) := by
          subst hlsB
          simp only [hlenA, litsSlice, List.getElem_map, List.getElem_take, List.getElem_drop,
            List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : rhsOff + (j - ew) < litsPool.length),
            Option.getD_some]
        exact helem
      rw [hget]; rfl

private theorem ba_join_two_regions {p q : BitVec 64} {k n : Nat}
    (hk : k ≤ n) (hn : n ≤ 2 ^ 64) (hq : q = p + BitVec.ofNat 64 k)
    {m : Mem 64} (hm : (region p k ⋆ region q (n - k)) m) :
    region p n m := by
  subst hq
  exact region_join_at (base := p) (n := n) (k := k) hk hn hm

private theorem ba_blast_to_arisca_mem {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {workPtr workBase usedBb maxBb descPtr olitPtr arWork : BitVec 64}
    {avail padNat workCapNat arAvail ew aigLen : Nat}
    {progPtr : BitVec 64} {progBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (_hok : BVWorkspaceOk cfg hdr ab so aw ht lp)
    (hused_le : usedBb.toNat ≤ maxBb.toNat) (hmax_le : maxBb.toNat ≤ avail)
    (hbb_aligned : usedBb.toNat ≤ (((usedBb + 7#64) &&& ~~~7#64).toNat))
    (halign_le : (((usedBb + 7#64) &&& ~~~7#64).toNat) + (32 + 8 * ew) ≤ avail)
    (hdesc_eq : descPtr = workBase + BitVec.ofNat 64 (((usedBb + 7#64) &&& ~~~7#64).toNat))
    (holit_eq : olitPtr = descPtr + 32#64)
    (har_eq : arWork = descPtr + BitVec.ofNat 64 (32 + 8 * ew))
    (har_avail : arAvail = avail - (((usedBb + 7#64) &&& ~~~7#64).toNat) - (32 + 8 * ew))
    (haig_le : aigLen ≤ aw.length) (hew : ew ≤ 128) (_hcap_64 : workCapNat ≤ 2 ^ 64)
    (hav_eq : avail = workCapNat - padNat) (hpad : padNat ≤ workCapNat)
    (hwb_fit : workBase.toNat + avail < 2 ^ 64)
    (hm : (bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
      region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
      region (workBase + maxBb) (avail - maxBb.toNat) ⋆
      region workPtr padNat ⋆ R) m) :
    ∃ (olit0 : List (BitVec 32)) (aigPtr0 olitPtr0 : BitVec 64) (M0 I0 A0 O0 : BitVec 32),
      olit0.length = 2 * ew ∧
      (array (t := i32) olitPtr olit0 ⋆ array (t := i32) cfg.lits_ptr lp ⋆
        arAigDescMem descPtr aigPtr0 olitPtr0 M0 I0 A0 O0 ⋆
        array64 cfg.aig_ptr (aw.take aigLen) ⋆
        region arWork arAvail ⋆
        (array64 (cfg.aig_ptr + BitVec.ofNat 64 (8 * aigLen)) (aw.drop aigLen) ⋆
          region (workBase + usedBb) ((((usedBb + 7#64) &&& ~~~7#64).toNat) - usedBb.toNat) ⋆
          bvHdrMem cfg.work_base hdr ⋆
          array (t := i32) (cfg.work_base + 128) ab ⋆
          region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
            (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
          array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
          region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
            (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
          array (t := i32) cfg.ht_ptr ht ⋆
          region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
            (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆
          region workPtr padNat ⋆ bytes progPtr progBytes ⋆ R)) m := by
  let bbAligned := (((usedBb + 7#64) &&& ~~~7#64).toNat)
  have hmbv : workBase + maxBb = workBase + BitVec.ofNat 64 maxBb.toNat := by
    simp [BitVec.ofNat_toNat]
  have hubv : workBase + usedBb = workBase + BitVec.ofNat 64 usedBb.toNat := by
    simp [BitVec.ofNat_toNat]
  have hm1 : (region (workBase + usedBb) (avail - usedBb.toNat) ⋆
      (bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
        region workPtr padNat ⋆ R)) m := by
    have hrot : ((region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
        region (workBase + maxBb) ((avail - usedBb.toNat) - (maxBb.toNat - usedBb.toNat))) ⋆
        (bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
          region workPtr padNat ⋆ R)) m := by
      rw [show (avail - usedBb.toNat) - (maxBb.toNat - usedBb.toNat) = avail - maxBb.toNat by omega]
      exact sep_ac hm
    have hsub : workBase + maxBb =
        (workBase + usedBb) + BitVec.ofNat 64 (maxBb.toNat - usedBb.toNat) := by
      rw [hmbv, hubv, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hused_le]
    exact sep_mono (fun _ hx => ba_join_two_regions (by omega) (by omega) hsub hx) hrot
  have hm2 : ((region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
      region descPtr (avail - bbAligned)) ⋆
      (bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
        region workPtr padNat ⋆ R)) m := by
    have hsp := sep_mono (fun _ hx =>
      region_split_at (base := workBase + usedBb) (n := avail - usedBb.toNat)
        (k := bbAligned - usedBb.toNat) (by omega) (by omega) hx) hm1
    have hdp : workBase + usedBb + BitVec.ofNat 64 (bbAligned - usedBb.toNat) = descPtr := by
      rw [hdesc_eq, hubv, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hbb_aligned]
    rw [hdp, show avail - usedBb.toNat - (bbAligned - usedBb.toNat) = avail - bbAligned by omega]
      at hsp
    exact hsp
  have hm3 : ((region descPtr 32 ⋆ region olitPtr (8 * ew) ⋆ region arWork arAvail) ⋆
      (region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
        region workPtr padNat ⋆ R)) m := by
    have h3eq := Arisca.Proofs.Module.region_split3 descPtr olitPtr arWork
      (n := avail - bbAligned) (n1 := 32) (n2 := 8 * ew) (n3 := arAvail)
      holit_eq.symm har_eq.symm (by omega) (by omega)
    have hm2' : (region descPtr (avail - bbAligned) ⋆
        (region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
          bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
          region workPtr padNat ⋆ R)) m := sep_ac hm2
    rw [h3eq] at hm2'
    exact hm2'
  obtain ⟨m_d, m_rest1, hu1, hd1, hd_reg, hrest1⟩ :=
    sep_iff.mp (sep_ac hm3 : (region descPtr 32 ⋆
      (region olitPtr (8 * ew) ⋆ region arWork arAvail ⋆
        region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
        region workPtr padNat ⋆ R)) m)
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
  exact sep_ac hm5

private theorem ba_collapse_after_arisca {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {olit1 : List (BitVec 32)}
    {workPtr workBase usedBb descPtr olitPtr arWork aigPtr1 olitPtr1 : BitVec 64}
    {M1 I1 A1 O1 : BitVec 32}
    {avail padNat workCapNat arAvail ew aigLen : Nat}
    {progPtr : BitVec 64} {progBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr ab so aw ht lp)
    (hwb : cfg.work_base = workBase) (hav : cfg.avail = usedBb.toNat)
    (hwb_eq : workBase = workPtr + BitVec.ofNat 64 padNat)
    (hused_le : usedBb.toNat ≤ avail)
    (hbb_aligned : usedBb.toNat ≤ (((usedBb + 7#64) &&& ~~~7#64).toNat))
    (halign_le : (((usedBb + 7#64) &&& ~~~7#64).toNat) + (32 + 8 * ew) ≤ avail)
    (hdesc_eq : descPtr = workBase + BitVec.ofNat 64 (((usedBb + 7#64) &&& ~~~7#64).toNat))
    (holit_eq : olitPtr = descPtr + 32#64)
    (har_eq : arWork = descPtr + BitVec.ofNat 64 (32 + 8 * ew))
    (har_avail : arAvail = avail - (((usedBb + 7#64) &&& ~~~7#64).toNat) - (32 + 8 * ew))
    (haig_le : aigLen ≤ aw.length) (hew : ew ≤ 128) (hol_len : olit1.length = 2 * ew)
    (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hav_eq : avail = workCapNat - padNat) (hpad : padNat ≤ workCapNat)
    (hwb_fit : workBase.toNat + avail < 2 ^ 64)
    (hm : (arAigDescMem descPtr aigPtr1 olitPtr1 M1 I1 A1 O1 ⋆
      array64 cfg.aig_ptr (aw.take aigLen) ⋆
      array (t := i32) olitPtr olit1 ⋆
      region arWork arAvail ⋆
      (array64 (cfg.aig_ptr + BitVec.ofNat 64 (8 * aigLen)) (aw.drop aigLen) ⋆
        region (workBase + usedBb) ((((usedBb + 7#64) &&& ~~~7#64).toNat) - usedBb.toNat) ⋆
        bvHdrMem cfg.work_base hdr ⋆
        array (t := i32) (cfg.work_base + 128) ab ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
          (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
        array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
          (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
        array (t := i32) cfg.ht_ptr ht ⋆
        region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
          (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆
        region workPtr padNat ⋆ bytes progPtr progBytes ⋆ R) ⋆
      array (t := i32) cfg.lits_ptr lp) m) :
    (bytes progPtr progBytes ⋆ region workPtr workCapNat ⋆ R) m := by
  let bbAligned := (((usedBb + 7#64) &&& ~~~7#64).toNat)
  have hubv : workBase + usedBb = workBase + BitVec.ofNat 64 usedBb.toNat := by
    simp [BitVec.ofNat_toNat]
  have hm_aig : (array64 cfg.aig_ptr aw ⋆
      (arAigDescMem descPtr aigPtr1 olitPtr1 M1 I1 A1 O1 ⋆
        array (t := i32) olitPtr olit1 ⋆ region arWork arAvail ⋆
        region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        bvHdrMem cfg.work_base hdr ⋆
        array (t := i32) (cfg.work_base + 128) ab ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
          (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
        array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
          (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
        array (t := i32) cfg.ht_ptr ht ⋆
        array (t := i32) cfg.lits_ptr lp ⋆
        region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
          (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆
        region workPtr padNat ⋆ bytes progPtr progBytes ⋆ R)) m := by
    have h0 : ((array64 cfg.aig_ptr (aw.take aigLen) ⋆
        array64 (cfg.aig_ptr + BitVec.ofNat 64 (8 * aigLen)) (aw.drop aigLen)) ⋆
        (arAigDescMem descPtr aigPtr1 olitPtr1 M1 I1 A1 O1 ⋆
          array (t := i32) olitPtr olit1 ⋆ region arWork arAvail ⋆
          region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
          bvHdrMem cfg.work_base hdr ⋆
          array (t := i32) (cfg.work_base + 128) ab ⋆
          region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
            (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
          array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
          region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
            (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
          array (t := i32) cfg.ht_ptr ht ⋆
          array (t := i32) cfg.lits_ptr lp ⋆
          region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
            (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆
          region workPtr padNat ⋆ bytes progPtr progBytes ⋆ R)) m := by
      dsimp only [bbAligned]; exact sep_ac hm
    exact sep_mono (fun _ hx => array64_join_take_drop haig_le hx) h0
  have hm_blast : (bvBlastMem cfg hdr ab so aw ht lp ⋆
      (arAigDescMem descPtr aigPtr1 olitPtr1 M1 I1 A1 O1 ⋆
        array (t := i32) olitPtr olit1 ⋆ region arWork arAvail ⋆
        region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        region workPtr padNat ⋆ bytes progPtr progBytes ⋆ R)) m := by
    unfold bvBlastMem; exact sep_ac hm_aig
  have hm_bb : (region workBase usedBb.toNat ⋆
      (arAigDescMem descPtr aigPtr1 olitPtr1 M1 I1 A1 O1 ⋆
        array (t := i32) olitPtr olit1 ⋆ region arWork arAvail ⋆
        region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        region workPtr padNat ⋆ bytes progPtr progBytes ⋆ R)) m :=
    sep_mono (fun _ hx => hwb ▸ hav ▸ bvBlastMem_to_region hok hx) hm_blast
  have hm_dreg : (region descPtr 32 ⋆
      (array (t := i32) olitPtr olit1 ⋆ region arWork arAvail ⋆
        region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        region workBase usedBb.toNat ⋆ region workPtr padNat ⋆
        bytes progPtr progBytes ⋆ R)) m :=
    sep_mono (fun _ hx => arAigDescMem_to_region hx) (sep_ac hm_bb)
  have hm_oreg : (region olitPtr (8 * ew) ⋆
      (region descPtr 32 ⋆ region arWork arAvail ⋆
        region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        region workBase usedBb.toNat ⋆ region workPtr padNat ⋆
        bytes progPtr progBytes ⋆ R)) m :=
    sep_mono (fun _ hx => array32_2ew_to_region hol_len hew hx) (sep_ac hm_dreg)
  have hm_tail : (region descPtr (avail - bbAligned) ⋆
      (region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        region workBase usedBb.toNat ⋆ region workPtr padNat ⋆
        bytes progPtr progBytes ⋆ R)) m := by
    have h3eq := Arisca.Proofs.Module.region_split3 descPtr olitPtr arWork
      (n := avail - bbAligned) (n1 := 32) (n2 := 8 * ew) (n3 := arAvail)
      holit_eq.symm har_eq.symm (by omega) (by omega)
    have h0 : ((region descPtr 32 ⋆ region olitPtr (8 * ew) ⋆ region arWork arAvail) ⋆
        (region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
          region workBase usedBb.toNat ⋆ region workPtr padNat ⋆
          bytes progPtr progBytes ⋆ R)) m := sep_ac hm_oreg
    rw [← h3eq] at h0
    exact h0
  have hm_used_tail : (region (workBase + usedBb) (avail - usedBb.toNat) ⋆
      (region workBase usedBb.toNat ⋆ region workPtr padNat ⋆
        bytes progPtr progBytes ⋆ R)) m := by
    have h0 : ((region (workBase + usedBb) (bbAligned - usedBb.toNat) ⋆
        region descPtr ((avail - usedBb.toNat) - (bbAligned - usedBb.toNat))) ⋆
        (region workBase usedBb.toNat ⋆ region workPtr padNat ⋆
          bytes progPtr progBytes ⋆ R)) m := by
      rw [show (avail - usedBb.toNat) - (bbAligned - usedBb.toNat) = avail - bbAligned by omega]
      exact sep_ac hm_tail
    have hdp : descPtr = workBase + usedBb + BitVec.ofNat 64 (bbAligned - usedBb.toNat) := by
      rw [hdesc_eq, hubv, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hbb_aligned]
    exact sep_mono (fun _ hx => ba_join_two_regions (by omega) (by omega) hdp hx) h0
  have hm_avail : (region workBase avail ⋆ (region workPtr padNat ⋆
      bytes progPtr progBytes ⋆ R)) m := by
    have h0 : ((region workBase usedBb.toNat ⋆
        region (workBase + BitVec.ofNat 64 usedBb.toNat) (avail - usedBb.toNat)) ⋆
        (region workPtr padNat ⋆ bytes progPtr progBytes ⋆ R)) m := by
      rw [← hubv]; exact sep_ac hm_used_tail
    exact sep_mono (fun _ hx => region_join_at hused_le (by omega) hx) h0
  have hm_work : (region workPtr workCapNat ⋆ (bytes progPtr progBytes ⋆ R)) m := by
    have h0 : ((region workPtr padNat ⋆
        region (workPtr + BitVec.ofNat 64 padNat) (workCapNat - padNat)) ⋆
        (bytes progPtr progBytes ⋆ R)) m := by
      rw [← hav_eq, ← hwb_eq]; exact sep_ac hm_avail
    exact sep_mono (fun _ hx => region_join_at hpad hcap_64 hx) h0
  exact sep_ac hm_work

/-! ## 2. `bv_solve_bytes_arisca_wp` -/

private theorem ba_read_word_fit {bs : List UInt8} {base kv : BitVec 64} {k w : Nat}
    (hb : base.toNat = w) (hkv : kv.toNat = k)
    (hk : 4 * (w + k + 1) ≤ bs.length) (hl : bs.length < 2 ^ 64) :
    (base + kv).toNat = w + k ∧ 4 * ((base + kv).toNat + 1) ≤ bs.length := by
  have h1 : (base + kv).toNat = w + k := by
    rw [BitVec.toNat_add, hb, hkv, Nat.mod_eq_of_lt (by omega)]
  exact ⟨h1, by rw [h1]; exact hk⟩

private theorem ba_arisca_dims {g : Bitblast.Ref.Aig} {I32 A32 : BitVec 32} {ew : Nat}
    (hI : I32.toNat = g.A) (hA : A32.toNat = g.nodes.size)
    (hM : g.A + g.nodes.size ≤ 0x3FFFFFF0) (hew : ew ≤ 128) :
    (I32 + A32).toNat = g.A + g.nodes.size ∧
    (2#32 * BitVec.ofNat 32 ew).toNat = 2 * ew := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_add, hI, hA, Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : ew < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 2 * ew < 2 ^ 32)]

private theorem ba_haig_ge_I1 (na al : BitVec 32)
    (h : ¬ (al.setWidth 64).toNat < (na.setWidth 64 + (1 : BitVec 64)).toNat) :
    na.toNat + 1 ≤ al.toNat := by
  have hna := na.isLt; have hal := al.isLt
  c0_bv_omega [h, hna, hal]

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
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hadd]; omega)), hadd]
  rw [show (1073741808 : BitVec 64).toNat = 0x3FFFFFF0 from rfl,
    show (1 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega : I32.toNat + 1 < 2 ^ 32),
    show (2 ^ 32 - (I32.toNat + 1) + al.toNat) % 2 ^ 32 = al.toNat - (I32.toNat + 1) by omega,
    Nat.mod_eq_of_lt (by omega)] at h
  rw [hsub]; omega

private theorem ba_hle_av (avail : Nat) (bbAlignedBv : BitVec 64) (hav : avail < 2 ^ 64)
    (h : ¬ (BitVec.ofNat 64 avail).toNat < bbAlignedBv.toNat) :
    bbAlignedBv.toNat ≤ avail := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav] at h; omega

private theorem ba_halign_le (avail ew : Nat) (bbAlignedBv : BitVec 64) (hav : avail < 2 ^ 64)
    (hle : bbAlignedBv.toNat ≤ avail) (hew : ew ≤ 128)
    (h : ¬ (2 ^ 64 - bbAlignedBv.toNat + avail) % 2 ^ 64 <
      ((32 : BitVec 64).toNat + (8 : BitVec 64).toNat * (ew % 2 ^ 32)) % 2 ^ 64) :
    bbAlignedBv.toNat + (32 + 8 * ew) ≤ avail := by
  rw [show (32 : BitVec 64).toNat = 32 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega : ew < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 + 8 * ew < 2 ^ 64),
    show (2 ^ 64 - bbAlignedBv.toNat + avail) % 2 ^ 64 = avail - bbAlignedBv.toNat by omega] at h
  omega

private theorem ba_u32_getElem_eq {so : List (BitVec 32)} {n : Nat}
    (hn : n < 2 ^ 32) (hlt : n < so.length) :
    so[((BitVec.ofNat 32 n).setWidth 64).toNat]'(by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
      exact hlt) = so.getD n 0#32 := by
  have h1 : ((BitVec.ofNat 32 n).setWidth 64).toNat = n := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  rw [← list_getD_eq_getElem so 0#32 hlt]
  congr 1

local macro "ba_call" h:term : tactic =>
  `(tactic| refine wp_call_of_spec _ _ ($h _ _ _ _ ?_) <;>
    try dsimp only [vals, Arg.val, Prod.fst, Prod.snd])

private theorem ba_pad_bv (workPtr : BitVec 64) :
    (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64))) &&& (7 : BitVec 64)) =
      BitVec.ofNat 64 ((8 - workPtr.toNat % 8) % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_pad8_eq, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by omega : (8 - workPtr.toNat % 8) % 8 < 2 ^ 64)).symm

private theorem ba_pad_facts (workPtr workCap : BitVec 64)
    (hwc_fit : workPtr.toNat + workCap.toNat < 2 ^ 64)
    (hnot : ¬ workCap.toNat <
      ((BitVec.ofNat 64 ((8 - workPtr.toNat % 8) % 8) + 128#64)).toNat) :
    let padNat := (8 - workPtr.toNat % 8) % 8
    padNat < 8 ∧
    padNat + 128 ≤ workCap.toNat ∧
    (workPtr + BitVec.ofNat 64 padNat).toNat = workPtr.toNat + padNat ∧
    workCap - BitVec.ofNat 64 padNat = BitVec.ofNat 64 (workCap.toNat - padNat) := by
  intro padNat
  have hpad_lt8 : padNat < 8 := by dsimp only [padNat]; omega
  have h128 : (BitVec.ofNat 64 padNat + 128#64).toNat = padNat + 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64),
      show (128#64 : BitVec 64).toNat = 128 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hwc_ge : padNat + 128 ≤ workCap.toNat := by rw [h128] at hnot; omega
  have hwb_toNat : (workPtr + BitVec.ofNat 64 padNat).toNat = workPtr.toNat + padNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hav_bv : workCap - BitVec.ofNat 64 padNat = BitVec.ofNat 64 (workCap.toNat - padNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64)]; omega)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hpad_lt8, hwc_ge, hwb_toNat, hav_bv⟩

private def baArTail (cfg : BVWorkspaceCfg) (hdr' : BVHdrState)
    (ab so' : List (BitVec 32)) (aw' : List (BitVec 64)) (ht' : List (BitVec 32))
    (workPtr workBase usedBb : BitVec 64) (padNat : Nat) (progPtr : BitVec 64)
    (progBytes : List UInt8) : Mem 64 → Prop :=
  array64 (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat))
    (aw'.drop hdr'.aig_len.toNat) ⋆
  region (workBase + usedBb) ((((usedBb + 7#64) &&& ~~~7#64).toNat) - usedBb.toNat) ⋆
  bvHdrMem cfg.work_base hdr' ⋆
  array (t := i32) (cfg.work_base + 128) ab ⋆
  region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
    (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
  array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so' ⋆
  region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
    (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
  array (t := i32) cfg.ht_ptr ht' ⋆
  region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap)) (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆
  region workPtr padNat ⋆ bytes progPtr progBytes

private theorem ba_collapse_after_arisca_wasm {cfg : BVWorkspaceCfg} {hdr' : BVHdrState}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' olit1 : List (BitVec 32)}
    {workPtr workBase usedBb descPtr olitPtr arWork : BitVec 64}
    {vmCtx memBase memCap memLen' : BitVec 64}
    {M32 I32 A32 O32 : BitVec 32}
    {avail padNat workCapNat arAvail ew aigLen : Nat}
    {progPtr : BitVec 64} {progBytes : List UInt8} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hok : BVWorkspaceOk cfg hdr' ab so' aw' ht' lp')
    (hwb : cfg.work_base = workBase) (hav : cfg.avail = usedBb.toNat)
    (hwb_eq : workBase = workPtr + BitVec.ofNat 64 padNat)
    (hused_le : usedBb.toNat ≤ avail)
    (hbb_aligned : usedBb.toNat ≤ (((usedBb + 7#64) &&& ~~~7#64).toNat))
    (halign_le : (((usedBb + 7#64) &&& ~~~7#64).toNat) + (32 + 8 * ew) ≤ avail)
    (hdesc_eq : descPtr = workBase + BitVec.ofNat 64 (((usedBb + 7#64) &&& ~~~7#64).toNat))
    (holit_eq : olitPtr = descPtr + 32#64)
    (har_eq : arWork = descPtr + BitVec.ofNat 64 (32 + 8 * ew))
    (har_avail : arAvail = avail - (((usedBb + 7#64) &&& ~~~7#64).toNat) - (32 + 8 * ew))
    (haig_le : aigLen ≤ aw'.length) (hlen_eq : hdr'.aig_len.toNat = aigLen)
    (hew : ew ≤ 128) (hol_len : olit1.length = 2 * ew)
    (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hav_eq : avail = workCapNat - padNat) (hpad : padNat ≤ workCapNat)
    (hwb_fit : workBase.toNat + avail < 2 ^ 64)
    (hwmem4 : WasmMemInv true vmCtx memBase memLen' memCap
      (arAigDescMem descPtr cfg.aig_ptr olitPtr M32 I32 A32 O32 ⋆
        array64 cfg.aig_ptr (aw'.take aigLen) ⋆ array (t := i32) olitPtr olit1 ⋆
        region arWork arAvail ⋆
        ((baArTail cfg hdr' ab so' aw' ht' workPtr workBase usedBb padNat progPtr
          progBytes ⋆ R) ⋆ array (t := i32) cfg.lits_ptr lp')) m4) :
    WasmMemInv true vmCtx memBase memLen' memCap
      (bytes progPtr progBytes ⋆ region workPtr workCapNat ⋆ R) m4 := by
  subst hlen_eq
  obtain ⟨hlen'_cap, hm4_sp⟩ := wasmMemInv_split_host hwmem4
  let Rw' := R ⋆ wasmHostFrame vmCtx memBase memLen' memCap
  have hm4_sp' : (arAigDescMem descPtr cfg.aig_ptr olitPtr M32 I32 A32 O32 ⋆
      array64 cfg.aig_ptr (aw'.take hdr'.aig_len.toNat) ⋆
      array (t := i32) olitPtr olit1 ⋆ region arWork arAvail ⋆
      (array64 (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat))
        (aw'.drop hdr'.aig_len.toNat) ⋆
        region (workBase + usedBb) ((((usedBb + 7#64) &&& ~~~7#64).toNat) - usedBb.toNat) ⋆
        bvHdrMem cfg.work_base hdr' ⋆ array (t := i32) (cfg.work_base + 128) ab ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
          (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
        array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so' ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
          (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
        array (t := i32) cfg.ht_ptr ht' ⋆
        region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
          (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆
        region workPtr padNat ⋆ bytes progPtr progBytes ⋆ Rw') ⋆
      array (t := i32) cfg.lits_ptr lp') m4 := by
    dsimp only [baArTail, Rw'] at hm4_sp ⊢; exact sep_ac hm4_sp
  have hm4_col := ba_collapse_after_arisca hok hwb hav hwb_eq hused_le hbb_aligned halign_le
    hdesc_eq holit_eq har_eq har_avail haig_le hew hol_len hcap_64 hav_eq hpad hwb_fit hm4_sp'
  refine wasmMemInv_pack_host hlen'_cap ?_
  dsimp only [Rw'] at hm4_col; exact sep_ac hm4_col

private theorem ba_hew_eq (progBytes : List UInt8) (hw128 : miterWidth progBytes ≤ 128) :
    (BitVec.ofNat 32 (u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
      5 * miterLhsNode progBytes + 1))).toNat = miterWidth progBytes := by
  rw [show u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
    5 * miterLhsNode progBytes + 1) = miterWidth progBytes from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : miterWidth progBytes < 2 ^ 32)]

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
      nCwords.setWidth 64 + (BitVec.ofNat 32 (miterLhsNode progBytes)).setWidth 64 * (5 : BitVec 64)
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
      (show (2 : BitVec 64).toNat = 2 from rfl) (by unfold nodesOff at *; omega) hprog_fit,
    ba_read_word_fit (bs := progBytes) hebase_idx
      (show (2 : BitVec 64).toNat = 2 from rfl) (by unfold nodesOff at *; omega) hprog_fit,
    ba_read_word_fit (bs := progBytes) hebase_idx
      (show (3 : BitVec 64).toNat = 3 from rfl) (by unfold nodesOff at *; omega) hprog_fit,
    ba_read_word_fit (bs := progBytes) hlbase_idx
      (show (1 : BitVec 64).toNat = 1 from rfl) (by unfold nodesOff at *; omega) hprog_fit⟩

private theorem ba_hm_max_split {workPtr workBase maxBb : BitVec 64}
    {avail padNat : Nat} {progPtr : BitVec 64} {progBytes : List UInt8}
    {Rw : Mem 64 → Prop} {mem : Mem 64}
    (hmax_le : maxBb.toNat ≤ avail) (hmax_64 : avail ≤ 2 ^ 64)
    (hm_pad : (bytes progPtr progBytes ⋆
      (region workBase avail ⋆ region workPtr padNat) ⋆ Rw) mem) :
    (bytes progPtr progBytes ⋆ region workBase maxBb.toNat ⋆
      (region (workBase + maxBb) (avail - maxBb.toNat) ⋆
        region workPtr padNat ⋆ Rw)) mem := by
  have hpad' : (region workBase avail ⋆
      (bytes progPtr progBytes ⋆ region workPtr padNat ⋆ Rw)) mem := sep_ac hm_pad
  have hs := sep_mono (fun _ hx => region_split_at hmax_le hmax_64 hx) hpad'
  have hbv : workBase + maxBb = workBase + BitVec.ofNat 64 maxBb.toNat := by
    simp [BitVec.ofNat_toNat]
  rw [← hbv] at hs
  exact sep_ac hs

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
  rintro ⟨progPtr, progLen, vmCtx, fuel, workPtr, workCap, ⟨⟩⟩ mem Q X
    ⟨progBytes, memBase, memLen, memCap, R, hplen, hwmem, hQ⟩
  obtain ⟨hlen_cap, hm⟩ := wasmMemInv_split_host hwmem
  let Rw := R ⋆ wasmHostFrame vmCtx memBase memLen memCap
  have hm_rw : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rw) mem := by
    dsimp only [Rw]; exact sep_ac hm
  have hret0 : ∀ m', (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rw) m' →
      Q (0#64, ()) m' := fun m' hm' => hQ 0#64 m' (fun h => absurd h (by decide))
    ⟨memLen, le_refl _, wasmMemInv_pack_host hlen_cap (by dsimp only [Rw] at hm'; exact sep_ac hm')⟩
  c0_hstraight
  c0_hsplit
  · c0_hstraight; exact hret0 mem hm_rw
  · clear hc; c0_hstraight; c0_hsplit
    · c0_hstraight; exact hret0 mem hm_rw
    · clear hc; c0_hstraight; c0_hsplit
      · c0_hstraight; exact hret0 mem hm_rw
      · clear hc; c0_hstraight
        refine FC.Head.head_wp_jnz rfl (fun _ => by c0_hstraight; exact hret0 mem hm_rw)
          (fun hc => ?_)
        dsimp only [Arg.val, Prod.fst] at hc
        have hplen_fit := bv64_ult_sub_max_toNat progPtr progLen hc
        have hprog_fit : progPtr.toNat + progBytes.length < 2 ^ 64 := hplen ▸ hplen_fit
        clear hc; c0_hstraight
        refine FC.Head.head_wp_jnz rfl (fun _ => by c0_hstraight; exact hret0 mem hm_rw)
          (fun hc => ?_)
        dsimp only [Arg.val, Prod.fst] at hc
        have hwc_fit := bv64_ult_sub_max_toNat workPtr workCap hc
        have hcap_64 : workCap.toNat ≤ 2 ^ 64 := by omega
        clear hc; c0_hstraight
        let padNat := (8 - workPtr.toNat % 8) % 8
        have hpad_bv := ba_pad_bv workPtr
        c0_hsplit
        · c0_hstraight; exact hret0 mem hm_rw
        · have hnot' := hc; rw [hpad_bv] at hnot'
          obtain ⟨hpad_lt8, hwc_ge, hwb_toNat, hav_bv⟩ := ba_pad_facts workPtr workCap hwc_fit hnot'
          clear hc
          let workBase := workPtr + BitVec.ofNat 64 padNat
          let avail := workCap.toNat - padNat
          have hwb_fit : workBase.toNat + avail < 2 ^ 64 := by
            dsimp only [workBase]; rw [hwb_toNat]; omega
          have hm_pad := ba_split_pad (by omega : padNat ≤ workCap.toNat) hcap_64 hm_rw
          c0_hstraight; rw [hpad_bv, hav_bv]
          ba_call hValidate
          refine ⟨progBytes, region workBase avail ⋆ region workPtr padNat ⋆ Rw,
            hplen, sep_ac hm_pad, fun rVal hrVal => ?_⟩
          c0_hsplit
          · obtain ⟨_, _, hv⟩ := hrVal.mp hc; clear hc
            obtain ⟨vars, cwords, nodes, prog, hp⟩ := validBVP1_parse hv
            c0_hstraight; ba_call hCheck
            refine ⟨progBytes, region workBase avail ⋆ region workPtr padNat ⋆ Rw,
              hv, hprog_fit, sep_ac hm_pad, fun rMit hrMit => ?_⟩
            c0_hsplit
            · obtain ⟨heq_lt_r, heq_lt_nn, hlhs_lt, hrhs_lt, hlhs_lt_nn, hrhs_lt_nn,
                  hw1, hw128, lhsExpr, rhsExpr, hga, hgb, hprog_eq⟩ :=
                parsedBVP1_miter_inv hp (hrMit.mp hc); clear hc
              c0_hstraight
              let maxBb := BitVec.ofNat 64 avail >>> (2 : Nat)
              have hmax_nat : maxBb.toNat = avail / 4 := by
                dsimp only [maxBb]
                rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64),
                  Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 from rfl]
              have hmax_le : maxBb.toNat ≤ avail := by rw [hmax_nat]; omega
              c0_hsplit
              · c0_hstraight; exact hret0 mem (ba_restore_pad (by omega) hcap_64 hm_pad)
              · have hmax_ge : 384 ≤ maxBb.toNat := by
                  rw [hmax_nat]; have hnot := hc
                  rw [Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64),
                    show (2 : Nat) ^ OfNat.ofNat 2 = 4 from rfl,
                    show (BitVec.toNat 128 + BitVec.toNat 256) % 2 ^ 64 = 384 from rfl] at hnot
                  omega
                clear hc
                c0_hstraight; ba_call hRetry
                refine ⟨progBytes, vars, cwords, nodes, prog,
                  region (workBase + maxBb) (avail - maxBb.toNat) ⋆ region workPtr padNat ⋆ Rw,
                  hp, hprog_fit, Nat.lt_of_le_of_lt (Nat.add_le_add_left hmax_le _) hwb_fit,
                  ba_hm_max_split hmax_le (by omega) hm_pad, fun usedBb m2 => ⟨?_, ?_⟩⟩
                · rintro rfl hm2_rej
                  rw [show workPtr + BitVec.ofNat 64 padNat = workBase from rfl,
                    show (BitVec.ofNat 64 avail >>> OfNat.ofNat 2) = maxBb from rfl] at hm2_rej
                  c0_hsplit
                  · clear hc; c0_hstraight
                    exact hret0 m2 (ba_collapse_maxbb_reject (workBase := workBase)
                      rfl hmax_le (by omega) rfl hcap_64 (sep_ac hm2_rej))
                  · exfalso; exact hc rfl
                · intro hub_ne0 hub_128 hub_le_max cfg hdr' g' ab so' aw' ht' lp'
                    hcfg_wb hcfg_av hoom' hinv' hm2
                  have hm2_in : (bytes progPtr progBytes ⋆
                      bvBlastMem cfg hdr' ab so' aw' ht' lp' ⋆
                      region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
                      region (workBase + maxBb) (avail - maxBb.toNat) ⋆
                      region workPtr padNat ⋆ Rw) m2 := by
                    rw [show workPtr + BitVec.ofNat 64 padNat = workBase from rfl,
                      show (BitVec.ofNat 64 avail >>> OfNat.ofNat 2) = maxBb from rfl] at hm2
                    exact sep_ac hm2
                  have hfail_col : Q (0#64, ()) m2 :=
                    hret0 m2 (ba_collapse_blast_to_work hinv'.ws_ok hcfg_wb hcfg_av rfl
                      hub_le_max hmax_le (by omega) (rfl : avail = workCap.toNat - padNat)
                      hcap_64 hm2_in)
                  c0_hsplit
                  · exfalso; exact hub_ne0 hc
                  · clear hc
                    have hrt_lt_nn : hdr'.root_node.toNat < cfg.n_nodes := by
                      rw [hinv'.root_eq, hinv'.nn_eq]; exact hp.valid.root_lt
                    have hrt_len : hdr'.root_node.toNat < so'.length := by
                      rw [hinv'.ws_ok.so_len]; exact hrt_lt_nn
                    have hm2_blast : (bvBlastMem cfg hdr' ab so' aw' ht' lp' ⋆
                        (bytes progPtr progBytes ⋆
                          region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
                          region (workBase + maxBb) (avail - maxBb.toNat) ⋆
                          region workPtr padNat ⋆ Rw)) m2 := sep_ac hm2_in
                    have hm2_hdr := ba_blast_focus_hdr_fc hm2_blast
                    rw [hcfg_wb] at hm2_hdr; dsimp only [workBase] at hm2_hdr
                    have hm2_so := ba_blast_focus_so_fc hinv'.ws_ok.hdr_so hm2_blast
                    c0_hstraight
                    refine FC.Head.head_wp_load rfl (load_hdr_slice_off_ptr_ofNat hm2_hdr) ?_
                    c0_hstraight
                    refine FC.Head.head_wp_load rfl (load_hdr_root_node_ofNat hm2_hdr) ?_
                    c0_hstraight
                    refine FC.Head.head_wp_load rfl (ba_load_array32_mul4 hrt_len hm2_so) ?_
                    c0_hstraight
                    let rootLit := so'.getD hdr'.root_node.toNat 0#32
                    c0_hsplit
                    · have hr0 : rootLit = 0#32 := hc
                      have hroot_nd : NodeDenotes progBytes nodes g' so' lp'
                          hdr'.lits_len.toNat (u32At progBytes 5) :=
                        hinv'.prefix_ok hoom' _ (by rw [hinv'.nn_eq]; exact hp.valid.root_lt)
                      have hm_col := ba_collapse_blast_to_work hinv'.ws_ok hcfg_wb hcfg_av rfl
                        hub_le_max hmax_le (by omega) (rfl : avail = workCap.toNat - padNat)
                        hcap_64 hm2_in
                      c0_hstraight
                      refine hQ 20#64 m2 (fun _ => prog_unsat_of_root_false hp hroot_nd (fun ρ => by
                        rw [← hinv'.root_eq]
                        change g'.evalLit ρ (UInt32.ofBitVec rootLit) = false
                        rw [hr0]; exact Aig.evalLit_zero g' ρ))
                        ⟨memLen, le_refl _, wasmMemInv_pack_host hlen_cap
                          (by dsimp only [Rw] at hm_col; exact sep_ac hm_col)⟩
                    · clear hc hm2_blast hm2 hm_pad hm_rw hm; c0_hstraight
                      have hnv_eq : hdr'.n_vars.toNat = u32At progBytes 2 := by
                        rw [hinv'.ws_ok.hdr_nv, BitVec.toNat_ofNat, hinv'.nv_eq]
                        simpa [u32Bound] using u32At_lt progBytes 2
                      let R_read := bvBlastMem cfg hdr' ab so' aw' ht' lp' ⋆
                        region (workBase + usedBb) (maxBb.toNat - usedBb.toNat) ⋆
                        region (workBase + maxBb) (avail - maxBb.toNat) ⋆ region workPtr padNat ⋆ Rw
                      obtain ⟨hrb, heb2, heb3, hlb1⟩ := ba_node_read4_idxs hnv_eq hinv'.nc_eq
                        hinv'.root_eq heq_lt_r hp.valid.root_lt hlhs_lt hp.valid.total_len
                        (by omega)
                      refine FC.Head.head_wp_load rfl (load_hdr_n_vars_ofNat hm2_hdr) ?_
                      c0_hstraight
                      refine FC.Head.head_wp_load rfl (load_hdr_n_cwords_ofNat hm2_hdr) ?_
                      c0_hstraight
                      refine FC.Head.head_wp_load rfl (load_hdr_root_node_ofNat hm2_hdr) ?_
                      c0_hstraight
                      ba_call hRead
                      refine ⟨progBytes, R_read, hprog_fit, hrb.2,
                        by dsimp only [R_read]; exact sep_ac hm2_in, ?_⟩
                      dsimp only; rw [hrb.1]; c0_hstraight
                      have heq_bv : BitVec.ofNat 32 (miterEqNode progBytes) =
                          BitVec.ofNat 32 (u32At progBytes (nodesOff (u32At progBytes 2)
                            (u32At progBytes 4) + 5 * u32At progBytes 5 + 2)) := rfl
                      rw [← heq_bv]; ba_call hRead
                      refine ⟨progBytes, R_read, hprog_fit, heb2.2,
                        by dsimp only [R_read]; exact sep_ac hm2_in, ?_⟩
                      dsimp only; rw [heb2.1]; c0_hstraight; ba_call hRead
                      refine ⟨progBytes, R_read, hprog_fit, heb3.2,
                        by dsimp only [R_read]; exact sep_ac hm2_in, ?_⟩
                      dsimp only; rw [heb3.1]; c0_hstraight
                      have hlhs_bv : BitVec.ofNat 32 (miterLhsNode progBytes) =
                          BitVec.ofNat 32 (u32At progBytes (nodesOff (u32At progBytes 2)
                            (u32At progBytes 4) + 5 * miterEqNode progBytes + 2)) := rfl
                      rw [← hlhs_bv]; ba_call hRead
                      refine ⟨progBytes, R_read, hprog_fit, hlb1.2,
                        by dsimp only [R_read]; exact sep_ac hm2_in, ?_⟩
                      dsimp only; rw [hlb1.1]; c0_hstraight
                      refine FC.Head.head_wp_load rfl (load_hdr_num_atoms_ofNat hm2_hdr) ?_
                      c0_hstraight
                      refine FC.Head.head_wp_load rfl (load_hdr_aig_len_ofNat hm2_hdr) ?_
                      c0_hstraight; c0_hsplit
                      · c0_hstraight; exact hfail_col
                      · have haig_ge_I1 := ba_haig_ge_I1 hdr'.num_atoms hdr'.aig_len hc
                        clear hc; c0_hstraight
                        refine FC.Head.head_wp_load rfl (load_hdr_aig_len_ofNat hm2_hdr) ?_
                        c0_hstraight; c0_hsplit
                        · c0_hstraight; exact hfail_col
                        · let I32 := hdr'.num_atoms; let A32 := hdr'.aig_len - (I32 + 1#32)
                          have hI1_lt : I32.toNat + 1 ≤ hdr'.aig_len.toNat := haig_ge_I1
                          have hA_nat : A32.toNat = hdr'.aig_len.toNat - (I32.toNat + 1) := by
                            dsimp only [A32]
                            have hadd : (I32 + 1#32).toNat = I32.toNat + 1 := by
                              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by have := hdr'.aig_len.isLt; omega)]
                            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hadd]; omega)),
                              hadd]
                          have hM_le : I32.toNat + A32.toNat ≤ 0x3FFFFFF0 :=
                            ba_hM_le I32 hdr'.aig_len hI1_lt hc
                          clear hc; c0_hstraight
                          have hbb_align_nat : ((usedBb + 7#64) &&& ~~~7#64).toNat =
                              ((usedBb.toNat + 7) / 8) * 8 :=
                            bv64_align8_toNat usedBb (by rw [hmax_nat] at hub_le_max; omega)
                          have hbb_ge : usedBb.toNat ≤ ((usedBb + 7#64) &&& ~~~7#64).toNat := by
                            rw [hbb_align_nat]; omega
                          let bbAlignedBv := (usedBb + 7#64) &&& ~~~7#64
                          c0_hsplit
                          · c0_hstraight; exact hfail_col
                          · have hle_av := ba_hle_av avail bbAlignedBv (by omega) hc
                            clear hc; c0_hstraight; c0_hsplit
                            · c0_hstraight; exact hfail_col
                            · have halign_le := ba_halign_le avail (miterWidth progBytes)
                                bbAlignedBv (by omega) hle_av hw128 hc
                              clear hc
                              let descPtr := workBase + bbAlignedBv
                              let olitPtr := descPtr + 32#64
                              let arWork := descPtr +
                                BitVec.ofNat 64 (32 + 8 * miterWidth progBytes)
                              let arAvail := avail - bbAlignedBv.toNat -
                                (32 + 8 * miterWidth progBytes)
                              have hdesc_eq : descPtr =
                                  workBase + BitVec.ofNat 64 bbAlignedBv.toNat := by
                                dsimp only [descPtr]; simp [BitVec.ofNat_toNat]
                              have hnd_lhs := hinv'.prefix_ok hoom' _
                                (by rw [hinv'.nn_eq]; exact hlhs_lt_nn)
                              have hnd_rhs := hinv'.prefix_ok hoom' _
                                (by rw [hinv'.nn_eq]; exact hrhs_lt_nn)
                              unfold NodeDenotes at hnd_lhs hnd_rhs
                              rw [hga] at hnd_lhs; rw [hgb] at hnd_rhs
                              rcases hnd_lhs with ⟨hlhs_lits, _, hA_den⟩
                              rcases hnd_rhs with ⟨hrhs_lits, _, hB_den⟩
                              have hlhs_lt_len : miterLhsNode progBytes < so'.length := by
                                rw [hinv'.ws_ok.so_len, hinv'.nn_eq]; exact hlhs_lt_nn
                              have hrhs_lt_len : miterRhsNode progBytes < so'.length := by
                                rw [hinv'.ws_ok.so_len, hinv'.nn_eq]; exact hrhs_lt_nn
                              have hrhs_bv_eq : BitVec.ofNat 32 (miterRhsNode progBytes) =
                                  BitVec.ofNat 32 (u32At progBytes (nodesOff (u32At progBytes 2)
                                    (u32At progBytes 4) + 5 * miterEqNode progBytes + 3)) := rfl
                              rw [← hrhs_bv_eq]
                              have hlhs_bv_lt : (BitVec.ofNat 32
                                  (miterLhsNode progBytes)).toNat < so'.length := by
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                                  (by unfold miterLhsNode; exact u32At_lt progBytes _)]
                                exact hlhs_lt_len
                              have hrhs_bv_lt : (BitVec.ofNat 32
                                  (miterRhsNode progBytes)).toNat < so'.length := by
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                                  (by unfold miterRhsNode; exact u32At_lt progBytes _)]
                                exact hrhs_lt_len
                              have haig_len_eq : hdr'.aig_len.toNat = g'.A + 1 + g'.nodes.size :=
                                hinv'.aig_inv.aig_len_eq
                              have haig_le_aw : hdr'.aig_len.toNat ≤ aw'.length := by
                                rw [haig_len_eq]; exact hinv'.aig_inv.aig_len_le_cap
                              c0_hstraight
                              refine FC.Head.head_wp_load rfl
                                (load_hdr_lits_ptr_ofNat hm2_hdr) ?_
                              c0_hstraight
                              refine FC.Head.head_wp_load rfl
                                (ba_load_array32_mul4 hlhs_bv_lt hm2_so) ?_
                              c0_hstraight
                              refine FC.Head.head_wp_load rfl
                                (ba_load_array32_mul4 hrhs_bv_lt hm2_so) ?_
                              c0_hstraight
                              clear hm2_hdr hm2_so
                              obtain ⟨olit0, aigP0, olitP0, M0, I0, A0, O0, holit0_len, hm_ar⟩ :=
                                ba_blast_to_arisca_mem hinv'.ws_ok hub_le_max hmax_le hbb_ge
                                  halign_le hdesc_eq rfl rfl rfl haig_le_aw hw128 hcap_64
                                  rfl (by omega) hwb_fit hm2_in
                              clear hm2_in
                              let lhsOff := so'.getD (miterLhsNode progBytes) 0#32
                              let rhsOff := so'.getD (miterRhsNode progBytes) 0#32
                              have hlhs_lp : lhsOff.toNat + miterWidth progBytes ≤ lp'.length :=
                                Nat.le_trans hlhs_lits (hinv'.ws_ok.lits_len ▸ hinv'.lits_le_cap)
                              have hrhs_lp : rhsOff.toNat + miterWidth progBytes ≤ lp'.length :=
                                Nat.le_trans hrhs_lits (hinv'.ws_ok.lits_len ▸ hinv'.lits_le_cap)
                              have hl_get :
                                  so'.getD (BitVec.ofNat 32 (miterLhsNode progBytes)).toNat 0#32 =
                                    lhsOff := by
                                dsimp only [lhsOff]
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                                  (by unfold miterLhsNode; exact u32At_lt progBytes _)]
                              have hr_get :
                                  so'.getD (BitVec.ofNat 32 (miterRhsNode progBytes)).toNat 0#32 =
                                    rhsOff := by
                                dsimp only [rhsOff]
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                                  (by unfold miterRhsNode; exact u32At_lt progBytes _)]
                              let R_ar_prefix := baArTail cfg hdr' ab so' aw' ht'
                                workPtr workBase usedBb padNat progPtr progBytes
                              let R_ar_tail := R_ar_prefix ⋆ Rw
                              let R_fill := arAigDescMem descPtr aigP0 olitP0 M0 I0 A0 O0 ⋆
                                array64 cfg.aig_ptr (aw'.take hdr'.aig_len.toNat) ⋆
                                region arWork arAvail ⋆ R_ar_tail
                              have hew_eq := ba_hew_eq progBytes hw128
                              rw [hl_get, hr_get]; ba_call hFill
                              refine ⟨olit0, lp', R_fill, by omega,
                                by have := hinv'.ws_ok.lcap_lt; rw [hinv'.ws_ok.lits_len]; omega,
                                by rw [hew_eq]; omega,
                                by rw [hew_eq]; exact hlhs_lp, by rw [hew_eq]; exact hrhs_lp, by
                                  rw [hinv'.ws_ok.hdr_lits]
                                  change (array (t := i32) olitPtr olit0 ⋆
                                    array (t := i32) cfg.lits_ptr lp' ⋆ R_fill) m2
                                  dsimp only [R_fill, R_ar_tail, R_ar_prefix, baArTail, olitPtr,
                                    arAvail, bbAlignedBv]
                                  framecalc using hm_ar,
                                fun olit1 m3 hol1_len _ hol1_match hm3 => ?_⟩
                              rw [hinv'.ws_ok.hdr_lits] at hm3
                              change (array (t := i32) olitPtr olit1 ⋆
                                array (t := i32) cfg.lits_ptr lp' ⋆ R_fill) m3 at hm3
                              rw [hew_eq] at hol1_match
                              have hm3_desc : (arAigDescMem descPtr aigP0 olitP0 M0 I0 A0 O0 ⋆
                                  (array64 cfg.aig_ptr (aw'.take hdr'.aig_len.toNat) ⋆
                                    array (t := i32) olitPtr olit1 ⋆
                                    region arWork arAvail ⋆ R_ar_tail ⋆
                                    array (t := i32) cfg.lits_ptr lp')) m3 := by
                                dsimp only [R_fill] at hm3; exact sep_ac hm3
                              dsimp only [R_ar_tail, R_ar_prefix, baArTail] at hm3_desc
                              rw [hcfg_wb] at hm3_desc
                              dsimp only [workBase, descPtr, bbAlignedBv, padNat] at hm3_desc
                              rw [show (workPtr + BitVec.ofNat 64 ((8 - workPtr.toNat % 8) % 8) +
                                  ((usedBb + 7#64) &&& ~~~7#64)) =
                                  (workPtr + BitVec.ofNat 64 ((8 - BitVec.toNat workPtr % 8) % 8) +
                                    (usedBb + 7 &&& ~~~7)) from rfl] at hm3_desc
                              have hm3_hdr : (bvHdrMem
                                  (workPtr + BitVec.ofNat 64 ((8 - BitVec.toNat workPtr % 8) % 8))
                                  hdr' ⋆
                                  (arAigDescMem (workPtr + BitVec.ofNat 64
                                    ((8 - BitVec.toNat workPtr % 8) % 8) +
                                    (usedBb + 7 &&& ~~~7)) aigP0 olitP0 M0 I0 A0 O0 ⋆
                                    array64 cfg.aig_ptr (aw'.take hdr'.aig_len.toNat) ⋆
                                    array (t := i32) olitPtr olit1 ⋆ region arWork arAvail ⋆
                                    (array64 (cfg.aig_ptr + BitVec.ofNat 64
                                      (8 * hdr'.aig_len.toNat))
                                      (aw'.drop hdr'.aig_len.toNat) ⋆
                                      region (workBase + usedBb)
                                        ((((usedBb + 7#64) &&& ~~~7#64).toNat) - usedBb.toNat) ⋆
                                      array (t := i32) (cfg.work_base + 128) ab ⋆
                                      region
                                        (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
                                        (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
                                      array (t := i32) (cfg.work_base + BitVec.ofNat 64
                                        (128 + cfg.atom_bytes)) so' ⋆
                                      region (cfg.work_base + BitVec.ofNat 64
                                        (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
                                        (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
                                      array (t := i32) cfg.ht_ptr ht' ⋆
                                      region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
                                        (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆
                                      region workPtr padNat ⋆ bytes progPtr progBytes ⋆ Rw) ⋆
                                    array (t := i32) cfg.lits_ptr lp')) m3 := by
                                rw [hcfg_wb]
                                dsimp only [workBase, padNat]
                                framecalc using hm3_desc
                              refine FC.Head.head_wp_load rfl (load_hdr_aig_ptr_ofNat hm3_hdr) ?_
                              refine FC.Head.head_wp_store rfl rfl (store_desc_aig _ hm3_desc)
                                fun _ hm => ?_
                              c0_hstraight
                              refine FC.Head.head_wp_store rfl rfl (store_desc_olit _ hm)
                                fun _ hm => ?_
                              c0_hstraight
                              refine FC.Head.head_wp_store rfl rfl (store_desc_M _ hm)
                                fun _ hm => ?_
                              c0_hstraight
                              refine FC.Head.head_wp_store rfl rfl (store_desc_I _ hm)
                                fun _ hm => ?_
                              c0_hstraight
                              refine FC.Head.head_wp_store rfl rfl (store_desc_A _ hm)
                                fun _ hm => ?_
                              c0_hstraight
                              refine FC.Head.head_wp_store rfl rfl (store_desc_O _ hm)
                                fun _ hm => ?_
                              c0_hstraight
                              let M32 := I32 + A32
                              let O32 := 2#32 * BitVec.ofNat 32 (miterWidth progBytes)
                              have hA_toNat : A32.toNat = g'.nodes.size := by
                                have hI := hinv'.aig_inv.num_atoms_eq
                                have hA_eq := hA_nat; dsimp only [I32] at hA_eq; omega
                              have hdims := ba_arisca_dims hinv'.aig_inv.num_atoms_eq hA_toNat
                                (by omega) hw128
                              let lsA := litsSlice lp' lhsOff.toNat (miterWidth progBytes)
                              let lsB := litsSlice lp' rhsOff.toNat (miterWidth progBytes)
                              have hlenA : lsA.length = miterWidth progBytes := by
                                dsimp only [lsA]; simp [litsSlice, List.length_take,
                                  List.length_drop]; omega
                              have hlenB : lsB.length = miterWidth progBytes := by
                                dsimp only [lsB]; simp [litsSlice, List.length_take,
                                  List.length_drop]; omega
                              ba_call hArisca
                              refine ⟨ariscaAigOfBitblast g' (lsA ++ lsB),
                                aw'.take hdr'.aig_len.toNat, olit1, cfg.aig_ptr, olitPtr, memBase,
                                memLen, memCap, M32, I32, A32, O32,
                                (R_ar_prefix ⋆ R) ⋆ array (t := i32) cfg.lits_ptr lp',
                                ba_aigArraysRep_build haig_len_eq haig_le_aw
                                  hinv'.aig_inv.words_match (by omega) rfl rfl hlhs_lp hrhs_lp
                                  hol1_match,
                                hdims.1, hinv'.aig_inv.num_atoms_eq,
                                by simp [ariscaAigOfBitblast]; exact hA_toNat,
                                by rw [hdims.2]; simp [ariscaAigOfBitblast, hlenA, hlenB]; omega,
                                ?_, fun ret m4 hret_prop hm4 => ?_⟩
                              · refine wasmMemInv_pack_host hlen_cap ?_
                                rw [hinv'.ws_ok.hdr_aig] at hm
                                dsimp only [R_ar_prefix, baArTail, Rw] at hm ⊢
                                rw [hcfg_wb]; dsimp only [workBase, descPtr, bbAlignedBv, padNat]
                                change (arAigDescMem (workPtr + BitVec.ofNat 64
                                  ((8 - workPtr.toNat % 8) % 8) + ((usedBb + 7#64) &&& ~~~7#64))
                                  cfg.aig_ptr olitPtr M32 I32 A32 O32 ⋆ _) _ at hm
                                dsimp only [olitPtr, descPtr, bbAlignedBv, workBase, padNat] at hm ⊢
                                framecalc using hm
                              · obtain ⟨memLen', hlen_grow, hwmem4⟩ := hm4
                                obtain ⟨hlen'_cap, hm4_sp⟩ := wasmMemInv_split_host hwmem4
                                have hwmem4_norm : WasmMemInv true vmCtx memBase memLen' memCap
                                    (arAigDescMem descPtr cfg.aig_ptr olitPtr M32 I32 A32 O32 ⋆
                                      array64 cfg.aig_ptr (aw'.take hdr'.aig_len.toNat) ⋆
                                      array (t := i32) olitPtr olit1 ⋆ region arWork arAvail ⋆
                                      ((baArTail cfg hdr' ab so' aw' ht' workPtr workBase usedBb
                                        padNat progPtr progBytes ⋆ R) ⋆
                                        array (t := i32) cfg.lits_ptr lp')) m4 := by
                                  refine wasmMemInv_pack_host hlen'_cap ?_
                                  dsimp only [R_ar_prefix, arWork, olitPtr, descPtr, bbAlignedBv,
                                    workBase, padNat, arAvail] at hm4_sp ⊢
                                  framecalc using hm4_sp
                                refine hQ ret m4 (fun hr20 prog' hp' => ?_) ⟨memLen', hlen_grow,
                                  ba_collapse_after_arisca_wasm (workBase := workBase)
                                    (avail := avail) (workCapNat := workCap.toNat) hinv'.ws_ok
                                    hcfg_wb hcfg_av rfl (Nat.le_trans hub_le_max hmax_le) hbb_ge
                                    halign_le hdesc_eq rfl rfl rfl haig_le_aw rfl hw128
                                    (hol1_len.trans holit0_len) hcap_64 rfl (by omega) hwb_fit
                                    hwmem4_norm⟩
                                rw [hp.parse_eq] at hp'; cases hp'; rw [hprog_eq]
                                exact bv_miter_unsat_of_ariscaCircuitProp hinv'.aig_inv.wf
                                  lhsExpr rhsExpr progBytes hA_den hB_den (hret_prop hr20).2
            · clear hc; c0_hstraight
              exact hret0 mem (ba_restore_pad (by omega) hcap_64 hm_pad)
          · clear hc; c0_hstraight
            exact hret0 mem (ba_restore_pad (by omega) hcap_64 hm_pad)

end LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
