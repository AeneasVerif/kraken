/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
public import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.ProofKit

/-!
# Exact-Bytes Partitioning & Joining Helpers for `bv_init_workspace`

Pure byte-level splitting and joining theorems supporting `bv_init_workspace_bytes_wp`:
- `bvInitHtSlotsLoop`, `bvInitAtomBases`, `bvInitOutDataBytes`
- `bytes_split_initWorkspace_sep`, `bytes_join_data_out`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Driver

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

private theorem bytes_split_at_sep {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hk : k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a bs ⋆ F) m) :
    (bytes a (bs.take k) ⋆ (bytes (a + BitVec.ofNat 64 k) (bs.drop k) ⋆ F)) m := by
  change (Eq (bs.At a) ⋆ F) m at hm
  have he := eq_append_At a (bs.take k) (bs.drop k)
    (by simp only [List.length_take_of_le hk, List.length_drop]; omega)
  rw [List.take_append_drop, List.length_take_of_le hk] at he
  rw [he, sep_assoc] at hm
  unfold bytes
  exact hm

private theorem bytes_split_right {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hk : k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) {L F : Mem 64 → Prop} {m : Mem 64}
    (hm : (L ⋆ (bytes a bs ⋆ F)) m) :
    ((L ⋆ bytes a (bs.take k)) ⋆ (bytes (a + BitVec.ofNat 64 k) (bs.drop k) ⋆ F)) m := by
  have h1 : (bytes a bs ⋆ (L ⋆ F)) m := sep_ac hm
  have h2 := bytes_split_at_sep k hk hfit h1
  exact sep_ac h2

private theorem bytes_join_next {a : BitVec 64} {xs ys : List UInt8}
    (hfit : xs.length + ys.length ≤ 2 ^ 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a xs ⋆ (bytes (a + BitVec.ofNat 64 xs.length) ys ⋆ F)) m) :
    (bytes a (xs ++ ys) ⋆ F) m := by
  have he := eq_append_At a xs ys hfit
  change (Eq (xs.At a) ⋆ (Eq (ys.At (a + BitVec.ofNat 64 xs.length)) ⋆ F)) m at hm
  rw [← sep_assoc, ← he] at hm
  exact hm

@[expose] public def bvInitHtSlotsLoop (rem s : Nat) : Nat :=
  if _h : 8 * s ≤ rem / 2 ∧ s < 2 ^ 30 ∧ 0 < s then
    bvInitHtSlotsLoop rem (2 * s)
  else s
termination_by 2 ^ 30 - s
decreasing_by omega

@[expose] public def bvInitAtomBases (progBytes : List UInt8) (nv : Nat) : List (BitVec 32) :=
  (List.range nv).map fun k => BitVec.ofNat 32 (countAtoms progBytes k)

@[expose] public def bvInitOutDataBytes (progBytes : List UInt8) (avail : Nat)
    (initBytes : List UInt8) : List UInt8 :=
  let nv := u32At progBytes 2
  let nn := u32At progBytes 3
  let atomB := align8 (4 * nv)
  let sliceB := align8 (4 * nn)
  let fixed := 128 + atomB + sliceB
  let rem := avail - fixed
  let ac := min (rem / 32) (bvDimacsBound - 1)
  let s := bvInitHtSlotsLoop rem 1
  let litsB := rem - (8 * ac + 4 * s)
  let lcap := min (litsB / 4) 0xFFFFFFFE
  let ht := List.replicate s 0#32
  bytesOf (t := i32) (bvInitAtomBases progBytes nv) ++
    (initBytes.drop (128 + 4 * nv)).take (atomB - 4 * nv) ++
    (initBytes.drop (128 + atomB)).take (4 * nn) ++
    (initBytes.drop (128 + atomB + 4 * nn)).take (sliceB - 4 * nn) ++
    (initBytes.drop (128 + atomB + sliceB)).take (8 * ac) ++
    bytesOf (t := i32) ht ++
    (initBytes.drop (128 + atomB + sliceB + 8 * ac + 4 * s)).take (4 * lcap) ++
    initBytes.drop (128 + atomB + sliceB + 8 * ac + 4 * s + 4 * lcap)

private theorem sep_pull1 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m :=
  sep_ac h

private theorem sep_pull3 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ E)))) m :=
  sep_ac h

public theorem bvInitAtomBases_eq {progBytes : List UInt8} {nv : Nat} {ab : List (BitVec 32)}
    (hlen : ab.length = nv)
    (hpref : ∀ k < nv, (ab.getD k 0#32).toNat = countAtoms progBytes k) :
    ab = bvInitAtomBases progBytes nv := by
  apply List.ext_getElem (by simp [bvInitAtomBases, hlen])
  intro k hk1 hk2
  have hkn : k < nv := hlen ▸ hk1
  have hk_get := hpref k hkn
  simp only [bvInitAtomBases, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_toNat_eq
  rw [← list_getD_eq_getElem ab 0#32 hk1] at hk_get
  rw [BitVec.toNat_ofNat, ← hk_get, Nat.mod_eq_of_lt (ab[k]'hk1).isLt]

public theorem bytes_split_initWorkspace_sep (cfg : BVWorkspaceCfg) (bs : List UInt8)
    (S : Mem 64 → Prop) (m : Mem 64)
    (hfit : cfg.work_base.toNat + cfg.avail < 2 ^ 64)
    (hbs_len : bs.length = cfg.avail)
    (htot : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap +
      4 * cfg.ht_slots + cfg.lits_bytes = cfg.avail)
    (ha_al : 4 * cfg.n_vars ≤ cfg.atom_bytes)
    (hs_al : 4 * cfg.n_nodes ≤ cfg.slice_bytes)
    (hl_fit : 4 * cfg.lits_cap ≤ cfg.lits_bytes)
    (haig_ptr :
      cfg.aig_ptr = cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + cfg.slice_bytes))
    (hht_ptr : cfg.ht_ptr = cfg.aig_ptr + BitVec.ofNat 64 (8 * cfg.aig_cap))
    (hlits_ptr : cfg.lits_ptr = cfg.ht_ptr + BitVec.ofNat 64 (4 * cfg.ht_slots))
    (hm : (bytes cfg.work_base bs ⋆ S) m) :
    ∃ (hdr0 : BVHdrState) (ab0 so0 ht0 lp0 : List (BitVec 32)),
      ab0.length = cfg.n_vars ∧ so0.length = cfg.n_nodes ∧
      ht0.length = cfg.ht_slots ∧ lp0.length = cfg.lits_cap ∧
      bytesOf (t := i32) so0 = (bs.drop (128 + cfg.atom_bytes)).take (4 * cfg.n_nodes) ∧
      bytesOf (t := i32) lp0 =
        (bs.drop (128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap +
          4 * cfg.ht_slots)).take (4 * cfg.lits_cap) ∧
      (bvHdrMem cfg.work_base hdr0 ⋆
        array (t := i32) (cfg.work_base + 128) ab0 ⋆
        bytes (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
          ((bs.drop (128 + 4 * cfg.n_vars)).take (cfg.atom_bytes - 4 * cfg.n_vars)) ⋆
        array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so0 ⋆
        bytes (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
          ((bs.drop (128 + cfg.atom_bytes + 4 * cfg.n_nodes)).take
            (cfg.slice_bytes - 4 * cfg.n_nodes)) ⋆
        bytes cfg.aig_ptr
          ((bs.drop (128 + cfg.atom_bytes + cfg.slice_bytes)).take (8 * cfg.aig_cap)) ⋆
        array (t := i32) cfg.ht_ptr ht0 ⋆
        array (t := i32) cfg.lits_ptr lp0 ⋆
        bytes (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
          (bs.drop (128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap +
            4 * cfg.ht_slots + 4 * cfg.lits_cap)) ⋆ S) m := by
  have hm0 := bytes_split_at_sep 128 (by omega) (by omega) hm
  have hm1 := bytes_split_right (4 * cfg.n_vars)
    (by simp only [List.length_drop, hbs_len]; omega)
    (by simp only [List.length_drop, hbs_len]; omega) hm0
  have hm2 := bytes_split_right (cfg.atom_bytes - 4 * cfg.n_vars)
    (by simp only [List.length_drop, hbs_len]; omega)
    (by simp only [List.length_drop, hbs_len]; omega) hm1
  have hm3 := bytes_split_right (4 * cfg.n_nodes)
    (by simp only [List.length_drop, hbs_len]; omega)
    (by simp only [List.length_drop, hbs_len]; omega) hm2
  have hm4 := bytes_split_right (cfg.slice_bytes - 4 * cfg.n_nodes)
    (by simp only [List.length_drop, hbs_len]; omega)
    (by simp only [List.length_drop, hbs_len]; omega) hm3
  have hm5 := bytes_split_right (8 * cfg.aig_cap)
    (by simp only [List.length_drop, hbs_len]; omega)
    (by simp only [List.length_drop, hbs_len]; omega) hm4
  have hm6 := bytes_split_right (4 * cfg.ht_slots)
    (by simp only [List.length_drop, hbs_len]; omega)
    (by simp only [List.length_drop, hbs_len]; omega) hm5
  have hm7 := bytes_split_right (4 * cfg.lits_cap)
    (by simp only [List.length_drop, hbs_len]; omega)
    (by simp only [List.length_drop, hbs_len]; omega) hm6
  simp only [List.drop_drop] at hm7
  have hadd1 : ∀ (a : BitVec 64) (x y : Nat),
      a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := fun a x y => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hp_ab : cfg.work_base + BitVec.ofNat 64 128 = cfg.work_base + 128 := rfl
  have hp_apad : cfg.work_base + 128 + BitVec.ofNat 64 (4 * cfg.n_vars) =
      cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars) := by
    rw [show cfg.work_base + 128 = cfg.work_base + BitVec.ofNat 64 128 from rfl, hadd1]
  have hp_so : cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars) +
      BitVec.ofNat 64 (cfg.atom_bytes - 4 * cfg.n_vars) =
      cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes) := by
    rw [hadd1, show 128 + 4 * cfg.n_vars + (cfg.atom_bytes - 4 * cfg.n_vars) =
      128 + cfg.atom_bytes by omega]
  have hp_spad : cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes) +
      BitVec.ofNat 64 (4 * cfg.n_nodes) =
      cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes) := by
    rw [hadd1]
  have hp_aig : cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes) +
      BitVec.ofNat 64 (cfg.slice_bytes - 4 * cfg.n_nodes) = cfg.aig_ptr := by
    rw [hadd1, haig_ptr, show 128 + cfg.atom_bytes + 4 * cfg.n_nodes +
      (cfg.slice_bytes - 4 * cfg.n_nodes) = 128 + cfg.atom_bytes + cfg.slice_bytes by omega]
  rw [show 128 + 4 * cfg.n_vars + (cfg.atom_bytes - 4 * cfg.n_vars) = 128 + cfg.atom_bytes by omega,
    show 128 + cfg.atom_bytes + 4 * cfg.n_nodes + (cfg.slice_bytes - 4 * cfg.n_nodes) =
      128 + cfg.atom_bytes + cfg.slice_bytes by omega,
    show cfg.work_base + BitVec.ofNat 64 128 = cfg.work_base + 128 from rfl,
    hp_apad, hp_so, hp_spad, hp_aig, ← hht_ptr, ← hlits_ptr] at hm7
  have hm7' : (bytes cfg.work_base (bs.take 128) ⋆
      (bytes (cfg.work_base + 128) ((bs.drop 128).take (4 * cfg.n_vars)) ⋆
      (bytes (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        ((bs.drop (128 + 4 * cfg.n_vars)).take (cfg.atom_bytes - 4 * cfg.n_vars)) ⋆
      (bytes (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes))
        ((bs.drop (128 + cfg.atom_bytes)).take (4 * cfg.n_nodes)) ⋆
      (bytes (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
        ((bs.drop (128 + cfg.atom_bytes + 4 * cfg.n_nodes)).take
          (cfg.slice_bytes - 4 * cfg.n_nodes)) ⋆
      (bytes cfg.aig_ptr
        ((bs.drop (128 + cfg.atom_bytes + cfg.slice_bytes)).take (8 * cfg.aig_cap)) ⋆
      (bytes cfg.ht_ptr
        ((bs.drop (128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap)).take
          (4 * cfg.ht_slots)) ⋆
      (bytes cfg.lits_ptr
        ((bs.drop (128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap +
          4 * cfg.ht_slots)).take (4 * cfg.lits_cap)) ⋆
      (bytes (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
        (bs.drop (128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap +
          4 * cfg.ht_slots + 4 * cfg.lits_cap)) ⋆ S))))))))) m := sep_ac hm7
  have hlen_hdr : (bs.take 128).length = 128 := List.length_take_of_le (by omega)
  have hlen_ab : ((bs.drop 128).take (4 * cfg.n_vars)).length = 4 * cfg.n_vars :=
    List.length_take_of_le (by simp [hbs_len]; omega)
  have hlen_so : ((bs.drop (128 + cfg.atom_bytes)).take (4 * cfg.n_nodes)).length =
      4 * cfg.n_nodes := List.length_take_of_le (by simp [hbs_len]; omega)
  have hlen_ht : ((bs.drop (128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap)).take
      (4 * cfg.ht_slots)).length = 4 * cfg.ht_slots :=
    List.length_take_of_le (by simp [hbs_len]; omega)
  have hlen_lp : ((bs.drop (128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap +
      4 * cfg.ht_slots)).take (4 * cfg.lits_cap)).length = 4 * cfg.lits_cap :=
    List.length_take_of_le (by simp [hbs_len]; omega)
  have hm_hdr := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_bvHdrMem (hlen_hdr ▸ bytes_to_region h)) hm7')
  obtain ⟨hdr0, hm_hdr⟩ := hm_hdr
  have hm_ab := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_array32 cfg.n_vars (by omega) (hlen_ab ▸ bytes_to_region h)) (sep_pull1 hm_hdr))
  obtain ⟨ab0, hx_ab⟩ := hm_ab
  obtain ⟨hab0, hm_ab⟩ := sep_pure_l.mp hx_ab
  have hm_so := sep_ex_l.mp (sep_mono (fun _ h =>
    bytes_to_array32 cfg.n_nodes hlen_so (by omega) h) (sep_pull3 hm_ab))
  obtain ⟨so0, hx_so⟩ := hm_so
  obtain ⟨hso0, hm_so⟩ := sep_pure_l.mp hx_so
  obtain ⟨hso_bs, hm_so⟩ := sep_pure_l.mp hm_so
  rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm_so
  have hm_ht := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_array32 cfg.ht_slots (by omega) (hlen_ht ▸ bytes_to_region h)) (sep_pull3 hm_so))
  obtain ⟨ht0, hx_ht⟩ := hm_ht
  obtain ⟨hht0, hm_ht⟩ := sep_pure_l.mp hx_ht
  rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm_ht
  have hm_lp := sep_ex_l.mp (sep_mono (fun _ h =>
    bytes_to_array32 cfg.lits_cap hlen_lp (by omega) h) (sep_pull1 hm_ht))
  obtain ⟨lp0, hx_lp⟩ := hm_lp
  obtain ⟨hlp0, hm_lp⟩ := sep_pure_l.mp hx_lp
  obtain ⟨hlp_bs, hm_lp⟩ := sep_pure_l.mp hm_lp
  rw [show (fun m => bvHdrMem cfg.work_base hdr0 m) = bvHdrMem cfg.work_base hdr0 from rfl] at hm_lp
  exact ⟨hdr0, ab0, so0, ht0, lp0, hab0, hso0, hht0, hlp0, hso_bs, hlp_bs, sep_ac hm_lp⟩

public theorem bytes_join_data_out {cfg : BVWorkspaceCfg} {hdr2 : BVHdrState}
    {progPtr : BitVec 64} {progBytes initBytes : List UInt8}
    {ab so0 lp0 : List (BitVec 32)} {aw : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {s lcap atomB sliceB litsB : Nat}
    (hfit : cfg.work_base.toNat + cfg.avail < 2 ^ 64)
    (hinit_len : initBytes.length = cfg.avail)
    (hcfg_nv : cfg.n_vars = u32At progBytes 2) (hcfg_nn : cfg.n_nodes = u32At progBytes 3)
    (hcfg_ab : cfg.atom_bytes = atomB) (hcfg_sb : cfg.slice_bytes = sliceB)
    (hcfg_ac : cfg.aig_cap = min ((cfg.avail - (128 + atomB + sliceB)) / 32) (bvDimacsBound - 1))
    (hcfg_hs : cfg.ht_slots = s) (hcfg_lc : cfg.lits_cap = lcap) (hcfg_lb : cfg.lits_bytes = litsB)
    (hab_def : atomB = align8 (4 * cfg.n_vars)) (hsb_def : sliceB = align8 (4 * cfg.n_nodes))
    (hlb_def : litsB = cfg.avail - (128 + atomB + sliceB) - (8 * cfg.aig_cap + 4 * s))
    (hlc_def : lcap = min (litsB / 4) 0xFFFFFFFE)
    (hs_loop : s = bvInitHtSlotsLoop (cfg.avail - (128 + atomB + sliceB)) 1)
    (hcfg_ap : cfg.aig_ptr = cfg.work_base + BitVec.ofNat 64 (128 + atomB + sliceB))
    (hcfg_hp : cfg.ht_ptr = cfg.aig_ptr + BitVec.ofNat 64 (8 * cfg.aig_cap))
    (hcfg_lp : cfg.lits_ptr = cfg.ht_ptr + BitVec.ofNat 64 (4 * s))
    (hcfg_tot : 128 + atomB + sliceB + 8 * cfg.aig_cap + 4 * s + litsB = cfg.avail)
    (hal_a : 4 * cfg.n_vars ≤ atomB) (hal_s : 4 * cfg.n_nodes ≤ sliceB) (hlc_fit : 4 * lcap ≤ litsB)
    (hab_eq : ab = bvInitAtomBases progBytes cfg.n_vars)
    (hso_bs : bytesOf (t := i32) so0 = (initBytes.drop (128 + atomB)).take (4 * cfg.n_nodes))
    (haw_bs : bytesOf (t := i64) aw =
      (initBytes.drop (128 + atomB + sliceB)).take (8 * cfg.aig_cap))
    (hlp_bs : bytesOf (t := i32) lp0 =
      (initBytes.drop (128 + atomB + sliceB + 8 * cfg.aig_cap + 4 * s)).take (4 * lcap))
    (hs_mod : (BitVec.ofNat 32 (s - 1)).toNat + 1 = s)
    (hm : (bvHdrMem cfg.work_base hdr2 ⋆ bytes progPtr progBytes ⋆
      array (t := i32) (cfg.work_base + 128) ab ⋆
      bytes (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        ((initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars)) ⋆
      array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + atomB)) so0 ⋆
      bytes (cfg.work_base + BitVec.ofNat 64 (128 + atomB + 4 * cfg.n_nodes))
        ((initBytes.drop (128 + atomB + 4 * cfg.n_nodes)).take (sliceB - 4 * cfg.n_nodes)) ⋆
      array64 cfg.aig_ptr aw ⋆
      array (t := i32) cfg.ht_ptr (List.replicate ((BitVec.ofNat 32 (s - 1)).toNat + 1) 0#32) ⋆
      array (t := i32) cfg.lits_ptr lp0 ⋆
      bytes (cfg.lits_ptr + BitVec.ofNat 64 (4 * lcap))
        (initBytes.drop (128 + atomB + sliceB + 8 * cfg.aig_cap + 4 * s + 4 * lcap)) ⋆ R) m) :
    (bytes progPtr progBytes ⋆ bvHdrMem cfg.work_base hdr2 ⋆
      bytes (cfg.work_base + 128#64) (bvInitOutDataBytes progBytes cfg.avail initBytes) ⋆ R) m := by
  have hab_len : (bytesOf (t := i32) ab).length = 4 * cfg.n_vars := by
    rw [bytesOf_length, hab_eq, bvInitAtomBases, List.length_map, List.length_range]; rfl
  have hapad_len : ((initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars)).length =
      atomB - 4 * cfg.n_vars := List.length_take_of_le (by simp [hinit_len]; omega)
  have hso_len : (bytesOf (t := i32) so0).length = 4 * cfg.n_nodes := by
    rw [hso_bs]; exact List.length_take_of_le (by simp [hinit_len]; omega)
  have hspad_len : ((initBytes.drop (128 + atomB + 4 * cfg.n_nodes)).take
      (sliceB - 4 * cfg.n_nodes)).length = sliceB - 4 * cfg.n_nodes :=
    List.length_take_of_le (by simp [hinit_len]; omega)
  have haw_len : (bytesOf (t := i64) aw).length = 8 * cfg.aig_cap := by
    rw [haw_bs]; exact List.length_take_of_le (by simp [hinit_len]; omega)
  have hht_len : (bytesOf (t := i32) (List.replicate s 0#32)).length = 4 * s := by
    rw [bytesOf_length, List.length_replicate]; rfl
  have hlp_len : (bytesOf (t := i32) lp0).length = 4 * lcap := by
    rw [hlp_bs]; exact List.length_take_of_le (by simp [hinit_len]; omega)
  have hlpad_len :
      (initBytes.drop (128 + atomB + sliceB + 8 * cfg.aig_cap + 4 * s + 4 * lcap)).length =
        litsB - 4 * lcap := by
    rw [List.length_drop, hinit_len]; omega
  have hab_fit : i32.bytes * ab.length ≤ 2 ^ 64 := by rw [← bytesOf_length, hab_len]; omega
  have hso_fit : i32.bytes * so0.length ≤ 2 ^ 64 := by rw [← bytesOf_length, hso_len]; omega
  have haw_fit : i64.bytes * aw.length ≤ 2 ^ 64 := by rw [← bytesOf_length, haw_len]; omega
  have hht_fit : i32.bytes * (List.replicate s 0#32).length ≤ 2 ^ 64 := by
    rw [← bytesOf_length, hht_len]; omega
  have hlp_fit : i32.bytes * lp0.length ≤ 2 ^ 64 := by rw [← bytesOf_length, hlp_len]; omega
  have ha_ab : array (t := i32) (cfg.work_base + 128) ab =
      bytes (cfg.work_base + 128) (bytesOf (t := i32) ab) := by
    funext h; exact propext ⟨fun ha => (array_eq_bytesOf _ _ hab_fit ha).symm,
      fun hb => hb ▸ array_bytes _ _ hab_fit⟩
  have ha_so : array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + atomB)) so0 =
      bytes (cfg.work_base + BitVec.ofNat 64 (128 + atomB)) (bytesOf (t := i32) so0) := by
    funext h; exact propext ⟨fun ha => (array_eq_bytesOf _ _ hso_fit ha).symm,
      fun hb => hb ▸ array_bytes _ _ hso_fit⟩
  have ha_aw : array64 cfg.aig_ptr aw = bytes cfg.aig_ptr (bytesOf (t := i64) aw) := by
    funext h; rw [array64_eq_array]
    exact propext ⟨fun ha => (array_eq_bytesOf _ _ haw_fit ha).symm,
      fun hb => hb ▸ array_bytes _ _ haw_fit⟩
  have ha_ht : array (t := i32) cfg.ht_ptr (List.replicate s 0#32) =
      bytes cfg.ht_ptr (bytesOf (t := i32) (List.replicate s 0#32)) := by
    funext h; exact propext ⟨fun ha => (array_eq_bytesOf _ _ hht_fit ha).symm,
      fun hb => hb ▸ array_bytes _ _ hht_fit⟩
  have ha_lp : array (t := i32) cfg.lits_ptr lp0 =
      bytes cfg.lits_ptr (bytesOf (t := i32) lp0) := by
    funext h; exact propext ⟨fun ha => (array_eq_bytesOf _ _ hlp_fit ha).symm,
      fun hb => hb ▸ array_bytes _ _ hlp_fit⟩
  rw [hs_mod, ha_ab, ha_so, ha_aw, ha_ht, ha_lp, hso_bs, haw_bs, hlp_bs] at hm
  unfold bvInitOutDataBytes
  dsimp only
  rw [← hcfg_nv, ← hcfg_nn, ← hab_def, ← hsb_def, ← hcfg_ac, ← hs_loop, ← hlb_def, ← hlc_def,
    ← hab_eq]
  have hadd1 : ∀ (a : BitVec 64) (x y : Nat),
      a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := fun a x y => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha1 : cfg.work_base + 128 + BitVec.ofNat 64 (bytesOf (t := i32) ab).length =
      cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars) := by
    rw [hab_len, show (128 : BitVec 64) = BitVec.ofNat 64 128 from rfl, hadd1]
  have ha2 : cfg.work_base + 128 + BitVec.ofNat 64 ((bytesOf (t := i32) ab ++
      (initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars)).length) =
      cfg.work_base + BitVec.ofNat 64 (128 + atomB) := by
    rw [List.length_append, hab_len, hapad_len,
      show (128 : BitVec 64) = BitVec.ofNat 64 128 from rfl, hadd1,
      show 128 + (4 * cfg.n_vars + (atomB - 4 * cfg.n_vars)) = 128 + atomB by omega]
  have ha3 : cfg.work_base + 128 + BitVec.ofNat 64 ((bytesOf (t := i32) ab ++
      (initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars) ++
      (initBytes.drop (128 + atomB)).take (4 * cfg.n_nodes)).length) =
      cfg.work_base + BitVec.ofNat 64 (128 + atomB + 4 * cfg.n_nodes) := by
    simp only [List.length_append, hab_len, hapad_len, hso_bs ▸ hso_len]
    rw [show (128 : BitVec 64) = BitVec.ofNat 64 128 from rfl, hadd1,
      show 128 + (4 * cfg.n_vars + (atomB - 4 * cfg.n_vars) + 4 * cfg.n_nodes) =
        128 + atomB + 4 * cfg.n_nodes by omega]
  have ha4 : cfg.work_base + 128 + BitVec.ofNat 64 ((bytesOf (t := i32) ab ++
      (initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars) ++
      (initBytes.drop (128 + atomB)).take (4 * cfg.n_nodes) ++
      (initBytes.drop (128 + atomB + 4 * cfg.n_nodes)).take (sliceB - 4 * cfg.n_nodes)).length) =
      cfg.aig_ptr := by
    simp only [List.length_append, hab_len, hapad_len, hso_bs ▸ hso_len, hspad_len]
    rw [show (128 : BitVec 64) = BitVec.ofNat 64 128 from rfl, hadd1, hcfg_ap,
      show 128 + (4 * cfg.n_vars + (atomB - 4 * cfg.n_vars) + 4 * cfg.n_nodes +
        (sliceB - 4 * cfg.n_nodes)) = 128 + atomB + sliceB by omega]
  have ha5 : cfg.work_base + 128 + BitVec.ofNat 64 ((bytesOf (t := i32) ab ++
      (initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars) ++
      (initBytes.drop (128 + atomB)).take (4 * cfg.n_nodes) ++
      (initBytes.drop (128 + atomB + 4 * cfg.n_nodes)).take (sliceB - 4 * cfg.n_nodes) ++
      (initBytes.drop (128 + atomB + sliceB)).take (8 * cfg.aig_cap)).length) =
      cfg.ht_ptr := by
    simp only [List.length_append, hab_len, hapad_len, hso_bs ▸ hso_len,
      hspad_len, haw_bs ▸ haw_len]
    rw [show (128 : BitVec 64) = BitVec.ofNat 64 128 from rfl, hadd1, hcfg_hp, hcfg_ap, hadd1]
    congr 2; omega
  have ha6 : cfg.work_base + 128 + BitVec.ofNat 64 ((bytesOf (t := i32) ab ++
      (initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars) ++
      (initBytes.drop (128 + atomB)).take (4 * cfg.n_nodes) ++
      (initBytes.drop (128 + atomB + 4 * cfg.n_nodes)).take (sliceB - 4 * cfg.n_nodes) ++
      (initBytes.drop (128 + atomB + sliceB)).take (8 * cfg.aig_cap) ++
      bytesOf (t := i32) (List.replicate s 0#32)).length) = cfg.lits_ptr := by
    simp only [List.length_append, hab_len, hapad_len, hso_bs ▸ hso_len, hspad_len,
      haw_bs ▸ haw_len, hht_len]
    rw [show (128 : BitVec 64) = BitVec.ofNat 64 128 from rfl, hadd1, hcfg_lp, hcfg_hp, hcfg_ap,
      hadd1, hadd1]
    congr 2; omega
  have ha7 : cfg.work_base + 128 + BitVec.ofNat 64 ((bytesOf (t := i32) ab ++
      (initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars) ++
      (initBytes.drop (128 + atomB)).take (4 * cfg.n_nodes) ++
      (initBytes.drop (128 + atomB + 4 * cfg.n_nodes)).take (sliceB - 4 * cfg.n_nodes) ++
      (initBytes.drop (128 + atomB + sliceB)).take (8 * cfg.aig_cap) ++
      bytesOf (t := i32) (List.replicate s 0#32) ++
      (initBytes.drop (128 + atomB + sliceB + 8 * cfg.aig_cap + 4 * s)).take (4 * lcap)).length) =
      cfg.lits_ptr + BitVec.ofNat 64 (4 * lcap) := by
    simp only [List.length_append, hab_len, hapad_len, hso_bs ▸ hso_len, hspad_len,
      haw_bs ▸ haw_len, hht_len, hlp_bs ▸ hlp_len]
    rw [show (128 : BitVec 64) = BitVec.ofNat 64 128 from rfl, hadd1, hcfg_lp, hcfg_hp, hcfg_ap,
      hadd1, hadd1, hadd1]
    congr 2; omega
  have hm0 : (bytes (cfg.work_base + 128) (bytesOf (t := i32) ab) ⋆
      (bytes (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        ((initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars)) ⋆
      (bytes (cfg.work_base + BitVec.ofNat 64 (128 + atomB))
        ((initBytes.drop (128 + atomB)).take (4 * cfg.n_nodes)) ⋆
      (bytes (cfg.work_base + BitVec.ofNat 64 (128 + atomB + 4 * cfg.n_nodes))
        ((initBytes.drop (128 + atomB + 4 * cfg.n_nodes)).take (sliceB - 4 * cfg.n_nodes)) ⋆
      (bytes cfg.aig_ptr ((initBytes.drop (128 + atomB + sliceB)).take (8 * cfg.aig_cap)) ⋆
      (bytes cfg.ht_ptr (bytesOf (t := i32) (List.replicate s 0#32)) ⋆
      (bytes cfg.lits_ptr
        ((initBytes.drop (128 + atomB + sliceB + 8 * cfg.aig_cap + 4 * s)).take (4 * lcap)) ⋆
      (bytes (cfg.lits_ptr + BitVec.ofNat 64 (4 * lcap))
        (initBytes.drop (128 + atomB + sliceB + 8 * cfg.aig_cap + 4 * s + 4 * lcap)) ⋆
      (bvHdrMem cfg.work_base hdr2 ⋆ bytes progPtr progBytes ⋆ R))))))))) m := sep_ac hm
  rw [← ha1] at hm0
  have h1 := bytes_join_next (by rw [hab_len, hapad_len]; omega) hm0
  rw [← ha2] at h1
  have h2 := bytes_join_next
    (by simp only [List.length_append, hab_len, hapad_len, hso_bs ▸ hso_len]; omega) h1
  rw [← ha3] at h2
  have h3 := bytes_join_next
    (by simp only [List.length_append, hab_len, hapad_len, hso_bs ▸ hso_len, hspad_len]; omega) h2
  rw [← ha4] at h3
  have h4 := bytes_join_next
    (by simp only [List.length_append, hab_len, hapad_len, hso_bs ▸ hso_len, hspad_len,
      haw_bs ▸ haw_len]; omega) h3
  rw [← ha5] at h4
  have h5 := bytes_join_next
    (by simp only [List.length_append, hab_len, hapad_len, hso_bs ▸ hso_len, hspad_len,
      haw_bs ▸ haw_len, hht_len]; omega) h4
  rw [← ha6] at h5 ha7
  have h6 := bytes_join_next
    (by simp only [List.length_append, hab_len, hapad_len, hso_bs ▸ hso_len, hspad_len,
      haw_bs ▸ haw_len, hht_len, hlp_bs ▸ hlp_len]; omega) h5
  rw [← ha7] at h6
  have h7 := bytes_join_next
    (by simp only [List.length_append, hab_len, hapad_len, hso_bs ▸ hso_len, hspad_len,
      haw_bs ▸ haw_len, hht_len, hlp_bs ▸ hlp_len, hlpad_len]; omega) h6
  simp only [List.append_assoc] at h7
  exact sep_ac h7

/-- Exact scalar workspace configuration and zeroed optional header pointers produced by
`bv_init_workspace`. -/
@[expose] public def bvInitCfgExact (progBytes : List UInt8) (avail : Nat)
    (cfg : BVWorkspaceCfg) (hdr : BVHdrState) : Prop :=
  let nv := u32At progBytes 2
  let nn := u32At progBytes 3
  let atomB := align8 (4 * nv)
  let sliceB := align8 (4 * nn)
  let fixed := 128 + atomB + sliceB
  let rem := avail - fixed
  let acap := min (rem / 32) (bvDimacsBound - 1)
  let hts := bvInitHtSlotsLoop rem 1
  let litsB := rem - (8 * acap + 4 * hts)
  cfg.atom_bytes = atomB ∧
  cfg.slice_bytes = sliceB ∧
  cfg.aig_cap = acap ∧
  cfg.ht_slots = hts ∧
  cfg.lits_cap = min (litsB / 4) 0xFFFFFFFE ∧
  cfg.lits_bytes = litsB ∧
  hdr.marks_ptr = 0#64 ∧
  hdr.dimacs_start = 0#64 ∧
  hdr.lits_len = 0#32 ∧
  hdr.dimacs_len = 0#32

end LeanQbe.T.Examples.Bitblast.Proofs.Driver
