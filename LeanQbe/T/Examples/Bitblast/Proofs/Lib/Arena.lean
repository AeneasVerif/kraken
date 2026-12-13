/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Cells
import Kraken.Separation

/-!
# Bitblast Workspace Memory Lemmas & `BVHdr` Load/Store Rules (`Proofs.Lib.Arena`)

Extracted non-spec lemmas from legacy `Bitblast.Proof.Arena` with `framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Lib

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Ref
open Kraken.Bedrock2.Test

open scoped LeanQbe.T.C0Grind

private theorem bvHdrState_u64s_len (s : BVHdrState) : s.u64s.length = 10 := rfl

private theorem bvHdrState_u32s_len (s : BVHdrState) : s.u32s.length = 12 := rfl

private theorem toBytes4_ofInt_eq_setWidth (x : BitVec 64) :
    Int.toBytes 4 (x.toNat : Int) = Int.toBytes 4 (x.setWidth 32).toInt := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := (x.setWidth 32).toInt)]
  congr 1
  simp only [Int.take]
  have h0 : 0 ≤ ((x.setWidth 32).toNat : Int) := Int.natCast_nonneg _
  have hlt : ((x.setWidth 32).toNat : Int) < ((2 ^ 32 : Nat) : Int) := by
    exact_mod_cast (x.setWidth 32).isLt
  have htoNat : (x.toNat : Int) % ((2 ^ 32 : Nat) : Int) = ((x.setWidth 32).toNat : Int) := by
    rw [BitVec.toNat_setWidth]
    exact_mod_cast rfl
  rw [show (2 : Int) ^ (8 * 4) = ((2 ^ 32 : Nat) : Int) from rfl, htoNat,
    BitVec.toInt_eq_msb_cond]
  cases (x.setWidth 32).msb
  · simp
  · simp only [↓reduceIte]
    rw [Int.sub_emod_right, Int.emod_eq_of_lt h0 hlt]

private theorem int4Array_to_array32 (a : BitVec 64) (xs : List (BitVec 64)) :
    int4Array a xs = array (t := i32) a (xs.map (BitVec.setWidth 32)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [int4Array_cons, List.map_cons, array_cons, ih]
    congr 1
    unfold int4 cell toBits Ty.bytes Ty.size
    have hsw : ((x.setWidth 32).setWidth 32).toInt = (x.setWidth 32).toInt := by
      rw [show (x.setWidth 32).setWidth 32 = x.setWidth 32 from
        BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth])]
    exact (hsw ▸ toBytes4_ofInt_eq_setWidth x) ▸ rfl

public theorem region_to_array32 {a : BitVec 64} (k : Nat) (hk : 4 * k ≤ 2 ^ 64) {m : Mem 64}
    (hm : region a (4 * k) m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ array (t := i32) a xs m := by
  obtain ⟨xs, hlen, hmem⟩ := region_to_int4Array k hk hm
  rw [int4Array_to_array32] at hmem
  exact ⟨xs.map (BitVec.setWidth 32), by simp [hlen], hmem⟩

private theorem bvHdrMem_eq_At (h : BitVec 64) (s : BVHdrState) :
    bvHdrMem h s = Eq (s.toBVHdr.At h) :=
  bvHdrMem_eq_BVHdrState_At h s

public theorem bvHdrMem_to_region {h : BitVec 64} {s : BVHdrState} {m : Mem 64}
    (hm : bvHdrMem h s m) : region h 128 m :=
  Spec.BVHdr.toBytes_length s.toBVHdr ▸ bytes_to_region ((congrFun (bvHdrMem_eq_At h s) m).mp hm)

attribute [local framecalc →] bvHdrMem_to_region

public theorem region_to_bvHdrMem {h : BitVec 64} {m : Mem 64} (hm : region h 128 m) :
    ∃ s : BVHdrState, bvHdrMem h s m :=
  let ⟨r, hr⟩ := Spec.BVHdr.of_region hm
  ⟨toBVHdrState r, (congrFun (bvHdrMem_eq_At h (toBVHdrState r)) m).mpr hr⟩

/-! ### `BVHdr` Field Load / Store Helpers -/

section HdrLoadStore
variable {h : BitVec 64} {s : BVHdrState} {R : Mem 64 → Prop} {m : Mem 64}

private theorem load_hdr_u64 (i : Nat) (hi : i < 10) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + off) = some (s.u64s[i]'(by rw [bvHdrState_u64s_len]; exact hi)) := by
  unfold bvHdrMem at hm
  rw [sep_assoc] at hm
  rw [hoff]
  exact loadVal_array64 (by rw [bvHdrState_u64s_len]; exact hi) hm

private theorem load_hdr_u32 (i : Nat) (hi : i < 12) (off : BitVec 64)
    (hoff : off = 80#64 + BitVec.ofNat 64 (4 * i)) (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + off) = some (s.u32s[i]'(by rw [bvHdrState_u32s_len]; exact hi)) := by
  unfold bvHdrMem at hm
  rw [sep_comm (array64 h s.u64s), sep_assoc] at hm
  rw [hoff, ← BitVec.add_assoc]
  exact loadVal_array (t := i32) (by decide) (by rw [bvHdrState_u32s_len]; exact hi) hm

private theorem store_hdr_u64 (i : Nat) (hi : i < 10) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (8 * i)) (v : BitVec 64)
    (hm : (bvHdrMem h s ⋆ R) m)
    (s' : BVHdrState) (hs' : s'.u64s = s.u64s.set i v) (hs32 : s'.u32s = s.u32s) :
    storeOk m i64 (h + off) ∧ (bvHdrMem h s' ⋆ R) (storeMem m i64 (h + off) v) := by
  unfold bvHdrMem at hm ⊢
  rw [sep_assoc] at hm
  rw [hoff]
  obtain ⟨hok, hm'⟩ := store_array64 v (by rw [bvHdrState_u64s_len]; exact hi) hm
  refine ⟨hok, ?_⟩
  rw [hs', hs32, sep_assoc]
  exact hm'

public theorem load_hdr_work_end (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 8#64) = some s.work_end :=
  load_hdr_u64 1 (by decide) 8#64 rfl hm

public theorem load_hdr_aig_ptr (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 24#64) = some s.aig_ptr :=
  load_hdr_u64 3 (by decide) 24#64 rfl hm

public theorem load_hdr_slice_off_ptr (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 48#64) = some s.slice_off_ptr :=
  load_hdr_u64 6 (by decide) 48#64 rfl hm

public theorem load_hdr_marks_ptr (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 64#64) = some s.marks_ptr :=
  load_hdr_u64 8 (by decide) 64#64 rfl hm

public theorem load_hdr_dimacs_start (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 72#64) = some s.dimacs_start :=
  load_hdr_u64 9 (by decide) 72#64 rfl hm

public theorem load_hdr_root_node (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 92#64) = some s.root_node :=
  load_hdr_u32 3 (by decide) 92#64 rfl hm

public theorem load_hdr_aig_len (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 100#64) = some s.aig_len :=
  load_hdr_u32 5 (by decide) 100#64 rfl hm

public theorem load_hdr_dimacs_len (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 124#64) = some s.dimacs_len :=
  load_hdr_u32 11 (by decide) 124#64 rfl hm

public theorem store_hdr_work_base (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 h ∧
      (bvHdrMem h { s with work_base := v } ⋆ R) (storeMem m i64 h v) := by
  simpa [BitVec.add_zero] using
    store_hdr_u64 0 (by decide) 0#64 rfl v hm { s with work_base := v } rfl rfl

public theorem store_hdr_marks_ptr (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 64#64) ∧
      (bvHdrMem h { s with marks_ptr := v } ⋆ R) (storeMem m i64 (h + 64#64) v) :=
  store_hdr_u64 8 (by decide) 64#64 rfl v hm { s with marks_ptr := v } rfl rfl

private theorem load_hdr_work_end_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 8) = some s.work_end := load_hdr_work_end hm

private theorem load_hdr_aig_ptr_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 24) = some s.aig_ptr := load_hdr_aig_ptr hm

private theorem load_hdr_slice_off_ptr_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 48) = some s.slice_off_ptr := load_hdr_slice_off_ptr hm

private theorem load_hdr_marks_ptr_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 64) = some s.marks_ptr := load_hdr_marks_ptr hm

private theorem load_hdr_dimacs_start_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 72) = some s.dimacs_start := load_hdr_dimacs_start hm

private theorem load_hdr_root_node_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 92) = some s.root_node := load_hdr_root_node hm

private theorem load_hdr_aig_len_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 100) = some s.aig_len := load_hdr_aig_len hm

private theorem load_hdr_dimacs_len_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 124) = some s.dimacs_len := load_hdr_dimacs_len hm

end HdrLoadStore

/-! ## 3. Workspace Phase Transitions and Kissat Handoff -/

private theorem reg_of_arr64 {a : BitVec 64} {xs : List (BitVec 64)} {n : Nat}
    (hn : xs.length = n) (hfit : 8 * n ≤ 2 ^ 64) (m : Mem 64) (h : array64 a xs m) :
    region a (8 * n) m := by
  have hb := FC.array64_to_bytes a xs (by c0_grind) m h
  simpa [FC.bytesOf_i64_length, hn] using bytes_to_region hb

private theorem reg_of_arri32 {a : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    (hn : xs.length = n) (hfit : 4 * n ≤ 2 ^ 64) (m : Mem 64)
    (h : array (t := i32) a xs m) :
    region a (4 * n) m := by
  have hb := FC.array_i32_to_bytes a xs (by c0_grind) m h
  simpa [FC.bytesOf_i32_length, hn] using bytes_to_region hb

private theorem rjoin {a b : BitVec 64} {n1 n2 : Nat} {m : Mem 64}
    (hm : (region a n1 ⋆ region b n2) m)
    (hb : b = a + BitVec.ofNat 64 n1) (n : Nat) (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) :
    region a n m := by
  subst hb; exact (congrFun (region_merge_eq hsum hfit) m).mp hm

private theorem blast_pre_to_reg {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)}
    (hok : BVWorkspaceOk cfg hdr atomBases sliceOffs aigWords htSlots litsPool) (m : Mem 64)
    (hm : (array (t := i32) (cfg.work_base + 128) atomBases ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
      array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) sliceOffs ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
        (cfg.slice_bytes - 4 * cfg.n_nodes)) m) :
    region (cfg.work_base + 128) (cfg.atom_bytes + cfg.slice_bytes) m := by
  have hfit : cfg.work_base.toNat + cfg.avail < 2 ^ 64 := hok.fit
  have htot := hok.total_eq
  have ha := hok.atom_align; have hs := hok.slice_align
  obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp (sep_ac hm :
    ((array (t := i32) (cfg.work_base + 128) atomBases ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        (cfg.atom_bytes - 4 * cfg.n_vars)) ⋆
      (array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) sliceOffs ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
        (cfg.slice_bytes - 4 * cfg.n_nodes))) m)
  have hra := rjoin (sep_mono (reg_of_arri32 hok.ab_len (by c0_grind)) hma)
    (ptr_add_ofNat cfg.work_base 128 (4 * cfg.n_vars)).symm cfg.atom_bytes (by c0_grind) (by
      c0_grind)
  have hrb := rjoin (sep_mono (reg_of_arri32 hok.so_len (by c0_grind)) hmb)
    (ptr_add_ofNat cfg.work_base (128 + cfg.atom_bytes) (4 * cfg.n_nodes)).symm
    cfg.slice_bytes (by c0_grind) (by c0_grind)
  exact rjoin (sep_iff.mpr ⟨ma, mb, hua, hda, hra, hrb⟩)
    (ptr_add_ofNat cfg.work_base 128 cfg.atom_bytes).symm
    (cfg.atom_bytes + cfg.slice_bytes) rfl (by c0_grind)

private theorem blast_tail_to_reg {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {a : BitVec 64} {xs : List (BitVec 64)}
    (k tot : Nat)
    (hok : BVWorkspaceOk cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hxs : xs.length = k) (hht : cfg.ht_ptr = a + BitVec.ofNat 64 (8 * k))
    (htot_eq : 8 * k + 4 * cfg.ht_slots + cfg.lits_bytes = tot) (hfit_tot : tot ≤ 2 ^ 64)
    (m : Mem 64)
    (hm : (array64 a xs ⋆ array (t := i32) cfg.ht_ptr htSlots ⋆
      array (t := i32) cfg.lits_ptr litsPool ⋆
      region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
        (cfg.lits_bytes - 4 * cfg.lits_cap)) m) :
    region a tot m := by
  have hl := hok.lits_fit
  obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp (sep_ac hm :
    ((array64 a xs ⋆ array (t := i32) cfg.ht_ptr htSlots) ⋆
      (array (t := i32) cfg.lits_ptr litsPool ⋆
       region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
         (cfg.lits_bytes - 4 * cfg.lits_cap))) m)
  have hra := rjoin (sep_mono2 (reg_of_arr64 hxs (by c0_grind))
    (reg_of_arri32 hok.ht_len (by c0_grind)) _ hma) hht (8 * k + 4 * cfg.ht_slots) rfl (by c0_grind)
  have hrb := rjoin (sep_mono (reg_of_arri32 hok.lits_len (by c0_grind)) hmb)
    rfl cfg.lits_bytes (by c0_grind) (by c0_grind)
  exact rjoin (sep_iff.mpr ⟨ma, mb, hua, hda, hra, hrb⟩)
    (by rw [hok.lits_ptr_eq, hht, ptr_add_ofNat]) tot htot_eq hfit_tot

/-- Collapse the entire `bvBlastMem` workspace back into `region cfg.work_base cfg.avail`
(used on early exit / trivial UNSAT / trivial SAT / OOM). -/
public theorem bvBlastMem_to_region {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hm : bvBlastMem cfg hdr atomBases sliceOffs aigWords htSlots litsPool m) :
    region cfg.work_base cfg.avail m := by
  have hfit : cfg.work_base.toNat + cfg.avail < 2 ^ 64 := hok.fit
  have htot := hok.total_eq
  unfold bvBlastMem at hm
  obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp (sep_ac hm :
    ((bvHdrMem cfg.work_base hdr ⋆
      (array (t := i32) (cfg.work_base + 128) atomBases ⋆
       region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
         (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
       array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) sliceOffs ⋆
       region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
         (cfg.slice_bytes - 4 * cfg.n_nodes))) ⋆
      (array64 cfg.aig_ptr aigWords ⋆ array (t := i32) cfg.ht_ptr htSlots ⋆
       array (t := i32) cfg.lits_ptr litsPool ⋆
       region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
         (cfg.lits_bytes - 4 * cfg.lits_cap))) m)
  have hpre := rjoin (sep_mono2 (fun _ => bvHdrMem_to_region) (blast_pre_to_reg hok) _ hma)
    rfl (128 + cfg.atom_bytes + cfg.slice_bytes) (by c0_grind) (by c0_grind)
  have htail := blast_tail_to_reg cfg.aig_cap (8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes)
    hok hok.aig_len_eq hok.ht_ptr_eq rfl (by c0_grind) _ hmb
  exact rjoin (sep_iff.mpr ⟨ma, mb, hua, hda, hpre, htail⟩)
    hok.aig_ptr_eq cfg.avail (by c0_grind) (by c0_grind)

/-- Transition from bitblasting workspace `bvBlastMem` to COI/DIMACS workspace `bvCoiMem`,
preserving `aigUsed := aigWords.take aigLen`, splitting off `[marks_ptr, marks_ptr + aigLen)` for
COI marking (when `marks_ptr + aigLen ≤ work_end`), and keeping the remaining space as a region. -/
public theorem bvBlastMem_to_coiMem {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {aigLen : Nat} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hlen : aigLen ≤ cfg.aig_cap)
    (hm_fit : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * aigLen + aigLen ≤ cfg.avail)
    (hm : bvBlastMem cfg hdr atomBases sliceOffs aigWords htSlots litsPool m) :
    ∃ marks0 : List UInt8, marks0.length = aigLen ∧
      bvCoiMem cfg.work_base cfg.aig_ptr (cfg.aig_ptr + BitVec.ofNat 64 (8 * aigLen))
        cfg.avail hdr (aigWords.take aigLen) marks0 m := by
  have hfit : cfg.work_base.toNat + cfg.avail < 2 ^ 64 := hok.fit
  have htot := hok.total_eq
  have hwb_lt := cfg.work_base.isLt; have haig_lt := cfg.aig_ptr.isLt
  have haig_toNat :
      cfg.aig_ptr.toNat = cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes := by
    rw [hok.aig_ptr_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind)]; c0_grind
  let marksPtr := cfg.aig_ptr + BitVec.ofNat 64 (8 * aigLen)
  have hmptr_toNat : marksPtr.toNat = cfg.aig_ptr.toNat + 8 * aigLen := by
    dsimp only [marksPtr]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind)]
  have htake : (aigWords.take aigLen).length = aigLen := by
    rw [List.length_take, hok.aig_len_eq]; c0_grind
  have hdrop : (aigWords.drop aigLen).length = cfg.aig_cap - aigLen := by
    rw [List.length_drop, hok.aig_len_eq]
  have hht_eq : cfg.ht_ptr = marksPtr + BitVec.ofNat 64 (8 * (cfg.aig_cap - aigLen)) := by
    dsimp only [marksPtr]; rw [hok.ht_ptr_eq, ptr_add_ofNat]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; c0_grind
  unfold bvBlastMem at hm
  rw [← List.take_append_drop aigLen aigWords, array64_append, htake] at hm
  rw [show cfg.aig_ptr + BitVec.ofNat 64 (8 * aigLen) = marksPtr from rfl] at hm
  obtain ⟨ml, mr, hul, hdl, hml, hmr⟩ := sep_iff.mp (sep_ac hm :
    (((bvHdrMem cfg.work_base hdr ⋆
      (array (t := i32) (cfg.work_base + 128) atomBases ⋆
       region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
         (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
       array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) sliceOffs ⋆
       region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
         (cfg.slice_bytes - 4 * cfg.n_nodes))) ⋆
      array64 cfg.aig_ptr (aigWords.take aigLen)) ⋆
      (array64 marksPtr (aigWords.drop aigLen) ⋆ array (t := i32) cfg.ht_ptr htSlots ⋆
       array (t := i32) cfg.lits_ptr litsPool ⋆
       region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
         (cfg.lits_bytes - 4 * cfg.lits_cap))) m)
  have hml' : ((bvHdrMem cfg.work_base hdr ⋆
      region (cfg.work_base + 128) (cfg.aig_ptr.toNat - (cfg.work_base.toNat + 128))) ⋆
      array64 cfg.aig_ptr (aigWords.take aigLen)) ml := by
    have hpre_eq :
        cfg.aig_ptr.toNat - (cfg.work_base.toNat + 128) = cfg.atom_bytes + cfg.slice_bytes := by
      c0_grind
    rw [hpre_eq]
    exact sep_mono (fun _ => sep_mono_r (blast_pre_to_reg hok)) hml
  have htail := blast_tail_to_reg (cfg.aig_cap - aigLen)
    (cfg.work_base.toNat + cfg.avail - marksPtr.toNat)
    hok hdrop hht_eq (by c0_grind) (by c0_grind) _ hmr
  have hsp : (region marksPtr aigLen ⋆ region (marksPtr + BitVec.ofNat 64 aigLen)
      (cfg.work_base.toNat + cfg.avail - (marksPtr.toNat + aigLen))) mr :=
    (congrFun (region_merge_eq (by c0_grind) (by c0_grind)) mr).mpr htail
  obtain ⟨m1, m2, hu1, hd1, ⟨marks0, hlen0, hbytes0⟩, hm2⟩ := sep_iff.mp hsp
  refine ⟨marks0, hlen0, ?_⟩
  unfold bvCoiMem
  have hmr' : (bytes marksPtr marks0 ⋆ region (marksPtr + BitVec.ofNat 64 marks0.length)
      (cfg.work_base.toNat + cfg.avail - (marksPtr.toNat + marks0.length))) mr := by
    rw [hlen0]; exact sep_iff.mpr ⟨m1, m2, hu1, hd1, hbytes0.symm, hm2⟩
  dsimp only [marksPtr] at hmr'
  exact sep_ac (sep_iff.mpr ⟨ml, mr, hul, hdl, hml', hmr'⟩)

/-! ## 4. Packed AIG Gate Lemmas and Extra Handoff Helpers -/

public theorem packAigGate_lo (lhs rhs : UInt32) :
    ((packAigGate lhs rhs) &&& 0xFFFFFFFF#64).setWidth 32 = lhs.toBitVec := by
  unfold packAigGate; c0_bv_bit_grind

public theorem packAigGate_hi (lhs rhs : UInt32) :
    (packAigGate lhs rhs >>> 32).setWidth 32 = rhs.toBitVec := by
  unfold packAigGate; c0_bv_bit_grind

public theorem packAigGate_inj {l1 r1 l2 r2 : UInt32}
    (h : packAigGate l1 r1 = packAigGate l2 r2) : l1 = l2 ∧ r1 = r2 := by
  have hl : l1.toBitVec = l2.toBitVec := by
    rw [← packAigGate_lo l1 r1, ← packAigGate_lo l2 r2, h]
  have hr : r1.toBitVec = r2.toBitVec := by
    rw [← packAigGate_hi l1 r1, ← packAigGate_hi l2 r2, h]
  exact ⟨congrArg UInt32.ofBitVec hl, congrArg UInt32.ofBitVec hr⟩

end LeanQbe.T.Examples.Bitblast.Proofs.Lib
