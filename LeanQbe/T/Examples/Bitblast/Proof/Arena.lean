/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.HdrRecord
public import LeanQbe.T.Examples.Bitblast.Src.Header
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# Bitblast Workspace Layout, `BVHdr` Memory Model & Kissat Handoff (`Bitblast.Proof.Arena`)

Defines:
- `BVHdrState` (`128 B`: `10 × u64` + `12 × u32`) and `bvHdrMem` with `O(1)` load/store helpers
- `BVBlastMem` separation invariant for `BVHdr`, `atom_base`, `slice_off`, `aig`, `ht`, `lits`
- `BVCoiMem` and `BVDimacsMem` layouts for backward COI marking and top-down DIMACS emission
- Region split/merge lemmas (`region_to_bvHdrMem`, `bvBlastMem_to_coiMem`,
  `bvCoiMem_to_kissatHandoff`, `bvDimacsMem_to_region`) for the unchanged
  `kissat_solve_bytes` handoff.
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Bitblast.Proof

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Ref
open Kraken.Bedrock2.Test

/-! ## 1. `BVHdr` State and Separation Predicate (`128 B`) -/

public section

/-- Logical mirror of the `128`-byte C0 `BVHdr` struct (`10` `u64` fields + `12` `u32` fields). -/
structure BVHdrState where
  work_base : BitVec 64
  work_end : BitVec 64
  prog_ptr : BitVec 64
  aig_ptr : BitVec 64
  ht_ptr : BitVec 64
  atom_base_ptr : BitVec 64
  slice_off_ptr : BitVec 64
  lits_ptr : BitVec 64
  marks_ptr : BitVec 64
  dimacs_start : BitVec 64
  n_vars : BitVec 32
  n_nodes : BitVec 32
  n_cwords : BitVec 32
  root_node : BitVec 32
  num_atoms : BitVec 32
  aig_len : BitVec 32
  aig_cap : BitVec 32
  ht_mask : BitVec 32
  lits_len : BitVec 32
  lits_cap : BitVec 32
  oom : BitVec 32
  dimacs_len : BitVec 32

/-- Project `BVHdrState` onto the shared generated `Spec.BVHdr` record. -/
abbrev BVHdrState.toBVHdr (s : BVHdrState) : Spec.BVHdr :=
  ⟨s.work_base, s.work_end, s.prog_ptr, s.aig_ptr, s.ht_ptr,
   s.atom_base_ptr, s.slice_off_ptr, s.lits_ptr, s.marks_ptr, s.dimacs_start,
   s.n_vars, s.n_nodes, s.n_cwords, s.root_node, s.num_atoms,
   s.aig_len, s.aig_cap, s.ht_mask, s.lits_len, s.lits_cap, s.oom, s.dimacs_len⟩

/-- Lift a generated `Spec.BVHdr` record back into `BVHdrState`. -/
abbrev toBVHdrState (s : Spec.BVHdr) : BVHdrState :=
  ⟨s.work_base, s.work_end, s.prog_ptr, s.aig_ptr, s.ht_ptr,
   s.atom_base_ptr, s.slice_off_ptr, s.lits_ptr, s.marks_ptr, s.dimacs_start,
   s.n_vars, s.n_nodes, s.n_cwords, s.root_node, s.num_atoms,
   s.aig_len, s.aig_cap, s.ht_mask, s.lits_len, s.lits_cap, s.oom, s.dimacs_len⟩

/-- The `10` leading `u64` words of `BVHdrState` (`+0 .. +72`). -/
@[expose] def BVHdrState.u64s (s : BVHdrState) : List (BitVec 64) :=
  [ s.work_base, s.work_end, s.prog_ptr, s.aig_ptr, s.ht_ptr
  , s.atom_base_ptr, s.slice_off_ptr, s.lits_ptr, s.marks_ptr, s.dimacs_start ]

/-- The `12` trailing `u32` words of `BVHdrState` (`+80 .. +124`). -/
@[expose] def BVHdrState.u32s (s : BVHdrState) : List (BitVec 32) :=
  [ s.n_vars, s.n_nodes, s.n_cwords, s.root_node
  , s.num_atoms, s.aig_len, s.aig_cap, s.ht_mask
  , s.lits_len, s.lits_cap, s.oom, s.dimacs_len ]

/-- Exact `128`-byte separation predicate for `BVHdr` at `h`. -/
@[expose] def bvHdrMem (h : BitVec 64) (s : BVHdrState) : Mem 64 → Prop :=
  array64 h s.u64s ⋆ array (t := i32) (h + 80) s.u32s

/-- Packed `u64` encoding `(lhs | (rhs << 32))` of an AIG gate in `aig[idx]`. -/
@[expose] def packAigGate (lhs rhs : UInt32) : BitVec 64 :=
  lhs.toBitVec.setWidth 64 ||| (rhs.toBitVec.setWidth 64 <<< 32)

/-- Predicate stating that `aigWords` matches `g : Ref.Aig` at gate indices `g.A + 1 ..< len`. -/
structure AigWordsMatch (g : Aig) (aigWords : List (BitVec 64)) : Prop where
  bound : g.A + 1 + g.nodes.size ≤ aigWords.length
  gate_eq : ∀ i (hi : i < g.nodes.size),
    aigWords[g.A + 1 + i]'(by have := bound; omega) = packAigGate g.nodes[i].1 g.nodes[i].2

/-- Combined bitblasting workspace layout (`BVHdr`, `atom_base`, `slice_off`, `aig`, `ht`, `lits`
plus padding slices) partitioning `[work_base, work_end)`. -/
structure BVWorkspaceCfg where
  work_base : BitVec 64
  avail : Nat
  n_vars : Nat
  n_nodes : Nat
  aig_cap : Nat
  ht_slots : Nat
  lits_cap : Nat
  atom_bytes : Nat
  slice_bytes : Nat
  aig_ptr : BitVec 64
  ht_ptr : BitVec 64
  lits_ptr : BitVec 64
  lits_bytes : Nat

/-- Separation invariant for the bitblasting workspace `[work_base, work_base + avail)`. -/
@[expose]
def bvBlastMem (cfg : BVWorkspaceCfg) (hdr : BVHdrState) (atomBases sliceOffs : List (BitVec 32))
    (aigWords : List (BitVec 64)) (htSlots litsPool : List (BitVec 32)) : Mem 64 → Prop :=
  bvHdrMem cfg.work_base hdr ⋆
  array (t := i32) (cfg.work_base + 128) atomBases ⋆
  region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
    (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
  array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) sliceOffs ⋆
  region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
    (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
  array64 cfg.aig_ptr aigWords ⋆
  array (t := i32) cfg.ht_ptr htSlots ⋆
  array (t := i32) cfg.lits_ptr litsPool ⋆
  region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
    (cfg.lits_bytes - 4 * cfg.lits_cap)

/-- Consistency invariants on `BVWorkspaceCfg` ensuring exact partition of `[work_base, avail)`. -/
structure BVWorkspaceOk (cfg : BVWorkspaceCfg) (hdr : BVHdrState)
    (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
    (htSlots litsPool : List (BitVec 32)) : Prop where
  fit : cfg.work_base.toNat + cfg.avail < 2 ^ 64
  hdr_wb : hdr.work_base = cfg.work_base
  hdr_we : hdr.work_end = cfg.work_base + BitVec.ofNat 64 cfg.avail
  hdr_ab : hdr.atom_base_ptr = cfg.work_base + 128
  hdr_so : hdr.slice_off_ptr = cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)
  hdr_aig : hdr.aig_ptr = cfg.aig_ptr
  hdr_ht : hdr.ht_ptr = cfg.ht_ptr
  hdr_lits : hdr.lits_ptr = cfg.lits_ptr
  hdr_nv : hdr.n_vars = BitVec.ofNat 32 cfg.n_vars
  hdr_nn : hdr.n_nodes = BitVec.ofNat 32 cfg.n_nodes
  hdr_acap : hdr.aig_cap = BitVec.ofNat 32 cfg.aig_cap
  hdr_htmask : hdr.ht_mask = BitVec.ofNat 32 (cfg.ht_slots - 1)
  hdr_lcap : hdr.lits_cap = BitVec.ofNat 32 cfg.lits_cap
  atom_align : 4 * cfg.n_vars ≤ cfg.atom_bytes
  slice_align : 4 * cfg.n_nodes ≤ cfg.slice_bytes
  aig_ptr_eq :
    cfg.aig_ptr = cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + cfg.slice_bytes)
  ht_ptr_eq : cfg.ht_ptr = cfg.aig_ptr + BitVec.ofNat 64 (8 * cfg.aig_cap)
  lits_ptr_eq : cfg.lits_ptr = cfg.ht_ptr + BitVec.ofNat 64 (4 * cfg.ht_slots)
  lits_fit : 4 * cfg.lits_cap ≤ cfg.lits_bytes
  total_eq : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap +
    4 * cfg.ht_slots + cfg.lits_bytes = cfg.avail
  nv_lt : cfg.n_vars < 2 ^ 32
  nn_lt : cfg.n_nodes < 2 ^ 32
  acap_lt : cfg.aig_cap < 2 ^ 28
  ht_pos : 0 < cfg.ht_slots
  ht_lt : cfg.ht_slots ≤ 2 ^ 30
  ht_mask_lt : ∀ x : BitVec 32, (x &&& BitVec.ofNat 32 (cfg.ht_slots - 1)).toNat < cfg.ht_slots
  lcap_lt : cfg.lits_cap < 2 ^ 32
  ab_len : atomBases.length = cfg.n_vars
  so_len : sliceOffs.length = cfg.n_nodes
  aig_len_eq : aigWords.length = cfg.aig_cap
  ht_len : htSlots.length = cfg.ht_slots
  lits_len : litsPool.length = cfg.lits_cap

/-- Post-bitblast / COI + DIMACS workspace partitioning `[work_base, work_base + avail)` into:
`BVHdr`, prefix scratch `[work_base + 128, aig_ptr)`, active AIG `aigWords[0 .. aig_len)`,
COI marks `[marks_ptr, marks_ptr + aig_len)`, and free space `[marks_ptr + aig_len, work_end)`. -/
@[expose] def bvCoiMem (work_base aig_ptr marks_ptr : BitVec 64) (avail : Nat) (hdr : BVHdrState)
    (aigUsed : List (BitVec 64)) (marks : List UInt8) : Mem 64 → Prop :=
  bvHdrMem work_base hdr ⋆
  region (work_base + 128) (aig_ptr.toNat - (work_base.toNat + 128)) ⋆
  array64 aig_ptr aigUsed ⋆
  bytes marks_ptr marks ⋆
  region (marks_ptr + BitVec.ofNat 64 marks.length)
    (work_base.toNat + avail - (marks_ptr.toNat + marks.length))

/-- Final workspace state after `bv_dimacs_write` succeeds:
`[work_base, dimacs_start)` is free/scratch `BVHdr + prefix + aig + marks + gap`,
and `[dimacs_start, work_end)` holds exact `dimacsBytes`. -/
@[expose] def bvDimacsMem (work_base dimacs_start : BitVec 64) (_avail : Nat)
    (dimacsBytes : List UInt8) : Mem 64 → Prop :=
  region work_base (dimacs_start.toNat - work_base.toNat) ⋆
  bytes dimacs_start dimacsBytes

end

/-! ## 2. `BVHdr` Field Load / Store Lemmas and Region Conversions -/

public section

theorem bvHdrState_u64s_len (s : BVHdrState) : s.u64s.length = 10 := rfl

theorem bvHdrState_u32s_len (s : BVHdrState) : s.u32s.length = 12 := rfl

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

theorem region_to_array32 {a : BitVec 64} (k : Nat) (hk : 4 * k ≤ 2 ^ 64) {m : Mem 64}
    (hm : region a (4 * k) m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ array (t := i32) a xs m := by
  obtain ⟨xs, hlen, hmem⟩ := region_to_int4Array k hk hm
  rw [int4Array_to_array32] at hmem
  exact ⟨xs.map (BitVec.setWidth 32), by simp [hlen], hmem⟩

theorem region_to_bytes {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hm : region a n m) : ∃ bs : List UInt8, bs.length = n ∧ bytes a bs m := by
  obtain ⟨bs, hl, rfl⟩ := hm
  exact ⟨bs, hl, rfl⟩

theorem bvHdrMem_eq_At (h : BitVec 64) (s : BVHdrState) :
    bvHdrMem h s = Eq (s.toBVHdr.At h) := by
  unfold bvHdrMem BVHdrState.u64s BVHdrState.u32s Spec.BVHdr.At Spec.BVHdr.toBytes
    BVHdrState.toBVHdr
  have hb4 : i32.bytes = 4 := rfl
  have hw4 : ∀ v : BitVec 32, BitVec.setWidth (8 * i32.bytes) (toBits i32 v) = v :=
    BitVec.setWidth_eq
  simp only [array64, array, cell64, cell, Std.ExtHashMap.sep_emp,
    Std.ExtHashMap.sep_assoc, BitVec.add_assoc, hw4, hb4]
  repeat rw [Mem.At_append_sep _ _ _
    (by simp only [List.length_append, Int.toBytes_length]; decide)]
  simp only [List.length_append, Int.toBytes_length, Std.ExtHashMap.sep_assoc, BitVec.add_assoc]
  rfl

theorem bvHdrMem_eq_bytes (h : BitVec 64) (s : BVHdrState) :
    bvHdrMem h s = bytes h s.toBVHdr.toBytes := bvHdrMem_eq_At h s

theorem bvHdrMem_to_region {h : BitVec 64} {s : BVHdrState} {m : Mem 64}
    (hm : bvHdrMem h s m) : region h 128 m :=
  Spec.BVHdr.toBytes_length s.toBVHdr ▸ bytes_to_region ((congrFun (bvHdrMem_eq_At h s) m).mp hm)

attribute [local framecalc →] bvHdrMem_to_region

theorem region_to_bvHdrMem {h : BitVec 64} {m : Mem 64} (hm : region h 128 m) :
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

private theorem store_hdr_u32 (i : Nat) (hi : i < 12) (off : BitVec 64)
    (hoff : off = 80#64 + BitVec.ofNat 64 (4 * i)) (v : BitVec 32)
    (hm : (bvHdrMem h s ⋆ R) m)
    (s' : BVHdrState) (hs64 : s'.u64s = s.u64s) (hs' : s'.u32s = s.u32s.set i v) :
    storeOk m i32 (h + off) ∧ (bvHdrMem h s' ⋆ R) (storeMem m i32 (h + off) v) := by
  unfold bvHdrMem at hm ⊢
  rw [sep_comm (array64 h s.u64s), sep_assoc] at hm
  rw [hoff, ← BitVec.add_assoc]
  obtain ⟨hok, hm'⟩ :=
    store_array (t := i32) v (by decide) (by rw [bvHdrState_u32s_len]; exact hi) hm
  refine ⟨hok, ?_⟩
  rw [hs64, hs', sep_comm (array64 h s.u64s), sep_assoc]
  exact hm'

@[c0_load] theorem load_hdr_work_base (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 h = some s.work_base := by
  have h0 := load_hdr_u64 0 (by decide) 0#64 rfl hm
  rwa [BitVec.add_zero] at h0

@[c0_load] theorem load_hdr_work_end (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 8#64) = some s.work_end :=
  load_hdr_u64 1 (by decide) 8#64 rfl hm

@[c0_load] theorem load_hdr_prog_ptr (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 16#64) = some s.prog_ptr :=
  load_hdr_u64 2 (by decide) 16#64 rfl hm

@[c0_load] theorem load_hdr_aig_ptr (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 24#64) = some s.aig_ptr :=
  load_hdr_u64 3 (by decide) 24#64 rfl hm

@[c0_load] theorem load_hdr_ht_ptr (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 32#64) = some s.ht_ptr :=
  load_hdr_u64 4 (by decide) 32#64 rfl hm

@[c0_load] theorem load_hdr_atom_base_ptr (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 40#64) = some s.atom_base_ptr :=
  load_hdr_u64 5 (by decide) 40#64 rfl hm

@[c0_load] theorem load_hdr_slice_off_ptr (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 48#64) = some s.slice_off_ptr :=
  load_hdr_u64 6 (by decide) 48#64 rfl hm

@[c0_load] theorem load_hdr_lits_ptr (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 56#64) = some s.lits_ptr :=
  load_hdr_u64 7 (by decide) 56#64 rfl hm

@[c0_load] theorem load_hdr_marks_ptr (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 64#64) = some s.marks_ptr :=
  load_hdr_u64 8 (by decide) 64#64 rfl hm

@[c0_load] theorem load_hdr_dimacs_start (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 72#64) = some s.dimacs_start :=
  load_hdr_u64 9 (by decide) 72#64 rfl hm

@[c0_load] theorem load_hdr_n_vars (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 80#64) = some s.n_vars :=
  load_hdr_u32 0 (by decide) 80#64 rfl hm

@[c0_load] theorem load_hdr_n_nodes (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 84#64) = some s.n_nodes :=
  load_hdr_u32 1 (by decide) 84#64 rfl hm

@[c0_load] theorem load_hdr_n_cwords (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 88#64) = some s.n_cwords :=
  load_hdr_u32 2 (by decide) 88#64 rfl hm

@[c0_load] theorem load_hdr_root_node (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 92#64) = some s.root_node :=
  load_hdr_u32 3 (by decide) 92#64 rfl hm

@[c0_load] theorem load_hdr_num_atoms (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 96#64) = some s.num_atoms :=
  load_hdr_u32 4 (by decide) 96#64 rfl hm

@[c0_load] theorem load_hdr_aig_len (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 100#64) = some s.aig_len :=
  load_hdr_u32 5 (by decide) 100#64 rfl hm

@[c0_load] theorem load_hdr_aig_cap (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 104#64) = some s.aig_cap :=
  load_hdr_u32 6 (by decide) 104#64 rfl hm

@[c0_load] theorem load_hdr_ht_mask (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 108#64) = some s.ht_mask :=
  load_hdr_u32 7 (by decide) 108#64 rfl hm

@[c0_load] theorem load_hdr_lits_len (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 112#64) = some s.lits_len :=
  load_hdr_u32 8 (by decide) 112#64 rfl hm

@[c0_load] theorem load_hdr_lits_cap (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 116#64) = some s.lits_cap :=
  load_hdr_u32 9 (by decide) 116#64 rfl hm

@[c0_load] theorem load_hdr_oom (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 120#64) = some s.oom :=
  load_hdr_u32 10 (by decide) 120#64 rfl hm

@[c0_load] theorem load_hdr_dimacs_len (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 124#64) = some s.dimacs_len :=
  load_hdr_u32 11 (by decide) 124#64 rfl hm

@[c0_store] theorem store_hdr_work_base (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 h ∧
      (bvHdrMem h { s with work_base := v } ⋆ R) (storeMem m i64 h v) := by
  simpa [BitVec.add_zero] using
    store_hdr_u64 0 (by decide) 0#64 rfl v hm { s with work_base := v } rfl rfl

@[c0_store] theorem store_hdr_work_end (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 8#64) ∧
      (bvHdrMem h { s with work_end := v } ⋆ R) (storeMem m i64 (h + 8#64) v) :=
  store_hdr_u64 1 (by decide) 8#64 rfl v hm { s with work_end := v } rfl rfl

@[c0_store] theorem store_hdr_prog_ptr (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 16#64) ∧
      (bvHdrMem h { s with prog_ptr := v } ⋆ R) (storeMem m i64 (h + 16#64) v) :=
  store_hdr_u64 2 (by decide) 16#64 rfl v hm { s with prog_ptr := v } rfl rfl

@[c0_store] theorem store_hdr_aig_ptr (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 24#64) ∧
      (bvHdrMem h { s with aig_ptr := v } ⋆ R) (storeMem m i64 (h + 24#64) v) :=
  store_hdr_u64 3 (by decide) 24#64 rfl v hm { s with aig_ptr := v } rfl rfl

@[c0_store] theorem store_hdr_ht_ptr (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 32#64) ∧
      (bvHdrMem h { s with ht_ptr := v } ⋆ R) (storeMem m i64 (h + 32#64) v) :=
  store_hdr_u64 4 (by decide) 32#64 rfl v hm { s with ht_ptr := v } rfl rfl

@[c0_store] theorem store_hdr_atom_base_ptr (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 40#64) ∧
      (bvHdrMem h { s with atom_base_ptr := v } ⋆ R) (storeMem m i64 (h + 40#64) v) :=
  store_hdr_u64 5 (by decide) 40#64 rfl v hm { s with atom_base_ptr := v } rfl rfl

@[c0_store] theorem store_hdr_slice_off_ptr (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 48#64) ∧
      (bvHdrMem h { s with slice_off_ptr := v } ⋆ R) (storeMem m i64 (h + 48#64) v) :=
  store_hdr_u64 6 (by decide) 48#64 rfl v hm { s with slice_off_ptr := v } rfl rfl

@[c0_store] theorem store_hdr_lits_ptr (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 56#64) ∧
      (bvHdrMem h { s with lits_ptr := v } ⋆ R) (storeMem m i64 (h + 56#64) v) :=
  store_hdr_u64 7 (by decide) 56#64 rfl v hm { s with lits_ptr := v } rfl rfl

@[c0_store] theorem store_hdr_marks_ptr (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 64#64) ∧
      (bvHdrMem h { s with marks_ptr := v } ⋆ R) (storeMem m i64 (h + 64#64) v) :=
  store_hdr_u64 8 (by decide) 64#64 rfl v hm { s with marks_ptr := v } rfl rfl

@[c0_store] theorem store_hdr_dimacs_start (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 72#64) ∧
      (bvHdrMem h { s with dimacs_start := v } ⋆ R) (storeMem m i64 (h + 72#64) v) :=
  store_hdr_u64 9 (by decide) 72#64 rfl v hm { s with dimacs_start := v } rfl rfl

@[c0_store] theorem store_hdr_n_vars (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 80#64) ∧
      (bvHdrMem h { s with n_vars := v } ⋆ R) (storeMem m i32 (h + 80#64) v) :=
  store_hdr_u32 0 (by decide) 80#64 rfl v hm { s with n_vars := v } rfl rfl

@[c0_store] theorem store_hdr_n_nodes (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 84#64) ∧
      (bvHdrMem h { s with n_nodes := v } ⋆ R) (storeMem m i32 (h + 84#64) v) :=
  store_hdr_u32 1 (by decide) 84#64 rfl v hm { s with n_nodes := v } rfl rfl

@[c0_store] theorem store_hdr_n_cwords (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 88#64) ∧
      (bvHdrMem h { s with n_cwords := v } ⋆ R) (storeMem m i32 (h + 88#64) v) :=
  store_hdr_u32 2 (by decide) 88#64 rfl v hm { s with n_cwords := v } rfl rfl

@[c0_store] theorem store_hdr_root_node (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 92#64) ∧
      (bvHdrMem h { s with root_node := v } ⋆ R) (storeMem m i32 (h + 92#64) v) :=
  store_hdr_u32 3 (by decide) 92#64 rfl v hm { s with root_node := v } rfl rfl

@[c0_store] theorem store_hdr_num_atoms (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 96#64) ∧
      (bvHdrMem h { s with num_atoms := v } ⋆ R) (storeMem m i32 (h + 96#64) v) :=
  store_hdr_u32 4 (by decide) 96#64 rfl v hm { s with num_atoms := v } rfl rfl

@[c0_store] theorem store_hdr_aig_len (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 100#64) ∧
      (bvHdrMem h { s with aig_len := v } ⋆ R) (storeMem m i32 (h + 100#64) v) :=
  store_hdr_u32 5 (by decide) 100#64 rfl v hm { s with aig_len := v } rfl rfl

@[c0_store] theorem store_hdr_aig_cap (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 104#64) ∧
      (bvHdrMem h { s with aig_cap := v } ⋆ R) (storeMem m i32 (h + 104#64) v) :=
  store_hdr_u32 6 (by decide) 104#64 rfl v hm { s with aig_cap := v } rfl rfl

@[c0_store] theorem store_hdr_ht_mask (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 108#64) ∧
      (bvHdrMem h { s with ht_mask := v } ⋆ R) (storeMem m i32 (h + 108#64) v) :=
  store_hdr_u32 7 (by decide) 108#64 rfl v hm { s with ht_mask := v } rfl rfl

@[c0_store] theorem store_hdr_lits_len (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 112#64) ∧
      (bvHdrMem h { s with lits_len := v } ⋆ R) (storeMem m i32 (h + 112#64) v) :=
  store_hdr_u32 8 (by decide) 112#64 rfl v hm { s with lits_len := v } rfl rfl

@[c0_store] theorem store_hdr_lits_cap (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 116#64) ∧
      (bvHdrMem h { s with lits_cap := v } ⋆ R) (storeMem m i32 (h + 116#64) v) :=
  store_hdr_u32 9 (by decide) 116#64 rfl v hm { s with lits_cap := v } rfl rfl

@[c0_store] theorem store_hdr_oom (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 120#64) ∧
      (bvHdrMem h { s with oom := v } ⋆ R) (storeMem m i32 (h + 120#64) v) :=
  store_hdr_u32 10 (by decide) 120#64 rfl v hm { s with oom := v } rfl rfl

@[c0_store] theorem store_hdr_dimacs_len (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 124#64) ∧
      (bvHdrMem h { s with dimacs_len := v } ⋆ R) (storeMem m i32 (h + 124#64) v) :=
  store_hdr_u32 11 (by decide) 124#64 rfl v hm { s with dimacs_len := v } rfl rfl

@[c0_load] theorem load_hdr_work_end_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 8) = some s.work_end := load_hdr_work_end hm

@[c0_load] theorem load_hdr_prog_ptr_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 16) = some s.prog_ptr := load_hdr_prog_ptr hm

@[c0_load] theorem load_hdr_aig_ptr_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 24) = some s.aig_ptr := load_hdr_aig_ptr hm

@[c0_load] theorem load_hdr_ht_ptr_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 32) = some s.ht_ptr := load_hdr_ht_ptr hm

@[c0_load] theorem load_hdr_atom_base_ptr_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 40) = some s.atom_base_ptr := load_hdr_atom_base_ptr hm

@[c0_load] theorem load_hdr_slice_off_ptr_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 48) = some s.slice_off_ptr := load_hdr_slice_off_ptr hm

@[c0_load] theorem load_hdr_lits_ptr_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 56) = some s.lits_ptr := load_hdr_lits_ptr hm

@[c0_load] theorem load_hdr_marks_ptr_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 64) = some s.marks_ptr := load_hdr_marks_ptr hm

@[c0_load] theorem load_hdr_dimacs_start_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + 72) = some s.dimacs_start := load_hdr_dimacs_start hm

@[c0_load] theorem load_hdr_n_vars_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 80) = some s.n_vars := load_hdr_n_vars hm

@[c0_load] theorem load_hdr_n_nodes_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 84) = some s.n_nodes := load_hdr_n_nodes hm

@[c0_load] theorem load_hdr_n_cwords_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 88) = some s.n_cwords := load_hdr_n_cwords hm

@[c0_load] theorem load_hdr_root_node_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 92) = some s.root_node := load_hdr_root_node hm

@[c0_load] theorem load_hdr_num_atoms_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 96) = some s.num_atoms := load_hdr_num_atoms hm

@[c0_load] theorem load_hdr_aig_len_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 100) = some s.aig_len := load_hdr_aig_len hm

@[c0_load] theorem load_hdr_aig_cap_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 104) = some s.aig_cap := load_hdr_aig_cap hm

@[c0_load] theorem load_hdr_ht_mask_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 108) = some s.ht_mask := load_hdr_ht_mask hm

@[c0_load] theorem load_hdr_lits_len_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 112) = some s.lits_len := load_hdr_lits_len hm

@[c0_load] theorem load_hdr_lits_cap_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 116) = some s.lits_cap := load_hdr_lits_cap hm

@[c0_load] theorem load_hdr_oom_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 120) = some s.oom := load_hdr_oom hm

@[c0_load] theorem load_hdr_dimacs_len_ofNat (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + 124) = some s.dimacs_len := load_hdr_dimacs_len hm

@[c0_store] theorem store_hdr_work_end_ofNat (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 8) ∧
      (bvHdrMem h { s with work_end := v } ⋆ R) (storeMem m i64 (h + 8) v) :=
  store_hdr_work_end v hm

@[c0_store] theorem store_hdr_prog_ptr_ofNat (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 16) ∧
      (bvHdrMem h { s with prog_ptr := v } ⋆ R) (storeMem m i64 (h + 16) v) :=
  store_hdr_prog_ptr v hm

@[c0_store] theorem store_hdr_aig_ptr_ofNat (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 24) ∧
      (bvHdrMem h { s with aig_ptr := v } ⋆ R) (storeMem m i64 (h + 24) v) :=
  store_hdr_aig_ptr v hm

@[c0_store] theorem store_hdr_ht_ptr_ofNat (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 32) ∧
      (bvHdrMem h { s with ht_ptr := v } ⋆ R) (storeMem m i64 (h + 32) v) :=
  store_hdr_ht_ptr v hm

@[c0_store] theorem store_hdr_atom_base_ptr_ofNat (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 40) ∧
      (bvHdrMem h { s with atom_base_ptr := v } ⋆ R) (storeMem m i64 (h + 40) v) :=
  store_hdr_atom_base_ptr v hm

@[c0_store] theorem store_hdr_slice_off_ptr_ofNat (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 48) ∧
      (bvHdrMem h { s with slice_off_ptr := v } ⋆ R) (storeMem m i64 (h + 48) v) :=
  store_hdr_slice_off_ptr v hm

@[c0_store] theorem store_hdr_lits_ptr_ofNat (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 56) ∧
      (bvHdrMem h { s with lits_ptr := v } ⋆ R) (storeMem m i64 (h + 56) v) :=
  store_hdr_lits_ptr v hm

@[c0_store] theorem store_hdr_marks_ptr_ofNat (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 64) ∧
      (bvHdrMem h { s with marks_ptr := v } ⋆ R) (storeMem m i64 (h + 64) v) :=
  store_hdr_marks_ptr v hm

@[c0_store] theorem store_hdr_dimacs_start_ofNat (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i64 (h + 72) ∧
      (bvHdrMem h { s with dimacs_start := v } ⋆ R) (storeMem m i64 (h + 72) v) :=
  store_hdr_dimacs_start v hm

@[c0_store] theorem store_hdr_n_vars_ofNat (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 80) ∧
      (bvHdrMem h { s with n_vars := v } ⋆ R) (storeMem m i32 (h + 80) v) :=
  store_hdr_n_vars v hm

@[c0_store] theorem store_hdr_n_nodes_ofNat (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 84) ∧
      (bvHdrMem h { s with n_nodes := v } ⋆ R) (storeMem m i32 (h + 84) v) :=
  store_hdr_n_nodes v hm

@[c0_store] theorem store_hdr_n_cwords_ofNat (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 88) ∧
      (bvHdrMem h { s with n_cwords := v } ⋆ R) (storeMem m i32 (h + 88) v) :=
  store_hdr_n_cwords v hm

@[c0_store] theorem store_hdr_root_node_ofNat (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 92) ∧
      (bvHdrMem h { s with root_node := v } ⋆ R) (storeMem m i32 (h + 92) v) :=
  store_hdr_root_node v hm

@[c0_store] theorem store_hdr_num_atoms_ofNat (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 96) ∧
      (bvHdrMem h { s with num_atoms := v } ⋆ R) (storeMem m i32 (h + 96) v) :=
  store_hdr_num_atoms v hm

@[c0_store] theorem store_hdr_aig_len_ofNat (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 100) ∧
      (bvHdrMem h { s with aig_len := v } ⋆ R) (storeMem m i32 (h + 100) v) :=
  store_hdr_aig_len v hm

@[c0_store] theorem store_hdr_aig_cap_ofNat (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 104) ∧
      (bvHdrMem h { s with aig_cap := v } ⋆ R) (storeMem m i32 (h + 104) v) :=
  store_hdr_aig_cap v hm

@[c0_store] theorem store_hdr_ht_mask_ofNat (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 108) ∧
      (bvHdrMem h { s with ht_mask := v } ⋆ R) (storeMem m i32 (h + 108) v) :=
  store_hdr_ht_mask v hm

@[c0_store] theorem store_hdr_lits_len_ofNat (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 112) ∧
      (bvHdrMem h { s with lits_len := v } ⋆ R) (storeMem m i32 (h + 112) v) :=
  store_hdr_lits_len v hm

@[c0_store] theorem store_hdr_lits_cap_ofNat (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 116) ∧
      (bvHdrMem h { s with lits_cap := v } ⋆ R) (storeMem m i32 (h + 116) v) :=
  store_hdr_lits_cap v hm

@[c0_store] theorem store_hdr_oom_ofNat (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 120) ∧
      (bvHdrMem h { s with oom := v } ⋆ R) (storeMem m i32 (h + 120) v) :=
  store_hdr_oom v hm

@[c0_store] theorem store_hdr_dimacs_len_ofNat (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 124) ∧
      (bvHdrMem h { s with dimacs_len := v } ⋆ R) (storeMem m i32 (h + 124) v) :=
  store_hdr_dimacs_len v hm

end HdrLoadStore

/-! ## 3. Workspace Phase Transitions and Kissat Handoff -/

private theorem reg_of_arr64 {a : BitVec 64} {xs : List (BitVec 64)} {n : Nat}
    (hn : xs.length = n) (hfit : 8 * n ≤ 2 ^ 64) (m : Mem 64) (h : array64 a xs m) :
    region a (8 * n) m := by
  have hb := FC.array64_to_bytes a xs (by omega) m h
  simpa [FC.bytesOf_i64_length, hn] using bytes_to_region hb

private theorem reg_of_arri32 {a : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    (hn : xs.length = n) (hfit : 4 * n ≤ 2 ^ 64) (m : Mem 64)
    (h : array (t := i32) a xs m) :
    region a (4 * n) m := by
  have hb := FC.array_i32_to_bytes a xs (by omega) m h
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
  have hfit := hok.fit; have htot := hok.total_eq
  have ha := hok.atom_align; have hs := hok.slice_align
  obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp (sep_ac hm :
    ((array (t := i32) (cfg.work_base + 128) atomBases ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        (cfg.atom_bytes - 4 * cfg.n_vars)) ⋆
      (array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) sliceOffs ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
        (cfg.slice_bytes - 4 * cfg.n_nodes))) m)
  have hra := rjoin (sep_mono (reg_of_arri32 hok.ab_len (by omega)) hma)
    (ptr_add_ofNat cfg.work_base 128 (4 * cfg.n_vars)).symm cfg.atom_bytes (by omega) (by omega)
  have hrb := rjoin (sep_mono (reg_of_arri32 hok.so_len (by omega)) hmb)
    (ptr_add_ofNat cfg.work_base (128 + cfg.atom_bytes) (4 * cfg.n_nodes)).symm
    cfg.slice_bytes (by omega) (by omega)
  exact rjoin (sep_iff.mpr ⟨ma, mb, hua, hda, hra, hrb⟩)
    (ptr_add_ofNat cfg.work_base 128 cfg.atom_bytes).symm
    (cfg.atom_bytes + cfg.slice_bytes) rfl (by omega)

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
  have hra := rjoin (sep_mono2 (reg_of_arr64 hxs (by omega))
    (reg_of_arri32 hok.ht_len (by omega)) _ hma) hht (8 * k + 4 * cfg.ht_slots) rfl (by omega)
  have hrb := rjoin (sep_mono (reg_of_arri32 hok.lits_len (by omega)) hmb)
    rfl cfg.lits_bytes (by omega) (by omega)
  exact rjoin (sep_iff.mpr ⟨ma, mb, hua, hda, hra, hrb⟩)
    (by rw [hok.lits_ptr_eq, hht, ptr_add_ofNat]) tot htot_eq hfit_tot

/-- Collapse the entire `bvBlastMem` workspace back into `region cfg.work_base cfg.avail`
(used on early exit / trivial UNSAT / trivial SAT / OOM). -/
theorem bvBlastMem_to_region {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hm : bvBlastMem cfg hdr atomBases sliceOffs aigWords htSlots litsPool m) :
    region cfg.work_base cfg.avail m := by
  have hfit := hok.fit; have htot := hok.total_eq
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
    rfl (128 + cfg.atom_bytes + cfg.slice_bytes) (by omega) (by omega)
  have htail := blast_tail_to_reg cfg.aig_cap (8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes)
    hok hok.aig_len_eq hok.ht_ptr_eq rfl (by omega) _ hmb
  exact rjoin (sep_iff.mpr ⟨ma, mb, hua, hda, hpre, htail⟩)
    hok.aig_ptr_eq cfg.avail (by omega) (by omega)

/-- Transition from bitblasting workspace `bvBlastMem` to COI/DIMACS workspace `bvCoiMem`,
preserving `aigUsed := aigWords.take aigLen`, splitting off `[marks_ptr, marks_ptr + aigLen)` for
COI marking (when `marks_ptr + aigLen ≤ work_end`), and keeping the remaining space as a region. -/
theorem bvBlastMem_to_coiMem {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {aigLen : Nat} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (hlen : aigLen ≤ cfg.aig_cap)
    (hm_fit : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * aigLen + aigLen ≤ cfg.avail)
    (hm : bvBlastMem cfg hdr atomBases sliceOffs aigWords htSlots litsPool m) :
    ∃ marks0 : List UInt8, marks0.length = aigLen ∧
      bvCoiMem cfg.work_base cfg.aig_ptr (cfg.aig_ptr + BitVec.ofNat 64 (8 * aigLen))
        cfg.avail hdr (aigWords.take aigLen) marks0 m := by
  have hfit := hok.fit; have htot := hok.total_eq
  have hwb_lt := cfg.work_base.isLt; have haig_lt := cfg.aig_ptr.isLt
  have haig_toNat :
      cfg.aig_ptr.toNat = cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes := by
    rw [hok.aig_ptr_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  let marksPtr := cfg.aig_ptr + BitVec.ofNat 64 (8 * aigLen)
  have hmptr_toNat : marksPtr.toNat = cfg.aig_ptr.toNat + 8 * aigLen := by
    dsimp only [marksPtr]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have htake : (aigWords.take aigLen).length = aigLen := by
    rw [List.length_take, hok.aig_len_eq]; omega
  have hdrop : (aigWords.drop aigLen).length = cfg.aig_cap - aigLen := by
    rw [List.length_drop, hok.aig_len_eq]
  have hht_eq : cfg.ht_ptr = marksPtr + BitVec.ofNat 64 (8 * (cfg.aig_cap - aigLen)) := by
    dsimp only [marksPtr]; rw [hok.ht_ptr_eq, ptr_add_ofNat]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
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
      omega
    rw [hpre_eq]
    exact sep_mono (fun _ => sep_mono_r (blast_pre_to_reg hok)) hml
  have htail := blast_tail_to_reg (cfg.aig_cap - aigLen)
    (cfg.work_base.toNat + cfg.avail - marksPtr.toNat)
    hok hdrop hht_eq (by omega) (by omega) _ hmr
  have hsp : (region marksPtr aigLen ⋆ region (marksPtr + BitVec.ofNat 64 aigLen)
      (cfg.work_base.toNat + cfg.avail - (marksPtr.toNat + aigLen))) mr :=
    (congrFun (region_merge_eq (by omega) (by omega)) mr).mpr htail
  obtain ⟨m1, m2, hu1, hd1, ⟨marks0, hlen0, hbytes0⟩, hm2⟩ := sep_iff.mp hsp
  refine ⟨marks0, hlen0, ?_⟩
  unfold bvCoiMem
  have hmr' : (bytes marksPtr marks0 ⋆ region (marksPtr + BitVec.ofNat 64 marks0.length)
      (cfg.work_base.toNat + cfg.avail - (marksPtr.toNat + marks0.length))) mr := by
    rw [hlen0]; exact sep_iff.mpr ⟨m1, m2, hu1, hd1, hbytes0.symm, hm2⟩
  dsimp only [marksPtr] at hmr'
  exact sep_ac (sep_iff.mpr ⟨ml, mr, hul, hdl, hml', hmr'⟩)

/-- Collapse all non-DIMACS workspace slices (`BVHdr`, prefix, `aig`, `marks`, and free gap)
into `region work_base (dimacs_start - work_base)` for the `kissat_solve_bytes` handoff. -/
theorem bvCoiMem_to_kissatHandoff {work_base aig_ptr marks_ptr dimacs_start : BitVec 64}
    {avail : Nat} {hdr : BVHdrState} {aigUsed : List (BitVec 64)} {marks dimacsBytes : List UInt8}
    {m : Mem 64}
    (hfit : work_base.toNat + avail < 2 ^ 64)
    (haig : work_base.toNat + 128 ≤ aig_ptr.toNat)
    (haig_eq : marks_ptr = aig_ptr + BitVec.ofNat 64 (8 * aigUsed.length))
    (haig_ub : aig_ptr.toNat + 8 * aigUsed.length ≤ work_base.toNat + avail)
    (hmarks_ub : marks_ptr.toNat + marks.length ≤ dimacs_start.toNat)
    (hdend : dimacs_start.toNat + dimacsBytes.length = work_base.toNat + avail)
    (hm : (bvHdrMem work_base hdr ⋆
      region (work_base + 128) (aig_ptr.toNat - (work_base.toNat + 128)) ⋆
      array64 aig_ptr aigUsed ⋆
      bytes marks_ptr marks ⋆
      region (marks_ptr + BitVec.ofNat 64 marks.length)
        (dimacs_start.toNat - (marks_ptr.toNat + marks.length)) ⋆
      bytes dimacs_start dimacsBytes) m) :
    bvDimacsMem work_base dimacs_start avail dimacsBytes m := by
  have := work_base.isLt; have := aig_ptr.isLt; have := dimacs_start.isLt
  have hmptr : marks_ptr.toNat = aig_ptr.toNat + 8 * aigUsed.length := by
    rw [haig_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have haig_wb :
      aig_ptr = work_base + BitVec.ofNat 64 (aig_ptr.toNat - work_base.toNat) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨ma, md, hua, hda, hma, hmd⟩ := sep_iff.mp (sep_ac hm :
    (((bvHdrMem work_base hdr ⋆
      region (work_base + 128) (aig_ptr.toNat - (work_base.toNat + 128))) ⋆
      (array64 aig_ptr aigUsed ⋆
      (bytes marks_ptr marks ⋆
       region (marks_ptr + BitVec.ofNat 64 marks.length)
         (dimacs_start.toNat - (marks_ptr.toNat + marks.length))))) ⋆
      bytes dimacs_start dimacsBytes) m)
  obtain ⟨mp, mt, hup, hdp, hmp, hmt⟩ := sep_iff.mp hma
  obtain ⟨m1, m2, hu1, hd1, hm1, hm2⟩ := sep_iff.mp hmt
  have hp := rjoin (sep_mono (fun _ => bvHdrMem_to_region) hmp) rfl
    (aig_ptr.toNat - work_base.toNat) (by omega) (by omega)
  have hm2r := rjoin (sep_mono (fun _ => bytes_to_region) hm2) rfl
    (dimacs_start.toNat - marks_ptr.toNat) (by omega) (by omega)
  have ht := rjoin (sep_iff.mpr ⟨m1, m2, hu1, hd1, reg_of_arr64 rfl (by omega) _ hm1, hm2r⟩)
    haig_eq (dimacs_start.toNat - aig_ptr.toNat) (by omega) (by omega)
  have hall := rjoin (sep_iff.mpr ⟨mp, mt, hup, hdp, hp, ht⟩) haig_wb
    (dimacs_start.toNat - work_base.toNat) (by omega) (by omega)
  unfold bvDimacsMem
  exact sep_iff.mpr ⟨ma, md, hua, hda, hall, hmd⟩

/-- Collapse `bvDimacsMem` (`region work_base kcap ⋆ bytes dimacs_start dimacsBytes`) back into
`region work_base avail` after `kissat_solve_bytes` returns. -/
theorem bvDimacsMem_to_region {work_base dimacs_start : BitVec 64} {avail : Nat}
    {dimacsBytes : List UInt8} {m : Mem 64}
    (hfit : work_base.toNat + avail < 2 ^ 64)
    (hle : work_base.toNat ≤ dimacs_start.toNat)
    (hdend : dimacs_start.toNat + dimacsBytes.length = work_base.toNat + avail)
    (hm : bvDimacsMem work_base dimacs_start avail dimacsBytes m) :
    region work_base avail m := by
  unfold bvDimacsMem at hm
  framecalc using hm

/-- Split `region work_ptr wlen` into leading 8-byte alignment pad + `region work_base avail`. -/
theorem region_work_split_pad {work_ptr : BitVec 64} {wlen : Nat} {m : Mem 64}
    (pad : Nat) (hpad : pad ≤ wlen) (hfit : wlen ≤ 2 ^ 64)
    (hm : region work_ptr wlen m) :
    (region work_ptr pad ⋆ region (work_ptr + BitVec.ofNat 64 pad) (wlen - pad)) m :=
  (congrFun (region_merge_eq (a := work_ptr) (n1 := pad) (n2 := wlen - pad) (n := wlen)
    (by omega) hfit) m).mpr hm

/-- Merge leading 8-byte alignment pad + `region work_base avail` into `region work_ptr wlen`. -/
theorem region_work_merge_pad {work_ptr : BitVec 64} {wlen : Nat} {m : Mem 64}
    (pad : Nat) (hpad : pad ≤ wlen) (hfit : wlen ≤ 2 ^ 64)
    (hm : (region work_ptr pad ⋆ region (work_ptr + BitVec.ofNat 64 pad) (wlen - pad)) m) :
    region work_ptr wlen m :=
  (congrFun (region_merge_eq (a := work_ptr) (n1 := pad) (n2 := wlen - pad) (n := wlen)
    (by omega) hfit) m).mp hm

/-! ## 4. Packed AIG Gate Lemmas and Extra Handoff Helpers -/

theorem packAigGate_lo (lhs rhs : UInt32) :
    ((packAigGate lhs rhs) &&& 0xFFFFFFFF#64).setWidth 32 = lhs.toBitVec := by
  unfold packAigGate
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, (by omega : i < 64)]
  have hmask : (0xFFFFFFFF#64).getLsbD i = true := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    rw [show (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  simp [hmask]

theorem packAigGate_hi (lhs rhs : UInt32) :
    (packAigGate lhs rhs >>> 32).setWidth 32 = rhs.toBitVec := by
  unfold packAigGate
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hnot : ¬ (32 + i < 32) := by omega
  have hlt64 : 32 + i < 64 := by omega
  simp [BitVec.getLsbD_ushiftRight, hi, hnot, hlt64]

theorem packAigGate_inj {l1 r1 l2 r2 : UInt32}
    (h : packAigGate l1 r1 = packAigGate l2 r2) : l1 = l2 ∧ r1 = r2 := by
  have hl : l1.toBitVec = l2.toBitVec := by
    rw [← packAigGate_lo l1 r1, ← packAigGate_lo l2 r2, h]
  have hr : r1.toBitVec = r2.toBitVec := by
    rw [← packAigGate_hi l1 r1, ← packAigGate_hi l2 r2, h]
  exact ⟨congrArg UInt32.ofBitVec hl, congrArg UInt32.ofBitVec hr⟩

/-- Store a `u64` at the start of `region a n ⋆ R` when `8 ≤ n`, preserving `region a n ⋆ R`. -/
theorem store_region_u64_head {a v : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : 8 ≤ n) (hfit : n ≤ 2 ^ 64) (hm : (region a n ⋆ R) m) :
    storeOk m i64 a ∧ (region a n ⋆ R) (storeMem m i64 a v) := by
  change wp (fun _ _ _ _ _ _ _ => False) (fun _ m' => (region a n ⋆ R) m')
    (fun _ _ _ _ => False) (.store (t := i64) (.var v) (.var a) (.ret (rs := []) ())) m
  sym =>
    fsteps
    framecalc

/-- Collapse `bvHdrMem work_base hdr ⋆ region (work_base + 128) (avail - 128)` into
`region work_base avail`. -/
theorem bvHdrRegion_to_region {work_base : BitVec 64} {avail : Nat} {hdr : BVHdrState}
    {m : Mem 64} (hle : 128 ≤ avail) (hfit : avail ≤ 2 ^ 64)
    (hm : (bvHdrMem work_base hdr ⋆ region (work_base + 128) (avail - 128)) m) :
    region work_base avail m := by
  framecalc using hm

/-- Collapse `bvHdrMem work_base hdr ⋆ region (work_base + 128) (dstart - (work_base + 128)) ⋆
bytes dstart dimacsBytes` into `bvDimacsMem work_base dstart avail dimacsBytes`. -/
theorem bvHdrDimacs_to_dimacsMem {work_base dstart : BitVec 64} {avail : Nat} {hdr : BVHdrState}
    {dimacsBytes : List UInt8} {m : Mem 64}
    (h128 : work_base.toNat + 128 ≤ dstart.toNat)
    (hm : (bvHdrMem work_base hdr ⋆
      region (work_base + 128) (dstart.toNat - (work_base.toNat + 128)) ⋆
      bytes dstart dimacsBytes) m) :
    bvDimacsMem work_base dstart avail dimacsBytes m := by
  unfold bvDimacsMem
  have := work_base.isLt; have := dstart.isLt
  framecalc using hm

/-- Collapse `bvCoiMem` into `bvHdrMem work_base hdr ⋆ region (work_base + 128) (avail - 128)`
(used when `bv_dimacs_write` returns `false` or takes the `root == 0` path). -/
theorem bvCoiMem_to_hdrRegion {work_base aig_ptr marks_ptr : BitVec 64} {avail : Nat}
    {hdr : BVHdrState} {aigUsed : List (BitVec 64)} {marks : List UInt8} {m : Mem 64}
    (hfit : work_base.toNat + avail < 2 ^ 64)
    (haig : work_base.toNat + 128 ≤ aig_ptr.toNat)
    (haig_eq : marks_ptr = aig_ptr + BitVec.ofNat 64 (8 * aigUsed.length))
    (hmarks_ub : marks_ptr.toNat + marks.length ≤ work_base.toNat + avail)
    (haig_ub : aig_ptr.toNat + 8 * aigUsed.length ≤ work_base.toNat + avail)
    (hm : bvCoiMem work_base aig_ptr marks_ptr avail hdr aigUsed marks m) :
    (bvHdrMem work_base hdr ⋆ region (work_base + 128) (avail - 128)) m := by
  have := work_base.isLt; have := aig_ptr.isLt
  have hmptr : marks_ptr.toNat = aig_ptr.toNat + 8 * aigUsed.length := by
    rw [haig_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have haig_bv :
      aig_ptr = (work_base + 128) + BitVec.ofNat 64 (aig_ptr.toNat - (work_base.toNat + 128)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold bvCoiMem at hm
  obtain ⟨mh, mr, huh, hdh, hmh, hmr⟩ := sep_iff.mp (sep_ac hm :
    (bvHdrMem work_base hdr ⋆
      (region (work_base + 128) (aig_ptr.toNat - (work_base.toNat + 128)) ⋆
      (array64 aig_ptr aigUsed ⋆
      (bytes marks_ptr marks ⋆
       region (marks_ptr + BitVec.ofNat 64 marks.length)
         (work_base.toNat + avail - (marks_ptr.toNat + marks.length)))))) m)
  obtain ⟨mp, mt, hup, hdp, hmp, hmt⟩ := sep_iff.mp hmr
  obtain ⟨m1, m2, hu1, hd1, hm1, hm2⟩ := sep_iff.mp hmt
  have hm2r := rjoin (sep_mono (fun _ => bytes_to_region) hm2) rfl
    (work_base.toNat + avail - marks_ptr.toNat) (by omega) (by omega)
  have ht := rjoin (sep_iff.mpr ⟨m1, m2, hu1, hd1, reg_of_arr64 rfl (by omega) _ hm1, hm2r⟩)
    haig_eq (work_base.toNat + avail - aig_ptr.toNat) (by omega) (by omega)
  exact sep_iff.mpr ⟨mh, mr, huh, hdh, hmh,
    rjoin (sep_iff.mpr ⟨mp, mt, hup, hdp, hmp, ht⟩) haig_bv (avail - 128) (by omega) (by omega)⟩

end

end LeanQbe.T.Examples.Bitblast.Proof
