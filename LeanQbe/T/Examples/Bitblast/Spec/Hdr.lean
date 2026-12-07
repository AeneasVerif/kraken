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
import LeanQbe.T.Frontend.C0.RecordBytesElab

/-!
# Bitblast Workspace State, Heap Predicates & AIG/Header Frame Invariants (`Spec.Hdr`)

Defines `BVHdrState`, `bvHdrMem`, `packAigGate`, `AigWordsMatch`, `BVWorkspaceCfg`,
`bvBlastMem`, `BVWorkspaceOk`, `bvCoiMem`, `bvDimacsMem`, `HdrField`, `Modifies`, `AigInv`, and
`litsSlice` (`0` `Proof.*` imports, `0` `: Spec` contracts).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Ref

public section

/- Logical mirror of the `128`-byte C0 `BVHdr` struct (`10` `u64` fields + `12` `u32` fields),
with `c0_record_bytes!` `BVHdrState.At`, `toBytes`, field setters, and `@[fc_bytes]` lenses. -/
c0_record_bytes! [BVHdrState] "
typedef struct {
  u64 work_base;
  u64 work_end;
  u64 prog_ptr;
  u64 aig_ptr;
  u64 ht_ptr;
  u64 atom_base_ptr;
  u64 slice_off_ptr;
  u64 lits_ptr;
  u64 marks_ptr;
  u64 dimacs_start;
  u32 n_vars;
  u32 n_nodes;
  u32 n_cwords;
  u32 root_node;
  u32 num_atoms;
  u32 aig_len;
  u32 aig_cap;
  u32 ht_mask;
  u32 lits_len;
  u32 lits_cap;
  u32 oom;
  u32 dimacs_len;
} BVHdrState;
"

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

/-- Bridge equating `bvHdrMem h s` with `c0_record_bytes!` `Eq (s.At h)`. -/
theorem bvHdrMem_eq_BVHdrState_At (h : BitVec 64) (s : BVHdrState) :
    bvHdrMem h s = Eq (s.At h) := by
  unfold bvHdrMem BVHdrState.u64s BVHdrState.u32s BVHdrState.At BVHdrState.toBytes
  have hb4 : i32.bytes = 4 := rfl
  have hw4 : ∀ v : BitVec 32, BitVec.setWidth (8 * i32.bytes) (toBits i32 v) = v :=
    BitVec.setWidth_eq
  simp only [array64, array, cell64, cell, Std.ExtHashMap.sep_emp,
    Std.ExtHashMap.sep_assoc, BitVec.add_assoc, hw4, hb4]
  repeat rw [Mem.At_append_sep _ _ _
    (by simp only [List.length_append, Int.toBytes_length]; decide)]
  simp only [List.length_append, Int.toBytes_length, Std.ExtHashMap.sep_assoc, BitVec.add_assoc]
  rfl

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

/-- Separation invariant for the bitblasting workspace with moved header at `hp` and data slices
in `[work_base + 128, work_base + avail)`. -/
@[expose]
def bvBlastMemAt (hp : BitVec 64) (cfg : BVWorkspaceCfg) (hdr : BVHdrState)
    (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
    (htSlots litsPool : List (BitVec 32)) : Mem 64 → Prop :=
  bvHdrMem hp hdr ⋆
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

/-- Separation invariant for the bitblasting workspace `[work_base, work_base + avail)`. -/
@[expose] def bvBlastMem (cfg : BVWorkspaceCfg) (hdr : BVHdrState)
    (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
    (htSlots litsPool : List (BitVec 32)) : Mem 64 → Prop :=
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

/-- Consistency invariants on `BVWorkspaceCfg` parameterized by `pin` (`true` pins `hdr.work_base`
and `[work_base, work_base + avail)` fit; `false` checks data-region fit for moved headers). -/
structure BVWorkspaceOkGen (pin : Bool) (cfg : BVWorkspaceCfg) (hdr : BVHdrState)
    (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
    (htSlots litsPool : List (BitVec 32)) : Prop where
  fit : if pin then cfg.work_base.toNat + cfg.avail < 2 ^ 64
    else 128 ≤ cfg.avail ∧ (cfg.work_base + 128).toNat + (cfg.avail - 128) < 2 ^ 64
  hdr_wb : if pin then hdr.work_base = cfg.work_base else True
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

/-- Canonical pinned workspace consistency invariant (`hdr.work_base = cfg.work_base`). -/
abbrev BVWorkspaceOk := BVWorkspaceOkGen true

/-- Weakening from pinned `BVWorkspaceOk` to header-move-polymorphic `BVWorkspaceOkGen false`. -/
theorem BVWorkspaceOkGen.toUnpinned {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)}
    (hok : BVWorkspaceOk cfg hdr atomBases sliceOffs aigWords htSlots litsPool) :
    BVWorkspaceOkGen false cfg hdr atomBases sliceOffs aigWords htSlots litsPool :=
  have hfit : cfg.work_base.toNat + cfg.avail < 2 ^ 64 := hok.fit
  have htot := hok.total_eq
  have h128 : 128 ≤ cfg.avail := by omega
  have h128_nat : (cfg.work_base + 128).toNat = cfg.work_base.toNat + 128 := by
    rw [BitVec.toNat_add, show (128 : BitVec 64).toNat = 128 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  { hok with
    fit := ⟨h128, by rw [h128_nat]; omega⟩
    hdr_wb := trivial }

/-- Post-bitblast / COI + DIMACS workspace with moved header at `hp` and explicit data-region
base `data_base` + byte size `data_avail` (valid even when `data_base < 128`). -/
@[expose] def bvCoiMemDataAt (hp data_base aig_ptr marks_ptr : BitVec 64) (data_avail : Nat)
    (hdr : BVHdrState) (aigUsed : List (BitVec 64)) (marks : List UInt8) : Mem 64 → Prop :=
  bvHdrMem hp hdr ⋆
  region data_base (aig_ptr.toNat - data_base.toNat) ⋆
  array64 aig_ptr aigUsed ⋆
  bytes marks_ptr marks ⋆
  region (marks_ptr + BitVec.ofNat 64 marks.length)
    (data_base.toNat + data_avail - (marks_ptr.toNat + marks.length))

/-- Post-bitblast / COI + DIMACS workspace with moved header at `hp` and data slices in
`[work_base + 128, work_base + avail)`. -/
@[expose] def bvCoiMemAt (hp work_base aig_ptr marks_ptr : BitVec 64) (avail : Nat)
    (hdr : BVHdrState) (aigUsed : List (BitVec 64)) (marks : List UInt8) : Mem 64 → Prop :=
  bvHdrMem hp hdr ⋆
  region (work_base + 128) (aig_ptr.toNat - (work_base.toNat + 128)) ⋆
  array64 aig_ptr aigUsed ⋆
  bytes marks_ptr marks ⋆
  region (marks_ptr + BitVec.ofNat 64 marks.length)
    (work_base.toNat + avail - (marks_ptr.toNat + marks.length))

/-- Post-bitblast / COI + DIMACS workspace partitioning `[work_base, work_base + avail)`. -/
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

/-- Exact C0 gate-count cap matching `BV_MAX_GATES` (`89478485`). -/
@[expose] def bvMaxGates : Nat := 89478485

/-- Field tags of `BVHdrState` (`22` fields: `10 × u64` + `12 × u32`). -/
inductive HdrField
  | work_base | work_end | prog_ptr | aig_ptr | ht_ptr
  | atom_base_ptr | slice_off_ptr | lits_ptr | marks_ptr | dimacs_start
  | n_vars | n_nodes | n_cwords | root_node | num_atoms
  | aig_len | aig_cap | ht_mask | lits_len | lits_cap | oom | dimacs_len
  deriving DecidableEq

/-- Bitvector type (`BitVec 64` or `BitVec 32`) of a `BVHdrState` field. -/
@[expose] def HdrField.ty : HdrField → Type
  | .work_base | .work_end | .prog_ptr | .aig_ptr | .ht_ptr
  | .atom_base_ptr | .slice_off_ptr | .lits_ptr | .marks_ptr | .dimacs_start => BitVec 64
  | _ => BitVec 32

/-- Field projection `h.get f : f.ty` for `BVHdrState`. -/
@[expose] def BVHdrState.get (h : BVHdrState) (f : HdrField) : f.ty :=
  match f with
  | .work_base => h.work_base
  | .work_end => h.work_end
  | .prog_ptr => h.prog_ptr
  | .aig_ptr => h.aig_ptr
  | .ht_ptr => h.ht_ptr
  | .atom_base_ptr => h.atom_base_ptr
  | .slice_off_ptr => h.slice_off_ptr
  | .lits_ptr => h.lits_ptr
  | .marks_ptr => h.marks_ptr
  | .dimacs_start => h.dimacs_start
  | .n_vars => h.n_vars
  | .n_nodes => h.n_nodes
  | .n_cwords => h.n_cwords
  | .root_node => h.root_node
  | .num_atoms => h.num_atoms
  | .aig_len => h.aig_len
  | .aig_cap => h.aig_cap
  | .ht_mask => h.ht_mask
  | .lits_len => h.lits_len
  | .lits_cap => h.lits_cap
  | .oom => h.oom
  | .dimacs_len => h.dimacs_len

/-- Framing predicate: `h2` agrees with `h1` on every `BVHdrState` field not in `S`. -/
@[expose] def Modifies (S : List HdrField) (h1 h2 : BVHdrState) : Prop :=
  ∀ f : HdrField, f ∉ S → h2.get f = h1.get f

/-- Framing predicate: `h2` agrees with `h1` on every `BVHdr` field except `aig_len` and `oom`. -/
abbrev BVHdrState.AigFrame (h1 h2 : BVHdrState) : Prop :=
  Modifies [.aig_len, .oom] h1 h2

/-- Runtime AIG + untrusted HT invariant (zero `Cache.WF` invariant on `htSlots`!). -/
structure AigInv (hdr : BVHdrState) (g : Aig)
    (aigWords : List (BitVec 64)) (htSlots : List (BitVec 32)) : Prop where
  wf : g.Wf
  num_atoms_eq : hdr.num_atoms.toNat = g.A
  aig_len_eq : hdr.aig_len.toNat = g.A + 1 + g.nodes.size
  aig_len_le_cap : g.A + 1 + g.nodes.size ≤ aigWords.length
  aig_cap_eq : hdr.aig_cap.toNat = aigWords.length
  aig_cap_lt : aigWords.length < bvDimacsBound
  gates_bound : g.nodes.size ≤ bvMaxGates
  words_match : AigWordsMatch g aigWords
  ht_len : htSlots.length = hdr.ht_mask.toNat + 1
  ht_mask_lt : ∀ x : BitVec 32, (x &&& hdr.ht_mask).toNat < htSlots.length
  ht_pos : 0 < htSlots.length
  ht_bound : htSlots.length ≤ 2 ^ 30

/-- Extract `w` `UInt32` literals from `litsPool` starting at offset `off`. -/
@[expose] def litsSlice (litsPool : List (BitVec 32)) (off w : Nat) : List UInt32 :=
  ((litsPool.drop off).take w).map UInt32.ofBitVec

end

end LeanQbe.T.Examples.Bitblast.Spec
