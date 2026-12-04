/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.Base
public import LeanQbe.T.NvKit.Shard
import LeanQbe.T.Logic.MemLemmas

/-!
# `bv2XorTwice` Genuine-CDCL Input Formula, Unsatisfiability & Slab Bridge (`Bitblast.NvCdcl.Input`)

Defines the width-2 bitvector identity `bv2XorTwice`:
`¬(((x ^ (x <<< 1#2)) ^ (x <<< 1#2)) = x)` (`46` `BVP1` words = `184` B) with `8,192` B workspace
(`8,376` B total slab at `0x1000#64`, `0` `Kissat.Proof.*` / `Bitblast.Proofs.*` imports):
- `bvCdclBytes_parse`: kernel `rfl` proof that `BVProg.parse bvCdclBytes = some bvCdclExpr`.
- `bvCdclExpr_unsat`: pure semantic proof of `bvCdclExpr.Unsat`.
- `bvCdcl_not_trivialUnsat`: proves `¬ bvSolveTrivialUnsatCond ...` (short-circuit bypassed).
- `bvCdclInitSlab_rel` & `bvCdcl_mem_sep_of_wslab`: depth-4 `WSlab` ↔ `Mem 64` bridges (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Literal `BVP1` words (`46` words = `184` B) encoding
`¬(((x ^ (x <<< 1#2)) ^ (x <<< 1#2)) = x)` at width `2`. -/
@[expose] def bvCdclWords : List Nat :=
  [ 827348546, 1, 1, 7, 1, 6, 0, 0
  , 0, 2, 1
  , 0, 2, 0, 0, 0
  , 1, 2, 0, 0, 0
  , 19, 2, 0, 1, 0
  , 5, 2, 0, 2, 0
  , 5, 2, 3, 2, 0
  , 22, 1, 4, 0, 0
  , 26, 1, 5, 0, 0 ]

/-- Little-endian byte stream for `bvCdclWords` (`184` bytes). -/
@[expose] def bvCdclBytes : List UInt8 :=
  BVProg.wordsToBytesLE bvCdclWords

/-- Parsed `BVLogicalExpr` for `bv2XorTwice`: `¬(((x ^ (x <<< 1#2)) ^ (x <<< 1#2)) = x)`. -/
@[expose] def bvCdclExpr : BVLogicalExpr :=
  let x : BVExpr 2 := .var 0
  let sh : BVExpr 2 := .shiftLeft x (.const 1#2)
  .not (.literal (@BVPred.bin 2 (.bin (.bin x .xor sh) .xor sh) .eq x))

/-- Kernel `rfl` proof that `bvCdclBytes` parses to `bvCdclExpr`. -/
theorem bvCdclBytes_parse : BVProg.parse bvCdclBytes = some bvCdclExpr := rfl

/-- Direct semantic proof that `bvCdclExpr` is unsatisfiable. -/
theorem bvCdclExpr_unsat : bvCdclExpr.Unsat := by
  intro assign
  simp only [bvCdclExpr, BVLogicalExpr.eval, BVPred.eval, BVExpr.eval,
    BVBinPred.eval, BVBinOp.eval]
  generalize (if h : (assign.get 0).w = 2 then h ▸ (assign.get 0).bv
    else BitVec.truncate 2 (assign.get 0).bv) = x
  revert x
  decide

/-- `bvCdclBytes` is NOT a constant-node trivial UNSAT instance (`bvSolveTrivialUnsatCond` is
false for every pointer/workspace/fuel configuration). -/
theorem bvCdcl_not_trivialUnsat (progPtr workPtr workCap fuel : BitVec 64) :
    ¬ bvSolveTrivialUnsatCond progPtr bvCdclBytes workPtr workCap fuel := by
  intro h
  have h0 := h.2.2.2.2.2.2.2.2.1 0 (by decide)
  revert h0
  decide

/-- Entry program buffer pointer (`0x1000#64 = 4096`). -/
@[expose] def bvCdclProgPtr : BitVec 64 := 0x1000#64

/-- Byte length of `bvCdclBytes` (`184#64`). -/
@[expose] def bvCdclProgLen : BitVec 64 := 184#64

/-- Workspace pointer immediately following `bvCdclBytes` (`0x10B8#64 = 4280`, 8-byte aligned). -/
@[expose] def bvCdclWorkPtr : BitVec 64 := 0x10B8#64

/-- Workspace capacity (`8,192` bytes). -/
@[expose] def bvCdclWorkCap : BitVec 64 := 8192#64

/-- Kissat propagation/search fuel (`1,024`). -/
@[expose] def bvCdclFuel : BitVec 64 := 1024#64

/-- 8-byte-aligned Kissat `M6HdrExt` base inside the workspace (`bvCdclWorkPtr`, `pad = 0`). -/
@[expose] def bvCdclWorkBase : BitVec 64 := bvCdclWorkPtr

/-- Kissat `FullHdr` base inside the workspace (`bvCdclWorkBase + 2304 = 6584`). -/
@[expose] def bvCdclHdrPtr : BitVec 64 := bvCdclWorkBase + 2304#64

/-- Address where `bv_dimacs_write` emits the `135`-byte `p cnf 12 13` CNF (`0x3031#64`). -/
@[expose] def bvCdclDimacsPtr : BitVec 64 := 0x3031#64

/-- Exact `135`-byte DIMACS CNF emitted by Bitblast (`p cnf 12 13`) and handed to Kissat. -/
@[expose] def bvCdclDimacsBytes : List UInt8 :=
  [ 112, 32, 99, 110, 102, 32, 49, 50, 32, 49, 51, 10
  , 45, 50, 32, 51, 32, 54, 32, 48, 10
  , 45, 50, 32, 45, 51, 32, 45, 54, 32, 48, 10
  , 50, 32, 45, 51, 32, 54, 32, 48, 10
  , 50, 32, 51, 32, 45, 54, 32, 48, 10
  , 45, 50, 32, 54, 32, 57, 32, 48, 10
  , 45, 50, 32, 45, 54, 32, 45, 57, 32, 48, 10
  , 50, 32, 45, 54, 32, 57, 32, 48, 10
  , 50, 32, 54, 32, 45, 57, 32, 48, 10
  , 45, 51, 32, 57, 32, 49, 50, 32, 48, 10
  , 45, 51, 32, 45, 57, 32, 45, 49, 50, 32, 48, 10
  , 51, 32, 45, 57, 32, 49, 50, 32, 48, 10
  , 51, 32, 57, 32, 45, 49, 50, 32, 48, 10
  , 49, 50, 32, 48, 10 ]

/-- Zero-initialized `8,192`-byte workspace buffer. -/
@[expose] def bvCdclWorkBs : List UInt8 :=
  List.replicate 8192 (0 : UInt8)

/-- Concrete `8,376`-byte initial slab (`184` B `bvCdclBytes` + `8,192` B zero workspace). -/
@[expose] def bvCdclSlabBytes : List UInt8 :=
  bvCdclBytes ++ bvCdclWorkBs

/-- Concrete `Mem 64` entry memory at `bvCdclProgPtr`. -/
@[expose] def bvCdclMem : Mem 64 :=
  bvCdclSlabBytes.At bvCdclProgPtr

/-- Depth-4 `WSlab` representation of `bvCdclMem` (`8,376 B ≤ 8^5 = 32,768 B`). -/
@[expose] def bvCdclInitSlab : WSlab :=
  WSlab.ofBytes bvCdclProgPtr 4 8376 bvCdclBytes

private theorem wordsToBytesLE_length (ws : List Nat) :
    (BVProg.wordsToBytesLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ ws ih => simp only [BVProg.wordsToBytesLE, List.length_cons, ih]; omega

theorem bvCdclBytes_length : bvCdclBytes.length = 184 := by
  rw [bvCdclBytes, wordsToBytesLE_length]; decide

theorem bvCdclSlabBytes_length : bvCdclSlabBytes.length = 8376 := by
  rw [bvCdclSlabBytes, List.length_append, bvCdclBytes_length, bvCdclWorkBs, List.length_replicate]

theorem bvCdclInitSlab_rel : bvCdclInitSlab.Rel bvCdclMem := by
  have h := WSlab.ofBytes_rel bvCdclProgPtr 4 8376 bvCdclBytes
    (by rw [bvCdclBytes_length]; decide) (by decide) (by decide)
  have heq : bvCdclBytes ++ List.replicate (8376 - bvCdclBytes.length) 0 = bvCdclSlabBytes := by
    rw [bvCdclBytes_length]; rfl
  rwa [heq] at h

private theorem wtree_getBytesAux_add (d : Nat) (t : WTree) :
    ∀ (a b off : Nat),
      WTree.getBytesAux d t off (a + b) =
        WTree.getBytesAux d t off a ++ WTree.getBytesAux d t (off + a) b
  | 0, _, _ => by simp [WTree.getBytesAux]
  | a + 1, b, off => by
    rw [Nat.succ_add]
    dsimp only [WTree.getBytesAux]
    rw [wtree_getBytesAux_add d t a b (off + 1), show off + (a + 1) = (off + 1) + a by omega]
    rfl

/-- Reconstruct `(bytes bvCdclProgPtr bvCdclBytes ⋆ region bvCdclWorkPtr 8192 ⋆ emp) m'` from
`WSlab.Rel` and preserved input bytes. -/
theorem bvCdcl_mem_sep_of_wslab {s' : WSlab} {m' : Mem 64} (hrel : s'.Rel m')
    (hbase : s'.base = bvCdclProgPtr.toNat) (hlen : s'.len = 8376)
    (hprog : s'.loadBytes bvCdclProgPtr 184 = some bvCdclBytes) :
    (bytes bvCdclProgPtr bvCdclBytes ⋆ region bvCdclWorkPtr bvCdclWorkCap.toNat ⋆ emp) m' := by
  have hm'_eq : m' = (WTree.getBytesAux s'.depth s'.tree 0 8376).At bvCdclProgPtr := by
    have h := WSlab.mem_eq_of_rel hrel
    rw [hbase, hlen] at h
    exact h
  have hprog_bs : WTree.getBytesAux s'.depth s'.tree 0 184 = bvCdclBytes := by
    dsimp only [WSlab.loadBytes] at hprog
    rw [hbase, hlen] at hprog
    have hsub : sub64 bvCdclProgPtr.toNat bvCdclProgPtr.toNat = 0 := by decide
    rw [hsub] at hprog
    exact Option.some.inj hprog
  let workBs := WTree.getBytesAux s'.depth s'.tree 184 8192
  have hall_split : WTree.getBytesAux s'.depth s'.tree 0 8376 = bvCdclBytes ++ workBs := by
    dsimp only [workBs]
    rw [show (8376 : Nat) = 184 + 8192 from rfl, wtree_getBytesAux_add, Nat.zero_add, hprog_bs]
  have hwork_len : workBs.length = bvCdclWorkCap.toNat := by
    dsimp only [workBs]
    rw [WTree.getBytesAux_length]; rfl
  have hsep : (bytes bvCdclProgPtr bvCdclBytes ⋆ region bvCdclWorkPtr bvCdclWorkCap.toNat) m' := by
    rw [hm'_eq, hall_split]
    have hEq := eq_append_At bvCdclProgPtr bvCdclBytes workBs
      (by rw [bvCdclBytes_length, hwork_len]; decide)
    have hptr : bvCdclProgPtr + BitVec.ofNat 64 bvCdclBytes.length = bvCdclWorkPtr := by
      rw [bvCdclBytes_length]; rfl
    rw [hptr] at hEq
    have hsplit : (Eq (bvCdclBytes.At bvCdclProgPtr) ⋆ Eq (workBs.At bvCdclWorkPtr))
        ((bvCdclBytes ++ workBs).At bvCdclProgPtr) := hEq ▸ rfl
    rw [sep_comm] at hsplit ⊢
    exact sep_mono (fun _ h => ⟨workBs, hwork_len, h.symm⟩) hsplit
  rwa [Std.ExtHashMap.sep_emp]

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
