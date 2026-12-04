/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.NvKit.Shard
import LeanQbe.T.Logic.MemLemmas

/-!
# `3v8c` Genuine-CDCL Input Formula, Unsatisfiability & Slab Bridge (`NvCdcl.Input`)

Defines the `3`-variable, `8`-clause complete 3-CNF UNSAT formula `3v8c` (`p cnf 3 8`, `86` bytes,
`0` unit or binary clauses) with `6,144 B` workspace (`6,230 B` total slab at `nvM6CnfPtr`):
- `parseDimacs_cdclBytes`: kernel `rfl` proof that `parseDimacs cdclBytes = some cdclCnf`.
- `cdclCnf_unsat`: pure propositional proof of `cdclCnf.Unsat`.
- `cdcl_not_unitUnsatTrace` / `cdcl_not_unitUnsatForced`: proves `3v8c` is NOT unit-forced.
- `cdclInitSlab_rel` & `cdcl_mem_sep_of_wslab`: depth-4 `WSlab` ↔ `Mem 64` bridges (`<= std3`,
  `0` `Kissat.Proof.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

public section

/-- Complete 3-CNF UNSAT DIMACS `3v8c` (`p cnf 3 8`, all `8` 3-clauses over `3` vars, `86` B). -/
@[expose] def cdclBytes : List UInt8 :=
  [ 112, 32, 99, 110, 102, 32, 51, 32, 56, 10
  , 49, 32, 50, 32, 51, 32, 48, 10
  , 49, 32, 50, 32, 45, 51, 32, 48, 10
  , 49, 32, 45, 50, 32, 51, 32, 48, 10
  , 49, 32, 45, 50, 32, 45, 51, 32, 48, 10
  , 45, 49, 32, 50, 32, 51, 32, 48, 10
  , 45, 49, 32, 50, 32, 45, 51, 32, 48, 10
  , 45, 49, 32, 45, 50, 32, 51, 32, 48, 10
  , 45, 49, 32, 45, 50, 32, 45, 51, 32, 48, 10 ]

/-- Parsed `Std.Sat.CNF Nat` for `cdclBytes` (`8` 3-clauses, `0` unit/binary clauses). -/
@[expose] def cdclCnf : CNF Nat :=
  (((((((CNF.empty.add (CNF.Clause.ofLiterals [(1, true), (2, true), (3, true)])).add
    (CNF.Clause.ofLiterals [(1, true), (2, true), (3, false)])).add
    (CNF.Clause.ofLiterals [(1, true), (2, false), (3, true)])).add
    (CNF.Clause.ofLiterals [(1, true), (2, false), (3, false)])).add
    (CNF.Clause.ofLiterals [(1, false), (2, true), (3, true)])).add
    (CNF.Clause.ofLiterals [(1, false), (2, true), (3, false)])).add
    (CNF.Clause.ofLiterals [(1, false), (2, false), (3, true)])).add
    (CNF.Clause.ofLiterals [(1, false), (2, false), (3, false)])

theorem cdclBytes_length : cdclBytes.length = 86 := rfl

theorem parseDimacs_cdclBytes : parseDimacs cdclBytes = some cdclCnf := rfl

private theorem clause3_sat {α : Nat → Bool} {a b c : Nat} {pa pb pc : Bool}
    (h : CNF.Clause.Sat α (CNF.Clause.ofLiterals [(a, pa), (b, pb), (c, pc)])) :
    α a = pa ∨ α b = pb ∨ α c = pc := by
  rw [CNF.Clause.sat_iff_exists_mem_eq] at h
  obtain ⟨l, hm, he⟩ := h
  rw [← CNF.Clause.mem_literals_iff] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr he)

/-- The complete 3-CNF `cdclCnf` (`3v8c`) is unsatisfiable. -/
theorem cdclCnf_unsat : cdclCnf.Unsat := by
  rw [CNF.unsat_iff_not_sat]
  intro α hsat
  simp only [cdclCnf, CNF.sat_add, CNF.sat_empty, and_true] at hsat
  rcases hsat with ⟨hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1⟩
  have h1 := clause3_sat hc1; have h2 := clause3_sat hc2
  have h3 := clause3_sat hc3; have h4 := clause3_sat hc4
  have h5 := clause3_sat hc5; have h6 := clause3_sat hc6
  have h7 := clause3_sat hc7; have h8 := clause3_sat hc8
  cases hα1 : α 1 <;> cases hα2 : α 2 <;> cases hα3 : α 3 <;> simp_all

/-- `cdclBytes` has `0` unit clauses (clause 0 has 3 literals), so `UnitUnsatTrace` is false. -/
theorem cdcl_not_unitUnsatTrace :
    parseHeader cdclBytes = some (3, 8, cdclBytes.drop 9) ∧
    ¬ UnitUnsatTrace 3 (List.replicate 6 0#8) (cdclBytes.drop 9) 8 := by
  refine ⟨rfl, fun htr => ?_⟩
  have hcl0 :
      parseClause 3 (cdclBytes.drop 9) =
        some (CNF.Clause.ofLiterals [(1, true), (2, true), (3, true)], cdclBytes.drop 17) := rfl
  cases htr with
  | conflict _ hpc _ _ =>
    rw [hcl0] at hpc
    have hcl := (Prod.mk.inj (Option.some.inj hpc)).1
    have hlen : (CNF.Clause.ofLiterals [(1, true), (2, true), (3, true)]).literals.length =
        (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral _]).literals.length :=
      congrArg (fun c : CNF.Clause Nat => c.literals.length) hcl
    simp at hlen
  | step _ hpc _ _ =>
    rw [hcl0] at hpc
    have hcl := (Prod.mk.inj (Option.some.inj hpc)).1
    have hlen : (CNF.Clause.ofLiterals [(1, true), (2, true), (3, true)]).literals.length =
        (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral _]).literals.length :=
      congrArg (fun c : CNF.Clause Nat => c.literals.length) hcl
    simp at hlen

/-- `UnitUnsatForced` is false on `cdclBytes` for all pointers, fuel, and workspace sizes. -/
theorem cdcl_not_unitUnsatForced (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) :
    ¬ Solver.UnitUnsatForced cdclBytes cnf_ptr work_ptr fuel wlen := by
  rintro ⟨mv, nc, i0, _, _, _, _, _, hhdr, htr⟩
  have hh0 : parseHeader cdclBytes = some (3, 8, cdclBytes.drop 9) := rfl
  rw [hh0] at hhdr
  have hp := Prod.mk.inj (Option.some.inj hhdr)
  have hmv : mv = 3 := hp.1.symm
  have hp2 := Prod.mk.inj hp.2
  have hnc : nc = 8 := hp2.1.symm
  have hdrop : cdclBytes.drop i0 = cdclBytes.drop 9 := hp2.2.symm
  have htr' : UnitUnsatTrace 3 (List.replicate 6 0#8) (cdclBytes.drop 9) 8 := by
    rwa [hmv, hnc, hdrop] at htr
  exact cdcl_not_unitUnsatTrace.2 htr'

/-- Workspace pointer immediately following `cdclBytes` (`0x1000 + 86 = 0x1056 = 4182`). -/
@[expose] def cdclWorkPtr : BitVec 64 := fullNvWorkPtr cdclBytes

/-- 8-byte-aligned `M6HdrExt` base inside workspace (`cdclWorkPtr + 2 = 4184`). -/
@[expose] def cdclWorkBase : BitVec 64 := cdclWorkPtr + 2#64

/-- `FullHdr` base inside workspace (`cdclWorkBase + 2304 = 6488`). -/
@[expose] def cdclHdrPtr : BitVec 64 := cdclWorkBase + BitVec.ofNat 64 fullM6ExtBytes

/-- Concrete `6,230 B` initial payload (`86 B` `3v8c` DIMACS + `6,144 B` zero workspace). -/
@[expose] def cdclPayload : List UInt8 := m6NvPayload cdclBytes

/-- Concrete `Mem 64` entry memory at `nvM6CnfPtr`. -/
@[expose] def cdclMem : Mem 64 := cdclPayload.At nvM6CnfPtr

/-- Depth-4 `WSlab` representation of `cdclMem` (`6,230 B` ≤ `8^5 = 32,768 B`). -/
@[expose] def cdclInitSlab : WSlab := WSlab.ofBytes nvM6CnfPtr 4 6230 cdclBytes

theorem cdclPayload_length : cdclPayload.length = 6230 := by
  simp only [cdclPayload, m6NvPayload, m6NvWorkLen, List.length_append, List.length_replicate,
    cdclBytes_length]

theorem cdclInitSlab_rel : cdclInitSlab.Rel cdclMem :=
  WSlab.ofBytes_rel nvM6CnfPtr 4 6230 cdclBytes (by decide) (by decide) (by decide)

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

/-- Reconstruct `(bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m'` from
`WSlab.Rel` and preserved input bytes. -/
theorem cdcl_mem_sep_of_wslab {s' : WSlab} {m' : Mem 64} (hrel : s'.Rel m')
    (hbase : s'.base = nvM6CnfPtr.toNat) (hlen : s'.len = 6230)
    (hcnf : s'.loadBytes nvM6CnfPtr 86 = some cdclBytes) :
    (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m' := by
  have hm'_eq : m' = (WTree.getBytesAux s'.depth s'.tree 0 6230).At nvM6CnfPtr := by
    have h := WSlab.mem_eq_of_rel hrel
    rw [hbase, hlen] at h
    exact h
  have hcnf_bs : WTree.getBytesAux s'.depth s'.tree 0 86 = cdclBytes := by
    dsimp only [WSlab.loadBytes] at hcnf
    rw [hbase, hlen] at hcnf
    have hsub : sub64 nvM6CnfPtr.toNat nvM6CnfPtr.toNat = 0 := by decide
    rw [hsub] at hcnf
    exact Option.some.inj hcnf
  let workBs := WTree.getBytesAux s'.depth s'.tree 86 6144
  have hall_split : WTree.getBytesAux s'.depth s'.tree 0 6230 = cdclBytes ++ workBs := by
    dsimp only [workBs]
    rw [show (6230 : Nat) = 86 + 6144 from rfl, wtree_getBytesAux_add, Nat.zero_add, hcnf_bs]
  have hwork_len : workBs.length = m6NvWorkLen := by
    dsimp only [workBs]
    rw [WTree.getBytesAux_length]; rfl
  have hsep : (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen) m' := by
    rw [hm'_eq, hall_split]
    have hEq := eq_append_At nvM6CnfPtr cdclBytes workBs
      (by rw [cdclBytes_length, hwork_len]; decide)
    have hsplit : (Eq (cdclBytes.At nvM6CnfPtr) ⋆ Eq (workBs.At cdclWorkPtr))
        ((cdclBytes ++ workBs).At nvM6CnfPtr) := hEq ▸ rfl
    rw [sep_comm] at hsplit ⊢
    exact sep_mono (fun _ h => ⟨workBs, hwork_len, h.symm⟩) hsplit
  rwa [Std.ExtHashMap.sep_emp]

end

end LeanQbe.T.Examples.Kissat.NvCdcl
