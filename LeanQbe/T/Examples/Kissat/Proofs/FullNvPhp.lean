/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Full
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.Examples.Kissat.Proofs.UnsatPkg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Kernel-Verified `PHP(3,2)` UNSAT & Concrete SAT Non-Vacuity for `Proofs.Full` (`Proofs.FullNvPhp`)

Establishes kernel-verified (`t_kernel_rfl`, `<= std3`) dual non-vacuity for `kissat_solve_bytes`
reusing a single `phpTbl : List TFlatFn` (`reifyFns kissatModule.fns.reverse`), `phpEnv`, and
`php_moduleOk` (`0` `Kissat.Proof.*` imports, `0` `public section`):
1. **`PHP(3,2)` UNSAT witness (`php_solve_bytes_nv`, `phpEnv_witness`):**
   `p cnf 6 9` (`76` B, `9` binary clauses, `¬ UnitUnsatForced`), reducing to `20#64` (`UNSAT`).
2. **Concrete SAT witness (`sat_solve_bytes_nv`, `satEnv_witness`):**
   `"p cnf 1 1\n1 0\n"` (`14` B), reducing to `10#64` (`SAT`, `¬ satCnf.Unsat ∧ ∃ α, satCnf.Sat α`),
   closing `r = 10#64` witness parity for `CertParamDual` and `Claims/*/KissatFidelity`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.FullNvPhp

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Proofs.Full

/-! ## 1. `PHP(3,2)` DIMACS Payload, Unsatisfiability, and `¬ UnitUnsatTrace` -/

/-- `PHP(3,2)` DIMACS CNF (`p cnf 6 9`, `9` binary clauses, `0` unit clauses, `76` bytes). -/
@[expose] public def phpBytes : List UInt8 :=
  [ 112, 32, 99, 110, 102, 32, 54, 32, 57, 10
  , 49, 32, 50, 32, 48, 10
  , 51, 32, 52, 32, 48, 10
  , 53, 32, 54, 32, 48, 10
  , 45, 49, 32, 45, 51, 32, 48, 10
  , 45, 49, 32, 45, 53, 32, 48, 10
  , 45, 51, 32, 45, 53, 32, 48, 10
  , 45, 50, 32, 45, 52, 32, 48, 10
  , 45, 50, 32, 45, 54, 32, 48, 10
  , 45, 52, 32, 45, 54, 32, 48, 10 ]

/-- Parsed `Std.Sat.CNF Nat` for `phpBytes` (`9` binary clauses, `0` unit clauses). -/
@[expose] public def phpCnf : CNF Nat :=
  ((((((((CNF.empty.add (CNF.Clause.ofLiterals [(1, true), (2, true)])).add
    (CNF.Clause.ofLiterals [(3, true), (4, true)])).add
    (CNF.Clause.ofLiterals [(5, true), (6, true)])).add
    (CNF.Clause.ofLiterals [(1, false), (3, false)])).add
    (CNF.Clause.ofLiterals [(1, false), (5, false)])).add
    (CNF.Clause.ofLiterals [(3, false), (5, false)])).add
    (CNF.Clause.ofLiterals [(2, false), (4, false)])).add
    (CNF.Clause.ofLiterals [(2, false), (6, false)])).add
    (CNF.Clause.ofLiterals [(4, false), (6, false)])

public theorem phpBytes_length : phpBytes.length = 76 := rfl
public theorem parseDimacs_phpBytes : parseDimacs phpBytes = some phpCnf := rfl

private theorem clause2_sat {α : Nat → Bool} {a b : Nat} {pa pb : Bool}
    (h : CNF.Clause.Sat α (CNF.Clause.ofLiterals [(a, pa), (b, pb)])) :
    α a = pa ∨ α b = pb := by
  rw [CNF.Clause.sat_iff_exists_mem_eq] at h
  obtain ⟨l, hm, he⟩ := h
  rw [← CNF.Clause.mem_literals_iff] at hm
  simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl he
  · exact Or.inr he

/-- Pigeonhole `PHP(3,2)` formula `phpCnf` is unsatisfiable. -/
public theorem phpCnf_unsat : phpCnf.Unsat := by
  rw [CNF.unsat_iff_not_sat]
  intro α hsat
  simp only [phpCnf, CNF.sat_add, CNF.sat_empty, and_true] at hsat
  rcases hsat with ⟨hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1⟩
  have h12 := clause2_sat hc1; have h34 := clause2_sat hc2; have h56 := clause2_sat hc3
  have h13 := clause2_sat hc4; have h15 := clause2_sat hc5; have h35 := clause2_sat hc6
  have h24 := clause2_sat hc7; have h26 := clause2_sat hc8; have h46 := clause2_sat hc9
  rcases h12 with h1 | h2 <;> rcases h34 with h3 | h4 <;> rcases h56 with h5 | h6 <;> simp_all

/-- `phpBytes` has no unit clauses, so `UnitUnsatTrace` is false on `phpBytes`. -/
public theorem php_not_unitUnsatTrace :
    parseHeader phpBytes = some (6, 9, phpBytes.drop 9) ∧
    ¬ UnitUnsatTrace 6 (List.replicate 12 0#8) (phpBytes.drop 9) 9 := by
  refine ⟨rfl, fun htr => ?_⟩
  have hcl0 :
      parseClause 6 (phpBytes.drop 9) =
        some (CNF.Clause.ofLiterals [(1, true), (2, true)], phpBytes.drop 15) := rfl
  cases htr with
  | conflict _ hpc _ _ | step _ hpc _ _ =>
    rw [hcl0] at hpc
    have hcl := (Prod.mk.inj (Option.some.inj hpc)).1
    have hlen : (CNF.Clause.ofLiterals [(1, true), (2, true)]).literals.length =
        (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral _]).literals.length :=
      congrArg (fun c : CNF.Clause Nat => c.literals.length) hcl
    simp at hlen

/-- `UnitUnsatForced` is false on `phpBytes` for all pointers, fuel, and workspace sizes. -/
public theorem php_not_unitUnsatForced (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) :
    ¬ UnitUnsatForced phpBytes cnf_ptr work_ptr fuel wlen := by
  rintro ⟨mv, nc, i0, _, _, _, _, _, hhdr, htr⟩
  have hh0 : parseHeader phpBytes = some (6, 9, phpBytes.drop 9) := rfl
  rw [hh0] at hhdr
  have hp := Prod.mk.inj (Option.some.inj hhdr)
  have hmv : mv = 6 := hp.1.symm
  have hp2 := Prod.mk.inj hp.2
  have hnc : nc = 9 := hp2.1.symm
  have hdrop : phpBytes.drop i0 = phpBytes.drop 9 := hp2.2.symm
  have htr' : UnitUnsatTrace 6 (List.replicate 12 0#8) (phpBytes.drop 9) 9 := by
    rwa [hmv, hnc, hdrop] at htr
  exact php_not_unitUnsatTrace.2 htr'

/-! ## 2. Shared Depth-13 `SlabMem` Bridge Helpers -/

private theorem nv_sep_append {P Q : Mem 64 → Prop} {a b : BitVec 64} {bs1 bs2 : List UInt8}
    (hb : b = a + BitVec.ofNat 64 bs1.length) (hlen : bs1.length + bs2.length ≤ 2 ^ 64)
    (h1 : P (bs1.At a)) (h2 : Q (bs2.At b)) : (P ⋆ Q) ((bs1 ++ bs2).At a) := by
  have heq := congrFun (Mem.At_append_sep bs1 bs2 a hlen) ((bs1 ++ bs2).At a)
  rw [← hb] at heq
  exact sep_mono2 (fun _ h => h ▸ h1) (fun _ h => h ▸ h2) _ (heq.mp rfl)

private theorem slab_rel_of_bytes {bs : List UInt8} {nbs tot : Nat}
    (hbl : bs.length = nbs) (htot : tot = nbs + 6144)
    (hfit : nvM6CnfPtr.toNat + tot ≤ 2 ^ 64)
    (hdepth : tot ≤ 2 ^ 13) :
    ({ base := nvM6CnfPtr, depth := 13, len := tot
       tree := BTree.setBytesAux 13 (BTree.zero 13) 0 bs } : SlabMem).Rel
      ((m6NvPayload bs).At nvM6CnfPtr) := by
  refine ⟨hdepth, by dsimp only; exact Nat.le_trans (Nat.le_add_left tot _) hfit,
    BTree.setBytesAux_wf (BTree.zero_wf 13) _ _, fun p => ?_⟩
  have hlen : (m6NvPayload bs).length = tot := by
    rw [m6NvPayload_length, m6NvWorkLen_eq, hbl, htot]
  have hlen_bound : (m6NvPayload bs).length ≤ 2 ^ 64 := by
    rw [hlen]; exact Nat.le_trans (Nat.le_add_left tot _) hfit
  rw [get?_At (m6NvPayload bs) nvM6CnfPtr p hlen_bound]
  dsimp only
  suffices h : ∀ idx : Nat,
      (m6NvPayload bs)[idx]? =
        if idx < tot then
          some (BTree.get 13 (BTree.setBytesAux 13 (BTree.zero 13) 0 bs) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < tot
  · simp only [hlt, ↓reduceIte]
    change (bs ++ List.replicate m6NvWorkLen (0 : UInt8))[idx]? = _
    by_cases hp : idx < nbs
    · rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in (BTree.zero_wf 13) (off := 0) (k := idx)
        (bs := bs) (by omega) (by omega)
      rw [Nat.zero_add] at hB
      rw [hB]
    · rw [List.getElem?_append_right (by omega), hbl, List.getElem?_replicate]
      have hidx : idx - nbs < m6NvWorkLen := by rw [m6NvWorkLen_eq]; omega
      simp only [hidx, ↓reduceIte]
      rw [BTree.get_setBytesAux_out (BTree.zero_wf 13) (by omega) (by omega)
        (Or.inr (by omega)), BTree.get_zero]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private theorem btree_getBytesAux_length (d : Nat) (t : BTree) :
    ∀ (n off : Nat), (BTree.getBytesAux d t off n).length = n
  | 0, _ => rfl
  | n + 1, off => by simp [BTree.getBytesAux, btree_getBytesAux_length d t n (off + 1)]

private theorem btree_getBytesAux_add (d : Nat) (t : BTree) :
    ∀ (a b off : Nat),
      BTree.getBytesAux d t off (a + b) =
        BTree.getBytesAux d t off a ++ BTree.getBytesAux d t (off + a) b
  | 0, b, off => by simp [BTree.getBytesAux]
  | a + 1, b, off => by
    rw [Nat.succ_add]
    dsimp only [BTree.getBytesAux]
    rw [btree_getBytesAux_add d t a b (off + 1), show off + (a + 1) = (off + 1) + a by omega]
    rfl

private theorem mem_sep_of_slab {bs : List UInt8} {workPtr : BitVec 64} {nbs tot : Nat}
    (hbl : bs.length = nbs) (htot : tot = nbs + 6144) (hwp : workPtr = fullNvWorkPtr bs)
    (hfit : nvM6CnfPtr.toNat + tot ≤ 2 ^ 64) (hsub_le : nbs ≤ tot)
    {s' : SlabMem} {m' : Mem 64} (hrel : s'.Rel m')
    (hbase : s'.base = nvM6CnfPtr) (hlen : s'.len = tot)
    (hcnf : s'.loadBytes nvM6CnfPtr nbs = some bs) :
    (bytes nvM6CnfPtr bs ⋆ region workPtr m6NvWorkLen ⋆ emp) m' := by
  let allBs := BTree.getBytesAux s'.depth s'.tree 0 tot
  have hall_len : allBs.length = tot := btree_getBytesAux_length s'.depth s'.tree tot 0
  have hm'_eq : m' = allBs.At nvM6CnfPtr := by
    apply Std.ExtHashMap.ext_getElem?
    intro p
    rw [hrel.2.2.2 p, hbase, hlen]
    rw [get?_At allBs nvM6CnfPtr p (by
      rw [hall_len]; exact Nat.le_trans (Nat.le_add_left tot _) hfit)]
    by_cases hlt : (p - nvM6CnfPtr).toNat < tot
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem?_eq_getElem (by rw [hall_len]; exact hlt)]
      have hget : allBs[(p - nvM6CnfPtr).toNat]'(by rw [hall_len]; exact hlt) =
          BTree.get s'.depth s'.tree (p - nvM6CnfPtr).toNat := by
        simp only [allBs, BTree.getBytesAux_eq_map, List.getElem_map, List.getElem_range,
          Nat.zero_add]
      rw [hget]
    · simp only [hlt, ↓reduceIte]
      exact (List.getElem?_eq_none (by rw [hall_len]; omega)).symm
  have hcnf_bs : BTree.getBytesAux s'.depth s'.tree 0 nbs = bs := by
    dsimp only [SlabMem.loadBytes] at hcnf
    rw [hbase, BitVec.sub_self, BitVec.toNat_zero, hlen] at hcnf
    simp only [Nat.zero_add, hsub_le, ↓reduceIte, Option.some.injEq] at hcnf
    exact hcnf
  let workBs := BTree.getBytesAux s'.depth s'.tree nbs 6144
  have hall_split : allBs = bs ++ workBs := by
    dsimp only [allBs, workBs]
    rw [htot, btree_getBytesAux_add, Nat.zero_add, hcnf_bs]
  have hwork_len : workBs.length = m6NvWorkLen := by
    dsimp only [workBs]
    rw [btree_getBytesAux_length, m6NvWorkLen_eq]
  have hsep : (bytes nvM6CnfPtr bs ⋆ region workPtr m6NvWorkLen) m' := by
    rw [hm'_eq, hall_split, hwp]
    exact nv_sep_append rfl (by rw [hbl, hwork_len, m6NvWorkLen_eq]; omega)
      rfl ⟨workBs, hwork_len, rfl⟩
  rwa [Std.ExtHashMap.sep_emp]

/-! ## 3. Concrete `PHP(3,2)` UNSAT Slab & Kernel-Reduced `Func.wp` Pin -/

@[expose] public def phpWorkPtr : BitVec 64 := fullNvWorkPtr phpBytes
@[expose] public def phpPayload : List UInt8 := m6NvPayload phpBytes
@[expose] public def phpMem : Mem 64 := phpPayload.At nvM6CnfPtr

public theorem phpPayload_length : phpPayload.length = 6220 := by
  rw [phpPayload, m6NvPayload_length, m6NvWorkLen_eq, phpBytes_length]

public theorem phpMem_sep :
    (bytes nvM6CnfPtr phpBytes ⋆ region phpWorkPtr m6NvWorkLen) phpMem :=
  m6NvPayload_sep phpBytes (by decide)

@[expose] public def phpTbl : List TFlatFn :=
  reifyFns kissatModule.fns.reverse

@[expose] public def phpSlab : SlabMem :=
  { base := nvM6CnfPtr
  , depth := 13
  , len := 6220
  , tree := BTree.setBytesAux 13 (BTree.zero 13) 0 phpBytes }

public theorem phpSlab_rel : phpSlab.Rel phpMem :=
  slab_rel_of_bytes phpBytes_length rfl (by decide) (by decide)

@[expose] public def phpArgs : Tup Val [i64, i64, i64, i64, i64] :=
  (nvM6CnfPtr, 76#64, phpWorkPtr, 6144#64, 1024#64, ())

private def runSlabPhp : Option (Tup Val [i64] × SlabMem) :=
  runCall (as := [i64, i64, i64, i64, i64]) (bs := [i64])
    phpTbl 2500 "kissat_solve_bytes" phpArgs phpSlab

private def checkPhpRun : Bool :=
  match runSlabPhp with
  | some ((r, ()), s') =>
    r == 20#64 &&
    s'.base == nvM6CnfPtr &&
    s'.len == 6220 &&
    s'.loadBytes nvM6CnfPtr 76 == some phpBytes
  | none => false

private theorem checkPhpRun_eq : checkPhpRun = true := by
  t_kernel_rfl

private theorem kissatModule_nodup : (kissatModule.fns.map Fn.name).Nodup := by
  have hnd := full_moduleOk.nodup
  rw [Module.namesNodup, Module.names, kissatModule_noExterns, List.map_nil, List.append_nil]
    at hnd
  exact hnd

private theorem phpTbl_in_kissatModule :
    ∀ e ∈ phpTbl, e.toFn ∈ kissatModule.fns :=
  reifyFns_in full_moduleOk (fun _ hf => List.mem_reverse.mp hf)

/-- Kernel-reduced `Func.wp` non-vacuity witness for `kissat_solve_bytes` on `PHP(3,2)` (`phpMem`,
`6,144 B` workspace). -/
public theorem php_solve_bytes_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule kissatModule fullEnv) Src.Search.kissat_solve_bytes_body
        phpArgs phpMem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64,
        Q (20#64, ()) m' ∧
        phpCnf.Unsat ∧
        (bytes nvM6CnfPtr phpBytes ⋆ region phpWorkPtr m6NvWorkLen ⋆ emp) m' := by
  intro Q hwp
  have hchk := checkPhpRun_eq
  dsimp only [checkPhpRun, runSlabPhp] at hchk
  cases hs : runCall (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      phpTbl 2500 "kissat_solve_bytes" phpArgs phpSlab with
  | none => rw [hs] at hchk; cases hchk
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hs] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hr, hbase⟩, hlen⟩, hcnf⟩
    subst hr
    have hwp' : Func.wp (Env.ofModule kissatModule fullEnv) fullSolveBytesFn.body
        phpArgs phpMem Q (fun _ _ _ _ => False) := hwp
    obtain ⟨m', hs', hQ⟩ := wp_pin_of_runCall full_moduleOk kissatModule_nodup
      phpTbl_in_kissatModule fullSolveBytesFn_mem phpSlab_rel hs hwp'
    exact ⟨m', hQ, phpCnf_unsat,
      mem_sep_of_slab phpBytes_length rfl rfl (by decide) (by decide) hs' hbase hlen hcnf⟩

/-! ## 4. Concrete SAT Witness (`"p cnf 1 1\n1 0\n"`, `r = 10#64`) Reusing `phpTbl` -/

/-- Concrete SAT DIMACS CNF (`"p cnf 1 1\n1 0\n"`, `14` bytes). -/
@[expose] public def satBytes : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 49, 32, 49, 10, 49, 32, 48, 10]

/-- Parsed `Std.Sat.CNF Nat` for `satBytes`. -/
@[expose] public def satCnf : CNF Nat :=
  CNF.empty.add (CNF.Clause.ofLiterals [(1, true)])

public theorem satBytes_length : satBytes.length = 14 := rfl
public theorem parseDimacs_satBytes : parseDimacs satBytes = some satCnf := rfl

public theorem satCnf_sat : ¬ satCnf.Unsat ∧ ∃ α, satCnf.Sat α := by
  have hα : satCnf.Sat (fun _ => true) := by
    simp [satCnf, CNF.sat_add, CNF.Clause.sat_iff_exists_mem_eq, ← CNF.Clause.mem_literals_iff]
  exact ⟨fun hu => CNF.unsat_iff_not_sat.mp hu _ hα, _, hα⟩

@[expose] public def satWorkPtr : BitVec 64 := fullNvWorkPtr satBytes
@[expose] public def satPayload : List UInt8 := m6NvPayload satBytes
@[expose] public def satMem : Mem 64 := satPayload.At nvM6CnfPtr

@[expose] public def satArgs : Tup Val [i64, i64, i64, i64, i64] :=
  (nvM6CnfPtr, 14#64, satWorkPtr, 6144#64, 1024#64, ())

@[expose] public def satSlab : SlabMem :=
  { base := nvM6CnfPtr
  , depth := 13
  , len := 6158
  , tree := BTree.setBytesAux 13 (BTree.zero 13) 0 satBytes }

public theorem satSlab_rel : satSlab.Rel satMem :=
  slab_rel_of_bytes satBytes_length rfl (by decide) (by decide)

private def runSlabSat : Option (Tup Val [i64] × SlabMem) :=
  runCall (as := [i64, i64, i64, i64, i64]) (bs := [i64])
    phpTbl 2500 "kissat_solve_bytes" satArgs satSlab

private def checkSatRun : Bool :=
  match runSlabSat with
  | some ((r, ()), s') =>
    r == 10#64 &&
    s'.base == nvM6CnfPtr &&
    s'.len == 6158 &&
    s'.loadBytes nvM6CnfPtr 14 == some satBytes
  | none => false

private theorem checkSatRun_eq : checkSatRun = true := by
  t_kernel_rfl

/-- Kernel-reduced `Func.wp` SAT non-vacuity witness (`r = 10#64`) for `kissat_solve_bytes`
reusing `phpTbl`. -/
public theorem sat_solve_bytes_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule kissatModule fullEnv) Src.Search.kissat_solve_bytes_body
        satArgs satMem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64,
        Q (10#64, ()) m' ∧
        (¬ satCnf.Unsat ∧ ∃ α, satCnf.Sat α) ∧
        (bytes nvM6CnfPtr satBytes ⋆ region satWorkPtr m6NvWorkLen ⋆ emp) m' := by
  intro Q hwp
  have hchk := checkSatRun_eq
  dsimp only [checkSatRun, runSlabSat] at hchk
  cases hs : runCall (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      phpTbl 2500 "kissat_solve_bytes" satArgs satSlab with
  | none => rw [hs] at hchk; cases hchk
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hs] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hr, hbase⟩, hlen⟩, hcnf⟩
    subst hr
    have hwp' : Func.wp (Env.ofModule kissatModule fullEnv) fullSolveBytesFn.body
        satArgs satMem Q (fun _ _ _ _ => False) := hwp
    obtain ⟨m', hs', hQ⟩ := wp_pin_of_runCall full_moduleOk kissatModule_nodup
      phpTbl_in_kissatModule fullSolveBytesFn_mem satSlab_rel hs hwp'
    exact ⟨m', hQ, satCnf_sat,
      mem_sep_of_slab satBytes_length rfl rfl (by decide) (by decide) hs' hbase hlen hcnf⟩

/-! ## 5. Extended `ModuleOk` Environment for Dual-Arch Machine Lifts -/

/-- Extended environment combining `fullEnv` with concrete `slabEnv phpTbl` witnesses. -/
public noncomputable def phpEnv : Env :=
  fun f as bs xs m Q X =>
    fullEnv f as bs xs m Q X ∨ slabEnv phpTbl f as bs xs m Q X

public theorem php_moduleOk : ModuleOk phpEnv kissatModule := by
  refine ⟨full_moduleOk.nodup, fun pre fn post hsp => ?_⟩
  have ⟨hwf, hcalls, hwp⟩ := full_moduleOk.fnsOk pre fn post hsp
  refine ⟨hwf, hcalls, fun xs m Q X h => ?_⟩
  rcases h with hFull | hSlab
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg) (hwp xs m Q X hFull)
  · have hmem : fn ∈ kissatModule.fns := hsp ▸ List.mem_append_right _ List.mem_cons_self
    exact slabEnv_wp_of_mem kissatModule_nodup phpTbl_in_kissatModule
      (fun _ _ _ _ _ _ _ hs => Or.inr hs) fn hmem xs m Q X hSlab

public theorem phpEnv_noExit :
    ∀ args m Q X X',
      phpEnv fullSolveBytesFn.name fullSolveBytesFn.as fullSolveBytesFn.rs args m Q X →
      phpEnv fullSolveBytesFn.name fullSolveBytesFn.as fullSolveBytesFn.rs args m Q X' := by
  intro args m Q X X' h
  rcases h with h1 | h2
  · exact Or.inl (fullEnv_noExit fullSolveBytesFn fullSolveBytesFn_mem args m Q X X' h1)
  · rcases h2 with ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩
    exact Or.inr ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩

/-- `phpEnv` `PHP(3,2)` UNSAT witness for dual-arch machine lifts. -/
public theorem phpEnv_witness :
    phpEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (nvM6CnfPtr, BitVec.ofNat 64 phpBytes.length,
        phpWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ())
      (phpPayload.At nvM6CnfPtr)
      (fun rets m' =>
        rets = (20#64, ()) ∧ phpCnf.Unsat ∧
        (bytes nvM6CnfPtr phpBytes ⋆ region phpWorkPtr m6NvWorkLen ⋆ emp) m')
      (fun _ _ _ _ => False) := by
  have hchk := checkPhpRun_eq
  dsimp only [checkPhpRun, runSlabPhp] at hchk
  cases hs : runCall (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      phpTbl 2500 "kissat_solve_bytes" phpArgs phpSlab with
  | none => rw [hs] at hchk; cases hchk
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hs] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hr, hbase⟩, hlen⟩, hcnf⟩
    subst hr
    exact Or.inr (slabEnv_of_runCall_q phpSlab_rel hs
      (fun rets m' =>
        rets = (20#64, ()) ∧ phpCnf.Unsat ∧
        (bytes nvM6CnfPtr phpBytes ⋆ region phpWorkPtr m6NvWorkLen ⋆ emp) m')
      (fun _ hm' => ⟨rfl, phpCnf_unsat,
        mem_sep_of_slab phpBytes_length rfl rfl (by decide) (by decide) hm' hbase hlen hcnf⟩)
      (fun _ _ _ _ => False))

/-- `phpEnv` concrete SAT witness (`r = 10#64`) for dual-arch `run_sat` machine lifts. -/
public theorem satEnv_witness :
    phpEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (nvM6CnfPtr, BitVec.ofNat 64 satBytes.length,
        satWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ())
      (satPayload.At nvM6CnfPtr)
      (fun rets m' =>
        rets = (10#64, ()) ∧ ¬ satCnf.Unsat ∧ (∃ α, satCnf.Sat α) ∧
        (bytes nvM6CnfPtr satBytes ⋆ region satWorkPtr m6NvWorkLen ⋆ emp) m')
      (fun _ _ _ _ => False) := by
  have hchk := checkSatRun_eq
  dsimp only [checkSatRun, runSlabSat] at hchk
  cases hs : runCall (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      phpTbl 2500 "kissat_solve_bytes" satArgs satSlab with
  | none => rw [hs] at hchk; cases hchk
  | some p =>
    rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
    rw [hs] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hr, hbase⟩, hlen⟩, hcnf⟩
    subst hr
    exact Or.inr (slabEnv_of_runCall_q satSlab_rel hs
      (fun rets m' =>
        rets = (10#64, ()) ∧ ¬ satCnf.Unsat ∧ (∃ α, satCnf.Sat α) ∧
        (bytes nvM6CnfPtr satBytes ⋆ region satWorkPtr m6NvWorkLen ⋆ emp) m')
      (fun _ hm' => ⟨rfl, satCnf_sat.1, satCnf_sat.2,
        mem_sep_of_slab satBytes_length rfl rfl (by decide) (by decide) hm' hbase hlen hcnf⟩)
      (fun _ _ _ _ => False))

end LeanQbe.T.Examples.Kissat.Proofs.FullNvPhp
