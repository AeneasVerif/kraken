/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Full
public import LeanQbe.T.Examples.Kissat.Proof.Spec.SatNv1
public import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Kernel-Verified `PHP(3,2)` Non-Vacuity Witness for `Proof.Full` (`Proof.FullNvPhp`)

Establishes kernel-verified (`t_kernel_rfl`, `<= std3`) non-vacuity for `kissat_solve_bytes` on
the `3`-pigeon / `2`-hole pigeonhole formula `PHP(3,2)` (`p cnf 6 9`, `76` B, `9` binary clauses,
`0` unit clauses) with a `6,144 B` workspace (`m6NvWorkLen` / `m6NvPayload`):

- **Not unit-forced (`php_not_unitUnsatTrace`, `php_not_unitUnsatForced`):** Clause 0 is binary
  (`"1 2 0"`), so `UnitUnsatTrace` and `Solver.UnitUnsatForced` are both **false** on `phpBytes`
  (unlike `nvM6UnsatBytes`, which is resolved by parse-time unit contradiction).
- **Kernel-reduced `Func.wp` pin (`php_solve_bytes_nv`):** Using `NvKit.InterpPin.runCall` with a
  depth-13 `SlabMem` (`8,192 B` window) over `reifyFns kissatModule.fns`, `kissat_solve_bytes`
  reduces in the Lean kernel to `20#64` (`UNSAT`) and forces every valid `Func.wp` postcondition
  `Q` under `Env.ofModule kissatModule fullEnv` on `phpMem` to hold at `(20#64, m')` with
  `phpCnf.Unsat` and preserved `(bytes nvM6CnfPtr phpBytes ⋆ region phpWorkPtr m6NvWorkLen) m'`.
- **Honest solver path:** Kissat refutes `PHP(3,2)` inside `kissat_lucky` during preprocessing
  (`inconsistent = 1`, `conflicts = 0`, `decisions = 0`), not CDCL branching (`search = 0`).
- **Dual-arch bridge (`phpEnv`, `php_moduleOk`, `phpEnv_witness`):** Extends `fullEnv` with
  `slabEnv phpTbl` on `kissatModule` for `Amd64.KissatFidelityNvPhp` and
  `Arm64.KissatFidelityNvPhp` (`run_unsat_php` on `fullCert.host`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.FullNvPhp

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec.Solver
open LeanQbe.T.Examples.Kissat.Proof.Full

public section

/-! ## 1. `PHP(3,2)` DIMACS Payload, Unsatisfiability, and `¬ UnitUnsatTrace` -/

/-- `PHP(3,2)` DIMACS CNF (`p cnf 6 9`, `9` binary clauses, `0` unit clauses, `76` bytes). -/
@[expose] def phpBytes : List UInt8 :=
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
@[expose] def phpCnf : CNF Nat :=
  ((((((((CNF.empty.add (CNF.Clause.ofLiterals [(1, true), (2, true)])).add
    (CNF.Clause.ofLiterals [(3, true), (4, true)])).add
    (CNF.Clause.ofLiterals [(5, true), (6, true)])).add
    (CNF.Clause.ofLiterals [(1, false), (3, false)])).add
    (CNF.Clause.ofLiterals [(1, false), (5, false)])).add
    (CNF.Clause.ofLiterals [(3, false), (5, false)])).add
    (CNF.Clause.ofLiterals [(2, false), (4, false)])).add
    (CNF.Clause.ofLiterals [(2, false), (6, false)])).add
    (CNF.Clause.ofLiterals [(4, false), (6, false)])

theorem phpBytes_length : phpBytes.length = 76 := rfl

theorem parseDimacs_phpBytes : parseDimacs phpBytes = some phpCnf := rfl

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
theorem phpCnf_unsat : phpCnf.Unsat := by
  rw [CNF.unsat_iff_not_sat]
  intro α hsat
  simp only [phpCnf, CNF.sat_add, CNF.sat_empty, and_true] at hsat
  rcases hsat with ⟨hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1⟩
  have h12 := clause2_sat hc1
  have h34 := clause2_sat hc2
  have h56 := clause2_sat hc3
  have h13 := clause2_sat hc4
  have h15 := clause2_sat hc5
  have h35 := clause2_sat hc6
  have h24 := clause2_sat hc7
  have h26 := clause2_sat hc8
  have h46 := clause2_sat hc9
  rcases h12 with h1 | h2 <;> rcases h34 with h3 | h4 <;> rcases h56 with h5 | h6 <;>
    simp_all

/-- `phpBytes` has no unit clauses (`parseClause 6 (phpBytes.drop 9)` yields 2 literals),
so `UnitUnsatTrace` is false on `phpBytes`. -/
theorem php_not_unitUnsatTrace :
    parseHeader phpBytes = some (6, 9, phpBytes.drop 9) ∧
    ¬ UnitUnsatTrace 6 (List.replicate 12 0#8) (phpBytes.drop 9) 9 := by
  refine ⟨rfl, fun htr => ?_⟩
  have hcl0 :
      parseClause 6 (phpBytes.drop 9) =
        some (CNF.Clause.ofLiterals [(1, true), (2, true)], phpBytes.drop 15) := rfl
  cases htr with
  | conflict _ hpc _ _ =>
    rw [hcl0] at hpc
    have hcl := (Prod.mk.inj (Option.some.inj hpc)).1
    have hlen : (CNF.Clause.ofLiterals [(1, true), (2, true)]).literals.length =
        (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral _]).literals.length :=
      congrArg (fun c : CNF.Clause Nat => c.literals.length) hcl
    simp at hlen
  | step _ hpc _ _ =>
    rw [hcl0] at hpc
    have hcl := (Prod.mk.inj (Option.some.inj hpc)).1
    have hlen : (CNF.Clause.ofLiterals [(1, true), (2, true)]).literals.length =
        (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral _]).literals.length :=
      congrArg (fun c : CNF.Clause Nat => c.literals.length) hcl
    simp at hlen

/-- `UnitUnsatForced` is false on `phpBytes` for all pointers, fuel, and workspace sizes. -/
theorem php_not_unitUnsatForced (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) :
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

/-! ## 2. Concrete `6,220 B` `Mem 64` Precondition Slab (`6,144 B` Workspace) -/

@[expose] def phpWorkPtr : BitVec 64 := fullNvWorkPtr phpBytes
@[expose] def phpPayload : List UInt8 := m6NvPayload phpBytes
@[expose] def phpMem : Mem 64 := phpPayload.At nvM6CnfPtr

theorem phpPayload_length : phpPayload.length = 6220 := by
  rw [phpPayload, m6NvPayload_length, m6NvWorkLen_eq, phpBytes_length]

theorem phpMem_sep :
    (bytes nvM6CnfPtr phpBytes ⋆ region phpWorkPtr m6NvWorkLen) phpMem :=
  m6NvPayload_sep phpBytes (by decide)

/-! ## 3. Depth-13 `SlabMem` Bridge & Kernel-Reduced `Func.wp` Pin -/

@[expose] def phpTbl : List TFlatFn :=
  reifyFns kissatModule.fns.reverse

@[expose] def phpSlab : SlabMem :=
  { base := nvM6CnfPtr
  , depth := 13
  , len := 6220
  , tree := BTree.setBytesAux 13 (BTree.zero 13) 0 phpBytes }

theorem phpSlab_rel : phpSlab.Rel phpMem := by
  refine ⟨by decide, by decide, BTree.setBytesAux_wf (BTree.zero_wf 13) _ _, fun p => ?_⟩
  have hl_p : phpBytes.length = 76 := rfl
  have hl_w : (List.replicate m6NvWorkLen (0 : UInt8)).length = 6144 := by
    rw [List.length_replicate, m6NvWorkLen_eq]
  have hlen : phpPayload.length = 6220 := phpPayload_length
  dsimp only [phpMem]
  rw [get?_At phpPayload nvM6CnfPtr p (by rw [hlen]; decide)]
  dsimp only [phpSlab]
  suffices h : ∀ idx : Nat,
      phpPayload[idx]? =
        if idx < 6220 then
          some (BTree.get 13 (BTree.setBytesAux 13 (BTree.zero 13) 0 phpBytes) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 6220
  · simp only [hlt, ↓reduceIte]
    change (phpBytes ++ List.replicate m6NvWorkLen (0 : UInt8))[idx]? = _
    by_cases hp : idx < 76
    · rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
      have hB := BTree.get_setBytesAux_in (BTree.zero_wf 13) (off := 0) (k := idx)
        (bs := phpBytes) (by rw [hl_p]; decide) (by omega)
      rw [Nat.zero_add] at hB
      rw [hB]
    · rw [List.getElem?_append_right (by omega), hl_p, List.getElem?_replicate]
      have hidx : idx - 76 < m6NvWorkLen := by rw [m6NvWorkLen_eq]; omega
      simp only [hidx, ↓reduceIte]
      rw [BTree.get_setBytesAux_out (BTree.zero_wf 13) (by rw [hl_p]; decide) (by omega)
        (Or.inr (by rw [hl_p]; omega)), BTree.get_zero]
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

private theorem mem_sep_of_slab {s' : SlabMem} {m' : Mem 64} (hrel : s'.Rel m')
    (hbase : s'.base = nvM6CnfPtr) (hlen : s'.len = 6220)
    (hcnf : s'.loadBytes nvM6CnfPtr 76 = some phpBytes) :
    (bytes nvM6CnfPtr phpBytes ⋆ region phpWorkPtr m6NvWorkLen ⋆ emp) m' := by
  let allBs := BTree.getBytesAux s'.depth s'.tree 0 6220
  have hall_len : allBs.length = 6220 := btree_getBytesAux_length s'.depth s'.tree 6220 0
  have hm'_eq : m' = allBs.At nvM6CnfPtr := by
    apply Std.ExtHashMap.ext_getElem?
    intro p
    rw [hrel.2.2.2 p, hbase, hlen]
    rw [get?_At allBs nvM6CnfPtr p (by rw [hall_len]; decide)]
    by_cases hlt : (p - nvM6CnfPtr).toNat < 6220
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem?_eq_getElem (by rw [hall_len]; exact hlt)]
      have hget : allBs[(p - nvM6CnfPtr).toNat]'(by rw [hall_len]; exact hlt) =
          BTree.get s'.depth s'.tree (p - nvM6CnfPtr).toNat := by
        simp only [allBs, BTree.getBytesAux_eq_map, List.getElem_map, List.getElem_range,
          Nat.zero_add]
      rw [hget]
    · simp only [hlt, ↓reduceIte]
      exact (List.getElem?_eq_none (by rw [hall_len]; omega)).symm
  have hcnf_bs : BTree.getBytesAux s'.depth s'.tree 0 76 = phpBytes := by
    dsimp only [SlabMem.loadBytes] at hcnf
    rw [hbase, BitVec.sub_self, BitVec.toNat_zero, hlen] at hcnf
    simp only [Nat.zero_add, show (76 : Nat) ≤ 6220 by decide, ↓reduceIte,
      Option.some.injEq] at hcnf
    exact hcnf
  let workBs := BTree.getBytesAux s'.depth s'.tree 76 6144
  have hall_split : allBs = phpBytes ++ workBs := by
    dsimp only [allBs, workBs]
    rw [show (6220 : Nat) = 76 + 6144 from rfl, btree_getBytesAux_add, Nat.zero_add, hcnf_bs]
  have hwork_len : workBs.length = m6NvWorkLen := by
    dsimp only [workBs]
    rw [btree_getBytesAux_length, m6NvWorkLen_eq]
  have hsep : (bytes nvM6CnfPtr phpBytes ⋆ region phpWorkPtr m6NvWorkLen) m' := by
    rw [hm'_eq, hall_split]
    exact nv_sep_append rfl (by rw [phpBytes_length, hwork_len, m6NvWorkLen_eq]; decide)
      rfl ⟨workBs, hwork_len, rfl⟩
  rwa [Std.ExtHashMap.sep_emp]

@[expose] def phpArgs : Tup Val [i64, i64, i64, i64, i64] :=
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
`6,144 B` workspace): any postcondition `Q` valid under `Env.ofModule kissatModule fullEnv` MUST
hold at `(20#64, m')` with `phpCnf.Unsat` and preserved `(bytes ⋆ region)` memory. -/
theorem php_solve_bytes_nv :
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
    exact ⟨m', hQ, phpCnf_unsat, mem_sep_of_slab hs' hbase hlen hcnf⟩

/-! ## 4. Extended `ModuleOk` Environment for Dual-Arch `fullCert.host` Machine Lifts -/

/-- Extended environment combining `fullEnv` with concrete `slabEnv phpTbl` witnesses. -/
noncomputable def phpEnv : Env :=
  fun f as bs xs m Q X =>
    fullEnv f as bs xs m Q X ∨ slabEnv phpTbl f as bs xs m Q X

theorem php_moduleOk : ModuleOk phpEnv kissatModule := by
  refine ⟨full_moduleOk.nodup, fun pre fn post hsp => ?_⟩
  have ⟨hwf, hcalls, hwp⟩ := full_moduleOk.fnsOk pre fn post hsp
  refine ⟨hwf, hcalls, fun xs m Q X h => ?_⟩
  rcases h with hFull | hSlab
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg) (hwp xs m Q X hFull)
  · have hmem : fn ∈ kissatModule.fns := hsp ▸ List.mem_append_right _ List.mem_cons_self
    exact slabEnv_wp_of_mem kissatModule_nodup phpTbl_in_kissatModule
      (fun _ _ _ _ _ _ _ hs => Or.inr hs) fn hmem xs m Q X hSlab

theorem phpEnv_noExit :
    ∀ args m Q X X',
      phpEnv fullSolveBytesFn.name fullSolveBytesFn.as fullSolveBytesFn.rs args m Q X →
      phpEnv fullSolveBytesFn.name fullSolveBytesFn.as fullSolveBytesFn.rs args m Q X' := by
  intro args m Q X X' h
  rcases h with h1 | h2
  · exact Or.inl (fullEnv_noExit fullSolveBytesFn fullSolveBytesFn_mem args m Q X X' h1)
  · rcases h2 with ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩
    exact Or.inr ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩

theorem phpEnv_witness :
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
      (fun _ hm' => ⟨rfl, phpCnf_unsat, mem_sep_of_slab hm' hbase hlen hcnf⟩)
      (fun _ _ _ _ => False))

end

end LeanQbe.T.Examples.Kissat.Proof.FullNvPhp
