/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Bitblast.Src.Split
import LeanQbe.T.FlatLemmas

/-!
# Shared Kissat & Bitblast Core Extern Signature Witnesses (`Cec.KissatSigs`)

Zero-`Proofs`, zero-`Spec` signature membership and name-prefix helpers shared across
`Cec.KissatLink`, `Cec.HybLink`, and `Cec.NvTier2.FullNvTier2` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.KissatSigs

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split

/-- Lift an indexed `fs[i]? = some fn` witness to `fn.sig ∈ fs.map Fn.sig`. -/
public theorem mem_fn_sig_of_getElem? {fs : List Fn} {i : Nat} {fn : Fn}
    (h : fs[i]? = some fn) : fn.sig ∈ fs.map Fn.sig :=
  List.mem_map.mpr ⟨fn, List.mem_of_getElem? h, rfl⟩

/-- Equal signature lists imply equal function-name lists. -/
public theorem names_eq_of_fnSigs_eq {K : Module}
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig) :
    K.fns.map Fn.name = kissatModule.fns.map Fn.name := by
  have h := congrArg (List.map Prod.fst) hSigs
  simpa [List.map_map, Function.comp_def, Fn.sig] using h

/-- Predicate testing whether `s` starts with `"bv_"`. -/
@[expose] public def isBvName (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | b0 :: b1 :: b2 :: _ =>
    b0.toBitVec.toNat == 98 && b1.toBitVec.toNat == 118 && b2.toBitVec.toNat == 95
  | _ => false

/-- Predicate testing whether `s` starts with `"cec_"`. -/
@[expose] public def isCecName (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | b0 :: b1 :: b2 :: b3 :: _ =>
    b0.toBitVec.toNat == 99 && b1.toBitVec.toNat == 101 &&
    b2.toBitVec.toNat == 99 && b3.toBitVec.toNat == 95
  | _ => false

public theorem sig_bb_hash_pair :
    ("bv_hash_pair", [i32, i32], [i32]) ∈ bbCoreModule.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : bbCoreModule.fns[4]? =
      some ⟨"bv_hash_pair", [i32, i32], [i32], Bitblast.Src.Aig.bv_hash_pair_body⟩)

public theorem sig_bb_dec_len :
    ("bv_dec_len", [i32], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : bbCoreModule.fns[16]? =
      some ⟨"bv_dec_len", [i32], [i64], Bitblast.Src.Tseitin.bv_dec_len_body⟩)

public theorem sig_bb_lit_bytes :
    ("bv_lit_bytes", [i32], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : bbCoreModule.fns[17]? =
      some ⟨"bv_lit_bytes", [i32], [i64], Bitblast.Src.Tseitin.bv_lit_bytes_body⟩)

public theorem sig_bb_write_lit :
    ("bv_write_lit", [i64, i32], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : bbCoreModule.fns[19]? =
      some ⟨"bv_write_lit", [i64, i32], [i64], Bitblast.Src.Tseitin.bv_write_lit_body⟩)

public theorem sig_bb_write_dimacs_hdr :
    ("bv_write_dimacs_hdr", [i64, i32, i32], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : bbCoreModule.fns[20]? =
      some ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64],
        Bitblast.Src.Tseitin.bv_write_dimacs_hdr_body⟩)

public theorem sig_bb_write_clause_end :
    ("bv_write_clause_end", [i64], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  mem_fn_sig_of_getElem?
    (rfl : bbCoreModule.fns[21]? =
      some ⟨"bv_write_clause_end", [i64], [i64], Bitblast.Src.Tseitin.bv_write_clause_end_body⟩)

private theorem mem_kissatFns_of_internal {fn : Fn} (h : fn ∈ Kissat.Src.Internal.fns) :
    fn ∈ kissatModule.fns := by
  rw [kissatModule_fns]; unfold kissatFns
  iterate 30 apply List.mem_append_left
  exact List.mem_append_right _ h

private theorem mem_kissatFns_of_kitten {fn : Fn} (h : fn ∈ Kissat.Src.Kitten.fns) :
    fn ∈ kissatModule.fns := by
  rw [kissatModule_fns]; unfold kissatFns
  iterate 10 apply List.mem_append_left
  exact List.mem_append_right _ h

public theorem sig_k_init_ws :
    ("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]) ∈ kissatModule.fns.map Fn.sig :=
  List.mem_map.mpr
    ⟨⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
        Kissat.Src.Internal.kissat_init_workspace_body⟩,
     mem_kissatFns_of_internal (List.mem_of_getElem? (rfl : Kissat.Src.Internal.fns[11]? = _)),
     rfl⟩

public theorem sig_k_kitten_max_vars :
    ("kitten_max_vars", [i64], [i64]) ∈ kissatModule.fns.map Fn.sig :=
  List.mem_map.mpr
    ⟨⟨"kitten_max_vars", [i64], [i64], Kissat.Src.Kitten.kitten_max_vars_body⟩,
     mem_kissatFns_of_kitten (List.mem_of_getElem? (rfl : Kissat.Src.Kitten.fns[0]? = _)),
     rfl⟩

public theorem sig_k_kitten_init :
    ("kitten_init", [i64, i32], []) ∈ kissatModule.fns.map Fn.sig :=
  List.mem_map.mpr
    ⟨⟨"kitten_init", [i64, i32], [], Kissat.Src.Kitten.kitten_init_body⟩,
     mem_kissatFns_of_kitten (List.mem_of_getElem? (rfl : Kissat.Src.Kitten.fns[2]? = _)),
     rfl⟩

public theorem sig_k_kitten_add_clause :
    ("kitten_add_clause", [i64, i64, i32], [.bool]) ∈ kissatModule.fns.map Fn.sig :=
  List.mem_map.mpr
    ⟨⟨"kitten_add_clause", [i64, i64, i32], [.bool], Kissat.Src.Kitten.kitten_add_clause_body⟩,
     mem_kissatFns_of_kitten (List.mem_of_getElem? (rfl : Kissat.Src.Kitten.fns[5]? = _)),
     rfl⟩

public theorem sig_k_kitten_solve :
    ("kitten_solve", [i64, i64], [i64]) ∈ kissatModule.fns.map Fn.sig :=
  List.mem_map.mpr
    ⟨⟨"kitten_solve", [i64, i64], [i64], Kissat.Src.Kitten.kitten_solve_body⟩,
     mem_kissatFns_of_kitten (List.mem_of_getElem? (rfl : Kissat.Src.Kitten.fns[14]? = _)),
     rfl⟩

public theorem sig_k_solve_bytes :
    ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈ kissatModule.fns.map Fn.sig := by
  have hmem : ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Kissat.Src.Search.kissat_solve_bytes_body⟩ ∈ kissatModule.fns := by
    rw [kissatModule_fns]; unfold kissatFns
    exact List.mem_append_right _ (List.mem_of_getElem? (rfl : Kissat.Src.Search.fns[4]? = _))
  exact List.mem_map.mpr ⟨_, hmem, rfl⟩

public theorem sig_k_u64_mul128 :
    ("u64_mul128", [i64, i64], [i64, i64]) ∈ kissatModule.fns.map Fn.sig := by
  have hmem : Kissat.Src.Float64.u64_mul128 ∈ kissatModule.fns := by
    rw [kissatModule_fns]; unfold kissatFns
    iterate 40 apply List.mem_append_left
    exact List.mem_of_getElem? (i := 10) rfl
  exact List.mem_map.mpr ⟨Kissat.Src.Float64.u64_mul128, hmem, rfl⟩

end LeanQbe.T.Examples.Cec.KissatSigs
