/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_not
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_or
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_xor
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_beq
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_slice_ok
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_extract
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_append
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_not
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_bin_bitwise
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_and
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_or
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_xor
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_full_adder_carry
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_add
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_eq
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_ult
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.bv_blast_get_lsb_d

/-!
# Segment Certificate Hub for `Bitblast.Src.OpsCore` (`Proofs.OpsCore`)

Upward-only hub establishing `specs_sigs`, `cert : SegCert deps Src.OpsCore.fns Spec.OpsCore.specs`,
`opsCoreEnv`, `opsCoreEnv_has_*`, and `opsCore_moduleOk` from the `13` per-function leaf WP proofs
under `Proofs/OpsCore/*.lean` (`0` `public section`, `0` legacy `Proof.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src.OpsCore
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore

/-- Canonical `SpecEntry` rows for the 6 AIG/literal externs imported by `OpsCore`. -/
@[expose] public def opsCoreAigExternSpecs : List SpecEntry :=
  [ { name := "bv_mk_and", as := [i64, i32, i32], rs := [i32],
      spec := bvMkAndSpec, noExit := true }
  , { name := "bv_aig_not", as := [i32], rs := [i32],
      spec := bvAigNotSpec, noExit := true }
  , { name := "bv_aig_or", as := [i64, i32, i32], rs := [i32],
      spec := bvAigOrSpec, noExit := true }
  , { name := "bv_aig_xor", as := [i64, i32, i32], rs := [i32],
      spec := bvAigXorSpec, noExit := true }
  , { name := "bv_aig_beq", as := [i64, i32, i32], rs := [i32],
      spec := bvAigBeqSpec, noExit := true }
  , { name := "bv_lits_alloc", as := [i64, i32], rs := [i32],
      spec := bvLitsAllocSpec, noExit := true } ]

/-- Dependency specification table for `SegCert`. -/
public abbrev deps : List SpecEntry := opsCoreAigExternSpecs

/-- Canonical `SpecEntry` rows matching `Src.OpsCore.opsCoreFns` order. -/
public abbrev opsCoreOwnSpecTable : List SpecEntry := Spec.OpsCore.specs

/-- Combined canonical specification table for `OpsCore.opsCoreModule`. -/
@[expose] public def opsCoreSpecTable : List SpecEntry :=
  opsCoreOwnSpecTable ++ opsCoreAigExternSpecs

/-- Canonical environment built from `opsCoreSpecTable`. -/
@[expose] public def opsCoreEnv : Env := Env.ofTable opsCoreSpecTable

/-- Signature list of `Spec.OpsCore.specs` matches `Src.OpsCore.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.OpsCore.specs.map SpecEntry.sig = Src.OpsCore.fns.map Fn.sig := rfl

private theorem opsCoreSpecTable_nodup : (opsCoreSpecTable.map SpecEntry.name).Nodup := by
  simp only [opsCoreSpecTable, opsCoreOwnSpecTable, Spec.OpsCore.specs, opsCoreAigExternSpecs,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  decide

private theorem opsCoreSpecTable_noExit : ∀ e ∈ opsCoreSpecTable, e.noExit = true := by
  intro e he
  simp only [opsCoreSpecTable, opsCoreOwnSpecTable, Spec.OpsCore.specs, opsCoreAigExternSpecs,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with he | he
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rfl
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem opsCoreAigExternSpecs_xfree : ∀ e ∈ opsCoreAigExternSpecs, e.spec.XFree := by
  intro e he
  simp only [opsCoreAigExternSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bvMkAndSpec_xfree
  · exact bvAigNotSpec_xfree
  · exact bvAigOrSpec_xfree
  · exact bvAigXorSpec_xfree
  · exact bvAigBeqSpec_xfree
  · exact bvLitsAllocSpec_xfree

private theorem opsCoreOwnSpecTable_xfree : ∀ e ∈ opsCoreOwnSpecTable, e.spec.XFree :=
  Spec.OpsCore.specs_xfree

private theorem opsCoreSpecTable_xfree : ∀ e ∈ opsCoreSpecTable, e.spec.XFree := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact opsCoreOwnSpecTable_xfree e he
  · exact opsCoreAigExternSpecs_xfree e he

private theorem opsCoreEnv_sat : opsCoreEnv.Sat opsCoreSpecTable :=
  Env.Sat.ofTable_self opsCoreSpecTable_nodup

private theorem opsCoreEnv_sat_own : opsCoreEnv.Sat opsCoreOwnSpecTable :=
  Env.Sat.left opsCoreEnv_sat

private theorem opsCoreEnv_sat_extern : opsCoreEnv.Sat opsCoreAigExternSpecs :=
  Env.Sat.right opsCoreEnv_sat

public theorem opsCoreEnv_noExit :
    ∀ (f : Sym) (as bs : List Ty) (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X X' : XPost),
      opsCoreEnv f as bs xs m Q X → opsCoreEnv f as bs xs m Q X' :=
  Env.ofTable_noExit opsCoreSpecTable_noExit

public theorem opsCoreEnv_has_bv_slice_ok :
    opsCoreEnv.Has "bv_slice_ok" bvSliceOkSpec :=
  Spec.OpsCore.has_bv_slice_ok opsCoreEnv_sat_own

public theorem opsCoreEnv_has_bv_blast_extract :
    opsCoreEnv.Has "bv_blast_extract" bvBlastExtractSpec :=
  Spec.OpsCore.has_bv_blast_extract opsCoreEnv_sat_own

public theorem opsCoreEnv_has_bv_blast_append :
    opsCoreEnv.Has "bv_blast_append" bvBlastAppendSpec :=
  Spec.OpsCore.has_bv_blast_append opsCoreEnv_sat_own

public theorem opsCoreEnv_has_bv_blast_not :
    opsCoreEnv.Has "bv_blast_not" bvBlastNotSpec :=
  Spec.OpsCore.has_bv_blast_not opsCoreEnv_sat_own

public theorem opsCoreEnv_has_bv_blast_bin_bitwise :
    opsCoreEnv.Has "bv_blast_bin_bitwise" bvBlastBinBitwiseSpec :=
  Spec.OpsCore.has_bv_blast_bin_bitwise opsCoreEnv_sat_own

public theorem opsCoreEnv_has_bv_blast_and :
    opsCoreEnv.Has "bv_blast_and" bvBlastAndSpec :=
  Spec.OpsCore.has_bv_blast_and opsCoreEnv_sat_own

public theorem opsCoreEnv_has_bv_blast_or :
    opsCoreEnv.Has "bv_blast_or" bvBlastOrSpec :=
  Spec.OpsCore.has_bv_blast_or opsCoreEnv_sat_own

public theorem opsCoreEnv_has_bv_blast_xor :
    opsCoreEnv.Has "bv_blast_xor" bvBlastXorSpec :=
  Spec.OpsCore.has_bv_blast_xor opsCoreEnv_sat_own

public theorem opsCoreEnv_has_bv_full_adder_carry :
    opsCoreEnv.Has "bv_full_adder_carry" bvFullAdderCarrySpec :=
  Spec.OpsCore.has_bv_full_adder_carry opsCoreEnv_sat_own

public theorem opsCoreEnv_has_bv_blast_add :
    opsCoreEnv.Has "bv_blast_add" bvBlastAddSpec :=
  Spec.OpsCore.has_bv_blast_add opsCoreEnv_sat_own

public theorem opsCoreEnv_has_bv_blast_eq :
    opsCoreEnv.Has "bv_blast_eq" bvBlastEqSpec :=
  Spec.OpsCore.has_bv_blast_eq opsCoreEnv_sat_own

public theorem opsCoreEnv_has_bv_blast_ult :
    opsCoreEnv.Has "bv_blast_ult" bvBlastUltSpec :=
  Spec.OpsCore.has_bv_blast_ult opsCoreEnv_sat_own

public theorem opsCoreEnv_has_bv_blast_get_lsb_d :
    opsCoreEnv.Has "bv_blast_get_lsb_d" bvBlastGetLsbDSpec :=
  Spec.OpsCore.has_bv_blast_get_lsb_d opsCoreEnv_sat_own

private theorem mem_ext_has {Γ : Env} (hSat : Γ.Sat opsCoreAigExternSpecs)
    {nm : Sym} {as bs : List Ty} {sp : Spec as bs}
    (hmem : (⟨nm, as, bs, sp, true⟩ : SpecEntry) ∈ opsCoreAigExternSpecs) (hx : sp.XFree) :
    Γ.Has nm sp :=
  Env.Sat.has hSat hmem hx

private theorem opsCoreEnv_has_bv_mk_and :
    opsCoreEnv.Has "bv_mk_and" bvMkAndSpec :=
  mem_ext_has opsCoreEnv_sat_extern (by simp [opsCoreAigExternSpecs]) bvMkAndSpec_xfree

private theorem opsCoreEnv_has_bv_aig_not :
    opsCoreEnv.Has "bv_aig_not" bvAigNotSpec :=
  mem_ext_has opsCoreEnv_sat_extern (by simp [opsCoreAigExternSpecs]) bvAigNotSpec_xfree

private theorem opsCoreEnv_has_bv_aig_or :
    opsCoreEnv.Has "bv_aig_or" bvAigOrSpec :=
  mem_ext_has opsCoreEnv_sat_extern (by simp [opsCoreAigExternSpecs]) bvAigOrSpec_xfree

private theorem opsCoreEnv_has_bv_aig_xor :
    opsCoreEnv.Has "bv_aig_xor" bvAigXorSpec :=
  mem_ext_has opsCoreEnv_sat_extern (by simp [opsCoreAigExternSpecs]) bvAigXorSpec_xfree

private theorem opsCoreEnv_has_bv_aig_beq :
    opsCoreEnv.Has "bv_aig_beq" bvAigBeqSpec :=
  mem_ext_has opsCoreEnv_sat_extern (by simp [opsCoreAigExternSpecs]) bvAigBeqSpec_xfree

private theorem opsCoreEnv_has_bv_lits_alloc :
    opsCoreEnv.Has "bv_lits_alloc" bvLitsAllocSpec :=
  mem_ext_has opsCoreEnv_sat_extern (by simp [opsCoreAigExternSpecs]) bvLitsAllocSpec_xfree

/-- Canonical segment certificate for `Bitblast.Src.OpsCore`
(`13` functions, `deps = opsCoreAigExternSpecs`). -/
public theorem cert :
    SegCert deps Src.OpsCore.fns Spec.OpsCore.specs := fun Γ hExt hOwn => by
  have hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec :=
    mem_ext_has hExt (by simp [opsCoreAigExternSpecs]) bvMkAndSpec_xfree
  have hAigNot : Γ.Has "bv_aig_not" bvAigNotSpec :=
    mem_ext_has hExt (by simp [opsCoreAigExternSpecs]) bvAigNotSpec_xfree
  have hAigOr : Γ.Has "bv_aig_or" bvAigOrSpec :=
    mem_ext_has hExt (by simp [opsCoreAigExternSpecs]) bvAigOrSpec_xfree
  have hAigXor : Γ.Has "bv_aig_xor" bvAigXorSpec :=
    mem_ext_has hExt (by simp [opsCoreAigExternSpecs]) bvAigXorSpec_xfree
  have hAigBeq : Γ.Has "bv_aig_beq" bvAigBeqSpec :=
    mem_ext_has hExt (by simp [opsCoreAigExternSpecs]) bvAigBeqSpec_xfree
  have hLitsAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec :=
    mem_ext_has hExt (by simp [opsCoreAigExternSpecs]) bvLitsAllocSpec_xfree
  have hSliceOk := Spec.OpsCore.has_bv_slice_ok hOwn
  have hBinBitwise := Spec.OpsCore.has_bv_blast_bin_bitwise hOwn
  have hFac := Spec.OpsCore.has_bv_full_adder_carry hOwn
  simp only [TableImpl, Src.OpsCore.fns, Src.OpsCore.opsCoreFns,
    Src.OpsCore.ops_core_fns, Spec.OpsCore.specs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, bv_slice_ok_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_extract_wp Γ hSliceOk hLitsAlloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_append_wp Γ hSliceOk hLitsAlloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_not_wp Γ hSliceOk hLitsAlloc hAigNot⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_bin_bitwise_wp Γ hSliceOk hLitsAlloc hMkAnd hAigOr hAigXor⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_and_wp Γ hBinBitwise⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_or_wp Γ hBinBitwise⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_xor_wp Γ hBinBitwise⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_full_adder_carry_wp Γ hMkAnd hAigOr hAigXor⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_add_wp Γ hSliceOk hLitsAlloc hAigXor hFac⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_eq_wp Γ hSliceOk hMkAnd hAigBeq⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_ult_wp Γ hSliceOk hAigNot hFac⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_get_lsb_d_wp Γ hSliceOk⟩, trivial⟩

public abbrev opsCore_segCert :
    SegCert opsCoreAigExternSpecs opsCoreFns opsCoreOwnSpecTable := cert

private theorem opsCore_tableImpl :
    TableImpl opsCoreEnv opsCoreFns opsCoreSpecTable := by
  have hseg := cert opsCoreEnv opsCoreEnv_sat_extern opsCoreEnv_sat_own
  simpa [TableImpl, opsCoreFns, ops_core_fns, opsCoreSpecTable, opsCoreOwnSpecTable,
    Spec.OpsCore.specs] using hseg

private theorem opsCore_allFns_wf : AllFns Fn.Wf opsCoreModule.fns := by
  simp only [AllFns, opsCoreModule, opsCoreFns, ops_core_fns]
  exact ⟨bv_slice_ok_wf, bv_blast_extract_wf, bv_blast_append_wf, bv_blast_not_wf,
    bv_blast_bin_bitwise_wf, bv_blast_and_wf, bv_blast_or_wf, bv_blast_xor_wf,
    bv_full_adder_carry_wf, bv_blast_add_wf, bv_blast_eq_wf, bv_blast_ult_wf,
    bv_blast_get_lsb_d_wf, trivial⟩

public theorem opsCore_moduleOk : ModuleOk opsCoreEnv opsCoreModule :=
  Env.ofTable_moduleOk opsCore_checkAcyclic opsCore_allFns_wf opsCore_tableImpl

public theorem opsCore_modEnv_moduleOk :
    ModuleOk (Env.ofModule opsCoreModule opsCoreEnv) opsCoreModule :=
  ModuleOk.ofModule opsCore_moduleOk

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
