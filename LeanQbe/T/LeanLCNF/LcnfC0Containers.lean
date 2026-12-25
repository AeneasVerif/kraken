module

public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
meta import LeanQbe.T.Frontend.C0

/-!
# Pure C0 `ByteArray` & `Array` Runtime (`Milestone R2 Part 1`)

Self-contained, acyclic pure C0 implementation of Lean runtime `ByteArray` (`tag 248`,
`m_other = 1`) and `Array` (`tag 246`) COW primitives plus `lcnf_oob`, elaborated from
[lcnf_c0_containers.c](LeanQbe/T/LeanLCNF/c0/lcnf_c0_containers.c) aligned byte-for-byte with
R0's `LcnfC0Rt` (`sizeof = 33672`, `s.ba_empty @ 33544`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T

local syntax (name := rtR2C0FileCmd) "rt_r2_c0_file! " ident str : command

private meta def elabRtR2C0File : Lean.Elab.Command.CommandElab := fun stx => do
  let pfx : Lean.Ident := ⟨stx[1]⟩
  let path : Lean.TSyntax `str := ⟨stx[2]⟩
  if !(LeanQbe.T.Frontend.C0.getC0Headers (← Lean.getEnv)).contains "lcnf_c0_rt.h" then
    let hdrPath ← LeanQbe.T.Frontend.C0.resolveRepoFilePath "LeanQbe/T/LeanLCNF/c0/lcnf_c0_rt.h"
    let hdr ← IO.FS.readFile hdrPath
    Lean.modifyEnv fun env => LeanQbe.T.Frontend.C0.c0HeaderExt.addEntry env ("lcnf_c0_rt.h", hdr)
  let content ← IO.FS.readFile (← LeanQbe.T.Frontend.C0.resolveRepoFilePath path.getString)
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) content
    (exits := ["lcnf_panic"]) (forceExpose := true) (emitWf := true)

attribute [local command_elab rtR2C0FileCmd] elabRtR2C0File

@[expose] public section

rt_r2_c0_file! rtR2 "LeanQbe/T/LeanLCNF/c0/lcnf_c0_containers.c"

/-! ## Structural Well-Formedness (`Func.Wf`) & Acyclic Module Check -/

theorem rtR2_fns_wf : ∀ f ∈ rtR2_fns, Func.Wf f.body := by
  intro f hf
  simp only [rtR2_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r2_inc_obj_wf
  · exact r2_dec_obj_wf
  · exact r2_mem_copy_bytes_wf
  · exact r2_cmp_byte_slices_wf
  · exact lcnf_oob_wf
  · exact r2_alloc_sarray_wf
  · exact r2_ensure_excl_ba_wf
  · exact lcnf_ba_empty_wf
  · exact lcnf_ba_mk_empty_wf
  · exact lcnf_ba_mk_wf
  · exact lcnf_ba_get_wf
  · exact lcnf_ba_set_wf
  · exact lcnf_ba_push_wf
  · exact lcnf_ba_cmp_op_wf
  · exact r2_alloc_array_wf
  · exact r2_ensure_excl_array_wf
  · exact lcnf_array_mk_empty_wf
  · exact lcnf_array_get_wf
  · exact lcnf_array_set_wf
  · exact lcnf_array_push_wf
  · exact lcnf_array_pop_wf
  · exact lcnf_array_swap_wf

/-- R2 Part 1 verified C0 containers module (`ByteArray` + `Array` + `lcnf_oob`), calling R0
allocator/RC externs (`lcnf_alloc`, `lcnf_free_obj`, `lcnf_dec_ref_cold`, `lcnf_mark_persistent`)
and exiting via `lcnf_panic`. -/
def rtR2Mod : LeanQbe.T.Module :=
  { fns := rtR2_fns
    externs :=
      [ { name := "lcnf_alloc", as := [i64, i64], rs := [i64] }
      , { name := "lcnf_free_obj", as := [i64, i64], rs := [] }
      , { name := "lcnf_dec_ref_cold", as := [i64, i64], rs := [] }
      , { name := "lcnf_mark_persistent", as := [i64, i64], rs := [] } ]
    exits := ["lcnf_panic"] }

theorem rtR2_checkAcyclic : rtR2Mod.checkAcyclic = true := by
  t_kernel_rfl

end

end LeanQbe.T.LeanLCNF
