/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Bitblast.Src.Full
public import LeanQbe.T.Examples.Bitblast.Spec.Validate
public import LeanQbe.T.Examples.Bitblast.Spec.Aig
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
public import LeanQbe.T.Examples.Bitblast.Spec.Driver
import LeanQbe.T.Examples.Bitblast.Proofs.Validate
import LeanQbe.T.Examples.Bitblast.Proofs.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
import LeanQbe.T.Examples.Bitblast.Proofs.Driver
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# End-to-End 32-Op Bitblast Module Soundness & UNSAT Proof (`Proofs.Full`)

Composes all `7` upward-only `SegCert` segment hubs (`Proofs.Validate`, `Proofs.Aig`,
`Proofs.Tseitin`, `Proofs.OpsCore`, `Proofs.OpsShiftMul`, `Proofs.OpsDivCpop`, `Proofs.Driver`)
into flat `bitblast_moduleOk : ModuleOk bitblastEnv bitblastModule`, derives top-level
`bv_solve_bytes_unsat_wp` (`XPost := False`) covering all `32` `BVP1` opcodes, and proves
concrete `Mem 64` non-vacuity `nv_bv_solve_bytes_unsat` (`<= std3`, `0` `public section`, `0`
legacy `Proof.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Full

open Std Std.Sat Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-- Canonical `64`-row own specification table matching `bitblastModule.fns` 1-to-1. -/
@[expose] public def bitblastOwnSpecTable : List SpecEntry :=
  Spec.Validate.specs
  ++ Spec.Aig.specs
  ++ Spec.Tseitin.specs
  ++ Spec.OpsCore.specs
  ++ Spec.OpsShiftMul.specs
  ++ Spec.OpsDivCpop.specs
  ++ Spec.Driver.specs

/-- Closed `65`-row specification table for `bitblastModule` (`64` defined fns + `1` extern,
all `noExit = true`). -/
@[expose] public def bitblastSpecTable : List SpecEntry :=
  bitblastOwnSpecTable ++
    [⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64], kissatSolveBytesUnsatSpec, true⟩]

/-- Closed canonical `Env` for `bitblastModule`. -/
@[expose] public def bitblastEnv : Env := Env.ofTable bitblastSpecTable

/-- Callee prefix before `bv_solve_bytes` inside `bitblastModule.fns` (`63` fns). -/
public def bitblastPre : List Fn :=
  Validate.fns ++ Aig.fns ++ Tseitin.fns ++ OpsCore.fns ++
    OpsShiftMul.fns ++ OpsDivCpop.fns ++ Driver.fns.take 6

/-- Top-level `bv_solve_bytes` entry function matching the `64`th slot of `bitblastModule.fns`. -/
@[expose] public def bvSolveBytesFn : Fn :=
  ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64], Driver.bv_solve_bytes_body⟩

/-- Restricted `Env` visible to `bv_solve_bytes` (`63` internal callees + `kissat_solve_bytes`). -/
public def bitblastSolvedEnv : Env :=
  Env.restrict bitblastEnv
    (bitblastPre.map Fn.sig ++ bitblastModule.externs.map Extern.sig)

/-- Concrete `BVP1` byte sequence encoding `BCONST false` (`52` bytes = `13` LE `u32` words). -/
@[expose] public def nvProgBytes : List UInt8 :=
  BVProg.wordsToBytesLE [0x31505642, 1, 0, 1, 0, 0, 0, 0, 25, 1, 0, 0, 0]

public def nvProgPtr : BitVec 64 := 0x100000#64
@[expose] public def nvProgLen : BitVec 64 := 52#64
public def nvWorkPtr : BitVec 64 := 0x100034#64
@[expose] public def nvWorkCap : BitVec 64 := 0x1000#64
@[expose] public def nvFuel : BitVec 64 := 1#64

/-- Concrete `Mem 64` slab holding `nvProgBytes` at `0x100000` plus `0x1000` scratch bytes. -/
public def nvMem : Mem 64 :=
  (nvProgBytes ++ List.replicate 0x1000 (0 : UInt8)).At nvProgPtr

public theorem bitblastSpecTable_length : bitblastSpecTable.length = 65 := rfl

public theorem bitblastSpecTable_nodup : (bitblastSpecTable.map SpecEntry.name).Nodup := by
  show ([ "bv_read_u32", "bv_count_atoms", "bv_validate_node", "bv_validate"
    , "bv_hash_pair", "bv_aig_init", "bv_mk_and", "bv_aig_not"
    , "bv_aig_or", "bv_aig_xor", "bv_aig_beq", "bv_aig_ite"
    , "bv_lits_mark", "bv_lits_release", "bv_lits_alloc"
    , "bv_coi_mark", "bv_dec_len", "bv_lit_bytes", "bv_write_dec"
    , "bv_write_lit", "bv_write_dimacs_hdr", "bv_write_clause_end", "bv_dimacs_write"
    , "bv_slice_ok", "bv_blast_extract", "bv_blast_append", "bv_blast_not"
    , "bv_blast_bin_bitwise", "bv_blast_and", "bv_blast_or", "bv_blast_xor"
    , "bv_full_adder_carry", "bv_blast_add", "bv_blast_eq", "bv_blast_ult"
    , "bv_blast_get_lsb_d"
    , "bv_copy_lits", "bv_blast_replicate", "bv_blast_rotl", "bv_blast_rotr"
    , "bv_blast_ashrc", "bv_blast_reverse", "bv_blast_shift_var", "bv_blast_shl"
    , "bv_blast_ushr", "bv_blast_ashr", "bv_blast_mul", "bv_blast_clz"
    , "bv_blast_ite_into", "bv_blast_ite_slice", "bv_blast_sub_with_borrow"
    , "bv_blast_udiv_umod", "bv_blast_udiv", "bv_blast_umod", "bv_blast_add_into"
    , "bv_blast_cpop_layer", "bv_blast_cpop"
    , "bv_eval_ops_core", "bv_eval_ops_shift_mul", "bv_eval_ops_div_cpop"
    , "bv_eval_node", "bv_eval_program", "bv_init_workspace", "bv_solve_bytes"
    , "kissat_solve_bytes" ] : List String).Nodup
  decide

public theorem bitblastSpecTable_noExit : ∀ e ∈ bitblastSpecTable, e.noExit = true := by
  intro e he
  simp only [bitblastSpecTable, bitblastOwnSpecTable,
    Spec.Validate.specs, Spec.Aig.specs, Spec.Tseitin.specs, Spec.OpsCore.specs,
    Spec.OpsShiftMul.specs, Spec.OpsDivCpop.specs, Spec.Driver.specs,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((((((he | he) | he) | he) | he) | he) | he) | rfl
  · rcases he with rfl | rfl | rfl | rfl <;> rfl
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> rfl
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> rfl
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl

public theorem bitblastEnv_noExit :
    ∀ f as bs xs m Q X X',
      bitblastEnv f as bs xs m Q X → bitblastEnv f as bs xs m Q X' :=
  Env.ofTable_noExit bitblastSpecTable_noExit

public theorem bitblastEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : bitblastSpecTable[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by
      intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → bitblastEnv e.name e.as e.rs xs m Q X :=
  fun xs m Q X h =>
    Env.ofTable_of_mem (List.mem_of_getElem? hi) bitblastSpecTable_nodup (hno xs m Q X h)

/-! ## Spec Refinement Bridges (`OpsShiftMul` & `OpsDivCpop` -> `OpsCore`) -/

private theorem smBvBlastAddSpec_refines_opsCore
    {xs : Tup Val [i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : smBvBlastAddSpec xs m Q X) : bvBlastAddSpec xs m Q X := by
  rcases xs with ⟨hPtr, aOff, bOff, w, ⟨⟩⟩
  rcases h with ⟨hdr, g, aw, ht, lp, R, haig, hlp_eq, hreq, hwf, hm, hQ⟩
  obtain ⟨hoom0, _, hsA, hsB⟩ := hreq rfl
  obtain ⟨hwfA, hwfB⟩ := hwf hoom0 rfl hsA hsB
  refine ⟨hdr, g, aw, ht, lp, R, haig, Nat.le_of_eq hlp_eq.symm, fun _ _ _ =>
    ⟨fun j hj => by rw [haig.aig_len_eq]; exact hwfA j hj,
     fun j hj => by rw [haig.aig_len_eq]; exact hwfB j hj⟩, hm, ?_⟩
  intro ret hdr' g' aw' ht' lp' m' hfr hext _ haig' hlp' hpres hlits_le _ hlcap' _ _ hok_r hoom_r
    hm'
  refine hQ ret hdr' g' aw' ht' lp' m' hfr hext haig' hlp' hlits_le hlcap' hpres
    (fun hbad => by
      rcases hbad with h1 | h2 | h3 | h4
      · exact absurd hoom0 h1
      · cases h2
      · rw [hsA] at h3; cases h3
      · rw [hsB] at h4; cases h4)
    hoom_r
    (fun hz => by
      obtain ⟨h0, h1, h2, _, hret, hlen, hwf', hsd⟩ := hok_r hz
      exact ⟨h0, rfl, h1, h2, hret, hlen,
        fun j hj => by rw [← haig'.aig_len_eq]; exact hwf' j hj, hsd⟩)
    hm'

private theorem dcBvBlastEqSpec_refines_opsCore
    {xs : Tup Val [i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : Spec.OpsDivCpop.bvBlastEqSpec xs m Q X) : bvBlastEqSpec xs m Q X := by
  rcases xs with ⟨hPtr, aOff, bOff, w, ⟨⟩⟩
  rcases h with ⟨hdr, g, aw, ht, lp, R, haig, hcap_le, hlen_cap, hwf, hm, hQ⟩
  refine ⟨hdr, g, aw, ht, lp, R, haig, Nat.le_trans hlen_cap hcap_le,
    fun h0 hsA hsB => by
      obtain ⟨hlc, hptr, ha_s⟩ := sliceBoundsOk_sum hsA
      obtain ⟨_, _, hb_s⟩ := sliceBoundsOk_sum hsB
      obtain ⟨hwfA, hwfB⟩ := hwf h0 hlc hptr ha_s hb_s
      exact ⟨hwfA.2, hwfB.2⟩, hm, ?_⟩
  intro ret hdr' g' aw' ht' m' hfr hext hsz haig' hoom_pr hbound hok_r hoom_r hm'
  refine hQ ret hdr' g' aw' ht' m' hfr hext hsz haig' hoom_pr
    (fun h0 hlc hptr ha_s hb_s hc hg =>
      hbound h0 (sliceBoundsOk_of_parts hlc hptr ha_s) (sliceBoundsOk_of_parts hlc hptr hb_s)
        hc hg)
    hoom_r
    (fun hz => by
      obtain ⟨h0, hsA, hsB, hret_lt, hev⟩ := hok_r hz
      obtain ⟨hlc, hptr, ha_s⟩ := sliceBoundsOk_sum hsA
      obtain ⟨_, _, hb_s⟩ := sliceBoundsOk_sum hsB
      refine ⟨h0, hlc, hptr, ha_s, hb_s, hret_lt, fun ρ => ?_⟩
      rw [hev ρ]
      by_cases hall : ∀ j < w.toNat,
          g.evalLit ρ (UInt32.ofBitVec (lp.getD (aOff.toNat + j) 0#32)) =
            g.evalLit ρ (UInt32.ofBitVec (lp.getD (bOff.toNat + j) 0#32))
      · have hveq : Spec.OpsDivCpop.sliceVal g ρ lp aOff.toNat w.toNat =
            Spec.OpsDivCpop.sliceVal g ρ lp bOff.toNat w.toNat := by
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          rw [Proofs.Lib.OpsDivCpop.sliceVal_getLsbD hj,
              Proofs.Lib.OpsDivCpop.sliceVal_getLsbD hj]
          exact hall j hj
        rw [decide_eq_true hall, decide_eq_true hveq]
      · have hvne : Spec.OpsDivCpop.sliceVal g ρ lp aOff.toNat w.toNat ≠
            Spec.OpsDivCpop.sliceVal g ρ lp bOff.toNat w.toNat := fun heq => hall fun j hj => by
          have := congrArg (fun v => v.getLsbD j) heq
          rwa [Proofs.Lib.OpsDivCpop.sliceVal_getLsbD hj,
              Proofs.Lib.OpsDivCpop.sliceVal_getLsbD hj] at this
        rw [decide_eq_false hall, decide_eq_false hvne])
    hm'

/-! ## `SegCert` Composition & Closed `ModuleOk` -/

private theorem bitblastEnv_sat_self : bitblastEnv.Sat bitblastSpecTable :=
  Env.Sat.ofTable_self bitblastSpecTable_nodup

private theorem bitblastEnv_sat_opsCoreDeps : bitblastEnv.Sat Proofs.OpsCore.deps := by
  refine Env.Sat.ofTable bitblastSpecTable_nodup fun e he => ?_
  simp only [Proofs.OpsCore.deps, Proofs.OpsCore.opsCoreAigExternSpecs,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [bitblastSpecTable, bitblastOwnSpecTable, Spec.Aig.specs]

private theorem bitblastEnv_sat_opsShiftMulDeps : bitblastEnv.Sat Proofs.OpsShiftMul.deps := by
  intro e he xs m Q X h
  simp only [Proofs.OpsShiftMul.deps, opsShiftMulExternSpecTable,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bitblastEnv_row_at 6 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 8 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 11 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 12 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 13 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 14 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 23 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 32 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X
      (smBvBlastAddSpec_refines_opsCore (X := X) h)

private theorem bitblastEnv_sat_opsDivCpopDeps : bitblastEnv.Sat Proofs.OpsDivCpop.deps := by
  intro e he xs m Q X h
  simp only [Proofs.OpsDivCpop.deps, Proofs.Lib.OpsDivCpop.opsDivCpopDeps,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bitblastEnv_row_at 6 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 7 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 8 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 9 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 11 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 12 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 13 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 14 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 23 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bitblastEnv_row_at 33 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X
      (dcBvBlastEqSpec_refines_opsCore (X := X) h)

private theorem bitblastEnv_sat_driverDeps : bitblastEnv.Sat Proofs.Driver.deps := by
  refine Env.Sat.ofTable bitblastSpecTable_nodup fun e he => ?_
  simp only [Proofs.Driver.deps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [bitblastSpecTable, bitblastOwnSpecTable,
      Spec.Validate.specs, Spec.Aig.specs, Spec.Tseitin.specs, Spec.OpsCore.specs,
      Spec.OpsShiftMul.specs, Spec.OpsDivCpop.specs, Spec.Driver.specs]

private theorem bitblastModule_fns_nodup : (bitblastModule.fns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic bitblastModule_checkAcyclic

/-- All `64` C0 functions of `bitblastModule` implement `bitblastSpecTable`. -/
public theorem bitblastModule_tableImpl :
    TableImpl bitblastEnv bitblastModule.fns bitblastSpecTable := by
  have hOwn := Env.Sat.left bitblastEnv_sat_self
  have h012345 := Env.Sat.left hOwn
  have h01234 := Env.Sat.left h012345
  have h0123 := Env.Sat.left h01234
  have h012 := Env.Sat.left h0123
  have h01 := Env.Sat.left h012
  have hV := Proofs.Validate.cert bitblastEnv (Env.Sat.nil bitblastEnv) (Env.Sat.left h01)
  have hA := Proofs.Aig.cert bitblastEnv (Env.Sat.nil bitblastEnv) (Env.Sat.right h01)
  have hT := Proofs.Tseitin.cert bitblastEnv (Env.Sat.nil bitblastEnv) (Env.Sat.right h012)
  have hC := Proofs.OpsCore.cert bitblastEnv bitblastEnv_sat_opsCoreDeps (Env.Sat.right h0123)
  have hS := Proofs.OpsShiftMul.cert bitblastEnv bitblastEnv_sat_opsShiftMulDeps
    (Env.Sat.right h01234)
  have hD := Proofs.OpsDivCpop.cert bitblastEnv bitblastEnv_sat_opsDivCpopDeps
    (Env.Sat.right h012345)
  have hR := Proofs.Driver.cert bitblastEnv bitblastEnv_sat_driverDeps (Env.Sat.right hOwn)
  have hVA := TableImpl.append_sigs hV Proofs.Validate.specs_sigs hA
  have hVAT := TableImpl.append_sigs hVA
    (by simp [List.map_append, Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs]) hT
  have hVATC := TableImpl.append_sigs hVAT
    (by simp [List.map_append, Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs,
      Proofs.Tseitin.specs_sigs]) hC
  have hVATCS := TableImpl.append_sigs hVATC
    (by simp [List.map_append, Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs,
      Proofs.Tseitin.specs_sigs, Proofs.OpsCore.specs_sigs]) hS
  have hVATCSD := TableImpl.append_sigs hVATCS
    (by simp [List.map_append, Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs,
      Proofs.Tseitin.specs_sigs, Proofs.OpsCore.specs_sigs, Proofs.OpsShiftMul.specs_sigs]) hD
  have hAll64 := TableImpl.append_sigs hVATCSD
    (by simp [List.map_append, Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs,
      Proofs.Tseitin.specs_sigs, Proofs.OpsCore.specs_sigs, Proofs.OpsShiftMul.specs_sigs,
      Proofs.OpsDivCpop.specs_sigs]) hR
  have hOwnSigs : bitblastOwnSpecTable.map SpecEntry.sig = bitblastModule.fns.map Fn.sig := by
    simp [bitblastOwnSpecTable, bitblastModule_fns, bitblastFns, List.map_append,
      Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs, Proofs.Tseitin.specs_sigs,
      Proofs.OpsCore.specs_sigs, Proofs.OpsShiftMul.specs_sigs, Proofs.OpsDivCpop.specs_sigs,
      Proofs.Driver.specs_sigs]
  have hTrail := TableImpl.append_sigs (f₂ := ([] : List Fn))
    (r₂ := [⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      kissatSolveBytesUnsatSpec, true⟩]) hAll64 hOwnSigs trivial
  simpa only [bitblastModule_fns, bitblastFns, bitblastSpecTable, bitblastOwnSpecTable,
    List.append_nil] using hTrail

/-- Closed `ModuleOk` for `bitblastModule` against the canonical `65`-row `bitblastEnv`. -/
public theorem bitblast_moduleOk : ModuleOk bitblastEnv bitblastModule :=
  Module.moduleOk_of_checkAcyclic bitblastModule_checkAcyclic bitblastModule_wf
    (Env.ofTable_sound bitblastModule_fns_nodup bitblastModule_tableImpl)

private theorem bitblastModule_fns_split :
    bitblastModule.fns = bitblastPre ++ [bvSolveBytesFn] := by
  rfl

/-- Top-level `bv_solve_bytes` UNSAT soundness (`XPost := False`) covering all `32` `BVP1`
opcodes, restricted to declared internal callees and extern `kissat_solve_bytes` UNSAT contract. -/
public theorem bv_solve_bytes_unsat_wp (progPtr progLen workPtr workCap fuel : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (progBytes : List UInt8) (R : Mem 64 → Prop)
    (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64),
      (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m' →
      (r = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) →
      (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel → r = 20#64) →
      Q (r, ⟨⟩) m') :
    Func.wp bitblastSolvedEnv Driver.bv_solve_bytes_body
      (progPtr, progLen, workPtr, workCap, fuel, ⟨⟩) m Q (fun _ _ _ _ => False) :=
  bitblast_moduleOk.wp_restrict (fn := bvSolveBytesFn) bitblastModule_fns_split
    (bitblastEnv_row_at 63 ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        bvSolveBytesSpec, true⟩ (by rfl) (by intro _ _ _ _ h; exact h)
      (progPtr, progLen, workPtr, workCap, fuel, ⟨⟩) m Q (fun _ _ _ _ => False)
      ⟨progBytes, R, hplen, hm, fun r m' hm' hunsat htriv => hQ r m' hm' hunsat htriv⟩)

/-- `ValidBVP1` holds for concrete `nvProgBytes`. -/
public theorem nvProgBytes_valid : ValidBVP1 nvProgBytes :=
  { len_ge := by decide
    len_mod4 := by decide
    magic_eq := by decide
    ver_eq := by decide
    nodes_pos := by decide
    root_lt := by decide
    total_len := by decide
    atoms_ok := by decide
    nodes_ok := by
      intro i hi
      have h3 : u32At nvProgBytes 3 = 1 := by decide
      have hi0 : i = 0 := by omega
      subst hi0
      decide
    root_bool := by decide }

/-- Workspace-fit and trivial-UNSAT preconditions hold concretely for `(nvProgPtr, nvWorkPtr)`. -/
public theorem nvProgBytes_trivialUnsat :
    bvSolveTrivialUnsatCond nvProgPtr nvProgBytes nvWorkPtr nvWorkCap nvFuel := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    nvProgBytes_valid, ⟨by decide, by decide⟩, ?_, by decide⟩
  intro i hi
  have h3 : u32At nvProgBytes 3 = 1 := by decide
  have hi0 : i = 0 := by omega
  subst hi0
  decide

/-- Concrete `Mem 64` satisfies the separation-logic footprint of `bv_solve_bytes`. -/
public theorem nvMem_ok :
    (bytes nvProgPtr nvProgBytes ⋆ region nvWorkPtr nvWorkCap.toNat ⋆
      (ExtHashMap.emp : Mem 64 → Prop)) nvMem := by
  have hl_p : nvProgBytes.length = 52 := rfl
  have hl_rep : (List.replicate 0x1000 (0 : UInt8)).length = 0x1000 := List.length_replicate
  have hlen : nvProgBytes.length + (List.replicate 0x1000 (0 : UInt8)).length ≤ 2 ^ 64 := by
    rw [hl_p, hl_rep]; decide
  have hsep := Mem.At_append_sep nvProgBytes (List.replicate 0x1000 (0 : UInt8)) nvProgPtr hlen
  have hself : Eq ((nvProgBytes ++ List.replicate 0x1000 (0 : UInt8)).At nvProgPtr) nvMem := rfl
  have hadr : nvProgPtr + BitVec.ofNat 64 nvProgBytes.length = nvWorkPtr := by
    rw [hl_p]; rfl
  rw [hsep, hadr] at hself
  have h1 : (bytes nvProgPtr nvProgBytes ⋆ region nvWorkPtr nvWorkCap.toNat) nvMem := by
    rw [sep_comm] at hself ⊢
    exact sep_mono (P := Eq ((List.replicate 0x1000 (0 : UInt8)).At nvWorkPtr))
      (fun _ h => ⟨List.replicate 0x1000 (0 : UInt8), hl_rep, h.symm⟩) hself
  simpa [Std.ExtHashMap.sep_emp] using h1

/-- Concrete `Mem 64` non-vacuity witness for `bv_solve_bytes_unsat_wp` returning `20#64` on a
1-node `BCONST false` `BVP1` program (`<= std3`). -/
public theorem nv_bv_solve_bytes_unsat :
    Func.wp bitblastSolvedEnv Driver.bv_solve_bytes_body
      (nvProgPtr, nvProgLen, nvWorkPtr, nvWorkCap, nvFuel, ⟨⟩) nvMem
      (fun r m' =>
        r.1 = 20#64 ∧
        (bytes nvProgPtr nvProgBytes ⋆ region nvWorkPtr nvWorkCap.toNat ⋆
          (ExtHashMap.emp : Mem 64 → Prop)) m' ∧
        (∀ prog : BVLogicalExpr, BVProg.parse nvProgBytes = some prog → prog.Unsat))
      (fun _ _ _ _ => False) :=
  bv_solve_bytes_unsat_wp nvProgPtr nvProgLen nvWorkPtr nvWorkCap nvFuel nvMem _
    nvProgBytes ExtHashMap.emp (by decide) nvMem_ok
    (fun r m' hm' hunsat htriv =>
      have hr20 : r = 20#64 := htriv nvProgBytes_trivialUnsat
      ⟨hr20, hm', hunsat hr20⟩)

end LeanQbe.T.Examples.Bitblast.Proofs.Full
