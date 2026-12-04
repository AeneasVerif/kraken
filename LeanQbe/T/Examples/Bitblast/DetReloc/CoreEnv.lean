/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocBoundary
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.Spec.Validate
public import LeanQbe.T.Examples.Bitblast.Spec.Aig
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
public import LeanQbe.T.Examples.Bitblast.Spec.Driver
public import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_dimacs_write
public import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_init_workspace_bytes
import LeanQbe.T.Examples.Bitblast.Proofs.Validate
import LeanQbe.T.Examples.Bitblast.Proofs.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_coi_mark
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_dec_len
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_lit_bytes
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_write_dec
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_write_lit
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_write_dimacs_hdr
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_write_clause_end
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_ops_core
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_ops_shift_mul
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_ops_div_cpop
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_node
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_program
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_init_workspace
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas

/-!
# Header-Move-Polymorphic `ModuleOk` for `bbCoreModule` (`Bitblast.DetReloc.CoreEnv`)

Assembles `bbCoreAt_moduleOk : ModuleOk bbCoreAtEnv bbCoreModule` (`63` fns, `externs = []`) using
`bvEval*AtSpec`, `bvDimacsWriteAtSpec`, and `bvInitWorkspaceSpec`, together with generic supermodule
embedding (`interpFlat_subset`) and heap framing (`interpFlat_frame`) helpers for `Env.orRun`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.DetReloc

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

@[expose] public section

def bbTseitinAtSpecs : List SpecEntry :=
  Spec.Tseitin.specs.take 7 ++
    [⟨"bv_dimacs_write", [i64, i32], [.bool], bvDimacsWriteAtSpec, true⟩]

def bbDriverAtSpecs : List SpecEntry :=
  [ ⟨"bv_eval_ops_core", [i64, i32], [.bool], bvEvalOpsCoreAtSpec, true⟩
  , ⟨"bv_eval_ops_shift_mul", [i64, i32], [.bool], bvEvalOpsShiftMulAtSpec, true⟩
  , ⟨"bv_eval_ops_div_cpop", [i64, i32], [.bool], bvEvalOpsDivCpopAtSpec, true⟩
  , ⟨"bv_eval_node", [i64, i32], [.bool], bvEvalNodeAtSpec, true⟩
  , ⟨"bv_eval_program", [i64], [.bool], bvEvalProgramAtSpec, true⟩
  , ⟨"bv_init_workspace", [i64, i64, i64, i64], [.bool], bvInitWorkspaceSpec, true⟩ ]

def bbCoreSpecTable : List SpecEntry :=
  Spec.Validate.specs
  ++ Spec.Aig.specs
  ++ bbTseitinAtSpecs
  ++ Spec.OpsCore.specs
  ++ Spec.OpsShiftMul.specs
  ++ Spec.OpsDivCpop.specs
  ++ bbDriverAtSpecs

def bbCoreAtEnv : Env := Env.ofTable bbCoreSpecTable

end

public section

theorem bbCoreSpecTable_length : bbCoreSpecTable.length = 63 := rfl

theorem bbCoreSpecTable_nodup : (bbCoreSpecTable.map SpecEntry.name).Nodup := by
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
    , "bv_eval_node", "bv_eval_program", "bv_init_workspace" ] : List String).Nodup
  decide

theorem bbCoreAtEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : bbCoreSpecTable[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by
      intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → bbCoreAtEnv e.name e.as e.rs xs m Q X :=
  fun xs m Q X h =>
    Env.ofTable_of_mem (List.mem_of_getElem? hi) bbCoreSpecTable_nodup (hno xs m Q X h)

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
    (h : Spec.OpsDivCpop.bvBlastEqSpec xs m Q X) : Spec.OpsCore.bvBlastEqSpec xs m Q X := by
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

private theorem bbCoreAtEnv_sat_self : bbCoreAtEnv.Sat bbCoreSpecTable :=
  Env.Sat.ofTable_self bbCoreSpecTable_nodup

private theorem bbCoreAtEnv_sat_opsCoreDeps : bbCoreAtEnv.Sat Proofs.OpsCore.deps := by
  refine Env.Sat.ofTable bbCoreSpecTable_nodup fun e he => ?_
  simp only [Proofs.OpsCore.deps, Proofs.OpsCore.opsCoreAigExternSpecs,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [bbCoreSpecTable, Spec.Aig.specs]

private theorem bbCoreAtEnv_sat_opsShiftMulDeps :
    bbCoreAtEnv.Sat Proofs.OpsShiftMul.deps := by
  intro e he xs m Q X h
  simp only [Proofs.OpsShiftMul.deps, opsShiftMulExternSpecTable,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bbCoreAtEnv_row_at 6 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 8 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 11 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 12 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 13 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 14 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 23 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 32 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X
      (smBvBlastAddSpec_refines_opsCore (X := X) h)

private theorem bbCoreAtEnv_sat_opsDivCpopDeps :
    bbCoreAtEnv.Sat Proofs.OpsDivCpop.deps := by
  intro e he xs m Q X h
  simp only [Proofs.OpsDivCpop.deps, Proofs.Lib.OpsDivCpop.opsDivCpopDeps,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bbCoreAtEnv_row_at 6 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 7 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 8 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 9 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 11 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 12 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 13 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 14 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 23 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X h
  · exact bbCoreAtEnv_row_at 33 _ (hi := rfl) (hno := fun _ _ _ _ hs => hs) xs m Q X
      (dcBvBlastEqSpec_refines_opsCore (X := X) h)

private theorem tseitinAt_cert :
    SegCert ([] : List SpecEntry) Src.Tseitin.fns bbTseitinAtSpecs := fun Γ _ hSat => by
  have hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec :=
    Env.Sat.has hSat (e := ⟨"bv_dec_len", [i32], [i64], bvDecLenSpec, true⟩)
      (by simp [bbTseitinAtSpecs, Spec.Tseitin.specs]) bvDecLenSpec_xfree
  have hLitBytes : Γ.Has "bv_lit_bytes" bvLitBytesSpec :=
    Env.Sat.has hSat (e := ⟨"bv_lit_bytes", [i32], [i64], bvLitBytesSpec, true⟩)
      (by simp [bbTseitinAtSpecs, Spec.Tseitin.specs]) bvLitBytesSpec_xfree
  have hWriteDec : Γ.Has "bv_write_dec" bvWriteDecSpec :=
    Env.Sat.has hSat (e := ⟨"bv_write_dec", [i64, i32], [i64], bvWriteDecSpec, true⟩)
      (by simp [bbTseitinAtSpecs, Spec.Tseitin.specs]) bvWriteDecSpec_xfree
  have hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec :=
    Env.Sat.has hSat (e := ⟨"bv_write_lit", [i64, i32], [i64], bvWriteLitSpec, true⟩)
      (by simp [bbTseitinAtSpecs, Spec.Tseitin.specs]) bvWriteLitSpec_xfree
  have hWriteHdr : Γ.Has "bv_write_dimacs_hdr" bvWriteDimacsHdrSpec :=
    Env.Sat.has hSat
      (e := ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64], bvWriteDimacsHdrSpec, true⟩)
      (by simp [bbTseitinAtSpecs, Spec.Tseitin.specs]) bvWriteDimacsHdrSpec_xfree
  have hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec :=
    Env.Sat.has hSat (e := ⟨"bv_write_clause_end", [i64], [i64], bvWriteClauseEndSpec, true⟩)
      (by simp [bbTseitinAtSpecs, Spec.Tseitin.specs]) bvWriteClauseEndSpec_xfree
  simp only [Src.Tseitin.fns, Src.Tseitin.tseitin_fns, bbTseitinAtSpecs, Spec.Tseitin.specs,
    List.take]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, Proofs.Tseitin.bv_coi_mark_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, Proofs.Tseitin.bv_dec_len_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, Proofs.Tseitin.bv_lit_bytes_wp Γ hDecLen⟩,
    ⟨⟨rfl, rfl, rfl⟩, Proofs.Tseitin.bv_write_dec_wp Γ hDecLen⟩,
    ⟨⟨rfl, rfl, rfl⟩, Proofs.Tseitin.bv_write_lit_wp Γ hWriteDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, Proofs.Tseitin.bv_write_dimacs_hdr_wp Γ hWriteDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, Proofs.Tseitin.bv_write_clause_end_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, Proofs.Tseitin.bv_dimacs_write_at_wp Γ hDecLen hLitBytes hWriteLit
      hWriteHdr hWriteEnd⟩,
    trivial⟩

private theorem driverAt_cert :
    SegCert bbCoreSpecTable (Src.Driver.fns.take 6) bbDriverAtSpecs := fun Γ hDeps hOwn => by
  have hasCore : ∀ {nm : Sym} {as bs : List Ty} {sp : Spec as bs},
      (⟨nm, as, bs, sp, true⟩ : SpecEntry) ∈ bbCoreSpecTable → sp.XFree → Γ.Has nm sp :=
    fun hmem hx => Env.Sat.has hDeps hmem hx
  have hRead := hasCore (nm := "bv_read_u32") (by simp [bbCoreSpecTable, Spec.Validate.specs])
    bvReadU32Spec_xfree
  have hCount := hasCore (nm := "bv_count_atoms") (by simp [bbCoreSpecTable, Spec.Validate.specs])
    bvCountAtomsSpec_xfree
  have hAigInit := hasCore (nm := "bv_aig_init") (by simp [bbCoreSpecTable, Spec.Aig.specs])
    bvAigInitSpec_xfree
  have hMkAnd := hasCore (nm := "bv_mk_and") (by simp [bbCoreSpecTable, Spec.Aig.specs])
    bvMkAndSpec_xfree
  have hAigNot := hasCore (nm := "bv_aig_not") (by simp [bbCoreSpecTable, Spec.Aig.specs])
    bvAigNotSpec_xfree
  have hAigOr := hasCore (nm := "bv_aig_or") (by simp [bbCoreSpecTable, Spec.Aig.specs])
    bvAigOrSpec_xfree
  have hAigXor := hasCore (nm := "bv_aig_xor") (by simp [bbCoreSpecTable, Spec.Aig.specs])
    bvAigXorSpec_xfree
  have hAigBeq := hasCore (nm := "bv_aig_beq") (by simp [bbCoreSpecTable, Spec.Aig.specs])
    bvAigBeqSpec_xfree
  have hAigIte := hasCore (nm := "bv_aig_ite") (by simp [bbCoreSpecTable, Spec.Aig.specs])
    bvAigIteSpec_xfree
  have hLitsAlloc := hasCore (nm := "bv_lits_alloc") (by simp [bbCoreSpecTable, Spec.Aig.specs])
    bvLitsAllocSpec_xfree
  have hExtract := hasCore (nm := "bv_blast_extract")
    (by simp [bbCoreSpecTable, Spec.OpsCore.specs]) Spec.OpsCore.bvBlastExtractSpec_xfree
  have hAppend := hasCore (nm := "bv_blast_append")
    (by simp [bbCoreSpecTable, Spec.OpsCore.specs]) Spec.OpsCore.bvBlastAppendSpec_xfree
  have hNot := hasCore (nm := "bv_blast_not")
    (by simp [bbCoreSpecTable, Spec.OpsCore.specs]) Spec.OpsCore.bvBlastNotSpec_xfree
  have hAnd := hasCore (nm := "bv_blast_and")
    (by simp [bbCoreSpecTable, Spec.OpsCore.specs]) Spec.OpsCore.bvBlastAndSpec_xfree
  have hOr := hasCore (nm := "bv_blast_or")
    (by simp [bbCoreSpecTable, Spec.OpsCore.specs]) Spec.OpsCore.bvBlastOrSpec_xfree
  have hXor := hasCore (nm := "bv_blast_xor")
    (by simp [bbCoreSpecTable, Spec.OpsCore.specs]) Spec.OpsCore.bvBlastXorSpec_xfree
  have hAdd := hasCore (nm := "bv_blast_add")
    (by simp [bbCoreSpecTable, Spec.OpsCore.specs]) Spec.OpsCore.bvBlastAddSpec_xfree
  have hEq := hasCore (nm := "bv_blast_eq")
    (by simp [bbCoreSpecTable, Spec.OpsCore.specs]) Spec.OpsCore.bvBlastEqSpec_xfree
  have hUlt := hasCore (nm := "bv_blast_ult")
    (by simp [bbCoreSpecTable, Spec.OpsCore.specs]) Spec.OpsCore.bvBlastUltSpec_xfree
  have hGetLsbD := hasCore (nm := "bv_blast_get_lsb_d")
    (by simp [bbCoreSpecTable, Spec.OpsCore.specs]) Spec.OpsCore.bvBlastGetLsbDSpec_xfree
  have hRep := hasCore (nm := "bv_blast_replicate")
    (by simp [bbCoreSpecTable, Spec.OpsShiftMul.specs]) Spec.OpsShiftMul.bvBlastReplicateSpec_xfree
  have hRotl := hasCore (nm := "bv_blast_rotl")
    (by simp [bbCoreSpecTable, Spec.OpsShiftMul.specs]) Spec.OpsShiftMul.bvBlastRotlSpec_xfree
  have hRotr := hasCore (nm := "bv_blast_rotr")
    (by simp [bbCoreSpecTable, Spec.OpsShiftMul.specs]) Spec.OpsShiftMul.bvBlastRotrSpec_xfree
  have hAshrc := hasCore (nm := "bv_blast_ashrc")
    (by simp [bbCoreSpecTable, Spec.OpsShiftMul.specs]) Spec.OpsShiftMul.bvBlastAshrcSpec_xfree
  have hRev := hasCore (nm := "bv_blast_reverse")
    (by simp [bbCoreSpecTable, Spec.OpsShiftMul.specs]) Spec.OpsShiftMul.bvBlastReverseSpec_xfree
  have hShl := hasCore (nm := "bv_blast_shl")
    (by simp [bbCoreSpecTable, Spec.OpsShiftMul.specs]) Spec.OpsShiftMul.bvBlastShlSpec_xfree
  have hUshr := hasCore (nm := "bv_blast_ushr")
    (by simp [bbCoreSpecTable, Spec.OpsShiftMul.specs]) Spec.OpsShiftMul.bvBlastUshrSpec_xfree
  have hAshr := hasCore (nm := "bv_blast_ashr")
    (by simp [bbCoreSpecTable, Spec.OpsShiftMul.specs]) Spec.OpsShiftMul.bvBlastAshrSpec_xfree
  have hMul := hasCore (nm := "bv_blast_mul")
    (by simp [bbCoreSpecTable, Spec.OpsShiftMul.specs]) Spec.OpsShiftMul.bvBlastMulSpec_xfree
  have hClz := hasCore (nm := "bv_blast_clz")
    (by simp [bbCoreSpecTable, Spec.OpsShiftMul.specs]) Spec.OpsShiftMul.bvBlastClzSpec_xfree
  have hUdiv := hasCore (nm := "bv_blast_udiv")
    (by simp [bbCoreSpecTable, Spec.OpsDivCpop.specs]) Spec.OpsDivCpop.bvBlastUdivSpec_xfree
  have hUmod := hasCore (nm := "bv_blast_umod")
    (by simp [bbCoreSpecTable, Spec.OpsDivCpop.specs]) Spec.OpsDivCpop.bvBlastUmodSpec_xfree
  have hCpop := hasCore (nm := "bv_blast_cpop")
    (by simp [bbCoreSpecTable, Spec.OpsDivCpop.specs]) Spec.OpsDivCpop.bvBlastCpopSpec_xfree
  have hCore := Env.Sat.has hOwn
    (e := ⟨"bv_eval_ops_core", [i64, i32], [.bool], bvEvalOpsCoreAtSpec, true⟩)
    (by simp [bbDriverAtSpecs]) (by xfree)
  have hShiftMul := Env.Sat.has hOwn
    (e := ⟨"bv_eval_ops_shift_mul", [i64, i32], [.bool], bvEvalOpsShiftMulAtSpec, true⟩)
    (by simp [bbDriverAtSpecs]) (by xfree)
  have hDivCpop := Env.Sat.has hOwn
    (e := ⟨"bv_eval_ops_div_cpop", [i64, i32], [.bool], bvEvalOpsDivCpopAtSpec, true⟩)
    (by simp [bbDriverAtSpecs]) (by xfree)
  have hNode := Env.Sat.has hOwn
    (e := ⟨"bv_eval_node", [i64, i32], [.bool], bvEvalNodeAtSpec, true⟩)
    (by simp [bbDriverAtSpecs]) bvEvalNodeAtSpec_xfree
  simp only [Src.Driver.fns, Src.Driver.driver_fns, bbDriverAtSpecs, List.take]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, Proofs.Driver.bv_eval_ops_core_at_wp Γ hRead hLitsAlloc hExtract hAnd
      hOr hXor hAdd hNot hAppend hEq hUlt hGetLsbD⟩,
    ⟨⟨rfl, rfl, rfl⟩, Proofs.Driver.bv_eval_ops_shift_mul_at_wp Γ hRead hRotl hRotr hAshrc hRev
      hClz hRep hShl hUshr hAshr hMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, Proofs.Driver.bv_eval_ops_div_cpop_at_wp Γ hRead hUdiv hUmod hCpop⟩,
    ⟨⟨rfl, rfl, rfl⟩, Proofs.Driver.bv_eval_node_at_wp Γ hRead hMkAnd hAigNot hAigOr hAigXor
      hAigBeq hAigIte hCore hShiftMul hDivCpop⟩,
    ⟨⟨rfl, rfl, rfl⟩, Proofs.Driver.bv_eval_program_at_wp Γ hNode⟩,
    ⟨⟨rfl, rfl, rfl⟩, Proofs.Driver.bv_init_workspace_wp Γ hRead hCount hAigInit⟩,
    trivial⟩

private theorem bbCoreFns_decomp :
    bbCoreModule.fns = Validate.fns ++ Aig.fns ++ Tseitin.fns ++ OpsCore.fns ++
      OpsShiftMul.fns ++ OpsDivCpop.fns ++ Driver.fns.take 6 := by
  change bitblastFns.dropLast = _
  unfold bitblastFns
  rw [List.dropLast_append_of_ne_nil (by simp [Driver.fns, Driver.driver_fns])]
  have ht : Driver.fns.dropLast = Driver.fns.take 6 := by
    rw [List.dropLast_eq_take]; rfl
  rw [ht]

private theorem bbCoreModule_tableImpl :
    TableImpl bbCoreAtEnv bbCoreModule.fns bbCoreSpecTable := by
  have h012345 := Env.Sat.left bbCoreAtEnv_sat_self
  have h01234 := Env.Sat.left h012345
  have h0123 := Env.Sat.left h01234
  have h012 := Env.Sat.left h0123
  have h01 := Env.Sat.left h012
  have hV := Proofs.Validate.cert bbCoreAtEnv (Env.Sat.nil bbCoreAtEnv) (Env.Sat.left h01)
  have hA := Proofs.Aig.cert bbCoreAtEnv (Env.Sat.nil bbCoreAtEnv) (Env.Sat.right h01)
  have hT := tseitinAt_cert bbCoreAtEnv (Env.Sat.nil bbCoreAtEnv) (Env.Sat.right h012)
  have hC := Proofs.OpsCore.cert bbCoreAtEnv bbCoreAtEnv_sat_opsCoreDeps (Env.Sat.right h0123)
  have hS := Proofs.OpsShiftMul.cert bbCoreAtEnv bbCoreAtEnv_sat_opsShiftMulDeps
    (Env.Sat.right h01234)
  have hD := Proofs.OpsDivCpop.cert bbCoreAtEnv bbCoreAtEnv_sat_opsDivCpopDeps
    (Env.Sat.right h012345)
  have hR := driverAt_cert bbCoreAtEnv bbCoreAtEnv_sat_self (Env.Sat.right bbCoreAtEnv_sat_self)
  have hT_sigs : bbTseitinAtSpecs.map SpecEntry.sig = Src.Tseitin.fns.map Fn.sig := rfl
  have hR_sigs : bbDriverAtSpecs.map SpecEntry.sig = (Src.Driver.fns.take 6).map Fn.sig := rfl
  have hVA := TableImpl.append_sigs hV Proofs.Validate.specs_sigs hA
  have hVAT := TableImpl.append_sigs hVA
    (by simp [List.map_append, Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs]) hT
  have hVATC := TableImpl.append_sigs hVAT
    (by simp [List.map_append, Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs, hT_sigs]) hC
  have hVATCS := TableImpl.append_sigs hVATC
    (by simp [List.map_append, Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs,
      hT_sigs, Proofs.OpsCore.specs_sigs]) hS
  have hVATCSD := TableImpl.append_sigs hVATCS
    (by simp [List.map_append, Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs,
      hT_sigs, Proofs.OpsCore.specs_sigs, Proofs.OpsShiftMul.specs_sigs]) hD
  have hAll := TableImpl.append_sigs hVATCSD
    (by simp [List.map_append, Proofs.Validate.specs_sigs, Proofs.Aig.specs_sigs,
      hT_sigs, Proofs.OpsCore.specs_sigs, Proofs.OpsShiftMul.specs_sigs,
      Proofs.OpsDivCpop.specs_sigs]) hR
  rw [bbCoreFns_decomp]
  simpa only [bbCoreSpecTable, List.append_assoc] using hAll

/-- Closed `ModuleOk` for `bbCoreModule` against the header-move-polymorphic `bbCoreAtEnv`. -/
theorem bbCoreAt_moduleOk : ModuleOk bbCoreAtEnv bbCoreModule :=
  Module.moduleOk_of_checkAcyclic bbCoreModule_checkAcyclic bbCoreModule_wf
    (Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic bbCoreModule_checkAcyclic)
      bbCoreModule_tableImpl)

/-- Any `res ≠ .outOfFuel, .ub` execution in `M₁` replays identically in any supermodule `M₂`. -/
theorem interpFlat_subset {M₁ M₂ : Module}
    (hsub : ∀ f as bs (body : Func as bs), lookupFn M₁ f as bs = some body →
      lookupFn M₂ f as bs = some body) :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (tf : TFlat rs) (m : Mem 64) (res : InterpResult rs),
      interpFlat M₁ fuel ls vs tf m = res →
      res ≠ .outOfFuel → res ≠ .ub →
      interpFlat M₂ fuel ls vs tf m = res
  | 0, _, _, _, _, _, _, hrun, hne, _ => by subst hrun; exact False.elim (hne rfl)
  | fuel + 1, _, ls, vs, tf, m, res, hrun, hne, hub => by
    cases tf with
    | let_ op k =>
      simp only [interpFlat] at hrun ⊢
      cases hop : evalOp vs op with
      | none => simp only [hop] at hrun; subst hrun; exact False.elim (hub rfl)
      | some r =>
        simp only [hop] at hrun ⊢
        exact interpFlat_subset hsub fuel ls _ _ m res hrun hne hub
    | load t a k =>
      simp only [interpFlat] at hrun ⊢
      cases ha : evalArg vs a with
      | none => simp only [ha] at hrun; subst hrun; exact False.elim (hub rfl)
      | some av =>
        simp only [ha] at hrun ⊢
        cases hl : loadVal m t av with
        | none => simp only [hl] at hrun; subst hrun; exact False.elim (hub rfl)
        | some v =>
          simp only [hl] at hrun ⊢
          exact interpFlat_subset hsub fuel ls _ _ m res hrun hne hub
    | store v a k =>
      simp only [interpFlat] at hrun ⊢
      cases hv : evalArg vs v with
      | none => simp only [hv] at hrun; subst hrun; exact False.elim (hub rfl)
      | some vv =>
        simp only [hv] at hrun
        cases ha : evalArg vs a with
        | none => simp only [ha] at hrun; subst hrun; exact False.elim (hub rfl)
        | some av =>
          simp only [ha] at hrun; dsimp only at ⊢
          cases hl : m.loadInt av _ with
          | none => simp only [hl] at hrun; subst hrun; exact False.elim (hub rfl)
          | some _ =>
            simp only [hl] at hrun; dsimp only at ⊢
            exact interpFlat_subset hsub fuel ls vs k _ res hrun hne hub
    | call f bs args k =>
      simp only [interpFlat] at hrun ⊢
      cases ha : evalArgs vs args with
      | none => simp only [ha] at hrun; subst hrun; exact False.elim (hub rfl)
      | some vargs =>
        simp only [ha] at hrun; dsimp only at ⊢
        cases hl : lookupFn M₁ f _ bs with
        | none => rw [hl] at hrun; subst hrun; exact False.elim (hub rfl)
        | some calleeBody =>
          rw [hl] at hrun
          rw [hsub f _ bs calleeBody hl]; dsimp only at hrun ⊢
          cases hc : interpFlat M₁ fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
          | outOfFuel => simp only [hc] at hrun; subst hrun; exact False.elim (hne rfl)
          | ub => simp only [hc] at hrun; subst hrun; exact False.elim (hub rfl)
          | exit sym eargs m' =>
            simp only [hc] at hrun
            have hc2 := interpFlat_subset hsub fuel [] (pushTup vargs []) (reifyFunc calleeBody)
              m (.exit sym eargs m') hc (by intro h; cases h) (by intro h; cases h)
            simp only [hc2]; exact hrun
          | ok rets m' =>
            simp only [hc] at hrun
            have hc2 := interpFlat_subset hsub fuel [] (pushTup vargs []) (reifyFunc calleeBody)
              m (.ok rets m') hc (by intro h; cases h) (by intro h; cases h)
            simp only [hc2]
            exact interpFlat_subset hsub fuel ls _ _ m' res hrun hne hub
    | jnz c t e =>
      simp only [interpFlat] at hrun ⊢
      cases hc : evalArg vs c with
      | none => simp only [hc] at hrun; subst hrun; exact False.elim (hub rfl)
      | some b =>
        simp only [hc] at hrun ⊢
        cases b <;> exact interpFlat_subset hsub fuel ls vs _ m res hrun hne hub
    | jump j args =>
      simp only [interpFlat] at hrun ⊢
      cases ha : evalArgs vs args with
      | none => simp only [ha] at hrun; subst hrun; exact False.elim (hub rfl)
      | some vargs =>
        simp only [ha] at hrun ⊢
        cases hl : lookupLabel ls j with
        | none => simp only [hl] at hrun; subst hrun; exact False.elim (hub rfl)
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          simp only [hl] at hrun ⊢
          cases hdec : listTyDecEq ts' _ with
          | isFalse _ => simp only [hdec] at hrun; subst hrun; exact False.elim (hub rfl)
          | isTrue _ =>
            simp only [hdec] at hrun ⊢
            exact interpFlat_subset hsub fuel _ _ b m res hrun hne hub
    | ret vs' => exact hrun
    | exit f args => exact hrun
    | hlt => exact hrun
    | group bodies k =>
      simp only [interpFlat] at hrun ⊢
      exact interpFlat_subset hsub fuel _ vs k m res hrun hne hub

theorem interpFn_bbCore_to_mod {M : Module} (hnd : M.namesNodup)
    (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns)
    {fuel : Nat} {fn : Fn} {args : Tup Val fn.as} {m : Mem 64} {r : Tup Val fn.rs} {m' : Mem 64}
    (h : interpFn bbCoreModule fuel fn args m = .ok r m') :
    interpFn M fuel fn args m = .ok r m' :=
  interpFlat_subset (fun _ _ _ _ hl => by
    obtain ⟨g, hg, rfl, rfl, rfl, rfl⟩ := lookupFn_some hl
    exact lookupFn_of_mem hnd (hCore g hg))
    fuel [] (pushTup args []) (reifyFunc fn.body) m (.ok r m') h
    (by intro h'; cases h') (by intro h'; cases h')

/-- Any terminating `.ok` execution of `interpFlat` frames an arbitrary disjoint heap `F`. -/
theorem interpFlat_frame {M : Module} :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (tf : TFlat rs) {m_sub m : Mem 64} {F : Mem 64 → Prop} {r : Tup Val rs} {m_sub' : Mem 64},
      (Eq m_sub ⋆ F) m →
      interpFlat M fuel ls vs tf m_sub = .ok r m_sub' →
      ∃ m', interpFlat M fuel ls vs tf m = .ok r m' ∧ (Eq m_sub' ⋆ F) m'
  | 0, _, _, _, _, _, _, _, _, _, _, hrun => by cases hrun
  | fuel + 1, _, ls, vs, tf, m_sub, m, F, r, m_sub', hF, hrun => by
    cases tf with
    | let_ op k =>
      simp only [interpFlat] at hrun ⊢
      cases hop : evalOp vs op with
      | none => simp only [hop] at hrun; cases hrun
      | some v => simp only [hop] at hrun ⊢; exact interpFlat_frame fuel ls _ k hF hrun
    | load t a k =>
      simp only [interpFlat] at hrun ⊢
      cases ha : evalArg vs a with
      | none => simp only [ha] at hrun; cases hrun
      | some av =>
        simp only [ha] at hrun ⊢
        cases hl : loadVal m_sub t av with
        | none => simp only [hl] at hrun; cases hrun
        | some v =>
          simp only [hl, loadVal_frame hF hl] at hrun ⊢
          exact interpFlat_frame fuel ls _ k hF hrun
    | store v a k =>
      simp only [interpFlat] at hrun ⊢
      cases hv : evalArg vs v with
      | none => simp only [hv] at hrun; cases hrun
      | some vv =>
        simp only [hv] at hrun
        cases ha : evalArg vs a with
        | none => simp only [ha] at hrun; cases hrun
        | some av =>
          simp only [ha] at hrun; dsimp only at ⊢
          cases hl : m_sub.loadInt av _ with
          | none => rw [hl] at hrun; cases hrun
          | some i =>
            rw [hl] at hrun
            obtain ⟨j, hj⟩ := storeOk_frame hF ⟨i, hl⟩
            simp only [hj]
            exact interpFlat_frame fuel ls vs k (storeMem_frame hF ⟨i, hl⟩ vv) hrun
    | call f bs args k =>
      simp only [interpFlat] at hrun ⊢
      cases ha : evalArgs vs args with
      | none => simp only [ha] at hrun; cases hrun
      | some vargs =>
        simp only [ha] at hrun ⊢
        cases hl : lookupFn M f _ bs with
        | none => simp only [hl] at hrun; cases hrun
        | some calleeBody =>
          simp only [hl] at hrun ⊢
          cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m_sub with
          | outOfFuel => simp only [hc] at hrun; cases hrun
          | ub => simp only [hc] at hrun; cases hrun
          | exit _ _ _ => simp only [hc] at hrun; cases hrun
          | ok rets m_sub'' =>
            simp only [hc] at hrun
            obtain ⟨m'', hc2, hF''⟩ :=
              interpFlat_frame fuel [] (pushTup vargs []) (reifyFunc calleeBody) hF hc
            simp only [hc2]
            exact interpFlat_frame fuel ls _ _ hF'' hrun
    | jnz c t e =>
      simp only [interpFlat] at hrun ⊢
      cases hc : evalArg vs c with
      | none => simp only [hc] at hrun; cases hrun
      | some b =>
        simp only [hc] at hrun ⊢
        cases b <;> exact interpFlat_frame fuel ls vs _ hF hrun
    | jump j args =>
      simp only [interpFlat] at hrun ⊢
      cases ha : evalArgs vs args with
      | none => simp only [ha] at hrun; cases hrun
      | some vargs =>
        simp only [ha] at hrun ⊢
        cases hl : lookupLabel ls j with
        | none => simp only [hl] at hrun; cases hrun
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          simp only [hl] at hrun ⊢
          cases hdec : listTyDecEq ts' _ with
          | isFalse _ => simp only [hdec] at hrun; cases hrun
          | isTrue _ =>
            simp only [hdec] at hrun ⊢
            exact interpFlat_frame fuel _ _ b hF hrun
    | ret vs' =>
      simp only [interpFlat] at hrun ⊢
      cases ha : evalArgs vs vs' with
      | none => simp only [ha] at hrun; cases hrun
      | some rets =>
        simp only [ha] at hrun ⊢; cases hrun
        exact ⟨m, rfl, hF⟩
    | exit f args =>
      simp only [interpFlat] at hrun
      cases ha : evalArgs vs args <;> simp [ha] at hrun
    | hlt => cases hrun
    | group bodies k =>
      simp only [interpFlat] at hrun ⊢
      exact interpFlat_frame fuel _ vs k hF hrun

theorem interpModule_frame {M : Module} {fuel : Nat} {entry : Sym} {as rs : List Ty}
    {args : Tup Val as} {m_sub m : Mem 64} {F : Mem 64 → Prop} {r : Tup Val rs} {m_sub' : Mem 64}
    (hF : (Eq m_sub ⋆ F) m)
    (hrun : interpModule M fuel entry as rs args m_sub = .ok r m_sub') :
    ∃ m', interpModule M fuel entry as rs args m = .ok r m' ∧ (Eq m_sub' ⋆ F) m' := by
  dsimp only [interpModule] at hrun ⊢
  cases hl : lookupFn M entry as rs with
  | none => rw [hl] at hrun; cases hrun
  | some fnBody =>
    rw [hl] at hrun
    exact interpFlat_frame fuel [] (pushTup args []) (reifyFunc fnBody) hF hrun

theorem env_ofModule_runEnv_frame {Γ : Env} {M : Module} (hnd : M.namesNodup)
    {fn : Fn} (hfn : fn ∈ M.fns) {xs : Tup Val fn.as} {m_sub m : Mem 64} {F : Mem 64 → Prop}
    {r : Tup Val fn.rs} {m_sub' : Mem 64} {fuel : Nat}
    (hF : (Eq m_sub ⋆ F) m) (hrun : interpFn M fuel fn xs m_sub = .ok r m_sub')
    {Q : Post fn.rs} {X : XPost}
    (hQ : ∀ m', (Eq m_sub' ⋆ F) m' → Q r m') :
    Env.ofModule M (Γ.orRun M) fn.name fn.as fn.rs xs m Q X := by
  obtain ⟨m', hrun', hF'⟩ :=
    interpFlat_frame fuel [] (pushTup xs []) (reifyFunc fn.body) hF hrun
  refine ⟨List.mem_append_left _ (List.mem_map_of_mem hfn),
    Or.inr ⟨fn.body, fuel, .ok r m', lookupFn_of_mem hnd hfn, hrun', (by intro h; cases h),
      hQ m' hF'⟩⟩

theorem env_ofModule_bbCore_wp {Γ : Env} {M : Module} (hnd : M.namesNodup)
    (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns)
    {fn : Fn} (hfn_core : fn ∈ bbCoreModule.fns) {xs : Tup Val fn.as}
    {m_sub m : Mem 64} {F : Mem 64 → Prop}
    {Q_sub : Post fn.rs} {Q : Post fn.rs} {X : XPost}
    (hF : (Eq m_sub ⋆ F) m)
    (hspec : bbCoreAtEnv fn.name fn.as fn.rs xs m_sub Q_sub (fun _ _ _ _ => False))
    (hQ : ∀ r m_sub' m', Q_sub r m_sub' → (Eq m_sub' ⋆ F) m' → Q r m') :
    Env.ofModule M (Γ.orRun M) fn.name fn.as fn.rs xs m Q X := by
  have hwp : Func.wp (Env.ofModule bbCoreModule bbCoreAtEnv) fn.body xs m_sub Q_sub
      (fun _ _ _ _ => False) :=
    bbCoreAt_moduleOk.ofModule.wp_mem hfn_core
      ⟨List.mem_append_left _ (List.mem_map_of_mem hfn_core), hspec⟩
  obtain ⟨fuel, res, hrun, hne, hok⟩ := wp_terminates bbCoreAt_moduleOk rfl hfn_core hwp
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok r m_sub' =>
    have hrunM := interpFn_bbCore_to_mod hnd hCore hrun
    exact env_ofModule_runEnv_frame hnd (hCore fn hfn_core) hF hrunM
      (fun m' hm' => hQ r m_sub' m' hok hm')

end

end LeanQbe.T.Examples.Bitblast.DetReloc
