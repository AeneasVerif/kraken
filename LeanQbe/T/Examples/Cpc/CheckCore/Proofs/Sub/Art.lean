/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art4
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagBridges
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges1
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Shared `StepOp.subArt` (`0x0088`) Top-Level WP Proofs & Segment Certificate (`Proofs.Sub.Art`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` overrides) the top-level `SubArt` lowering verifier and bitblast+LRAT
dispatcher over unified `CpcState` (`PROB ‖ CERT.NODEX`) and `O(1)` `step_ptr`:
- `cpc_bv_lower_verify_wp` (`29`)
- `cpc_check_sub_art_wp` (`30`)
- `cpcSubArt_tableImpl : TableImpl Γ cpc_sub_art_fns subArtSpecs` (`30` functions)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.Sat Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

local macro "c0s" : tactic => `(tactic| (try c0_hstraight))
local macro "c0fg" : tactic => `(tactic| c0_hfast_nogrp_nobound)
local macro "c0call " h:ident : tactic =>
  `(tactic| ((try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $h))
local macro "jzr " e:term:max "," h:ident : tactic =>
  `(tactic| ((try c0_hstraight); refine wp_jnz_split' (fun _ => by c0fg; exact $e) fun $h => ?_))

/-! ## 1. Pure & Workspace Separation Helpers (`<= std3`) -/

private theorem bvp_gate_and_children_bool {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {cur lhs rhs : Nat}
    (hL : cur < u32At progBytes 3) (hO : bvpNodeField progBytes cur 0 = opGateAnd)
    (hW : bvpNodeField progBytes cur 1 = 1)
    (hA : bvpNodeField progBytes cur 2 = lhs) (hB : bvpNodeField progBytes cur 3 = rhs) :
    (∃ el, nodes.get? lhs = some (.bool el)) ∧
    (∃ er, nodes.get? rhs = some (.bool er)) ∧
    (∀ assign, BvpEvalBool nodes assign rhs True → BvpEvalBool nodes assign lhs True →
      BvpEvalBool nodes assign cur True) := by
  obtain ⟨nd, _, hdec, _, _⟩ := hp.nodes_step cur hL
  change decodeNode vars cwords nodes (bvpNodeField progBytes cur 0) (bvpNodeField progBytes cur 1)
    (bvpNodeField progBytes cur 2) (bvpNodeField progBytes cur 3) (bvpNodeField progBytes cur 4) =
    some nd at hdec
  rw [hO, hW, hA, hB] at hdec; unfold decodeNode mkGateNode at hdec
  simp only [opGateAnd, Nat.blt, Nat.beq] at hdec
  cases hl : nodes.get? lhs with
  | none => simp [hl] at hdec
  | some nl =>
    cases nl with
    | bv _ _ => simp [hl] at hdec
    | bool el =>
      cases hr : nodes.get? rhs with
      | none => simp [hl, hr] at hdec
      | some nr =>
        cases nr with
        | bv _ _ => simp [hl, hr] at hdec
        | bool er =>
          refine ⟨⟨el, rfl⟩, ⟨er, rfl⟩, fun assign hR hL' => ?_⟩
          exact bvpEvalBool_iff_congr ((bvpEvalBool_gate hp hL hO hW hA hB hL' hR).1 rfl)
            ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩

private theorem step_subArtArgs_eq {s : StepRec} {po pl : UInt32}
    (hf : s.header.flags = 0) (hna : s.args.size = 2)
    (h0 : s.args[0]'(by omega) = po) (h1 : s.args[1]'(by omega) = pl) :
    s.subArtArgs? = some ⟨po.toNat, pl.toNat⟩ := by
  unfold StepRec.subArtArgs?
  simp [hna, hf, h0, h1]

private theorem cert_slice_mem {certPtr ptr : BitVec 64} {cert : List UInt8}
    {off len : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hptr : ptr = certPtr + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ cert.length) (hfit : cert.length ≤ 2 ^ 64)
    (hm : (bytes certPtr cert ⋆ R) m) :
    sliceBytes cert off len = (cert.drop off).take len ∧
    (sliceBytes cert off len).length = len ∧
    ∃ F : Mem 64 → Prop,
      (bytes ptr (sliceBytes cert off len) ⋆ F) m ∧
      (∀ m', (bytes ptr (sliceBytes cert off len) ⋆ F) m' → (bytes certPtr cert ⋆ R) m') := by
  have hsp := bytes_slice certPtr cert off len hbnd hfit
  have hlen : (sliceBytes cert off len).length = len := by
    unfold sliceBytes; simp [List.length_take, List.length_drop]; omega
  refine ⟨rfl, hlen, bytes certPtr (cert.take off) ⋆
    bytes (certPtr + BitVec.ofNat 64 (off + len)) (cert.drop (off + len)) ⋆ R, ?_, fun m' hm' => ?_⟩
  · have h1 := hm; rw [hsp, ← hptr] at h1; unfold sliceBytes; framecalc using h1
  · have h1 : ((bytes (certPtr + BitVec.ofNat 64 off) ((cert.drop off).take len) ⋆
        (bytes certPtr (cert.take off) ⋆
         bytes (certPtr + BitVec.ofNat 64 (off + len)) (cert.drop (off + len)))) ⋆ R) m' := by
      rw [← hptr]; unfold sliceBytes at hm'; framecalc using hm'
    rwa [← hsp] at h1

private theorem subArt_hdr_so_focus {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {workBase : BitVec 64} {ab so : List (BitVec 32)} {aw : List (BitVec 64)}
    {ht lp : List (BitVec 32)} {P R : Mem 64 → Prop} {m : Mem 64}
    (hwb : cfg.work_base = workBase)
    (hso : hdr.slice_off_ptr = cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes))
    (hm : (P ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (bvHdrMem workBase hdr ⋆ array (t := i32) hdr.slice_off_ptr so ⋆ F) m ∧
      ∀ hdr1 m', (bvHdrMem workBase hdr1 ⋆ array (t := i32) hdr.slice_off_ptr so ⋆ F) m' →
        (P ⋆ bvBlastMem cfg hdr1 ab so aw ht lp ⋆ R) m' := by
  refine ⟨P ⋆ array (t := i32) (cfg.work_base + 128) ab ⋆
    region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
      (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
    region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
      (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
    array64 cfg.aig_ptr aw ⋆ array (t := i32) cfg.ht_ptr ht ⋆
    array (t := i32) cfg.lits_ptr lp ⋆
    region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
      (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆ R, ?_, fun _ _ hm' => ?_⟩
  · rw [hso, ← hwb]; unfold bvBlastMem at hm; exact sep_ac hm
  · rw [hso, ← hwb] at hm'; unfold bvBlastMem; exact sep_ac hm'

private theorem subArt_blast_to_region {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {workBase : BitVec 64} {avail : Nat} {P R : Mem 64 → Prop} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr ab so aw ht lp)
    (hwb : cfg.work_base = workBase) (hav : cfg.avail = avail)
    (hm : (P ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆ R) m) :
    (P ⋆ region workBase avail ⋆ R) m := by
  subst hwb hav
  have h1 : (bvBlastMem cfg hdr ab so aw ht lp ⋆ (P ⋆ R)) m := sep_ac hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h1
  exact sep_ac (sep_iff.mpr ⟨m1, m2, hu, hd, bvBlastMem_to_region hok hm1, hm2⟩)

private theorem subArt_blast_to_coi {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {marksPtr : BitVec 64} {ab so : List (BitVec 32)} {aw : List (BitVec 64)}
    {ht lp : List (BitVec 32)} {P R : Mem 64 → Prop} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr ab so aw ht lp)
    (_hap : hdr.aig_ptr = cfg.aig_ptr) (_hmp : hdr.marks_ptr = marksPtr)
    (_hmp_eq : marksPtr = cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr.aig_len.toNat))
    (hlen : hdr.aig_len.toNat ≤ cfg.aig_cap)
    (hm_fit : 128 + cfg.atom_bytes + cfg.slice_bytes +
      8 * hdr.aig_len.toNat + hdr.aig_len.toNat ≤ cfg.avail)
    (hm : (P ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆ R) m) :
    ∃ marks0 : List UInt8, marks0.length = hdr.aig_len.toNat ∧
      (bvHdrMem cfg.work_base hdr ⋆
        array64 hdr.aig_ptr (aw.take hdr.aig_len.toNat) ⋆
        bytes hdr.marks_ptr marks0 ⋆
        region (cfg.work_base + 128) (cfg.aig_ptr.toNat - (cfg.work_base.toNat + 128)) ⋆
        region (marksPtr + BitVec.ofNat 64 hdr.aig_len.toNat)
          (cfg.work_base.toNat + cfg.avail - (marksPtr.toNat + hdr.aig_len.toNat)) ⋆
        (P ⋆ R)) m := by
  have h1 : (bvBlastMem cfg hdr ab so aw ht lp ⋆ (P ⋆ R)) m := sep_ac hm
  obtain ⟨m1, m2, hu, hdisj, hm1, hm2⟩ := sep_iff.mp h1
  obtain ⟨marks0, hmlen, hcoi⟩ := bvBlastMem_to_coiMem hok hlen hm_fit hm1
  have h2 : (bvCoiMem cfg.work_base cfg.aig_ptr
      (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr.aig_len.toNat))
      cfg.avail hdr (aw.take hdr.aig_len.toNat) marks0 ⋆ (P ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdisj, hcoi, hm2⟩
  exact ⟨marks0, hmlen, by framecalc using h2⟩

private theorem subArt_coi_pack {wb' wb ap mp : BitVec 64} {av len : Nat} {hdr : BVHdrState}
    {au : List (BitVec 64)} {ms : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (_hwb : wb' = wb) (_hap : hdr.aig_ptr = ap) (_hmp : hdr.marks_ptr = mp)
    (_hmlen : ms.length = len)
    (hm : (bvHdrMem wb' hdr ⋆ array64 hdr.aig_ptr au ⋆ bytes hdr.marks_ptr ms ⋆
      (region (wb + 128) (ap.toNat - (wb.toNat + 128)) ⋆
        region (mp + BitVec.ofNat 64 len) (wb.toNat + av - (mp.toNat + len)) ⋆ R')) m) :
    (bvCoiMem wb ap mp av hdr au ms ⋆ R') m := by
  framecalc using hm

section SubArtHdrRegion
attribute [local framecalc →] bvHdrMem_to_region

private theorem subArt_lrat_pre_fc {wb ds : BitVec 64} {hdr : BVHdrState}
    {dbs : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (_h128 : wb.toNat + 128 ≤ ds.toNat) (_hk : (ds - wb).toNat = ds.toNat - wb.toNat)
    (hm : (bvHdrMem wb hdr ⋆ region (wb + 128) (ds.toNat - (wb.toNat + 128)) ⋆
      bytes ds dbs ⋆ R') m) :
    (bytes ds dbs ⋆ region wb (ds - wb).toNat ⋆ R') m := by
  framecalc using hm

private theorem subArt_dimacs_fail_fc {scrPtr wb : BitVec 64} {hdr : BVHdrState}
    {workCap avail padNat : Nat} {R' : Mem 64 → Prop} {m : Mem 64}
    (_hwb : wb = scrPtr + BitVec.ofNat 64 padNat)
    (_h128 : 128 ≤ avail) (_hfit : wb.toNat + avail < 2 ^ 64)
    (_hscrFit : scrPtr.toNat + workCap < 2 ^ 64)
    (_hpad : padNat ≤ workCap) (_hav : avail = workCap - padNat)
    (hm : (bvHdrMem wb hdr ⋆ region (wb + 128) (avail - 128) ⋆
      (region scrPtr padNat ⋆ R')) m) :
    (region scrPtr workCap ⋆ R') m := by
  framecalc using hm

end SubArtHdrRegion

private theorem subArt_lrat_post_fc {wb ds scrPtr : BitVec 64} {workCap avail padNat : Nat}
    {dbs : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (_hwb : wb = scrPtr + BitVec.ofNat 64 padNat)
    (_hdend : ds.toNat + dbs.length = wb.toNat + avail)
    (_hk : (ds - wb).toNat = ds.toNat - wb.toNat)
    (_hds_ge : wb.toNat ≤ ds.toNat) (_hwc_fit : wb.toNat + avail < 2 ^ 64)
    (_hscrFit : scrPtr.toNat + workCap < 2 ^ 64)
    (_hpad : padNat ≤ workCap) (_hav : avail = workCap - padNat)
    (hm : (bytes ds dbs ⋆ region wb (ds - wb).toNat ⋆ (region scrPtr padNat ⋆ R')) m) :
    (region scrPtr workCap ⋆ R') m := by
  framecalc using hm

private theorem subArt_region_merge {scrPtr wb : BitVec 64} {workCap avail padNat : Nat}
    {R' : Mem 64 → Prop} {m : Mem 64}
    (_hwb : wb = scrPtr + BitVec.ofNat 64 padNat)
    (_hfit : wb.toNat + avail < 2 ^ 64)
    (_hscrFit : scrPtr.toNat + workCap < 2 ^ 64)
    (_hpad : padNat ≤ workCap) (_hav : avail = workCap - padNat)
    (hm : (region wb avail ⋆ (region scrPtr padNat ⋆ R')) m) :
    (region scrPtr workCap ⋆ R') m := by
  framecalc using hm

private theorem subArt_pad_bv (scrPtr : BitVec 64) :
    (((8 : BitVec 64) - (scrPtr &&& (7 : BitVec 64))) &&& (7 : BitVec 64)) =
      BitVec.ofNat 64 ((8 - scrPtr.toNat % 8) % 8) := by
  have hm : (scrPtr &&& (7 : BitVec 64)).toNat = scrPtr.toNat % 8 := by
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 7 from rfl]
    simpa using Nat.and_two_pow_sub_one_eq_mod scrPtr.toNat 3
  have hle : scrPtr &&& (7 : BitVec 64) ≤ (8 : BitVec 64) := by
    apply BitVec.le_def.mpr; rw [hm, show (8 : BitVec 64).toNat = 8 from rfl]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub_of_le hle, hm,
    show (7 : BitVec 64).toNat = 7 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  simpa using Nat.and_two_pow_sub_one_eq_mod (8 - scrPtr.toNat % 8) 3

private theorem subArt_aigWordsMatch_take {g : Aig} {aigWords : List (BitVec 64)} {aigLen : Nat}
    (hw : AigWordsMatch g aigWords) (hlen : aigLen = g.A + 1 + g.nodes.size)
    (hcap : aigLen ≤ aigWords.length) : AigWordsMatch g (aigWords.take aigLen) :=
  { bound := by rw [List.length_take_of_le hcap]; omega
    gate_eq := fun i hi => by rw [List.getElem_take]; exact hw.gate_eq i hi }

private theorem subArt_marksPtr_bounds {cfg : BVWorkspaceCfg} {hdr' : BVHdrState}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {hts' lp' : List (BitVec 32)}
    {g' : Aig} (hok' : BVWorkspaceOk cfg hdr' ab so' aw' hts' lp')
    (haig' : AigInv hdr' g' aw' hts')
    (haig_len_eq : hdr'.aig_len.toNat = g'.A + 1 + g'.nodes.size) :
    hdr'.aig_len.toNat ≤ cfg.aig_cap ∧
    hdr'.aig_len.toNat < bvDimacsBound ∧
    128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap + 4 * cfg.ht_slots +
      cfg.lits_bytes = cfg.avail ∧
    cfg.aig_ptr.toNat = cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes ∧
    cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat < 2 ^ 64 ∧
    (hdr'.aig_ptr + (hdr'.aig_len.setWidth 64 <<< OfNat.ofNat 3) =
      cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat)) ∧
    ((cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat)).toNat =
      cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat) ∧
    (hdr'.work_end.toNat = cfg.work_base.toNat + cfg.avail) := by
  have haig_le_cap : hdr'.aig_len.toNat ≤ cfg.aig_cap := by
    rw [haig_len_eq, ← hok'.aig_len_eq]; exact haig'.aig_len_le_cap
  have haig_bd : hdr'.aig_len.toNat < bvDimacsBound :=
    Nat.lt_of_le_of_lt haig_le_cap (by rw [← hok'.aig_len_eq]; exact haig'.aig_cap_lt)
  have hfit_c : cfg.work_base.toNat + cfg.avail < 2 ^ 64 := hok'.fit
  have htot_c := hok'.total_eq
  have haig_toNat : cfg.aig_ptr.toNat =
      cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes := by
    have _ := cfg.work_base.isLt; have _ := hok'.atom_align; have _ := hok'.slice_align
    have _ := hok'.nv_lt; have _ := hok'.nn_lt
    rw [hok'.aig_ptr_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hmptr_64 : cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat < 2 ^ 64 := by omega
  have hmptr_bv : hdr'.aig_ptr + (hdr'.aig_len.setWidth 64 <<< OfNat.ofNat 3) =
      cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat) := by
    rw [hok'.hdr_aig]; apply BitVec.eq_of_toNat_eq; wnf
    try simp only [show (2 ^ OfNat.ofNat 3 : Nat) = 8 from rfl] at *
    try omega
  have hmptr_toNat : (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat)).toNat =
      cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * hdr'.aig_len.toNat < 2 ^ 64), Nat.mod_eq_of_lt hmptr_64]
  have hwe_toNat : hdr'.work_end.toNat = cfg.work_base.toNat + cfg.avail := by
    rw [hok'.hdr_we, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : cfg.avail < 2 ^ 64), Nat.mod_eq_of_lt hfit_c]
  exact ⟨haig_le_cap, haig_bd, htot_c, haig_toNat, hmptr_64, hmptr_bv, hmptr_toNat, hwe_toNat⟩

/-! ## 2. WP Proof for `cpc_bv_lower_verify` (`29`) -/

public theorem cpc_bv_lower_verify_wp (Γ : Env)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hBvS : Γ.Has "cpc_bvp_check_bv_simple" cpcBvpCheckBvSimpleSpec)
    (hBvE : Γ.Has "cpc_bvp_check_bv_ext" cpcBvpCheckBvExtSpec)
    (hBC : Γ.Has "cpc_bvp_check_bool_core" cpcBvpCheckBoolCoreSpec)
    (hBvP : Γ.Has "cpc_bvp_check_bv_pred" cpcBvpCheckBvPredSpec)
    (hJust : Γ.Has "cpc_bvp_justify_conj" cpcBvpJustifyConjSpec) :
    ∀ xs m Q X, cpcBvLowerVerifySpec xs m Q X →
      Func.wp Γ cpc_bv_lower_verify_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, progPtr, tailPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     progBytes, tailBytes, vars, cwords, nodes, prog, nVmap, nTmap, F,
     hstepPtr, hact, hp, hprog60, hprogFit, ⟨Rp, hmProg⟩,
     htailLen, htail60, htailFit, hnvTail, hntTail, ⟨Rt, hmTail⟩, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let d : DagView := ⟨p, c⟩
  have hactCopy := hact
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨hdag, hnbEq, htotLt, hstIn0, hstCert, hstTotBv, ⟨Rst, hmSt⟩, ⟨Rdag, hmDag⟩, hspAll⟩ :=
    artDag_setup (d := d) hctx hstEq hm
  have hstTotN : ws.state.total_nodes.toNat = d.nNodes := by
    rw [hstTotBv, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans htotLt (by decide))
  obtain ⟨h32, _, hnv32, _, _⟩ := bvp_valid_bounds hp.valid
  obtain ⟨hvLen, htmapLen, hvFit, htmapFit, ⟨Rv, hmVmap⟩, ⟨Rtm, hmTmap⟩⟩ :=
    tail_split_vmap_tmap_art htailLen htail60 htailFit hmTail
  let vmapBs := sliceBytes tailBytes 16 (4 * nVmap)
  let tmapBs := sliceBytes tailBytes (16 + 4 * nVmap) (4 * nTmap)
  unfold Func.wp cpc_bv_lower_verify_body
  c0s; refine wp_st_in0 hmSt rfl hstIn0 ?_
  c0s; refine wp_st_cert hmSt rfl hstCert ?_
  c0s; refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_total_nodes ?_
  c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hprogFit, by simp; omega, hmProg, ?_⟩
  c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hprogFit, by simp; omega, hmProg, ?_⟩
  c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hprogFit, by simp; omega, hmProg, ?_⟩
  c0call hAux32; refine ⟨tailPtr, tailBytes, 0, Rt, by simp, htailFit, by simp; omega, hmTail, ?_⟩
  c0call hAux32; refine ⟨tailPtr, tailBytes, 0, Rt, by simp, htailFit, by simp; omega, hmTail, ?_⟩
  have hnvNat : (auxRd32 progBytes (0 + (8 : Val i64).toNat)).toNat = u32At progBytes 2 :=
    bvp_aux_hdr progBytes 2
  have hnnNat : (auxRd32 progBytes (0 + (12 : Val i64).toNat)).toNat = u32At progBytes 3 :=
    bvp_aux_hdr progBytes 3
  have hrootNat : (auxRd32 progBytes (0 + (20 : Val i64).toNat)).toNat = u32At progBytes 5 :=
    bvp_aux_hdr progBytes 5
  have hnvmEq : auxRd32 tailBytes (0 + (0 : Val i64).toNat) = BitVec.ofNat 64 nVmap :=
    BitVec.eq_of_toNat_eq (by
      change (auxRd32 tailBytes 0).toNat = (BitVec.ofNat 64 nVmap).toNat
      rw [hnvTail, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hntmNat : (auxRd32 tailBytes (0 + (4 : Val i64).toNat)).toNat = nTmap := by
    simpa using hntTail
  rw [hnvmEq]
  jzr hret0, hvmNvB
  have hnVmapEq : nVmap = u32At progBytes 2 := by
    have := congrArg BitVec.toNat (jnz_eq hvmNvB)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hnvNat] at this; exact this
  jzr hret0, hntLeB
  have hntLe : nTmap ≤ d.nNodes := by
    have := jnz_ge_of_ult_f hntLeB
    rwa [bv32_setWidth64_toNat, hstTotN, hntmNat] at this
  have hP : ArtDagProgCtx workPtr progPtr
      ((tailPtr + (16 : Val i64)) + BitVec.ofNat 64 nVmap * (4 : Val i64))
      d progBytes tmapBs vars cwords nodes prog nTmap m :=
    { dag := ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, rom,
        allSorts, allSyms, allNodes, ws, F, hctx, hworkFit, hwlLe, hstEq, hm⟩
      parsed := hp
      progFit := ⟨hprog60, hprogFit⟩
      progMem := ⟨Rp, hmProg⟩
      tmapBound := ⟨hntLe, htmapLen, htmapFit⟩
      tmapMem := ⟨Rtm, hmTmap⟩ }
  -- Loop 1: `while (v < n_vars)` building `ArtDagVmapValid`
  c0s; refine wp_loop_inv (ts := [i64])
    (fun (vBv, ()) ml => ml = m ∧ vBv.toNat ≤ nVmap ∧
      ∀ j < vBv.toNat,
        u32At progBytes (8 + 2 * j) = j ∧
        let vtid := (auxRd32 vmapBs (4 * j)).toNat
        let vw := u32At progBytes (8 + 2 * j + 1)
        vtid < d.nNodes ∧
        (d.nodeSortExt vtid = .bv vw ∨ (d.nodeSortExt vtid = .bool ∧ vw = 1)))
    (fun (vBv, ()) _ => nVmap - vBv.toNat)
    (fun _ hJ0 => by
      c0fg; exact hJ0 (0#64, ()) m ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun _ ⟨vBv, ⟨⟩⟩ ml ⟨hml, hvLe, hvInv⟩ ihV => ?_)
  subst ml; (try dsimp only [Blocks.get_here]); c0s
  refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
  · have hvLt : vBv.toNat < nVmap := by
      have := jnz_lt_of_ult_t hvLtB; rwa [hnvNat, ← hnVmapEq] at this
    have hvLtU : vBv.toNat < u32At progBytes 2 := hnVmapEq ▸ hvLt
    have ⟨_, htot, _, _, _⟩ := bvp_valid_bounds hp.valid
    have hvMul8 : (vBv * (8 : Val i64)).toNat = 8 * vBv.toNat := by
      rw [BitVec.toNat_mul, show (8 : Val i64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hvOff8 : ((32 : Val i64) + vBv * (8 : Val i64)).toNat = 4 * (8 + 2 * vBv.toNat) := by
      rw [BitVec.toNat_add, show (32 : Val i64).toNat = 32 from rfl, hvMul8,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hvOff84 : (((32 : Val i64) + vBv * (8 : Val i64)) + (4 : Val i64)).toNat =
        4 * (8 + 2 * vBv.toNat + 1) := by
      rw [BitVec.toNat_add, hvOff8, show (4 : Val i64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hprogFit,
      by rw [Nat.zero_add, hvOff8]; omega, hmProg, ?_⟩
    c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hprogFit,
      by rw [Nat.zero_add, hvOff84]; omega, hmProg, ?_⟩
    c0s; refine wp_vmap_rd32 hAux32 hvLen hvFit hmVmap rfl rfl hvLt ?_
    let vtid := auxRd32 vmapBs (4 * vBv.toNat)
    let vw := auxRd32 progBytes (0 + (((32 : Val i64) + vBv * (8 : Val i64)) + (4 : Val i64)).toNat)
    have hvwEq : vw.toNat = u32At progBytes (8 + 2 * vBv.toNat + 1) := by
      dsimp only [vw]; rw [Nat.zero_add, hvOff84]; exact bvp_aux_hdr progBytes _
    jzr hret0, hidxEqB
    have hidxEq : u32At progBytes (8 + 2 * vBv.toNat) = vBv.toNat := by
      have := congrArg BitVec.toNat (jnz_eq hidxEqB)
      rwa [Nat.zero_add, hvOff8, bvp_aux_hdr progBytes (8 + 2 * vBv.toNat)] at this
    jzr hret0, hvtidLtB
    have hvtidLt : vtid.toNat < d.nNodes := by
      have := jnz_lt_of_ule_f hvtidLtB; rwa [bv32_setWidth64_toNat, hstTotN] at this
    have hvtidTrunc : (BitVec.setWidth 32 vtid).toNat = vtid.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (auxRd32_lt _ _)]
    c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
      (by dsimp only [Arg.val]; rw [hvtidTrunc]; exact hvtidLt) fun hspV => ?_
    dsimp only [Arg.val] at hspV; rw [hvtidTrunc] at hspV
    have hv1 : (vBv + (1 : Val i64)).toNat = vBv.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : Val i64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    refine art_wp_join_grp_mem (ts := [])
      (fun () => d.nodeSortExt vtid.toNat = .bv (u32At progBytes (8 + 2 * vBv.toNat + 1)) ∨
        (d.nodeSortExt vtid.toNat = .bool ∧ u32At progBytes (8 + 2 * vBv.toNat + 1) = 1))
      (fun ⟨⟩ hsOk => by
        c0fg; refine ihV (vBv + (1 : Val i64), ()) m (by dsimp only; rw [hv1]; omega)
          ⟨rfl, by rw [hv1]; omega, fun j hj => ?_⟩
        by_cases hjlt : j < vBv.toNat
        · exact hvInv j hjlt
        · have hjEq : j = vBv.toNat := by omega
          subst hjEq; exact ⟨hidxEq, hvtidLt, hsOk⟩)
      (fun _ hJsort => ?_)
    c0s; refine wp_jnz_split' (fun hbvTagB => ?_) (fun _ => ?_)
    · have htag3 : (rawNodeSpack in0 cert vtid.toNat >>> (OfNat.ofNat 32 : Nat)) =
          (3 : Val i64) := by
        have h := jnz_eq_t hbvTagB
        change (rawNodeSpack in0 cert (BitVec.setWidth 32 vtid).toNat >>>
          (OfNat.ofNat 32 : Nat)) = (3 : Val i64) at h
        rwa [hvtidTrunc] at h
      obtain ⟨w0, _, _, hsBv, hw0Eq⟩ := spack_bv_tag_inv hspV htag3
      jzr hret0, hvwEqB
      c0fg; refine hJsort () (Or.inl ?_)
      have h1 := congrArg BitVec.toNat (jnz_eq hvwEqB)
      change (rawNodeSpack in0 cert (BitVec.setWidth 32 vtid).toNat &&&
        (0xFFFFFFFF : Val i64)).toNat = vw.toNat at h1
      rw [hvtidTrunc, hw0Eq, hvwEq] at h1; rwa [← h1]
    · jzr hret0, hboolB
      jzr hret0, hvw1B
      c0fg; refine hJsort () (Or.inr ⟨?_, ?_⟩)
      · have h1 := jnz_eq hboolB
        change rawNodeSpack in0 cert (BitVec.setWidth 32 vtid).toNat = 0#64 at h1
        rw [hvtidTrunc] at h1; exact hspV.1.mp h1
      · rw [← hvwEq]; exact congrArg BitVec.toNat (jnz_eq hvw1B)
  have hvEqN : vBv.toNat = nVmap := by
    have := jnz_ge_of_ult_f hvGeB; rw [hnvNat, ← hnVmapEq] at this; omega
  have hVmapValid : ArtDagVmapValid d progBytes vmapBs nVmap :=
    ⟨hnVmapEq, by rw [hvLen]; exact Nat.le_refl _, hvEqN ▸ hvInv⟩
  -- Loop 2: `while (i < n_tmap)` building `ArtDagTmapValid`
  c0s; refine wp_loop_inv (ts := [i64])
    (fun (iBv, ()) ml => ml = m ∧ iBv.toNat ≤ nTmap ∧
      ∀ bval ival holds, ArtDagHom d bval ival holds →
        ArtDagTmapValid d bval holds (mkArtDagAssign d bval holds vmapBs nVmap)
          nodes tmapBs iBv.toNat)
    (fun (iBv, ()) _ => nTmap - iBv.toNat)
    (fun _ hJ0 => by
      c0fg; exact hJ0 (0#64, ()) m ⟨rfl, Nat.zero_le _, fun _ _ _ _ =>
        ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩)
    (fun _ ⟨iBv, ⟨⟩⟩ ml ⟨hml, hiLe, hiInv⟩ ihI => ?_)
  subst ml; (try dsimp only [Blocks.get_here]); c0s
  refine wp_jnz_split' (fun hiLtB => ?_) (fun hiGeB => ?_)
  · have hiLt : iBv.toNat < nTmap := by
      have := jnz_lt_of_ult_t hiLtB; rwa [hntmNat] at this
    have hiD : iBv.toNat < d.nNodes := Nat.lt_of_lt_of_le hiLt hntLe
    have htot32 : d.nNodes < 2 ^ 32 := by rw [← hstTotN]; exact ws.state.total_nodes.isLt
    have hiMul4 : (iBv * (4 : Val i64)).toNat = 4 * iBv.toNat := by
      rw [BitVec.toNat_mul, show (4 : Val i64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    c0call hAux32; refine ⟨_, tmapBs, 0, Rtm, by simp, htmapFit,
      by rw [Nat.zero_add, hiMul4, htmapLen]; omega, hmTmap, ?_⟩
    let bn := auxRd32 tmapBs (0 + (iBv * (4 : Val i64)).toNat)
    have hbnEq : bn = auxRd32 tmapBs (4 * iBv.toNat) := by
      dsimp only [bn]; rw [Nat.zero_add, hiMul4]
    have hi1 : (iBv + (1 : Val i64)).toNat = iBv.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : Val i64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    refine art_wp_join_grp_mem (ts := [])
      (fun () => (auxRd32 tmapBs (4 * iBv.toNat)).toNat ≠ 0xFFFFFFFF →
        ∀ bval ival holds, ArtDagHom d bval ival holds →
          BvpDagNodeMatches d bval holds (mkArtDagAssign d bval holds vmapBs nVmap)
            nodes iBv.toNat bn.toNat)
      (fun ⟨⟩ hMatch => by
        c0fg; refine ihI (iBv + (1 : Val i64), ()) m (by dsimp only; rw [hi1]; omega)
          ⟨rfl, by rw [hi1]; omega, fun bval ival holds hHom =>
            ⟨by rw [hi1]; omega, by rw [hi1, htmapLen]; omega, fun k hk hne => ?_⟩⟩
        by_cases hklt : k < iBv.toNat
        · exact (hiInv bval ival holds hHom).2.2 k hklt hne
        · have hkEq : k = iBv.toNat := by omega
          subst hkEq; rw [← hbnEq]; exact hMatch hne bval ival holds hHom)
      (fun _ hJiNext => ?_)
    c0s; refine wp_jnz_split' (fun _hbnNeB => ?_) (fun hbnNoneB => by
      c0fg; refine hJiNext () fun hne => absurd ?_ hne
      rw [← hbnEq]; dsimp only [bn]; rw [jnz_eq hbnNoneB]; rfl)
    jzr hret0, _hbnLtB
    have hiTrunc : (BitVec.setWidth 32 iBv).toNat = iBv.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hcast : ∀ (n0 : Nat) (_ : n0 = iBv.toNat),
        (∀ bval ival holds, ArtDagHom d bval ival holds →
          ArtDagTmapValid d bval holds (mkArtDagAssign d bval holds vmapBs nVmap) nodes tmapBs n0 →
          BvpDagNodeMatches d bval holds (mkArtDagAssign d bval holds vmapBs nVmap)
            nodes n0 bn.toNat) →
        ∀ bval ival holds, ArtDagHom d bval ival holds →
          BvpDagNodeMatches d bval holds (mkArtDagAssign d bval holds vmapBs nVmap)
            nodes iBv.toNat bn.toNat := by
      rintro _ rfl hg bval ival holds hHom
      exact hg bval ival holds hHom (hiInv bval ival holds hHom)
    c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
      (by dsimp only [Arg.val]; rw [hiTrunc]; exact hiD) fun hspI => ?_
    dsimp only [Arg.val] at hspI; rw [hiTrunc] at hspI
    let MatchProp := ∀ bval ival holds, ArtDagHom d bval ival holds →
      BvpDagNodeMatches d bval holds (mkArtDagAssign d bval holds vmapBs nVmap)
        nodes iBv.toNat bn.toNat
    refine art_wp_join_grp_mem (ts := []) (fun () => MatchProp)
      (fun ⟨⟩ hmI => by c0fg; exact hJiNext () fun _ => hmI)
      (fun _ hJsp => ?_)
    c0s; refine wp_jnz_split' (fun hspBvB => ?_) (fun _ => ?_)
    · have htag3 : (rawNodeSpack in0 cert iBv.toNat >>> (OfNat.ofNat 32 : Nat)) =
          (3 : Val i64) := by
        have h := jnz_eq_t hspBvB
        change (rawNodeSpack in0 cert (BitVec.setWidth 32 iBv).toNat >>>
          (OfNat.ofNat 32 : Nat)) = (3 : Val i64) at h
        rwa [hiTrunc] at h
      obtain ⟨w0, _, _, hsBv, _⟩ := spack_bv_tag_inv hspI htag3
      refine art_wp_join_grp_mem (ts := []) (fun () => MatchProp)
        (fun ⟨⟩ hmI => by c0fg; exact hJsp () hmI)
        (fun _ hJbv => ?_)
      c0call hBvS; refine ⟨d, progBytes, tmapBs, vmapBs, vars, cwords, nodes, prog,
        nVmap, nTmap, w0, hP, hiTrunc.symm ▸ hiLt, hiTrunc.symm ▸ hsBv, hVmapValid,
        hvLen, hvFit, ⟨Rv, hmVmap⟩, fun r1 hr1 hok1 => ?_⟩
      c0s; refine wp_jnz_split' (fun _ => ?_) (fun hr1NeB => by
        c0fg; exact hJbv () (hcast _ hiTrunc (hok1 (hr1.resolve_left (jnz_ne hr1NeB)))))
      c0call hBvE; refine ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, w0,
        hP, hiTrunc.symm ▸ hiLt, hiTrunc.symm ▸ hsBv, fun r2 hr2 hok2 => ?_⟩
      jzr hret0, hr2NeB
      c0fg; exact hJbv () (hcast _ hiTrunc fun bval ival holds =>
        hok2 (hr2.resolve_left (jnz_ne hr2NeB)) bval ival holds
          (mkArtDagAssign d bval holds vmapBs nVmap))
    · jzr hret0, hspBoolB
      have hsBool : d.nodeSortExt iBv.toNat = .bool := by
        have h1 := jnz_eq hspBoolB
        change rawNodeSpack in0 cert (BitVec.setWidth 32 iBv).toNat = 0#64 at h1
        rw [hiTrunc] at h1; exact hspI.1.mp h1
      refine art_wp_join_grp_mem (ts := []) (fun () => MatchProp)
        (fun ⟨⟩ hmI => by c0fg; exact hJsp () hmI)
        (fun _ hJbool => ?_)
      c0call hBC; refine ⟨d, progBytes, tmapBs, vmapBs, vars, cwords, nodes, prog,
        nVmap, nTmap, hP, hiTrunc.symm ▸ hiLt, hiTrunc.symm ▸ hsBool, hVmapValid,
        hvLen, hvFit, ⟨Rv, hmVmap⟩, fun r1 hr1 hok1 => ?_⟩
      c0s; refine wp_jnz_split' (fun _ => ?_) (fun hr1NeB => by
        c0fg; exact hJbool () (hcast _ hiTrunc (hok1 (hr1.resolve_left (jnz_ne hr1NeB)))))
      c0call hBvP; refine ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap,
        hP, hiTrunc.symm ▸ hiLt, hiTrunc.symm ▸ hsBool, fun r2 hr2 hok2 => ?_⟩
      jzr hret0, hr2NeB
      c0fg; exact hJbool () (hcast _ hiTrunc fun bval ival holds =>
        hok2 (hr2.resolve_left (jnz_ne hr2NeB)) bval ival holds
          (mkArtDagAssign d bval holds vmapBs nVmap))
  have hiEqN : iBv.toNat = nTmap := by
    have := jnz_ge_of_ult_f hiGeB; rw [hntmNat] at this; omega
  have hTmapValid : ∀ bval ival holds, ArtDagHom d bval ival holds →
      ArtDagTmapValid d bval holds (mkArtDagAssign d bval holds vmapBs nVmap) nodes tmapBs nTmap :=
    hiEqN ▸ hiInv
  -- Loop 3: `while (budget > 0)` peeling `BV_OP_GATE_AND` spine from `root`
  c0s; refine wp_loop_inv (ts := [i64, i64])
    (fun (curBv, budBv, ()) ml => ml = m ∧
      (∃ e : BVLogicalExpr, nodes.get? curBv.toNat = some (.bool e)) ∧
      ∀ bval ival holds, ArtDagHom d bval ival holds →
        (∀ t ∈ premTerms, holds t.toNat) → ¬ holds s.header.concl.toNat →
        let assign := mkArtDagAssign d bval holds vmapBs nVmap
        BvpEvalBool nodes assign curBv.toNat True →
        BvpEvalBool nodes assign (u32At progBytes 5) True)
    (fun (_, budBv, ()) _ => budBv.toNat)
    (fun _ hJ0 => by
      c0fg; exact hJ0 (_, _, ()) m
        ⟨rfl, ⟨prog, by rw [hrootNat]; exact hp.root_get⟩,
         fun _ _ _ _ _ _ h => by rwa [← hrootNat]⟩)
    (fun _ ⟨curBv, budBv, ⟨⟩⟩ ml ⟨hml, hcurBool, hcurImp⟩ ihC => ?_)
  subst ml; (try dsimp only [Blocks.get_here]); c0s
  refine wp_jnz_split' (fun hbudPosB => ?_) (fun _ => by c0fg; exact hret0)
  have hbudPos : 0 < budBv.toNat := jnz_lt_of_ult_t hbudPosB
  have hbudSub : (budBv - (1 : Val i64)).toNat = budBv.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show (1 : Val i64).toNat = 1 from rfl]; omega)),
      show (1 : Val i64).toNat = 1 from rfl]
  c0call hGet; refine ⟨progBytes, Rp, hp.valid, hprog60, hprogFit, by decide, hmProg,
    fun lhs hlhs => ?_⟩
  c0s; refine wp_jnz_split'
    (fun _hlhsNoneB => by
      c0call hJust; refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom,
        c, allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, progBytes, tailBytes,
        vars, cwords, nodes, prog, nVmap, nTmap, F,
        hstepPtr, hactCopy, hp, hprog60, hprogFit, ⟨Rp, hmProg⟩, htailLen, htail60, htailFit,
        hnvTail, hntTail, hntLe, hVmapValid, ⟨Rt, hmTail⟩, hm, fun rc hrc hok => ?_⟩
      c0fg; refine hQ rc hrc fun h1 bval ival holds hHom hprems hnotConcl =>
        bvpEvalBool_root_eval hp (hcurImp bval ival holds hHom hprems hnotConcl
          (hok h1 hcurBool bval ival holds hHom (hTmapValid bval ival holds hHom)
            hprems hnotConcl)))
    (fun hlhsNeB => ?_)
  rcases hlhs with ⟨rfl, _⟩ | ⟨hCL, hCO, hCW, hCA⟩; · exact absurd rfl (jnz_ne hlhsNeB)
  c0call hGet; refine ⟨progBytes, Rp, hp.valid, hprog60, hprogFit, by decide, hmProg,
    fun rhs hrhs => ?_⟩
  rcases hrhs with ⟨_, hNot⟩ | ⟨_, _, _, hCB⟩; · exact absurd ⟨hCL, hCO, hCW⟩ hNot
  obtain ⟨hlhsBool, hrhsBool, hAndStep⟩ :=
    bvp_gate_and_children_bool hp hCL hCO hCW hCA.symm hCB.symm
  c0call hJust; refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom,
    c, allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, progBytes, tailBytes,
    vars, cwords, nodes, prog, nVmap, nTmap, F,
    hstepPtr, hactCopy, hp, hprog60, hprogFit, ⟨Rp, hmProg⟩, htailLen, htail60, htailFit,
    hnvTail, hntTail, hntLe, hVmapValid, ⟨Rt, hmTail⟩, hm, fun rc hrc hok => ?_⟩
  jzr hret0, hrcNeB
  have hrc1 := hrc.resolve_left (jnz_ne hrcNeB)
  c0fg; refine ihC (lhs, budBv - (1 : Val i64), ()) m (by dsimp only; rw [hbudSub]; omega)
    ⟨rfl, hlhsBool, fun bval ival holds hHom hprems hnotConcl hLhs =>
      hcurImp bval ival holds hHom hprems hnotConcl (hAndStep _
        (hok hrc1 hrhsBool bval ival holds hHom (hTmapValid bval ival holds hHom)
          hprems hnotConcl) hLhs)⟩

/-! ## 3. WP Proof for `cpc_check_sub_art` (`30`) -/

private theorem cpc_check_sub_art_coi_lrat_wp (Γ : Env)
    (hCoi : Γ.Has "bv_coi_mark" bvCoiMarkSpec)
    (hDimacs : Γ.Has "bv_dimacs_write" bvDimacsWriteSpec)
    (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec)
    {cert progBytes lratBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {cfg : BVWorkspaceCfg} {hdr'' : BVHdrState} {g' : Aig}
    {so' lp' : List (BitVec 32)} {aw' : List (BitVec 64)} {marks0 : List UInt8}
    {certPtr scrPtr workBase progPtr auxBase lratOff lratLen marksPtr : BitVec 64}
    {auxOff workCap avail padNat litsLen' : Nat} {rootLit : BitVec 32}
    {Rrest Fprog : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hcfgWb : cfg.work_base = workBase) (hcfgAv : cfg.avail = avail)
    (hwbEq : workBase = scrPtr + BitVec.ofNat 64 padNat)
    (hscrFit : scrPtr.toNat + workCap < 2 ^ 64)
    (hpadLe : padNat ≤ workCap) (havEq : avail = workCap - padNat)
    (hwbFit : workBase.toNat + avail < 2 ^ 64) (hav128 : 128 ≤ avail)
    (hfitC : cfg.work_base.toNat + cfg.avail < 2 ^ 64)
    (hwfG : g'.Wf) (hnumAt : hdr''.num_atoms.toNat = g'.A)
    (haigLenEq : hdr''.aig_len.toNat = g'.A + 1 + g'.nodes.size)
    (haigLeCap : hdr''.aig_len.toNat ≤ cfg.aig_cap)
    (haigBd : hdr''.aig_len.toNat < bvDimacsBound)
    (hawLen : aw'.length = cfg.aig_cap) (hwordsM : AigWordsMatch g' aw')
    (hm0Len : marks0.length = hdr''.aig_len.toNat)
    (hdrWb : hdr''.work_base = cfg.work_base)
    (hdrWe : hdr''.work_end = cfg.work_base + BitVec.ofNat 64 cfg.avail)
    (hdrAig : hdr''.aig_ptr = cfg.aig_ptr) (hdrMp : hdr''.marks_ptr = marksPtr)
    (haigNat : cfg.aig_ptr.toNat = cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes)
    (hmpEq : marksPtr = cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr''.aig_len.toNat))
    (hmptrNat : marksPtr.toNat = cfg.aig_ptr.toNat + 8 * hdr''.aig_len.toNat)
    (hmFit : 128 + cfg.atom_bytes + cfg.slice_bytes +
      8 * hdr''.aig_len.toNat + hdr''.aig_len.toNat ≤ cfg.avail)
    (hrootIdx : hdr''.root_node.toNat = u32At progBytes 5)
    (hrootDef : rootLit = so'.getD hdr''.root_node.toNat 0#32)
    (hrootNd : NodeDenotes progBytes nodes g' so' lp' litsLen' (u32At progBytes 5))
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hauxBaseEq : auxBase = certPtr + BitVec.ofNat 64 auxOff)
    (hlratBound : auxOff + lratOff.toNat + lratLen.toNat ≤ cert.length)
    (hlratDef : lratBytes = sliceBytes cert (auxOff + lratOff.toNat) lratLen.toNat)
    (hprogJoin : ∀ m', (bytes progPtr progBytes ⋆ Fprog) m' → (bytes certPtr cert ⋆ Rrest) m')
    (hmCoi : (bvHdrMem cfg.work_base hdr'' ⋆
      array64 hdr''.aig_ptr (aw'.take hdr''.aig_len.toNat) ⋆
      bytes hdr''.marks_ptr marks0 ⋆
      region (cfg.work_base + 128) (cfg.aig_ptr.toNat - (cfg.work_base.toNat + 128)) ⋆
      region (marksPtr + BitVec.ofNat 64 hdr''.aig_len.toNat)
        (cfg.work_base.toNat + cfg.avail - (marksPtr.toNat + hdr''.aig_len.toNat)) ⋆
      (bytes progPtr progBytes ⋆ (region scrPtr padNat ⋆ Fprog))) m2)
    (hret0Full : ∀ m', (region scrPtr workCap ⋆ bytes certPtr cert ⋆ Rrest) m' → Q (0#64, ()) m')
    (hFinish : ∀ m', (region scrPtr workCap ⋆ bytes certPtr cert ⋆ Rrest) m' →
      prog.Unsat → Q (1#64, ()) m') :
    wp Γ Q X (
      .call (as := [i64, i32]) (bs := []) "bv_coi_mark"
        (Arg.var workBase, Arg.var rootLit, ()) fun _ =>
      .call (as := [i64, i32]) (bs := [.bool]) "bv_dimacs_write"
        (Arg.var workBase, Arg.var rootLit, ()) fun ⟨cd, ⟨⟩⟩ =>
      .jnz (Arg.var cd)
        (.let_ (Op.mk (.add i64) (Arg.var workBase, Arg.imm 72, ())) fun pds =>
         .load i64 (Arg.var pds.fst) fun ds =>
         .let_ (Op.mk (.add i64) (Arg.var workBase, Arg.imm 124, ())) fun pdl =>
         .load i32 (Arg.var pdl.fst) fun dl =>
         .let_ (Op.mk (.zext 32 64) (Arg.var dl, ())) fun dl64 =>
         .let_ (Op.mk (.sub i64) (Arg.var ds, Arg.var workBase, ())) fun kcap =>
         .let_ (Op.mk (.add i64) (Arg.var auxBase, Arg.var lratOff, ())) fun lp =>
         .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lrat_check_bytes"
           (Arg.var ds, Arg.var dl64.fst, Arg.var lp.fst, Arg.var lratLen,
            Arg.var workBase, Arg.var kcap.fst, ()) fun r => .ret (Arg.var r.fst, ()))
        (.ret (Arg.imm 0, ()))) m2 := by
  have hmpNe0 : marksPtr ≠ 0#64 := fun h0 => by rw [h0, BitVec.toNat_zero] at hmptrNat; omega
  have hlenTake : (aw'.take hdr''.aig_len.toNat).length = hdr''.aig_len.toNat :=
    List.length_take_of_le (hawLen ▸ haigLeCap)
  refine wp_call_of_spec _ _ (hCoi _ _ _ _ ?_)
  dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  refine ⟨hdr'', g', aw'.take hdr''.aig_len.toNat, marks0,
    region (cfg.work_base + 128) (cfg.aig_ptr.toNat - (cfg.work_base.toNat + 128)) ⋆
    region (marksPtr + BitVec.ofNat 64 hdr''.aig_len.toNat)
      (cfg.work_base.toNat + cfg.avail - (marksPtr.toNat + hdr''.aig_len.toNat)) ⋆
    (bytes progPtr progBytes ⋆ (region scrPtr padNat ⋆ Fprog)),
    hwfG, hnumAt, haigLenEq, haigBd,
    subArt_aigWordsMatch_take hwordsM haigLenEq (hawLen ▸ haigLeCap),
    hlenTake, hm0Len, fun h0 => hmpNe0 (hdrMp ▸ h0),
    by rw [hdrMp]; omega,
    by rw [← hcfgWb]; framecalc using hmCoi,
    fun marks1 m3 hm1Len _ hm3 => ?_⟩
  have hrootLtAig : (rootLit >>> 1).toNat < hdr''.aig_len.toNat := by
    rw [haigLenEq]; unfold NodeDenotes at hrootNd; rw [hp.root_get] at hrootNd
    rw [hrootDef, hrootIdx]; exact hrootNd.1
  dsimp only
  refine wp_call_of_spec _ _ (hDimacs _ _ _ _ ?_)
  dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  refine ⟨cfg.work_base, cfg.aig_ptr, marksPtr, cfg.avail, hdr'', g',
    aw'.take hdr''.aig_len.toNat, marks1,
    bytes progPtr progBytes ⋆ (region scrPtr padNat ⋆ Fprog),
    hcfgWb.symm, hfitC, hdrWb, hdrWe, hdrAig, hdrMp,
    by omega, by rw [hlenTake]; exact hmpEq, by rw [hlenTake, hm1Len]; omega,
    hwfG, hnumAt, haigLenEq, haigBd,
    subArt_aigWordsMatch_take hwordsM haigLenEq (hawLen ▸ haigLeCap),
    hlenTake, hm1Len, hrootLtAig, fun h0 => hmpNe0 h0,
    subArt_coi_pack hcfgWb.symm hdrAig hdrMp hm1Len hm3,
    fun retD hdr3 m4 => ⟨?_, ?_⟩⟩
  · rintro hretDt ⟨hvalid, hdend, hdlen, h128, hm4⟩
    subst hretDt; rw [hcfgWb] at hm4
    let dbs := encodeDimacs (Bitblast.Ref.Tseitin.tseitin g' (marksToBool marks1)
      (UInt32.ofBitVec rootLit))
    sym =>
      fsteps_nogrp
      tactic =>
          have h128wb : workBase.toNat + 128 ≤ hdr3.dimacs_start.toNat := hcfgWb ▸ h128
          have hkcap : (hdr3.dimacs_start - workBase).toNat =
              hdr3.dimacs_start.toNat - workBase.toNat :=
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
          have hpre : (bytes hdr3.dimacs_start dbs ⋆
              region workBase (hdr3.dimacs_start - workBase).toNat ⋆
              (bytes progPtr progBytes ⋆ (region scrPtr padNat ⋆ Fprog))) m4 :=
            subArt_lrat_pre_fc (hdr := hdr3) h128wb hkcap (by framecalc using hm4)
          have hlratPtrEq : auxBase + lratOff =
              certPtr + BitVec.ofNat 64 (auxOff + lratOff.toNat) := by
            rw [hauxBaseEq, BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          have hpreSplit : ((bytes progPtr progBytes ⋆ Fprog) ⋆
              (bytes hdr3.dimacs_start dbs ⋆
               region workBase (hdr3.dimacs_start - workBase).toNat ⋆
               region scrPtr padNat)) m4 := by framecalc using hpre
          obtain ⟨mc1, mc2, hu, hd, hmc1, hmc2⟩ := sep_iff.mp hpreSplit
          obtain ⟨_, hll, Flrat, hmLrat1, hjoinLrat⟩ :=
            cert_slice_mem hlratPtrEq hlratBound (by omega) (hprogJoin mc1 hmc1)
          rw [← hlratDef] at hmLrat1 hjoinLrat hll
          have hmLrat : (bytes hdr3.dimacs_start dbs ⋆
              bytes (auxBase + lratOff) lratBytes ⋆
              region workBase (hdr3.dimacs_start - workBase).toNat ⋆
              (region scrPtr padNat ⋆ Flrat)) m4 := by
            have h1 := sep_iff.mpr ⟨mc1, mc2, hu, hd, hmLrat1, hmc2⟩
            framecalc using h1
          have hdlen64 : BitVec.setWidth 64 hdr3.dimacs_len = BitVec.ofNat 64 dbs.length := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by have := hdr3.dimacs_len.isLt; omega), hdlen,
              Nat.mod_eq_of_lt (by rw [← hdlen]; have := hdr3.dimacs_len.isLt; omega)]
          have hlratLenEq : lratLen = BitVec.ofNat 64 lratBytes.length :=
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hll, Nat.mod_eq_of_lt lratLen.isLt])
          have hkcapEq : hdr3.dimacs_start - workBase =
              BitVec.ofNat 64 (hdr3.dimacs_start - workBase).toNat :=
            BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hdr3.dimacs_start - workBase).isLt])
          have hlratFit : (auxBase + lratOff).toNat + lratBytes.length < 2 ^ 64 := by
            rw [hlratPtrEq, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hll]; omega
          refine wp_call_of_spec _ _ (hLrat _ _ _ _ ?_)
          dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
          refine ⟨hdr3.dimacs_start, auxBase + lratOff, workBase,
            dbs, lratBytes, (hdr3.dimacs_start - workBase).toNat, region scrPtr padNat ⋆ Flrat,
            Prod.ext rfl (Prod.ext hdlen64 (Prod.ext rfl (Prod.ext hlratLenEq
              (Prod.ext rfl (Prod.ext hkcapEq rfl))))),
            by dsimp only [dbs]; rw [hdend, hcfgWb, hcfgAv]; exact hwbFit, hlratFit,
            by rw [hkcap]; have hde := hdend; rw [hcfgWb, hcfgAv] at hde; omega,
            hmLrat,
            fun rcL m5 hrcL hm5 => ?_⟩
          have hm5Full : (region scrPtr workCap ⋆ bytes certPtr cert ⋆ Rrest) m5 := by
            have h1 : ((bytes (auxBase + lratOff) lratBytes ⋆ Flrat) ⋆
                (bytes hdr3.dimacs_start dbs ⋆
                 region workBase (hdr3.dimacs_start - workBase).toNat ⋆
                 region scrPtr padNat)) m5 := by framecalc using hm5
            obtain ⟨md1, md2, hu5, hd5, hmd1, hmd2⟩ := sep_iff.mp h1
            have h2 : (bytes hdr3.dimacs_start dbs ⋆
                region workBase (hdr3.dimacs_start - workBase).toNat ⋆
                (region scrPtr padNat ⋆ (bytes certPtr cert ⋆ Rrest))) m5 := by
              have h2a := sep_iff.mpr ⟨md1, md2, hu5, hd5, hjoinLrat md1 hmd1, hmd2⟩
              framecalc using h2a
            have h3 := subArt_lrat_post_fc hwbEq
              (by rw [← hcfgWb, ← hcfgAv]; exact hdend) hkcap (by omega)
              hwbFit hscrFit hpadLe havEq h2
            framecalc using h3
          simp only [wp]
          cases hrun : runLratCheckBytes dbs lratBytes (hdr3.dimacs_start - workBase).toNat
          · rw [hrun] at hrcL; simp only [Bool.false_eq_true, ↓reduceIte] at hrcL; subst hrcL
            exact hret0Full m5 hm5Full
          · rw [hrun] at hrcL; simp only [↓reduceIte] at hrcL; subst hrcL
            exact hFinish m5 hm5Full (prog_unsat_of_dimacs_unsat hwfG hp hrootNd
              (by rw [← hrootIdx, ← hrootDef]; exact hvalid)
              (by rw [← hrootIdx, ← hrootDef]; exact runLratCheckBytes_sound hrun)
              prog hp.parse_eq)
  · rintro hretDf hm4
    subst hretDf; rw [hcfgWb, hcfgAv] at hm4
    sym =>
      fsteps_nogrp
      tactic =>
          have h1 : (bvHdrMem workBase hdr3 ⋆ region (workBase + 128) (avail - 128) ⋆
              (region scrPtr padNat ⋆ (bytes progPtr progBytes ⋆ Fprog))) m4 := by
            framecalc using hm4
          have h2 := subArt_dimacs_fail_fc hwbEq hav128 hwbFit hscrFit hpadLe havEq h1
          have h3 : ((bytes progPtr progBytes ⋆ Fprog) ⋆ region scrPtr workCap) m4 := by
            framecalc using h2
          obtain ⟨mc1, mc2, hu, hd, hmc1, hmc2⟩ := sep_iff.mp h3
          have h4 := sep_iff.mpr ⟨mc1, mc2, hu, hd, hprogJoin mc1 hmc1, hmc2⟩
          exact hret0Full m4 (by framecalc using h4)

private theorem cpc_check_sub_art_blast_wp (Γ : Env)
    (hInit : Γ.Has "bv_init_workspace" bvInitWorkspaceSpec)
    (hEval : Γ.Has "bv_eval_program" bvEvalProgramSpec)
    (hCoi : Γ.Has "bv_coi_mark" bvCoiMarkSpec)
    (hDimacs : Γ.Has "bv_dimacs_write" bvDimacsWriteSpec)
    (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec)
    {cert progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {certPtr scrPtr workCapBv progPtr auxBase lratOff lratLen : BitVec 64}
    {auxOff : Nat} {Rrest Fprog : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hprogFit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hauxBaseEq : auxBase = certPtr + BitVec.ofNat 64 auxOff)
    (hlratBound : auxOff + lratOff.toNat + lratLen.toNat ≤ cert.length)
    (hscrFit : scrPtr.toNat + workCapBv.toNat < 2 ^ 64)
    (_hcapLe : workCapBv.toNat ≤ 0x80000000)
    (hprogJoin : ∀ m', (bytes progPtr progBytes ⋆ Fprog) m' → (bytes certPtr cert ⋆ Rrest) m')
    (hm0 : (bytes progPtr progBytes ⋆ region scrPtr workCapBv.toNat ⋆ Fprog) m0)
    (hret0Full : ∀ m', (region scrPtr workCapBv.toNat ⋆ bytes certPtr cert ⋆ Rrest) m' →
      Q (0#64, ()) m')
    (hFinish : ∀ m', (region scrPtr workCapBv.toNat ⋆ bytes certPtr cert ⋆ Rrest) m' →
      prog.Unsat → Q (1#64, ()) m') :
    wp Γ Q X (
      .let_ (Op.mk (.and i64) (Arg.var scrPtr, Arg.imm 7, ())) fun m7 =>
      .let_ (Op.mk (.sub i64) (Arg.imm 8, Arg.var m7.fst, ())) fun d8 =>
      .let_ (Op.mk (.and i64) (Arg.var d8.fst, Arg.imm 7, ())) fun pad =>
      .let_ (Op.mk (.add i64) (Arg.var pad.fst, Arg.imm 128, ())) fun p128 =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var workCapBv, Arg.var p128.fst, ()))
      fun ⟨c0, ⟨⟩⟩ => .jnz (Arg.var c0) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.add i64) (Arg.var scrPtr, Arg.var pad.fst, ())) fun wbase =>
       .let_ (Op.mk (.sub i64) (Arg.var workCapBv, Arg.var pad.fst, ())) fun avail =>
       .call (as := [i64, i64, i64, i64]) (bs := [.bool]) "bv_init_workspace"
         (Arg.var wbase.fst, Arg.var wbase.fst, Arg.var avail.fst, Arg.var progPtr, ())
       fun ⟨ci, ⟨⟩⟩ => .jnz (Arg.var ci)
         (.call (as := [i64]) (bs := [.bool]) "bv_eval_program" (Arg.var wbase.fst, ())
          fun ⟨ce, ⟨⟩⟩ => .jnz (Arg.var ce)
            (.let_ (Op.mk (.add i64) (Arg.var wbase.fst, Arg.imm 48, ())) fun pso =>
             .load i64 (Arg.var pso.fst) fun sop =>
             .let_ (Op.mk (.add i64) (Arg.var wbase.fst, Arg.imm 92, ())) fun prn =>
             .load i32 (Arg.var prn.fst) fun rn =>
             .let_ (Op.mk (.zext 32 64) (Arg.var rn, ())) fun rn64 =>
             .let_ (Op.mk (.mul i64) (Arg.var rn64.fst, Arg.imm 4, ())) fun roff =>
             .let_ (Op.mk (.add i64) (Arg.var sop, Arg.var roff.fst, ())) fun rptr =>
             .load i32 (Arg.var rptr.fst) fun rlit =>
             .let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (Arg.var rlit, Arg.imm 0, ()))
             fun ⟨cz, ⟨⟩⟩ => .jnz (Arg.var cz) (.ret (Arg.imm 1, ()))
             (.let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (Arg.var rlit, Arg.imm 1, ()))
              fun ⟨co, ⟨⟩⟩ => .jnz (Arg.var co) (.ret (Arg.imm 0, ()))
              (.let_ (Op.mk (.add i64) (Arg.var wbase.fst, Arg.imm 24, ())) fun pap =>
               .load i64 (Arg.var pap.fst) fun ap =>
               .let_ (Op.mk (.add i64) (Arg.var wbase.fst, Arg.imm 100, ())) fun pal =>
               .load i32 (Arg.var pal.fst) fun al =>
               .let_ (Op.mk (.zext 32 64) (Arg.var al, ())) fun al64 =>
               .let_ (Op.mk (.shl i64) (Arg.var al64.fst, Arg.imm 3, ())) fun al8 =>
               .let_ (Op.mk (.add i64) (Arg.var ap, Arg.var al8.fst, ())) fun mp =>
               .let_ (Op.mk (.add i64) (Arg.var wbase.fst, Arg.imm 64, ())) fun pmp =>
               .store (Arg.var mp.fst) (Arg.var pmp.fst)
               (.let_ (Op.mk (.add i64) (Arg.var wbase.fst, Arg.imm 64, ())) fun pmp1 =>
                .load i64 (Arg.var pmp1.fst) fun mp1 =>
                .let_ (Op.mk (.add i64) (Arg.var wbase.fst, Arg.imm 8, ())) fun pwe1 =>
                .load i64 (Arg.var pwe1.fst) fun we1 =>
                .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var mp1, Arg.var we1, ()))
                fun ⟨cm1, ⟨⟩⟩ => .jnz (Arg.var cm1) (.ret (Arg.imm 0, ()))
                (.let_ (Op.mk (.add i64) (Arg.var wbase.fst, Arg.imm 100, ())) fun pal2 =>
                 .load i32 (Arg.var pal2.fst) fun al2 =>
                 .let_ (Op.mk (.zext 32 64) (Arg.var al2, ())) fun al264 =>
                 .let_ (Op.mk (.add i64) (Arg.var wbase.fst, Arg.imm 8, ())) fun pwe2 =>
                 .load i64 (Arg.var pwe2.fst) fun we2 =>
                 .let_ (Op.mk (.add i64) (Arg.var wbase.fst, Arg.imm 64, ())) fun pmp2 =>
                 .load i64 (Arg.var pmp2.fst) fun mp2 =>
                 .let_ (Op.mk (.sub i64) (Arg.var we2, Arg.var mp2, ())) fun rem =>
                 .let_ (Op.mk (.cmp .ugt i64 .bool (by decide))
                   (Arg.var al264.fst, Arg.var rem.fst, ()))
                 fun ⟨cm2, ⟨⟩⟩ => .jnz (Arg.var cm2) (.ret (Arg.imm 0, ()))
                 (.call (as := [i64, i32]) (bs := []) "bv_coi_mark"
                   (Arg.var wbase.fst, Arg.var rlit, ()) fun _ =>
                  .call (as := [i64, i32]) (bs := [.bool]) "bv_dimacs_write"
                    (Arg.var wbase.fst, Arg.var rlit, ()) fun ⟨cd, ⟨⟩⟩ =>
                  .jnz (Arg.var cd)
                    (.let_ (Op.mk (.add i64) (Arg.var wbase.fst, Arg.imm 72, ())) fun pds =>
                     .load i64 (Arg.var pds.fst) fun ds =>
                     .let_ (Op.mk (.add i64) (Arg.var wbase.fst, Arg.imm 124, ())) fun pdl =>
                     .load i32 (Arg.var pdl.fst) fun dl =>
                     .let_ (Op.mk (.zext 32 64) (Arg.var dl, ())) fun dl64 =>
                     .let_ (Op.mk (.sub i64) (Arg.var ds, Arg.var wbase.fst, ())) fun kcap =>
                     .let_ (Op.mk (.add i64) (Arg.var auxBase, Arg.var lratOff, ())) fun lp =>
                     .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lrat_check_bytes"
                       (Arg.var ds, Arg.var dl64.fst, Arg.var lp.fst, Arg.var lratLen,
                        Arg.var wbase.fst, Arg.var kcap.fst, ()) fun r => .ret (Arg.var r.fst, ()))
                    (.ret (Arg.imm 0, ()))))))))
            (.ret (Arg.imm 0, ())))
         (.ret (Arg.imm 0, ())))) m0 := by
  have hJoinPack : ∀ m', (bytes progPtr progBytes ⋆ region scrPtr workCapBv.toNat ⋆ Fprog) m' →
      (region scrPtr workCapBv.toNat ⋆ bytes certPtr cert ⋆ Rrest) m' := by
    intro m' hm'
    have h1 : ((bytes progPtr progBytes ⋆ Fprog) ⋆ region scrPtr workCapBv.toNat) m' := by
      framecalc using hm'
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h1
    have h2 := sep_iff.mpr ⟨m1, m2, hu, hd, hprogJoin m1 hm1, hm2⟩
    framecalc using h2
  have hret0 : ∀ m', (bytes progPtr progBytes ⋆ region scrPtr workCapBv.toNat ⋆ Fprog) m' →
      Q (0#64, ()) m' := fun m' hm' => hret0Full m' (hJoinPack m' hm')
  let padNat := (8 - scrPtr.toNat % 8) % 8
  have hpadLt8 : padNat < 8 := Nat.mod_lt _ (by decide)
  have hpadBv := subArt_pad_bv scrPtr
  c0s; rw [hpadBv]
  jzr (hret0 m0 hm0), hwcGeB
  have hwcGeNat : padNat + 128 ≤ workCapBv.toNat := by
    have := jnz_ge_of_ult_f hwcGeB
    have h1 : (BitVec.ofNat 64 padNat + (128 : Val i64)).toNat = padNat + 128 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (128 : Val i64).toNat = 128 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rwa [h1] at this
  let workBase := scrPtr + BitVec.ofNat 64 padNat
  let avail := workCapBv.toNat - padNat
  have hwbFit : workBase.toNat + avail < 2 ^ 64 := by
    dsimp only [workBase, avail]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have havBv : workCapBv - BitVec.ofNat 64 padNat = BitVec.ofNat 64 avail := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hav64 : (BitVec.ofNat 64 avail).toNat = avail := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmPad : (bytes progPtr progBytes ⋆
      (region workBase avail ⋆ (region scrPtr padNat ⋆ Fprog))) m0 := by
    framecalc using hm0
  c0s; rw [havBv]
  refine wp_call_of_spec _ _ (hInit _ _ _ _ ?_)
  dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  have hSplitInit : ∀ {A P Q' : Prop}, P → (¬ A → Q') → (A → P) ∧ (¬ A → P ∧ Q') :=
    fun hP hQ' => ⟨fun _ => hP, fun h => ⟨hP, hQ' h⟩⟩
  refine ⟨progBytes, vars, cwords, nodes, prog, region scrPtr padNat ⋆ Fprog, rfl, hp, hprogFit,
    by rw [hav64]; exact hwbFit, by rw [hav64]; framecalc using hmPad, hSplitInit ?_ (fun _ => by
      simp only [wp, Arg.val]; exact ⟨fun h => absurd h (by decide), fun _ => hret0 m0 hm0⟩)⟩
  intro cfg hdr ab so aw ht lp m1 hcfgWb hcfgAv hoom1 hinv1 hm1
  have hcfgAv' : cfg.avail = avail := by rw [hcfgAv, hav64]
  rw [wp.eq_def]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  refine wp_call_of_spec _ _ (hEval _ _ _ _ ?_)
  dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  refine ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr,
    ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩, ab, so, aw, ht, lp,
    region scrPtr padNat ⋆ Fprog, hcfgWb.symm, hoom1, hinv1, hm1,
    fun ret hdr' g' so' aw' ht' lp' m2 hok' haig' _ _ hretT _ hm2 => ?_⟩
  cases ret
  · have hm2Reg := subArt_blast_to_region hok' hcfgWb hcfgAv' hm2
    have hm2Pack : (bytes progPtr progBytes ⋆ region scrPtr workCapBv.toNat ⋆ Fprog) m2 := by
      have h1 : (region workBase avail ⋆ (region scrPtr padNat ⋆
          (bytes progPtr progBytes ⋆ Fprog))) m2 := by framecalc using hm2Reg
      exact sep_ac (subArt_region_merge rfl hwbFit hscrFit (by omega) rfl h1)
    simp only [wp, Arg.val]; exact ⟨fun h => absurd h (by decide), fun _ => hret0 m2 hm2Pack⟩
  · obtain ⟨hoom', hinv'⟩ := hretT rfl
    have hrtLt : hdr'.root_node.toNat < cfg.n_nodes := by
      rw [hinv'.root_eq, hinv'.nn_eq]; exact hp.valid.root_lt
    have hrtLen : hdr'.root_node.toNat < so'.length := by rw [hok'.so_len]; exact hrtLt
    let rootLit := so'.getD hdr'.root_node.toNat 0#32
    have hrtGet : so'[hdr'.root_node.toNat]'hrtLen = rootLit :=
      list_getD_eq_getElem so' 0#32 hrtLen
    have hrootNd : NodeDenotes progBytes nodes g' so' lp'
        hdr'.lits_len.toNat (u32At progBytes 5) :=
      hinv'.prefix_ok hoom' _ (by rw [hinv'.nn_eq]; exact hp.valid.root_lt)
    have hrootIdx : hdr'.root_node.toNat = u32At progBytes 5 := hinv'.root_eq
    obtain ⟨Fso, hmSo, hunfSo⟩ := subArt_hdr_so_focus hcfgWb hok'.hdr_so hm2
    clear hm2
    have hmSo' : (bvHdrMem (scrPtr + BitVec.ofNat 64 ((8 - scrPtr.toNat % 8) % 8)) hdr' ⋆
        array (t := i32) hdr'.slice_off_ptr so' ⋆ Fso) m2 := hmSo
    clear hmSo
    rw [wp.eq_def]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    sym =>
      fsteps_nogrp
      · tactic =>
          have hm2' := hunfSo hdr' m2 hmSo'
          have hm2Reg := subArt_blast_to_region hok' hcfgWb hcfgAv' hm2'
          have hm2Pack : (bytes progPtr progBytes ⋆ region scrPtr workCapBv.toNat ⋆ Fprog) m2 := by
            have h1 : (region workBase avail ⋆ (region scrPtr padNat ⋆
                (bytes progPtr progBytes ⋆ Fprog))) m2 := by framecalc using hm2Reg
            exact sep_ac (subArt_region_merge rfl hwbFit hscrFit (by omega) rfl h1)
          have hr0 : rootLit = 0#32 := by rw [← hrtGet]; bv_omega
          exact hFinish m2 (hJoinPack m2 hm2Pack) (prog_unsat_of_root_false hp hrootNd
            (fun ρ => by rw [← hrootIdx]; show g'.evalLit ρ (UInt32.ofBitVec rootLit) = false
                         rw [hr0]; exact Aig.evalLit_zero g' ρ) prog hp.parse_eq)
      · tactic =>
          have hm2' := hunfSo hdr' m2 hmSo'
          have hm2Reg := subArt_blast_to_region hok' hcfgWb hcfgAv' hm2'
          have hm2Pack : (bytes progPtr progBytes ⋆ region scrPtr workCapBv.toNat ⋆ Fprog) m2 := by
            have h1 : (region workBase avail ⋆ (region scrPtr padNat ⋆
                (bytes progPtr progBytes ⋆ Fprog))) m2 := by framecalc using hm2Reg
            exact sep_ac (subArt_region_merge rfl hwbFit hscrFit (by omega) rfl h1)
          exact hret0 m2 hm2Pack
      · tactic =>
          rename_i mSt hmSt'
          have hm2' := hunfSo _ mSt (sep_ac hmSt')
          have hok'' : BVWorkspaceOk cfg
              (hdr'.set_marks_ptr (hdr'.aig_ptr + (BitVec.setWidth 64 hdr'.aig_len <<< (3 : Nat))))
              ab so' aw' ht' lp' := { hok' with }
          have hm2Reg := subArt_blast_to_region hok'' hcfgWb hcfgAv' hm2'
          have hm2Pack : (bytes progPtr progBytes ⋆ region scrPtr workCapBv.toNat ⋆ Fprog) mSt := by
            have h1 : (region workBase avail ⋆ (region scrPtr padNat ⋆
                (bytes progPtr progBytes ⋆ Fprog))) mSt := by framecalc using hm2Reg
            exact sep_ac (subArt_region_merge rfl hwbFit hscrFit (by omega) rfl h1)
          exact hret0 mSt hm2Pack
      · tactic =>
          rename_i mSt hmSt' _
          have hm2' := hunfSo _ mSt (sep_ac hmSt')
          have hok'' : BVWorkspaceOk cfg
              (hdr'.set_marks_ptr (hdr'.aig_ptr + (BitVec.setWidth 64 hdr'.aig_len <<< (3 : Nat))))
              ab so' aw' ht' lp' := { hok' with }
          have hm2Reg := subArt_blast_to_region hok'' hcfgWb hcfgAv' hm2'
          have hm2Pack : (bytes progPtr progBytes ⋆ region scrPtr workCapBv.toNat ⋆ Fprog) mSt := by
            have h1 : (region workBase avail ⋆ (region scrPtr padNat ⋆
                (bytes progPtr progBytes ⋆ Fprog))) mSt := by framecalc using hm2Reg
            exact sep_ac (subArt_region_merge rfl hwbFit hscrFit (by omega) rfl h1)
          exact hret0 mSt hm2Pack
      · tactic =>
          rename_i mSt hmSt' hc1
          have haigLenEq : hdr'.aig_len.toNat = g'.A + 1 + g'.nodes.size := haig'.aig_len_eq
          obtain ⟨haigLeCap, haigBd, _, haigNat, _, hmptrBv, hmptrNat, _⟩ :=
            subArt_marksPtr_bounds hok' haig' haigLenEq
          let marksPtr := cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat)
          let hdr'' : BVHdrState := { hdr' with marks_ptr := marksPtr }
          have hok'' : BVWorkspaceOk cfg hdr'' ab so' aw' ht' lp' := { hok' with }
          have hm2' := hunfSo hdr'' mSt (by
            have hset : hdr'.set_marks_ptr (hdr'.aig_ptr +
                (BitVec.setWidth 64 hdr'.aig_len <<< (3 : Nat))) = hdr'' := by
              change { hdr' with marks_ptr := _ } = _; rw [hmptrBv]
            rw [← hset]; exact sep_ac hmSt')
          have hmptrEq : (hdr'.aig_ptr.toNat +
              (BitVec.setWidth 64 hdr'.aig_len <<< 3).toNat) % 2 ^ 64 = marksPtr.toNat := by
            rw [← BitVec.toNat_add]; exact congrArg BitVec.toNat hmptrBv
          have hmFitCoi : 128 + cfg.atom_bytes + cfg.slice_bytes +
              8 * hdr'.aig_len.toNat + hdr'.aig_len.toNat ≤ cfg.avail := by
            have h1 : marksPtr.toNat ≤ hdr'.work_end.toNat := by
              rw [← hmptrEq]; exact Nat.le_of_not_lt hc1
            have hweLt := hdr'.work_end.isLt
            have hmod : (2 ^ 64 - marksPtr.toNat + hdr'.work_end.toNat) % 2 ^ 64 =
                hdr'.work_end.toNat - marksPtr.toNat := by
              rw [show 2 ^ 64 - marksPtr.toNat + hdr'.work_end.toNat =
                (hdr'.work_end.toNat - marksPtr.toNat) + 2 ^ 64 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmptrEq, hmod, Nat.mod_eq_of_lt (by have := hdr'.aig_len.isLt; omega)] at hc
            change marksPtr.toNat = cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat at hmptrNat
            omega
          obtain ⟨marks0, hm0Len, hmCoi⟩ :=
            subArt_blast_to_coi hok'' hok''.hdr_aig rfl rfl haigLeCap hmFitCoi hm2'
          rw [hrtGet]
          exact cpc_check_sub_art_coi_lrat_wp (hdr'' := hdr'') (marksPtr := marksPtr)
            Γ hCoi hDimacs hLrat hp hcfgWb hcfgAv' rfl hscrFit (by omega) rfl hwbFit (by omega)
            hok'.fit haig'.wf haig'.num_atoms_eq haigLenEq haigLeCap haigBd hok'.aig_len_eq
            haig'.words_match hm0Len hok''.hdr_wb hok''.hdr_we hok''.hdr_aig rfl haigNat rfl
            hmptrNat hmFitCoi hrootIdx rfl hrootNd hcertFit hauxBaseEq hlratBound rfl hprogJoin
            hmCoi hret0Full hFinish

public theorem cpc_check_sub_art_wp (Γ : Env)
    (hAgree : AgreesSharedSubs Γ)
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hLower : Γ.Has "cpc_bv_lower_verify" cpcBvLowerVerifySpec) :
    ∀ xs m Q X, cpcCheckSubArtSpec xs m Q X →
      Func.wp Γ cpc_check_sub_art_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
     hstepPtr, hact, hm, hQ⟩
  have hValidate := has_bv_validate hAgree
  have hInit := has_bv_init_workspace hAgree
  have hEval := has_bv_eval_program hAgree
  have hCoi := has_bv_coi_mark hAgree
  have hDimacs := has_bv_dimacs_write hAgree
  have hLrat := has_lrat_check_bytes hAgree
  let d : DagView := ⟨p, c⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff
  let auxOff := c.header.layout.auxOff
  let auxBytes := c.header.auxBytes.toNat
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have herr0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm
  have hactCopy := hact
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _, _, _, _, hstepLt, hsAt, hposEnc, _, _, _⟩
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNLt⟩
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    rw [← hinv.2.2.1, ← hinv.2.2.2.1] at htotNLt; exact Nat.lt_trans htotNLt (by decide)
  have hscrOffLe : wl.scratchOff ≤ workLen.toNat :=
    Nat.le_trans (workLayout_props p.header.nNodes.toNat c.header htotN32).2.2.2.2.2.2.2.2.2.2.2.1
      hwlLe
  have hcb := certLayout_bounds hcf; dsimp only at hcb; rw [← hinv.2.2.2.1] at hcb
  have hauxFit : auxOff + auxBytes ≤ cert.length := by dsimp only [auxOff, auxBytes]; omega
  have haux32 : auxBytes < 2 ^ 32 := c.header.auxBytes.toBitVec.isLt
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, hsPremSz, hsArgSz, _, hstepBnd, _, hhdrMatch, _, hargAt, _⟩
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with ⟨_, hopcW, _, _, hnPremW, hnArgW⟩
  have hflagsNat : s.header.flags.toNat = (sh.opc_flags >>> 16).toNat := by
    rw [← hhdrMatch]; dsimp only [CpcStepHdr.toWire, StepHeader.ofRaw]
    change (sh.opc_flags >>> 16).toNat % 2 ^ 16 = (sh.opc_flags >>> 16).toNat
    have := sh.opc_flags.isLt; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at *
    exact Nat.mod_eq_of_lt (by omega)
  let ch := certHdrAt cert
  obtain ⟨Rst0, hmSt0⟩ := cpcWork_state_sep_art hm
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmCh := bytes_focus_certHdr hcf.1 (by omega) hmCert0
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) hmCert0
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstWLen : ws.state.work_len = workLen := by rw [hstEq]; rfl
  have hstScr : ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff := by rw [hstEq]; rfl
  have hauxEq : ch.aux_bytes.toNat = auxBytes := by
    have : ch.toWire.auxBytes.toNat = ch.aux_bytes.toNat := rfl; rw [← this, ← hinv.2.2.2.1]
  unfold Func.wp cpc_check_sub_art_body
  c0s; refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_cert_ptr ?_
  rw [hstCert]
  c0call hAuxOff; refine ⟨cert, _, hcf, hcertFit, hmCert0, ?_⟩; rw [← hinv.2.2.2.1]
  c0s; refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl) ch.toBytes_length (by decide)
    ch.slice_aux_bytes ?_
  c0s; refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0s; refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0s; refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  c0s; refine wp_load_bytes_off 12 rfl (by decide) hmSh (congrArg (· + 12#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  jzr herr0M, hopcB; jzr herr0M, hfl0B; jzr herr0M, hna2B
  c0s; refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  c0s; refine wp_load_state_u32 108 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_total_nodes ?_
  jzr herr0M, _hconclLtB
  have hopcArt : s.header.opc = StepOp.subArt.toUInt16 := by
    have h1 := congrArg BitVec.toNat (jnz_eq hopcB)
    change (sh.opc_flags &&& 0xFFFF#32).toNat = _ at h1
    apply UInt16.toNat_inj.mp; rw [hopcW, h1]; rfl
  have hsFl0 : s.header.flags = 0 := by
    apply UInt16.toNat_inj.mp; rw [hflagsNat, congrArg BitVec.toNat (jnz_eq hfl0B)]; rfl
  have hsArg2 : s.args.size = 2 := by
    rw [hsArgSz, hnArgW, UInt32.toNat_ofBitVec]; exact congrArg BitVec.toNat (jnz_eq hna2B)
  have hnPremEq : sh.n_prem.toNat = s.prems.size := by
    rw [hsPremSz, hnPremW, UInt32.toNat_ofBitVec]
  have haidx0 : ((4 : Val i64) + BitVec.setWidth 64 sh.n_prem).toNat = 4 + sh.n_prem.toNat := by
    have := sh.n_prem.isLt
    rw [BitVec.toNat_add, show (4 : Val i64).toNat = 4 from rfl,
      bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by omega)]
  have haidx1 : (((4 : Val i64) + BitVec.setWidth 64 sh.n_prem) + (1 : Val i64)).toNat =
      4 + sh.n_prem.toNat + 1 := by
    have := sh.n_prem.isLt
    rw [BitVec.toNat_add, haidx0, show (1 : Val i64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  c0call hRd32; refine ⟨certPtr, cert, stepOff / 4 + pos, _,
    by rw [hstepPtr]; congr 1; congr 1; omega, hcertFit,
    by rw [haidx0, hnPremEq]; omega, hmCert0, ?_⟩
  rw [haidx0]
  c0call hRd32; refine ⟨certPtr, cert, stepOff / 4 + pos, _,
    by rw [hstepPtr]; congr 1; congr 1; omega, hcertFit,
    by rw [haidx1, hnPremEq]; omega, hmCert0, ?_⟩
  rw [haidx1]
  let po32 := BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + (4 + sh.n_prem.toNat)))
  let pl32 := BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + (4 + sh.n_prem.toNat + 1)))
  let progOff : Val i64 := BitVec.setWidth 64 po32
  let progLen : Val i64 := BitVec.setWidth 64 pl32
  have hnPremN : s.header.nPrem.toNat = sh.n_prem.toNat := by rw [hnPremW]; rfl
  have hpoNat : progOff.toNat = (s.args[0]'(by omega)).toNat := by
    dsimp only [progOff, po32, stepOff]; rw [bv32_setWidth64_toNat, hargAt 0 (by omega)]
    rw [hnPremN, show c.header.layout.stepOff / 4 + pos + 4 + sh.n_prem.toNat + 0 =
      c.header.layout.stepOff / 4 + pos + (4 + sh.n_prem.toNat) by omega,
      UInt32.toNat_ofNat', BitVec.toNat_ofNat]
  have hplNat : progLen.toNat = (s.args[1]'(by omega)).toNat := by
    dsimp only [progLen, pl32, stepOff]; rw [bv32_setWidth64_toNat, hargAt 1 (by omega)]
    rw [hnPremN, show c.header.layout.stepOff / 4 + pos + 4 + sh.n_prem.toNat + 1 =
      c.header.layout.stepOff / 4 + pos + (4 + sh.n_prem.toNat + 1) by omega,
      UInt32.toNat_ofNat', BitVec.toNat_ofNat]
  have hargsEq : s.subArtArgs? = some ⟨progOff.toNat, progLen.toNat⟩ := by
    have h := step_subArtArgs_eq hsFl0 hsArg2 rfl rfl
    rwa [← hpoNat, ← hplNat] at h
  have hauxBvNat : (BitVec.setWidth 64 ch.aux_bytes).toNat = auxBytes := by
    rw [bv32_setWidth64_toNat, hauxEq]
  jzr herr0M, hpoLeB
  have hpoLe : progOff.toNat ≤ auxBytes := by
    have := jnz_ge_of_ult_f hpoLeB; rwa [hauxBvNat] at this
  jzr herr0M, hplLeB
  have hplLe : progOff.toNat + progLen.toNat ≤ auxBytes := by
    have h := jnz_ge_of_ult_f hplLeB
    change progLen.toNat ≤ (BitVec.setWidth 64 ch.aux_bytes - progOff).toNat at h
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hauxBvNat]; exact hpoLe)),
      hauxBvNat] at h; omega
  let tailOff : Val i64 := ((progOff + progLen) + (7 : Val i64)) &&& (~~~(7 : Val i64))
  jzr herr0M, htoLeB
  have htoLe : tailOff.toNat ≤ auxBytes := by
    have := jnz_ge_of_ult_f htoLeB; rwa [hauxBvNat] at this
  jzr herr0M, h16LeB
  have h16Le : tailOff.toNat + 16 ≤ auxBytes := by
    have h := jnz_ge_of_ult_f h16LeB
    change 16 ≤ (BitVec.setWidth 64 ch.aux_bytes - tailOff).toNat at h
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hauxBvNat]; exact htoLe)),
      hauxBvNat] at h; omega
  let auxBase := certPtr + BitVec.ofNat 64 auxOff
  let progPtr := auxBase + progOff
  let tailPtr := auxBase + tailOff
  have hprogPtrEq : progPtr = certPtr + BitVec.ofNat 64 (auxOff + progOff.toNat) := by
    dsimp only [progPtr, auxBase]; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have htailPtrEq : tailPtr = certPtr + BitVec.ofNat 64 (auxOff + tailOff.toNat) := by
    dsimp only [tailPtr, auxBase]; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  jzr herr0M, _hpptrNe0B
  obtain ⟨_, h16Len, F16, hmTail16, _⟩ := cert_slice_mem htailPtrEq
    (len := 16) (by omega) (by omega) hmCert0
  have htail16Fit : tailPtr.toNat + 16 < 2 ^ 64 := by
    rw [htailPtrEq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  c0call hAux32; refine ⟨tailPtr, _, 0, F16, (BitVec.add_zero tailPtr).symm,
    by rw [h16Len]; exact htail16Fit, by rw [h16Len]; decide, hmTail16, ?_⟩
  c0call hAux32; refine ⟨tailPtr, _, 0, F16, (BitVec.add_zero tailPtr).symm,
    by rw [h16Len]; exact htail16Fit, by rw [h16Len]; decide, hmTail16, ?_⟩
  c0call hAux32; refine ⟨tailPtr, _, 0, F16, (BitVec.add_zero tailPtr).symm,
    by rw [h16Len]; exact htail16Fit, by rw [h16Len]; decide, hmTail16, ?_⟩
  c0call hAux32; refine ⟨tailPtr, _, 0, F16, (BitVec.add_zero tailPtr).symm,
    by rw [h16Len]; exact htail16Fit, by rw [h16Len]; decide, hmTail16, ?_⟩
  let tail16 := sliceBytes cert (auxOff + tailOff.toNat) 16
  let nvmBv := auxRd32 tail16 (0 + (0 : Val i64).toNat)
  let ntmBv := auxRd32 tail16 (0 + (4 : Val i64).toNat)
  let lratOff := auxRd32 tail16 (0 + (8 : Val i64).toNat)
  let lratLen := auxRd32 tail16 (0 + (12 : Val i64).toNat)
  jzr herr0M, hnvmMaxB
  have hnvmMax : nvmBv.toNat ≤ 0x04000000 := jnz_ge_of_ult_f hnvmMaxB
  c0s; refine wp_load_state_u32 108 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_total_nodes ?_
  jzr herr0M, hntmLeB
  have hntm32 : ntmBv.toNat < 2 ^ 32 := auxRd32_lt _ _
  jzr herr0M, htailFitB
  have htailBytesLe : 16 + 4 * nvmBv.toNat + 4 * ntmBv.toNat ≤ auxBytes - tailOff.toNat := by
    have := jnz_ge_of_ult_f htailFitB
    have hsum : (nvmBv + ntmBv).toNat = nvmBv.toNat + ntmBv.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hmul : ((nvmBv + ntmBv) * (4 : Val i64)).toNat = 4 * (nvmBv.toNat + ntmBv.toNat) := by
      rw [BitVec.toNat_mul, hsum, show (4 : Val i64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have h16 : ((16 : Val i64) + (nvmBv + ntmBv) * (4 : Val i64)).toNat =
        16 + 4 * nvmBv.toNat + 4 * ntmBv.toNat := by
      rw [BitVec.toNat_add, show (16 : Val i64).toNat = 16 from rfl, hmul,
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [h16, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hauxBvNat]; exact htoLe)),
      hauxBvNat] at this; exact this
  jzr herr0M, hloLeB
  have hloLe : lratOff.toNat ≤ auxBytes := by
    have := jnz_ge_of_ult_f hloLeB; rwa [hauxBvNat] at this
  jzr herr0M, hllLeB
  have hlratBound : auxOff + lratOff.toNat + lratLen.toNat ≤ cert.length := by
    have h := jnz_ge_of_ult_f hllLeB
    change lratLen.toNat ≤ (BitVec.setWidth 64 ch.aux_bytes - lratOff).toNat at h
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hauxBvNat]; exact hloLe)),
      hauxBvNat] at h; omega
  let tailLen := 16 + 4 * nvmBv.toNat + 4 * ntmBv.toNat
  let progBytes := sliceBytes cert (auxOff + progOff.toNat) progLen.toNat
  let tailBytes := sliceBytes cert (auxOff + tailOff.toNat) tailLen
  obtain ⟨_, hprogLenEq, Fprog0, hmProg0, _⟩ := cert_slice_mem hprogPtrEq
    (len := progLen.toNat) (by omega) (by omega) hmCert0
  obtain ⟨_, htailLenEq, Ftail0, hmTail0, _⟩ := cert_slice_mem htailPtrEq
    (len := tailLen) (by omega) (by omega) hmCert0
  -- `bv_validate(prog_ptr, prog_len)`
  c0s; refine wp_call_of_spec _ _ (hValidate _ _ _ _ ?_)
  dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  refine ⟨progBytes, Fprog0, hprogLenEq.symm, hmProg0, fun rVal hrVal => ?_⟩
  cases rVal
  · rw [wp]; dsimp only [Arg.val]; exact ⟨fun h => absurd h (by decide), fun _ => herr0M⟩
  · rw [wp]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    obtain ⟨_, hprogFit, hvBvp⟩ := hrVal.mp rfl
    obtain ⟨vars, cwords, nodes, prog, hp⟩ := validBVP1_parse hvBvp
    have hprog60 : progBytes.length < 2 ^ 60 := by rw [hprogLenEq]; omega
    have htail60 : tailBytes.length < 2 ^ 60 := by rw [htailLenEq]; dsimp only [tailLen]; omega
    have htailFit : tailPtr.toNat + tailBytes.length < 2 ^ 64 := by
      rw [htailPtrEq, htailLenEq, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hrdTail : ∀ off, off + 4 ≤ 16 → auxRd32 tailBytes off = auxRd32 tail16 off := by
      intro off hoff; unfold auxRd32 tailBytes tail16 sliceBytes
      have h1 : ∀ r < 4, ((cert.drop (auxOff + tailOff.toNat)).take tailLen).getD (off + r) 0 =
          ((cert.drop (auxOff + tailOff.toNat)).take 16).getD (off + r) 0 := fun r _ => by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by dsimp only [tailLen]; omega : off + r < tailLen),
          List.getElem?_take_of_lt (by omega : off + r < 16)]
      have h0 := h1 0 (by decide); simp only [Nat.add_zero] at h0
      rw [h0, h1 1 (by decide), h1 2 (by decide), h1 3 (by decide)]
    c0call hLower; refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom,
      c, allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, progBytes, tailBytes,
      vars, cwords, nodes, prog, nvmBv.toNat, ntmBv.toNat, F,
      hstepPtr, hactCopy, hp, hprog60, hprogFit, ⟨Fprog0, hmProg0⟩,
      htailLenEq, htail60, htailFit,
      by rw [hrdTail 0 (by decide)]; rfl, by rw [hrdTail 4 (by decide)]; rfl,
      ⟨Ftail0, hmTail0⟩, hm, fun rcLv hrcLv hrootOk => ?_⟩
    jzr herr0M, hrcLvNeB
    have hrootEv := hrootOk (hrcLv.resolve_left (jnz_ne hrcLvNeB))
    have hprogAux : sliceBytes c.aux progOff.toNat progLen.toNat = progBytes := by
      rcases cert_aux_eq_drop_take hctx.2.2.1 with ⟨_, _, hauxEqSlice⟩
      rw [← hauxEqSlice]; dsimp only [progBytes, auxOff]
      simp only [sliceBytes, List.drop_take, List.drop_drop, List.take_take]
      rw [Nat.min_eq_left (by omega)]
    -- Load `st->scratch_off` (`offset 72`) and `st->work_len` (`offset 40`)
    c0s; refine wp_load_state_u64 72 hmSt0 (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_scratch_off ?_
    c0s; refine wp_load_state_u64 40 hmSt0 (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_work_len ?_
    c0s; refine wp_load_state_u64 72 hmSt0 (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_scratch_off ?_
    rw [hstScr, hstWLen]
    let scrPtr := workPtr + BitVec.ofNat 64 wl.scratchOff
    have hremNat : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat = remScr := by
      dsimp only [remScr]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hscrOffLe)),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine art_wp_join_grp_mem (ts := [i64])
      (fun (wcap, ()) => wcap.toNat ≤ remScr ∧ wcap.toNat ≤ 0x80000000)
      (fun ⟨wcap, ⟨⟩⟩ ⟨hwcapRem, hwcapMax⟩ => ?_)
      (fun _ hJcap => by
        c0s; refine wp_jnz_split'
          (fun hgtB => by
            c0fg; refine hJcap (0x80000000#64, ()) ⟨?_, Nat.le_refl _⟩
            have h := jnz_lt_of_ult_t hgtB; dsimp only [lift2, Arg.val] at h; rw [hremNat] at h
            exact Nat.le_of_lt h)
          (fun hleB => by
            c0fg; refine hJcap (_, ())
              ⟨by dsimp only [lift2, Arg.val]; rw [hremNat]; exact Nat.le_refl _, ?_⟩
            exact jnz_ge_of_ult_f hleB))
    have hscrFitRem : scrPtr.toNat + remScr < 2 ^ 64 := by
      dsimp only [scrPtr, remScr]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hspSw := region_split_eq (a := scrPtr) (n1 := wcap.toNat) (n2 := remScr - wcap.toNat)
      (n := remScr) (by omega) (by omega)
    let Rws := bytes workPtr ws.state.toBytes ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark
    let Rrest := region (scrPtr + BitVec.ofNat 64 wcap.toNat) (remScr - wcap.toNat) ⋆
      Rws ⋆ bytes in0Ptr in0 ⋆ F
    have hmCertSw : ((bytes certPtr cert ⋆ Rrest) ⋆ region scrPtr wcap.toNat) m := by
      have h1 := hm; rw [cpcWorkAt_art_eq, hspSw] at h1
      dsimp only [scrPtr, Rrest, Rws]; framecalc using h1
    have hToInv : ∀ m', (region scrPtr wcap.toNat ⋆ bytes certPtr cert ⋆ Rrest) m' → InvMem m' := by
      intro m' hm'
      let pTail := scrPtr + BitVec.ofNat 64 wcap.toNat
      have h1 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          (Rws ⋆ (region scrPtr wcap.toNat ⋆ region pTail (remScr - wcap.toNat))) ⋆ F) m' := by
        dsimp only [pTail]; dsimp only [Rrest] at hm'; framecalc using hm'
      dsimp only [pTail] at h1; rw [← hspSw] at h1
      dsimp only [InvMem]; rw [cpcWorkAt_art_eq]
      dsimp only [scrPtr, Rws] at h1; framecalc using h1
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hmCertSw
    obtain ⟨_, _, Fprog, hmProg1, hjoinProg1⟩ := cert_slice_mem hprogPtrEq
      (len := progLen.toNat) (by omega) (by omega) hm1
    have hmProgSw : (bytes progPtr progBytes ⋆ region scrPtr wcap.toNat ⋆ Fprog) m := by
      have h1 := sep_iff.mpr ⟨m1, m2, hu, hd, hmProg1, hm2⟩
      dsimp only [progBytes]; framecalc using h1
    exact cpc_check_sub_art_blast_wp Γ hInit hEval hCoi hDimacs hLrat hp hprogFit hcertFit rfl
      hlratBound (by change scrPtr.toNat + wcap.toNat < 2 ^ 64; omega) hwcapMax
      hjoinProg1 hmProgSw
      (fun m' hm' => herr0 m' (hToInv m' hm'))
      (fun m' hm' hunsat => hQ 1#64 m' (Or.inr rfl) (hToInv m' hm') fun _ =>
        ⟨hopcArt, hsFl0, ⟨progOff.toNat, progLen.toNat⟩, prog, hargsEq,
         by rw [hprogAux]; exact hp.parse_eq, hunsat,
         fun bval ival holds hHom hprems hnotConcl =>
           ⟨_, hrootEv bval ival holds hHom hprems hnotConcl⟩⟩)

/-! ## 4. `cpcSubArt_tableImpl` (`30` Functions) & `#assert_std3` Audits -/

public section

/-- All `30` functions of `cpc_sub_art_fns` satisfy `subArtSpecs` (`<= std3`). -/
theorem cpcSubArt_tableImpl (Γ : Env) (hAgree : AgreesSharedSubs Γ)
    (hV : Γ.Sat Spec.Validate.specs) (hR : Γ.Sat rulesSpecs) (hC : Γ.Sat subCcLfkSpecs)
    (hArt : Γ.Sat subArtSpecs) :
    TableImpl Γ cpc_sub_art_fns subArtSpecs := by
  have hRd32 := has_cpc_rd_u32 hV
  have hRd64 := has_cpc_rd_u64 hV
  have hAddr := has_cpc_node_addr hV
  have hSpack := has_cpc_node_spack hV
  have hNat := has_cpc_node_nat_lit hV
  have hPool := has_cpc_node_pool_base hR
  have hAux32 := has_cpc_aux_rd32 hC
  have hAuxOff := has_cpc_cert_aux_off hC
  have hLitB := has_cpc_node_lit_base hC
  have h0  := has_cpc_bvp_node_off hArt
  have h1  := has_cpc_bvp_get_arg hArt
  have h2  := has_cpc_bvp_match_l hArt
  have h3  := has_cpc_bvp_match_r hArt
  have h4  := has_cpc_bvp_match_un hArt
  have h5  := has_cpc_bvp_match_bin hArt
  have h6  := has_cpc_bvp_check_u32_const hArt
  have h7  := has_cpc_bvp_check_const_special hArt
  have h8  := has_cpc_art_limb_word32 hArt
  have h9  := has_cpc_bvp_check_limbs_const hArt
  have h10 := has_cpc_bvp_check_neg hArt
  have h11 := has_cpc_bvp_check_ext hArt
  have h12 := has_cpc_bvp_check_is_zero hArt
  have h13 := has_cpc_bvp_check_fold hArt
  have h14 := has_cpc_bvp_check_int_proj hArt
  have h15 := has_cpc_bvp_check_bv_simple hArt
  have h16 := has_cpc_bvp_check_bv_ext hArt
  have h17 := has_cpc_bvp_check_int_slt hArt
  have h18 := has_cpc_bvp_check_int_cmp hArt
  have h19 := has_cpc_bvp_check_bool_core hArt
  have h20 := has_cpc_bvp_check_bv_slt_node hArt
  have h21 := has_cpc_bvp_check_bv_pred hArt
  have h22 := has_cpc_bvp_check_sdiv_branch hArt
  have h23 := has_cpc_bvp_check_smod_branch hArt
  have h24 := has_cpc_bvp_check_signed_div_conj hArt
  have h25 := has_cpc_bvp_extract_def_z hArt
  have h26 := has_cpc_bvp_check_def_conj hArt
  have h27 := has_cpc_bvp_justify_conj hArt
  have h28 := has_cpc_bv_lower_verify hArt
  exact
    ⟨SpecEntry.Impl.of (cpc_bvp_node_off_wp Γ hAux32),
     SpecEntry.Impl.of (cpc_bvp_get_arg_wp Γ hAux32 h0),
     SpecEntry.Impl.of (cpc_bvp_match_l_wp Γ h1),
     SpecEntry.Impl.of (cpc_bvp_match_r_wp Γ h1),
     SpecEntry.Impl.of (cpc_bvp_match_un_wp Γ h1),
     SpecEntry.Impl.of (cpc_bvp_match_bin_wp Γ h2),
     SpecEntry.Impl.of (cpc_bvp_check_u32_const_wp Γ hAux32 h1),
     SpecEntry.Impl.of (cpc_bvp_check_const_special_wp Γ h1 h6),
     SpecEntry.Impl.of (cpc_art_limb_word32_wp Γ hRd64),
     SpecEntry.Impl.of (cpc_bvp_check_limbs_const_wp Γ hAux32 h1 h8),
     SpecEntry.Impl.of (cpc_bvp_check_neg_wp Γ h1 h4 h6),
     SpecEntry.Impl.of (cpc_bvp_check_ext_wp Γ h3 h5 h6),
     SpecEntry.Impl.of (cpc_bvp_check_is_zero_wp Γ h1 h2 h10),
     SpecEntry.Impl.of (cpc_bvp_check_fold_wp Γ hRd32 hAddr hSpack hPool hAux32 h3),
     SpecEntry.Impl.of (cpc_bvp_check_int_proj_wp Γ hAddr hSpack hLitB hAux32 h1 h5 h6 h9 h10 h11),
     SpecEntry.Impl.of (cpc_bvp_check_bv_simple_wp Γ hAddr hSpack hLitB hAux32 h1 h2 h4 h5 h9 h10),
     SpecEntry.Impl.of (cpc_bvp_check_bv_ext_wp Γ hRd32 hAddr hSpack hNat hPool hAux32
       h1 h2 h3 h5 h11 h12 h13 h14),
     SpecEntry.Impl.of (cpc_bvp_check_int_slt_wp Γ hAux32 h0 h1 h7 h14),
     SpecEntry.Impl.of (cpc_bvp_check_int_cmp_wp Γ hAddr hAux32 h0 h1 h14 h17),
     SpecEntry.Impl.of (cpc_bvp_check_bool_core_wp Γ hRd32 hAddr hSpack hPool hAux32
       h1 h3 h4 h5 h13 h18),
     SpecEntry.Impl.of (cpc_bvp_check_bv_slt_node_wp Γ h1 h2 h7),
     SpecEntry.Impl.of (cpc_bvp_check_bv_pred_wp Γ hAddr hSpack hAux32 h1 h2 h3 h5 h6 h7 h10 h11
       h20),
     SpecEntry.Impl.of (cpc_bvp_check_sdiv_branch_wp Γ h1 h2 h5 h6 h7 h10),
     SpecEntry.Impl.of (cpc_bvp_check_smod_branch_wp Γ h1 h2 h5 h6 h10),
     SpecEntry.Impl.of (cpc_bvp_check_signed_div_conj_wp Γ h1 h2 h5 h10 h22 h23),
     SpecEntry.Impl.of (cpc_bvp_extract_def_z_wp Γ h1 h3),
     SpecEntry.Impl.of (cpc_bvp_check_def_conj_wp Γ hRd32 hAddr hSpack hPool hAux32
       h0 h1 h4 h5 h22 h24 h25),
     SpecEntry.Impl.of (cpc_bvp_justify_conj_wp Γ hRd32 hAux32 h4 h26),
     SpecEntry.Impl.of (cpc_bv_lower_verify_wp Γ hSpack hAux32 h1 h15 h16 h19 h21 h27),
     SpecEntry.Impl.of (cpc_check_sub_art_wp Γ hAgree hAuxOff hRd32 hAux32 h28),
     trivial⟩

#assert_std3 cpc_bv_lower_verify_wp
#assert_std3 cpc_check_sub_art_wp
#assert_std3 cpcSubArt_tableImpl

end -- public section

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
