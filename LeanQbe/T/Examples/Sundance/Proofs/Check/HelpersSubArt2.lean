/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.SubArt
public import LeanQbe.T.Examples.Sundance.Spec.Check.sc_check_sub_art
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubArt2a
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersValidate5
public import LeanQbe.T.Examples.LratBytes.Proofs.Prog
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.SubLink
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.CheckSound
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Sundance `StepOp.subArt` (`0x0088`) Top-Level WP Proofs & Closed Standalone Certificate

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` bumps) the final two functions in `Check/SubArt.lean` and assembles the
closed standalone `ModuleOk` certificate:
- `26`: `sc_bv_lower_verify` (`scBvLowerVerifySpec`)
- `27`: `sc_check_sub_art` (`scCheckSubArtSpec`)
- `subArt_tableImpl`, `subArtStandaloneEnv`, `subArtStandaloneModule_ok`
- `subArtUnit`, `subArtInterpReal`, and `#assert_std3` audits.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.Sat Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.RegionBytes LeanQbe.T.Frontend.C0
open LeanQbe.T.Native LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.SubArt
open LeanQbe.T.Examples.Sundance.Proofs.Lib

public section

private structure HideQ2 (P : Prop) : Prop where
  val : P

/-! ## 1. Pure & Memory Helpers for `sc_bv_lower_verify` and `sc_check_sub_art` -/

private theorem bvp_root_eval_true {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {assign : BVExpr.Assignment}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (h : BvpEvalBool nodes assign (u32At progBytes 5) True) :
    prog.eval assign = true := by
  obtain ⟨e, he, hiff⟩ := h
  rw [hp.root_get, Option.some.injEq] at he
  cases he; exact hiff.mpr trivial

private theorem bvp_gate_and_step {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {assign : BVExpr.Assignment}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {cur lhs rhs : Nat}
    (hL : cur < u32At progBytes 3) (hO : bvpNodeField progBytes cur 0 = opGateAnd)
    (hW : bvpNodeField progBytes cur 1 = 1)
    (hA : bvpNodeField progBytes cur 2 = lhs) (hB : bvpNodeField progBytes cur 3 = rhs)
    (hr : BvpEvalBool nodes assign rhs True) (hl : BvpEvalBool nodes assign lhs True) :
    BvpEvalBool nodes assign cur True := by
  have hg := (bvpEvalBool_gate hp hL hO hW hA hB hl hr).1 rfl
  exact bvpEvalBool_iff_congr hg ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩

private theorem subArt_route_ok {opc flags : UInt16}
    (ho : opc.toNat = 0x0088) (hf : flags.toNat = 0) :
    opc = StepOp.subArt.toUInt16 ∧ routeAuxSubKind opc flags = some .bvp1_32 := by
  have ho' : opc = 0x0088 := u16_eq_of_toNat (by simpa using ho)
  have hf' : flags = 0 := u16_eq_of_toNat (by simpa using hf)
  subst ho' hf'; exact ⟨rfl, rfl⟩

private theorem subArt_args_ok {step : DecodedStep} {po pl : UInt32}
    (hf : step.hdr.flags = 0) (hna : step.args.size = 2)
    (h0 : step.args[0]? = some po) (h1 : step.args[1]? = some pl) :
    step.subArtArgs? = some ⟨po.toNat, pl.toNat⟩ := by
  unfold DecodedStep.subArtArgs?
  simp only [hna, ↓reduceDIte, hf, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
  have hp0 : step.args[0]'(by omega) = po := by
    rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at h0; exact h0
  have hp1 : step.args[1]'(by omega) = pl := by
    rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at h1; exact h1
  rw [hp0, hp1]

private theorem bv64_ptr_add_ofNat2 (base a b : BitVec 64) {an : Nat} (ha : a.toNat = an) :
    base + BitVec.ofNat 64 an + BitVec.ofNat 64 b.toNat = base + a + b := by
  have haE : BitVec.ofNat 64 an = a := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, ← ha, Nat.mod_eq_of_lt a.isLt])
  have hbE : BitVec.ofNat 64 b.toNat = b := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt])
  rw [haE, hbE]

private theorem cert_split_pref_prog_tail {certPtr auxBase progOff tailOff : BitVec 64}
    {certBytes : List UInt8} {auxOff progLen tailLen : Nat}
    (haux : auxBase.toNat = auxOff)
    (hp : auxOff + progOff.toNat + progLen ≤ certBytes.length)
    (ht : auxOff + tailOff.toNat + tailLen ≤ certBytes.length)
    (hdisj : progOff.toNat + progLen ≤ tailOff.toNat)
    (hfit : certBytes.length < 2 ^ 60) :
    ∃ F : Mem 64 → Prop,
      bytes certPtr certBytes =
        (bytes certPtr (certBytes.take auxOff) ⋆
         bytes (certPtr + auxBase + progOff)
           (sliceBytes certBytes (auxOff + progOff.toNat) progLen) ⋆
         bytes (certPtr + auxBase + tailOff)
           (sliceBytes certBytes (auxOff + tailOff.toNat) tailLen) ⋆
         F) := by
  have hauxLe : auxOff ≤ certBytes.length := by omega
  have hsp0 : bytes certPtr certBytes =
      (bytes certPtr (certBytes.take auxOff) ⋆
       bytes (certPtr + BitVec.ofNat 64 auxOff) (certBytes.drop auxOff)) := by
    have h := bytes_split_sliceBytes certPtr certBytes 0 auxOff (by omega) (by omega)
    have h0 : certPtr + BitVec.ofNat 64 0 = certPtr := by bv_omega
    have hsl0 : sliceBytes certBytes 0 auxOff = certBytes.take auxOff := rfl
    have hnil : bytes certPtr (certBytes.take 0) = emp := by
      simp only [List.take_zero]; exact bytes_nil certPtr
    rw [h0, hsl0, Nat.zero_add, hnil] at h
    funext m; apply propext; rw [h]
    exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩
  have hdropL : (certBytes.drop auxOff).length = certBytes.length - auxOff := List.length_drop
  obtain ⟨F0, hsp2⟩ := bytes_split_two_disjoint (certPtr + BitVec.ofNat 64 auxOff)
    (certBytes.drop auxOff) progOff.toNat progLen tailOff.toNat tailLen
    (by omega) (by omega) (Or.inl hdisj) (by omega)
  have hptrP := bv64_ptr_add_ofNat2 certPtr auxBase progOff haux
  have hptrT := bv64_ptr_add_ofNat2 certPtr auxBase tailOff haux
  have hslP : sliceBytes (certBytes.drop auxOff) progOff.toNat progLen =
      sliceBytes certBytes (auxOff + progOff.toNat) progLen := by
    simp only [sliceBytes, List.drop_drop]
  have hslT : sliceBytes (certBytes.drop auxOff) tailOff.toNat tailLen =
      sliceBytes certBytes (auxOff + tailOff.toNat) tailLen := by
    simp only [sliceBytes, List.drop_drop]
  rw [hptrP, hptrT, hslP, hslT] at hsp2
  refine ⟨F0, ?_⟩
  funext m; apply propext; rw [hsp0, hsp2]
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

private theorem cert_split_lrat {certPtr auxBase lratOff : BitVec 64}
    {certBytes : List UInt8} {auxOff lratLen : Nat}
    (haux : auxBase.toNat = auxOff)
    (hl : auxOff + lratOff.toNat + lratLen ≤ certBytes.length)
    (hfit : certBytes.length < 2 ^ 60) :
    ∃ F : Mem 64 → Prop,
      bytes certPtr certBytes =
        (bytes (certPtr + auxBase + lratOff)
           (sliceBytes certBytes (auxOff + lratOff.toNat) lratLen) ⋆ F) := by
  have h := bytes_split_sliceBytes certPtr certBytes (auxOff + lratOff.toNat) lratLen hl (by omega)
  have hptr : certPtr + BitVec.ofNat 64 (auxOff + lratOff.toNat) = certPtr + auxBase + lratOff := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, bv64_ptr_add_ofNat2 certPtr auxBase lratOff haux]
  rw [hptr] at h
  exact ⟨_, h⟩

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
    (hap : hdr.aig_ptr = cfg.aig_ptr) (hmp : hdr.marks_ptr = marksPtr)
    (hmp_eq : marksPtr = cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr.aig_len.toNat))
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
    (hwb : wb' = wb) (hap : hdr.aig_ptr = ap) (hmp : hdr.marks_ptr = mp)
    (hmlen : ms.length = len)
    (hm : (bvHdrMem wb' hdr ⋆ array64 hdr.aig_ptr au ⋆ bytes hdr.marks_ptr ms ⋆
      (region (wb + 128) (ap.toNat - (wb.toNat + 128)) ⋆
        region (mp + BitVec.ofNat 64 len) (wb.toNat + av - (mp.toNat + len)) ⋆ R')) m) :
    (bvCoiMem wb ap mp av hdr au ms ⋆ R') m := by
  framecalc using hm

section SubArtHdrRegion
attribute [local framecalc →] bvHdrMem_to_region

private theorem subArt_lrat_pre_fc {wb ds : BitVec 64} {hdr : BVHdrState}
    {dbs : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (h128 : wb.toNat + 128 ≤ ds.toNat) (hk : (ds - wb).toNat = ds.toNat - wb.toNat)
    (hm : (bvHdrMem wb hdr ⋆ region (wb + 128) (ds.toNat - (wb.toNat + 128)) ⋆
      bytes ds dbs ⋆ R') m) :
    (bytes ds dbs ⋆ region wb (ds - wb).toNat ⋆ R') m := by
  framecalc using hm

private theorem subArt_dimacs_fail_fc {workPtr wb workCap : BitVec 64} {hdr : BVHdrState}
    {avail padNat : Nat} {R' : Mem 64 → Prop} {m : Mem 64}
    (hwb : wb = workPtr + BitVec.ofNat 64 padNat)
    (h128 : 128 ≤ avail) (hfit : wb.toNat + avail < 2 ^ 64)
    (hpad : padNat ≤ workCap.toNat) (hav : avail = workCap.toNat - padNat)
    (hm : (bvHdrMem wb hdr ⋆ region (wb + 128) (avail - 128) ⋆
      (region workPtr padNat ⋆ R')) m) :
    (region workPtr workCap.toNat ⋆ R') m := by
  framecalc using hm

end SubArtHdrRegion

private theorem subArt_lrat_post_fc {wb ds workPtr workCap : BitVec 64} {avail padNat : Nat}
    {dbs : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (hwb : wb = workPtr + BitVec.ofNat 64 padNat)
    (hdend : ds.toNat + dbs.length = wb.toNat + avail)
    (hk : (ds - wb).toNat = ds.toNat - wb.toNat)
    (hds_ge : wb.toNat ≤ ds.toNat) (hwc_fit : wb.toNat + avail < 2 ^ 64)
    (hpad : padNat ≤ workCap.toNat) (hav : avail = workCap.toNat - padNat)
    (hm : (bytes ds dbs ⋆ region wb (ds - wb).toNat ⋆ (region workPtr padNat ⋆ R')) m) :
    (region workPtr workCap.toNat ⋆ R') m := by
  framecalc using hm

private theorem subArt_region_merge {workPtr wb workCap : BitVec 64} {avail padNat : Nat}
    {R' : Mem 64 → Prop} {m : Mem 64}
    (hwb : wb = workPtr + BitVec.ofNat 64 padNat)
    (_hfit : wb.toNat + avail < 2 ^ 64)
    (hpad : padNat ≤ workCap.toNat) (hav : avail = workCap.toNat - padNat)
    (hm : (region wb avail ⋆ (region workPtr padNat ⋆ R')) m) :
    (region workPtr workCap.toNat ⋆ R') m := by
  framecalc using hm

private theorem subArt_pad_bv (workPtr : BitVec 64) :
    (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64))) &&& (7 : BitVec 64)) =
      BitVec.ofNat 64 ((8 - workPtr.toNat % 8) % 8) := by
  have hm : (workPtr &&& (7 : BitVec 64)).toNat = workPtr.toNat % 8 := by
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 7 from rfl]
    simpa using Nat.and_two_pow_sub_one_eq_mod workPtr.toNat 3
  have hle : workPtr &&& (7 : BitVec 64) ≤ (8 : BitVec 64) := by
    apply BitVec.le_def.mpr; rw [hm, show (8 : BitVec 64).toNat = 8 from rfl]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub_of_le hle, hm,
    show (7 : BitVec 64).toNat = 7 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  simpa using Nat.and_two_pow_sub_one_eq_mod (8 - workPtr.toNat % 8) 3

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

private theorem wp_call_check_prob_typed {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    {probPtr upto : BitVec 64} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ProbTypedUpTo prob upto.toNat) → wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_check_prob_typed"
      (Arg.var probPtr, Arg.var upto, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (probPtr, upto, ()) m _ X ⟨prob, probBytes, R, hm, hprob, hwf, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_call_align8 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_align8" scAlign8Spec) {n : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (scAlign8Bv n, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "sc_align8" (Arg.var n, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X, hFn (n, ()) m _ X hk,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_call_certSec_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    {certPtr sec : BitVec 64} {certBytes : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes certPtr certBytes ⋆ R) m) (h64 : 64 ≤ certBytes.length)
    (h60 : certBytes.length < 2 ^ 60)
    (hk : ∀ r, r = BitVec.ofNat 64 (certSecOff (certHdrFromBs certBytes).layout sec.toNat) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_cert_section_off"
      (Arg.var certPtr, Arg.imm sec, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (certPtr, sec, ()) m _ X ⟨certBytes, R, hm, h64, h60, hk _ rfl⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_call_findStep {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFn : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    {certPtr stepOff stepWords targetIdx : BitVec 64} {certBytes : List UInt8}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes certPtr certBytes ⋆ R) m)
    (hsw32 : stepWords.toNat < 2 ^ 32)
    (hb : stepOff.toNat + 4 * stepWords.toNat ≤ certBytes.length)
    (h60 : certBytes.length < 2 ^ 60)
    (hk : ∀ r : BitVec 64,
      (r ≠ 0#64 → ∃ pos, pos = stepWordOff certBytes stepOff.toNat targetIdx.toNat ∧
        pos + 4 ≤ stepWords.toNat ∧ r = BitVec.ofNat 64 (stepOff.toNat + 4 * pos)) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "sc_find_step_off"
      (Arg.var certPtr, Arg.var stepOff, Arg.var stepWords, Arg.var targetIdx, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFn (certPtr, stepOff, stepWords, targetIdx, ()) m _ X
      ⟨certBytes, R, hm, hb, hsw32, h60, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_let_add_iv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.imm a, Arg.var b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_let_sub_iv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (Arg.imm a, Arg.var b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_let_cmp_ugt_vv_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eF : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hF : a.toNat ≤ b.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) eF) m := by
  sym => fsteps_nogrp; tactic => exact hF (by omega)

private theorem wp_let_cmp_ugt_iv_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eF : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hF : a.toNat ≤ b.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.imm a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) eF) m := by
  sym => fsteps_nogrp; tactic => exact hF (by omega)

private theorem wp_let_cmp_ult_vv_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eF : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hF : b.toNat ≤ a.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) eF) m := by
  sym => fsteps_nogrp; tactic => exact hF (by omega)

/-! ## 2. `sc_bv_lower_verify_wp` (`26`) -/

theorem sc_bv_lower_verify_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hGet : Γ.Has "sc_bvp_get_arg" scBvpGetArgSpec)
    (hBvS : Γ.Has "sc_bvp_check_bv_simple" scBvpCheckBvSimpleSpec)
    (hBvE : Γ.Has "sc_bvp_check_bv_ext" scBvpCheckBvExtSpec)
    (hBC : Γ.Has "sc_bvp_check_bool_core" scBvpCheckBoolCoreSpec)
    (hBvP : Γ.Has "sc_bvp_check_bv_pred" scBvpCheckBvPredSpec)
    (hJust : Γ.Has "sc_bvp_justify_conj" scBvpJustifyConjSpec) :
    ∀ xs m Q X, scBvLowerVerifySpec xs m Q X →
      Func.wp Γ sc_bv_lower_verify_body xs m Q X := by
  rintro ⟨statePtr, soff, progPtr, tailPtr, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, progBytes, tailBytes, factTerms, stepIdx, step,
     vars, cwords, nodes, prog, nVmap, nTmap, R,
     hst, hprob, hcert, hwf, htyp, hcertWf, hnpn, hstepLt, hstep, hsoff, hftLen,
     hp, h60, htailLen, htail60, hnv, hnt, hm, hQ_raw⟩
  subst hst
  have hQ := HideQ2.mk hQ_raw; clear hQ_raw; unfold Func.wp sc_bv_lower_verify_body
  have hret0 : Q (0#64, ()) mem := hQ.val 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have pv := ProbWireView.of_decode hprob
  obtain ⟨h32, htot, hnv32, hnn32, _⟩ := bvp_valid_bounds hp.valid
  let certPref := certBytes.take cert.hdr.layout.auxOff
  have hmSt : (SundanceStateAt st.workPtr st ⋆ (bytes st.probPtr probBytes ⋆
      bytes st.certPtr certPref ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      bytes progPtr progBytes ⋆ bytes tailPtr tailBytes ⋆ R)) mem := by framecalc using hm
  have hmProb : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.certPtr certPref ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      bytes progPtr progBytes ⋆ bytes tailPtr tailBytes ⋆ R)) mem := by framecalc using hm
  have hmProg : (bytes progPtr progBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.probPtr probBytes ⋆ bytes st.certPtr certPref ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      bytes tailPtr tailBytes ⋆ R)) mem := by framecalc using hm
  have hmTail : (bytes tailPtr tailBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.probPtr probBytes ⋆ bytes st.certPtr certPref ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      bytes progPtr progBytes ⋆ R)) mem := by framecalc using hm
  have hmSplit := tail_split_vmap_tmap htailLen htail60 hmTail
  let vmapBs := sliceBytes tailBytes 16 (4 * nVmap)
  let tmapBs := sliceBytes tailBytes (16 + 4 * nVmap) (4 * nTmap)
  have hvLen : vmapBs.length = 4 * nVmap := by
    unfold vmapBs sliceBytes; simp [List.length_take, List.length_drop, htailLen]; omega
  have htLen : tmapBs.length = 4 * nTmap := by
    unfold tmapBs sliceBytes; simp [List.length_take, List.length_drop, htailLen]
  have hv60 : vmapBs.length < 2 ^ 60 := by rw [hvLen]; omega
  have ht60 : tmapBs.length < 2 ^ 60 := by rw [htLen]; omega
  refine wp_state_load_field0 hmSt (wp_rd32_var hRd32 rfl hmProg h60
    (show (8 : BitVec 64).toNat = 8 from rfl) (by omega) fun nvBv hnvEq =>
    wp_rd32_var hRd32 rfl hmProg h60 (show (12 : BitVec 64).toNat = 12 from rfl) (by omega)
    fun nbnBv hnbnEq => wp_rd32_var hRd32 rfl hmProg h60
    (show (20 : BitVec 64).toNat = 20 from rfl) (by omega) fun rootBv hrootEq =>
    wp_rd32_var hRd32 rfl hmTail htail60 (show (0 : BitVec 64).toNat = 0 from rfl) (by omega)
    fun nvmBv hnvmEq => wp_rd32_var hRd32 rfl hmTail htail60
    (show (4 : BitVec 64).toNat = 4 from rfl) (by omega) fun ntmBv hntmEq => ?_)
  have hnvU : nvBv.toNat = u32At progBytes 2 := by rw [hnvEq, ← u32At_eq_rd32Bs progBytes 2]
  have hnbnU : nbnBv.toNat = u32At progBytes 3 := by rw [hnbnEq, ← u32At_eq_rd32Bs progBytes 3]
  have hrootU : rootBv.toNat = u32At progBytes 5 := by rw [hrootEq, ← u32At_eq_rd32Bs progBytes 5]
  rw [hnv] at hnvmEq; rw [hnt] at hntmEq
  refine wp_let_cmp_ne_ret0 hret0 fun hvmEqNv => wp_state_load_field (idx := 6) rfl (by decide)
    rfl hmSt (wp_let_cmp_ugt_vv_ret0 hret0 fun hntLeNpn => ?_)
  have hnVmapEq : nVmap = u32At progBytes 2 := by
    have := congrArg BitVec.toNat hvmEqNv; rw [hnvmEq, hnvU] at this; exact this
  have hntLe : nTmap ≤ prob.nodes.size := by rw [← hnpn, ← hntmEq]; exact hntLeNpn
  have hnvmBv : nvmBv = BitVec.ofNat 64 nVmap :=
    BitVec.eq_of_toNat_eq (by rw [hnvmEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hmVmap : (bytes (tailPtr + (16 : BitVec 64)) vmapBs ⋆
      (bytes (tailPtr + (16 : BitVec 64) + nvmBv * (4 : BitVec 64)) tmapBs ⋆
      bytes tailPtr (tailBytes.take 16) ⋆ SundanceStateAt st.workPtr st ⋆
      bytes st.probPtr probBytes ⋆ bytes st.certPtr certPref ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      bytes progPtr progBytes ⋆ R)) mem := by rw [hnvmBv]; framecalc using hmSplit
  have hmTmap : (bytes (tailPtr + (16 : BitVec 64) + nvmBv * (4 : BitVec 64)) tmapBs ⋆
      (bytes (tailPtr + (16 : BitVec 64)) vmapBs ⋆ bytes tailPtr (tailBytes.take 16) ⋆
      SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certPref ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      bytes progPtr progBytes ⋆ R)) mem := by rw [hnvmBv]; framecalc using hmSplit
  have hmCheck4 : (bytes st.probPtr probBytes ⋆ bytes progPtr progBytes ⋆
      bytes (tailPtr + (16 : BitVec 64) + nvmBv * (4 : BitVec 64)) tmapBs ⋆
      bytes (tailPtr + (16 : BitVec 64)) vmapBs ⋆
      (bytes tailPtr (tailBytes.take 16) ⋆ SundanceStateAt st.workPtr st ⋆
      bytes st.certPtr certPref ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R))
      mem := by rw [hnvmBv]; framecalc using hmSplit
  have hmCheck3 : (bytes st.probPtr probBytes ⋆ bytes progPtr progBytes ⋆
      bytes (tailPtr + (16 : BitVec 64) + nvmBv * (4 : BitVec 64)) tmapBs ⋆
      (bytes (tailPtr + (16 : BitVec 64)) vmapBs ⋆ bytes tailPtr (tailBytes.take 16) ⋆
      SundanceStateAt st.workPtr st ⋆ bytes st.certPtr certPref ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R)) mem := by
    rw [hnvmBv]; framecalc using hmSplit
  refine wp_let_add_vi (wp_let_mul_vi (wp_let_add_vv (wp_probSec_var hProbSec pv hmProb
    (v := prob.hdr.layout.sortOff) rfl (by have := pv.sort_bound; omega) fun sortOff hSortOff =>
    wp_probSec_var hProbSec pv hmProb (v := prob.hdr.layout.nodeOff) rfl
      (by have := pv.node_bound; omega) fun nodeOff hNodeOff => ?_)))
  -- Loop 1: `while (v < n_vars)` building `ArtVmapValid`
  let VInv (v : Nat) : Prop := ∀ j < v,
    u32At progBytes (8 + 2 * j) = j ∧
    let vtid := (rd32Bs vmapBs (4 * j)).toNat
    let vw := u32At progBytes (8 + 2 * j + 1)
    vtid < prob.nodes.size ∧
    ∃ vn : NodeRec, prob.nodes[vtid]? = some vn ∧
    ∃ vsr : SortRec, prob.sorts[vn.sortId.toNat]? = some vsr ∧
      ((vsr.kind = .bv ∧ vsr.a.toNat = vw) ∨ (vsr.kind = .bool ∧ vw = 1))
  refine wp_loop_inv (ts := [i64])
    (fun (vBv, ()) ml => ml = mem ∧ vBv.toNat ≤ nVmap ∧ VInv vBv.toNat)
    (fun (vBv, ()) _ => nVmap - vBv.toNat)
    (by rintro Ji hJi; simp only [wp]
        exact hJi (0#64, ()) mem ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) ?_
  rintro Ji ⟨vBv, ⟨⟩⟩ ml ⟨hml, hvLe, hvInv⟩ ihV; subst hml
  refine wp_let_cmp_ult_split (fun hvLt => ?_) (fun hvGe => ?_)
  · dsimp only at hvLt; rw [hnvU, ← hnVmapEq] at hvLt
    have hvOff8 : ((32 : BitVec 64) + vBv * (8 : BitVec 64)).toNat = 32 + 8 * vBv.toNat := by
      have hm8 : (vBv * (8 : BitVec 64)).toNat = 8 * vBv.toNat := by
        rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [BitVec.toNat_add, hm8, show (32 : BitVec 64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hvOff84 : ((32 : BitVec 64) + vBv * (8 : BitVec 64) + (4 : BitVec 64)).toNat =
        32 + 8 * vBv.toNat + 4 := by
      rw [BitVec.toNat_add, hvOff8, show (4 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hvOff4 : (vBv * (4 : BitVec 64)).toNat = 4 * vBv.toNat := by
      rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    refine wp_let_mul_vi (wp_let_add_iv (wp_rd32_var hRd32 rfl hmProg h60 hvOff8 (by omega)
      fun bvIdx hbvIdx => wp_let_mul_vi (wp_let_add_iv (wp_let_add_vi (wp_rd32_var hRd32 rfl
      hmProg h60 hvOff84 (by omega) fun vw hvw => wp_let_mul_vi (wp_rd32_var hRd32 rfl hmVmap hv60
      hvOff4 (by omega) fun vtid hvtid => wp_let_cmp_ne_ret0 hret0 fun hidxEq =>
      wp_state_load_field (idx := 6) (v := st.nProbNodes) rfl (by decide) rfl hmSt
      (wp_let_cmp_uge_ret0 hret0 fun hvtidLt => ?_)))))))
    have hbvIdxU : u32At progBytes (8 + 2 * vBv.toNat) = vBv.toNat := by
      rw [u32At_eq_rd32Bs progBytes (8 + 2 * vBv.toNat),
        show 4 * (8 + 2 * vBv.toNat) = 32 + 8 * vBv.toNat by omega, ← hbvIdx]
      exact congrArg BitVec.toNat hidxEq
    have hvwU : vw.toNat = u32At progBytes (8 + 2 * vBv.toNat + 1) := by
      rw [hvw, u32At_eq_rd32Bs progBytes (8 + 2 * vBv.toNat + 1),
        show 4 * (8 + 2 * vBv.toNat + 1) = 32 + 8 * vBv.toNat + 4 by omega]
    dsimp only [Arg.val] at hvtidLt; rw [hnpn] at hvtidLt
    obtain ⟨vn, hvn, _, _, _, _, hvsidE⟩ := pv.node_get vtid.toNat hvtidLt
    have hvsidLt : vn.sortId.toNat < prob.sorts.size := (hwf.1.2 _ hvtidLt vn hvn).2.1
    obtain ⟨vsr, hvsr, hvkE, hvaE⟩ := pv.sort_get vn.sortId.toNat hvsidLt
    refine wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb pv.len_lt
      (bv64_nodeField_off (id := vtid.toNat) (off := 12) pv hNodeOff rfl rfl hvtidLt (by decide))
      (by have := pv.node_bound; omega) fun vsid hvsid => wp_let_mul_vi (wp_let_add_vv
      (wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb pv.len_lt
        (bv64_sortField_off (off := 4) pv hSortOff (by rw [← hvsidE] at hvsid; exact hvsid) rfl
          hvsidLt (by decide)) (by have := pv.sort_bound; omega) fun vkind hvkind => ?_))))))
    rw [← hvsidE] at hvsid; rw [← hvkE] at hvkind
    have hv1 : (vBv + (1 : BitVec 64)).toNat = vBv.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    refine wp_join_grp_mem (ts := [])
      (fun () => (vsr.kind = .bv ∧ vsr.a.toNat = vw.toNat) ∨ (vsr.kind = .bool ∧ vw.toNat = 1))
      (fun ⟨⟩ hkindOk => wp_let_add_vi (by
        simp only [wp]
        refine ihV (vBv + (1 : BitVec 64), ()) ml (by dsimp only; rw [hv1]; omega)
          ⟨rfl, by rw [hv1]; omega, fun j hj => ?_⟩
        by_cases hjlt : j < vBv.toNat
        · exact hvInv j hjlt
        · have hjEq : j = vBv.toNat := by omega
          subst hjEq
          refine ⟨hbvIdxU, ?_, vn, ?_, vsr, hvsr, ?_⟩
          · rw [← hvtid]; exact hvtidLt
          · rw [← hvtid]; exact hvn
          · rw [← hvwU]; exact hkindOk))
      (fun Jv hJv => wp_let_cmp_eq_imm_split (fun hkbv => wp_let_mul_vi (wp_let_add_vv
        (wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb pv.len_lt
          (bv64_sortField_off (off := 8) pv hSortOff hvsid rfl hvsidLt (by decide))
          (by have := pv.sort_bound; omega) fun sa hsa => wp_let_cmp_ne_ret0 hret0 fun hsaEq => by
            simp only [wp]; refine hJv () (Or.inl ⟨?_, ?_⟩)
            · have h1 := congrArg BitVec.toNat hkbv; rw [hvkind] at h1
              exact sortKind_eq_bv h1
            · have h1 := congrArg BitVec.toNat hsaEq; rw [hsa, ← hvaE] at h1; exact h1))))
        (fun _ => wp_let_cmp_eq_imm_split (fun hkbo => wp_let_cmp_ne_imm_ret0 hret0 fun hvw1 => by
          simp only [wp]; refine hJv () (Or.inr ⟨?_, ?_⟩)
          · have h1 := congrArg BitVec.toNat hkbo; rw [hvkind] at h1
            exact sortKind_eq_bool h1
          · exact congrArg BitVec.toNat hvw1)
          (fun _ => by simp only [wp]; exact hret0)))
  -- After Loop 1: we have `ArtVmapValid`!
  have hvEqN : vBv.toNat = nVmap := by dsimp only at hvGe; rw [hnvU, ← hnVmapEq] at hvGe; omega
  have hVmapValid : ArtVmapValid prob progBytes vmapBs nVmap :=
    ⟨hnVmapEq, by rw [hvLen]; exact Nat.le_refl _, by rw [← hvEqN]; exact hvInv⟩
  -- Loop 2: `while (i < n_tmap)` building `ArtTmapValid`
  let TInv (k : Nat) : Prop :=
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      ArtTmapValid prob M ρ (mkArtAssign prob M ρ vmapBs nVmap) nodes tmapBs k
  refine wp_loop_inv (ts := [i64])
    (fun (iBv, ()) ml' => ml' = ml ∧ iBv.toNat ≤ nTmap ∧ TInv iBv.toNat)
    (fun (iBv, ()) _ => nTmap - iBv.toNat)
    (by rintro Ji hJi; simp only [wp]
        exact hJi (0#64, ()) ml ⟨rfl, Nat.zero_le _, fun _ _ =>
          ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩) ?_
  rintro Ji ⟨iBv, ⟨⟩⟩ ml' ⟨hml', hiLe, hiInv⟩ ihI; subst hml'
  refine wp_let_cmp_ult_split (fun hiLt => ?_) (fun hiGe => ?_)
  · dsimp only at hiLt; rw [hntmEq] at hiLt
    have hi1 : (iBv + (1 : BitVec 64)).toNat = iBv.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hntLen : 4 * nTmap ≤ tmapBs.length := by rw [htLen]; exact Nat.le_refl _
    refine wp_let_mul_vi (wp_rd32_var hRd32 rfl hmTmap ht60
      (bv64_tmap_off4 (len := tmapBs.length) rfl hiLt hntLen ht60) (by dsimp only; omega)
      fun bn hbn => ?_)
    refine wp_join_grp_mem (ts := [])
      (fun () => rd32Bs tmapBs (4 * iBv.toNat) ≠ 0xFFFFFFFF →
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          BvpNodeMatches prob M ρ (mkArtAssign prob M ρ vmapBs nVmap) nodes iBv.toNat bn.toNat)
      (fun ⟨⟩ hMatch => wp_let_add_vi (by
        simp only [wp]
        refine ihI (iBv + (1 : BitVec 64), ()) ml' (by dsimp only; rw [hi1]; omega)
          ⟨rfl, by rw [hi1]; omega, fun M ρ =>
            ⟨by rw [hi1]; omega, by rw [hi1, htLen]; omega, fun k hk hne => ?_⟩⟩
        by_cases hklt : k < iBv.toNat
        · exact (hiInv M ρ).2.2 k hklt hne
        · have hkEq : k = iBv.toNat := by omega
          subst hkEq; rw [← hbn]; exact hMatch hne M ρ))
      (fun JiNext hJiNext => wp_let_cmp_ne_imm_split (fun hbnNe => ?_) (fun hbnEq => by
        dsimp only [Arg.val] at hbnEq; simp only [wp]; refine hJiNext () fun hne => absurd ?_ hne
        exact u32_eq_of_toNat (by rw [← hbn, hbnEq]; rfl)))
    refine wp_let_cmp_uge_ret0 hret0 fun hbnLt => ?_
    have hiSz : iBv.toNat < prob.nodes.size := by omega
    obtain ⟨n, hn, _, _, _, _, hsidE⟩ := pv.node_get iBv.toNat hiSz
    have hsidLt : n.sortId.toNat < prob.sorts.size := (hwf.1.2 _ hiSz n hn).2.1
    obtain ⟨sr, hsr, hrkE, _⟩ := pv.sort_get n.sortId.toNat hsidLt
    refine wp_let_mul_vi (wp_let_add_vv (wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb pv.len_lt
      (bv64_nodeField_off (id := iBv.toNat) (off := 12) pv hNodeOff rfl rfl hiSz (by decide))
      (by have := pv.node_bound; omega) fun sid hsid => wp_let_mul_vi (wp_let_add_vv
      (wp_let_add_vi (wp_rd32_var hRd32 rfl hmProb pv.len_lt
        (bv64_sortField_off (off := 4) pv hSortOff (by rw [← hsidE] at hsid; exact hsid) rfl
          hsidLt (by decide)) (by have := pv.sort_bound; omega) fun rkind hrkind => ?_))))))
    rw [← hrkE] at hrkind
    let OkInv (p : Tup Val [i64]) : Prop :=
      (p.fst = 0#64 ∨ p.fst = 1#64) ∧ (p.fst = 1#64 →
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          BvpNodeMatches prob M ρ (mkArtAssign prob M ρ vmapBs nVmap) nodes iBv.toNat bn.toNat)
    refine wp_join_grp_mem (ts := [i64]) OkInv
      (fun ⟨ok, ⟨⟩⟩ hOk => wp_let_cmp_eq_imm_ret0 hret0 fun hokNe => by
        simp only [wp]; exact hJiNext () fun _ => hOk.2 (hOk.1.resolve_left hokNe))
      (fun Jok hJok => wp_let_cmp_eq_imm_split (fun hrbv =>
        have hkindBv : sr.kind = .bv := by
          have h1 := congrArg BitVec.toNat hrbv; rw [hrkind] at h1; exact sortKind_eq_bv h1
        wp_bvp_check_bv_simple hBvS rfl rfl hprob hwf htyp hp h60 hVmapValid hiSz hn hsr hkindBv
          (by dsimp only [Arg.val]; rw [htLen]; omega) ht60 hv60 hmCheck4 fun r1 hr1 hok1 =>
        wp_fwd_i64 (P := OkInv) (fun xs hok => hJok xs hok)
          (fun J1 hJ1 => wp_let_cmp_eq_imm_split (fun _ =>
            wp_bvp_check_bv_ext hBvE rfl rfl hprob hwf htyp hp h60 hiSz hn hsr hkindBv
              (by dsimp only [Arg.val]; rw [htLen]; omega) ht60 hmCheck3 fun r2 hr2 hok2 => by
                simp only [wp]; exact hJ1 (r2, ()) ⟨hr2, fun h2 M ρ =>
                  hok2 h2 M ρ (mkArtAssign prob M ρ vmapBs nVmap) (hiInv M ρ)⟩)
            (fun _ => by
              simp only [wp]; exact hJ1 (r1, ()) ⟨hr1, fun h1 M ρ => hok1 h1 M ρ (hiInv M ρ)⟩)))
        (fun _ => wp_fwd_i64 (P := OkInv) (fun xs hok => hJok xs hok)
          (fun J2 hJ2 => wp_let_cmp_eq_imm_split (fun hrbo =>
            have hkindBool : sr.kind = .bool := by
              have h1 := congrArg BitVec.toNat hrbo; rw [hrkind] at h1; exact sortKind_eq_bool h1
            wp_bvp_check_bool_core hBC rfl rfl hprob hwf htyp hp h60 hVmapValid hiSz hn hsr
              hkindBool (by dsimp only [Arg.val]; rw [htLen]; omega) ht60 hv60 hmCheck4
              fun r1 hr1 hok1 =>
            wp_fwd_i64 (P := OkInv) (fun xs hok => hJ2 xs hok)
              (fun J3 hJ3 => wp_let_cmp_eq_imm_split (fun _ =>
                wp_bvp_check_bv_pred hBvP rfl rfl hprob hwf htyp hp h60 hiSz hn hsr hkindBool
                  (by dsimp only [Arg.val]; rw [htLen]; omega) ht60 hmCheck3
                  fun r2 hr2 hok2 => by
                    simp only [wp]; exact hJ3 (r2, ()) ⟨hr2, fun h2 M ρ =>
                      hok2 h2 M ρ (mkArtAssign prob M ρ vmapBs nVmap) (hiInv M ρ)⟩)
                (fun _ => by
                  simp only [wp]
                  exact hJ3 (r1, ()) ⟨hr1, fun h1 M ρ => hok1 h1 M ρ (hiInv M ρ)⟩)))
            (fun _ => by
              simp only [wp]; exact hJ2 (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩))))
  · -- After Loop 2: Loop 3 peeling `GATE_AND` spine from `root`
    have hiEqN : iBv.toNat = nTmap := by dsimp only at hiGe; rw [hntmEq] at hiGe; omega
    have hTmapValid : ∀ (M : Model (probToSig prob)),
        ArtTmapValid prob M (defaultVarEnv M)
          (mkArtAssign prob M (defaultVarEnv M) vmapBs nVmap) nodes tmapBs nTmap :=
      fun M => by rw [← hiEqN]; exact hiInv M (defaultVarEnv M)
    refine wp_let_add_vi ?_
    refine wp_loop_inv (ts := [i64, i64])
      (fun (curBv, budBv, ()) ml'' => ml'' = ml' ∧
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ j < stepIdx,
            let raw := factTerms.getD j 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          let assign := mkArtAssign prob M (defaultVarEnv M) vmapBs nVmap
          BvpEvalBool nodes assign curBv.toNat True →
          BvpEvalBool nodes assign (u32At progBytes 5) True)
      (fun (_, budBv, ()) _ => budBv.toNat)
      (by rintro Jc hJc; simp only [wp]
          exact hJc (rootBv, nbnBv + (1 : BitVec 64), ()) ml'
            ⟨rfl, fun _ _ _ _ h => by rw [← hrootU]; exact h⟩) ?_
    rintro Jc ⟨curBv, budBv, ⟨⟩⟩ ml'' ⟨hml'', hCurImp⟩ ihC; subst hml''
    refine wp_let_cmp_ugt_imm_split (fun hbudPos => ?_) (fun _ => by simp only [wp]; exact hret0)
    have hbudGt0 : 0 < budBv.toNat := by
      dsimp only at hbudPos
      have h0 : (0 : BitVec 64).toNat = 0 := rfl
      omega
    have hbudSub : (budBv - (1 : BitVec 64)).toNat = budBv.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega)),
        show (1 : BitVec 64).toNat = 1 from rfl]
    refine wp_let_sub_vi (wp_let_zext32_imm (wp_bvp_get_arg hGet rfl rfl rfl hp.valid h60 hmProg
      fun lhs hlhs => wp_let_cmp_ne_imm_split (fun hlhsNe => wp_let_zext32_imm
      (wp_bvp_get_arg_exact hGet rfl rfl rfl hp.valid h60 hmProg fun rhs hrhs =>
      wp_bvp_justify_conj hJust rfl rfl hprob hcert hwf htyp hcertWf hstepLt hstep hsoff hftLen
        hp h60 htailLen htail60 hnv hnt hVmapValid hntLe hm fun rc hrc hok =>
        wp_let_cmp_eq_imm_ret0 hret0 fun hrcNe => by
          have hrc1 := hrc.resolve_left hrcNe
          rcases hlhs with rfl | ⟨hCL, hCO, hCW, hCA⟩; · exact absurd rfl hlhsNe
          rcases hrhs with ⟨_, hNot⟩ | ⟨_, _, _, hCB⟩; · exact absurd ⟨hCL, hCO, hCW⟩ hNot
          dsimp only [Arg.val] at hCL hCO hCW hCA hCB
          simp only [wp]
          refine ihC (lhs, budBv - (1 : BitVec 64), ()) ml'' (by dsimp only; rw [hbudSub]; omega)
            ⟨rfl, fun M hpm hfs hnc hLhs => hCurImp M hpm hfs hnc
              (bvp_gate_and_step hp hCL hCO hCW hCA.symm hCB.symm
                (hok hrc1 M hpm hfs hnc (hTmapValid M)) hLhs)⟩))
      (fun _ => wp_bvp_justify_conj hJust rfl rfl hprob hcert hwf htyp hcertWf hstepLt hstep hsoff
        hftLen hp h60 htailLen htail60 hnv hnt hVmapValid hntLe hm fun rc hrc hok => by
        simp only [wp]; refine hQ.val rc hrc fun h1 M hpm hfs hnc =>
          bvp_root_eval_true hp (hCurImp M hpm hfs hnc (hok h1 M hpm hfs hnc (hTmapValid M))))))

/-! ## 3. `sc_check_sub_art_wp` (`27`) -/

private theorem sc_check_sub_art_coi_lrat_wp (Γ : Env)
    (hCoi : Γ.Has "bv_coi_mark" bvCoiMarkSpec)
    (hDimacs : Γ.Has "bv_dimacs_write" bvDimacsWriteSpec)
    (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec)
    {st : SundanceStateView} {cert : SundanceCert}
    {probBytes certBytes progBytes tailBytes lratBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {cfg : BVWorkspaceCfg} {hdr'' : BVHdrState} {g' : Aig}
    {so' lp' : List (BitVec 32)} {aw' : List (BitVec 64)} {marks0 : List UInt8}
    {workPtr workBase progPtr tailPtr auxBase lratOff lratLen marksPtr : BitVec 64}
    {avail padNat litsLen' : Nat} {rootLit : BitVec 32} {R Fcert : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hcfgWb : cfg.work_base = workBase) (hcfgAv : cfg.avail = avail)
    (hwbEq : workBase = workPtr + BitVec.ofNat 64 padNat)
    (hpadLe : padNat ≤ st.subWorkLen.toNat) (havEq : avail = st.subWorkLen.toNat - padNat)
    (hwbFit : workBase.toNat + avail < 2 ^ 64) (hav128 : 128 ≤ avail)
    (hfitC : cfg.work_base.toNat + cfg.avail < 2 ^ 64)
    (hwfG : g'.Wf) (hnumAt : hdr''.num_atoms.toNat = g'.A)
    (haigLenEq : hdr''.aig_len.toNat = g'.A + 1 + g'.nodes.size)
    (haigLeCap : hdr''.aig_len.toNat ≤ cfg.aig_cap)
    (haigBd : hdr''.aig_len.toNat < bvDimacsBound)
    (hawLen : aw'.length = cfg.aig_cap)
    (hwordsM : AigWordsMatch g' aw')
    (hm0Len : marks0.length = hdr''.aig_len.toNat)
    (hdrWb : hdr''.work_base = cfg.work_base)
    (hdrWe : hdr''.work_end = cfg.work_base + BitVec.ofNat 64 cfg.avail)
    (hdrAig : hdr''.aig_ptr = cfg.aig_ptr) (hdrMp : hdr''.marks_ptr = marksPtr)
    (haigNat : cfg.aig_ptr.toNat = cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes)
    (hmpEq : marksPtr = cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr''.aig_len.toNat))
    (hmptrNat : marksPtr.toNat = cfg.aig_ptr.toNat + 8 * hdr''.aig_len.toNat)
    (hwpEq : workPtr = st.workPtr + st.subWorkOff)
    (hmFit : 128 + cfg.atom_bytes + cfg.slice_bytes +
      8 * hdr''.aig_len.toNat + hdr''.aig_len.toNat ≤ cfg.avail)
    (hrootIdx : hdr''.root_node.toNat = u32At progBytes 5)
    (hrootDef : rootLit = so'.getD hdr''.root_node.toNat 0#32)
    (hrootNd : NodeDenotes progBytes nodes g' so' lp' litsLen' (u32At progBytes 5))
    (hcertFit : st.certPtr.toNat + certBytes.length < 2 ^ 64)
    (hcert60 : certBytes.length < 2 ^ 60)
    (hauxEq : auxBase.toNat = cert.hdr.layout.auxOff)
    (hlratBound : cert.hdr.layout.auxOff + lratOff.toNat + lratLen.toNat ≤ certBytes.length)
    (hlratDef : lratBytes = sliceBytes certBytes (cert.hdr.layout.auxOff + lratOff.toNat)
      lratLen.toNat)
    (hcertJoin : ∀ m', (bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes progPtr progBytes ⋆ bytes tailPtr tailBytes ⋆ Fcert) m' →
      bytes st.certPtr certBytes m')
    (hmCoi : (bvHdrMem cfg.work_base hdr'' ⋆
      array64 hdr''.aig_ptr (aw'.take hdr''.aig_len.toNat) ⋆
      bytes hdr''.marks_ptr marks0 ⋆
      region (cfg.work_base + 128) (cfg.aig_ptr.toNat - (cfg.work_base.toNat + 128)) ⋆
      region (marksPtr + BitVec.ofNat 64 hdr''.aig_len.toNat)
        (cfg.work_base.toNat + cfg.avail - (marksPtr.toNat + hdr''.aig_len.toNat)) ⋆
      (bytes progPtr progBytes ⋆ (region workPtr padNat ⋆
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
         bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
         bytes tailPtr tailBytes ⋆ Fcert ⋆
         array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
         array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
         array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)))) m2)
    (hret0Check : ∀ m', (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      Q (0#64, ()) m')
    (hFinish : ∀ m', (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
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
         .let_ (Op.mk (.add i64) (Arg.var st.certPtr, Arg.var auxBase, ())) fun ap1 =>
         .let_ (Op.mk (.add i64) (Arg.var ap1.fst, Arg.var lratOff, ())) fun lp =>
         .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lrat_check_bytes"
           (Arg.var ds, Arg.var dl64.fst, Arg.var lp.fst, Arg.var lratLen,
            Arg.var workBase, Arg.var kcap.fst, ()) fun r => .ret (Arg.var r.fst, ()))
        (.ret (Arg.imm 0, ()))) m2 := by
  let Rrest : Mem 64 → Prop :=
    SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
    bytes tailPtr tailBytes ⋆ Fcert ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
    array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R
  have hmpNe0 : marksPtr ≠ 0#64 := fun h0 => by rw [h0, BitVec.toNat_zero] at hmptrNat; omega
  have hlenTake : (aw'.take hdr''.aig_len.toNat).length = hdr''.aig_len.toNat :=
    List.length_take_of_le (hawLen ▸ haigLeCap)
  refine wp_call_of_spec _ _ (hCoi _ _ _ _ ?_)
  dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  refine ⟨hdr'', g', aw'.take hdr''.aig_len.toNat, marks0,
    region (cfg.work_base + 128) (cfg.aig_ptr.toNat - (cfg.work_base.toNat + 128)) ⋆
    region (marksPtr + BitVec.ofNat 64 hdr''.aig_len.toNat)
      (cfg.work_base.toNat + cfg.avail - (marksPtr.toNat + hdr''.aig_len.toNat)) ⋆
    (bytes progPtr progBytes ⋆ (region workPtr padNat ⋆ Rrest)),
    hwfG, hnumAt, haigLenEq, haigBd,
    subArt_aigWordsMatch_take hwordsM haigLenEq (by rw [hawLen]; exact haigLeCap),
    hlenTake, hm0Len, fun h0 => hmpNe0 (hdrMp ▸ h0),
    by rw [hdrMp]; omega,
    by dsimp only [Rrest]; rw [← hcfgWb]; framecalc using hmCoi,
    fun marks1 m3 hm1Len _ hm3 => ?_⟩
  have hrootLtAig : (rootLit >>> 1).toNat < hdr''.aig_len.toNat := by
    rw [haigLenEq]; unfold NodeDenotes at hrootNd; rw [hp.root_get] at hrootNd
    rw [hrootDef, hrootIdx]; exact hrootNd.1
  dsimp only
  refine wp_call_of_spec _ _ (hDimacs _ _ _ _ ?_)
  dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  refine ⟨cfg.work_base, cfg.aig_ptr, marksPtr, cfg.avail, hdr'', g',
    aw'.take hdr''.aig_len.toNat, marks1,
    bytes progPtr progBytes ⋆ (region workPtr padNat ⋆ Rrest),
    hcfgWb.symm, hfitC, hdrWb, hdrWe, hdrAig, hdrMp,
    by omega, by rw [hlenTake]; exact hmpEq, by rw [hlenTake, hm1Len]; omega,
    hwfG, hnumAt, haigLenEq, haigBd,
    subArt_aigWordsMatch_take hwordsM haigLenEq (by rw [hawLen]; exact haigLeCap),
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
              (bytes progPtr progBytes ⋆ (region workPtr padNat ⋆ Rrest))) m4 :=
            subArt_lrat_pre_fc (hdr := hdr3) h128wb hkcap (by framecalc using hm4)
          have hCertM : (bytes st.certPtr certBytes ⋆
              (bytes hdr3.dimacs_start dbs ⋆
               region workBase (hdr3.dimacs_start - workBase).toNat ⋆
               region workPtr padNat ⋆ SundanceStateAt st.workPtr st ⋆
               bytes st.probPtr probBytes ⋆
               array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
               array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
               array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)) m4 := by
            have h1 : ((bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
                bytes progPtr progBytes ⋆ bytes tailPtr tailBytes ⋆ Fcert) ⋆
                (bytes hdr3.dimacs_start dbs ⋆
                 region workBase (hdr3.dimacs_start - workBase).toNat ⋆
                 region workPtr padNat ⋆ SundanceStateAt st.workPtr st ⋆
                 bytes st.probPtr probBytes ⋆
                 array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
                 array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
                 array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)) m4 := by
              dsimp only [Rrest] at hpre; framecalc using hpre
            obtain ⟨mc1, mc2, hu, hd, hmc1, hmc2⟩ := sep_iff.mp h1
            exact sep_iff.mpr ⟨mc1, mc2, hu, hd, hcertJoin mc1 hmc1, hmc2⟩
          obtain ⟨Flrat, hSpLrat⟩ := cert_split_lrat hauxEq hlratBound hcert60
          rw [hSpLrat, ← hlratDef] at hCertM
          have hll : lratBytes.length = lratLen.toNat := by
            rw [hlratDef]; unfold sliceBytes; simp [List.length_take, List.length_drop]; omega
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
          have hlratFit : (st.certPtr + auxBase + lratOff).toNat + lratBytes.length < 2 ^ 64 := by
            have hp1 : (st.certPtr + auxBase).toNat =
                st.certPtr.toNat + cert.hdr.layout.auxOff := by
              rw [BitVec.toNat_add, hauxEq, Nat.mod_eq_of_lt (by omega)]
            have hp2 : (st.certPtr + auxBase + lratOff).toNat =
                st.certPtr.toNat + cert.hdr.layout.auxOff + lratOff.toNat := by
              rw [BitVec.toNat_add, hp1, Nat.mod_eq_of_lt (by omega)]
            omega
          refine wp_call_of_spec _ _ (hLrat _ _ _ _ ?_)
          dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
          refine ⟨hdr3.dimacs_start, st.certPtr + auxBase + lratOff, workBase,
            dbs, lratBytes, (hdr3.dimacs_start - workBase).toNat,
            Flrat ⋆ region workPtr padNat ⋆ SundanceStateAt st.workPtr st ⋆
              bytes st.probPtr probBytes ⋆
              array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
              array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
              array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R,
            Prod.ext rfl (Prod.ext hdlen64 (Prod.ext rfl (Prod.ext hlratLenEq
              (Prod.ext rfl (Prod.ext hkcapEq rfl))))),
            by dsimp only [dbs]; rw [hdend, hcfgWb, hcfgAv]; exact hwbFit, hlratFit,
            by rw [hkcap]; have hde := hdend; rw [hcfgWb, hcfgAv] at hde; omega,
            by framecalc using hCertM,
            fun rcL m5 hrcL hm5 => ?_⟩
          have hm5Check : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m5 := by
            have h1 : ((bytes (st.certPtr + auxBase + lratOff) lratBytes ⋆ Flrat) ⋆
                (bytes hdr3.dimacs_start dbs ⋆
                 region workBase (hdr3.dimacs_start - workBase).toNat ⋆
                 region workPtr padNat ⋆ SundanceStateAt st.workPtr st ⋆
                 bytes st.probPtr probBytes ⋆
                 array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
                 array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
                 array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)) m5 := by
              framecalc using hm5
            rw [hlratDef, ← hSpLrat] at h1
            have h2 : (bytes hdr3.dimacs_start dbs ⋆
                region workBase (hdr3.dimacs_start - workBase).toNat ⋆
                (region workPtr padNat ⋆
                 (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
                  bytes st.certPtr certBytes ⋆
                  array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
                  array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
                  array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R))) m5 := by
              framecalc using h1
            have h3 := subArt_lrat_post_fc (workPtr := workPtr) (workCap := st.subWorkLen)
              hwbEq (by rw [← hcfgWb, ← hcfgAv]; exact hdend) hkcap (by omega)
              hwbFit hpadLe havEq h2
            rw [hwpEq] at h3; unfold CheckMem; framecalc using h3
          simp only [wp]
          cases hrun : runLratCheckBytes dbs lratBytes (hdr3.dimacs_start - workBase).toNat
          · rw [hrun] at hrcL; simp only [Bool.false_eq_true, ↓reduceIte] at hrcL; subst hrcL
            exact hret0Check m5 hm5Check
          · rw [hrun] at hrcL; simp only [↓reduceIte] at hrcL; subst hrcL
            have hunsat : prog.Unsat :=
              prog_unsat_of_dimacs_unsat hwfG hp hrootNd
                (by rw [← hrootIdx, ← hrootDef]; exact hvalid)
                (by rw [← hrootIdx, ← hrootDef]; exact runLratCheckBytes_sound hrun)
                prog hp.parse_eq
            exact hFinish m5 hm5Check hunsat
  · rintro hretDf hm4
    subst hretDf; rw [hcfgWb, hcfgAv] at hm4
    sym =>
      fsteps_nogrp
      tactic =>
          have h1 : (bvHdrMem workBase hdr3 ⋆ region (workBase + 128) (avail - 128) ⋆
              (region workPtr padNat ⋆ (bytes progPtr progBytes ⋆ Rrest))) m4 := by
            framecalc using hm4
          have h2 := subArt_dimacs_fail_fc (workPtr := workPtr) (workCap := st.subWorkLen)
            hwbEq hav128 hwbFit hpadLe havEq h1
          have h3 : ((bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
              bytes progPtr progBytes ⋆ bytes tailPtr tailBytes ⋆ Fcert) ⋆
              (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
               array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
               array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
               array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆
               region workPtr st.subWorkLen.toNat ⋆ R)) m4 := by
            dsimp only [Rrest] at h2; framecalc using h2
          obtain ⟨mc1, mc2, hu, hd, hmc1, hmc2⟩ := sep_iff.mp h3
          have h4 : (bytes st.certPtr certBytes ⋆
              (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
               array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
               array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
               array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆
               region workPtr st.subWorkLen.toNat ⋆ R)) m4 :=
            sep_iff.mpr ⟨mc1, mc2, hu, hd, hcertJoin mc1 hmc1, hmc2⟩
          exact hret0Check m4 (by rw [hwpEq] at h4; unfold CheckMem; framecalc using h4)

private theorem sc_check_sub_art_blast_lrat_wp (Γ : Env)
    (hInit : Γ.Has "bv_init_workspace" bvInitWorkspaceSpec)
    (hEval : Γ.Has "bv_eval_program" bvEvalProgramSpec)
    (hCoi : Γ.Has "bv_coi_mark" bvCoiMarkSpec)
    (hDimacs : Γ.Has "bv_dimacs_write" bvDimacsWriteSpec)
    (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes progBytes tailBytes lratBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep}
    {args : SubArtArgs} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {nVmap : Nat}
    {progPtr auxBase lratOff lratLen : BitVec 64} {R Fcert : Mem 64 → Prop} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (_hprob : decodeProbBytes? probBytes = some prob)
    (_hcert : decodeCertBytes? certBytes = some cert)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep : cert.steps[stepIdx]? = some step)
    (hopc : step.hdr.opc = StepOp.subArt.toUInt16)
    (hroute : routeAuxSubKind step.hdr.opc step.hdr.flags = some .bvp1_32)
    (hargs : step.subArtArgs? = some args)
    (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hprogAux : sliceBytes cert.aux args.progOff args.progLen = progBytes)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hprogFit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hroot : ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ j < stepIdx,
        let raw := factTerms.getD j 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
      prog.eval (mkArtAssign prob M (defaultVarEnv M)
        (sliceBytes tailBytes 16 (4 * nVmap)) nVmap) = true)
    (hcertFit : st.certPtr.toNat + certBytes.length < 2 ^ 64)
    (hcert60 : certBytes.length < 2 ^ 60)
    (hauxEq : auxBase.toNat = cert.hdr.layout.auxOff)
    (hlratBound : cert.hdr.layout.auxOff + lratOff.toNat + lratLen.toNat ≤ certBytes.length)
    (hlratDef : lratBytes = sliceBytes certBytes (cert.hdr.layout.auxOff + lratOff.toNat)
      lratLen.toNat)
    (hworkFit : (st.workPtr + st.subWorkOff).toNat + st.subWorkLen.toNat < 2 ^ 64)
    (hsw32 : st.subWorkLen.toNat < 2 ^ 32)
    (hcertJoin : ∀ m', (bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes progPtr progBytes ⋆ bytes (st.certPtr + auxBase +
        scAlign8Bv (BitVec.ofNat 64 args.progOff + BitVec.ofNat 64 args.progLen)) tailBytes ⋆
      Fcert) m' → bytes st.certPtr certBytes m')
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes progPtr progBytes ⋆
      bytes (st.certPtr + auxBase +
        scAlign8Bv (BitVec.ofNat 64 args.progOff + BitVec.ofNat 64 args.progLen)) tailBytes ⋆
      Fcert ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
      array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) mem)
    (hQ : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      (rc = 1#64 →
        (∃ (step : DecodedStep) (args : SubArtArgs) (bvExpr : BVLogicalExpr),
          cert.steps[stepIdx]? = some step ∧ step.hdr.opc = StepOp.subArt.toUInt16 ∧
          routeAuxSubKind step.hdr.opc step.hdr.flags = some .bvp1_32 ∧
          step.subArtArgs? = some args ∧
          BVProg.parse (sliceBytes cert.aux args.progOff args.progLen) = some bvExpr ∧
          bvExpr.Unsat) ∧
        StepConclSound prob cert factTerms stepIdx) →
      Q (rc, ()) m') :
    wp Γ Q X (
      .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 32, ())) fun p0 =>
      .load i64 (Arg.var p0.fst) fun wp0 =>
      .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 104, ())) fun p1 =>
      .load i64 (Arg.var p1.fst) fun swo =>
      .let_ (Op.mk (.add i64) (Arg.var wp0, Arg.var swo, ())) fun wptr =>
      .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 112, ())) fun p2 =>
      .load i64 (Arg.var p2.fst) fun wcap =>
      .let_ (Op.mk (.and i64) (Arg.var wptr.fst, Arg.imm 7, ())) fun m7 =>
      .let_ (Op.mk (.sub i64) (Arg.imm 8, Arg.var m7.fst, ())) fun d8 =>
      .let_ (Op.mk (.and i64) (Arg.var d8.fst, Arg.imm 7, ())) fun pad =>
      .let_ (Op.mk (.add i64) (Arg.var pad.fst, Arg.imm 128, ())) fun p128 =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var wcap, Arg.var p128.fst, ()))
      fun ⟨c0, ⟨⟩⟩ => .jnz (Arg.var c0) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.add i64) (Arg.var wptr.fst, Arg.var pad.fst, ())) fun wbase =>
       .let_ (Op.mk (.sub i64) (Arg.var wcap, Arg.var pad.fst, ())) fun avail =>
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
                     .let_ (Op.mk (.add i64) (Arg.var st.certPtr, Arg.var auxBase, ())) fun ap1 =>
                     .let_ (Op.mk (.add i64) (Arg.var ap1.fst, Arg.var lratOff, ())) fun lp =>
                     .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lrat_check_bytes"
                       (Arg.var ds, Arg.var dl64.fst, Arg.var lp.fst, Arg.var lratLen,
                        Arg.var wbase.fst, Arg.var kcap.fst, ()) fun r => .ret (Arg.var r.fst, ()))
                    (.ret (Arg.imm 0, ()))))))))
            (.ret (Arg.imm 0, ())))
         (.ret (Arg.imm 0, ())))) mem := by
  let tailPtr := st.certPtr + auxBase +
    scAlign8Bv (BitVec.ofNat 64 args.progOff + BitVec.ofNat 64 args.progLen)
  let Rrest : Mem 64 → Prop :=
    SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
    bytes tailPtr tailBytes ⋆ Fcert ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
    array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R
  have hJoinCheck : ∀ m', (bytes progPtr progBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rrest) m' →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' := by
    intro m' hm'
    have h1 : ((bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes progPtr progBytes ⋆ bytes tailPtr tailBytes ⋆ Fcert) ⋆
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
         array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
         array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
         array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆
         region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) m' := by
      dsimp only [Rrest] at hm'; framecalc using hm'
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h1
    have hc : bytes st.certPtr certBytes m1 := hcertJoin m1 hm1
    have h2 : (bytes st.certPtr certBytes ⋆
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
         array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
         array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
         array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆
         region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) m' :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hc, hm2⟩
    unfold CheckMem; framecalc using h2
  have hret0 : ∀ m', (bytes progPtr progBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rrest) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) (hJoinCheck m' hm') (fun h => absurd h (by decide))
  have hFinish : ∀ m', (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      prog.Unsat → Q (1#64, ()) m' := fun m' hm' hunsat => by
    refine hQ 1#64 m' (Or.inr rfl) hm' fun _ => ⟨⟨step, args, prog, hstep, hopc, hroute, hargs,
      by rw [hprogAux]; exact hp.parse_eq, hunsat⟩,
      subArt_stepConclSound hwf htyp hstep hconclLt (by rw [hprogAux]; exact hp.parse_eq)
        hunsat hroot⟩
  have hmSt : (SundanceStateAt st.workPtr st ⋆ (bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆ bytes progPtr progBytes ⋆
      bytes tailPtr tailBytes ⋆ Fcert ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
      array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem := by framecalc using hm
  have hmPack : (bytes progPtr progBytes ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rrest) mem := by
    dsimp only [Rrest]; framecalc using hm
  refine wp_state_load_field (idx := 4) (v := st.workPtr) rfl (by decide) rfl hmSt
    (wp_state_load_field (idx := 13) (v := st.subWorkOff) rfl (by decide) rfl hmSt (wp_let_add_vv
    (wp_state_load_field (idx := 14) (v := st.subWorkLen) rfl (by decide) rfl hmSt
    (wp_let_and_vi (wp_let_sub_iv (wp_let_and_vi (wp_let_add_vi ?_)))))))
  let workPtr := st.workPtr + st.subWorkOff
  let workCap := st.subWorkLen
  let padNat := (8 - workPtr.toNat % 8) % 8
  have hpadLt8 : padNat < 8 := Nat.mod_lt _ (by decide)
  have hpadBv := subArt_pad_bv workPtr
  rw [hpadBv]
  refine wp_let_cmp_ult_vv_ret0 (hret0 mem hmPack) fun hwcGe => ?_
  have hwcGeNat : padNat + 128 ≤ workCap.toNat := by
    have h1 : (BitVec.ofNat 64 padNat + (128 : BitVec 64)).toNat = padNat + 128 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (128 : BitVec 64).toNat = 128 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1] at hwcGe; exact hwcGe
  let workBase := workPtr + BitVec.ofNat 64 padNat
  let avail := workCap.toNat - padNat
  have hwbNat : workBase.toNat = workPtr.toNat + padNat := by
    have := hpadLt8; have := hworkFit
    dsimp only [workBase, workPtr, workCap] at *
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hwbFit : workBase.toNat + avail < 2 ^ 64 := by
    have := hpadLt8; have := hworkFit; dsimp only [avail, workPtr, workCap] at *; omega
  have havBv : workCap - BitVec.ofNat 64 padNat = BitVec.ofNat 64 avail := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hav64 : (BitVec.ofNat 64 avail).toNat = avail := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmPad : (bytes progPtr progBytes ⋆
      (region workBase avail ⋆ (region workPtr padNat ⋆ Rrest))) mem := by
    framecalc using hmPack
  refine wp_let_add_vv (wp_let_sub_vv ?_)
  rw [havBv]
  -- `bv_init_workspace(work_base, work_base, avail, prog_ptr)`
  refine wp_call_of_spec _ _ (hInit _ _ _ _ ?_)
  dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  have hSplitInit : ∀ {A P Q : Prop}, P → (¬ A → Q) → (A → P) ∧ (¬ A → P ∧ Q) :=
    fun hP hQ => ⟨fun _ => hP, fun h => ⟨hP, hQ h⟩⟩
  refine ⟨progBytes, vars, cwords, nodes, prog, region workPtr padNat ⋆ Rrest, rfl, hp, hprogFit,
    by rw [hav64]; exact hwbFit, by rw [hav64]; framecalc using hmPad, hSplitInit ?_ (fun _ => by
      simp only [wp, Arg.val]; exact ⟨fun h => absurd h (by decide), fun _ => hret0 mem hmPack⟩)⟩
  intro cfg hdr ab so aw ht lp m1 hcfgWb hcfgAv hoom1 hinv1 hm1
  have hcfgAv' : cfg.avail = avail := by rw [hcfgAv, hav64]
  rw [wp.eq_def]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  refine wp_call_of_spec _ _ (hEval _ _ _ _ ?_)
  dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  refine ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr,
    ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩, ab, so, aw, ht, lp,
    region workPtr padNat ⋆ Rrest, hcfgWb.symm, hoom1, hinv1, hm1,
    fun ret hdr' g' so' aw' ht' lp' m2 hok' haig' _ _ hretT _ hm2 => ?_⟩
  cases ret
  · have hm2Reg := subArt_blast_to_region hok' hcfgWb hcfgAv' hm2
    have hm2Pack : (bytes progPtr progBytes ⋆
        region workPtr workCap.toNat ⋆ Rrest) m2 := by
      have h1 : (region workBase avail ⋆ (region workPtr padNat ⋆
          (bytes progPtr progBytes ⋆ Rrest))) m2 := by framecalc using hm2Reg
      exact sep_ac (subArt_region_merge (workPtr := workPtr) (workCap := workCap)
        rfl hwbFit (by omega) rfl h1)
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
    have hmSo' : (bvHdrMem (st.workPtr + st.subWorkOff +
        BitVec.ofNat 64 ((8 - workPtr.toNat % 8) % 8)) hdr' ⋆
        array (t := i32) hdr'.slice_off_ptr so' ⋆ Fso) m2 := hmSo
    clear hmSo
    rw [wp.eq_def]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    sym =>
      fsteps_nogrp
      · tactic =>
          -- `root_lit == 0u`: trivial UNSAT!
          have hm2' := hunfSo hdr' m2 hmSo'
          have hm2Reg := subArt_blast_to_region hok' hcfgWb hcfgAv' hm2'
          have hm2Pack : (bytes progPtr progBytes ⋆
              region workPtr workCap.toNat ⋆ Rrest) m2 := by
            have h1 : (region workBase avail ⋆ (region workPtr padNat ⋆
                (bytes progPtr progBytes ⋆ Rrest))) m2 := by framecalc using hm2Reg
            exact sep_ac (subArt_region_merge (workPtr := workPtr) (workCap := workCap)
              rfl hwbFit (by omega) rfl h1)
          have hr0 : rootLit = 0#32 := by rw [← hrtGet]; bv_omega
          have hunsat : prog.Unsat :=
            prog_unsat_of_root_false hp hrootNd
              (fun ρ => by rw [← hrootIdx]; show g'.evalLit ρ (UInt32.ofBitVec rootLit) = false
                           rw [hr0]; exact Aig.evalLit_zero g' ρ) prog hp.parse_eq
          exact hFinish m2 (hJoinCheck m2 hm2Pack) hunsat
      · tactic =>
          -- `root_lit == 1u`: SAT/reject -> return 0
          have hm2' := hunfSo hdr' m2 hmSo'
          have hm2Reg := subArt_blast_to_region hok' hcfgWb hcfgAv' hm2'
          have hm2Pack : (bytes progPtr progBytes ⋆
              region workPtr workCap.toNat ⋆ Rrest) m2 := by
            have h1 : (region workBase avail ⋆ (region workPtr padNat ⋆
                (bytes progPtr progBytes ⋆ Rrest))) m2 := by framecalc using hm2Reg
            exact sep_ac (subArt_region_merge (workPtr := workPtr) (workCap := workCap)
              rfl hwbFit (by omega) rfl h1)
          exact hret0 m2 hm2Pack
      · tactic =>
          -- `marks_ptr > work_end`: return 0
          rename_i mSt hmSt'
          have hm2' := hunfSo _ mSt (sep_ac hmSt')
          have hok'' : BVWorkspaceOk cfg
              (hdr'.set_marks_ptr (hdr'.aig_ptr + (BitVec.setWidth 64 hdr'.aig_len <<< (3 : Nat))))
              ab so' aw' ht' lp' := { hok' with }
          have hm2Reg := subArt_blast_to_region hok'' hcfgWb hcfgAv' hm2'
          have hm2Pack : (bytes progPtr progBytes ⋆
              region workPtr workCap.toNat ⋆ Rrest) mSt := by
            have h1 : (region workBase avail ⋆ (region workPtr padNat ⋆
                (bytes progPtr progBytes ⋆ Rrest))) mSt := by framecalc using hm2Reg
            exact sep_ac (subArt_region_merge (workPtr := workPtr) (workCap := workCap)
              rfl hwbFit (by omega) rfl h1)
          exact hret0 mSt hm2Pack
      · tactic =>
          -- `aig_len > work_end - marks_ptr`: return 0
          rename_i mSt hmSt' _
          have hm2' := hunfSo _ mSt (sep_ac hmSt')
          have hok'' : BVWorkspaceOk cfg
              (hdr'.set_marks_ptr (hdr'.aig_ptr + (BitVec.setWidth 64 hdr'.aig_len <<< (3 : Nat))))
              ab so' aw' ht' lp' := { hok' with }
          have hm2Reg := subArt_blast_to_region hok'' hcfgWb hcfgAv' hm2'
          have hm2Pack : (bytes progPtr progBytes ⋆
              region workPtr workCap.toNat ⋆ Rrest) mSt := by
            have h1 : (region workBase avail ⋆ (region workPtr padNat ⋆
                (bytes progPtr progBytes ⋆ Rrest))) mSt := by framecalc using hm2Reg
            exact sep_ac (subArt_region_merge (workPtr := workPtr) (workCap := workCap)
              rfl hwbFit (by omega) rfl h1)
          exact hret0 mSt hm2Pack
      · tactic =>
          -- COI mark -> DIMACS write -> `lrat_check_bytes`!
          rename_i mSt hmSt' hc1
          have haigLenEq : hdr'.aig_len.toNat = g'.A + 1 + g'.nodes.size := haig'.aig_len_eq
          obtain ⟨haigLeCap, haigBd, htotC, haigNat, _, hmptrBv, hmptrNat, hweNat⟩ :=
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
          exact sc_check_sub_art_coi_lrat_wp (hdr'' := hdr'') (marksPtr := marksPtr)
            Γ hCoi hDimacs hLrat hp hcfgWb hcfgAv'
            rfl (by dsimp only [workCap] at hwcGeNat; omega) rfl hwbFit
            (by dsimp only [avail, workCap] at hwcGeNat ⊢; omega) hok'.fit haig'.wf
            haig'.num_atoms_eq haigLenEq haigLeCap haigBd hok'.aig_len_eq haig'.words_match hm0Len
            hok''.hdr_wb hok''.hdr_we hok''.hdr_aig rfl haigNat rfl hmptrNat rfl hmFitCoi
            hrootIdx rfl hrootNd hcertFit hcert60 hauxEq hlratBound hlratDef hcertJoin
            hmCoi (fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide)))
            hFinish

theorem sc_check_sub_art_wp (Γ : Env)
    (hAlign8 : Γ.Has "sc_align8" scAlign8Spec)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hValidate : Γ.Has "bv_validate" bvValidateSpec)
    (hLower : Γ.Has "sc_bv_lower_verify" scBvLowerVerifySpec)
    (hInit : Γ.Has "bv_init_workspace" bvInitWorkspaceSpec)
    (hEval : Γ.Has "bv_eval_program" bvEvalProgramSpec)
    (hCoi : Γ.Has "bv_coi_mark" bvCoiMarkSpec)
    (hDimacs : Γ.Has "bv_dimacs_write" bvDimacsWriteSpec)
    (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec) :
    ∀ xs m Q X, scCheckSubArtSpec xs m Q X →
      Func.wp Γ sc_check_sub_art_body xs m Q X := by
  rintro ⟨statePtr, stepIdxBv, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs, R,
     hstPtr, hsiEq, hstepLt, hinv, hm, hQ_raw⟩
  subst hstPtr
  have hQ := HideQ2.mk hQ_raw; clear hQ_raw; unfold Func.wp sc_check_sub_art_body
  obtain ⟨hprob, hcert, hcdag, _, _, _, hcertFit, hworkFit, hnpn, _, _, _, _, hftLen,
    _, _, _, _, _, hswOff, hlayTot, _⟩ := hinv
  have hwf : ProbDagWf prob := hcdag.1
  have cv := CertWireView.of_decode hcert
  have hret0M : Q (0#64, ()) mem :=
    hQ.val 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hmSt : (SundanceStateAt st.workPtr st ⋆ (bytes st.probPtr probBytes ⋆
      bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
      array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem := by
    unfold CheckMem at hm; framecalc using hm
  have hmProb : (bytes st.probPtr probBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
      array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem := by
    unfold CheckMem at hm; framecalc using hm
  have hmCert : (bytes st.certPtr certBytes ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.probPtr probBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
      array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem := by
    unfold CheckMem at hm; framecalc using hm
  refine wp_state_load_field0 hmSt (wp_state_load_field (idx := 2) (v := st.certPtr) rfl
    (by decide) rfl hmSt
    (wp_call_certSec_imm hCertSec hmCert cv.len_64 cv.len_lt fun stepOff hstepOffDef =>
    wp_rd32_var hRd32 rfl hmCert cv.len_lt (show (32 : BitVec 64).toNat = 32 from rfl)
      (by have := cv.len_64; omega) fun stepWords hstepWordsEq =>
    wp_call_certSec_imm hCertSec hmCert cv.len_64 cv.len_lt fun auxBase hauxBaseDef =>
    wp_rd32_var hRd32 rfl hmCert cv.len_lt (show (44 : BitVec 64).toNat = 44 from rfl)
      (by have := cv.len_64; omega) fun auxBytes hauxBytesEq => ?_))
  have hstoEq : stepOff.toNat = cert.hdr.layout.stepOff := by
    rw [hstepOffDef, cv.hdr_eq, BitVec.toNat_ofNat, show (5 : BitVec 64).toNat = 5 from rfl,
      show certSecOff cert.hdr.layout 5 = cert.hdr.layout.stepOff from rfl]
    exact Nat.mod_eq_of_lt (by have := cv.step_bound; have := cv.len_lt; omega)
  have habEq : auxBase.toNat = cert.hdr.layout.auxOff := by
    rw [hauxBaseDef, cv.hdr_eq, BitVec.toNat_ofNat, show (6 : BitVec 64).toNat = 6 from rfl,
      show certSecOff cert.hdr.layout 6 = cert.hdr.layout.auxOff from rfl]
    exact Nat.mod_eq_of_lt (by have := cv.aux_bound; have := cv.len_lt; omega)
  rw [cv.stepWords_eq] at hstepWordsEq; rw [cv.auxBytes_eq] at hauxBytesEq
  refine wp_call_findStep hFindStep hmCert (by rw [hstepWordsEq]; exact UInt32.toNat_lt_size _)
    (by rw [hstoEq, hstepWordsEq]; exact cv.step_bound) cv.len_lt fun soff hsoffOk =>
    wp_let_cmp_eq_imm_ret0 hret0M fun hsoffNe => ?_
  obtain ⟨posStep, hposEq, hposEnd, hsoffVal⟩ := hsoffOk hsoffNe
  rw [hstoEq] at hposEq; rw [hstepWordsEq] at hposEnd
  rw [hstoEq, hposEq] at hsoffVal; rw [hposEq] at hposEnd
  have hsoffEq : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat := by
    rw [hsoffVal, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := cv.step_bound; have := cv.len_lt; omega)]
  obtain ⟨step, hstepAt, hswEnd, hopcW, hflagsW, hconclW, hnpW, hnaW, _, hargSz, _, hargW, _⟩ :=
    decodeCertBytes?_stepWordOff hcert hstepLt
  have hso4 : (soff + (4 : BitVec 64)).toNat = soff.toNat + 4 := by
    rw [BitVec.toNat_add, show (4 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by have := cv.step_bound; have := cv.len_lt; omega)]
  have hso8 : (soff + (8 : BitVec 64)).toNat = soff.toNat + 8 := by
    rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by have := cv.step_bound; have := cv.len_lt; omega)]
  have hso12 : (soff + (12 : BitVec 64)).toNat = soff.toNat + 12 := by
    rw [BitVec.toNat_add, show (12 : BitVec 64).toNat = 12 from rfl,
      Nat.mod_eq_of_lt (by have := cv.step_bound; have := cv.len_lt; omega)]
  refine wp_rd32_var hRd32 rfl hmCert cv.len_lt rfl
    (by dsimp only [Arg.val]; have := cv.step_bound; omega) fun w0 hw0Eq =>
    wp_let_and_vi (wp_let_shr_vi (wp_let_add_vi (wp_rd32_var hRd32 rfl hmCert cv.len_lt hso4
      (by have := cv.step_bound; omega) fun concl hconclEq => wp_let_add_vi
    (wp_rd32_var hRd32 rfl hmCert cv.len_lt hso8 (by have := cv.step_bound; omega) fun np hnpEq =>
    wp_let_add_vi (wp_rd32_var hRd32 rfl hmCert cv.len_lt hso12 (by have := cv.step_bound; omega)
      fun na hnaEq => wp_let_cmp_ne_imm_ret0 hret0M fun hopcC => wp_let_cmp_ne_imm_ret0 hret0M
      fun hflgC => wp_let_cmp_ne_imm_ret0 hret0M fun hnaC => wp_state_load_field (idx := 6)
      (v := st.nProbNodes) rfl (by decide) rfl hmSt (wp_let_cmp_uge_ret0 hret0M fun hconclLtBv =>
      wp_state_load_field (idx := 14) (v := st.subWorkLen) rfl (by decide) rfl hmSt
      (wp_let_cmp_uge_imm_ret0 hret0M fun hsw32 =>
      wp_state_load_field (idx := 6) (v := st.nProbNodes) rfl (by decide) rfl hmSt
      (wp_call_check_prob_typed hTyped hmProb hprob hwf fun rct hrct htypOk =>
      wp_let_cmp_eq_imm_ret0 hret0M fun hrctNe => ?_))))))))
  have htyp : ProbTyped prob := by
    have h1 := htypOk (hrct.resolve_left hrctNe); rw [hnpn] at h1; exact h1
  have hopcE : (w0 &&& (65535 : BitVec 64)).toNat = step.hdr.opc.toNat := by
    have h1 : w0 = rd32Bv64 certBytes soff.toNat := BitVec.eq_of_toNat_eq (by
      dsimp only [Arg.val] at hw0Eq; rw [hw0Eq, rd32Bv64_toNat])
    rw [h1]; change (rd32Bv64 certBytes soff.toNat &&& 65535#64).toNat = _
    rw [rd32Bv64_and_65535_toNat, hsoffEq, show 4 * stepWordOff certBytes
      cert.hdr.layout.stepOff stepIdxBv.toNat = stepWordOff certBytes
      cert.hdr.layout.stepOff stepIdxBv.toNat * 4 by omega, ← hopcW]
  have hflgE : (w0 >>> ((16 : BitVec 64).toNat % 64)).toNat = step.hdr.flags.toNat := by
    have h1 : w0 = rd32Bv64 certBytes soff.toNat := BitVec.eq_of_toNat_eq (by
      dsimp only [Arg.val] at hw0Eq; rw [hw0Eq, rd32Bv64_toNat])
    rw [h1, show ((16 : BitVec 64).toNat % 64) = (16 : BitVec 64).toNat from rfl]
    change (rd32Bv64 certBytes soff.toNat >>> (16 : BitVec 64)).toNat = _
    rw [rd32Bv64_shr16_toNat, hsoffEq, show 4 * stepWordOff certBytes
      cert.hdr.layout.stepOff stepIdxBv.toNat = stepWordOff certBytes
      cert.hdr.layout.stepOff stepIdxBv.toNat * 4 by omega, ← hflagsW]
  obtain ⟨hopcEq, hroute⟩ := subArt_route_ok
    (by have := congrArg BitVec.toNat hopcC; rw [hopcE] at this; exact this)
    (by have := congrArg BitVec.toNat hflgC; rw [hflgE] at this; exact this)
  have hflgZero : step.hdr.flags = 0 := u16_eq_of_toNat
    (by have := congrArg BitVec.toNat hflgC; rw [hflgE] at this; exact this)
  have hconclE : concl.toNat = step.hdr.concl.toNat := by
    rw [hconclEq, hsoffEq, show cert.hdr.layout.stepOff + 4 * stepWordOff certBytes
      cert.hdr.layout.stepOff stepIdxBv.toNat + 4 = cert.hdr.layout.stepOff +
      (stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat + 1) * 4 by omega, ← hconclW]
  have hnpE : np.toNat = step.hdr.nPrem.toNat := by
    rw [hnpEq, hsoffEq, show cert.hdr.layout.stepOff + 4 * stepWordOff certBytes
      cert.hdr.layout.stepOff stepIdxBv.toNat + 8 = cert.hdr.layout.stepOff +
      (stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat + 2) * 4 by omega, ← hnpW]
  have hnaE : na.toNat = step.hdr.nArg.toNat := by
    rw [hnaEq, hsoffEq, show cert.hdr.layout.stepOff + 4 * stepWordOff certBytes
      cert.hdr.layout.stepOff stepIdxBv.toNat + 12 = cert.hdr.layout.stepOff +
      (stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat + 3) * 4 by omega, ← hnaW]
  have hna2 : step.args.size = 2 := by
    have hnaNat : na.toNat = 2 := congrArg BitVec.toNat hnaC
    rw [hnaE] at hnaNat; omega
  have hconclLt : step.hdr.concl.toNat < prob.nodes.size := by
    dsimp only [Arg.val] at hconclLtBv; rw [hconclE, hnpn] at hconclLtBv; exact hconclLtBv
  have haoffEq : (soff + ((4 : BitVec 64) + np) * (4 : BitVec 64)).toNat =
      cert.hdr.layout.stepOff +
        (stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat + 4 +
          step.hdr.nPrem.toNat) * 4 := by
    have h4p : ((4 : BitVec 64) + np).toNat = 4 + step.hdr.nPrem.toNat := by
      rw [BitVec.toNat_add, hnpE, show (4 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by have := UInt32.toNat_lt step.hdr.nPrem; omega)]
    have hm4 : (((4 : BitVec 64) + np) * (4 : BitVec 64)).toNat =
        (4 + step.hdr.nPrem.toNat) * 4 := by
      rw [BitVec.toNat_mul, h4p, show (4 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by have := UInt32.toNat_lt step.hdr.nPrem; omega)]
    rw [BitVec.toNat_add, hsoffEq, hm4,
      Nat.mod_eq_of_lt (by have := cv.step_bound; have := cv.len_lt; omega)]; omega
  have haoff4 : (soff + ((4 : BitVec 64) + np) * (4 : BitVec 64) + (4 : BitVec 64)).toNat =
      cert.hdr.layout.stepOff +
        (stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat + 4 +
          step.hdr.nPrem.toNat + 1) * 4 := by
    rw [BitVec.toNat_add, haoffEq, show (4 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by have := cv.step_bound; have := cv.len_lt; omega)]; omega
  refine wp_let_add_iv (wp_let_mul_vi (wp_let_add_vv (wp_rd32_var hRd32 rfl hmCert cv.len_lt
    haoffEq (by have := cv.step_bound; omega) fun progOff hpoEq => wp_let_add_vi (wp_rd32_var
    hRd32 rfl hmCert cv.len_lt haoff4 (by have := cv.step_bound; omega) fun progLen hplEq =>
    wp_let_cmp_ugt_vv_ret0 hret0M fun hpoLe => wp_let_sub_vv (wp_let_cmp_ugt_vv_ret0 hret0M
    fun hplLe => wp_let_add_vv (wp_call_align8 hAlign8 (wp_let_cmp_ugt_vv_ret0 hret0M fun htoLe =>
    wp_let_sub_vv (wp_let_cmp_ugt_iv_ret0 hret0M fun h16Le => wp_let_add_vv (wp_let_add_vv
    (wp_let_add_vv (wp_let_add_vv (wp_let_cmp_eq_imm_ret0 hret0M fun hpptrNe0 => ?_))))))))))))
  dsimp only [Arg.val] at hpoLe hplLe htoLe h16Le
  have hpoLeN : progOff.toNat ≤ cert.hdr.auxBytes.toNat := by rw [← hauxBytesEq]; exact hpoLe
  have hplLeN : progOff.toNat + progLen.toNat ≤ cert.hdr.auxBytes.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hpoLe), hauxBytesEq] at hplLe; omega
  have htailOffNat : (scAlign8Bv (progOff + progLen)).toNat =
      Cpc.Wire.align8 (progOff.toNat + progLen.toNat) := by
    have hsum : (progOff + progLen).toNat = progOff.toNat + progLen.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by have := UInt32.toNat_lt cert.hdr.auxBytes; omega)]
    have hlt : (progOff + progLen).toNat + 7 < 2 ^ 64 := by
      rw [hsum]; have := UInt32.toNat_lt cert.hdr.auxBytes; omega
    rw [scAlign8Bv_toNat hlt, hsum]; rfl
  have htoLeN : (scAlign8Bv (progOff + progLen)).toNat ≤ cert.hdr.auxBytes.toNat := by
    rw [← hauxBytesEq]; exact htoLe
  have h16LeN : (scAlign8Bv (progOff + progLen)).toNat + 16 ≤ cert.hdr.auxBytes.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr htoLe), hauxBytesEq] at h16Le
    have : (16 : BitVec 64).toNat = 16 := rfl; omega
  have htailOffGe : progOff.toNat + progLen.toNat ≤ (scAlign8Bv (progOff + progLen)).toNat := by
    rw [htailOffNat]; exact Cpc.Wire.align8_ge _
  let tailOffBv := scAlign8Bv (progOff + progLen)
  let tailPtr := st.certPtr + auxBase + tailOffBv
  let progPtr := st.certPtr + auxBase + progOff
  have htoLeN' : tailOffBv.toNat ≤ cert.hdr.auxBytes.toNat := htoLeN
  have h16LeN' : tailOffBv.toNat + 16 ≤ cert.hdr.auxBytes.toNat := h16LeN
  -- Read `n_vmap`, `n_tmap`, `lrat_off`, `lrat_len` from `tail_ptr` (16B slice inside `certBytes`)
  obtain ⟨F16, hSp16⟩ := cert_split_lrat (lratOff := tailOffBv) (lratLen := 16) habEq
    (by have := cv.aux_bound; omega) cv.len_lt
  have hmTail16 : (bytes tailPtr (sliceBytes certBytes
      (cert.hdr.layout.auxOff + tailOffBv.toNat) 16) ⋆
      (F16 ⋆ SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
      array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R)) mem := by
    rw [hSp16] at hmCert; framecalc using hmCert
  have h16Len :
      (sliceBytes certBytes (cert.hdr.layout.auxOff + tailOffBv.toNat) 16).length = 16 := by
    unfold sliceBytes; simp [List.length_take, List.length_drop]; have := cv.aux_bound; omega
  refine wp_rd32_var hRd32 rfl hmTail16 (by rw [h16Len]; decide)
    (show (0 : BitVec 64).toNat = 0 from rfl) (by rw [h16Len]; decide) fun nvmBv hnvm =>
    wp_rd32_var hRd32 rfl hmTail16 (by rw [h16Len]; decide)
    (show (4 : BitVec 64).toNat = 4 from rfl) (by rw [h16Len]; decide) fun ntmBv hntm =>
    wp_rd32_var hRd32 rfl hmTail16 (by rw [h16Len]; decide)
    (show (8 : BitVec 64).toNat = 8 from rfl) (by rw [h16Len]; decide) fun lratOff hlratOff =>
    wp_rd32_var hRd32 rfl hmTail16 (by rw [h16Len]; decide)
    (show (12 : BitVec 64).toNat = 12 from rfl) (by rw [h16Len]; decide) fun lratLen hlratLen =>
    wp_let_cmp_ugt_imm_ret0 hret0M fun hnvmMax => wp_state_load_field (idx := 6)
    (v := st.nProbNodes) rfl (by decide) rfl hmSt (wp_let_cmp_ugt_vv_ret0 hret0M fun hntmLe =>
    wp_let_add_vv (wp_let_mul_vi (wp_let_add_iv (wp_let_sub_vv (wp_let_cmp_ugt_vv_ret0 hret0M
    fun htailFit => wp_let_cmp_ugt_vv_ret0 hret0M fun hloLe => wp_let_sub_vv
    (wp_let_cmp_ugt_vv_ret0 hret0M fun hllLe => ?_))))))
  dsimp only [Arg.val] at hnvmMax hntmLe htailFit hloLe hllLe
  have hnvMaxN : nvmBv.toNat ≤ 67108864 := hnvmMax
  have hntLeN : ntmBv.toNat ≤ prob.nodes.size := by rw [← hnpn]; exact hntmLe
  have hntm32 : ntmBv.toNat < 2 ^ 32 := by rw [hntm]; exact UInt32.toNat_lt_size _
  have htailLenNat : 16 + 4 * nvmBv.toNat + 4 * ntmBv.toNat ≤
      cert.hdr.auxBytes.toNat - tailOffBv.toNat := by
    have hsum : (nvmBv + ntmBv).toNat = nvmBv.toNat + ntmBv.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hmul : ((nvmBv + ntmBv) * (4 : BitVec 64)).toNat = 4 * (nvmBv.toNat + ntmBv.toNat) := by
      rw [BitVec.toNat_mul, hsum, show (4 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have h16 : ((16 : BitVec 64) + (nvmBv + ntmBv) * (4 : BitVec 64)).toNat =
        16 + 4 * (nvmBv.toNat + ntmBv.toNat) := by
      rw [BitVec.toNat_add, hmul, show (16 : BitVec 64).toNat = 16 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rw [h16, BitVec.toNat_sub_of_le (BitVec.le_def.mpr htoLe), hauxBytesEq] at htailFit
    change 16 + 4 * (nvmBv.toNat + ntmBv.toNat) ≤ cert.hdr.auxBytes.toNat - tailOffBv.toNat
      at htailFit
    omega
  have hlratBound : cert.hdr.layout.auxOff + lratOff.toNat + lratLen.toNat ≤ certBytes.length := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hloLe), hauxBytesEq] at hllLe
    have hloN : lratOff.toNat ≤ cert.hdr.auxBytes.toNat := by rw [← hauxBytesEq]; exact hloLe
    have := cv.aux_bound; omega
  let tailLen := 16 + 4 * nvmBv.toNat + 4 * ntmBv.toNat
  let progBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + progOff.toNat) progLen.toNat
  let tailBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + tailOffBv.toNat) tailLen
  obtain ⟨Fcert, hSpCert⟩ := cert_split_pref_prog_tail (tailOff := tailOffBv)
    (progLen := progLen.toNat) (tailLen := tailLen) habEq (by have := cv.aux_bound; omega)
    (by have := htailLenNat; have := htoLeN'; have := cv.aux_bound; dsimp only [tailLen]; omega)
    htailOffGe cv.len_lt
  have hmSplit : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes progPtr progBytes ⋆ bytes tailPtr tailBytes ⋆ Fcert ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
      array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) mem := by
    unfold CheckMem at hm; rw [hSpCert] at hm; framecalc using hm
  have hprogLenEq : progLen.toNat = progBytes.length := by
    dsimp only [progBytes]; unfold sliceBytes; simp [List.length_take, List.length_drop]
    have := cv.aux_bound; omega
  have htailLenEq : tailBytes.length = tailLen := by
    dsimp only [tailBytes]; unfold sliceBytes; simp [List.length_take, List.length_drop]
    have := cv.aux_bound; omega
  have hprog60 : progBytes.length < 2 ^ 60 := by
    rw [← hprogLenEq]; have := cv.aux_bound; have := cv.len_lt; omega
  have htail60 : tailBytes.length < 2 ^ 60 := by
    rw [htailLenEq]; have := cv.aux_bound; have := cv.len_lt; omega
  -- `bv_validate(prog_ptr, prog_len)`
  refine wp_call_of_spec _ _ (hValidate _ _ _ _ ?_)
  dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  refine ⟨progBytes, SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆ bytes tailPtr tailBytes ⋆ Fcert ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
    array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆
    region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R,
    hprogLenEq, by framecalc using hmSplit, fun rVal hrVal => ?_⟩
  cases rVal
  · rw [wp]; dsimp only [Arg.val]; exact ⟨fun h => absurd h (by decide), fun _ => hret0M⟩
  · rw [wp]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    obtain ⟨_, hprogFit, hvBvp⟩ := hrVal.mp rfl
    obtain ⟨vars, cwords, nodes, prog, hp⟩ := validBVP1_parse hvBvp
    have hrdTail : ∀ off, off + 4 ≤ 16 →
        rd32Bs tailBytes off = rd32Bs
          (sliceBytes certBytes (cert.hdr.layout.auxOff + tailOffBv.toNat) 16) off := by
      intro off hoff; unfold rd32Bs tailBytes sliceBytes
      have h1 : ∀ r < 4, ((certBytes.drop (cert.hdr.layout.auxOff + tailOffBv.toNat)).take
          tailLen).getD (off + r) 0 =
          ((certBytes.drop (cert.hdr.layout.auxOff + tailOffBv.toNat)).take 16).getD
          (off + r) 0 := by
        intro r hr
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by omega : off + r < tailLen),
          List.getElem?_take_of_lt (by omega : off + r < 16)]
      have h0 := h1 0 (by decide); simp only [Nat.add_zero] at h0
      rw [h0, h1 1 (by decide), h1 2 (by decide), h1 3 (by decide)]
    refine wp_bv_lower_verify hLower rfl hprob hcert hwf htyp hcdag hnpn hstepLt hstepAt
      hsoffEq hftLen hp hprog60 htailLenEq htail60
      (by rw [hrdTail 0 (by decide), ← hnvm]) (by rw [hrdTail 4 (by decide), ← hntm])
      (by framecalc using hmSplit) fun rcLv hrcLv hrootOk =>
      wp_let_cmp_eq_imm_ret0 hret0M fun hrcLvNe => ?_
    have hrcLv1 := hrcLv.resolve_left hrcLvNe
    have hpoLt32 : progOff.toNat < 2 ^ 32 := by rw [hpoEq]; exact UInt32.toNat_lt_size _
    have hplLt32 : progLen.toNat < 2 ^ 32 := by rw [hplEq]; exact UInt32.toNat_lt_size _
    have hargsEq : step.subArtArgs? = some ⟨progOff.toNat, progLen.toNat⟩ := by
      have ha0 := hargW 0 (by omega)
      have ha1 := hargW 1 (by omega)
      have hpoU : rd32Bs certBytes (cert.hdr.layout.stepOff +
          (stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat + 4 +
            step.hdr.nPrem.toNat + 0) * 4) = UInt32.ofNat progOff.toNat :=
        u32_eq_of_toNat (by rw [Nat.add_zero, ← hpoEq, u32_ofNat_toNat hpoLt32])
      have hplU : rd32Bs certBytes (cert.hdr.layout.stepOff +
          (stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat + 4 +
            step.hdr.nPrem.toNat + 1) * 4) = UInt32.ofNat progLen.toNat :=
        u32_eq_of_toNat (by rw [← hplEq, u32_ofNat_toNat hplLt32])
      rw [hpoU] at ha0; rw [hplU] at ha1
      have h := subArt_args_ok hflgZero hna2 ha0 ha1
      rwa [u32_ofNat_toNat hpoLt32, u32_ofNat_toNat hplLt32] at h
    have hprogAux : sliceBytes cert.aux progOff.toNat progLen.toNat = progBytes := by
      have hauxEq : cert.aux = sliceBytes certBytes cert.hdr.layout.auxOff
          cert.hdr.auxBytes.toNat :=
        (decodeCertBytes?_elim hcert).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hauxEq]; dsimp only [progBytes]
      simp only [sliceBytes, List.drop_take, List.drop_drop, List.take_take]
      rw [Nat.min_eq_left (by omega)]
    have hpoBv : BitVec.ofNat 64 progOff.toNat = progOff := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt progOff.isLt])
    have hplBv : BitVec.ofNat 64 progLen.toNat = progLen := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt progLen.isLt])
    have hsubWorkFit : (st.workPtr + st.subWorkOff).toNat + st.subWorkLen.toNat < 2 ^ 64 := by
      have hlay : (computeSundanceWorkLayout cert.steps.size cert.hdr.maxDepth.toNat
          (litMapWs.length / 2) st.subWorkLen.toNat).subWorkOff + st.subWorkLen.toNat ≤
          (computeSundanceWorkLayout cert.steps.size cert.hdr.maxDepth.toNat
          (litMapWs.length / 2) st.subWorkLen.toNat).totalBytes :=
        Cpc.Wire.align8_ge _
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    exact sc_check_sub_art_blast_lrat_wp Γ hInit hEval hCoi hDimacs hLrat
      hprob hcert hwf htyp hstepAt hopcEq hroute hargsEq hconclLt hprogAux hp hprogFit
      (hrootOk hrcLv1) hcertFit cv.len_lt habEq hlratBound rfl hsubWorkFit hsw32
      (fun m' hm' => by rw [hSpCert]; rw [hpoBv, hplBv] at hm'; exact hm')
      (by rw [hpoBv, hplBv]; exact hmSplit) hQ.val

/-! ## 4. `subArt_tableImpl`, Closed `subArtStandaloneModule_ok` & `#assert_std3` -/

/-- `27`-function `TableImpl` for `Check.SubArt.sub_art_fns` against `subArtSpecs`. -/
theorem subArt_tableImpl (Γ : Env)
    (hVal : Γ.Sat validateSpecs)
    (hSub : Γ.Sat subArtSpecs)
    (hValidate : Γ.Has "bv_validate" bvValidateSpec)
    (hInit : Γ.Has "bv_init_workspace" bvInitWorkspaceSpec)
    (hEval : Γ.Has "bv_eval_program" bvEvalProgramSpec)
    (hCoi : Γ.Has "bv_coi_mark" bvCoiMarkSpec)
    (hDimacs : Γ.Has "bv_dimacs_write" bvDimacsWriteSpec)
    (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec) :
    TableImpl Γ sub_art_fns subArtSpecs := by
  have hAlign8 := has_sc_align8 hVal
  have hRd32 := has_sc_rd32 hVal
  have hRd64 := has_sc_rd64 hVal
  have hProbSec := has_sc_prob_section_off hVal
  have hCertSec := has_sc_cert_section_off hVal
  have hFindStep := has_sc_find_step_off hVal
  have hTyped := has_sc_check_prob_typed hVal
  have hNatLit := has_sc_read_nat_lit hVal
  have hGet : ∀ i {e : SpecEntry}, subArtSpecs[i]? = some e → Γ.Has e.name e.spec :=
    fun i {e} he => sat_has_get hSub i he (subArtSpecs_xfree e (List.mem_of_getElem? he))
  have h0  := hGet 0  rfl; have h1  := hGet 1  rfl; have h2  := hGet 2  rfl
  have h3  := hGet 3  rfl; have h4  := hGet 4  rfl; have h5  := hGet 5  rfl
  have h6  := hGet 6  rfl; have h7  := hGet 7  rfl; have h8  := hGet 8  rfl
  have h9  := hGet 9  rfl; have h10 := hGet 10 rfl; have h11 := hGet 11 rfl
  have h12 := hGet 12 rfl; have h13 := hGet 13 rfl; have h14 := hGet 14 rfl
  have h15 := hGet 15 rfl; have h16 := hGet 16 rfl; have h17 := hGet 17 rfl
  have h18 := hGet 18 rfl; have h19 := hGet 19 rfl; have h20 := hGet 20 rfl
  have h21 := hGet 21 rfl; have h22 := hGet 22 rfl; have h23 := hGet 23 rfl
  have h24 := hGet 24 rfl; have h25 := hGet 25 rfl
  dsimp only [TableImpl, sub_art_fns, subArtSpecs]
  exact
    ⟨⟨⟨rfl, rfl, rfl⟩, sc_bvp_node_off_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_get_arg_wp Γ hRd32 h0⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_match_l_wp Γ h1⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_match_r_wp Γ h1⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_match_un_wp Γ h1⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_match_bin_wp Γ h2⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_const01_wp Γ hRd32 h1⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_const_special_wp Γ h1 h6⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_limbs_const_wp Γ hRd32 hRd64 hProbSec h1⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_neg_wp Γ h1 h4 h6⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_ext_wp Γ h3 h5 h6⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_is_zero_wp Γ h1 h2 h9⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_fold_wp Γ hRd32 hProbSec h4 h3⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_int_proj_wp Γ hRd32 hProbSec h1 h5 h8 h9 h10⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_bv_simple_wp Γ hRd32 hProbSec h1 h2 h4 h5 h8 h9⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_bv_ext_wp Γ hRd32 hProbSec hNatLit h1 h2 h3 h5 h10 h11 h12 h13⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_int_cmp_wp Γ hRd32 hProbSec h0 h1 h7 h13⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_bool_core_wp Γ hRd32 hProbSec h1 h3 h4 h5 h12 h16⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_bv_pred_wp Γ hRd32 hProbSec h1 h2 h3 h5 h6 h7 h9 h10⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_sdiv_branch_wp Γ h1 h2 h5 h6 h7 h9⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_smod_branch_wp Γ h1 h2 h5 h6 h9⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_signed_div_conj_wp Γ h1 h2 h5 h9 h19 h20⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_extract_def_z_wp Γ h1 h3⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_check_def_conj_wp Γ hRd32 hProbSec h0 h1 h4 h5 h19 h21 h22⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bvp_justify_conj_wp Γ hRd32 hProbSec h4 h23⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_bv_lower_verify_wp Γ hRd32 hProbSec h1 h14 h15 h17 h18 h24⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_sub_art_wp Γ hAlign8 hRd32 hCertSec hFindStep hTyped
       hValidate h25 hInit hEval hCoi hDimacs hLrat⟩,
     trivial⟩

end -- public section

@[expose] public section

/-- Combined `63`-row specification table for `Check.Validate.fns ++ sub_art_fns`. -/
def subArtNewSpecs : List SpecEntry := validateSpecs ++ subArtSpecs

/-- Base environment combining verified `bbCoreFns` (`bitblastEnv`) and `lratBytesFns`. -/
def subArtBaseEnv : Env :=
  Env.override (LratBytes.Spec.Prog.specs.map SpecEntry.name)
    (Env.ofTable LratBytes.Spec.Prog.specs) bitblastEnv

/-- Closed canonical `Env` for `subArtStandaloneModule` (`134` verified functions). -/
def subArtStandaloneEnv : Env :=
  Env.override (subArtNewSpecs.map SpecEntry.name) (Env.ofTable subArtNewSpecs) subArtBaseEnv

end -- @[expose] public section

public section

private theorem subArtNewSpecs_sigs :
    subArtNewSpecs.map SpecEntry.sig = (Check.Validate.fns ++ sub_art_fns).map Fn.sig := by
  simp [subArtNewSpecs, List.map_append, validateSpecs_sigs, subArtSpecs_sigs]

private theorem subArtNewSpecs_names :
    subArtNewSpecs.map SpecEntry.name = (Check.Validate.fns ++ sub_art_fns).map Fn.name :=
  names_eq_of_sigs_eq subArtNewSpecs_sigs

private theorem subArtStandalone_nodup :
    (subArtStandaloneModule.fns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic subArtStandaloneModule_checkAcyclic

private theorem subArtNewSpecs_nodup : (subArtNewSpecs.map SpecEntry.name).Nodup := by
  have hnd := subArtStandalone_nodup
  simp only [subArtStandaloneModule, subArtStandaloneFns, List.map_append, List.nodup_append] at hnd
  rw [subArtNewSpecs_names, List.map_append, List.nodup_append]
  exact ⟨hnd.1.2.1, hnd.2.1, fun a ha b hb => hnd.2.2 a (List.mem_append_right _ ha) b hb⟩

private theorem subArt_disj_lrat_new :
    ∀ fn ∈ lratBytesFns, fn.name ∉ (Check.Validate.fns ++ sub_art_fns).map Fn.name := by
  have hnd := subArtStandalone_nodup
  simp only [subArtStandaloneModule, subArtStandaloneFns, List.map_append, List.nodup_append] at hnd
  intro fn hfn hmem
  have h1 : fn.name ∈ lratBytesFns.map Fn.name := List.mem_map.mpr ⟨fn, hfn, rfl⟩
  rw [List.map_append, List.mem_append] at hmem
  rcases hmem with hv | hs
  · exact hnd.1.2.2 fn.name (List.mem_append_left _ h1) fn.name hv rfl
  · exact hnd.2.2 fn.name (List.mem_append_left _ (List.mem_append_left _ h1)) fn.name hs rfl

private theorem subArt_disj_bb_lrat :
    ∀ fn ∈ bbCoreFns, fn.name ∉ LratBytes.Spec.Prog.specs.map SpecEntry.name := by
  have hnd := subArtStandalone_nodup
  simp only [subArtStandaloneModule, subArtStandaloneFns, List.map_append, List.nodup_append] at hnd
  have hlratNames : LratBytes.Spec.Prog.specs.map SpecEntry.name = lratBytesFns.map Fn.name :=
    names_eq_of_sigs_eq LratBytes.Proofs.Prog.specs_sigs
  rw [hlratNames]
  intro fn hfn hmem
  exact hnd.1.1.2.2 fn.name hmem fn.name (List.mem_map.mpr ⟨fn, hfn, rfl⟩) rfl

private theorem subArt_disj_bb_new :
    ∀ fn ∈ bbCoreFns, fn.name ∉ (Check.Validate.fns ++ sub_art_fns).map Fn.name := by
  have hnd := subArtStandalone_nodup
  simp only [subArtStandaloneModule, subArtStandaloneFns, List.map_append, List.nodup_append] at hnd
  intro fn hfn hmem
  have h1 : fn.name ∈ bbCoreFns.map Fn.name := List.mem_map.mpr ⟨fn, hfn, rfl⟩
  rw [List.map_append, List.mem_append] at hmem
  rcases hmem with hv | hs
  · exact hnd.1.2.2 fn.name (List.mem_append_right _ h1) fn.name hv rfl
  · exact hnd.2.2 fn.name (List.mem_append_left _ (List.mem_append_right _ h1)) fn.name hs rfl

private theorem mem_bbCoreFns_of_mem {fn : Fn} (h : fn ∈ Bitblast.Src.Full.bitblastFns)
    (hne : fn.name ≠ "bv_solve_bytes") : fn ∈ bbCoreFns := by
  rw [bitblastFns_split, List.mem_append, List.mem_singleton] at h
  exact h.resolve_right fun heq => hne (congrArg Fn.name heq)

private theorem subArtStandaloneEnv_agrees_lrat (fn : Fn) (h : fn ∈ lratBytesFns) (xs m Q X) :
    subArtStandaloneEnv fn.name fn.as fn.rs xs m Q X ↔
      Env.ofTable LratBytes.Spec.Prog.specs fn.name fn.as fn.rs xs m Q X := by
  have hnotNew : fn.name ∉ subArtNewSpecs.map SpecEntry.name := by
    rw [subArtNewSpecs_names]; exact subArt_disj_lrat_new fn h
  have hinLrat : fn.name ∈ LratBytes.Spec.Prog.specs.map SpecEntry.name := by
    rw [names_eq_of_sigs_eq LratBytes.Proofs.Prog.specs_sigs]; exact List.mem_map.mpr ⟨fn, h, rfl⟩
  unfold subArtStandaloneEnv subArtBaseEnv
  rw [Env.override_neg hnotNew, Env.override_pos hinLrat]

private theorem subArtStandaloneEnv_agrees_bb (fn : Fn) (h : fn ∈ bbCoreFns) (xs m Q X) :
    subArtStandaloneEnv fn.name fn.as fn.rs xs m Q X ↔
      bitblastEnv fn.name fn.as fn.rs xs m Q X := by
  have hnotNew : fn.name ∉ subArtNewSpecs.map SpecEntry.name := by
    rw [subArtNewSpecs_names]; exact subArt_disj_bb_new fn h
  unfold subArtStandaloneEnv subArtBaseEnv
  rw [Env.override_neg hnotNew, Env.override_neg (subArt_disj_bb_lrat fn h)]

private theorem subArtStandaloneEnv_sat_new : subArtStandaloneEnv.Sat subArtNewSpecs :=
  Env.Sat.override_new (Env.Sat.ofTable_self subArtNewSpecs_nodup) fun _ he =>
    List.mem_map.mpr ⟨_, he, rfl⟩

private theorem subArtStandaloneEnv_has_bb {as bs : List Ty} {name : Sym} {body : Func as bs}
    {spec : Spec as bs} (hfn : ⟨name, as, bs, body⟩ ∈ bbCoreFns)
    (he : ⟨name, as, bs, spec, true⟩ ∈ bitblastSpecTable) (hX : Spec.XFree spec) :
    subArtStandaloneEnv.Has name spec := by
  have hsatBb : bitblastEnv.Sat bitblastSpecTable := Env.Sat.ofTable_self bitblastSpecTable_nodup
  have hbb := Env.Sat.has hsatBb he hX
  intro xs m Q X hspec
  exact (subArtStandaloneEnv_agrees_bb ⟨name, as, bs, body⟩ hfn xs m Q X).mpr (hbb xs m Q X hspec)

private theorem subArtStandaloneEnv_has_lrat :
    subArtStandaloneEnv.Has "lrat_check_bytes" lratCheckBytesExactSpec := by
  have hsatL : (Env.ofTable LratBytes.Spec.Prog.specs).Sat LratBytes.Spec.Prog.specs :=
    Env.Sat.ofTable_self (by decide)
  have hL := LratBytes.Spec.Prog.has_lrat_check_bytes hsatL
  have hmem : (⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩ : Fn) ∈
      lratBytesFns := by simp [lratBytesFns]
  intro xs m Q X hspec
  exact (subArtStandaloneEnv_agrees_lrat _ hmem xs m Q X).mpr (hL xs m Q X hspec)

/-- **Closed `ModuleOk` for the `134`-function standalone `StepOp.subArt` checker (`<= std3`)**. -/
theorem subArtStandaloneModule_ok :
    ModuleOk subArtStandaloneEnv subArtStandaloneModule := by
  have hLrat := lift_closed_module LratBytes.Proofs.Prog.lratBytes_moduleOk rfl
    (fun fn hf xs m Q X => subArtStandaloneEnv_agrees_lrat fn hf xs m Q X)
  have hBb := lift_closed_module bbCoreModule_ok rfl
    (fun fn hf xs m Q X => subArtStandaloneEnv_agrees_bb fn hf xs m Q X)
  have hNew := subArtStandaloneEnv_sat_new
  have hVal := validate_tableImpl subArtStandaloneEnv hNew.left
  have hSub := subArt_tableImpl subArtStandaloneEnv hNew.left hNew.right
    (subArtStandaloneEnv_has_bb (body := Bitblast.Src.Validate.bv_validate_body)
      (mem_bbCoreFns_of_mem (by
        rw [Bitblast.Src.Full.bitblastFns]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_of_getElem? (i := 3) rfl))))))) (by decide))
      (by simp [bitblastSpecTable, bitblastOwnSpecTable, Bitblast.Spec.Validate.specs])
      bvValidateSpec_xfree)
    (subArtStandaloneEnv_has_bb (body := Bitblast.Src.Driver.bv_init_workspace_body)
      (mem_bbCoreFns_of_mem (by
        rw [Bitblast.Src.Full.bitblastFns]
        exact List.mem_append_right _ (List.mem_of_getElem? (i := 5) rfl)) (by decide))
      (by simp [bitblastSpecTable, bitblastOwnSpecTable, Bitblast.Spec.Driver.specs])
      bvInitWorkspaceSpec_xfree)
    (subArtStandaloneEnv_has_bb (body := Bitblast.Src.Driver.bv_eval_program_body)
      (mem_bbCoreFns_of_mem (by
        rw [Bitblast.Src.Full.bitblastFns]
        exact List.mem_append_right _ (List.mem_of_getElem? (i := 4) rfl)) (by decide))
      (by simp [bitblastSpecTable, bitblastOwnSpecTable, Bitblast.Spec.Driver.specs])
      bvEvalProgramSpec_xfree)
    (subArtStandaloneEnv_has_bb (body := Bitblast.Src.Tseitin.bv_coi_mark_body)
      (mem_bbCoreFns_of_mem (by
        rw [Bitblast.Src.Full.bitblastFns]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _
            (List.mem_of_getElem? (i := 0) rfl)))))) (by decide))
      (by simp [bitblastSpecTable, bitblastOwnSpecTable, Bitblast.Spec.Tseitin.specs])
      bvCoiMarkSpec_xfree)
    (subArtStandaloneEnv_has_bb (body := Bitblast.Src.Tseitin.bv_dimacs_write_body)
      (mem_bbCoreFns_of_mem (by
        rw [Bitblast.Src.Full.bitblastFns]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _
            (List.mem_of_getElem? (i := 7) rfl)))))) (by decide))
      (by simp [bitblastSpecTable, bitblastOwnSpecTable, Bitblast.Spec.Tseitin.specs])
      bvDimacsWriteSpec_xfree)
    subArtStandaloneEnv_has_lrat
  have hNewTbl : TableImpl subArtStandaloneEnv (Check.Validate.fns ++ sub_art_fns) subArtNewSpecs :=
    TableImpl.append_sigs hVal validateSpecs_sigs hSub
  have hNewNd : ((Check.Validate.fns ++ sub_art_fns).map Fn.name).Nodup := by
    rw [← subArtNewSpecs_names]; exact subArtNewSpecs_nodup
  have hNewSound := Env.ofTable_sound hNewNd hNewTbl
  refine Module.moduleOk_of_checkAcyclic subArtStandaloneModule_checkAcyclic ?_ ?_
  · intro fn hfn
    simp only [subArtStandaloneModule, subArtStandaloneFns, List.mem_append] at hfn
    rcases hfn with ((hL | hB) | hV) | hS
    · exact hLrat.1 fn hL
    · exact hBb.1 fn hB
    · exact subArtNewFns_wf fn (List.mem_append_left _ hV)
    · exact subArtNewFns_wf fn (List.mem_append_right _ hS)
  · intro fn hfn xs m Q X hspec
    simp only [subArtStandaloneModule, subArtStandaloneFns, List.mem_append] at hfn
    rcases hfn with ((hL | hB) | hV) | hS
    · exact hLrat.2 fn hL xs m Q X hspec
    · exact hBb.2 fn hB xs m Q X hspec
    · have hin : fn.name ∈ subArtNewSpecs.map SpecEntry.name := by
        rw [subArtNewSpecs_names]; exact List.mem_map.mpr ⟨fn, List.mem_append_left _ hV, rfl⟩
      exact hNewSound fn (List.mem_append_left _ hV) xs m Q X
        ((Env.override_pos hin).mp hspec)
    · have hin : fn.name ∈ subArtNewSpecs.map SpecEntry.name := by
        rw [subArtNewSpecs_names]; exact List.mem_map.mpr ⟨fn, List.mem_append_right _ hS, rfl⟩
      exact hNewSound fn (List.mem_append_right _ hS) xs m Q X
        ((Env.override_pos hin).mp hspec)

end -- public section

@[expose] public section

/-- Closed verified `QbeUnit` of the 134-function standalone `StepOp.subArt` checker. -/
def subArtUnit : QbeUnit :=
  ⟨subArtStandaloneModule, subArtStandaloneEnv, subArtStandaloneModule_ok⟩

/-- Certified interpreter realization of `subArtUnit`. -/
@[interp_realization] def subArtInterpReal : InterpRealization subArtUnit :=
  InterpRealization.ofUnit subArtUnit rfl

end -- @[expose] public section

#assert_std3 subArtStandaloneModule_ok
#assert_std3 sc_check_sub_art_wp
#assert_std3 sc_bv_lower_verify_wp

end LeanQbe.T.Examples.Sundance.Proofs.Check
