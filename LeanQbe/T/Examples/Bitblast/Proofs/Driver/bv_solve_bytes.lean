/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_solve_bytes
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_validate
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_init_workspace
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_program
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_coi_mark
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_dimacs_write
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.DriverTemplates
public import LeanQbe.T.Examples.Bitblast.Src.Driver
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# WP Soundness Proof for `bv_solve_bytes` (`Proofs.Driver.bv_solve_bytes`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_solve_bytes` against `bvSolveBytesSpec`,
chaining validation, workspace initialization, evaluation, COI marking, DIMACS emission,
`kissat_solve_bytes`, and end-to-end UNSAT soundness plus concrete trivial-UNSAT completeness
(`bvSolveTrivialUnsatCond → r = 20#64`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Driver

open Std Std.ExtHashMap Std.Sat Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Driver
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

local macro "drv_call" h:term : tactic =>
  `(tactic| refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_) <;>
    try dsimp only [vals, Arg.val, Prod.fst, Prod.snd])

/-! ## 1. Local Memory Helpers and Pure Bridges -/

attribute [local framecalc →] bvHdrMem_to_region

@[local framecalc →] private theorem drv_blast_to_region {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    (hok : BVWorkspaceOk cfg hdr ab so aw ht lp) (m : Mem 64)
    (hm : bvBlastMem cfg hdr ab so aw ht lp m) : region cfg.work_base cfg.avail m :=
  bvBlastMem_to_region hok hm

@[local framecalc →] private theorem drv_blast_to_coi_fc {cfg : BVWorkspaceCfg}
    {hdr : BVHdrState} {ab so : List (BitVec 32)} {aw : List (BitVec 64)}
    {ht lp : List (BitVec 32)} (hok : BVWorkspaceOk cfg hdr ab so aw ht lp)
    (hlen : hdr.aig_len.toNat ≤ cfg.aig_cap)
    (hm_fit : 128 + cfg.atom_bytes + cfg.slice_bytes +
      8 * hdr.aig_len.toNat + hdr.aig_len.toNat ≤ cfg.avail)
    (m : Mem 64) (hm : bvBlastMem cfg hdr ab so aw ht lp m) :
    ∃ marks0 : List UInt8, marks0.length = hdr.aig_len.toNat ∧
      bvCoiMem cfg.work_base cfg.aig_ptr
        (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr.aig_len.toNat))
        cfg.avail hdr (aw.take hdr.aig_len.toNat) marks0 m :=
  bvBlastMem_to_coiMem hok hlen hm_fit hm

@[local framecalc] private theorem bvCoiMem_eq (wb ap mp : BitVec 64) (av : Nat)
    (hdr : BVHdrState) (au : List (BitVec 64)) (ms : List UInt8) :
    bvCoiMem wb ap mp av hdr au ms =
      (bvHdrMem wb hdr ⋆
        region (wb + 128) (ap.toNat - (wb.toNat + 128)) ⋆
        array64 ap au ⋆
        bytes mp ms ⋆
        region (mp + BitVec.ofNat 64 ms.length)
          (wb.toNat + av - (mp.toNat + ms.length))) := rfl

private theorem drv_split_pad_fc {P R : Mem 64 → Prop} {workPtr workCap : BitVec 64}
    {padNat : Nat} {m : Mem 64} (hpad : padNat ≤ workCap.toNat)
    (hm : (P ⋆ region workPtr workCap.toNat ⋆ R) m) :
    (P ⋆ (region (workPtr + BitVec.ofNat 64 padNat) (workCap.toNat - padNat) ⋆
      (region workPtr padNat ⋆ R))) m := by
  framecalc using hm

private theorem drv_restore_pad_fc {P R : Mem 64 → Prop} {workPtr workCap : BitVec 64}
    {padNat : Nat} {m : Mem 64} (hpad : padNat ≤ workCap.toNat)
    (hm : (region (workPtr + BitVec.ofNat 64 padNat) (workCap.toNat - padNat) ⋆
      (P ⋆ (region workPtr padNat ⋆ R))) m) :
    (P ⋆ region workPtr workCap.toNat ⋆ R) m := by
  framecalc using hm

private theorem drv_blast_to_pad_reg_fc {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {workPtr : BitVec 64} {avail padNat : Nat}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr ab so aw ht lp)
    (hwb : cfg.work_base = workPtr + BitVec.ofNat 64 padNat) (hav : cfg.avail = avail)
    (hm : (P ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆ (region workPtr padNat ⋆ R)) m) :
    (region (workPtr + BitVec.ofNat 64 padNat) avail ⋆
      (P ⋆ (region workPtr padNat ⋆ R))) m := by
  framecalc using hm

private theorem drv_blast_focus_so_fc {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {workBase : BitVec 64} {ab so : List (BitVec 32)} {aw : List (BitVec 64)}
    {ht lp : List (BitVec 32)} {P R : Mem 64 → Prop} {m : Mem 64}
    (hwb : cfg.work_base = workBase)
    (hso : hdr.slice_off_ptr = cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes))
    (hm : (P ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆ R) m) :
    m =*> (bvHdrMem workBase hdr ⋆ array (t := i32) hdr.slice_off_ptr so) := by
  rw [bvBlastMem_hdr_left] at hm
  framecalc using hm

private theorem drv_blast_to_coi_split_fc {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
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
  framecalc using hm

private theorem drv_coi_pack_fc {wb' wb ap mp : BitVec 64} {av len : Nat} {hdr : BVHdrState}
    {au : List (BitVec 64)} {ms : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (hwb : wb' = wb) (hap : hdr.aig_ptr = ap) (hmp : hdr.marks_ptr = mp)
    (hmlen : ms.length = len)
    (hm : (bvHdrMem wb' hdr ⋆ array64 hdr.aig_ptr au ⋆ bytes hdr.marks_ptr ms ⋆
      (region (wb + 128) (ap.toNat - (wb.toNat + 128)) ⋆
        region (mp + BitVec.ofNat 64 len) (wb.toNat + av - (mp.toNat + len)) ⋆ R')) m) :
    (bvCoiMem wb ap mp av hdr au ms ⋆ R') m := by
  framecalc using hm

private theorem drv_dimacs_to_kissat_fc {wb ds : BitVec 64} {hdr : BVHdrState}
    {dbs : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (h128 : wb.toNat + 128 ≤ ds.toNat) (hk : (ds - wb).toNat = ds.toNat - wb.toNat)
    (hm : (bvHdrMem wb hdr ⋆
      (region (wb + 128) (ds.toNat - (wb.toNat + 128)) ⋆ (bytes ds dbs ⋆ R'))) m) :
    (bytes ds dbs ⋆ region wb (ds - wb).toNat ⋆ R') m := by
  framecalc using hm

private theorem drv_kissat_post_fc {wb ds workPtr workCap : BitVec 64} {avail padNat : Nat}
    {dbs : List UInt8} {P R : Mem 64 → Prop} {m : Mem 64}
    (hwb : wb = workPtr + BitVec.ofNat 64 padNat)
    (hdend : ds.toNat + dbs.length = wb.toNat + avail)
    (hk : (ds - wb).toNat = ds.toNat - wb.toNat)
    (hds_ge : wb.toNat ≤ ds.toNat) (hwc_fit : wb.toNat + avail < 2 ^ 64)
    (hpad : padNat ≤ workCap.toNat) (hav : avail = workCap.toNat - padNat)
    (hm : (bytes ds dbs ⋆ region wb (ds - wb).toNat ⋆
      (P ⋆ (region workPtr padNat ⋆ (R ⋆ emp)))) m) :
    (P ⋆ region workPtr workCap.toNat ⋆ R) m := by
  framecalc using hm

private theorem drv_dimacs_fail_post_fc {workPtr workCap : BitVec 64} {avail padNat : Nat}
    {hdr : BVHdrState} {P R : Mem 64 → Prop} {m : Mem 64}
    (h128 : 128 ≤ avail) (hpad : padNat ≤ workCap.toNat) (hav : avail = workCap.toNat - padNat)
    (hm : (bvHdrMem (workPtr + BitVec.ofNat 64 padNat) hdr ⋆
      (region (workPtr + BitVec.ofNat 64 padNat + 128) (avail - 128) ⋆
        (P ⋆ (region workPtr padNat ⋆ (R ⋆ emp))))) m) :
    (P ⋆ region workPtr workCap.toNat ⋆ R) m := by
  framecalc using hm

private theorem drv_bv32_mul4_add_eq (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4 = base + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hi := idx.isLt
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : idx.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : idx.toNat * 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * idx.toNat < 2 ^ 64)]
  omega

private theorem drv_load_array32_mul4 {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m) :
    loadVal m i32 (base + idx.setWidth 64 * 4) = some (xs.getD idx.toNat 0#32) := by
  rw [drv_bv32_mul4_add_eq]
  have hr := loadVal_array (t := i32) (by decide) hi hm
  simpa [Ty.bytes, Ty.size, list_getD_eq_getElem xs 0#32 hi] using hr

private theorem drv_store_region_u64 {a v : BitVec 64} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : 8 ≤ n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a n ⋆ R) m) :
    storeOk m i64 a ∧ (region a n ⋆ R) (storeMem m i64 a v) :=
  store_region_u64_head hn hfit hm

private theorem bv64_pad_eq (w : BitVec 64) :
    (((8 : BitVec 64) - (w &&& (7 : BitVec 64))) &&& (7 : BitVec 64)).toNat =
      (8 - w.toNat % 8) % 8 := by
  have hm : (w &&& (7 : BitVec 64)).toNat = w.toNat % 8 := by
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 7 from rfl]
    simpa using Nat.and_two_pow_sub_one_eq_mod w.toNat 3
  have hle : w &&& (7 : BitVec 64) ≤ (8 : BitVec 64) := by
    apply BitVec.le_def.mpr; rw [hm, show (8 : BitVec 64).toNat = 8 from rfl]; omega
  rw [BitVec.toNat_and, BitVec.toNat_sub_of_le hle, hm,
    show (7 : BitVec 64).toNat = 7 from rfl, show (8 : BitVec 64).toNat = 8 from rfl]
  simpa using Nat.and_two_pow_sub_one_eq_mod (8 - w.toNat % 8) 3

private theorem aigWordsMatch_take {g : Aig} {aigWords : List (BitVec 64)} {aigLen : Nat}
    (hw : AigWordsMatch g aigWords) (hlen : aigLen = g.A + 1 + g.nodes.size)
    (hcap : aigLen ≤ aigWords.length) : AigWordsMatch g (aigWords.take aigLen) :=
  { bound := by rw [List.length_take_of_le hcap]; omega
    gate_eq := fun i hi => by
      rw [List.getElem_take]
      exact hw.gate_eq i hi }

private theorem bv64_marksPtr_eq (aigPtr : BitVec 64) (aigLen : BitVec 32)
    (haig_toNat : aigPtr.toNat + 8 * aigLen.toNat < 2 ^ 64) :
    (aigPtr + (aigLen.setWidth 64 <<< OfNat.ofNat 3)).toNat =
      aigPtr.toNat + 8 * aigLen.toNat := by
  have hal := aigLen.isLt
  have haig := aigPtr.isLt
  have hsh : (aigLen.setWidth 64 <<< OfNat.ofNat 3).toNat = 8 * aigLen.toNat := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : aigLen.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : aigLen.toNat * 2 ^ 3 < 2 ^ 64)]
    omega
  rw [BitVec.toNat_add, hsh, Nat.mod_eq_of_lt haig_toNat]

private theorem bv64_marksPtr_bv (aigPtr : BitVec 64) (aigLen : BitVec 32)
    (haig_toNat : aigPtr.toNat + 8 * aigLen.toNat < 2 ^ 64) :
    aigPtr + (aigLen.setWidth 64 <<< OfNat.ofNat 3) =
      aigPtr + BitVec.ofNat 64 (8 * aigLen.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_marksPtr_eq aigPtr aigLen haig_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * aigLen.toNat < 2 ^ 64), Nat.mod_eq_of_lt haig_toNat]

private theorem drv_u32_of_eq0_zero {x : BitVec 32} (hx : x.toNat % 2 = 0) (hx1 : x.toNat < 2) :
    x = 0#32 := by
  apply BitVec.eq_of_toNat_eq; show x.toNat = 0; omega

private theorem drv_ult_sub_max_toNat (workPtr workCap : BitVec 64)
    (h : ((18446744073709551615 - workPtr).ult workCap) = false) :
    workPtr.toNat + workCap.toNat < 2 ^ 64 := by
  have hw := workPtr.isLt; have hc := workCap.isLt
  have hsub : (18446744073709551615 - workPtr).toNat = 2 ^ 64 - 1 - workPtr.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 by simp]; omega)),
      show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 by simp]
  simp only [BitVec.ult, decide_eq_false_iff_not, not_lt, hsub] at h
  omega

private theorem drv_ult_sub_max_contra (workPtr workCap : BitVec 64)
    (h : ((18446744073709551615 - workPtr).ult workCap) = true)
    (hlt : workPtr.toNat + workCap.toNat < 2 ^ 64) : False := by
  have hw := workPtr.isLt
  have hsub : (18446744073709551615 - workPtr).toNat = 2 ^ 64 - 1 - workPtr.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 by simp]; omega)),
      show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 by simp]
  simp only [BitVec.ult, decide_eq_true_eq, hsub] at h
  omega

private theorem drv_split_init {A P Q : Prop} (hP : P) (hQ : ¬ A → Q) :
    (A → P) ∧ (¬ A → P ∧ Q) :=
  ⟨fun _ => hP, fun h => ⟨hP, hQ h⟩⟩

private theorem drv_tu_root_zero {progPtr workPtr workCap fuel : BitVec 64}
    {progBytes : List UInt8} {cfg : BVWorkspaceCfg} {hdr hdr' : BVHdrState}
    {ret : Bool} {g' : Aig} {so' : List (BitVec 32)}
    {hrt_lt_nn : hdr'.root_node.toNat < cfg.n_nodes}
    {hinv1_nv : cfg.n_vars = u32At progBytes 2} {hinv1_nn : cfg.n_nodes = u32At progBytes 3}
    {hinv1_nc : hdr.n_cwords.toNat = u32At progBytes 4}
    {hroot_idx : hdr'.root_node.toNat = u32At progBytes 5}
    (hconst : (∀ i < cfg.n_nodes, u32At progBytes
      (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * i) = opBConst) →
      ret = true ∧ g' = { A := countAtoms progBytes cfg.n_vars - 1, nodes := #[] } ∧
      ∀ i < cfg.n_nodes, (so'.getD i 0#32).toNat =
        u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * i + 2) % 2)
    (htu : bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel) :
    so'.getD hdr'.root_node.toNat 0#32 = 0#32 := by
  have hbc : ∀ i < cfg.n_nodes, u32At progBytes
      (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * i) = opBConst := by
    intro i hi; rw [hinv1_nv, hinv1_nc]
    exact htu.2.2.2.2.2.2.2.2.1 i (by rw [← hinv1_nn]; exact hi)
  have hall := (hconst hbc).2.2 hdr'.root_node.toNat hrt_lt_nn
  rw [hinv1_nv, hinv1_nc, hroot_idx] at hall
  rw [hroot_idx]
  exact drv_u32_of_eq0_zero (by rw [hall]; simp [htu.2.2.2.2.2.2.2.2.2])
    (by rw [hall]; exact Nat.mod_lt _ (by decide))

private theorem drv_marksPtr_bounds {cfg : BVWorkspaceCfg} {hdr' : BVHdrState}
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
    have hwb := cfg.work_base.isLt
    have haa := hok'.atom_align; have hsa := hok'.slice_align
    have hnv := hok'.nv_lt; have hnn := hok'.nn_lt
    rw [hok'.aig_ptr_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hmptr_64 : cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat < 2 ^ 64 := by omega
  have hmptr_bv : hdr'.aig_ptr + (hdr'.aig_len.setWidth 64 <<< OfNat.ofNat 3) =
      cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat) := by
    rw [hok'.hdr_aig]; exact bv64_marksPtr_bv cfg.aig_ptr hdr'.aig_len hmptr_64
  have hmptr_toNat : (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat)).toNat =
      cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * hdr'.aig_len.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt hmptr_64]
  have hwe_toNat : hdr'.work_end.toNat = cfg.work_base.toNat + cfg.avail := by
    rw [hok'.hdr_we, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : cfg.avail < 2 ^ 64), Nat.mod_eq_of_lt hfit_c]
  exact ⟨haig_le_cap, haig_bd, htot_c, haig_toNat, hmptr_64, hmptr_bv, hmptr_toNat, hwe_toNat⟩

/-! ## 2. `bv_solve_bytes_wp` -/

/-- WP soundness proof for `bv_solve_bytes` against `bvSolveBytesSpec`. -/
public theorem bv_solve_bytes_wp (Γ : Env)
    (hValidate : Γ.Has "bv_validate" bvValidateSpec)
    (hInit : Γ.Has "bv_init_workspace" bvInitWorkspaceSpec)
    (hEvalProg : Γ.Has "bv_eval_program" bvEvalProgramSpec)
    (hCoi : Γ.Has "bv_coi_mark" bvCoiMarkSpec)
    (hDimacs : Γ.Has "bv_dimacs_write" bvDimacsWriteSpec)
    (hKissat : Γ.Has "kissat_solve_bytes" kissatSolveBytesUnsatSpec) :
    bvSolveBytesSpec.Le (Func.wp Γ bv_solve_bytes_body) := by
  rintro ⟨progPtr, progLen, workPtr, workCap, fuel, ⟨⟩⟩ m Q X ⟨progBytes, R, hplen, hm, hQ⟩
  c0_hstraight
  c0_hsplit
  · c0_hstraight
    exact hQ 0#64 m hm (fun h => absurd h (by decide)) fun htu => absurd hc htu.1
  · have hfuel : fuel ≠ 0#64 := hc; clear hc
    c0_hstraight
    c0_hsplit
    · c0_hstraight
      exact hQ 0#64 m hm (fun h => absurd h (by decide)) fun htu => absurd hc htu.2.1
    · have hpptr : progPtr ≠ 0#64 := hc; clear hc
      c0_hstraight
      c0_hsplit
      · c0_hstraight
        exact hQ 0#64 m hm (fun h => absurd h (by decide)) fun htu => absurd hc htu.2.2.1
      · have hwptr : workPtr ≠ 0#64 := hc; clear hc
        c0_hstraight
        refine FC.Head.head_wp_jnz rfl (fun hc => ?_) (fun hc => ?_)
        · dsimp only [Arg.val, Prod.fst] at hc
          c0_hstraight
          exact hQ 0#64 m hm (fun h => absurd h (by decide)) fun htu =>
            False.elim (drv_ult_sub_max_contra workPtr workCap hc htu.2.2.2.2.1)
        · dsimp only [Arg.val, Prod.fst] at hc
          have hwc_fit : workPtr.toNat + workCap.toNat < 2 ^ 64 :=
            drv_ult_sub_max_toNat workPtr workCap hc
          clear hc
          c0_hstraight
          let padNat := (8 - workPtr.toNat % 8) % 8
          have hpad_eq : (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64))) &&&
              (7 : BitVec 64)).toNat = padNat := bv64_pad_eq workPtr
          have hpad_bv : (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64))) &&&
              (7 : BitVec 64)) = BitVec.ofNat 64 padNat := by
            apply BitVec.eq_of_toNat_eq
            rw [hpad_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64)]
          have hpad128 : ((8 - (workPtr &&& (7 : BitVec 64)) &&& (7 : BitVec 64)).toNat +
              BitVec.toNat (128 : BitVec 64)) % 2 ^ 64 = padNat + 128 := by
            rw [hpad_eq, show BitVec.toNat (128 : BitVec 64) = 128 from rfl,
              Nat.mod_eq_of_lt (by omega : padNat + 128 < 2 ^ 64)]
          c0_hsplit
          · c0_hstraight
            exact hQ 0#64 m hm (fun h => absurd h (by decide)) fun htu => by
              have hc' : workCap.toNat < padNat + 128 := by rw [hpad128] at hc; exact hc
              have hge := htu.2.2.2.2.2.1
              omega
          · have hwc_ge : padNat + 128 ≤ workCap.toNat := by rw [hpad128] at hc; omega
            clear hc
            let workBase := workPtr + BitVec.ofNat 64 padNat
            let avail := workCap.toNat - padNat
            have hav_ge : 128 ≤ avail := by omega
            have hav_8 : 8 ≤ avail := by omega
            have hav_64 : avail ≤ 2 ^ 64 := by omega
            have hwb_toNat : workBase.toNat = workPtr.toNat + padNat := by
              dsimp only [workBase]
              rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : workPtr.toNat + padNat < 2 ^ 64)]
            have hwb_avail_fit : workBase.toNat + avail < 2 ^ 64 := by omega
            have hm_pad : (bytes progPtr progBytes ⋆
                (region workBase avail ⋆ (region workPtr padNat ⋆ R))) m :=
              drv_split_pad_fc (by omega) hm
            clear hm
            c0_hstraight
            rw [hpad_bv]
            have hav_bv : workCap - BitVec.ofNat 64 padNat = BitVec.ofNat 64 avail := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64)]; omega)),
                BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
            rw [hav_bv]
            drv_call hValidate
            refine ⟨progBytes, region workBase avail ⋆ (region workPtr padNat ⋆ R),
              hplen, hm_pad, fun r hr => ?_⟩
            c0_hsplit
            · have hr_t : r = true := hc
              obtain ⟨_, hprog_fit, hv⟩ := hr.mp hr_t
              obtain ⟨vars, cwords, nodes, prog, hp⟩ := validBVP1_parse hv
              drv_call hInit
              have hav64 : (BitVec.ofNat 64 avail).toNat = avail := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
              refine ⟨progBytes, vars, cwords, nodes, prog, region workPtr padNat ⋆ R,
                rfl, hp, hprog_fit, by rw [hav64]; exact hwb_avail_fit,
                by rw [hav64]; exact sep_ac hm_pad, drv_split_init ?_ ?_⟩
              · intro cfg hdr ab so aw ht lp m1 hcfg_wb hcfg_av hoom1 hinv1 hm1
                have hcfg_wb' : cfg.work_base = workPtr + BitVec.ofNat 64 padNat := hcfg_wb
                have hcfg_av' : cfg.avail = avail := by
                  rw [hcfg_av, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
                c0_hsplit
                · drv_call hEvalProg
                  refine ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr,
                    ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩, ab, so, aw, ht, lp,
                    region workPtr padNat ⋆ R, hcfg_wb.symm, hoom1, hinv1, hm1,
                    fun ret hdr' g' so' aw' ht' lp' m2 hok' haig' _ hrt' hret_t hconst hm2 => ?_⟩
                  c0_hsplit
                  · have hret : ret = true := hc
                    clear hc
                    obtain ⟨hoom', hinv'⟩ := hret_t hret
                    have hrt_lt_nn : hdr'.root_node.toNat < cfg.n_nodes := by
                      rw [hinv'.root_eq, hinv'.nn_eq]; exact hp.valid.root_lt
                    have hrt_len : hdr'.root_node.toNat < so'.length := by
                      rw [hok'.so_len]; exact hrt_lt_nn
                    obtain ⟨R_so, hm2_so⟩ :=
                      drv_blast_focus_so_fc hcfg_wb' hok'.hdr_so hm2
                    have hm2_hdr := hm2_so; rw [sep_assoc] at hm2_hdr
                    have hm2_arr : (array (t := i32) hdr'.slice_off_ptr so' ⋆
                        (bvHdrMem workBase hdr' ⋆ R_so)) m2 := sep_ac hm2_so
                    c0_hstraight
                    refine FC.Head.head_wp_load rfl (load_hdr_slice_off_ptr_ofNat hm2_hdr) ?_
                    c0_hstraight
                    refine FC.Head.head_wp_load rfl (load_hdr_root_node_ofNat hm2_hdr) ?_
                    c0_hstraight
                    refine FC.Head.head_wp_load rfl (drv_load_array32_mul4 hrt_len hm2_arr) ?_
                    c0_hstraight
                    clear hm2_so hm2_hdr hm2_arr R_so
                    let rootLit := so'.getD hdr'.root_node.toNat 0#32
                    have hrt_get : so'[hdr'.root_node.toNat]'hrt_len = rootLit :=
                      list_getD_eq_getElem so' 0#32 hrt_len
                    have hroot_nd : NodeDenotes progBytes nodes g' so' lp' hdr'.lits_len.toNat
                        (u32At progBytes 5) :=
                      hinv'.prefix_ok hoom' _ (by rw [hinv'.nn_eq]; exact hp.valid.root_lt)
                    have hroot_idx : hdr'.root_node.toNat = u32At progBytes 5 := hinv'.root_eq
                    have htu_root0 :
                        bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel →
                        rootLit = 0#32 :=
                      drv_tu_root_zero (cfg := cfg) (hdr := hdr) (hdr' := hdr')
                        (hrt_lt_nn := hrt_lt_nn) (hinv1_nv := hinv1.nv_eq)
                        (hinv1_nn := hinv1.nn_eq) (hinv1_nc := hinv1.nc_eq)
                        (hroot_idx := hroot_idx) hconst
                    c0_hsplit
                    · have hr0 : rootLit = 0#32 := hc
                      c0_hstraight
                      exact hQ 20#64 m2
                        (drv_restore_pad_fc (by omega)
                          (drv_blast_to_pad_reg_fc hok' hcfg_wb' hcfg_av' hm2))
                        (fun _ => prog_unsat_of_root_false hp hroot_nd (fun ρ => by
                          rw [← hroot_idx]
                          change g'.evalLit ρ (UInt32.ofBitVec rootLit) = false
                          rw [hr0]; exact Aig.evalLit_zero g' ρ))
                        (fun _ => rfl)
                    · have hr_ne0 : rootLit ≠ 0#32 := hc
                      clear hc
                      c0_hstraight
                      c0_hsplit
                      · have hr1 : rootLit = 1#32 := hc
                        have hm2_reg := drv_blast_to_pad_reg_fc hok' hcfg_wb' hcfg_av' hm2
                        clear hm2
                        refine FC.Head.head_wp_store rfl rfl
                          (drv_store_region_u64 (by omega) (by omega) hm2_reg) fun m hm => ?_
                        c0_hstraight
                        exact hQ 10#64 m (drv_restore_pad_fc (by omega) hm)
                          (fun h => absurd h (by decide))
                          fun htu => absurd (htu_root0 htu) (by rw [hr1]; decide)
                      · have hr_ne1 : rootLit ≠ 1#32 := hc
                        clear hc
                        have haig_len_eq : hdr'.aig_len.toNat = g'.A + 1 + g'.nodes.size :=
                          haig'.aig_len_eq
                        obtain ⟨haig_le_cap, haig_bd, htot_c, haig_toNat, hmptr_64,
                            hmptr_bv, hmptr_toNat, hwe_toNat⟩ :=
                          drv_marksPtr_bounds hok' haig' haig_len_eq
                        have hfit_c : cfg.work_base.toNat + cfg.avail < 2 ^ 64 := hok'.fit
                        let marksPtr := cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat)
                        change marksPtr.toNat =
                          cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat at hmptr_toNat
                        let hdr'' : BVHdrState := { hdr' with marks_ptr := marksPtr }
                        have hok'' : BVWorkspaceOk cfg hdr'' ab so' aw' ht' lp' := { hok' with }
                        rw [sep_comm (bytes progPtr progBytes), sep_assoc, bvBlastMem_hdr_left,
                          sep_assoc, hcfg_wb'] at hm2
                        c0_hstraight
                        refine FC.Head.head_wp_load rfl (load_hdr_aig_ptr_ofNat hm2) ?_
                        c0_hstraight
                        refine FC.Head.head_wp_load rfl (load_hdr_aig_len_ofNat hm2) ?_
                        c0_hstraight
                        refine FC.Head.head_wp_store rfl rfl (store_hdr_marks_ptr_ofNat _ hm2)
                          fun m hm => ?_
                        dsimp only [Arg.val] at hm
                        c0_hstraight
                        rw [hmptr_bv, ← hcfg_wb',
                          show { hdr' with marks_ptr := marksPtr } = hdr'' from rfl,
                          ← sep_assoc, ← bvBlastMem_hdr_left, ← sep_assoc,
                          sep_comm _ (bytes progPtr progBytes)] at hm
                        have hm2_bl' : (bytes progPtr progBytes ⋆
                            bvBlastMem cfg hdr'' ab so' aw' ht' lp' ⋆
                            (region workPtr padNat ⋆ R)) m := hm
                        clear hm
                        refine wp_join0 (fun ml => (bytes progPtr progBytes ⋆
                            bvBlastMem cfg hdr'' ab so' aw' ht' lp' ⋆
                            (region workPtr padNat ⋆ R)) ml) ?_ ?_
                        · intro Js ml hml
                          have hm_reg := drv_blast_to_pad_reg_fc hok'' hcfg_wb' hcfg_av' hml
                          clear hml
                          refine FC.Head.head_wp_store rfl rfl
                            (drv_store_region_u64 (by omega) (by omega) hm_reg) fun m hm => ?_
                          c0_hstraight
                          exact hQ 0#64 m (drv_restore_pad_fc (by omega) hm)
                            (fun h => absurd h (by decide))
                            fun htu => absurd (htu_root0 htu) hr_ne0
                        · intro Js hJs
                          have hm2_hdr := hm2_bl'
                          rw [sep_comm (bytes progPtr progBytes), sep_assoc, bvBlastMem_hdr_left,
                            sep_assoc, hcfg_wb'] at hm2_hdr
                          c0_hstraight
                          refine FC.Head.head_wp_load rfl (load_hdr_marks_ptr_ofNat hm2_hdr) ?_
                          c0_hstraight
                          refine FC.Head.head_wp_load rfl (load_hdr_work_end_ofNat hm2_hdr) ?_
                          c0_hstraight
                          c0_hsplit
                          · exfalso; have hc' : hdr'.work_end.toNat < marksPtr.toNat := hc; omega
                          · clear hc
                            c0_hstraight
                            refine FC.Head.head_wp_load rfl (load_hdr_aig_len_ofNat hm2_hdr) ?_
                            c0_hstraight
                            refine FC.Head.head_wp_load rfl (load_hdr_work_end_ofNat hm2_hdr) ?_
                            c0_hstraight
                            refine FC.Head.head_wp_load rfl (load_hdr_marks_ptr_ofNat hm2_hdr) ?_
                            c0_hstraight
                            c0_hsplit
                            · exact hJs _ hm2_bl'
                            · clear hm2_hdr
                              have hsub_we : (hdr'.work_end - marksPtr).toNat =
                                  hdr'.work_end.toNat - marksPtr.toNat :=
                                BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
                              have hm_fit_coi : 128 + cfg.atom_bytes + cfg.slice_bytes +
                                  8 * hdr'.aig_len.toNat + hdr'.aig_len.toNat ≤ cfg.avail := by
                                have hc' : ¬ hdr'.work_end.toNat - marksPtr.toNat <
                                    (hdr'.aig_len.setWidth 64).toNat := by
                                  rw [← hsub_we]; exact hc
                                rw [BitVec.toNat_setWidth,
                                  Nat.mod_eq_of_lt (by have := hdr'.aig_len.isLt; omega)] at hc'
                                omega
                              clear hc
                              obtain ⟨marks0, hm0_len, hm_coi⟩ :=
                                drv_blast_to_coi_split_fc hok'' hok''.hdr_aig rfl rfl haig_le_cap
                                  hm_fit_coi hm2_bl'
                              change marks0.length = hdr'.aig_len.toNat at hm0_len
                              clear hm2_bl'
                              drv_call hCoi
                              refine ⟨hdr'', g', aw'.take hdr'.aig_len.toNat, marks0,
                                region (cfg.work_base + 128)
                                    (cfg.aig_ptr.toNat - (cfg.work_base.toNat + 128)) ⋆
                                  region (marksPtr + BitVec.ofNat 64 hdr'.aig_len.toNat)
                                    (cfg.work_base.toNat + cfg.avail -
                                      (marksPtr.toNat + hdr'.aig_len.toNat)) ⋆
                                  (bytes progPtr progBytes ⋆ (region workPtr padNat ⋆ R)),
                                haig'.wf, haig'.num_atoms_eq, haig_len_eq, haig_bd,
                                aigWordsMatch_take haig'.words_match haig_len_eq
                                  (by rw [hok'.aig_len_eq]; exact haig_le_cap),
                                by rw [List.length_take_of_le (by rw [hok'.aig_len_eq]; exact
                                  haig_le_cap)],
                                hm0_len,
                                by
                                  intro h0
                                  have h0' : marksPtr = 0#64 := h0
                                  rw [h0', BitVec.toNat_zero] at hmptr_toNat
                                  omega,
                                by show marksPtr.toNat + marks0.length < 2 ^ 64; omega,
                                by rw [← hcfg_wb]; exact sep_ac hm_coi,
                                fun marks1 m3 hm1_len hm1_bool hm3 => ?_⟩
                              have hroot_lt_aig : (rootLit >>> 1).toNat < hdr''.aig_len.toNat := by
                                rw [haig_len_eq]
                                unfold NodeDenotes at hroot_nd
                                rw [hp.root_get] at hroot_nd
                                simpa [rootLit, hroot_idx] using hroot_nd.1
                              dsimp only
                              drv_call hDimacs
                              have hlen_take' : (aw'.take hdr'.aig_len.toNat).length =
                                  hdr'.aig_len.toNat :=
                                List.length_take_of_le (hok'.aig_len_eq ▸ haig_le_cap)
                              have hm1_len' : marks1.length = hdr'.aig_len.toNat := hm1_len
                              refine ⟨cfg.work_base, cfg.aig_ptr, marksPtr, cfg.avail, hdr'', g',
                                aw'.take hdr'.aig_len.toNat, marks1,
                                bytes progPtr progBytes ⋆ (region workPtr padNat ⋆ R),
                                hcfg_wb.symm, hfit_c, hok''.hdr_wb, hok''.hdr_we,
                                hok''.hdr_aig, rfl, by omega, by rw [hlen_take'],
                                by rw [hlen_take', hm1_len']; omega,
                                haig'.wf, haig'.num_atoms_eq,
                                haig_len_eq, haig_bd,
                                aigWordsMatch_take haig'.words_match haig_len_eq
                                  (by rw [hok'.aig_len_eq]; exact haig_le_cap),
                                hlen_take', hm1_len,
                                hroot_lt_aig,
                                by
                                  intro h0
                                  have h0' : marksPtr = 0#64 := h0
                                  rw [h0', BitVec.toNat_zero] at hmptr_toNat
                                  omega,
                                drv_coi_pack_fc hcfg_wb'.symm hok''.hdr_aig rfl hm1_len' hm3,
                                fun ret hdr3 m4 => ⟨?_, ?_⟩⟩
                              · rintro rfl ⟨hvalid, hdend, hdlen, h128, hm4⟩
                                c0_hsplit
                                · clear hc
                                  rw [hcfg_wb'] at hm4
                                  simp only [sep_assoc] at hm4
                                  c0_hstraight
                                  refine FC.Head.head_wp_load rfl
                                    (load_hdr_dimacs_start_ofNat hm4) ?_; c0_hstraight
                                  refine FC.Head.head_wp_load rfl
                                    (load_hdr_dimacs_len_ofNat hm4) ?_; c0_hstraight
                                  refine FC.Head.head_wp_store rfl rfl
                                    (store_hdr_work_base (h := workPtr + BitVec.ofNat 64 padNat)
                                      0#64 hm4)
                                    fun m hm => ?_
                                  c0_hstraight
                                  have hlen64 : (hdr3.dimacs_len.setWidth 64).toNat =
                                      (encodeDimacs (Ref.Tseitin.tseitin g' (marksToBool marks1)
                                        (UInt32.ofBitVec rootLit))).length := by
                                    rw [BitVec.toNat_setWidth,
                                      Nat.mod_eq_of_lt (by have := hdr3.dimacs_len.isLt; omega),
                                      hdlen]
                                  have hkcap : (hdr3.dimacs_start - cfg.work_base).toNat =
                                      hdr3.dimacs_start.toNat - cfg.work_base.toNat :=
                                    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
                                  have hkcap_wb := hcfg_wb' ▸ hkcap
                                  drv_call hKissat
                                  refine ⟨encodeDimacs (Ref.Tseitin.tseitin g' (marksToBool marks1)
                                      (UInt32.ofBitVec rootLit)),
                                    bytes progPtr progBytes ⋆ (region workPtr padNat ⋆ (R ⋆ emp)),
                                    hlen64,
                                    by rw [hdend, hcfg_wb', hcfg_av']; exact hwb_avail_fit,
                                    by rw [hkcap_wb]; omega,
                                    (by framecalc using hm),
                                    fun r m5 hm5 hr_unsat => ?_⟩
                                  exact hQ r m5
                                    (drv_kissat_post_fc (padNat := padNat) rfl
                                      (by have hav' : cfg.avail = workCap.toNat - padNat := hcfg_av'
                                          rw [← hcfg_wb', ← hav']; exact hdend)
                                      hkcap_wb
                                      (by rw [← hcfg_wb']; omega) (by rw [← hcfg_wb']; omega)
                                      (by omega) rfl hm5)
                                    (fun hr20 => prog_unsat_of_dimacs_unsat haig'.wf hp hroot_nd
                                      (by rw [← hroot_idx]; exact hvalid)
                                      (by rw [← hroot_idx]; exact hr_unsat hr20))
                                    fun htu => absurd (htu_root0 htu) hr_ne0
                                · exact absurd hc (by decide)
                              · rintro rfl hm4
                                c0_hsplit
                                · exact absurd hc (by decide)
                                · clear hc
                                  rw [hcfg_wb', hcfg_av'] at hm4
                                  simp only [sep_assoc] at hm4
                                  refine FC.Head.head_wp_store rfl rfl
                                    (store_hdr_work_base (h := workPtr + BitVec.ofNat 64 padNat)
                                      0#64 hm4)
                                    fun m hm => ?_
                                  c0_hstraight
                                  exact hQ 0#64 m
                                    (by framecalc using hm)
                                    (fun h => absurd h (by decide))
                                    fun htu => absurd (htu_root0 htu) hr_ne0
                  · have hret_f : ret = false := hc
                    have hm2_reg := drv_blast_to_pad_reg_fc hok' hcfg_wb' hcfg_av' hm2
                    clear hm2
                    refine FC.Head.head_wp_store rfl rfl
                      (drv_store_region_u64 (by omega) (by omega) hm2_reg) fun m hm => ?_
                    c0_hstraight
                    exact hQ 0#64 m (drv_restore_pad_fc (by omega) hm)
                      (fun h => absurd h (by decide)) fun htu => by
                      have hbc : ∀ i < cfg.n_nodes, u32At progBytes
                          (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * i) = opBConst := by
                        intro i hi
                        rw [hinv1.nv_eq, hinv1.nc_eq]
                        exact htu.2.2.2.2.2.2.2.2.1 i (by rw [← hinv1.nn_eq]; exact hi)
                      exact absurd ((hconst hbc).1 ▸ hret_f) (by decide)
                · exfalso; cases hc
              · intro hnf
                c0_hsplit
                · exfalso; cases hc
                · have hm_st : (region (workPtr + BitVec.ofNat 64 padNat) avail ⋆
                      (bytes progPtr progBytes ⋆ (region workPtr padNat ⋆ R))) m := by
                    dsimp only [workBase] at hm_pad; exact sep_ac hm_pad
                  clear hm_pad
                  refine FC.Head.head_wp_store rfl rfl
                    (drv_store_region_u64 (by omega) (by omega) hm_st) fun m hm => ?_
                  c0_hstraight
                  exact hQ 0#64 m (drv_restore_pad_fc (by omega) hm)
                    (fun h => absurd h (by decide)) fun htu => by
                    rw [hav64] at hnf
                    exact absurd htu.2.2.2.2.2.2.2.1 hnf
            · have hr_f : r = false := hc
              have hm_st : (region (workPtr + BitVec.ofNat 64 padNat) avail ⋆
                  (bytes progPtr progBytes ⋆ (region workPtr padNat ⋆ R))) m := by
                dsimp only [workBase] at hm_pad; exact sep_ac hm_pad
              clear hm_pad
              refine FC.Head.head_wp_store rfl rfl
                (drv_store_region_u64 (by omega) (by omega) hm_st) fun m hm => ?_
              c0_hstraight
              exact hQ 0#64 m (drv_restore_pad_fc (by omega) hm)
                (fun h => absurd h (by decide)) fun htu => by
                have htrue : false = true := (hr_f ▸ hr).mpr ⟨hpptr, htu.2.2.2.1, htu.2.2.2.2.2.2.1⟩
                cases htrue

end LeanQbe.T.Examples.Bitblast.Proofs.Driver
