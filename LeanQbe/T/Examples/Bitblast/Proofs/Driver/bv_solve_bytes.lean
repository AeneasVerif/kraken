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
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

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
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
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

private structure HideProp (P : Prop) : Prop where
  val : P

private theorem solve_hdr_only_focus4 {wb : BitVec 64} {hdr : BVHdrState}
    {A B C : Mem 64 → Prop} {m : Mem 64} (hm : (bvHdrMem wb hdr ⋆ A ⋆ B ⋆ C) m) :
    ∃ F : Mem 64 → Prop, (bvHdrMem wb hdr ⋆ F) m ∧
      ((bvHdrMem wb hdr ⋆ F) m → (bvHdrMem wb hdr ⋆ A ⋆ B ⋆ C) m) :=
  ⟨A ⋆ B ⋆ C, sep_ac hm, fun hm' => sep_ac hm'⟩

private theorem solve_hdr_only_focus3 {wb : BitVec 64} {hdr : BVHdrState}
    {A B : Mem 64 → Prop} {m : Mem 64} (hm : (bvHdrMem wb hdr ⋆ A ⋆ B) m) :
    ∃ F : Mem 64 → Prop, (bvHdrMem wb hdr ⋆ F) m ∧
      ((bvHdrMem wb hdr ⋆ F) m → (bvHdrMem wb hdr ⋆ A ⋆ B) m) :=
  ⟨A ⋆ B, sep_ac hm, fun hm' => sep_ac hm'⟩

private theorem solve_hdr_so_focus {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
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

private theorem drv_storeInt_workBase_reg_fc {workPtr workBase workCap : BitVec 64} {i : Int}
    {avail padNat : Nat} {P R : Mem 64 → Prop} {m : Mem 64}
    (hwb : workBase = workPtr + BitVec.ofNat 64 padNat)
    (h8 : 8 ≤ avail) (hfit : workBase.toNat + avail < 2 ^ 64)
    (hpad : padNat ≤ workCap.toNat) (hav : avail = workCap.toNat - padNat)
    (hm : (P ⋆ region workBase avail ⋆ (region workPtr padNat ⋆ R)) m) :
    (P ⋆ region workPtr workCap.toNat ⋆ R) (m.storeInt workBase 8 i) := by
  framecalc

section HdrToRegion
attribute [local framecalc →] bvHdrMem_to_region

private theorem drv_kissat_pre_fc {wb ds : BitVec 64} {hdr : BVHdrState} {i : Int}
    {dbs : List UInt8} {P R1 R : Mem 64 → Prop} {m : Mem 64}
    (h128 : wb.toNat + 128 ≤ ds.toNat) (hk : (ds - wb).toNat = ds.toNat - wb.toNat)
    (hm : (bvHdrMem wb hdr ⋆ region (wb + 128) (ds.toNat - (wb.toNat + 128)) ⋆
      bytes ds dbs ⋆ (P ⋆ (R1 ⋆ R))) m) :
    (bytes ds dbs ⋆ region wb (ds - wb).toNat ⋆ (P ⋆ (R1 ⋆ (R ⋆ emp))))
      (m.storeInt wb 8 i) := by
  framecalc

private theorem drv_dimacs_fail_fc {workPtr wb workCap : BitVec 64} {hdr : BVHdrState}
    {i : Int} {avail padNat : Nat} {P R : Mem 64 → Prop} {m : Mem 64}
    (hwb : wb = workPtr + BitVec.ofNat 64 padNat)
    (h128 : 128 ≤ avail) (hfit : wb.toNat + avail < 2 ^ 64)
    (hpad : padNat ≤ workCap.toNat) (hav : avail = workCap.toNat - padNat)
    (hm : (bvHdrMem wb hdr ⋆ region (wb + 128) (avail - 128) ⋆
      (P ⋆ (region workPtr padNat ⋆ R))) m) :
    (P ⋆ region workPtr workCap.toNat ⋆ R) (m.storeInt wb 8 i) := by
  framecalc

end HdrToRegion

private theorem drv_blast_sep_to_region {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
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
  have h1 : (bvBlastMem cfg hdr ab so aw ht lp ⋆ (P ⋆ R)) m := sep_ac hm
  obtain ⟨m1, m2, hu, hdisj, hm1, hm2⟩ := sep_iff.mp h1
  obtain ⟨marks0, hmlen, hcoi⟩ := bvBlastMem_to_coiMem hok hlen hm_fit hm1
  have h2 : (bvCoiMem cfg.work_base cfg.aig_ptr
      (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr.aig_len.toNat))
      cfg.avail hdr (aw.take hdr.aig_len.toNat) marks0 ⋆ (P ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdisj, hcoi, hm2⟩
  exact ⟨marks0, hmlen, by framecalc using h2⟩

private theorem drv_coi_pack_fc {wb' wb ap mp : BitVec 64} {av len : Nat} {hdr : BVHdrState}
    {au : List (BitVec 64)} {ms : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (hwb : wb' = wb) (hap : hdr.aig_ptr = ap) (hmp : hdr.marks_ptr = mp)
    (hmlen : ms.length = len)
    (hm : (bvHdrMem wb' hdr ⋆ array64 hdr.aig_ptr au ⋆ bytes hdr.marks_ptr ms ⋆
      (region (wb + 128) (ap.toNat - (wb.toNat + 128)) ⋆
        region (mp + BitVec.ofNat 64 len) (wb.toNat + av - (mp.toNat + len)) ⋆ R')) m) :
    (bvCoiMem wb ap mp av hdr au ms ⋆ R') m := by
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
    gate_eq := fun i hi => by rw [List.getElem_take]; exact hw.gate_eq i hi }

private theorem bv64_marksPtr_bv (aigPtr : BitVec 64) (aigLen : BitVec 32)
    (haig_toNat : aigPtr.toNat + 8 * aigLen.toNat < 2 ^ 64) :
    aigPtr + (aigLen.setWidth 64 <<< OfNat.ofNat 3) =
      aigPtr + BitVec.ofNat 64 (8 * aigLen.toNat) := by
  apply BitVec.eq_of_toNat_eq
  wnf
  try simp only [show (2 ^ OfNat.ofNat 3 : Nat) = 8 from rfl] at *
  try omega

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
  apply BitVec.eq_of_toNat_eq
  show (so'.getD (u32At progBytes 5) 0#32).toNat = 0
  have _ := htu.2.2.2.2.2.2.2.2.2
  omega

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
    have _ := cfg.work_base.isLt; have _ := hok'.atom_align; have _ := hok'.slice_align
    have _ := hok'.nv_lt; have _ := hok'.nn_lt
    rw [hok'.aig_ptr_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hmptr_64 : cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat < 2 ^ 64 := by omega
  have hmptr_bv : hdr'.aig_ptr + (hdr'.aig_len.setWidth 64 <<< OfNat.ofNat 3) =
      cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat) := by
    rw [hok'.hdr_aig]; exact bv64_marksPtr_bv cfg.aig_ptr hdr'.aig_len hmptr_64
  have hmptr_toNat : (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat)).toNat =
      cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * hdr'.aig_len.toNat < 2 ^ 64), Nat.mod_eq_of_lt hmptr_64]
  have hwe_toNat : hdr'.work_end.toNat = cfg.work_base.toNat + cfg.avail := by
    rw [hok'.hdr_we, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : cfg.avail < 2 ^ 64), Nat.mod_eq_of_lt hfit_c]
  exact ⟨haig_le_cap, haig_bd, htot_c, haig_toNat, hmptr_64, hmptr_bv, hmptr_toNat, hwe_toNat⟩

private theorem solve_with_unfocus {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {P : Mem 64 → Prop} {m' : Mem 64}
    (hP : P m') (hk : P m' → wp Γ Q X e m') : wp Γ Q X e m' :=
  hk hP

private theorem bv64_sub_of_le_bv {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    a - b = BitVec.ofNat 64 (a.toNat - b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) a.isLt)]

private theorem bv_u64max_sub_bv (p : BitVec 64) :
    (18446744073709551615 : BitVec 64) - p = BitVec.ofNat 64 (2 ^ 64 - 1 - p.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hp := p.isLt
  have hmax : (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
  have hle : p ≤ (18446744073709551615 : BitVec 64) := by
    rw [BitVec.le_def, hmax]; generalize (2 ^ 64 : Nat) = M at *; omega
  have hlt : 2 ^ 64 - 1 - p.toNat < 2 ^ 64 := by generalize (2 ^ 64 : Nat) = M at *; omega
  rw [BitVec.toNat_sub_of_le hle, hmax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem bv_pad_bv (workPtr : BitVec 64) :
    (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64))) &&& (7 : BitVec 64)) =
      BitVec.ofNat 64 ((8 - workPtr.toNat % 8) % 8) := by
  apply BitVec.eq_of_toNat_eq
  have hmod := bv64_pad_eq workPtr
  rw [hmod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

/-! ## 2. `bv_solve_bytes_wp` -/

local macro "bv_solve_coi_dimacs_kissat" hCoi:ident hDimacs:ident hKissat:ident
    progPtr:ident progBytes:ident workPtr:ident workBase:ident padNat:ident R:ident hQ:ident
    hwc_ge:ident hav_ge:ident hwb_avail_fit:ident hp:ident cfg:ident hcfg_wb:ident hcfg_wb':ident
    hcfg_av':ident hdr':ident g':ident aw':ident hok':ident haig':ident hrt_get:ident
    rootLit:ident hroot_nd:ident hroot_idx:ident htu_root0:ident hr_ne0:ident
    haig_len_eq:ident haig_le_cap:ident haig_bd:ident htot_c:ident haig_toNat:ident
    hmptr_toNat:ident hwe_toNat:ident hfit_c:ident marksPtr:ident hdr'':ident hok'':ident
    hm2_bl':ident hc:ident : tactic => `(tactic| (
  have _ := $hwc_ge; have _ := $htot_c; have _ := $haig_toNat
  have _ := $hmptr_toNat; have _ := $hwe_toNat
  dsimp only [$hdr'':ident] at $hc:ident
  repeat (first
    | rw [BitVec.toNat_ofNat] at $hc:ident
    | rw [BitVec.toNat_setWidth] at $hc:ident
    | rw [Nat.mod_eq_of_lt (by have := ($hdr').work_end.isLt; omega :
        ($hdr').work_end.toNat - ($marksPtr).toNat < 2 ^ 64)] at $hc:ident
    | rw [Nat.mod_eq_of_lt (by have := ($hdr').aig_len.isLt; omega)] at $hc:ident)
  have hm_fit_coi : 128 + ($cfg).atom_bytes + ($cfg).slice_bytes +
      8 * ($hdr').aig_len.toNat + ($hdr').aig_len.toNat ≤ ($cfg).avail := by
    omega
  clear $hc:ident
  obtain ⟨marks0, hm0_len, hm_coi⟩ :=
    drv_blast_to_coi_split_fc $hok'' ($hok'').hdr_aig rfl rfl $haig_le_cap hm_fit_coi $hm2_bl'
  change marks0.length = ($hdr').aig_len.toNat at hm0_len
  clear $hm2_bl'
  rw [($hrt_get)]
  drv_call $hCoi
  refine ⟨$hdr'', $g', ($aw').take ($hdr').aig_len.toNat, marks0,
    region (($cfg).work_base + 128) (($cfg).aig_ptr.toNat - (($cfg).work_base.toNat + 128)) ⋆
      region ($marksPtr + BitVec.ofNat 64 ($hdr').aig_len.toNat)
        (($cfg).work_base.toNat + ($cfg).avail - (($marksPtr).toNat + ($hdr').aig_len.toNat)) ⋆
      (bytes $progPtr $progBytes ⋆ (region $workPtr $padNat ⋆ $R)),
    ($haig').wf, ($haig').num_atoms_eq, $haig_len_eq, $haig_bd,
    aigWordsMatch_take ($haig').words_match $haig_len_eq
      (by rw [($hok').aig_len_eq]; exact $haig_le_cap),
    by rw [List.length_take_of_le (by rw [($hok').aig_len_eq]; exact $haig_le_cap)],
    hm0_len,
    fun h0 => by
      have h0' : $marksPtr = 0#64 := h0
      have hmp_nat_ := $hmptr_toNat
      rw [h0', BitVec.toNat_zero] at hmp_nat_; omega,
    by show ($marksPtr).toNat + marks0.length < 2 ^ 64; omega,
    by rw [← ($hcfg_wb)]; exact sep_ac hm_coi,
    fun marks1 m3 hm1_len _ hm3 => ?_⟩
  have hroot_lt_aig : ($rootLit >>> 1).toNat < ($hdr'').aig_len.toNat := by
    have hnd_ := $hroot_nd
    rw [($haig_len_eq)]; unfold NodeDenotes at hnd_
    rw [($hp).root_get] at hnd_
    show (List.getD _ ($hdr').root_node.toNat 0#32 >>> 1).toNat < _
    rw [($hroot_idx)]; exact hnd_.1
  dsimp only
  drv_call $hDimacs
  have hlen_take' : (($aw').take ($hdr').aig_len.toNat).length = ($hdr').aig_len.toNat :=
    List.length_take_of_le (($hok').aig_len_eq ▸ $haig_le_cap)
  have hm1_len' : marks1.length = ($hdr').aig_len.toNat := hm1_len
  refine ⟨($cfg).work_base, ($cfg).aig_ptr, $marksPtr, ($cfg).avail, $hdr'', $g',
    ($aw').take ($hdr').aig_len.toNat, marks1,
    bytes $progPtr $progBytes ⋆ (region $workPtr $padNat ⋆ $R),
    ($hcfg_wb).symm, $hfit_c, ($hok'').hdr_wb, ($hok'').hdr_we,
    ($hok'').hdr_aig, rfl, by omega, by rw [hlen_take'],
    by rw [hlen_take', hm1_len']; omega,
    ($haig').wf, ($haig').num_atoms_eq, $haig_len_eq, $haig_bd,
    aigWordsMatch_take ($haig').words_match $haig_len_eq
      (by rw [($hok').aig_len_eq]; exact $haig_le_cap),
    hlen_take', hm1_len, hroot_lt_aig,
    fun h0 => by
      have h0' : $marksPtr = 0#64 := h0
      have hmp_nat_ := $hmptr_toNat
      rw [h0', BitVec.toNat_zero] at hmp_nat_; omega,
    drv_coi_pack_fc ($hcfg_wb').symm ($hok'').hdr_aig rfl hm1_len' hm3,
    fun ret hdr3 m4 => ⟨?_, ?_⟩⟩
  · rintro hret_t_ ⟨hvalid, hdend, hdlen, h128, hm4⟩
    subst hret_t_
    rw [($hcfg_wb')] at hm4
    obtain ⟨F_d_, hm_d_, hunf_d_⟩ := solve_hdr_only_focus4 hm4
    clear hm4
    sym =>
      fsteps
      all_goals
        tactic =>
          first
          | contradiction
          | (have hm4 := hunf_d_ hm_d_; try clear hm_d_; clear hunf_d_
             have hlen64 : (hdr3.dimacs_len.setWidth 64).toNat =
                 (encodeDimacs (Ref.Tseitin.tseitin $g' (marksToBool marks1)
                   (UInt32.ofBitVec $rootLit))).length := by
               rw [BitVec.toNat_setWidth,
                 Nat.mod_eq_of_lt (by have := hdr3.dimacs_len.isLt; omega), hdlen]
             have hkcap : (hdr3.dimacs_start - ($cfg).work_base).toNat =
                 hdr3.dimacs_start.toNat - ($cfg).work_base.toNat :=
               BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
             have hkcap_wb := $hcfg_wb' ▸ hkcap
             have h128_wb : ($workBase).toNat + 128 ≤ hdr3.dimacs_start.toNat :=
               $hcfg_wb' ▸ h128
             drv_call $hKissat
             refine ⟨encodeDimacs (Ref.Tseitin.tseitin $g' (marksToBool marks1)
                 (UInt32.ofBitVec $rootLit)),
               bytes $progPtr $progBytes ⋆ (region $workPtr $padNat ⋆ ($R ⋆ emp)),
               hlen64,
               by rw [hdend, ($hcfg_wb'), ($hcfg_av')]; exact $hwb_avail_fit,
               by change ($workBase).toNat + (hdr3.dimacs_start - $workBase).toNat < 2 ^ 64
                  rw [hkcap_wb]
                  have hdend_wb := hdend
                  rw [($hcfg_wb'), ($hcfg_av')] at hdend_wb
                  have _ := $hwb_avail_fit
                  omega,
               drv_kissat_pre_fc h128_wb hkcap_wb hm4,
               fun r m5 hm5 hr_unsat => ?_⟩
             exact ($hQ).val r m5
               (drv_kissat_post_fc (wb := $workBase) (padNat := $padNat) rfl
                 (by rw [← ($hcfg_wb'), ← ($hcfg_av')]; exact hdend)
                 hkcap_wb (by omega) $hwb_avail_fit (by omega) rfl hm5)
               (fun hr20 => prog_unsat_of_dimacs_unsat ($haig').wf $hp $hroot_nd
                 (by rw [← ($hroot_idx)]; exact hvalid)
                 (by rw [← ($hroot_idx)]; exact hr_unsat hr20))
               fun htu => absurd ($htu_root0 htu) $hr_ne0)
  · rintro hret_f_ hm4
    subst hret_f_
    rw [($hcfg_wb'), ($hcfg_av')] at hm4
    obtain ⟨F_d_, hm_d_, hunf_d_⟩ := solve_hdr_only_focus3 hm4
    clear hm4
    sym =>
      fsteps
      all_goals
        tactic =>
          first
          | contradiction
          | (have hm4 := hunf_d_ hm_d_; try clear hm_d_; clear hunf_d_
             exact ($hQ).val 0#64 _
               (drv_dimacs_fail_fc (padNat := $padNat) rfl $hav_ge $hwb_avail_fit
                 (by omega) rfl hm4)
               (fun h => absurd h (by decide))
               fun htu => absurd ($htu_root0 htu) $hr_ne0)))

/-- WP soundness proof for `bv_solve_bytes` against `bvSolveBytesSpec`. -/
public theorem bv_solve_bytes_wp (Γ : Env)
    (hValidate : Γ.Has "bv_validate" bvValidateSpec)
    (hInit : Γ.Has "bv_init_workspace" bvInitWorkspaceSpec)
    (hEvalProg : Γ.Has "bv_eval_program" bvEvalProgramSpec)
    (hCoi : Γ.Has "bv_coi_mark" bvCoiMarkSpec)
    (hDimacs : Γ.Has "bv_dimacs_write" bvDimacsWriteSpec)
    (hKissat : Γ.Has "kissat_solve_bytes" kissatSolveBytesUnsatSpec) :
    bvSolveBytesSpec.Le (Func.wp Γ bv_solve_bytes_body) := by
  rintro ⟨progPtr, progLen, workPtr, workCap, fuel, ⟨⟩⟩ m Q X ⟨progBytes, R, hplen, hm, hQ_raw⟩
  unfold Func.wp bv_solve_bytes_body
  have hQ := HideProp.mk hQ_raw; clear hQ_raw
  let padNat := (8 - workPtr.toNat % 8) % 8
  have hpad_lt8 : padNat < 8 := Nat.mod_lt _ (by decide)
  sym =>
   fstep; fstep
   · fsteps
     tactic =>
       exact hQ.val 0#64 m hm (fun h => absurd h (by decide))
         fun htu => (htu.1 (by bv_omega)).elim
   · fstep; fstep
     · fsteps
       tactic =>
         exact hQ.val 0#64 m hm (fun h => absurd h (by decide))
           fun htu => (htu.2.1 (by bv_omega)).elim
     · fstep; fstep
       · fsteps
         tactic =>
           exact hQ.val 0#64 m hm (fun h => absurd h (by decide))
             fun htu => (htu.2.2.1 (by bv_omega)).elim
       · fstep
         ftactic =>
           rename_i hc_f0 hc_p0
           have hpptr : progPtr ≠ 0#64 := hc_p0
           clear hc_f0 hc_p0 hc
           rw [bv_u64max_sub_bv workPtr]
         fstep; fstep
         · fsteps
           tactic =>
             have hsub_lt : 2 ^ 64 - 1 - workPtr.toNat < 2 ^ 64 := by
               have hw := workPtr.isLt; generalize (2 ^ 64 : Nat) = M at hw ⊢; omega
             try rw [BitVec.toNat_ofNat] at hc
             rw [Nat.mod_eq_of_lt hsub_lt] at hc
             exact hQ.val 0#64 m hm (fun h => absurd h (by decide)) fun htu => by
               have hfit := htu.2.2.2.2.1
               generalize (2 ^ 64 : Nat) = M at hfit hc; omega
         · fstep; fstep; fstep
           ftactic =>
             have hsub_lt : 2 ^ 64 - 1 - workPtr.toNat < 2 ^ 64 := by
               have hw := workPtr.isLt; generalize (2 ^ 64 : Nat) = M at hw ⊢; omega
             try rw [BitVec.toNat_ofNat] at hc
             rw [Nat.mod_eq_of_lt hsub_lt] at hc
             have hwc_fit : workPtr.toNat + workCap.toNat < 2 ^ 64 := by
               have hw := workPtr.isLt
               generalize (2 ^ 64 : Nat) = M at hw hc ⊢; omega
             clear hc hsub_lt
             rw [bv_pad_bv workPtr]
           fsteps_nogrp
           · tactic =>
               have hpad128_lt : padNat + 128 < 2 ^ 64 :=
                 Nat.lt_trans (Nat.add_lt_add_right hpad_lt8 128) (by decide)
               simp only [BitVec.reduceToNat] at hc
               try rw [BitVec.toNat_ofNat] at hc
               try rw [Nat.mod_eq_of_lt (Nat.lt_trans hpad_lt8 (by decide))] at hc
               try rw [Nat.mod_eq_of_lt hpad128_lt] at hc
               exact hQ.val 0#64 m hm (fun h => absurd h (by decide)) fun htu => by
                 have := htu.2.2.2.2.2.1; omega
           · tactic =>
              have hpad128_lt : padNat + 128 < 2 ^ 64 :=
                Nat.lt_trans (Nat.add_lt_add_right hpad_lt8 128) (by decide)
              simp only [BitVec.reduceToNat] at hc
              try rw [BitVec.toNat_ofNat] at hc
              try rw [Nat.mod_eq_of_lt (Nat.lt_trans hpad_lt8 (by decide))] at hc
              try rw [Nat.mod_eq_of_lt hpad128_lt] at hc
              have _ := hwc_fit
              have hwc_ge : padNat + 128 ≤ workCap.toNat := by omega
              clear hc
              let workBase := workPtr + BitVec.ofNat 64 padNat
              let avail := workCap.toNat - padNat
              have hav_ge : 128 ≤ avail := by omega
              have hav_8 : 8 ≤ avail := by omega
              have _ : workBase.toNat = workPtr.toNat + padNat := by
                dsimp only [workBase]
                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : workPtr.toNat + padNat < 2 ^ 64)]
              have hwb_avail_fit : workBase.toNat + avail < 2 ^ 64 := by omega
              have hm_pad : (bytes progPtr progBytes ⋆
                  (region workBase avail ⋆ (region workPtr padNat ⋆ R))) m := by
                framecalc using hm
              clear hm
              have hav_bv : workCap - BitVec.ofNat 64 padNat = BitVec.ofNat 64 avail := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                  rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64)]; omega)),
                  BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
              rw [hav_bv]
              drv_call hValidate
              refine ⟨progBytes, region workBase avail ⋆ (region workPtr padNat ⋆ R),
                hplen, hm_pad, fun r hr => ?_⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hr_t : r = true := by cases r <;> first | rfl | contradiction
                    obtain ⟨_, hprog_fit, hv⟩ := hr.mp hr_t
                    obtain ⟨vars, cwords, nodes, prog, hp⟩ := validBVP1_parse hv
                    drv_call hInit
                    have hav64 : (BitVec.ofNat 64 avail).toNat = avail := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
                    refine ⟨progBytes, vars, cwords, nodes, prog, region workPtr padNat ⋆ R,
                      rfl, hp, hprog_fit, by rw [hav64]; exact hwb_avail_fit,
                      by rw [hav64]; exact sep_ac hm_pad, drv_split_init ?_ ?_⟩
                    · intro cfg hdr ab so aw ht lp m1 hcfg_wb hcfg_av hoom1 hinv1 hm1
                      have hcfg_wb' : cfg.work_base = workBase := hcfg_wb
                      have hcfg_av' : cfg.avail = avail := by
                        rw [hcfg_av, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
                      sym =>
                        fsteps_nogrp
                        all_goals
                          tactic =>
                            first
                            | contradiction
                            | (drv_call hEvalProg
                               refine ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr,
                                 ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩, ab, so, aw, ht, lp,
                                 region workPtr padNat ⋆ R, hcfg_wb.symm, hoom1, hinv1, hm1,
                                 fun ret hdr' g' so' aw' ht' lp' m2 hok' haig' _ _ hret_t
                                   hconst hm2 => ?_⟩
                               cases ret
                               · have hm2_reg := drv_blast_sep_to_region hok' hcfg_wb' hcfg_av' hm2
                                 clear hm2
                                 sym =>
                                   fsteps
                                   all_goals
                                     tactic =>
                                       first
                                       | contradiction
                                       | exact hQ.val 0#64 _
                                           (drv_storeInt_workBase_reg_fc rfl hav_8 hwb_avail_fit
                                             (by omega) rfl hm2_reg)
                                           (fun h => absurd h (by decide)) fun htu => by
                                             have hbc : ∀ i < cfg.n_nodes, u32At progBytes
                                                 (nodesOff cfg.n_vars hdr.n_cwords.toNat +
                                                   5 * i) = opBConst := by
                                               intro i hi; rw [hinv1.nv_eq, hinv1.nc_eq]
                                               exact htu.2.2.2.2.2.2.2.2.1 i
                                                 (by rw [← hinv1.nn_eq]; exact hi)
                                             exact absurd (hconst hbc).1 (by decide)
                               · obtain ⟨hoom', hinv'⟩ := hret_t rfl
                                 have hrt_lt_nn : hdr'.root_node.toNat < cfg.n_nodes := by
                                   rw [hinv'.root_eq, hinv'.nn_eq]; exact hp.valid.root_lt
                                 have hrt_len : hdr'.root_node.toNat < so'.length := by
                                   rw [hok'.so_len]; exact hrt_lt_nn
                                 let rootLit := so'.getD hdr'.root_node.toNat 0#32
                                 have hrt_get : so'[hdr'.root_node.toNat]'hrt_len = rootLit :=
                                   list_getD_eq_getElem so' 0#32 hrt_len
                                 have hroot_nd : NodeDenotes progBytes nodes g' so' lp'
                                     hdr'.lits_len.toNat (u32At progBytes 5) :=
                                   hinv'.prefix_ok hoom' _
                                     (by rw [hinv'.nn_eq]; exact hp.valid.root_lt)
                                 have hroot_idx : hdr'.root_node.toNat = u32At progBytes 5 :=
                                   hinv'.root_eq
                                 have htu_root0 :
                                     bvSolveTrivialUnsatCond progPtr progBytes workPtr
                                       workCap fuel → rootLit = 0#32 :=
                                   drv_tu_root_zero (cfg := cfg) (hdr := hdr) (hdr' := hdr')
                                     (hrt_lt_nn := hrt_lt_nn) (hinv1_nv := hinv1.nv_eq)
                                     (hinv1_nn := hinv1.nn_eq) (hinv1_nc := hinv1.nc_eq)
                                     (hroot_idx := hroot_idx) hconst
                                 obtain ⟨F_hs, hm_hs, hunf_hs⟩ :=
                                   solve_hdr_so_focus hcfg_wb' hok'.hdr_so hm2
                                 clear hm2
                                 sym =>
                                   fsteps_nogrp
                                   · tactic =>
                                       have hr0 : rootLit = 0#32 := by
                                         rw [← hrt_get]; bv_omega
                                       have hm2_reg := drv_blast_sep_to_region hok'
                                         hcfg_wb' hcfg_av' (hunf_hs hdr' m2 hm_hs)
                                       exact hQ.val 20#64 m2 (by framecalc using hm2_reg)
                                         (fun _ => prog_unsat_of_root_false hp hroot_nd
                                           (fun ρ => by
                                             rw [← hroot_idx]
                                             change g'.evalLit ρ
                                               (UInt32.ofBitVec rootLit) = false
                                             rw [hr0]; exact Aig.evalLit_zero g' ρ))
                                         (fun _ => rfl)
                                   · tactic =>
                                       have hr1 : rootLit = 1#32 := by
                                         rw [← hrt_get]; bv_omega
                                       have hm2_reg := drv_blast_sep_to_region hok'
                                         hcfg_wb' hcfg_av' (hunf_hs hdr' m2 hm_hs)
                                       exact hQ.val 10#64 _
                                         (drv_storeInt_workBase_reg_fc rfl hav_8
                                           hwb_avail_fit (by omega) rfl hm2_reg)
                                         (fun h => absurd h (by decide))
                                         fun htu =>
                                           absurd (htu_root0 htu) (by rw [hr1]; decide)
                                   · tactic =>
                                       rename_i hm_st_
                                       have hr_ne0 : rootLit ≠ 0#32 := by
                                         rw [← hrt_get]; bv_omega
                                       have haig_len_eq : hdr'.aig_len.toNat =
                                           g'.A + 1 + g'.nodes.size := haig'.aig_len_eq
                                       obtain ⟨haig_le_cap, haig_bd, htot_c, haig_toNat,
                                           _, hmptr_bv, hmptr_toNat, hwe_toNat⟩ :=
                                         drv_marksPtr_bounds hok' haig' haig_len_eq
                                       have hfit_c : cfg.work_base.toNat + cfg.avail <
                                           2 ^ 64 := hok'.fit
                                       let marksPtr := cfg.aig_ptr +
                                         BitVec.ofNat 64 (8 * hdr'.aig_len.toNat)
                                       have hmptr_nat : marksPtr.toNat =
                                           cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat :=
                                         hmptr_toNat
                                       let hdr'' : BVHdrState :=
                                         { hdr' with marks_ptr := marksPtr }
                                       have hok'' :
                                           BVWorkspaceOk cfg hdr'' ab so' aw' ht' lp' :=
                                         { hok' with }
                                       refine solve_with_unfocus (hunf_hs hdr'' _ (by
                                         dsimp only [hdr'', marksPtr]
                                         rw [← hmptr_bv]; framecalc)) fun hm2_bl' => ?_
                                       try clear hm_hs
                                       clear hm_st_ F_hs hunf_hs
                                       refine wp_join0 (fun ml =>
                                           (bytes progPtr progBytes ⋆
                                             bvBlastMem cfg hdr'' ab so' aw' ht' lp' ⋆
                                             (region workPtr padNat ⋆ R)) ml) ?_ ?_
                                       · intro _ ml hml
                                         have hml_reg := drv_blast_sep_to_region hok''
                                           hcfg_wb' hcfg_av' hml
                                         clear hml
                                         sym =>
                                           fsteps
                                           tactic =>
                                             exact hQ.val 0#64 _
                                               (drv_storeInt_workBase_reg_fc rfl hav_8
                                                 hwb_avail_fit (by omega) rfl hml_reg)
                                               (fun h => absurd h (by decide))
                                               fun htu => absurd (htu_root0 htu) hr_ne0
                                       · intro Js hJs
                                         obtain ⟨F_mp, hm_mp, hunf_mp⟩ :=
                                           solve_hdr_so_focus hcfg_wb' hok''.hdr_so hm2_bl'
                                         clear hm2_bl'
                                         sym =>
                                           fstep; fstep; fstep; fstep; fstep; fstep
                                           · fsteps
                                             tactic =>
                                               try apply hJs
                                               exact hunf_mp hdr'' _ hm_mp
                                           · tactic =>
                                               have hmp_le_we :
                                                   marksPtr.toNat ≤ hdr'.work_end.toNat := by
                                                 dsimp only [hdr''] at hc; omega
                                               clear hc
                                               have hwe_sub_bv : hdr''.work_end - marksPtr =
                                                   BitVec.ofNat 64
                                                     (hdr'.work_end.toNat - marksPtr.toNat) :=
                                                 bv64_sub_of_le_bv hmp_le_we
                                               sym =>
                                                 fstep; fstep; fstep; fstep
                                                 fstep; ftactic => try rw [hwe_sub_bv]
                                                 fstep; ftactic => try rw [hwe_sub_bv]
                                                 fstep; ftactic => try rw [hwe_sub_bv]
                                                 fstep; ftactic => try rw [hwe_sub_bv]
                                                 fsteps
                                                 · tactic =>
                                                     try apply hJs
                                                     exact hunf_mp hdr'' _ hm_mp
                                                 · tactic =>
                                                     have hm2_bl' := hunf_mp hdr'' _ hm_mp
                                                     clear F_mp hm_mp hunf_mp
                                                     bv_solve_coi_dimacs_kissat hCoi hDimacs
                                                       hKissat progPtr progBytes workPtr
                                                       workBase padNat R hQ hwc_ge hav_ge
                                                       hwb_avail_fit hp cfg hcfg_wb hcfg_wb'
                                                       hcfg_av' hdr' g' aw' hok' haig' hrt_get
                                                       rootLit hroot_nd hroot_idx htu_root0
                                                       hr_ne0 haig_len_eq haig_le_cap haig_bd
                                                       htot_c haig_toNat hmptr_nat hwe_toNat
                                                       hfit_c marksPtr hdr'' hok'' hm2_bl' hc)
                    · intro hnf
                      sym =>
                        fsteps
                        all_goals
                          tactic =>
                            first
                            | contradiction
                            | exact hQ.val 0#64 _
                                (drv_storeInt_workBase_reg_fc rfl hav_8 hwb_avail_fit
                                  (by omega) rfl (sep_ac hm_pad))
                                (fun h => absurd h (by decide))
                                fun htu => by
                                  rw [hav64] at hnf; exact absurd htu.2.2.2.2.2.2.2.1 hnf
                · tactic =>
                    have hr_f : r = false := by cases r <;> first | rfl | contradiction
                    exact hQ.val 0#64 _
                      (drv_storeInt_workBase_reg_fc rfl hav_8 hwb_avail_fit (by omega) rfl
                        (sep_ac hm_pad))
                      (fun h => absurd h (by decide)) fun htu => by
                        have htrue : false = true :=
                          (hr_f ▸ hr).mpr ⟨hpptr, htu.2.2.2.1, htu.2.2.2.2.2.2.1⟩
                        cases htrue

end LeanQbe.T.Examples.Bitblast.Proofs.Driver
