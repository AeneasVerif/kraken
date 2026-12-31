/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver
public import LeanQbe.T.Examples.Bitblast.Spec.Validate
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.DriverTemplates
public import LeanQbe.T.Examples.Bitblast.Src.Driver
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# WP Soundness Proof for `bv_solve_bytes` (`Proofs.Driver.bv_solve_bytes`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_solve_bytes` against `bvSolveBytesSpec`,
chaining validation, workspace initialization, evaluation, COI marking, DIMACS emission,
`kissat_solve_bytes`, and end-to-end UNSAT soundness plus concrete trivial-UNSAT completeness
(`bvSolveTrivialUnsatCond → r = 20#64`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Driver

open Std Std.ExtHashMap Std.Internal.Sat Std.Tactic.BVDecide LeanQbe.T FC.Head
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Driver LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-! ## 1. Pure Arithmetic, Separation, & Workspace Memory Micro-Kit -/

private theorem lt64_of_lt32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem zext64_nat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt64_of_lt32 x.isLt)]
private theorem z3264 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i32} {va : BitVec 32} {k : K1 rs i64} (ha : a.val = va)
    (h : wp Γ Q X (k (va.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (a, ())) k) m := head_wp_zext ha (by decide) h
private theorem addr_off_i32 (base : BitVec 64) (x : BitVec 32) :
    base + x.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (4 * x.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, zext64_nat, show (4#64 : BitVec 64).toNat = 4 from rfl,
    BitVec.toNat_ofNat, Nat.mul_comm]
private theorem sep_rot3 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (B ⋆ (A ⋆ C)) m := by
  rw [sep_comm A B, sep_assoc] at h; exact h
private theorem sep_rot3_inv {A B C : Mem 64 → Prop} {m : Mem 64} (h : (B ⋆ (A ⋆ C)) m) :
    (A ⋆ B ⋆ C) m := by
  rw [← sep_assoc, sep_comm B A] at h; exact h
private theorem sep_mid_l {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ (C ⋆ D)) m) :
    (B ⋆ (A ⋆ (C ⋆ D))) m := sep_rot3 h
private theorem sep_mid_l_inv {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (B ⋆ (A ⋆ (C ⋆ D))) m) :
    (A ⋆ B ⋆ (C ⋆ D)) m := sep_rot3_inv h
private theorem sep_hdr_pull4 {H A B C : Mem 64 → Prop} {m : Mem 64} (h : (H ⋆ A ⋆ B ⋆ C) m) :
    (H ⋆ (A ⋆ B ⋆ C)) m := by rw [sep_assoc H A B, sep_assoc H (A ⋆ B) C] at h; exact h
private theorem sep_hdr_push4 {H A B C : Mem 64 → Prop} {m : Mem 64} (h : (H ⋆ (A ⋆ B ⋆ C)) m) :
    (H ⋆ A ⋆ B ⋆ C) m := by rw [← sep_assoc H (A ⋆ B) C, ← sep_assoc H A B] at h; exact h
private theorem sep_hdr_pull3 {H A B : Mem 64 → Prop} {m : Mem 64} (h : (H ⋆ A ⋆ B) m) :
    (H ⋆ (A ⋆ B)) m := by rw [sep_assoc H A B] at h; exact h
private theorem sep_hdr_push3 {H A B : Mem 64 → Prop} {m : Mem 64} (h : (H ⋆ (A ⋆ B)) m) :
    (H ⋆ A ⋆ B) m := by rw [← sep_assoc H A B] at h; exact h

private theorem bv64_max_sub_nat (x : BitVec 64) :
    ((0xFFFFFFFFFFFFFFFF : BitVec 64) - x).toNat = 2 ^ 64 - 1 - x.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_pred_of_lt x.isLt))]; rfl
private theorem bv64_pad8_bv (x : BitVec 64) :
    ((8 : BitVec 64) - (x &&& (7 : BitVec 64))) &&& (7 : BitVec 64) =
      BitVec.ofNat 64 ((8 - x.toNat % 8) % 8) := by
  have h7 : (x &&& (7 : BitVec 64)).toNat = x.toNat % 8 := by
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hle : (x &&& (7 : BitVec 64)).toNat ≤ (8 : BitVec 64).toNat := by
    rw [h7]; exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), h7,
    show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
private theorem drv_split_init {P A B : Prop} (ha : A) (hb : ¬ P → B) :
    (P → A) ∧ (¬ P → A ∧ B) := ⟨fun _ => ha, fun h => ⟨ha, hb h⟩⟩
private theorem bvBlastMem_so_pull {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {P R : Mem 64 → Prop} {m : Mem 64} (hso : hdr.slice_off_ptr = cfg.work_base +
      BitVec.ofNat 64 (128 + cfg.atom_bytes))
    (hm : (P ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆ R) m) :
    ∃ F, (array (t := i32) hdr.slice_off_ptr so ⋆ F) m := by
  have hm1 := sep_rot3 hm; unfold bvBlastMem at hm1; rw [← hso] at hm1
  rw [sep_assoc _ (region _ (cfg.lits_bytes - 4 * cfg.lits_cap)),
    sep_assoc _ (array (t := i32) cfg.lits_ptr lp),
    sep_assoc _ (array (t := i32) cfg.ht_ptr ht),
    sep_assoc _ (array64 cfg.aig_ptr aw),
    sep_assoc _ (region _ (cfg.slice_bytes - 4 * cfg.n_nodes)),
    sep_assoc _ (array (t := i32) hdr.slice_off_ptr so),
    sep_comm _ (array (t := i32) hdr.slice_off_ptr so ⋆ _),
    sep_assoc (array (t := i32) hdr.slice_off_ptr so)] at hm1
  exact ⟨_, hm1⟩

private theorem blast_hdr_focus {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {P R : Mem 64 → Prop} {m : Mem 64} (hm : (P ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆ R) m) :
    ∃ F, (bvHdrMem cfg.work_base hdr ⋆ F) m ∧ ∀ hdr1 m',
      (bvHdrMem cfg.work_base hdr1 ⋆ F) m' → (P ⋆ bvBlastMem cfg hdr1 ab so aw ht lp ⋆ R) m' := by
  have h1 := sep_rot3 hm
  rw [show bvBlastMem cfg hdr ab so aw ht lp =
      bvBlastMemAt cfg.work_base cfg hdr ab so aw ht lp from rfl,
    bvBlastMemAt_hdr_left, sep_assoc] at h1
  exact ⟨_, h1, fun hdr1 m' hm' => by
    rw [← sep_assoc, ← bvBlastMemAt_hdr_left] at hm'; exact sep_rot3_inv hm'⟩

private theorem region_store_i64 {a : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (v : BitVec 64) (h8 : 8 ≤ n) (hn : n ≤ 2 ^ 64) (hm : (region a n ⋆ F) m) :
    storeOk m i64 a ∧ (region a n ⋆ F) (storeMem m i64 a v) := by
  rw [show n = 8 + (n - 8) from (Nat.add_sub_of_le h8).symm,
    region_split (by rw [Nat.add_sub_of_le h8]; exact hn), sep_assoc] at hm ⊢
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 1 (by decide) h1
  have h1' : (array64 a xs ⋆ (region (a + 8#64) (n - 8) ⋆ F)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hxs, h2⟩
  have hs := store_array64 (i := 0) v (by rw [hlen]; decide) h1'
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at hs
  refine ⟨hs.1, sep_mono (fun _ h => ?_) hs.2⟩
  have hr := array64_to_region (by rw [List.length_set, hlen]; decide) h
  rwa [List.length_set, hlen] at hr

private theorem drv_merge_pad_reg {workPtr workBase workCap : BitVec 64} {avail padNat : Nat}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hwb : workBase = workPtr + BitVec.ofNat 64 padNat)
    (hpad : padNat ≤ workCap.toNat) (hav : avail = workCap.toNat - padNat)
    (hm : (P ⋆ region workBase avail ⋆ (region workPtr padNat ⋆ R)) m) :
    (P ⋆ region workPtr workCap.toNat ⋆ R) m := by
  have hm1 : ((region workPtr padNat ⋆ region (workPtr + BitVec.ofNat 64 padNat) avail) ⋆
      (P ⋆ R)) m := by
    rw [← hwb]
    rw [sep_comm P (region workBase avail), sep_assoc (region workBase avail) P,
      ← sep_assoc P (region workPtr padNat) R, sep_comm P (region workPtr padNat),
      sep_assoc (region workPtr padNat) P R, ← sep_assoc (region workBase avail),
      sep_comm (region workBase avail)] at hm
    exact hm
  rw [region_merge_eq (n := workCap.toNat) (by rw [hav]; exact Nat.add_sub_of_le hpad)
    (Nat.le_of_lt workCap.isLt)] at hm1
  exact sep_rot3_inv hm1

private theorem drv_store_wb_reg {workPtr workBase workCap : BitVec 64} {avail padNat : Nat}
    {P R : Mem 64 → Prop} {m : Mem 64} (v : BitVec 64)
    (hwb : workBase = workPtr + BitVec.ofNat 64 padNat) (h8 : 8 ≤ avail)
    (hpad : padNat ≤ workCap.toNat) (hav : avail = workCap.toNat - padNat)
    (hm : (P ⋆ region workBase avail ⋆ (region workPtr padNat ⋆ R)) m) :
    storeOk m i64 workBase ∧
      (P ⋆ region workPtr workCap.toNat ⋆ R) (storeMem m i64 workBase v) := by
  have hs := region_store_i64 v h8 (Nat.le_of_lt (Nat.lt_of_le_of_lt
    (by rw [hav]; exact Nat.sub_le _ _) workCap.isLt)) (sep_rot3 hm)
  exact ⟨hs.1, drv_merge_pad_reg hwb hpad hav (sep_rot3_inv hs.2)⟩

private theorem drv_blast_to_reg {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {workBase : BitVec 64} {avail : Nat} {P R : Mem 64 → Prop} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr ab so aw ht lp) (hwb : cfg.work_base = workBase)
    (hav : cfg.avail = avail) (hm : (P ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆ R) m) :
    (P ⋆ region workBase avail ⋆ R) m := by
  subst hwb hav; exact sep_mono (fun _ => sep_mono_r fun _ => bvBlastMem_to_region hok) hm

private theorem drv_blast_to_coi_split {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {marksPtr : BitVec 64} {ab so : List (BitVec 32)} {aw : List (BitVec 64)}
    {ht lp : List (BitVec 32)} {P R : Mem 64 → Prop} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr ab so aw ht lp) (hap : hdr.aig_ptr = cfg.aig_ptr)
    (hmp : hdr.marks_ptr = marksPtr)
    (hmp_eq : marksPtr = cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr.aig_len.toNat))
    (hlen : hdr.aig_len.toNat ≤ cfg.aig_cap)
    (hm_fit : 128 + cfg.atom_bytes + cfg.slice_bytes +
      8 * hdr.aig_len.toNat + hdr.aig_len.toNat ≤ cfg.avail)
    (hm : (P ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆ R) m) :
    ∃ marks0 : List UInt8, marks0.length = hdr.aig_len.toNat ∧
      (bvHdrMem cfg.work_base hdr ⋆ array64 hdr.aig_ptr (aw.take hdr.aig_len.toNat) ⋆
        bytes hdr.marks_ptr marks0 ⋆
        (region (cfg.work_base + 128) (cfg.aig_ptr.toNat - (cfg.work_base.toNat + 128)) ⋆
        region (marksPtr + BitVec.ofNat 64 hdr.aig_len.toNat)
          (cfg.work_base.toNat + cfg.avail - (marksPtr.toNat + hdr.aig_len.toNat)) ⋆
        (P ⋆ R))) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (sep_rot3 hm)
  obtain ⟨marks0, hmlen, hcoi⟩ := bvBlastMem_to_coiMem hok hlen hm_fit hm1
  have h2 : (bvCoiMem cfg.work_base cfg.aig_ptr marksPtr cfg.avail hdr
      (aw.take hdr.aig_len.toNat) marks0 ⋆ (P ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hmp_eq ▸ hcoi, hm2⟩
  unfold bvCoiMem at h2; rw [hmlen] at h2
  rw [sep_assoc _ (region (marksPtr + BitVec.ofNat 64 hdr.aig_len.toNat) _) (P ⋆ R),
    sep_assoc (bvHdrMem cfg.work_base hdr) (region (cfg.work_base + 128) _),
    sep_comm (region (cfg.work_base + 128) _) (array64 cfg.aig_ptr _),
    ← sep_assoc (bvHdrMem cfg.work_base hdr),
    sep_assoc (bvHdrMem cfg.work_base hdr ⋆ array64 cfg.aig_ptr _) (region (cfg.work_base + 128) _)
      (bytes marksPtr marks0),
    sep_comm (region (cfg.work_base + 128) _) (bytes marksPtr marks0),
    ← sep_assoc (bvHdrMem cfg.work_base hdr ⋆ array64 cfg.aig_ptr _) (bytes marksPtr marks0)
      (region (cfg.work_base + 128) _),
    sep_assoc (bvHdrMem cfg.work_base hdr ⋆ array64 cfg.aig_ptr _ ⋆ bytes marksPtr marks0)
      (region (cfg.work_base + 128) _),
    ← sep_assoc (region (cfg.work_base + 128) _) _ (P ⋆ R)] at h2
  rw [hap, hmp]; exact ⟨marks0, hmlen, h2⟩

private theorem drv_coi_pack {wb' wb ap mp : BitVec 64} {av len : Nat} {hdr : BVHdrState}
    {au : List (BitVec 64)} {ms : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (hwb : wb' = wb) (hap : hdr.aig_ptr = ap) (hmp : hdr.marks_ptr = mp) (hmlen : ms.length = len)
    (hm : (bvHdrMem wb' hdr ⋆ array64 hdr.aig_ptr au ⋆ bytes hdr.marks_ptr ms ⋆
      (region (wb + 128) (ap.toNat - (wb.toNat + 128)) ⋆
        region (mp + BitVec.ofNat 64 len) (wb.toNat + av - (mp.toNat + len)) ⋆ R')) m) :
    (bvCoiMem wb ap mp av hdr au ms ⋆ R') m := by
  rw [hwb, hap, hmp, ← hmlen] at hm; unfold bvCoiMem
  rw [sep_assoc (region (wb + 128) _) _ R',
    ← sep_assoc (bvHdrMem wb hdr ⋆ array64 ap au ⋆ bytes mp ms) (region (wb + 128) _),
    sep_assoc (bvHdrMem wb hdr ⋆ array64 ap au) (bytes mp ms) (region (wb + 128) _),
    sep_comm (bytes mp ms) (region (wb + 128) _),
    ← sep_assoc (bvHdrMem wb hdr ⋆ array64 ap au),
    sep_assoc (bvHdrMem wb hdr) (array64 ap au) (region (wb + 128) _),
    sep_comm (array64 ap au) (region (wb + 128) _), ← sep_assoc (bvHdrMem wb hdr),
    ← sep_assoc _ (region (mp + BitVec.ofNat 64 ms.length) _) R'] at hm
  exact hm

private theorem drv_kissat_store_pre {wb ds : BitVec 64} {hdr : BVHdrState} {dbs : List UInt8}
    {P R1 R : Mem 64 → Prop} {m : Mem 64}
    (h128 : wb.toNat + 128 ≤ ds.toNat) (hk : (ds - wb).toNat = ds.toNat - wb.toNat)
    (hm : (bvHdrMem wb hdr ⋆ region (wb + 128) (ds.toNat - (wb.toNat + 128)) ⋆
      bytes ds dbs ⋆ (P ⋆ (R1 ⋆ R))) m) :
    storeOk m i64 wb ∧
      (bytes ds dbs ⋆ region wb (ds - wb).toNat ⋆ (P ⋆ (R1 ⋆ R))) (storeMem m i64 wb 0#64) := by
  have h1 : ((region wb 128 ⋆ region (wb + 128#64) (ds.toNat - (wb.toNat + 128))) ⋆
      bytes ds dbs ⋆ (P ⋆ (R1 ⋆ R))) m :=
    sep_mono (fun _ => sep_mono (fun _ => sep_mono fun _ h => bvHdrMem_to_region h)) hm
  rw [region_merge_eq (n := (ds - wb).toNat) (by
      rw [hk]; have hle : 128 ≤ ds.toNat - wb.toNat := Nat.le_sub_of_add_le' h128
      rw [Nat.sub_add_eq]; exact Nat.add_sub_of_le hle)
    (Nat.le_of_lt (ds - wb).isLt)] at h1
  have h8 : 8 ≤ (ds - wb).toNat :=
    Nat.le_trans (by decide : 8 ≤ 128) (hk ▸ Nat.le_sub_of_add_le' h128)
  have h2 : (region wb (ds - wb).toNat ⋆ (bytes ds dbs ⋆ (P ⋆ (R1 ⋆ R)))) m := by
    rw [sep_assoc] at h1; exact h1
  have hs := region_store_i64 0#64 h8 (Nat.le_of_lt (ds - wb).isLt) h2
  exact ⟨hs.1, by rw [← sep_assoc, sep_comm (region wb _)] at hs; exact hs.2⟩

private theorem drv_dimacs_fail_store {workPtr wb workCap : BitVec 64} {hdr : BVHdrState}
    {avail padNat : Nat} {P R : Mem 64 → Prop} {m : Mem 64}
    (hwb : wb = workPtr + BitVec.ofNat 64 padNat) (h128 : 128 ≤ avail)
    (hpad : padNat ≤ workCap.toNat) (hav : avail = workCap.toNat - padNat)
    (hm : (bvHdrMem wb hdr ⋆ region (wb + 128) (avail - 128) ⋆
      (P ⋆ (region workPtr padNat ⋆ R))) m) :
    storeOk m i64 wb ∧ (P ⋆ region workPtr workCap.toNat ⋆ R) (storeMem m i64 wb 0#64) := by
  have h1 : ((region wb 128 ⋆ region (wb + 128#64) (avail - 128)) ⋆
      (P ⋆ (region workPtr padNat ⋆ R))) m :=
    sep_mono (fun _ => sep_mono fun _ h => bvHdrMem_to_region h) hm
  rw [region_merge_eq (n := avail) (Nat.add_sub_of_le h128)
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (by rw [hav]; exact Nat.sub_le _ _) workCap.isLt))] at h1
  exact drv_store_wb_reg 0#64 hwb (Nat.le_trans (by decide) h128) hpad hav (sep_rot3_inv h1)

private theorem drv_kissat_post {wb ds workPtr workCap : BitVec 64} {avail padNat : Nat}
    {dbs : List UInt8} {P R : Mem 64 → Prop} {m : Mem 64}
    (hwb : wb = workPtr + BitVec.ofNat 64 padNat)
    (hdend : ds.toNat + dbs.length = wb.toNat + avail)
    (hk : (ds - wb).toNat = ds.toNat - wb.toNat)
    (hds_ge : wb.toNat ≤ ds.toNat) (hwc_fit : wb.toNat + avail < 2 ^ 64)
    (hpad : padNat ≤ workCap.toNat) (hav : avail = workCap.toNat - padNat)
    (hm : (bytes ds dbs ⋆ region wb (ds - wb).toNat ⋆ (P ⋆ (region workPtr padNat ⋆ R))) m) :
    (P ⋆ region workPtr workCap.toNat ⋆ R) m := by
  rw [hk] at hm
  have hds : ds = wb + BitVec.ofNat 64 (ds.toNat - wb.toNat) := by
    rw [← hk, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hm0 : ((region wb (ds.toNat - wb.toNat) ⋆
      bytes (wb + BitVec.ofNat 64 (ds.toNat - wb.toNat)) dbs) ⋆
      (P ⋆ (region workPtr padNat ⋆ R))) m := by
    rw [← hds, sep_comm (region wb _)]; exact hm
  have hm1 : ((region wb (ds.toNat - wb.toNat) ⋆
      region (wb + BitVec.ofNat 64 (ds.toNat - wb.toNat)) dbs.length) ⋆
      (P ⋆ (region workPtr padNat ⋆ R))) m :=
    sep_mono (fun _ => sep_mono_r fun _ h => bytes_to_region h) hm0
  have hsum : ds.toNat - wb.toNat + dbs.length = avail := by
    apply Nat.add_left_cancel (n := wb.toNat)
    rw [← Nat.add_assoc, Nat.add_sub_of_le hds_ge, hdend]
  rw [region_merge_eq (n := avail) hsum
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hwc_fit))] at hm1
  exact drv_merge_pad_reg hwb hpad hav (sep_rot3_inv hm1)

private theorem aigWordsMatch_take {g : Aig} {aigWords : List (BitVec 64)} {aigLen : Nat}
    (hw : AigWordsMatch g aigWords) (hlen : aigLen = g.A + 1 + g.nodes.size)
    (hcap : aigLen ≤ aigWords.length) : AigWordsMatch g (aigWords.take aigLen) :=
  { bound := by rw [List.length_take_of_le hcap, hlen]; exact Nat.le_refl _
    gate_eq := fun i hi => by rw [List.getElem_take]; exact hw.gate_eq i hi }

private theorem bv64_marksPtr_bv (aigPtr : BitVec 64) (aigLen : BitVec 32) :
    aigPtr + (aigLen.setWidth 64 <<< 3) = aigPtr + BitVec.ofNat 64 (8 * aigLen.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, zext64_nat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show 2 ^ 3 = 8 from rfl, Nat.mul_comm]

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
      (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * i) = opBConst := fun i hi => by
    rw [hinv1_nv, hinv1_nc]; exact htu.2.2.2.2.2.2.2.2.1 i (by rw [← hinv1_nn]; exact hi)
  have hall := (hconst hbc).2.2 hdr'.root_node.toNat hrt_lt_nn
  rw [hinv1_nv, hinv1_nc, hroot_idx] at hall
  rw [hroot_idx]; apply BitVec.eq_of_toNat_eq
  rw [hall, htu.2.2.2.2.2.2.2.2.2]; rfl

private theorem drv_marksPtr_bounds {cfg : BVWorkspaceCfg} {hdr' : BVHdrState}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {hts' lp' : List (BitVec 32)}
    {g' : Aig} (hok' : BVWorkspaceOk cfg hdr' ab so' aw' hts' lp')
    (haig' : AigInv hdr' g' aw' hts')
    (haig_len_eq : hdr'.aig_len.toNat = g'.A + 1 + g'.nodes.size) :
    hdr'.aig_len.toNat ≤ cfg.aig_cap ∧ hdr'.aig_len.toNat < bvDimacsBound ∧
    128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap + 4 * cfg.ht_slots +
      cfg.lits_bytes = cfg.avail ∧
    cfg.aig_ptr.toNat = cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes ∧
    cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat < 2 ^ 64 ∧
    (hdr'.aig_ptr + (hdr'.aig_len.setWidth 64 <<< 3) =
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
  have hfixed_le : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap ≤ cfg.avail := by
    rw [← htot_c]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hfixed_le0 : 128 + cfg.atom_bytes + cfg.slice_bytes ≤ cfg.avail :=
    Nat.le_trans (Nat.le_add_right _ _) hfixed_le
  have hfixed_64 : 128 + cfg.atom_bytes + cfg.slice_bytes < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hfixed_le0 (Nat.le_add_left _ _)) hfit_c
  have hwb_fixed_64 : cfg.work_base.toNat + (128 + cfg.atom_bytes + cfg.slice_bytes) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hfixed_le0 _) hfit_c
  have haig_toNat : cfg.aig_ptr.toNat =
      cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes := by
    rw [hok'.aig_ptr_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hfixed_64, Nat.mod_eq_of_lt hwb_fixed_64, ← Nat.add_assoc, ← Nat.add_assoc]
  have hmptr_64 : cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat < 2 ^ 64 := by
    rw [haig_toNat]
    have h8 : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * hdr'.aig_len.toNat ≤ cfg.avail :=
      Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 haig_le_cap) _) hfixed_le
    have hsum : cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes +
        8 * hdr'.aig_len.toNat =
        cfg.work_base.toNat + (128 + cfg.atom_bytes + cfg.slice_bytes +
          8 * hdr'.aig_len.toNat) := by
      rw [Nat.add_assoc cfg.work_base.toNat, Nat.add_assoc cfg.work_base.toNat,
        Nat.add_assoc cfg.work_base.toNat]
    rw [hsum]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left h8 _) hfit_c
  have hmptr_bv : hdr'.aig_ptr + (hdr'.aig_len.setWidth 64 <<< 3) =
      cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat) := by
    rw [hok'.hdr_aig]; exact bv64_marksPtr_bv cfg.aig_ptr hdr'.aig_len
  have hmptr_toNat : (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat)).toNat =
      cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hmptr_64),
      Nat.mod_eq_of_lt hmptr_64]
  have hwe_toNat : hdr'.work_end.toNat = cfg.work_base.toNat + cfg.avail := by
    rw [hok'.hdr_we, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit_c), Nat.mod_eq_of_lt hfit_c]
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
  dsimp only [Func.wp, bv_solve_bytes_body]
  let padNat := (8 - workPtr.toNat % 8) % 8
  have hpad_lt8 : padNat < 8 := Nat.mod_lt _ (by decide)
  have hpad_64 : padNat < 2 ^ 64 := Nat.lt_trans hpad_lt8 (by decide)
  apply head_wp_cmp_eq rfl rfl
  refine wp_jnz_decide (fuel = 0#64)
    (by dsimp only [Arg.val]; by_cases h : fuel = 0#64 <;> simp [h])
    (fun hf0 => head_wp_ret rfl (hQ 0#64 m hm (fun h => absurd h (by decide))
      fun htu => (htu.1 hf0).elim)) fun _ => ?_
  apply head_wp_cmp_eq rfl rfl
  refine wp_jnz_decide (progPtr = 0#64)
    (by dsimp only [Arg.val]; by_cases h : progPtr = 0#64 <;> simp [h])
    (fun hp0 => head_wp_ret rfl (hQ 0#64 m hm (fun h => absurd h (by decide))
      fun htu => (htu.2.1 hp0).elim)) fun hpptr => ?_
  apply head_wp_cmp_eq rfl rfl
  refine wp_jnz_decide (workPtr = 0#64)
    (by dsimp only [Arg.val]; by_cases h : workPtr = 0#64 <;> simp [h])
    (fun hw0 => head_wp_ret rfl (hQ 0#64 m hm (fun h => absurd h (by decide))
      fun htu => (htu.2.2.1 hw0).elim)) fun _ => ?_
  apply head_wp_sub rfl rfl; apply head_wp_cmp_ugt rfl rfl
  refine wp_jnz_decide (2 ^ 64 - 1 - workPtr.toNat < workCap.toNat)
    (by dsimp only [Arg.val]; rw [BitVec.ult, bv64_max_sub_nat workPtr])
    (fun hgt => head_wp_ret rfl (hQ 0#64 m hm (fun h => absurd h (by decide)) fun htu =>
      False.elim (Nat.not_lt.mpr
        (Nat.le_sub_of_add_le' (Nat.le_pred_of_lt htu.2.2.2.2.1)) hgt))) fun hle_cap => ?_
  have hwc_fit : workPtr.toNat + workCap.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt ((Nat.le_sub_iff_add_le' (Nat.le_pred_of_lt workPtr.isLt)).mp
      (Nat.not_lt.mp hle_cap)) (Nat.sub_lt (by decide : 0 < 2 ^ 64) (by decide : 0 < 1))
  have hpad128_lt : padNat + 128 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right hpad_lt8 128) (by decide)
  have hpad_add : (BitVec.ofNat 64 padNat + (128 : BitVec 64)).toNat = padNat + 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (128 : BitVec 64).toNat = 128 from rfl,
      Nat.mod_eq_of_lt hpad_64, Nat.mod_eq_of_lt hpad128_lt]
  refine head_wp_and rfl rfl <| head_wp_sub rfl rfl <| head_wp_and rfl rfl ?_
  dsimp only [Arg.val]; rw [bv64_pad8_bv workPtr]
  apply head_wp_add rfl rfl; apply head_wp_cmp_ult rfl rfl
  refine wp_jnz_decide (workCap.toNat < padNat + 128)
    (by dsimp only [Arg.val]; rw [BitVec.ult, hpad_add])
    (fun hlt => head_wp_ret rfl (hQ 0#64 m hm (fun h => absurd h (by decide)) fun htu =>
      False.elim (Nat.not_lt.mpr htu.2.2.2.2.2.1 hlt))) fun hge_cap => ?_
  have hwc_ge : padNat + 128 ≤ workCap.toNat := Nat.not_lt.mp hge_cap
  have hpad_le : padNat ≤ workCap.toNat := Nat.le_trans (Nat.le_add_right _ _) hwc_ge
  let workBase := workPtr + BitVec.ofNat 64 padNat
  let avail := workCap.toNat - padNat
  have hav_ge : 128 ≤ avail := Nat.le_sub_of_add_le' hwc_ge
  have hav_8 : 8 ≤ avail := Nat.le_trans (by decide) hav_ge
  have hav_64 : avail < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) workCap.isLt
  have hwb_nat : workBase.toNat = workPtr.toNat + padNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpad_64,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hpad_le _) hwc_fit)]
  have hwb_avail_fit : workBase.toNat + avail < 2 ^ 64 := by
    rw [hwb_nat, Nat.add_assoc, Nat.add_sub_of_le hpad_le]; exact hwc_fit
  have hm_pad : (bytes progPtr progBytes ⋆ region workBase avail ⋆
      (region workPtr padNat ⋆ R)) m := by
    rw [show workCap.toNat = padNat + avail from (Nat.add_sub_of_le hpad_le).symm,
      region_split (by rw [Nat.add_sub_of_le hpad_le]; exact Nat.le_of_lt workCap.isLt)] at hm
    rw [sep_assoc (bytes progPtr progBytes) (region workPtr padNat ⋆ region workBase avail) R,
      sep_assoc (region workPtr padNat) (region workBase avail) R,
      sep_comm (region workPtr padNat) (region workBase avail ⋆ R),
      sep_assoc (region workBase avail) R (region workPtr padNat),
      sep_comm R (region workPtr padNat),
      ← sep_assoc (bytes progPtr progBytes) (region workBase avail)] at hm
    exact hm
  have hav_bv : workCap - BitVec.ofNat 64 padNat = BitVec.ofNat 64 avail := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpad_64]; exact hpad_le)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpad_64, Nat.mod_eq_of_lt hav_64]
  have hav64 : (BitVec.ofNat 64 avail).toNat = avail := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav_64]
  apply head_wp_add rfl rfl; apply head_wp_sub rfl rfl; dsimp only [Arg.val]; rw [hav_bv]
  refine head_wp_call rfl (hValidate _ m _ _ ?_); dsimp only [vals, Arg.val]
  refine ⟨progBytes, region workBase avail ⋆ (region workPtr padNat ⋆ R), hplen,
    by rw [sep_assoc] at hm_pad; exact hm_pad, fun r hr => ?_⟩
  refine head_wp_jnz rfl ?_ fun hr_f => ?_
  · intro hr_t
    obtain ⟨_, hprog_fit, hv⟩ := hr.mp hr_t
    obtain ⟨vars, cwords, nodes, prog, hp⟩ := validBVP1_parse hv
    refine head_wp_call rfl (hInit _ m _ _ ?_); dsimp only [vals, Arg.val]
    refine ⟨progBytes, vars, cwords, nodes, prog, region workPtr padNat ⋆ R, rfl, hp, hprog_fit,
      by rw [hav64]; exact hwb_avail_fit, by rw [hav64]; exact hm_pad,
      drv_split_init ?_ fun hnf => ?_⟩
    · intro cfg hdr ab so aw ht lp m1 hcfg_wb hcfg_av hoom1 hinv1 hm1
      have hcfg_wb' : cfg.work_base = workBase := hcfg_wb
      have hcfg_av' : cfg.avail = avail := by rw [hcfg_av, hav64]
      refine head_wp_jnz rfl (fun _ => ?_) (fun h => Bool.noConfusion h)
      refine head_wp_call rfl (hEvalProg _ m1 _ _ ?_); dsimp only [vals, Arg.val]
      refine ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr,
        ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩, ab, so, aw, ht, lp,
        region workPtr padNat ⋆ R, hcfg_wb.symm, hoom1, hinv1, hm1,
        fun ret hdr' g' so' aw' ht' lp' m2 hok' haig' _ _ hret_t hconst hm2 => ?_⟩
      refine head_wp_jnz rfl (fun hrt => ?_) fun hrf => ?_
      · obtain ⟨hoom', hinv'⟩ := hret_t hrt
        have hrt_lt_nn : hdr'.root_node.toNat < cfg.n_nodes := by
          rw [hinv'.root_eq, hinv'.nn_eq]; exact hp.valid.root_lt
        have hrt_len : hdr'.root_node.toNat < so'.length := by rw [hok'.so_len]; exact hrt_lt_nn
        let rootLit := so'.getD hdr'.root_node.toNat 0#32
        have hrt_get : so'[hdr'.root_node.toNat]'hrt_len = rootLit :=
          list_getD_eq_getElem so' 0#32 hrt_len
        have hroot_nd : NodeDenotes progBytes nodes g' so' lp' hdr'.lits_len.toNat
            (u32At progBytes 5) :=
          hinv'.prefix_ok hoom' _ (by rw [hinv'.nn_eq]; exact hp.valid.root_lt)
        have hroot_idx : hdr'.root_node.toNat = u32At progBytes 5 := hinv'.root_eq
        have htu_root0 : bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel →
            rootLit = 0#32 :=
          drv_tu_root_zero (cfg := cfg) (hdr := hdr) (hdr' := hdr') (hrt_lt_nn := hrt_lt_nn)
            (hinv1_nv := hinv1.nv_eq) (hinv1_nn := hinv1.nn_eq) (hinv1_nc := hinv1.nc_eq)
            (hroot_idx := hroot_idx) hconst
        obtain ⟨F_h, hm_h, hunf_h⟩ := blast_hdr_focus hm2
        obtain ⟨F_so, hm_so⟩ := bvBlastMem_so_pull hok'.hdr_so hm2
        have hld_so_ptr : loadVal m2 i64 (workBase + 48#64) = some hdr'.slice_off_ptr :=
          hcfg_wb' ▸ load_hdr_slice_off_ptr hm_h
        have hld_rn : loadVal m2 i32 (workBase + 92#64) = some hdr'.root_node :=
          hcfg_wb' ▸ load_hdr_root_node hm_h
        have hld_root : loadVal m2 i32 (hdr'.slice_off_ptr +
            hdr'.root_node.setWidth 64 * 4#64) = some rootLit := by
          rw [addr_off_i32, ← hrt_get]
          exact loadVal_array (t := i32) (by decide) hrt_len hm_so
        refine head_wp_add rfl rfl <| head_wp_load rfl hld_so_ptr <|
          head_wp_add rfl rfl <| head_wp_load rfl hld_rn <| z3264 rfl <|
          head_wp_mul rfl rfl <| head_wp_add rfl rfl ?_
        dsimp only [Arg.val]; apply head_wp_load rfl hld_root; apply head_wp_cmp_eq rfl rfl
        refine wp_jnz_decide (rootLit = 0#32)
          (by dsimp only [Arg.val]; by_cases h : rootLit = 0#32 <;> simp [h]) (fun hr0 => ?_) ?_
        · have hm2_reg := drv_blast_to_reg hok' hcfg_wb' hcfg_av' hm2
          exact head_wp_ret rfl (hQ 20#64 m2 (drv_merge_pad_reg rfl hpad_le rfl hm2_reg)
            (fun _ => prog_unsat_of_root_false hp hroot_nd fun ρ => by
              rw [← hroot_idx]; change g'.evalLit ρ (UInt32.ofBitVec rootLit) = false
              rw [hr0]; exact Aig.evalLit_zero g' ρ)
            fun _ => rfl)
        intro hr_ne0; apply head_wp_cmp_eq rfl rfl
        refine wp_jnz_decide (rootLit = 1#32)
          (by dsimp only [Arg.val]; by_cases h : rootLit = 1#32 <;> simp [h]) (fun hr1 => ?_) ?_
        · have hm2_reg := drv_blast_to_reg hok' hcfg_wb' hcfg_av' hm2
          exact head_wp_store rfl rfl (drv_store_wb_reg _ rfl hav_8 hpad_le rfl hm2_reg)
            fun m3 hm3 => head_wp_ret rfl (hQ 10#64 m3 hm3 (fun h => absurd h (by decide))
              fun htu => absurd (htu_root0 htu) (by rw [hr1]; decide))
        intro _
        have haig_len_eq : hdr'.aig_len.toNat = g'.A + 1 + g'.nodes.size := haig'.aig_len_eq
        obtain ⟨haig_le_cap, haig_bd, htot_c, haig_toNat, _, hmptr_bv, hmptr_toNat, hwe_toNat⟩ :=
          drv_marksPtr_bounds hok' haig' haig_len_eq
        have hfit_c : cfg.work_base.toNat + cfg.avail < 2 ^ 64 := hok'.fit
        let marksPtr := cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat)
        let hdr'' : BVHdrState := { hdr' with marks_ptr := marksPtr }
        have hok'' : BVWorkspaceOk cfg hdr'' ab so' aw' ht' lp' := { hok' with }
        have hld_ap : loadVal m2 i64 (workBase + 24#64) = some hdr'.aig_ptr :=
          hcfg_wb' ▸ load_hdr_aig_ptr hm_h
        have hld_al : loadVal m2 i32 (workBase + 100#64) = some hdr'.aig_len :=
          hcfg_wb' ▸ load_hdr_aig_len hm_h
        have hst_mp : storeOk m2 i64 (workBase + 64#64) ∧
            (bvHdrMem cfg.work_base hdr'' ⋆ F_h)
              (storeMem m2 i64 (workBase + 64#64)
                (hdr'.aig_ptr + (hdr'.aig_len.setWidth 64 <<< 3))) := by
          rw [hmptr_bv, ← hcfg_wb']; exact store_hdr_marks_ptr marksPtr hm_h
        refine head_wp_add rfl rfl <| head_wp_load rfl hld_ap <| head_wp_add rfl rfl <|
          head_wp_load rfl hld_al <| z3264 rfl <| head_wp_sext rfl (by decide) <|
          head_wp_shl_imm rfl (c := 3) rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
        dsimp only [Arg.val]; apply head_wp_store rfl rfl hst_mp; intro m2' hm_h'
        have hm2_bl' := hunf_h hdr'' m2' hm_h'
        refine wp_join0 (fun ml => (bytes progPtr progBytes ⋆
            bvBlastMem cfg hdr'' ab so' aw' ht' lp' ⋆ (region workPtr padNat ⋆ R)) ml)
          (fun _ ml hml =>
            head_wp_store rfl rfl (drv_store_wb_reg 0#64 rfl hav_8 hpad_le rfl
              (drv_blast_to_reg hok'' hcfg_wb' hcfg_av' hml))
              fun m3 hm3 => head_wp_ret rfl (hQ 0#64 m3 hm3 (fun h => absurd h (by decide))
                fun htu => absurd (htu_root0 htu) hr_ne0)) ?_
        intro Js hJs
        have hld_mp : loadVal m2' i64 (workBase + 64#64) = some marksPtr :=
          hcfg_wb' ▸ load_hdr_marks_ptr (s := hdr'') hm_h'
        have hld_we : loadVal m2' i64 (workBase + 8#64) = some hdr'.work_end :=
          hcfg_wb' ▸ load_hdr_work_end (s := hdr'') hm_h'
        have hld_al' : loadVal m2' i32 (workBase + 100#64) = some hdr'.aig_len :=
          hcfg_wb' ▸ load_hdr_aig_len (s := hdr'') hm_h'
        refine head_wp_add rfl rfl <| head_wp_load rfl hld_mp <| head_wp_add rfl rfl <|
          head_wp_load rfl hld_we <| head_wp_cmp_ugt rfl rfl ?_
        refine wp_jnz_decide (hdr'.work_end.toNat < marksPtr.toNat)
          (by dsimp only [Arg.val]; rw [BitVec.ult])
          (fun _ => head_wp_jump rfl rfl (hJs m2' hm2_bl')) fun hmp_ge => ?_
        have hmp_le_we : marksPtr.toNat ≤ hdr'.work_end.toNat := Nat.not_lt.mp hmp_ge
        have hwe_sub : (hdr'.work_end - marksPtr).toNat = hdr'.work_end.toNat - marksPtr.toNat :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hmp_le_we)
        refine head_wp_add rfl rfl <| head_wp_load rfl hld_al' <| z3264 rfl <|
          head_wp_add rfl rfl <| head_wp_load rfl hld_we <| head_wp_add rfl rfl <|
          head_wp_load rfl hld_mp <| head_wp_sub rfl rfl <| head_wp_cmp_ugt rfl rfl ?_
        refine wp_jnz_decide (hdr'.work_end.toNat - marksPtr.toNat < hdr'.aig_len.toNat)
          (by dsimp only [Arg.val]; rw [BitVec.ult, hwe_sub, zext64_nat])
          (fun _ => head_wp_jump rfl rfl (hJs m2' hm2_bl')) fun hfit_ge => ?_
        have hm_fit_coi : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * hdr'.aig_len.toNat +
            hdr'.aig_len.toNat ≤ cfg.avail := by
          have h2 : marksPtr.toNat + hdr'.aig_len.toNat ≤ hdr'.work_end.toNat :=
            (Nat.le_sub_iff_add_le' hmp_le_we).mp (Nat.not_lt.mp hfit_ge)
          rw [hwe_toNat, hmptr_toNat, haig_toNat] at h2
          rw [Nat.add_assoc cfg.work_base.toNat, Nat.add_assoc cfg.work_base.toNat,
            Nat.add_assoc cfg.work_base.toNat, Nat.add_assoc cfg.work_base.toNat] at h2
          exact Nat.le_of_add_le_add_left h2
        obtain ⟨marks0, hm0_len, hm_coi⟩ := drv_blast_to_coi_split hok'' hok''.hdr_aig rfl rfl
          haig_le_cap hm_fit_coi hm2_bl'
        have hmptr_pos : 0 < marksPtr.toNat := by
          rw [hmptr_toNat, haig_toNat]; exact Nat.lt_of_lt_of_le (by decide : 0 < 128)
            (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
        have hmptr_fit64 : marksPtr.toNat + marks0.length < 2 ^ 64 := by
          rw [hm0_len]; exact Nat.lt_of_le_of_lt ((Nat.le_sub_iff_add_le' hmp_le_we).mp
            (Nat.not_lt.mp hfit_ge)) (hwe_toNat ▸ hfit_c)
        refine head_wp_call rfl (hCoi _ m2' _ _ ?_); dsimp only [vals, Arg.val]
        refine ⟨hdr'', g', aw'.take hdr'.aig_len.toNat, marks0, _, haig'.wf, haig'.num_atoms_eq,
          haig_len_eq, haig_len_eq ▸ haig_bd,
          aigWordsMatch_take haig'.words_match haig_len_eq (hok'.aig_len_eq ▸ haig_le_cap),
          List.length_take_of_le (hok'.aig_len_eq ▸ haig_le_cap), hm0_len,
          fun h0 => Nat.ne_of_gt hmptr_pos (by rw [show marksPtr = 0#64 from h0]; rfl),
          hmptr_fit64, by rw [← hcfg_wb]; exact hm_coi, fun marks1 m3 hm1_len _ hm3 => ?_⟩
        have hroot_lt_aig : (rootLit >>> 1).toNat < hdr'.aig_len.toNat := by
          rw [haig_len_eq]; have hnd_ := hroot_nd; unfold NodeDenotes at hnd_
          rw [hp.root_get] at hnd_; show (so'.getD hdr'.root_node.toNat 0#32 >>> 1).toNat < _
          rw [hroot_idx]; exact hnd_.1
        have hlen_take : (aw'.take hdr'.aig_len.toNat).length = hdr'.aig_len.toNat :=
          List.length_take_of_le (hok'.aig_len_eq ▸ haig_le_cap)
        have h128_le_aig : cfg.work_base.toNat + 128 ≤ cfg.aig_ptr.toNat := by
          rw [haig_toNat]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        have hcoi_end : marksPtr.toNat + marks1.length ≤ cfg.work_base.toNat + cfg.avail := by
          rw [hm1_len, ← hwe_toNat]
          exact (Nat.le_sub_iff_add_le' hmp_le_we).mp (Nat.not_lt.mp hfit_ge)
        refine head_wp_call rfl (hDimacs _ m3 _ _ ?_); dsimp only [vals, Arg.val]
        refine ⟨cfg.work_base, cfg.aig_ptr, marksPtr, cfg.avail, hdr'', g',
          aw'.take hdr'.aig_len.toNat, marks1,
          bytes progPtr progBytes ⋆ (region workPtr padNat ⋆ R),
          hcfg_wb'.symm, hfit_c, hok''.hdr_wb, hok''.hdr_we, hok''.hdr_aig, rfl, h128_le_aig,
          by rw [hlen_take], by rw [hlen_take, ← hmptr_toNat]; exact hcoi_end, haig'.wf,
          haig'.num_atoms_eq, haig_len_eq, haig_len_eq ▸ haig_bd,
          aigWordsMatch_take haig'.words_match haig_len_eq (hok'.aig_len_eq ▸ haig_le_cap),
          hlen_take, hm1_len, hroot_lt_aig,
          fun h0 => Nat.ne_of_gt hmptr_pos (by rw [show marksPtr = 0#64 from h0]; rfl),
          drv_coi_pack hcfg_wb'.symm hok''.hdr_aig rfl hm1_len hm3, fun ret hdr3 m4 => ⟨?_, ?_⟩⟩
        · rintro rfl ⟨hvalid, hdend, hdlen, h128, hm4⟩
          rw [hcfg_wb'] at hm4
          have hld_ds := load_hdr_dimacs_start (sep_hdr_pull4 hm4)
          have hld_dl := load_hdr_dimacs_len (sep_hdr_pull4 hm4)
          have hlen64 : (hdr3.dimacs_len.setWidth 64).toNat =
              (encodeDimacs (Ref.Tseitin.tseitin g' (marksToBool marks1)
                (UInt32.ofBitVec rootLit))).length := by rw [zext64_nat, hdlen]
          have h128_wb : workBase.toNat + 128 ≤ hdr3.dimacs_start.toNat := hcfg_wb' ▸ h128
          have hwb_le_ds : workBase.toNat ≤ hdr3.dimacs_start.toNat :=
            Nat.le_trans (Nat.le_add_right _ _) h128_wb
          have hkcap_wb : (hdr3.dimacs_start - workBase).toNat =
              hdr3.dimacs_start.toNat - workBase.toNat :=
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr hwb_le_ds)
          have hds_fit : workBase.toNat + (hdr3.dimacs_start - workBase).toNat < 2 ^ 64 := by
            rw [hkcap_wb, Nat.add_sub_of_le hwb_le_ds]
            exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
              (by rw [hdend, hcfg_wb', hcfg_av']; exact hwb_avail_fit)
          refine head_wp_jnz rfl (fun _ => ?_) (fun h => Bool.noConfusion h)
          refine head_wp_add rfl rfl <| head_wp_load rfl hld_ds <| head_wp_add rfl rfl <|
            head_wp_load rfl hld_dl <| z3264 rfl <| head_wp_sub rfl rfl ?_
          dsimp only [Arg.val]
          refine head_wp_store rfl rfl (drv_kissat_store_pre h128_wb hkcap_wb hm4)
            fun m4' hm4' => ?_
          refine head_wp_call_ret rfl rfl (hKissat _ m4' _ _ ?_); dsimp only [vals, Arg.val]
          refine ⟨encodeDimacs (Ref.Tseitin.tseitin g' (marksToBool marks1)
              (UInt32.ofBitVec rootLit)),
            bytes progPtr progBytes ⋆ (region workPtr padNat ⋆ R), hlen64,
            by rw [hdend, hcfg_wb', hcfg_av']; exact hwb_avail_fit, hds_fit, hm4',
            fun r m5 hm5 hr_unsat => hQ r m5 (drv_kissat_post (wb := workBase) rfl
              (by rw [← hcfg_wb', ← hcfg_av']; exact hdend) hkcap_wb hwb_le_ds hwb_avail_fit
              hpad_le rfl hm5)
              (fun hr20 => prog_unsat_of_dimacs_unsat haig'.wf hp hroot_nd
                (by rw [← hroot_idx]; exact hvalid) (by rw [← hroot_idx]; exact hr_unsat hr20))
              fun htu => absurd (htu_root0 htu) hr_ne0⟩
        · rintro rfl hm4; rw [hcfg_wb', hcfg_av'] at hm4
          refine head_wp_jnz rfl (fun h => Bool.noConfusion h) fun _ =>
            head_wp_store rfl rfl (drv_dimacs_fail_store rfl hav_ge hpad_le rfl hm4) fun m4' hm4' =>
              head_wp_ret rfl (hQ 0#64 m4' hm4' (fun h => absurd h (by decide))
                fun htu => absurd (htu_root0 htu) hr_ne0)
      · have hm2_reg := drv_blast_to_reg hok' hcfg_wb hcfg_av' hm2
        exact head_wp_store rfl rfl (drv_store_wb_reg 0#64 rfl hav_8 hpad_le rfl hm2_reg)
          fun m3 hm3 => head_wp_ret rfl (hQ 0#64 m3 hm3 (fun h => absurd h (by decide))
            fun htu => by
            have hbc : ∀ i < cfg.n_nodes, u32At progBytes
                (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * i) = opBConst := fun i hi => by
              rw [hinv1.nv_eq, hinv1.nc_eq]
              exact htu.2.2.2.2.2.2.2.2.1 i (by rw [← hinv1.nn_eq]; exact hi)
            exact absurd (hrf.symm.trans (hconst hbc).1) (by decide))
    · exact head_wp_jnz rfl (fun h => Bool.noConfusion h) fun _ =>
        head_wp_store rfl rfl (drv_store_wb_reg 0#64 rfl hav_8 hpad_le rfl hm_pad) fun m1 hm1 =>
          head_wp_ret rfl (hQ 0#64 m1 hm1 (fun h => absurd h (by decide)) fun htu => by
            rw [hav64] at hnf; exact absurd htu.2.2.2.2.2.2.2.1 hnf)
  · exact head_wp_store rfl rfl (drv_store_wb_reg 0#64 rfl hav_8 hpad_le rfl hm_pad) fun m1 hm1 =>
      head_wp_ret rfl (hQ 0#64 m1 hm1 (fun h => absurd h (by decide)) fun htu =>
        False.elim (Bool.false_ne_true
          (((show r = false from hr_f) ▸ hr).mpr ⟨hpptr, htu.2.2.2.1, htu.2.2.2.2.2.2.1⟩)))

end LeanQbe.T.Examples.Bitblast.Proofs.Driver
