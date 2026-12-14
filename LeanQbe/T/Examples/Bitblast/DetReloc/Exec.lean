/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.FlatInterpDet
public import LeanQbe.T.Examples.Bitblast.DetReloc.BoundaryReloc
import LeanQbe.T.Examples.Bitblast.Proofs.Validate.bv_validate
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_init_workspace
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_solve_bytes
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Det.BoundaryTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation
import Kraken.Mem

/-!
# `bv_solve_bytes` Single-Run Execution Helpers (`Bitblast.DetReloc.Exec`)

Combines `bv_init_workspace_carve_reloc`, `bv_eval_program_reloc`, `bv_coi_mark_reloc`, and
`bv_dimacs_write_reloc` with an abstract Kissat overlay hypothesis `BvKissatOverlayHyp` into:
- `bv_solve_bytes_reloc_of_overlay`: end-to-end relocation theorem for `bv_solve_bytes` across
  disjoint valid buffer pairs `(progPtr₁, workPtr₁)` and `(progPtr₂, workPtr₂)` in any supermodule
  `M` extending `bbCoreModule` with `bvSolveBytesFn`.
- `bv_solve_bytes_detOutcome_of_overlay`: `detOutcome` packaging for downstream `Bitblast.Det`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.DetReloc

open Std Std.ExtHashMap Std.Internal.Sat Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Det.BoundaryKit
open FC.Head
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

/-- Abstract Kissat overlay hypothesis matching the contract of
`kissat_solve_bytes_reloc_indep_of_ext0`: for any call
`kissat_solve_bytes(dstart_i, dlen, workPtr_i, kcap, fuel)` where both work buffers
`kwork₁, kwork₂` of length `kcap.toNat` (`128 ≤ kcap.toNat`) agree on all bytes at offsets
`off ≥ 2304`, both runs terminate with the identical return code `rK`, preserve
`bytes dstart_i dbs ⋆ bytes progPtr_i progBytes ⋆ R_i`, yield `0#64` cleanly when
`kcap.toNat < 3456`, and on `rK = 10#64` agree on `[0, 2304)`, `[2304, 2312)`, `[3456, kcap)`,
and the relative `vals` pointer offset `loadWord64LE kworkOut_i 2368 - workPtr_i`. -/
@[expose] public def BvKissatOverlayHyp
    (M : Module) (progPtr₁ progPtr₂ workPtr₁ workPtr₂ : BitVec 64)
    (progBytes workInit : List UInt8) (fuel : BitVec 64)
    (R₁ R₂ : Mem 64 → Prop) : Prop :=
  ∀ (dstart₁ dstart₂ dlen kcap : BitVec 64) (dbs kwork₁ kwork₂ : List UInt8)
    (m₁_k m₂_k : Mem 64),
    dlen = BitVec.ofNat 64 dbs.length →
    dbs.length ≤ 4294967295 →
    128 ≤ kcap.toNat →
    kcap.toNat + dbs.length = workInit.length →
    dstart₁ = workPtr₁ + kcap →
    dstart₂ = workPtr₂ + kcap →
    kwork₁.length = kcap.toNat →
    kwork₂.length = kcap.toNat →
    (∀ off, 2304 ≤ off → off < kcap.toNat → kwork₁[off]? = kwork₂[off]?) →
    (bytes dstart₁ dbs ⋆ bytes workPtr₁ kwork₁ ⋆ (bytes progPtr₁ progBytes ⋆ R₁)) m₁_k →
    (bytes dstart₂ dbs ⋆ bytes workPtr₂ kwork₂ ⋆ (bytes progPtr₂ progBytes ⋆ R₂)) m₂_k →
    ∃ (fuelK₁ fuelK₂ : Nat) (rK : BitVec 64)
      (kworkOut₁ kworkOut₂ : List UInt8) (m₁_fin m₂_fin : Mem 64),
      ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈ M.fns.map Fn.sig ∧
      interpModule M fuelK₁ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
        ⟨dstart₁, dlen, workPtr₁, kcap, fuel, ()⟩ m₁_k = .ok (rK, ()) m₁_fin ∧
      interpModule M fuelK₂ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
        ⟨dstart₂, dlen, workPtr₂, kcap, fuel, ()⟩ m₂_k = .ok (rK, ()) m₂_fin ∧
      kworkOut₁.length = kcap.toNat ∧
      kworkOut₂.length = kcap.toNat ∧
      (bytes dstart₁ dbs ⋆ bytes workPtr₁ kworkOut₁ ⋆ (bytes progPtr₁ progBytes ⋆ R₁)) m₁_fin ∧
      (bytes dstart₂ dbs ⋆ bytes workPtr₂ kworkOut₂ ⋆ (bytes progPtr₂ progBytes ⋆ R₂)) m₂_fin ∧
      (kcap.toNat < 3456 → rK = 0#64 ∧ kworkOut₁ = kwork₁ ∧ kworkOut₂ = kwork₂) ∧
      (rK = 10#64 →
        (∀ off < 2304, kworkOut₁[off]? = kworkOut₂[off]?) ∧
        (∀ off, 2304 ≤ off → off < 2312 → kworkOut₁[off]? = kworkOut₂[off]?) ∧
        (∀ off, 3456 ≤ off → off < kcap.toNat → kworkOut₁[off]? = kworkOut₂[off]?) ∧
        kworkOut₁.length ≥ 2376 ∧
        3456 ≤ (loadWord64LE kworkOut₁ 2368 - workPtr₁).toNat ∧
        loadWord64LE kworkOut₁ 2368 - workPtr₁ = loadWord64LE kworkOut₂ 2368 - workPtr₂)

/-- Joint post-state invariant established by `bv_solve_bytes_reloc_of_overlay` across two
relocated valid buffer placements `(progPtr₁, workPtr₁)` and `(progPtr₂, workPtr₂)`. -/
@[expose] public def BvRelocPost (progPtr₁ progPtr₂ workPtr₁ workPtr₂ : BitVec 64)
    (progBytes workInit : List UInt8) (fuel : BitVec 64) (R₁ R₂ : Mem 64 → Prop)
    (rOut : BitVec 64) (m₁' m₂' : Mem 64) : Prop :=
  ∃ workOut₁ workOut₂ : List UInt8,
    workOut₁.length = workInit.length ∧
    workOut₂.length = workInit.length ∧
    (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ workOut₁ ⋆ R₁) m₁' ∧
    (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ workOut₂ ⋆ R₂) m₂' ∧
    (fuel = 0#64 → rOut = 0#64 ∧ workOut₁ = workInit ∧ workOut₂ = workInit) ∧
    (rOut = 10#64 →
      workOut₁.take 8 = workOut₂.take 8 ∧
      ((workOut₁.take 8 = Int.toBytes 8 bvTrivialSatMagic.toInt ∧
        workOut₂.take 8 = Int.toBytes 8 bvTrivialSatMagic.toInt) ∨
       ∃ (kcap : Nat) (dbs : List UInt8),
         3456 ≤ kcap ∧ kcap + dbs.length = workInit.length ∧
         (∀ off < 2304, workOut₁[off]? = workOut₂[off]?) ∧
         (∀ off, 2304 ≤ off → off < 2312 → workOut₁[off]? = workOut₂[off]?) ∧
         (∀ off, 3456 ≤ off → off < kcap → workOut₁[off]? = workOut₂[off]?) ∧
         (∀ off, kcap ≤ off → off < workInit.length → workOut₁[off]? = workOut₂[off]?) ∧
         workOut₁.length ≥ 2376 ∧
         3456 ≤ (loadWord64LE workOut₁ 2368 - workPtr₁).toNat ∧
         loadWord64LE workOut₁ 2368 - workPtr₁ = loadWord64LE workOut₂ 2368 - workPtr₂))

/-! ### Private Helpers: Framing, Byte Conversion, and Workspace Transitions -/

private theorem envTerminates_runEnv (M : Module) : EnvTerminates M (runEnv M) :=
  fun _ _ _ _ _ _ _ ⟨fnBody, fuel, res, hl, hr, hn, ho⟩ => ⟨fnBody, hl, fuel, res, hr, hn, ho⟩

private theorem bv_solve_bytes_of_wp_aux {M : Module}
    {fn : Fn} (hfn : fn = ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Driver.bv_solve_bytes_body⟩)
    {args : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hwp : Func.wp (Env.ofModule M ((runEnv M).orRun M)) fn.body args m Q
      (fun _ _ _ _ => False)) :
    ∃ fuel r m', interpFn M fuel fn args m = .ok r m' ∧ Q r m' := by
  subst hfn
  have hwp_run : Func.wp (runEnv M) Driver.bv_solve_bytes_body args m Q (fun _ _ _ _ => False) :=
    Func.spec_env_mono (fun _ _ _ _ _ _ _ h => by rcases h.2 with h1 | h1 <;> exact h1) hwp
  have hren := Func.renorm_spec Driver.bv_solve_bytes_wf hwp_run
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
  obtain ⟨fuel, res, hrun, hne, hok⟩ :=
    wp_terminates_flat (envTerminates_runEnv M) Q (fun _ _ _ _ => False)
      (reifyFunc Driver.bv_solve_bytes_body) (by t_kernel_rfl) [] [] (pushTup args []) m .nil hren
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨fuel, r, m', hrun, hok⟩

private theorem bv_solve_bytes_of_wp {M : Module}
    {args : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    (hwp : Func.wp (Env.ofModule M ((runEnv M).orRun M)) Driver.bv_solve_bytes_body args m Q
      (fun _ _ _ _ => False)) :
    ∃ fuel r m', interpFn M fuel bvSolveBytesFn args m = .ok r m' ∧ Q r m' :=
  bv_solve_bytes_of_wp_aux bvSolveBytesFn_eq hwp

private theorem sep_split_2 {P Q : Mem 64 → Prop} {m : Mem 64} (hm : (P ⋆ Q) m) :
    ∃ m1 m2, (Eq m1 ⋆ Eq m2) m ∧ P m1 ∧ Q m2 := by
  obtain ⟨m1, m2, hu, hd, hp, hq⟩ := sep_iff.mp hm
  exact ⟨m1, m2, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, rfl⟩, hp, hq⟩

public theorem bytes2_disjoint_of_init {a b : BitVec 64} {xs xs' ys ys' : List UInt8}
    {m1 m2 r : Mem 64}
    (hxl : xs'.length = xs.length) (hyl : ys'.length = ys.length)
    (hm1 : (bytes a xs ⋆ bytes b ys) m1) (hm2 : (bytes a xs' ⋆ bytes b ys') m2)
    (hd : m1.inter r = ∅) : m2.inter r = ∅ := by
  obtain ⟨ma1, mb1, hu1, _, ha1, hb1⟩ := sep_iff.mp hm1
  obtain ⟨ma2, mb2, hu2, _, ha2, hb2⟩ := sep_iff.mp hm2
  change xs.At a = ma1 at ha1; change ys.At b = mb1 at hb1
  change xs'.At a = ma2 at ha2; change ys'.At b = mb2 at hb2
  subst ha1; subst hb1; subst ha2; subst hb2; subst hu1; subst hu2
  rw [eq_empty_iff_forall_not_mem] at hd ⊢
  intro k hk
  rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
  apply hd k
  rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]
  refine ⟨?_, hk.2⟩
  rcases hk.1 with hxa | hyb
  · left; obtain ⟨i, hi, rfl⟩ := (mem_At_iff xs' a k).mp hxa
    exact (mem_At_iff xs a _).mpr ⟨i, by omega, rfl⟩
  · right; obtain ⟨i, hi, rfl⟩ := (mem_At_iff ys' b k).mp hyb
    exact (mem_At_iff ys b _).mpr ⟨i, by omega, rfl⟩

public theorem aigWordsMatch_take_local {g : Aig} {aigWords : List (BitVec 64)} {aigLen : Nat}
    (hw : AigWordsMatch g aigWords) (hlen : aigLen = g.A + 1 + g.nodes.size)
    (hcap : aigLen ≤ aigWords.length) : AigWordsMatch g (aigWords.take aigLen) :=
  { bound := by rw [List.length_take_of_le hcap]; omega
    gate_eq := fun i hi => by
      rw [List.getElem_take]
      exact hw.gate_eq i hi }

private theorem bvBlastMemAt_to_workBytes {workPtr : BitVec 64} {P R : Mem 64 → Prop}
    {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)} {m : Mem 64}
    (hc_wb : cfg.work_base = workPtr) (h128 : 128 ≤ cfg.avail) (hfit : cfg.avail ≤ 2 ^ 64)
    (hok : BVWorkspaceOkGen false cfg hdr ab so aw ht lp)
    (hm : (P ⋆ bvBlastMemAt workPtr cfg hdr ab so aw ht lp ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = cfg.avail ∧ bs.take 8 = Int.toBytes 8 hdr.work_base.toInt ∧
      (P ⋆ bytes workPtr bs ⋆ R) m := by
  have hm_b : (bvBlastMemAt workPtr cfg hdr ab so aw ht lp ⋆ (P ⋆ R)) m := by fperm hm
  obtain ⟨m_b, m_pr, hu, hd, hb, hpr⟩ := sep_iff.mp hm_b
  obtain ⟨dataBs, hlen, hd_m⟩ := bvBlastMemAt_to_region_bytes hok hb
  have hm_j : (bvHdrMem workPtr hdr ⋆ (bytes (workPtr + 128#64) dataBs ⋆ (P ⋆ R))) m := by
    rw [hc_wb] at hd_m
    have h_full : (bvHdrMem workPtr hdr ⋆ bytes (workPtr + 128#64) dataBs ⋆ (P ⋆ R)) m :=
      sep_iff.mpr ⟨m_b, m_pr, hu, hd, hd_m, hpr⟩
    fperm h_full
  have hm_hb : (bytes workPtr (bvHdrBytes hdr) ⋆
      bytes (workPtr + BitVec.ofNat 64 (bvHdrBytes hdr).length) dataBs ⋆ (P ⋆ R)) m := by
    rw [bvHdrBytes_length, show BitVec.ofNat 64 128 = 128#64 from rfl]
    have hm_hb' := sep_mono (fun _ h => (bvHdrMem_iff_bytes workPtr hdr _).mp h) hm_j
    rw [← sep_assoc] at hm_hb'; exact hm_hb'
  have hjoined := bytes_append_join (a := workPtr) (xs := bvHdrBytes hdr) (ys := dataBs)
    (by rw [bvHdrBytes_length]; omega) hm_hb
  refine ⟨bvHdrBytes hdr ++ dataBs, by rw [List.length_append, bvHdrBytes_length]; omega, ?_,
    by fperm hjoined⟩
  rw [List.take_append_of_le_length (by rw [bvHdrBytes_length]; omega), bvHdrBytes_take8]

private theorem bvHdr_region_to_workBytes {workPtr : BitVec 64} {avail : Nat}
    {P R : Mem 64 → Prop} {hdr : BVHdrState} {m : Mem 64}
    (h128 : 128 ≤ avail) (hfit : avail ≤ 2 ^ 64)
    (hm : (P ⋆ bvHdrMem workPtr hdr ⋆ region (workPtr + 128#64) (avail - 128) ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = avail ∧ (P ⋆ bytes workPtr bs ⋆ R) m := by
  have hm_r : (region (workPtr + 128#64) (avail - 128) ⋆ (P ⋆ bvHdrMem workPtr hdr ⋆ R)) m := by
    fperm hm
  obtain ⟨dataBs, hlen, hm_d⟩ := region_sep_elim hm_r
  have hm_d' : (bvHdrMem workPtr hdr ⋆ (bytes (workPtr + 128#64) dataBs ⋆ (P ⋆ R))) m := by
    dsimp only [bytes] at hm_d ⊢; fperm hm_d
  have hm_hb : (bytes workPtr (bvHdrBytes hdr) ⋆
      bytes (workPtr + BitVec.ofNat 64 (bvHdrBytes hdr).length) dataBs ⋆ (P ⋆ R)) m := by
    rw [bvHdrBytes_length, show BitVec.ofNat 64 128 = 128#64 from rfl]
    have hm_hb' := sep_mono (fun _ h => (bvHdrMem_iff_bytes workPtr hdr _).mp h) hm_d'
    rw [← sep_assoc] at hm_hb'; exact hm_hb'
  have hjoined := bytes_append_join (a := workPtr) (xs := bvHdrBytes hdr) (ys := dataBs)
    (by rw [bvHdrBytes_length]; omega) hm_hb
  exact ⟨bvHdrBytes hdr ++ dataBs, by rw [List.length_append, bvHdrBytes_length]; omega,
    by fperm hjoined⟩

public theorem bvBlastMemAt_to_coiMemDataAt {ρ₁ : Placement} {cfg : BVWorkspaceCfg}
    {hdr : BVHdrState} {ab so : List (BitVec 32)} {aw : List (BitVec 64)}
    {ht lp : List (BitVec 32)} {aigLen : Nat} {m : Mem 64}
    (hc_wb : cfg.work_base = ρ₁.base 1) (_hc_av : cfg.avail = 128 + ρ₁.size 2)
    (hwb2 : ρ₁.base 1 + 128#64 = ρ₁.base 2)
    (hfit2 : (ρ₁.base 2).toNat + ρ₁.size 2 < 2 ^ 64)
    (hok : BVWorkspaceOkGen false cfg hdr ab so aw ht lp)
    (hlen : aigLen ≤ cfg.aig_cap)
    (hm_fit : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * aigLen + aigLen ≤ cfg.avail)
    (hm : bvBlastMemAt (ρ₁.base 1) cfg hdr ab so aw ht lp m) :
    ∃ marks0 : List UInt8, marks0.length = aigLen ∧
      bvCoiMemDataAt (ρ₁.base 1) (ρ₁.base 2) cfg.aig_ptr
        (cfg.aig_ptr + BitVec.ofNat 64 (8 * aigLen)) (ρ₁.size 2)
        hdr (aw.take aigLen) marks0 m := by
  have hbytes32 : i32.bytes = 4 := rfl
  have haa := hok.atom_align; have hsa := hok.slice_align; have hla := hok.lits_fit
  have htot := hok.total_eq
  have hab_l := hok.ab_len; have hso_l := hok.so_len; have haw_l := hok.aig_len_eq
  have hht_l := hok.ht_len; have hlp_l := hok.lits_len
  have htake : (aw.take aigLen).length = aigLen := by rw [List.length_take, haw_l]; omega
  have hdrop : (aw.drop aigLen).length = cfg.aig_cap - aigLen := by
    rw [List.length_drop, haw_l]
  have hm_sp : (((bvHdrMem (ρ₁.base 1) hdr ⋆
      (array (t := i32) (cfg.work_base + 128) ab ⋆
       region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
         (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
       array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
       region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
         (cfg.slice_bytes - 4 * cfg.n_nodes))) ⋆
      array64 cfg.aig_ptr (aw.take aigLen)) ⋆
      (array64 (cfg.aig_ptr + BitVec.ofNat 64 (8 * aigLen)) (aw.drop aigLen) ⋆
       array (t := i32) cfg.ht_ptr ht ⋆
       array (t := i32) cfg.lits_ptr lp ⋆
       region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
         (cfg.lits_bytes - 4 * cfg.lits_cap))) m := by
    unfold bvBlastMemAt at hm
    rw [← List.take_append_drop aigLen aw, array64_append, htake] at hm
    fperm hm
  let marksPtr := cfg.aig_ptr + BitVec.ofNat 64 (8 * aigLen)
  have haig_p2 : cfg.aig_ptr = ρ₁.base 2 + BitVec.ofNat 64 (cfg.atom_bytes + cfg.slice_bytes) := by
    rw [hok.aig_ptr_eq, hc_wb, ← hwb2,
      show (ρ₁.base 1 + 128#64 : BitVec 64) = ρ₁.base 1 + BitVec.ofNat 64 128 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have haig_toNat : cfg.aig_ptr.toNat = (ρ₁.base 2).toNat + cfg.atom_bytes + cfg.slice_bytes := by
    rw [haig_p2, bv64_add_ofNat_toNat_local (by omega)]; omega
  have hmptr_toNat : marksPtr.toNat = cfg.aig_ptr.toNat + 8 * aigLen := by
    dsimp only [marksPtr]; rw [bv64_add_ofNat_toNat_local (by omega)]
  have hleft_reg : ∀ f, (array (t := i32) (cfg.work_base + 128) ab ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
      array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
        (cfg.slice_bytes - 4 * cfg.n_nodes)) f →
      region (ρ₁.base 2) (cfg.aig_ptr.toNat - (ρ₁.base 2).toNat) f := fun f hf => by
    have r_ab : ∀ g, (array (t := i32) (ρ₁.base 2) ab ⋆
        region (ρ₁.base 2 + BitVec.ofNat 64 (4 * cfg.n_vars))
          (cfg.atom_bytes - 4 * cfg.n_vars)) g →
        region (ρ₁.base 2) cfg.atom_bytes g := fun g hg => by
      have ha := sep_mono (P' := region (ρ₁.base 2) (4 * cfg.n_vars)) (fun _ h => by
        have h' : array (t := i32) (ρ₁.base 2) ab _ := h
        rw [← hbytes32, ← hab_l]; exact array_to_region (by rw [hbytes32]; omega) h') hg
      rwa [region_merge_eq (n := cfg.atom_bytes) (by omega) (by omega)] at ha
    have r_so : ∀ g, (array (t := i32) (ρ₁.base 2 + BitVec.ofNat 64 cfg.atom_bytes) so ⋆
        region (ρ₁.base 2 + BitVec.ofNat 64 cfg.atom_bytes + BitVec.ofNat 64 (4 * cfg.n_nodes))
          (cfg.slice_bytes - 4 * cfg.n_nodes)) g →
        region (ρ₁.base 2 + BitVec.ofNat 64 cfg.atom_bytes) cfg.slice_bytes g := fun g hg => by
      have ha := sep_mono
        (P' := region (ρ₁.base 2 + BitVec.ofNat 64 cfg.atom_bytes) (4 * cfg.n_nodes))
        (fun _ h => by
          have h' : array (t := i32) (ρ₁.base 2 + BitVec.ofNat 64 cfg.atom_bytes) so _ := h
          rw [← hbytes32, ← hso_l]; exact array_to_region (by rw [hbytes32]; omega) h') hg
      rwa [region_merge_eq (n := cfg.slice_bytes) (by omega) (by omega)] at ha
    have hf' : ((array (t := i32) (ρ₁.base 2) ab ⋆
        region (ρ₁.base 2 + BitVec.ofNat 64 (4 * cfg.n_vars)) (cfg.atom_bytes - 4 * cfg.n_vars)) ⋆
        (array (t := i32) (ρ₁.base 2 + BitVec.ofNat 64 cfg.atom_bytes) so ⋆
        region (ρ₁.base 2 + BitVec.ofNat 64 cfg.atom_bytes + BitVec.ofNat 64 (4 * cfg.n_nodes))
          (cfg.slice_bytes - 4 * cfg.n_nodes))) f := by
      rw [hc_wb, show (ρ₁.base 1 + 128 : BitVec 64) = ρ₁.base 2 from hwb2,
        show ρ₁.base 1 + BitVec.ofNat 64 (128 + 4 * cfg.n_vars) =
          ρ₁.base 2 + BitVec.ofNat 64 (4 * cfg.n_vars) from by
          rw [← hwb2, BitVec.add_assoc, ← BitVec.ofNat_add],
        show ρ₁.base 1 + BitVec.ofNat 64 (128 + cfg.atom_bytes) =
          ρ₁.base 2 + BitVec.ofNat 64 cfg.atom_bytes from by
          rw [← hwb2, BitVec.add_assoc, ← BitVec.ofNat_add],
        show ρ₁.base 1 + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes) =
          ρ₁.base 2 + BitVec.ofNat 64 cfg.atom_bytes + BitVec.ofNat 64 (4 * cfg.n_nodes) from by
          rw [← hwb2, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            Nat.add_assoc]] at hf
      fperm hf
    have hsep := sep_mono2 r_ab r_so _ hf'
    rw [region_merge_eq (n := cfg.atom_bytes + cfg.slice_bytes) (by omega) (by omega)] at hsep
    have heq : cfg.aig_ptr.toNat - (ρ₁.base 2).toNat = cfg.atom_bytes + cfg.slice_bytes := by omega
    rw [heq]; exact hsep
  have hht_eq : cfg.ht_ptr = marksPtr + BitVec.ofNat 64 (8 * (cfg.aig_cap - aigLen)) := by
    dsimp only [marksPtr]; rw [hok.ht_ptr_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * cfg.aig_cap < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * aigLen + 8 * (cfg.aig_cap - aigLen) < 2 ^ 64)]
    omega
  have hright_reg : ∀ f, (array64 marksPtr (aw.drop aigLen) ⋆
      array (t := i32) cfg.ht_ptr ht ⋆
      array (t := i32) cfg.lits_ptr lp ⋆
      region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
        (cfg.lits_bytes - 4 * cfg.lits_cap)) f →
      region marksPtr ((ρ₁.base 2).toNat + ρ₁.size 2 - marksPtr.toNat) f := fun f hf => by
    have r1 : ∀ g, (array (t := i32) cfg.lits_ptr lp ⋆
        region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
          (cfg.lits_bytes - 4 * cfg.lits_cap)) g → region cfg.lits_ptr cfg.lits_bytes g :=
      fun g hg => by
        have ha := sep_mono (P' := region cfg.lits_ptr (4 * cfg.lits_cap)) (fun _ h => by
          have h' : array (t := i32) cfg.lits_ptr lp _ := h
          rw [← hbytes32, ← hlp_l]; exact array_to_region (by rw [hbytes32]; omega) h') hg
        rwa [region_merge_eq (n := cfg.lits_bytes) (by omega) (by omega)] at ha
    have r2 : ∀ g, (array (t := i32) cfg.ht_ptr ht ⋆ region cfg.lits_ptr cfg.lits_bytes) g →
        region cfg.ht_ptr (4 * cfg.ht_slots + cfg.lits_bytes) g := fun g hg => by
      have ha := sep_mono (P' := region cfg.ht_ptr (4 * cfg.ht_slots)) (fun _ h => by
        have h' : array (t := i32) cfg.ht_ptr ht _ := h
        rw [← hbytes32, ← hht_l]; exact array_to_region (by rw [hbytes32]; omega) h') hg
      rw [hok.lits_ptr_eq, region_merge_eq (n := 4 * cfg.ht_slots + cfg.lits_bytes) rfl (by omega)]
        at ha
      exact ha
    have r3 : ∀ g, (array64 marksPtr (aw.drop aigLen) ⋆
        region cfg.ht_ptr (4 * cfg.ht_slots + cfg.lits_bytes)) g →
        region marksPtr (8 * (cfg.aig_cap - aigLen) + 4 * cfg.ht_slots + cfg.lits_bytes) g :=
      fun g hg => by
        have ha := sep_mono (P' := region marksPtr (8 * (cfg.aig_cap - aigLen))) (fun _ h => by
          have h' : array64 marksPtr (aw.drop aigLen) _ := h
          rw [← hdrop]; exact array64_to_region (by omega) h') hg
        rw [hht_eq, region_merge_eq (n := 8 * (cfg.aig_cap - aigLen) + 4 * cfg.ht_slots +
          cfg.lits_bytes) (by omega) (by omega)] at ha
        exact ha
    have hf0 : (array64 marksPtr (aw.drop aigLen) ⋆ (array (t := i32) cfg.ht_ptr ht ⋆
        (array (t := i32) cfg.lits_ptr lp ⋆
         region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
           (cfg.lits_bytes - 4 * cfg.lits_cap)))) f := by fperm hf
    have h1 := sep_mono_r (fun _ h => sep_mono_r r1 h) hf0
    have h2 := sep_mono_r r2 h1
    have h3 := r3 _ h2
    have hsz_eq : (ρ₁.base 2).toNat + ρ₁.size 2 - marksPtr.toNat =
        8 * (cfg.aig_cap - aigLen) + 4 * cfg.ht_slots + cfg.lits_bytes := by omega
    rw [hsz_eq]; exact h3
  have hm_m : (((bvHdrMem (ρ₁.base 1) hdr ⋆
      region (ρ₁.base 2) (cfg.aig_ptr.toNat - (ρ₁.base 2).toNat)) ⋆
      array64 cfg.aig_ptr (aw.take aigLen)) ⋆
      region marksPtr ((ρ₁.base 2).toNat + ρ₁.size 2 - marksPtr.toNat)) m := by
    have hleft : ∀ g, (bvHdrMem (ρ₁.base 1) hdr ⋆
        (array (t := i32) (cfg.work_base + 128) ab ⋆
         region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
           (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
         array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
         region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
           (cfg.slice_bytes - 4 * cfg.n_nodes))) g →
        (bvHdrMem (ρ₁.base 1) hdr ⋆
         region (ρ₁.base 2) (cfg.aig_ptr.toNat - (ρ₁.base 2).toNat)) g := fun g hg =>
      sep_mono_r hleft_reg hg
    exact sep_mono2 (fun _ => sep_mono hleft) hright_reg _ hm_sp
  have hright_sp : (region marksPtr ((ρ₁.base 2).toNat + ρ₁.size 2 - marksPtr.toNat)) =
      (region marksPtr aigLen ⋆ region (marksPtr + BitVec.ofNat 64 aigLen)
        ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr.toNat + aigLen))) := by
    have hsum : aigLen + ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr.toNat + aigLen)) =
        (ρ₁.base 2).toNat + ρ₁.size 2 - marksPtr.toNat := by omega
    rw [← hsum]; exact region_split (by omega)
  have hm_r2 : (region marksPtr aigLen ⋆
      (((bvHdrMem (ρ₁.base 1) hdr ⋆
        region (ρ₁.base 2) (cfg.aig_ptr.toNat - (ρ₁.base 2).toNat)) ⋆
        array64 cfg.aig_ptr (aw.take aigLen)) ⋆
       region (marksPtr + BitVec.ofNat 64 aigLen)
        ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr.toNat + aigLen)))) m := by
    rw [hright_sp] at hm_m; fperm hm_m
  obtain ⟨marks0, hlen0, hm_b⟩ := region_sep_elim hm_r2
  refine ⟨marks0, hlen0, ?_⟩
  unfold bvCoiMemDataAt
  change (bytes marksPtr marks0 ⋆ _) m at hm_b
  rw [hlen0]; fperm hm_b

public theorem bv_marksPtr_bounds {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {hts lp : List (BitVec 32)}
    {g : Aig} (hok : BVWorkspaceOkGen false cfg hdr ab so aw hts lp)
    (haig : AigInv hdr g aw hts) (haig_len_eq : hdr.aig_len.toNat = g.A + 1 + g.nodes.size)
    (hfit_wb : cfg.work_base.toNat + cfg.avail < 2 ^ 64) :
    hdr.aig_len.toNat ≤ cfg.aig_cap ∧
    hdr.aig_len.toNat < bvDimacsBound ∧
    cfg.aig_ptr.toNat = cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes ∧
    cfg.aig_ptr.toNat + 8 * hdr.aig_len.toNat < 2 ^ 64 ∧
    (hdr.aig_ptr + (hdr.aig_len.setWidth 64 <<< OfNat.ofNat 3) =
      cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr.aig_len.toNat)) ∧
    ((cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr.aig_len.toNat)).toNat =
      cfg.aig_ptr.toNat + 8 * hdr.aig_len.toNat) ∧
    (hdr.work_end.toNat = cfg.work_base.toNat + cfg.avail) := by
  have haig_le_cap : hdr.aig_len.toNat ≤ cfg.aig_cap := by
    rw [haig_len_eq, ← hok.aig_len_eq]; exact haig.aig_len_le_cap
  have haig_bd : hdr.aig_len.toNat < bvDimacsBound :=
    Nat.lt_of_le_of_lt haig_le_cap (by rw [← hok.aig_len_eq]; exact haig.aig_cap_lt)
  have htot := hok.total_eq
  have haig_toNat : cfg.aig_ptr.toNat =
      cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes := by
    have haa := hok.atom_align; have hsa := hok.slice_align
    rw [hok.aig_ptr_eq, bv64_add_ofNat_toNat_local (by omega)]; omega
  have hmptr_64 : cfg.aig_ptr.toNat + 8 * hdr.aig_len.toNat < 2 ^ 64 := by omega
  have hsh : (hdr.aig_len.setWidth 64 <<< OfNat.ofNat 3).toNat = 8 * hdr.aig_len.toNat := by
    have hal := hdr.aig_len.isLt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : hdr.aig_len.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : hdr.aig_len.toNat * 2 ^ 3 < 2 ^ 64)]
    omega
  have hmptr_bv : hdr.aig_ptr + (hdr.aig_len.setWidth 64 <<< OfNat.ofNat 3) =
      cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr.aig_len.toNat) := by
    rw [hok.hdr_aig]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hsh, Nat.mod_eq_of_lt hmptr_64, bv64_add_ofNat_toNat_local hmptr_64]
  have hmptr_toNat : (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr.aig_len.toNat)).toNat =
      cfg.aig_ptr.toNat + 8 * hdr.aig_len.toNat := by
    rw [bv64_add_ofNat_toNat_local hmptr_64]
  have hwe_toNat : hdr.work_end.toNat = cfg.work_base.toNat + cfg.avail := by
    rw [hok.hdr_we, bv64_add_ofNat_toNat_local hfit_wb]
  exact ⟨haig_le_cap, haig_bd, haig_toNat, hmptr_64, hmptr_bv, hmptr_toNat, hwe_toNat⟩

/-! ### Unary Stepping Helpers for `bv_solve_bytes_body` -/

private theorem bv_solve_bytes_validate_call_wp {M : Module} (hnd : M.namesNodup)
    (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns)
    {progPtr workPtr : BitVec 64} {progBytes workInit : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {hint : InlineHint}
    {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hp_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hm_full : (bytes progPtr progBytes ⋆ (bytes workPtr workInit ⋆ R)) m)
    (hk : ∀ (b_val : Bool),
      (b_val = true ↔ progPtr ≠ 0#64 ∧ progPtr.toNat + progBytes.length < 2 ^ 64 ∧
        ValidBVP1 progBytes) →
      wp (Env.ofModule M ((runEnv M).orRun M)) Q (fun _ _ _ _ => False) (k (b_val, ())) m) :
    wp (Env.ofModule M ((runEnv M).orRun M)) Q (fun _ _ _ _ => False)
      (.call "bv_validate" (as := [i64, i64]) (bs := [.bool]) (hint := hint)
        (.var progPtr, .var (BitVec.ofNat 64 progBytes.length), ()) k) m := by
  have hVal := env_ofModule_bbCore_has_row
    (e := ⟨"bv_validate", [i64, i64], [.bool], bvValidateSpec, true⟩)
    (by simp [bbCoreSpecTable, Spec.Validate.specs]) (fun _ _ _ _ _ h => h)
  obtain ⟨m_vp, m_vw, hF_val, hm_vp, _⟩ := sep_split_2 hm_full
  have hspec_val : bbCoreAtEnv "bv_validate" [i64, i64] [.bool]
      (progPtr, BitVec.ofNat 64 progBytes.length, ()) m_vp
      (fun r m' => m' = m_vp ∧
        (r.1 = true ↔ progPtr ≠ 0#64 ∧ progPtr.toNat + progBytes.length < 2 ^ 64 ∧
          ValidBVP1 progBytes))
      (fun _ _ _ _ => False) :=
    (hVal (progPtr, BitVec.ofNat 64 progBytes.length, ()) m_vp _ _
      ⟨progBytes, emp, by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : progBytes.length < 2 ^ 64)],
       by fperm hm_vp, fun r hr => ⟨rfl, hr⟩⟩).2
  refine ⟨fun r m' => m' = m ∧
      (r.1 = true ↔ progPtr ≠ 0#64 ∧ progPtr.toNat + progBytes.length < 2 ^ 64 ∧
        ValidBVP1 progBytes),
    fun _ _ _ _ => False,
    env_ofModule_bbCore_wp hnd hCore mem_bbCore_validate hF_val hspec_val
      (fun r _ m' ⟨hm_e, hr_iff⟩ hFm' =>
        ⟨by subst hm_e; exact eq_sep_eq_unique hF_val hFm', hr_iff⟩),
    fun ⟨b_val, ⟨⟩⟩ m_v ⟨hm_v, hvb_iff⟩ => hm_v ▸ hk b_val hvb_iff, fun _ _ _ _ hx => hx⟩

public theorem bv_solve_bytes_lt128_wp {Γ : Env} {progPtr workPtr fuel : BitVec 64}
    {progLen workLen : Nat} {m : Mem 64}
    (halign : 64 ∣ workPtr.toNat) (hlt : workLen < 128) :
    Func.wp Γ Driver.bv_solve_bytes_body
      (progPtr, BitVec.ofNat 64 progLen, workPtr, BitVec.ofNat 64 workLen, fuel, ()) m
      (fun r m' => r = (0#64, ()) ∧ m' = m) (fun _ _ _ _ => False) := by
  unfold Func.wp Driver.bv_solve_bytes_body
  have hpad := bv64_pad_zero_of_dvd halign
  sym =>
    fsteps_nogrp
    all_goals tactic =>
      first
      | exact ⟨rfl, rfl⟩
      | (rw [show ((8#64 - (workPtr &&& 7#64)) &&& 7#64) = 0#64 from hpad,
           BitVec.zero_add] at hc
         simp only [show (128#64 : BitVec 64).toNat = 128 from rfl,
           Nat.mod_eq_of_lt (by omega : workLen < 2 ^ 64)] at hc
         omega)

private theorem bv_solve_bytes_exec_early_close {progPtr workPtr fuel : BitVec 64}
    {progBytes workInit pk : List UInt8} {R : Mem 64 → Prop} {m' : Mem 64}
    (hfuel : fuel ≠ 0#64) (hpk_len : pk.length = workInit.length)
    (hpk_eq : pk = Int.toBytes 8 (0#64 : BitVec 64).toInt ++ workInit.drop 8)
    (hm' : (bytes progPtr progBytes ⋆ (bytes workPtr pk ⋆ R)) m') :
    (0#64, ()).fst = 0#64 ∧ ∃ workOut : List UInt8, workOut.length = workInit.length ∧
      (fuel = 0#64 → workOut = workInit) ∧
      (fuel ≠ 0#64 → workOut.take 8 = Int.toBytes 8 0) ∧
      (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆ R) m' :=
  ⟨rfl, pk, hpk_len, fun h0 => absurd h0 hfuel,
    fun _ => by rw [hpk_eq, List.take_left' (Int.toBytes_length 8 _)]; rfl, by fperm hm'⟩

public theorem bv_solve_bytes_exec_early {M : Module} (hnd : M.namesNodup)
    (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns) (_hSolveMem : bvSolveBytesFn ∈ M.fns)
    {progPtr workPtr fuel : BitVec 64} {progBytes workInit : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hp_ne : progPtr ≠ 0#64) (hw_ne : workPtr ≠ 0#64) (halign : 64 ∣ workPtr.toNat)
    (h128 : 128 ≤ workInit.length)
    (hp_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hw_fit : workPtr.toNat + workInit.length < 2 ^ 64)
    (hm : (bytes progPtr progBytes ⋆ bytes workPtr workInit ⋆ R) m)
    (hfail : fuel = 0#64 ∨ ¬ ValidBVP1 progBytes ∨
      (ValidBVP1 progBytes ∧ ¬ bvInitFitsCond progBytes workInit.length)) :
    ∃ (fuel_run : Nat) (workOut : List UInt8) (m' : Mem 64),
      interpFn M fuel_run bvSolveBytesFn
        ⟨progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
          fuel, ()⟩ m = .ok (0#64, ()) m' ∧
      workOut.length = workInit.length ∧
      (fuel = 0#64 → workOut = workInit) ∧
      (fuel ≠ 0#64 → workOut.take 8 = Int.toBytes 8 0) ∧
      (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆ R) m' := by
  have ⟨fuel_run, r, m', hrun, hr0, workOut, hwo_len, hwo_0, hwo_ne, hwo_m⟩ :
      ∃ (fuel_run : Nat) (r : Tup Val [i64]) (m' : Mem 64),
        interpFn M fuel_run bvSolveBytesFn
          ⟨progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
            BitVec.ofNat 64 workInit.length, fuel, ()⟩ m = .ok r m' ∧
        r.1 = 0#64 ∧ ∃ workOut : List UInt8, workOut.length = workInit.length ∧
          (fuel = 0#64 → workOut = workInit) ∧
          (fuel ≠ 0#64 → workOut.take 8 = Int.toBytes 8 0) ∧
          (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆ R) m' := by
    refine bv_solve_bytes_of_wp ?_
    unfold Func.wp Driver.bv_solve_bytes_body
    have hpad := bv64_pad_zero_of_dvd halign
    sym =>
      fsteps_nogrp
      · tactic => exact ⟨rfl, workInit, rfl, fun _ => rfl, fun hf => absurd hc hf, hm⟩
      · ftactic =>
          have hfuel : fuel ≠ 0#64 := by assumption
          rw [bv64_pad_zero_of_dvd halign, BitVec.add_zero, BitVec.sub_zero]
          dsimp only
          refine bv_solve_bytes_validate_call_wp hnd hCore hp_fit (by fperm hm) ?_
          intro b_val hvb_iff
          have hm_reassoc : ((bytes progPtr progBytes ⋆ bytes workPtr workInit) ⋆ R) m := hm
          obtain ⟨m_sub2, m_rest2, hF2, hm_sub2, _⟩ := sep_split_sub hm_reassoc
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hbv : ValidBVP1 progBytes := (hvb_iff.mp hc).2.2
                have hnf : ¬ bvInitFitsCond progBytes workInit.length := by
                  rcases hfail with h0 | hn | ⟨_, hnf⟩
                  · exact absurd h0 hfuel
                  · exact absurd hbv hn
                  · exact hnf
                obtain ⟨vars, cwords, nodes, prog, hp⟩ := validBVP1_parse hbv
                obtain ⟨f_init, ret_i, m_init, hr_i, hiff_i, hnf_i, _⟩ :=
                  bv_init_workspace_sub_bytes hp hp_fit hw_fit
                    (rfl : workPtr + 128#64 = workPtr + 128#64) rfl hm_sub2
                have hri_f : ret_i = false := by
                  cases ret_i
                  · rfl
                  · exact absurd (hiff_i.mp rfl) hnf
                subst hri_f
                have hmi_eq : m_init = m_sub2 := hnf_i rfl
                subst hmi_eq
                refine ⟨fun r m' => r = (false, ()) ∧ m' = m, fun _ _ _ _ => False,
                  env_ofModule_runEnv_frame hnd (hCore _ mem_bbCore_initWorkspace) hF2
                    (interpFn_bbCore_to_mod hnd hCore hr_i)
                    (fun m' hm' => ⟨rfl, eq_sep_eq_unique hF2 hm'⟩),
                  fun r m' ⟨hr_eq, hm_e⟩ => ?_, fun _ _ _ _ hx => hx⟩
                subst hr_eq; subst hm_e
                sym =>
                  fsteps_nogrp
                  tactic =>
                    rename_i pk pk_h hpk hm'
                    exact bv_solve_bytes_exec_early_close hfuel hpk pk_h hm'
            · tactic =>
                rename_i pk pk_h hpk hm'
                exact bv_solve_bytes_exec_early_close hfuel hpk pk_h hm'
  rcases r with ⟨r0, ⟨⟩⟩; dsimp only at hr0; subst hr0
  exact ⟨fuel_run, workOut, m', hrun, hwo_len, hwo_0, hwo_ne, hwo_m⟩

public inductive BvCoiBranch (M : Module) (progPtr workPtr fuel : BitVec 64)
    (progBytes workInit : List UInt8) (m_ev_sub m_rest : Mem 64)
    (cfg : BVWorkspaceCfg) (hdr_ev : BVHdrState) (rootLit : BitVec 32) (Q : Post [i64]) : Prop
  | oom
      (hoom : hdr_ev.work_end.toNat < cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat ∨
        hdr_ev.work_end.toNat - (cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat) <
          hdr_ev.aig_len.toNat)
      (hQ : ∀ workOut m', workOut.length = workInit.length →
        workOut.take 8 = Int.toBytes 8 0 →
        (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆ Eq m_rest) m' → Q (0#64, ()) m')
  | dimacsFail
      (f_coi f_dim : Nat) (m_coi_sub m_dim_sub : Mem 64) (hdr_dim : BVHdrState)
      (hbd : cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat + hdr_ev.aig_len.toNat ≤
        hdr_ev.work_end.toNat)
      (hcoi : interpFn bbCoreModule f_coi (Tseitin.fns[0]) ⟨workPtr, rootLit, ()⟩
        (storeMem m_ev_sub i64 (workPtr + 64#64)
          (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev.aig_len.toNat))) = .ok () m_coi_sub)
      (hdim : interpFn bbCoreModule f_dim (Tseitin.fns[7]) ⟨workPtr, rootLit, ()⟩ m_coi_sub =
        .ok (false, ()) m_dim_sub)
      (hm_dim : (bytes progPtr progBytes ⋆ bvHdrMem workPtr hdr_dim ⋆
        region (workPtr + 128#64) (workInit.length - 128)) m_dim_sub)
      (hQ : ∀ workOut m', workOut.length = workInit.length →
        workOut.take 8 = Int.toBytes 8 0 →
        (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆ Eq m_rest) m' → Q (0#64, ()) m')
  | kissatCall
      (f_coi f_dim fuelK : Nat) (m_coi_sub m_dim_sub m_fin : Mem 64) (hdr_dim : BVHdrState)
      (preData dbs : List UInt8) (dstart kcap rK : BitVec 64)
      (hbd : cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat + hdr_ev.aig_len.toNat ≤
        hdr_ev.work_end.toNat)
      (hcoi : interpFn bbCoreModule f_coi (Tseitin.fns[0]) ⟨workPtr, rootLit, ()⟩
        (storeMem m_ev_sub i64 (workPtr + 64#64)
          (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev.aig_len.toNat))) = .ok () m_coi_sub)
      (hdim : interpFn bbCoreModule f_dim (Tseitin.fns[7]) ⟨workPtr, rootLit, ()⟩ m_coi_sub =
        .ok (true, ()) m_dim_sub)
      (hdstart : dstart = hdr_dim.dimacs_start) (hkcap : kcap = dstart - workPtr)
      (hdlen : hdr_dim.dimacs_len.toNat = dbs.length)
      (hdend : dstart.toNat + dbs.length = workPtr.toNat + workInit.length)
      (hd_ge : (workPtr + 128#64).toNat ≤ dstart.toNat)
      (hpre_len : preData.length = dstart.toNat - (workPtr + 128#64).toNat)
      (hm_dim : (bytes progPtr progBytes ⋆ bvHdrMem workPtr hdr_dim ⋆
        bytes (workPtr + 128#64) preData ⋆ bytes dstart dbs) m_dim_sub)
      (hK : ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈ M.fns.map Fn.sig)
      (hrunK : ∀ m_k, (Eq (storeMem m_dim_sub i64 workPtr 0#64) ⋆ Eq m_rest) m_k →
        interpModule M fuelK "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
          ⟨dstart, BitVec.ofNat 64 dbs.length, workPtr, kcap, fuel, ()⟩ m_k = .ok (rK, ()) m_fin)
      (hQ : Q (rK, ()) m_fin)

public inductive BvPostInitBranch (M : Module) (progPtr workPtr fuel : BitVec 64)
    (progBytes workInit : List UInt8) (m_sub m_rest : Mem 64) (Q : Post [i64]) : Prop
  | evalFail
      (f_init f_ev : Nat) (m_init_sub m_ev_sub : Mem 64)
      (cfg : BVWorkspaceCfg) (hdr_ev : BVHdrState)
      (ab so' : List (BitVec 32)) (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32))
      (hinit : interpFn bbCoreModule f_init (Driver.fns[5])
        ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m_sub =
        .ok (true, ()) m_init_sub)
      (heval : interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
        .ok (false, ()) m_ev_sub)
      (hc_wb : cfg.work_base = workPtr) (hc_av : cfg.avail = workInit.length)
      (hok_ev : BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp')
      (hm_ev : (bytes progPtr progBytes ⋆
        bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev_sub)
      (hQ : ∀ workOut m', workOut.length = workInit.length →
        workOut.take 8 = Int.toBytes 8 0 →
        (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆ Eq m_rest) m' → Q (0#64, ()) m')
  | trivialUnsat
      (f_init f_ev : Nat) (m_init_sub m_ev_sub : Mem 64)
      (cfg : BVWorkspaceCfg) (hdr_ev : BVHdrState)
      (ab so' : List (BitVec 32)) (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32))
      (hinit : interpFn bbCoreModule f_init (Driver.fns[5])
        ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m_sub =
        .ok (true, ()) m_init_sub)
      (heval : interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
        .ok (true, ()) m_ev_sub)
      (hc_wb : cfg.work_base = workPtr) (hc_av : cfg.avail = workInit.length)
      (hok_ev : BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp')
      (hso_lt : hdr_ev.root_node.toNat < so'.length)
      (hroot0 : so'.getD hdr_ev.root_node.toNat 0#32 = 0#32)
      (hm_ev : (bytes progPtr progBytes ⋆
        bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev_sub)
      (hQ : ∀ workOut m', workOut.length = workInit.length →
        (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆ Eq m_rest) m' → Q (20#64, ()) m')
  | trivialSat
      (f_init f_ev : Nat) (m_init_sub m_ev_sub : Mem 64)
      (cfg : BVWorkspaceCfg) (hdr_ev : BVHdrState)
      (ab so' : List (BitVec 32)) (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32))
      (hinit : interpFn bbCoreModule f_init (Driver.fns[5])
        ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m_sub =
        .ok (true, ()) m_init_sub)
      (heval : interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
        .ok (true, ()) m_ev_sub)
      (hc_wb : cfg.work_base = workPtr) (hc_av : cfg.avail = workInit.length)
      (hok_ev : BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp')
      (hso_lt : hdr_ev.root_node.toNat < so'.length)
      (hroot1 : so'.getD hdr_ev.root_node.toNat 0#32 = 1#32)
      (hm_ev : (bytes progPtr progBytes ⋆
        bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev_sub)
      (hQ : ∀ workOut m', workOut.length = workInit.length →
        workOut.take 8 = Int.toBytes 8 bvTrivialSatMagic.toInt →
        (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆ Eq m_rest) m' → Q (10#64, ()) m')
  | coiPhase
      (f_init f_ev : Nat) (m_init_sub m_ev_sub : Mem 64)
      (cfg : BVWorkspaceCfg) (hdr_ev : BVHdrState) (g' : Aig)
      (ab so' : List (BitVec 32)) (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32))
      (hinit : interpFn bbCoreModule f_init (Driver.fns[5])
        ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m_sub =
        .ok (true, ()) m_init_sub)
      (heval : interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
        .ok (true, ()) m_ev_sub)
      (hc_wb : cfg.work_base = workPtr) (hc_av : cfg.avail = workInit.length)
      (hok_ev : BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp')
      (haig : AigInv hdr_ev g' aw' ht')
      (haig_len_eq : hdr_ev.aig_len.toNat = g'.A + 1 + g'.nodes.size)
      (hso_lt : hdr_ev.root_node.toNat < so'.length)
      (hne0 : so'.getD hdr_ev.root_node.toNat 0#32 ≠ 0#32)
      (hne1 : so'.getD hdr_ev.root_node.toNat 0#32 ≠ 1#32)
      (hm_ev : (bytes progPtr progBytes ⋆
        bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev_sub)
      (cbr : BvCoiBranch M progPtr workPtr fuel progBytes workInit m_ev_sub m_rest cfg hdr_ev
        (so'.getD hdr_ev.root_node.toNat 0#32) Q)

private theorem bv_solve_bytes_store_val_blast {progPtr workPtr v : BitVec 64}
    {progBytes : List UInt8} {m_sub m m_rest : Mem 64}
    {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    (hc_wb : cfg.work_base = workPtr)
    (h128 : 128 ≤ cfg.avail) (hfit : cfg.avail ≤ 2 ^ 64)
    (hok : BVWorkspaceOkGen false cfg hdr ab so aw ht lp)
    (hm_sub : (bytes progPtr progBytes ⋆ bvBlastMemAt workPtr cfg hdr ab so aw ht lp) m_sub)
    (hF : (Eq m_sub ⋆ Eq m_rest) m) :
    ∃ bs : List UInt8, bs.length = cfg.avail ∧ storeOk m i64 workPtr ∧
      (bytes progPtr progBytes ⋆
        bytes workPtr (Int.toBytes 8 v.toInt ++ bs.drop 8) ⋆ Eq m_rest)
        (storeMem m i64 workPtr v) := by
  have hm_f : (bytes progPtr progBytes ⋆ bvBlastMemAt workPtr cfg hdr ab so aw ht lp ⋆
      Eq m_rest) m := eq_frame_extract hm_sub hF
  obtain ⟨bs, hlen, _, hm_bs⟩ := bvBlastMemAt_to_workBytes hc_wb h128 hfit hok hm_f
  have hm_st : (bytes workPtr bs ⋆ (bytes progPtr progBytes ⋆ Eq m_rest)) m := by fperm hm_bs
  obtain ⟨hst, hm_fin⟩ := store_bytes_u64_head (v := v) (by omega) (by omega) hm_st
  exact ⟨bs, hlen, hst, by fperm hm_fin⟩

private theorem env_ofModule_evalProgram_frame {M : Module} (hnd : M.namesNodup)
    (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns)
    {workPtr : BitVec 64} {m_init_sub m1 m_ev_sub : Mem 64} {F : Mem 64 → Prop}
    {f_ev : Nat} {ret_ev : Bool}
    (hF1 : (Eq m_init_sub ⋆ F) m1)
    (heval : interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
      .ok (ret_ev, ()) m_ev_sub) :
    Env.ofModule M ((runEnv M).orRun M) "bv_eval_program" [i64] [.bool] (workPtr, ()) m1
      (fun r m' => r = (ret_ev, ()) ∧ (Eq m_ev_sub ⋆ F) m') (fun _ _ _ _ => False) := by
  have h1 : interpFn M f_ev
      ⟨"bv_eval_program", [i64], [.bool], Driver.bv_eval_program_body⟩ (workPtr, ()) m_init_sub =
      .ok (ret_ev, ()) m_ev_sub := by
    have h1' := interpFn_bbCore_to_mod hnd hCore heval
    change interpFn M f_ev ⟨"bv_eval_program", [i64], [.bool], Driver.bv_eval_program_body⟩
      (workPtr, ()) m_init_sub = .ok (ret_ev, ()) m_ev_sub at h1'
    exact h1'
  have hfn0 : bvEvalProgramFn ∈ M.fns :=
    hCore _ (bvEvalProgramFn_eq ▸ mem_bbCore_evalProgram)
  have hfn : ⟨"bv_eval_program", [i64], [.bool], Driver.bv_eval_program_body⟩ ∈ M.fns := hfn0
  exact env_ofModule_runEnv_frame hnd hfn hF1 h1 (fun _ hm' => ⟨rfl, hm'⟩)

private theorem load_slice_off_root {h : BitVec 64} {s : BVHdrState}
    {so : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : s.root_node.toNat < so.length)
    (hm : (bvHdrMem h s ⋆ (array (t := i32) s.slice_off_ptr so ⋆ R)) m) :
    loadVal m i32 (s.slice_off_ptr + s.root_node.setWidth 64 * 4#64) =
      some (so.getD s.root_node.toNat 0#32) := by
  have heq : s.root_node.setWidth 64 * 4#64 = BitVec.ofNat 64 (i32.bytes * s.root_node.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have hi := s.root_node.isLt
    change ((s.root_node.setWidth 64).toNat * 4) % 2 ^ 64 = (4 * s.root_node.toNat) % 2 ^ 64
    rw [BitVec.toNat_setWidth]; omega
  rw [heq, ← list_getD_eq_getElem so 0#32 hlt]
  exact loadVal_array (t := i32) (by decide) hlt (R := bvHdrMem h s ⋆ R) (by fperm hm)

private theorem bv_blast_mem_unpack_root {progPtr workPtr : BitVec 64} {progBytes : List UInt8}
    {m2 m_ev_sub m_rest : Mem 64} {cfg : BVWorkspaceCfg} {hdr_ev : BVHdrState}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' : List (BitVec 32)}
    (hc_wb : cfg.work_base = workPtr) (hok : BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp')
    (hm_ev : (bytes progPtr progBytes ⋆
      bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev_sub)
    (hF2 : (Eq m_ev_sub ⋆ Eq m_rest) m2) :
    (bvHdrMem workPtr hdr_ev ⋆ (array (t := i32) hdr_ev.slice_off_ptr so' ⋆
      (bytes progPtr progBytes ⋆
       array (t := i32) (workPtr + 128) ab ⋆
       region (workPtr + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
         (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
       region (workPtr + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
         (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
       array64 cfg.aig_ptr aw' ⋆
       array (t := i32) cfg.ht_ptr ht' ⋆
       array (t := i32) cfg.lits_ptr lp' ⋆
       region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
         (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆
       Eq m_rest))) m2 := by
  have hm_f := eq_frame_extract hm_ev hF2
  unfold bvBlastMemAt at hm_f
  rw [hc_wb] at hm_f; rw [hok.hdr_so, hc_wb]; fperm hm_f

public theorem bv_solve_bytes_exec_post_init {M : Module} (hnd : M.namesNodup)
    (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns) (_hSolveMem : bvSolveBytesFn ∈ M.fns)
    {progPtr workPtr fuel : BitVec 64} {progBytes workInit : List UInt8}
    {m m_sub m_rest : Mem 64}
    (hfuel : fuel ≠ 0#64) (hp_ne : progPtr ≠ 0#64) (hw_ne : workPtr ≠ 0#64)
    (halign : 64 ∣ workPtr.toNat) (h128 : 128 ≤ workInit.length)
    (hp_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hw_fit : workPtr.toNat + workInit.length < 2 ^ 64)
    (hval : ValidBVP1 progBytes)
    (hm_sub : (bytes progPtr progBytes ⋆ bytes workPtr workInit) m_sub)
    (hF : (Eq m_sub ⋆ Eq m_rest) m)
    {Q : Post [i64]}
    (br : BvPostInitBranch M progPtr workPtr fuel progBytes workInit m_sub m_rest Q) :
    ∃ fuel_run r m', interpFn M fuel_run bvSolveBytesFn
      ⟨progPtr, BitVec.ofNat 64 progBytes.length, workPtr, BitVec.ofNat 64 workInit.length,
        fuel, ()⟩ m = .ok r m' ∧ Q r m' := by
  refine bv_solve_bytes_of_wp ?_
  unfold Func.wp Driver.bv_solve_bytes_body
  have hpad := bv64_pad_zero_of_dvd halign
  sym =>
    fsteps_nogrp
    ftactic =>
        rw [bv64_pad_zero_of_dvd halign, BitVec.add_zero, BitVec.sub_zero]
        dsimp only
        refine bv_solve_bytes_validate_call_wp hnd hCore hp_fit
          (by fperm (eq_frame_extract hm_sub hF)) ?_
        intro b_val hvb_iff
        have hbv_true : b_val = true := hvb_iff.mpr ⟨hp_ne, hp_fit, hval⟩
        subst hbv_true
        sym =>
          fsteps_nogrp
          ftactic =>
              clear hvb_iff
              have hstep_init : ∀ {f_init : Nat} {m_init_sub : Mem 64},
                  interpFn bbCoreModule f_init (Driver.fns[5])
                    ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m_sub =
                    .ok (true, ()) m_init_sub →
                  Env.ofModule M ((runEnv M).orRun M) "bv_init_workspace"
                    [i64, i64, i64, i64] [.bool]
                    (workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()) m
                    (fun r m' => r = (true, ()) ∧ (Eq m_init_sub ⋆ Eq m_rest) m')
                    (fun _ _ _ _ => False) := fun hinit =>
                env_ofModule_runEnv_frame hnd (hCore _ mem_bbCore_initWorkspace) hF
                  (interpFn_bbCore_to_mod hnd hCore hinit) (fun _ hm' => ⟨rfl, hm'⟩)
              have hstep_eval : ∀ {m1 m_init_sub : Mem 64} {f_ev : Nat} {ret_ev : Bool}
                  {m_ev_sub : Mem 64},
                  (Eq m_init_sub ⋆ Eq m_rest) m1 →
                  interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
                    .ok (ret_ev, ()) m_ev_sub →
                  Env.ofModule M ((runEnv M).orRun M) "bv_eval_program" [i64] [.bool]
                    (workPtr, ()) m1
                    (fun r m' => r = (ret_ev, ()) ∧ (Eq m_ev_sub ⋆ Eq m_rest) m')
                    (fun _ _ _ _ => False) := fun hF1 heval =>
                env_ofModule_evalProgram_frame hnd hCore hF1 heval
              have hto_root : ∀ {f_init f_ev : Nat} {m_init_sub m_ev_sub : Mem 64}
                  {cfg : BVWorkspaceCfg} {hdr_ev : BVHdrState}
                  {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' : List (BitVec 32)}
                  {k : BitVec 32 → Expr Val Cont [i64]},
                  interpFn bbCoreModule f_init (Driver.fns[5])
                    ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m_sub =
                    .ok (true, ()) m_init_sub →
                  interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
                    .ok (true, ()) m_ev_sub →
                  cfg.work_base = workPtr →
                  BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp' →
                  hdr_ev.root_node.toNat < so'.length →
                  (bytes progPtr progBytes ⋆
                    bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev_sub →
                  (∀ m2, (Eq m_ev_sub ⋆ Eq m_rest) m2 →
                    (loadVal m2 i64 (workPtr + 24#64) = some hdr_ev.aig_ptr →
                     loadVal m2 i32 (workPtr + 100#64) = some hdr_ev.aig_len →
                     wp (Env.ofModule M ((runEnv M).orRun M)) Q (fun _ _ _ _ => False)
                       (k (so'.getD hdr_ev.root_node.toNat 0#32)) m2)) →
                  wp (Env.ofModule M ((runEnv M).orRun M)) Q (fun _ _ _ _ => False)
                    (.call "bv_init_workspace" (as := [i64, i64, i64, i64]) (bs := [.bool])
                      (.var workPtr, .var workPtr, .var (BitVec.ofNat 64 workInit.length),
                        .var progPtr, ())
                      fun p => .jnz (.var p.1)
                        (.call "bv_eval_program" (as := [i64]) (bs := [.bool])
                          (.var workPtr, ()) fun p => .jnz (.var p.1)
                          (.let_ ⟨.add i64, (.var workPtr, .imm 48, ())⟩ fun p =>
                            .load i64 (.var p.1) fun ld =>
                              .let_ ⟨.add i64, (.var workPtr, .imm 92, ())⟩ fun p =>
                                .load i32 (.var p.1) fun ld_1 =>
                                  .let_ ⟨.zext 32 64, (.var ld_1, ())⟩ fun p =>
                                    .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p =>
                                      .let_ ⟨.add i64, (.var ld, .var p.1, ())⟩ fun p =>
                                        .load i32 (.var p.1) k)
                          (.store (t := i64) (.imm 0) (.var workPtr) (.ret (.imm 0, ()))))
                        (.store (t := i64) (.imm 0) (.var workPtr) (.ret (.imm 0, ())))) m := by
                intro f_init f_ev m_init_sub m_ev_sub cfg hdr_ev ab so' aw' ht' lp' k
                  hinit heval hc_wb hok_ev hso_lt hm_ev hk
                refine ⟨_, _, hstep_init hinit, fun r m1 ⟨hr_i, hF1⟩ => ?_, fun _ _ _ _ hx => hx⟩
                subst hr_i; c0_hsplit
                · clear hc
                  refine ⟨_, _, hstep_eval hF1 heval,
                    fun r m2 ⟨hr_e, hF2⟩ => ?_, fun _ _ _ _ hx => hx⟩
                  subst hr_e; c0_hsplit
                  · clear hc
                    have hm2_load := bv_blast_mem_unpack_root hc_wb hok_ev hm_ev hF2
                    have hl_so := load_hdr_slice_off_ptr hm2_load
                    have hl_rn := load_hdr_root_node hm2_load
                    have hl_rl := load_slice_off_root hso_lt hm2_load
                    have hl_ap := load_hdr_aig_ptr hm2_load
                    have hl_al := load_hdr_aig_len hm2_load
                    clear hm2_load
                    sym =>
                      fsteps_nogrp
                      ftactic => refine head_wp_load rfl hl_so ?_
                      fsteps_nogrp
                      ftactic => refine head_wp_load rfl hl_rn ?_
                      fsteps_nogrp
                      ftactic => refine head_wp_load rfl hl_rl ?_
                      tactic => exact hk m2 hF2 hl_ap hl_al
                  · cases hc
                · cases hc
              rcases br with
                ⟨f_init, f_ev, m_init_sub, m_ev_sub, cfg, hdr_ev, ab, so', aw', ht', lp',
                  hinit, heval, hc_wb, hc_av, hok_ev, hm_ev, hQ_br⟩ |
                ⟨f_init, f_ev, m_init_sub, m_ev_sub, cfg, hdr_ev, ab, so', aw', ht', lp',
                  hinit, heval, hc_wb, hc_av, hok_ev, hso_lt, hroot0, hm_ev, hQ_br⟩ |
                ⟨f_init, f_ev, m_init_sub, m_ev_sub, cfg, hdr_ev, ab, so', aw', ht', lp',
                  hinit, heval, hc_wb, hc_av, hok_ev, hso_lt, hroot1, hm_ev, hQ_br⟩ |
                ⟨f_init, f_ev, m_init_sub, m_ev_sub, cfg, hdr_ev, g', ab, so', aw', ht', lp',
                  hinit, heval, hc_wb, hc_av, hok_ev, haig, haig_len_eq, hso_lt, hne0, hne1,
                  hm_ev, cbr⟩
              · refine ⟨_, _, hstep_init hinit, fun r m1 ⟨hr_i, hF1⟩ => ?_, fun _ _ _ _ hx => hx⟩
                subst hr_i; c0_hsplit
                · clear hc
                  refine ⟨_, _, hstep_eval hF1 heval,
                    fun r m2 ⟨hr_e, hF2⟩ => ?_, fun _ _ _ _ hx => hx⟩
                  subst hr_e; c0_hsplit
                  · cases hc
                  · clear hc
                    obtain ⟨bs, hbs_len, hst, hm_fin⟩ := bv_solve_bytes_store_val_blast (v := 0#64)
                      hc_wb (by rw [hc_av]; exact h128) (by rw [hc_av]; omega) hok_ev hm_ev hF2
                    refine FC.Head.head_wp_store rfl rfl ⟨hst, hm_fin⟩ fun m_end hm_end => ?_
                    exact hQ_br _ _
                      (by simp [Int.toBytes_length, List.length_drop]; rw [hbs_len, hc_av]; omega)
                      (by rw [List.take_left' (Int.toBytes_length 8 _)]; rfl) hm_end
                · cases hc
              · refine hto_root hinit heval hc_wb hok_ev hso_lt hm_ev fun m2 hF2 _ _ => ?_
                sym =>
                  fsteps_nogrp
                  tactic =>
                    have hm_f : (bytes progPtr progBytes ⋆
                        bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp' ⋆
                        Eq m_rest) m2 := eq_frame_extract hm_ev hF2
                    obtain ⟨bs, hlen, _, hm_bs⟩ := bvBlastMemAt_to_workBytes hc_wb
                      (by rw [hc_av]; exact h128) (by rw [hc_av]; omega) hok_ev hm_f
                    exact hQ_br bs m2 (by rw [hlen, hc_av]) hm_bs
              · refine hto_root hinit heval hc_wb hok_ev hso_lt hm_ev fun m2 hF2 _ _ => ?_
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    obtain ⟨bs, hbs_len, hst, hm_fin⟩ := bv_solve_bytes_store_val_blast
                      (v := bvTrivialSatMagic) hc_wb (by rw [hc_av]; exact h128)
                      (by rw [hc_av]; omega) hok_ev hm_ev hF2
                    refine FC.Head.head_wp_store rfl rfl ⟨hst, hm_fin⟩ fun m_end hm_end => ?_
                    exact hQ_br _ _
                      (by simp [Int.toBytes_length, List.length_drop]; rw [hbs_len, hc_av]; omega)
                      (by rw [List.take_left' (Int.toBytes_length 8 _)]) hm_end
              · refine hto_root hinit heval hc_wb hok_ev hso_lt hm_ev fun m2 hF2 hl_ap hl_al => ?_
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    obtain ⟨_, _, _, _, hmptr_bv, hmptr_toNat, _⟩ :=
                      bv_marksPtr_bounds hok_ev haig haig_len_eq (hc_wb ▸ hc_av ▸ hw_fit)
                    let marksPtr := cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev.aig_len.toNat)
                    let hdr_mp : BVHdrState := { hdr_ev with marks_ptr := marksPtr }
                    have hm_ev_hdr : (bvHdrMem workPtr hdr_ev ⋆
                        (bytes progPtr progBytes ⋆
                         array (t := i32) (cfg.work_base + 128) ab ⋆
                         region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
                           (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
                         array (t := i32) (cfg.work_base +
                           BitVec.ofNat 64 (128 + cfg.atom_bytes)) so' ⋆
                         region (cfg.work_base +
                           BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
                           (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
                         array64 cfg.aig_ptr aw' ⋆
                         array (t := i32) cfg.ht_ptr ht' ⋆
                         array (t := i32) cfg.lits_ptr lp' ⋆
                         region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
                           (cfg.lits_bytes - 4 * cfg.lits_cap))) m_ev_sub := by
                      unfold bvBlastMemAt at hm_ev; fperm hm_ev
                    obtain ⟨hok_mp_sub, hm_mp_sub⟩ := store_hdr_marks_ptr marksPtr hm_ev_hdr
                    sym =>
                      ftactic => refine head_wp_load rfl hl_ap ?_
                      fsteps_nogrp
                      ftactic => refine head_wp_load rfl hl_al ?_
                      fsteps_nogrp
                      ftactic =>
                        rw [hmptr_bv]
                        refine FC.Head.head_wp_store
                          (P := Eq (storeMem m_ev_sub i64 (workPtr + 64#64) marksPtr))
                          (R := Eq m_rest) rfl rfl
                          ⟨storeOk_frame hF2 hok_mp_sub,
                            storeMem_frame hF2 hok_mp_sub marksPtr⟩
                          fun m_mp hF_mp => ?_
                        have hm_mp_blast : (bytes progPtr progBytes ⋆
                            bvBlastMemAt workPtr cfg hdr_mp ab so' aw' ht' lp')
                            (storeMem m_ev_sub i64 (workPtr + 64#64) marksPtr) := by
                          unfold bvBlastMemAt; fperm hm_mp_sub
                        have hok_mp : BVWorkspaceOkGen false cfg hdr_mp ab so' aw' ht' lp' :=
                          { hok_ev with }
                        refine wp_join_group (ts := []) (fun _ ml =>
                            (hdr_ev.work_end.toNat < marksPtr.toNat ∨
                              hdr_ev.work_end.toNat - marksPtr.toNat <
                                hdr_ev.aig_len.toNat) ∧
                            (Eq (storeMem m_ev_sub i64 (workPtr + 64#64) marksPtr) ⋆
                              Eq m_rest) ml) ?_ ?_
                        · intro Js _ ml ⟨hoom_m, hF_ml⟩
                          rw [Blocks.get_here]
                          rcases cbr with ⟨_, hQ_oom⟩ | ⟨_, _, _, _, _, hbd, _⟩ |
                              ⟨_, _, _, _, _, _, _, _, _, _, _, hbd, _⟩
                          · obtain ⟨bs, hbs_len, hst0, hm_fin⟩ :=
                              bv_solve_bytes_store_val_blast
                                (v := 0#64) hc_wb (by rw [hc_av]; exact h128)
                                (by rw [hc_av]; omega) hok_mp hm_mp_blast hF_ml
                            refine FC.Head.head_wp_store rfl rfl ⟨hst0, hm_fin⟩
                              fun m_end hm_end => ?_
                            exact hQ_oom _ _
                              (by simp [Int.toBytes_length, List.length_drop]
                                  rw [hbs_len, hc_av]; omega)
                              (by rw [List.take_left' (Int.toBytes_length 8 _)]; rfl) hm_end
                          · exfalso
                            have hmp_nat : marksPtr.toNat =
                                cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat := hmptr_toNat
                            rcases hoom_m with h1 | h2 <;> omega
                          · exfalso
                            have hmp_nat : marksPtr.toNat =
                                cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat := hmptr_toNat
                            rcases hoom_m with h1 | h2 <;> omega
                        · intro Js hJs
                          have hm_hdr_mp := eq_frame_extract hm_mp_sub hF_mp
                          rw [sep_assoc] at hm_hdr_mp
                          have hl_mp := load_hdr_marks_ptr hm_hdr_mp
                          have hl_we := load_hdr_work_end hm_hdr_mp
                          have hl_al2 := load_hdr_aig_len hm_hdr_mp
                          clear hm_hdr_mp
                          sym =>
                            fsteps_nogrp
                            ftactic => refine head_wp_load rfl hl_mp ?_
                            fsteps_nogrp
                            ftactic => refine head_wp_load rfl hl_we ?_
                            fsteps_nogrp
                            · tactic => exact ⟨Or.inl hc, hF_mp⟩
                            · ftactic =>
                                have hle1 : marksPtr.toNat ≤ hdr_ev.work_end.toNat := by omega
                                clear hc
                                sym =>
                                  ftactic => refine head_wp_load rfl hl_al2 ?_
                                  fsteps_nogrp
                                  ftactic => refine head_wp_load rfl hl_we ?_
                                  fsteps_nogrp
                                  ftactic => refine head_wp_load rfl hl_mp ?_
                                  fsteps_nogrp
                                  · tactic =>
                                      have hc' : hdr_ev.work_end.toNat - marksPtr.toNat <
                                          hdr_ev.aig_len.toNat := by
                                        have hm := marksPtr.isLt; have hw := hdr_ev.work_end.isLt
                                        have h_eq :
                                            (2 ^ 64 - marksPtr.toNat + hdr_ev.work_end.toNat) %
                                              2 ^ 64 = hdr_ev.work_end.toNat - marksPtr.toNat := by
                                          omega
                                        rw [h_eq] at hc; have := hdr_ev.aig_len.isLt; omega
                                      exact ⟨Or.inr hc', hF_mp⟩
                                  · ftactic =>
                                      have hle2 : hdr_ev.aig_len.toNat ≤
                                          hdr_ev.work_end.toNat - marksPtr.toNat := by
                                        have hm := marksPtr.isLt; have hw := hdr_ev.work_end.isLt
                                        have h_eq :
                                            (2 ^ 64 - marksPtr.toNat + hdr_ev.work_end.toNat) %
                                              2 ^ 64 = hdr_ev.work_end.toNat - marksPtr.toNat := by
                                          omega
                                        omega
                                      clear hc
                                      have hcoi_dim : ∀ {f_coi f_dim : Nat} {ret_d : Bool}
                                          {m_coi_sub m_dim_sub : Mem 64}
                                          {k : Tup Val [.bool] → Expr Val Cont [i64]},
                                          interpFn bbCoreModule f_coi (Tseitin.fns[0])
                                            ⟨workPtr, so'.getD hdr_ev.root_node.toNat 0#32, ()⟩
                                            (storeMem m_ev_sub i64 (workPtr + 64#64) marksPtr) =
                                            .ok () m_coi_sub →
                                          interpFn bbCoreModule f_dim (Tseitin.fns[7])
                                            ⟨workPtr, so'.getD hdr_ev.root_node.toNat 0#32, ()⟩
                                            m_coi_sub = .ok (ret_d, ()) m_dim_sub →
                                          (∀ m4, (Eq m_dim_sub ⋆ Eq m_rest) m4 →
                                            wp (Env.ofModule M ((runEnv M).orRun M)) Q
                                              (fun _ _ _ _ => False) (k (ret_d, ())) m4) →
                                          wp (Env.ofModule M ((runEnv M).orRun M)) Q
                                            (fun _ _ _ _ => False)
                                            (.call "bv_coi_mark" (as := [i64, i32]) (bs := [])
                                              (.var workPtr,
                                                .var (so'.getD hdr_ev.root_node.toNat 0#32), ())
                                              fun _ => .call "bv_dimacs_write"
                                                (as := [i64, i32]) (bs := [.bool])
                                                (.var workPtr,
                                                  .var (so'.getD hdr_ev.root_node.toNat 0#32), ())
                                                k) m_mp := by
                                        intro f_coi f_dim ret_d m_coi_sub m_dim_sub k hcoi hdim hk
                                        have hstep_coi : Env.ofModule M ((runEnv M).orRun M)
                                            "bv_coi_mark" [i64, i32] []
                                            (workPtr, so'.getD hdr_ev.root_node.toNat 0#32, ())
                                            m_mp (fun _ m' => (Eq m_coi_sub ⋆ Eq m_rest) m')
                                            (fun _ _ _ _ => False) :=
                                          env_ofModule_runEnv_frame hnd
                                            (hCore _ mem_bbCore_coiMark) hF_mp
                                            (interpFn_bbCore_to_mod hnd hCore hcoi)
                                            (fun _ hm' => hm')
                                        refine ⟨_, _, hstep_coi, fun _ m3 hF3 => ?_,
                                          fun _ _ _ _ hx => hx⟩
                                        have hstep_dim : Env.ofModule M ((runEnv M).orRun M)
                                            "bv_dimacs_write" [i64, i32] [.bool]
                                            (workPtr, so'.getD hdr_ev.root_node.toNat 0#32, ()) m3
                                            (fun r m' => r = (ret_d, ()) ∧
                                              (Eq m_dim_sub ⋆ Eq m_rest) m')
                                            (fun _ _ _ _ => False) :=
                                          env_ofModule_runEnv_frame hnd
                                            (hCore _ mem_bbCore_dimacsWrite) hF3
                                            (interpFn_bbCore_to_mod hnd hCore hdim)
                                            (fun _ hm' => ⟨rfl, hm'⟩)
                                        exact ⟨_, _, hstep_dim,
                                          fun r m4 ⟨hr_d, hF4⟩ => hr_d ▸ hk m4 hF4,
                                          fun _ _ _ _ hx => hx⟩
                                      rcases cbr with ⟨hoom, _⟩ |
                                          ⟨f_coi, f_dim, m_coi_sub, m_dim_sub, hdr_dim, _,
                                            hcoi, hdim, hm_dim, hQ_br⟩ |
                                          ⟨f_coi, f_dim, fuelK, m_coi_sub, m_dim_sub, m_fin,
                                            hdr_dim, preData, dbs, dstart, kcap, rK, _, hcoi,
                                            hdim, hdstart, hkcap, hdlen, hdend, hd_ge,
                                            hpre_len, hm_dim, hK, hrunK, hQ_br⟩
                                      · exfalso
                                        have hmp_nat : marksPtr.toNat =
                                            cfg.aig_ptr.toNat + 8 * hdr_ev.aig_len.toNat :=
                                          hmptr_toNat
                                        rcases hoom with h1 | h2 <;> omega
                                      · refine hcoi_dim hcoi hdim fun m4 hF4 => ?_
                                        c0_hsplit
                                        · cases hc
                                        · clear hc
                                          have hm_dim_f :
                                              (bytes progPtr progBytes ⋆
                                              bvHdrMem workPtr hdr_dim ⋆
                                              region (workPtr + 128#64)
                                                (workInit.length - 128) ⋆
                                              Eq m_rest) m4 := by
                                            fperm (eq_frame_extract hm_dim hF4)
                                          obtain ⟨bs, hbs_len, hm_bs⟩ :=
                                            bvHdr_region_to_workBytes h128 (by omega) hm_dim_f
                                          have hm_st : (bytes workPtr bs ⋆
                                              (bytes progPtr progBytes ⋆ Eq m_rest)) m4 := by
                                            fperm hm_bs
                                          obtain ⟨hst, hm_fin⟩ := store_bytes_u64_head
                                            (v := 0#64) (by omega) (by omega) hm_st
                                          refine FC.Head.head_wp_store
                                            (P := bytes workPtr
                                              (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
                                                bs.drop 8))
                                            (R := bytes progPtr progBytes ⋆ Eq m_rest)
                                            rfl rfl ⟨hst, hm_fin⟩ fun m_end hm_end => ?_
                                          exact hQ_br
                                            (Int.toBytes 8 (0#64 : BitVec 64).toInt ++ bs.drop 8)
                                            m_end
                                            (by rw [List.length_append, Int.toBytes_length,
                                                  List.length_drop, hbs_len]; omega)
                                            (by rw [List.take_left' (Int.toBytes_length 8 _)]; rfl)
                                            (by fperm hm_end)
                                      · refine hcoi_dim hcoi hdim fun m4 hF4 => ?_
                                        c0_hsplit
                                        · clear hc
                                          have hm_dim_f : (bvHdrMem workPtr hdr_dim ⋆
                                              (bytes progPtr progBytes ⋆
                                               bytes (workPtr + 128#64) preData ⋆
                                               bytes dstart dbs ⋆ Eq m_rest)) m4 := by
                                            fperm (eq_frame_extract hm_dim hF4)
                                          have hm_dim_sub_hdr : (bvHdrMem workPtr hdr_dim ⋆
                                              (bytes progPtr progBytes ⋆
                                               bytes (workPtr + 128#64) preData ⋆
                                               bytes dstart dbs)) m_dim_sub := by fperm hm_dim
                                          obtain ⟨hok_sub_w, _⟩ :=
                                            store_hdr_work_base 0#64 hm_dim_sub_hdr
                                          have hl_ds := load_hdr_dimacs_start hm_dim_f
                                          have hl_dl := load_hdr_dimacs_len hm_dim_f
                                          clear hm_dim_f
                                          sym =>
                                            fsteps_nogrp
                                            ftactic => refine head_wp_load rfl hl_ds ?_
                                            fsteps_nogrp
                                            ftactic => refine head_wp_load rfl hl_dl ?_
                                            fsteps_nogrp
                                            ftactic =>
                                              refine FC.Head.head_wp_store
                                                  (P := Eq (storeMem m_dim_sub i64 workPtr 0#64))
                                                  (R := Eq m_rest) rfl rfl
                                                ⟨storeOk_frame hF4 hok_sub_w,
                                                  storeMem_frame hF4 hok_sub_w 0#64⟩
                                                fun m_k hF_k => ?_
                                              have hlen64 : hdr_dim.dimacs_len.setWidth 64 =
                                                  BitVec.ofNat 64 dbs.length := by
                                                apply BitVec.eq_of_toNat_eq
                                                have hdl := hdr_dim.dimacs_len.isLt
                                                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                                                omega
                                              rw [hdstart.symm, hlen64, hkcap.symm]
                                              have hsigK : ("kissat_solve_bytes",
                                                  [i64, i64, i64, i64, i64], [i64]) ∈ M.sigs :=
                                                List.mem_append_left _ hK
                                              have hrun_mod := hrunK _ hF_k
                                              dsimp only [interpModule] at hrun_mod
                                              cases hlk : lookupFn M "kissat_solve_bytes"
                                                  [i64, i64, i64, i64, i64] [i64] with
                                              | none => rw [hlk] at hrun_mod; cases hrun_mod
                                              | some fnBody =>
                                                rw [hlk] at hrun_mod
                                                refine ⟨fun r m' => r = (rK, ()) ∧ m' = m_fin,
                                                  fun _ _ _ _ => False,
                                                  ⟨hsigK, Or.inr
                                                    ⟨fnBody, fuelK, .ok (rK, ()) m_fin, hlk,
                                                      hrun_mod, (by intro h; cases h),
                                                      ⟨rfl, rfl⟩⟩⟩,
                                                  fun r m_end ⟨hr_k, hm_k_eq⟩ => ?_,
                                                  fun _ _ _ _ hx => hx⟩
                                                subst hr_k; subst hm_k_eq
                                                exact hQ_br
                                        · cases hc
