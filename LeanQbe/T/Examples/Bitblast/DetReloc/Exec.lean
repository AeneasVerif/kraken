/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.FlatInterpDet
public import LeanQbe.T.Examples.Bitblast.DetReloc.BoundaryReloc
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Det.BoundaryKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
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
open LeanQbe.T LeanQbe.T.Det.BoundaryKit FC.Head LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Aig LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Driver LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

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

/-! ### Private Micro-Helpers: Arithmetic, BitVec, Separation, & Framing -/

private theorem nat_lt_of_add_lt {a b c : Nat} (h : a + b < c) : b < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_left b a) h

private theorem bv64_ult_of_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  simpa only [BitVec.ult, decide_eq_true_eq] using h

private theorem bv64_le_of_ult_false {a b : BitVec 64} (h : a.ult b = false) :
    b.toNat ≤ a.toNat :=
  Nat.le_of_not_lt (by simpa only [BitVec.ult, decide_eq_false_iff_not] using h)

private theorem bv64_sub_max_ult_false {w : BitVec 64} {n : Nat} (hfit : w.toNat + n < 2 ^ 64) :
    (18446744073709551615#64 - w).ult (BitVec.ofNat 64 n) = false := by
  cases h : (18446744073709551615#64 - w).ult (BitVec.ofNat 64 n)
  · rfl
  · exfalso
    have hn : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nat_lt_of_add_lt hfit)]
    exact bv64_sub_max_contra w (BitVec.ofNat 64 n) h (hn.symm ▸ hfit)

private theorem bv64_ofNat_ult_128_false {n : Nat} (h128 : 128 ≤ n) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).ult (0#64 + 128#64) = false := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    show (0#64 + 128#64 : BitVec 64).toNat = 128 from rfl]
  exact Nat.not_lt.mpr h128

private theorem bv64_zext32_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv64_sub_ult_zext_of_true {we mp : BitVec 64} {al : BitVec 32}
    (hle : mp.toNat ≤ we.toNat) (h : (we - mp).ult (al.setWidth 64) = true) :
    we.toNat - mp.toNat < al.toNat := by
  have h1 := bv64_ult_of_true h
  rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), bv64_zext32_toNat] at h1

private theorem bv64_zext_le_sub_of_ult_false {we mp : BitVec 64} {al : BitVec 32}
    (hle : mp.toNat ≤ we.toNat) (h : (we - mp).ult (al.setWidth 64) = false) :
    al.toNat ≤ we.toNat - mp.toNat := by
  have h1 := bv64_le_of_ult_false h
  rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), bv64_zext32_toNat] at h1

private theorem nat_oom_contra {a b c : Nat} (hbd : a + b ≤ c)
    (hoom : c < a ∨ c - a < b) : False := by
  rcases hoom with h1 | h2
  · exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right a b) hbd) h1
  · exact Nat.not_lt.mpr (Nat.le_sub_of_add_le' hbd) h2

private theorem sep_mid_pull (P B R : Mem 64 → Prop) : (P ⋆ B ⋆ R) = (B ⋆ (P ⋆ R)) := by
  rw [sep_comm P B, sep_assoc]

private theorem sep_rot4_3 (P H Reg R : Mem 64 → Prop) :
    (P ⋆ H ⋆ Reg ⋆ R) = (Reg ⋆ (P ⋆ H ⋆ R)) := by
  rw [sep_comm (P ⋆ H) Reg, sep_assoc]

private theorem sep_reg_hdr_pull (D P H R : Mem 64 → Prop) :
    (D ⋆ (P ⋆ H ⋆ R)) = (H ⋆ D ⋆ (P ⋆ R)) := by
  simp only [sep_assoc]; rw [sep_comm_l P H, sep_comm_l D H]

private theorem sep_l3_r2 (A B C D : Mem 64 → Prop) :
    ((A ⋆ B ⋆ C) ⋆ D) = (B ⋆ (A ⋆ C ⋆ D)) := by
  simp only [sep_assoc]; rw [sep_comm_l A B]

private theorem sep_l4_r2 (A B C D E : Mem 64 → Prop) :
    ((A ⋆ B ⋆ C ⋆ D) ⋆ E) = (B ⋆ (A ⋆ C ⋆ D ⋆ E)) := by
  simp only [sep_assoc]; rw [sep_comm_l A B]

private theorem array32_pad_region_merge {a : BitVec 64} {xs : List (BitVec 32)} {n k : Nat}
    (hlen : xs.length = n) (hle : 4 * n ≤ k) (hfit : k ≤ 2 ^ 64) :
    ∀ f, (array (t := i32) a xs ⋆ region (a + BitVec.ofNat 64 (4 * n)) (k - 4 * n)) f →
      region a k f := fun _ hf => by
  have h4 : i32.bytes * xs.length = 4 * n := by rw [hlen]; rfl
  have ha := sep_mono (P' := region a (4 * n))
    (fun _ h => h4 ▸ array_to_region (h4.symm ▸ Nat.le_trans hle hfit) h) hf
  rwa [region_merge_eq (n := k) (Nat.add_sub_of_le hle) hfit] at ha

private theorem bvHdr_data_to_workBytes {workPtr : BitVec 64} {avail : Nat}
    {P R : Mem 64 → Prop} {hdr : BVHdrState} {dataBs : List UInt8} {m : Mem 64}
    (h128 : 128 ≤ avail) (hfit : avail ≤ 2 ^ 64) (hlen : dataBs.length = avail - 128)
    (hm : (bvHdrMem workPtr hdr ⋆ (bytes (workPtr + 128#64) dataBs ⋆ (P ⋆ R))) m) :
    ∃ bs : List UInt8, bs.length = avail ∧ bs.take 8 = Int.toBytes 8 hdr.work_base.toInt ∧
      (P ⋆ bytes workPtr bs ⋆ R) m := by
  have hm_hb : (bytes workPtr (bvHdrBytes hdr) ⋆
      bytes (workPtr + BitVec.ofNat 64 (bvHdrBytes hdr).length) dataBs ⋆ (P ⋆ R)) m := by
    rw [bvHdrBytes_length, show BitVec.ofNat 64 128 = 128#64 from rfl]
    have h' := sep_mono (fun _ h => (bvHdrMem_iff_bytes workPtr hdr _).mp h) hm
    rwa [← sep_assoc] at h'
  have hlen_sum : (bvHdrBytes hdr).length + dataBs.length = avail := by
    rw [bvHdrBytes_length, hlen, Nat.add_sub_of_le h128]
  have hjoined := bytes_append_join (a := workPtr) (xs := bvHdrBytes hdr) (ys := dataBs)
    (hlen_sum.symm ▸ hfit) hm_hb
  refine ⟨bvHdrBytes hdr ++ dataBs, by rw [List.length_append]; exact hlen_sum, ?_,
    by rwa [← sep_mid_pull] at hjoined⟩
  rw [List.take_append_of_le_length ((bvHdrBytes_length hdr).symm ▸ (by decide)), bvHdrBytes_take8]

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
    exact (mem_At_iff xs a _).mpr ⟨i, hxl ▸ hi, rfl⟩
  · right; obtain ⟨i, hi, rfl⟩ := (mem_At_iff ys' b k).mp hyb
    exact (mem_At_iff ys b _).mpr ⟨i, hyl ▸ hi, rfl⟩

public theorem aigWordsMatch_take_local {g : Aig} {aigWords : List (BitVec 64)} {aigLen : Nat}
    (hw : AigWordsMatch g aigWords) (hlen : aigLen = g.A + 1 + g.nodes.size)
    (hcap : aigLen ≤ aigWords.length) : AigWordsMatch g (aigWords.take aigLen) :=
  { bound := by rw [List.length_take_of_le hcap, hlen]; exact Nat.le_refl _
    gate_eq := fun i hi => by rw [List.getElem_take]; exact hw.gate_eq i hi }

private theorem bvBlastMemAt_to_workBytes {workPtr : BitVec 64} {P R : Mem 64 → Prop}
    {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)} {m : Mem 64}
    (hc_wb : cfg.work_base = workPtr) (h128 : 128 ≤ cfg.avail) (hfit : cfg.avail ≤ 2 ^ 64)
    (hok : BVWorkspaceOkGen false cfg hdr ab so aw ht lp)
    (hm : (P ⋆ bvBlastMemAt workPtr cfg hdr ab so aw ht lp ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = cfg.avail ∧ bs.take 8 = Int.toBytes 8 hdr.work_base.toInt ∧
      (P ⋆ bytes workPtr bs ⋆ R) m := by
  obtain ⟨m_b, m_pr, hu, hd, hb, hpr⟩ := sep_iff.mp (sep_mid_pull P _ R ▸ hm)
  obtain ⟨dataBs, hlen, hd_m⟩ := bvBlastMemAt_to_region_bytes hok hb
  rw [hc_wb] at hd_m
  have h_full : (bvHdrMem workPtr hdr ⋆ bytes (workPtr + 128#64) dataBs ⋆ (P ⋆ R)) m :=
    sep_iff.mpr ⟨m_b, m_pr, hu, hd, hd_m, hpr⟩
  exact bvHdr_data_to_workBytes h128 hfit hlen (by rwa [sep_assoc] at h_full)

private theorem bvHdr_region_to_workBytes {workPtr : BitVec 64} {avail : Nat}
    {P R : Mem 64 → Prop} {hdr : BVHdrState} {m : Mem 64}
    (h128 : 128 ≤ avail) (hfit : avail ≤ 2 ^ 64)
    (hm : (P ⋆ bvHdrMem workPtr hdr ⋆ region (workPtr + 128#64) (avail - 128) ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = avail ∧ (P ⋆ bytes workPtr bs ⋆ R) m := by
  obtain ⟨dataBs, hlen, hm_d⟩ := region_sep_elim (sep_rot4_3 P _ _ R ▸ hm)
  change (bytes (workPtr + 128#64) dataBs ⋆ (P ⋆ bvHdrMem workPtr hdr ⋆ R)) m at hm_d
  rw [sep_reg_hdr_pull, sep_assoc] at hm_d
  obtain ⟨bs, hbs_len, _, hm_bs⟩ := bvHdr_data_to_workBytes h128 hfit hlen hm_d
  exact ⟨bs, hbs_len, hm_bs⟩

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
  have hS_eq : cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap + 4 * cfg.ht_slots +
      cfg.lits_bytes = ρ₁.size 2 := by
    have h := hok.total_eq; rw [_hc_av] at h; simp only [Nat.add_assoc] at h ⊢
    exact Nat.add_left_cancel h
  have hsz2_64 : ρ₁.size 2 ≤ 2 ^ 64 := Nat.le_of_lt (nat_lt_of_add_lt hfit2)
  have hP3 : cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap ≤ ρ₁.size 2 :=
    hS_eq ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hP2 : cfg.atom_bytes + cfg.slice_bytes ≤ ρ₁.size 2 := Nat.le_trans (Nat.le_add_right _ _) hP3
  have h45 : 4 * cfg.ht_slots + cfg.lits_bytes ≤ ρ₁.size 2 := by
    have h' : (cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap) +
        (4 * cfg.ht_slots + cfg.lits_bytes) = ρ₁.size 2 := by
      rw [← hS_eq]; simp only [Nat.add_assoc]
    exact h' ▸ Nat.le_add_left _ _
  have htake : (aw.take aigLen).length = aigLen :=
    List.length_take_of_le (hok.aig_len_eq.symm ▸ hlen)
  have hdrop : (aw.drop aigLen).length = cfg.aig_cap - aigLen := by
    rw [List.length_drop, hok.aig_len_eq]
  let marksPtr := cfg.aig_ptr + BitVec.ofNat 64 (8 * aigLen)
  have haig_p2 : cfg.aig_ptr = ρ₁.base 2 + BitVec.ofNat 64 (cfg.atom_bytes + cfg.slice_bytes) := by
    rw [hok.aig_ptr_eq, hc_wb, ← hwb2,
      show (ρ₁.base 1 + 128#64 : BitVec 64) = ρ₁.base 1 + BitVec.ofNat 64 128 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have haig_toNat : cfg.aig_ptr.toNat = (ρ₁.base 2).toNat + (cfg.atom_bytes + cfg.slice_bytes) := by
    rw [haig_p2, bv64_add_ofNat_toNat_local (Nat.lt_of_le_of_lt (Nat.add_le_add_left hP2 _) hfit2)]
  have hmptr_toNat : marksPtr.toNat = cfg.aig_ptr.toNat + 8 * aigLen := by
    dsimp only [marksPtr]
    have h8le : cfg.atom_bytes + cfg.slice_bytes + 8 * aigLen ≤ ρ₁.size 2 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hlen) _) hP3
    rw [bv64_add_ofNat_toNat_local (by
      rw [haig_toNat, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left h8le _) hfit2)]
  have hht_eq : cfg.ht_ptr = marksPtr + BitVec.ofNat 64 (8 * (cfg.aig_cap - aigLen)) := by
    dsimp only [marksPtr]
    rw [hok.ht_ptr_eq, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, Nat.add_sub_of_le hlen]
  have htail_sum : (cfg.atom_bytes + cfg.slice_bytes + 8 * aigLen) +
      (8 * (cfg.aig_cap - aigLen) + 4 * cfg.ht_slots + cfg.lits_bytes) = ρ₁.size 2 := by
    rw [← hS_eq]
    have h8 : 8 * aigLen + 8 * (cfg.aig_cap - aigLen) = 8 * cfg.aig_cap := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hlen]
    calc (cfg.atom_bytes + cfg.slice_bytes + 8 * aigLen) +
          (8 * (cfg.aig_cap - aigLen) + 4 * cfg.ht_slots + cfg.lits_bytes)
        = cfg.atom_bytes + cfg.slice_bytes + (8 * aigLen + 8 * (cfg.aig_cap - aigLen)) +
            4 * cfg.ht_slots + cfg.lits_bytes := by simp only [Nat.add_assoc]
      _ = _ := by rw [h8]
  have hsz_eq : (ρ₁.base 2).toNat + ρ₁.size 2 - marksPtr.toNat =
      8 * (cfg.aig_cap - aigLen) + 4 * cfg.ht_slots + cfg.lits_bytes := by
    rw [hmptr_toNat, haig_toNat, ← htail_sum, ← Nat.add_assoc (ρ₁.base 2).toNat,
      Nat.add_assoc (ρ₁.base 2).toNat, Nat.add_assoc (ρ₁.base 2).toNat, Nat.add_sub_add_left,
      Nat.add_sub_cancel_left]
  have hright_64 : 8 * (cfg.aig_cap - aigLen) + 4 * cfg.ht_slots + cfg.lits_bytes ≤ 2 ^ 64 :=
    Nat.le_trans (htail_sum ▸ Nat.le_add_left _ _) hsz2_64
  have hleft_reg : ∀ f, ((array (t := i32) (cfg.work_base + 128) ab ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        (cfg.atom_bytes - 4 * cfg.n_vars)) ⋆
      (array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
        (cfg.slice_bytes - 4 * cfg.n_nodes))) f →
      region (ρ₁.base 2) (cfg.aig_ptr.toNat - (ρ₁.base 2).toNat) f := fun f hf => by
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
    have hsep := sep_mono2
      (array32_pad_region_merge (a := ρ₁.base 2) hok.ab_len hok.atom_align
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hP2) hsz2_64))
      (array32_pad_region_merge (a := ρ₁.base 2 + BitVec.ofNat 64 cfg.atom_bytes)
        hok.so_len hok.slice_align
        (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hP2) hsz2_64)) _ hf
    rw [region_merge_eq (n := cfg.atom_bytes + cfg.slice_bytes) rfl (Nat.le_trans hP2 hsz2_64)]
      at hsep
    rwa [haig_toNat, Nat.add_sub_cancel_left]
  have hright_reg : ∀ f, (array64 marksPtr (aw.drop aigLen) ⋆ (array (t := i32) cfg.ht_ptr ht ⋆
      (array (t := i32) cfg.lits_ptr lp ⋆
       region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
         (cfg.lits_bytes - 4 * cfg.lits_cap)))) f →
      region marksPtr ((ρ₁.base 2).toNat + ρ₁.size 2 - marksPtr.toNat) f := fun _ hf => by
    have r1 := array32_pad_region_merge (a := cfg.lits_ptr) hok.lits_len hok.lits_fit
      (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) h45) hsz2_64)
    have r2 : ∀ g, (array (t := i32) cfg.ht_ptr ht ⋆ region cfg.lits_ptr cfg.lits_bytes) g →
        region cfg.ht_ptr (4 * cfg.ht_slots + cfg.lits_bytes) g := fun _ hg => by
      have h4 : i32.bytes * ht.length = 4 * cfg.ht_slots := by rw [hok.ht_len]; rfl
      have ha := sep_mono (P' := region cfg.ht_ptr (4 * cfg.ht_slots))
        (fun _ h => h4 ▸ array_to_region
          (h4.symm ▸ Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h45) hsz2_64) h) hg
      rwa [hok.lits_ptr_eq, region_merge_eq rfl (Nat.le_trans h45 hsz2_64)] at ha
    have r3 : ∀ g, (array64 marksPtr (aw.drop aigLen) ⋆
        region cfg.ht_ptr (4 * cfg.ht_slots + cfg.lits_bytes)) g →
        region marksPtr (8 * (cfg.aig_cap - aigLen) + 4 * cfg.ht_slots + cfg.lits_bytes) g :=
      fun _ hg => by
        have ha := sep_mono (P' := region marksPtr (8 * (cfg.aig_cap - aigLen)))
          (fun _ h => hdrop ▸ array64_to_region
            (hdrop.symm ▸ Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) hright_64)) h) hg
        rwa [hht_eq, region_merge_eq (Nat.add_assoc _ _ _).symm hright_64] at ha
    rw [hsz_eq]
    exact r3 _ (sep_mono_r r2 (sep_mono_r (fun _ h => sep_mono_r r1 h) hf))
  have hm_m : (((bvHdrMem (ρ₁.base 1) hdr ⋆
      region (ρ₁.base 2) (cfg.aig_ptr.toNat - (ρ₁.base 2).toNat)) ⋆
      array64 cfg.aig_ptr (aw.take aigLen)) ⋆
      region marksPtr ((ρ₁.base 2).toNat + ρ₁.size 2 - marksPtr.toNat)) m := by
    unfold bvBlastMemAt at hm
    rw [← List.take_append_drop aigLen aw, array64_append, htake] at hm
    have hm_sp : (((bvHdrMem (ρ₁.base 1) hdr ⋆
        ((array (t := i32) (cfg.work_base + 128) ab ⋆
          region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
            (cfg.atom_bytes - 4 * cfg.n_vars)) ⋆
         (array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
          region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
            (cfg.slice_bytes - 4 * cfg.n_nodes)))) ⋆
        array64 cfg.aig_ptr (aw.take aigLen)) ⋆
        (array64 marksPtr (aw.drop aigLen) ⋆ (array (t := i32) cfg.ht_ptr ht ⋆
         (array (t := i32) cfg.lits_ptr lp ⋆
          region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
            (cfg.lits_bytes - 4 * cfg.lits_cap))))) m := by simp only [sep_assoc] at hm ⊢; exact hm
    exact sep_mono2 (fun _ => sep_mono (fun _ => sep_mono_r hleft_reg)) hright_reg _ hm_sp
  have haig_fit : aigLen ≤ (ρ₁.base 2).toNat + ρ₁.size 2 - marksPtr.toNat := by
    have h1 : cfg.atom_bytes + cfg.slice_bytes + 8 * aigLen + aigLen ≤ ρ₁.size 2 := by
      rw [_hc_av] at hm_fit; simp only [Nat.add_assoc] at hm_fit ⊢
      exact Nat.le_of_add_le_add_left hm_fit
    exact Nat.le_sub_of_add_le' (by
      rw [hmptr_toNat, haig_toNat, Nat.add_assoc (ρ₁.base 2).toNat,
        Nat.add_assoc (ρ₁.base 2).toNat]
      exact Nat.add_le_add_left h1 _)
  have hright_sp : (region marksPtr ((ρ₁.base 2).toNat + ρ₁.size 2 - marksPtr.toNat)) =
      (region marksPtr aigLen ⋆ region (marksPtr + BitVec.ofNat 64 aigLen)
        ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr.toNat + aigLen))) := by
    have hsum : aigLen + ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr.toNat + aigLen)) =
        (ρ₁.base 2).toNat + ρ₁.size 2 - marksPtr.toNat := by
      rw [Nat.sub_add_eq, Nat.add_sub_of_le haig_fit]
    rw [← hsum]; exact region_split (hsum.symm ▸ hsz_eq.symm ▸ hright_64)
  rw [hright_sp, sep_comm_l] at hm_m
  obtain ⟨marks0, hlen0, hm_b⟩ := region_sep_elim hm_m
  refine ⟨marks0, hlen0, ?_⟩
  unfold bvCoiMemDataAt
  change (bytes marksPtr marks0 ⋆ _) m at hm_b
  rw [hlen0]
  rw [sep_comm_l, ← sep_assoc] at hm_b
  exact hm_b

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
  have h128_aig : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap ≤ cfg.avail :=
    hok.total_eq ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have h128_sl : 128 + cfg.atom_bytes + cfg.slice_bytes ≤ cfg.avail :=
    Nat.le_trans (Nat.le_add_right _ _) h128_aig
  have haig_toNat : cfg.aig_ptr.toNat =
      cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes := by
    rw [hok.aig_ptr_eq,
      bv64_add_ofNat_toNat_local (Nat.lt_of_le_of_lt (Nat.add_le_add_left h128_sl _) hfit_wb),
      ← Nat.add_assoc, ← Nat.add_assoc]
  have hmptr_64 : cfg.aig_ptr.toNat + 8 * hdr.aig_len.toNat < 2 ^ 64 := by
    have h1 : cfg.aig_ptr.toNat + 8 * hdr.aig_len.toNat ≤ cfg.work_base.toNat + cfg.avail := by
      rw [haig_toNat, Nat.add_assoc cfg.work_base.toNat, Nat.add_assoc cfg.work_base.toNat,
        Nat.add_assoc cfg.work_base.toNat]
      refine Nat.add_le_add_left (Nat.le_trans ?_ h128_aig) _
      simpa only [Nat.add_assoc] using Nat.add_le_add_left (Nat.mul_le_mul_left 8 haig_le_cap)
        (128 + cfg.atom_bytes + cfg.slice_bytes)
    exact Nat.lt_of_le_of_lt h1 hfit_wb
  have hsh : (hdr.aig_len.setWidth 64 <<< OfNat.ofNat 3).toNat = 8 * hdr.aig_len.toNat := by
    have h8lt : hdr.aig_len.toNat * 2 ^ 3 < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hdr.aig_len.isLt (by decide)) (by decide)
    rw [BitVec.toNat_shiftLeft, bv64_zext32_toNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h8lt,
      Nat.mul_comm]
  have hmptr_bv : hdr.aig_ptr + (hdr.aig_len.setWidth 64 <<< OfNat.ofNat 3) =
      cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr.aig_len.toNat) := by
    rw [hok.hdr_aig]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hsh, Nat.mod_eq_of_lt hmptr_64, bv64_add_ofNat_toNat_local hmptr_64]
  exact ⟨haig_le_cap, haig_bd, haig_toNat, hmptr_64, hmptr_bv,
    bv64_add_ofNat_toNat_local hmptr_64, by rw [hok.hdr_we, bv64_add_ofNat_toNat_local hfit_wb]⟩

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
      ⟨progBytes, emp,
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nat_lt_of_add_lt hp_fit)],
        by rw [sep_emp]; exact hm_vp, fun r hr => ⟨rfl, hr⟩⟩).2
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
  dsimp only [Func.wp, Driver.bv_solve_bytes_body]
  refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_ret rfl ⟨rfl, rfl⟩) fun _ =>
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_ret rfl ⟨rfl, rfl⟩) fun _ =>
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_ret rfl ⟨rfl, rfl⟩) fun _ =>
    head_wp_sub rfl rfl <| head_wp_cmp_ugt rfl rfl <|
      head_wp_jnz rfl (fun _ => head_wp_ret rfl ⟨rfl, rfl⟩) fun _ =>
    head_wp_and rfl rfl <| head_wp_sub rfl rfl <| head_wp_and rfl rfl ?_
  dsimp only [Arg.val, Prod.fst]
  rw [bv64_pad_zero_of_dvd halign]
  refine head_wp_add rfl rfl <| head_wp_cmp_ult rfl rfl <|
    head_wp_jnz rfl (fun _ => head_wp_ret rfl ⟨rfl, rfl⟩) fun hc => False.elim ?_
  dsimp only [Arg.val, Prod.fst] at hc
  have h1 : (BitVec.ofNat 64 workLen).toNat = workLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
  exact Nat.not_lt.mpr (bv64_le_of_ult_false hc) (h1.symm ▸ hlt)

private theorem bv_solve_bytes_exec_early_store {Γ : Env} {progPtr workPtr fuel : BitVec 64}
    {progBytes workInit : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hfuel : fuel ≠ 0#64) (h128 : 128 ≤ workInit.length)
    (hw_fit : workPtr.toNat + workInit.length < 2 ^ 64)
    (hm : (bytes progPtr progBytes ⋆ bytes workPtr workInit ⋆ R) m) :
    wp Γ (rs := [i64])
      (fun r m' => r.1 = 0#64 ∧ ∃ workOut : List UInt8, workOut.length = workInit.length ∧
        (fuel = 0#64 → workOut = workInit) ∧ (fuel ≠ 0#64 → workOut.take 8 = Int.toBytes 8 0) ∧
        (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆ R) m') (fun _ _ _ _ => False)
      (.store (t := i64) (.imm 0) (.var workPtr) (.ret (.imm 0, ()))) m := by
  have h8 : 8 ≤ workInit.length := Nat.le_trans (by decide) h128
  have h64 : workInit.length ≤ 2 ^ 64 := Nat.le_of_lt (nat_lt_of_add_lt hw_fit)
  obtain ⟨hst, hm_st⟩ := store_bytes_u64_head (v := 0#64) h8 h64 (sep_mid_pull _ _ R ▸ hm)
  refine head_wp_store rfl rfl ⟨hst, hm_st⟩ fun m' hm' => head_wp_ret rfl ?_
  refine ⟨rfl, Int.toBytes 8 (0#64 : BitVec 64).toInt ++ workInit.drop 8, ?_,
    fun h0 => absurd h0 hfuel,
    fun _ => by rw [List.take_left' (Int.toBytes_length 8 _)]; rfl,
    by rwa [← sep_mid_pull] at hm'⟩
  rw [List.length_append, Int.toBytes_length, List.length_drop, Nat.add_sub_of_le h8]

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
  obtain ⟨fuel_run, ⟨r0, ⟨⟩⟩, m', hrun, hr0, workOut, hwo_len, hwo_0, hwo_ne, hwo_m⟩ :=
    bv_solve_bytes_of_wp (M := M)
      (args := ⟨progPtr, BitVec.ofNat 64 progBytes.length, workPtr,
        BitVec.ofNat 64 workInit.length, fuel, ()⟩)
      (Q := fun r m' => r.1 = 0#64 ∧ ∃ workOut : List UInt8, workOut.length = workInit.length ∧
        (fuel = 0#64 → workOut = workInit) ∧ (fuel ≠ 0#64 → workOut.take 8 = Int.toBytes 8 0) ∧
        (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆ R) m') (by
      dsimp only [Func.wp, Driver.bv_solve_bytes_body]
      refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
        (fun hf0 => head_wp_ret rfl ⟨rfl, workInit, rfl, fun _ => rfl,
          fun hf => absurd (eq_of_beq (show (fuel == 0#64) = true from hf0)) hf, hm⟩)
        fun hfne => ?_
      have hfuel : fuel ≠ 0#64 := ne_of_beq_false (show (fuel == 0#64) = false from hfne)
      refine head_wp_cmp_eq rfl rfl <| wp_jnz_false (beq_false_of_ne hp_ne) <|
        head_wp_cmp_eq rfl rfl <| wp_jnz_false (beq_false_of_ne hw_ne) <|
        head_wp_sub rfl rfl <| head_wp_cmp_ugt rfl rfl <|
        wp_jnz_false (bv64_sub_max_ult_false hw_fit) <|
        head_wp_and rfl rfl <| head_wp_sub rfl rfl <| head_wp_and rfl rfl ?_
      dsimp only [Arg.val, Prod.fst]
      rw [bv64_pad_zero_of_dvd halign]
      refine head_wp_add rfl rfl <| head_wp_cmp_ult rfl rfl <|
        wp_jnz_false (bv64_ofNat_ult_128_false h128 (nat_lt_of_add_lt hw_fit)) <|
        head_wp_add rfl rfl <| head_wp_sub rfl rfl ?_
      dsimp only [Arg.val, Prod.fst]
      rw [BitVec.add_zero, BitVec.sub_zero]
      refine bv_solve_bytes_validate_call_wp hnd hCore hp_fit (by rwa [sep_assoc] at hm) ?_
      intro b_val hvb_iff
      obtain ⟨m_sub2, m_rest2, hF2, hm_sub2, _⟩ := sep_split_sub hm
      refine head_wp_jnz rfl (fun hb_t => ?_)
        (fun _ => bv_solve_bytes_exec_early_store hfuel h128 hw_fit hm)
      have hbv : ValidBVP1 progBytes := (hvb_iff.mp hb_t).2.2
      have hnf : ¬ bvInitFitsCond progBytes workInit.length := by
        rcases hfail with h0 | hn | ⟨_, hnf⟩
        · exact absurd h0 hfuel
        · exact absurd hbv hn
        · exact hnf
      obtain ⟨vars, cwords, nodes, prog, hp⟩ := validBVP1_parse hbv
      obtain ⟨f_init, ret_i, m_init, hr_i, hiff_i, hnf_i, _⟩ :=
        bv_init_workspace_sub_bytes hp hp_fit hw_fit rfl rfl hm_sub2
      have hri_f : ret_i = false := by cases ret_i; exact rfl; exact absurd (hiff_i.mp rfl) hnf
      subst hri_f
      have hmi_eq : m_init = m_sub2 := hnf_i rfl; subst hmi_eq
      refine ⟨fun r m' => r = (false, ()) ∧ m' = m, fun _ _ _ _ => False,
        env_ofModule_runEnv_frame hnd (hCore _ mem_bbCore_initWorkspace) hF2
          (interpFn_bbCore_to_mod hnd hCore hr_i)
          (fun _ hm' => ⟨rfl, eq_sep_eq_unique hF2 hm'⟩),
        fun r m' ⟨hr_eq, hm_e⟩ => ?_, fun _ _ _ _ hx => hx⟩
      subst hr_eq; subst hm_e
      exact wp_jnz_false rfl (bv_solve_bytes_exec_early_store hfuel h128 hw_fit hm))
  dsimp only at hr0; subst hr0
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

private theorem bv_solve_bytes_store_val_blast_wp {Γ : Env} {Q : Post [i64]}
    {progPtr workPtr v rv : BitVec 64} {progBytes workInit : List UInt8}
    {m_sub m m_rest : Mem 64} {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    (hc_wb : cfg.work_base = workPtr) (hc_av : cfg.avail = workInit.length)
    (h128 : 128 ≤ workInit.length) (hfit : workInit.length ≤ 2 ^ 64)
    (hok : BVWorkspaceOkGen false cfg hdr ab so aw ht lp)
    (hm_sub : (bytes progPtr progBytes ⋆ bvBlastMemAt workPtr cfg hdr ab so aw ht lp) m_sub)
    (hF : (Eq m_sub ⋆ Eq m_rest) m)
    (hQ : ∀ workOut m', workOut.length = workInit.length →
      workOut.take 8 = Int.toBytes 8 v.toInt →
      (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆ Eq m_rest) m' → Q (rv, ()) m') :
    wp Γ Q (fun _ _ _ _ => False)
      (.store (t := i64) (.imm v) (.var workPtr) (.ret (.imm rv, ()))) m := by
  obtain ⟨bs, hbs_len, _, hm_bs⟩ := bvBlastMemAt_to_workBytes hc_wb (hc_av.symm ▸ h128)
    (hc_av.symm ▸ hfit) hok (eq_frame_extract hm_sub hF)
  have h8 : 8 ≤ bs.length := (hbs_len.trans hc_av).symm ▸ Nat.le_trans (by decide) h128
  obtain ⟨hst, hm_fin⟩ := store_bytes_u64_head (v := v) h8 ((hbs_len.trans hc_av).symm ▸ hfit)
    (sep_mid_pull _ _ _ ▸ hm_bs)
  refine head_wp_store rfl rfl ⟨hst, hm_fin⟩ fun m_end hm_end => head_wp_ret rfl ?_
  exact hQ (Int.toBytes 8 v.toInt ++ bs.drop 8) m_end
    (by rw [List.length_append, Int.toBytes_length, List.length_drop, Nat.add_sub_of_le h8,
      hbs_len, hc_av])
    (List.take_left' (Int.toBytes_length 8 _)) (by rwa [← sep_mid_pull] at hm_end)

private theorem env_ofModule_evalProgram_frame {M : Module} (hnd : M.namesNodup)
    (hCore : ∀ fn ∈ bbCoreModule.fns, fn ∈ M.fns)
    {workPtr : BitVec 64} {m_init_sub m1 m_ev_sub : Mem 64} {F : Mem 64 → Prop}
    {f_ev : Nat} {ret_ev : Bool}
    (hF1 : (Eq m_init_sub ⋆ F) m1)
    (heval : interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
      .ok (ret_ev, ()) m_ev_sub) :
    Env.ofModule M ((runEnv M).orRun M) "bv_eval_program" [i64] [.bool] (workPtr, ()) m1
      (fun r m' => r = (ret_ev, ()) ∧ (Eq m_ev_sub ⋆ F) m') (fun _ _ _ _ => False) :=
  env_ofModule_runEnv_frame hnd (hCore _ (bvEvalProgramFn_eq ▸ mem_bbCore_evalProgram)) hF1
    (interpFn_bbCore_to_mod hnd hCore heval) (fun _ hm' => ⟨rfl, hm'⟩)

private theorem load_slice_off_root {h : BitVec 64} {s : BVHdrState}
    {so : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : s.root_node.toNat < so.length)
    (hm : (bvHdrMem h s ⋆ (array (t := i32) s.slice_off_ptr so ⋆ R)) m) :
    loadVal m i32 (s.slice_off_ptr + s.root_node.setWidth 64 * 4#64) =
      some (so.getD s.root_node.toNat 0#32) := by
  have heq : s.root_node.setWidth 64 * 4#64 = BitVec.ofNat 64 (i32.bytes * s.root_node.toNat) := by
    apply BitVec.eq_of_toNat_eq
    change ((s.root_node.setWidth 64).toNat * 4) % 2 ^ 64 = (4 * s.root_node.toNat) % 2 ^ 64
    rw [bv64_zext32_toNat, Nat.mul_comm]
  rw [heq, ← list_getD_eq_getElem so 0#32 hlt]
  exact loadVal_array (t := i32) (by decide) hlt (R := bvHdrMem h s ⋆ R)
    (by rwa [sep_comm_l] at hm)

private theorem bv_blast_mem_hdr_front (P H A1 R1 S1 R2 A2 H2 L2 R3 : Mem 64 → Prop) :
    (P ⋆ (H ⋆ A1 ⋆ R1 ⋆ S1 ⋆ R2 ⋆ A2 ⋆ H2 ⋆ L2 ⋆ R3)) =
    (H ⋆ (P ⋆ A1 ⋆ R1 ⋆ S1 ⋆ R2 ⋆ A2 ⋆ H2 ⋆ L2 ⋆ R3)) := by
  simp only [sep_assoc]; rw [sep_comm_l P H]

private theorem bv_blast_mem_unpack_root {progPtr workPtr : BitVec 64} {progBytes : List UInt8}
    {m2 m_ev_sub m_rest : Mem 64} {cfg : BVWorkspaceCfg} {hdr_ev : BVHdrState}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' : List (BitVec 32)}
    (hc_wb : cfg.work_base = workPtr) (hok : BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp')
    (hm_ev : (bytes progPtr progBytes ⋆
      bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev_sub)
    (hF2 : (Eq m_ev_sub ⋆ Eq m_rest) m2) :
    (bvHdrMem workPtr hdr_ev ⋆ (array (t := i32) hdr_ev.slice_off_ptr so' ⋆
      (bytes progPtr progBytes ⋆ array (t := i32) (workPtr + 128) ab ⋆
       region (workPtr + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
         (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
       region (workPtr + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
         (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
       array64 cfg.aig_ptr aw' ⋆ array (t := i32) cfg.ht_ptr ht' ⋆
       array (t := i32) cfg.lits_ptr lp' ⋆
       region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
         (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆ Eq m_rest))) m2 := by
  have hm_f := eq_frame_extract hm_ev hF2
  unfold bvBlastMemAt at hm_f
  rw [hc_wb] at hm_f; rw [hok.hdr_so, hc_wb]
  simp only [sep_assoc] at hm_f ⊢
  rw [sep_comm_l (bytes progPtr progBytes) (bvHdrMem workPtr hdr_ev),
    sep_comm_l (region (workPtr + BitVec.ofNat 64 (128 + 4 * cfg.n_vars)) _)
      (array (t := i32) (workPtr + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so'),
    sep_comm_l (array (t := i32) (workPtr + 128) ab)
      (array (t := i32) (workPtr + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so'),
    sep_comm_l (bytes progPtr progBytes)
      (array (t := i32) (workPtr + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so')] at hm_f
  exact hm_f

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
  have hw_len64 : workInit.length ≤ 2 ^ 64 := Nat.le_of_lt (nat_lt_of_add_lt hw_fit)
  refine bv_solve_bytes_of_wp ?_
  dsimp only [Func.wp, Driver.bv_solve_bytes_body]
  refine head_wp_cmp_eq rfl rfl <| wp_jnz_false (beq_false_of_ne hfuel) <|
    head_wp_cmp_eq rfl rfl <| wp_jnz_false (beq_false_of_ne hp_ne) <|
    head_wp_cmp_eq rfl rfl <| wp_jnz_false (beq_false_of_ne hw_ne) <|
    head_wp_sub rfl rfl <| head_wp_cmp_ugt rfl rfl <|
    wp_jnz_false (bv64_sub_max_ult_false hw_fit) <|
    head_wp_and rfl rfl <| head_wp_sub rfl rfl <| head_wp_and rfl rfl ?_
  dsimp only [Arg.val, Prod.fst]
  rw [bv64_pad_zero_of_dvd halign]
  refine head_wp_add rfl rfl <| head_wp_cmp_ult rfl rfl <|
    wp_jnz_false (bv64_ofNat_ult_128_false h128 (nat_lt_of_add_lt hw_fit)) <|
    head_wp_add rfl rfl <| head_wp_sub rfl rfl ?_
  dsimp only [Arg.val, Prod.fst]
  rw [BitVec.add_zero, BitVec.sub_zero]
  refine bv_solve_bytes_validate_call_wp hnd hCore hp_fit
    (by have h := eq_frame_extract hm_sub hF; rwa [sep_assoc] at h) ?_
  intro b_val hvb_iff
  have hbv_true : b_val = true := hvb_iff.mpr ⟨hp_ne, hp_fit, hval⟩
  subst hbv_true
  refine wp_jnz_true rfl ?_
  clear hvb_iff
  have hto_root : ∀ {f_init f_ev : Nat} {m_init_sub m_ev_sub : Mem 64}
      {cfg : BVWorkspaceCfg} {hdr_ev : BVHdrState}
      {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {ht' lp' : List (BitVec 32)}
      {k : BitVec 32 → Expr Val Cont [i64]},
      interpFn bbCoreModule f_init (Driver.fns[5])
        ⟨workPtr, workPtr, BitVec.ofNat 64 workInit.length, progPtr, ()⟩ m_sub =
        .ok (true, ()) m_init_sub →
      interpFn bbCoreModule f_ev bvEvalProgramFn ⟨workPtr, ()⟩ m_init_sub =
        .ok (true, ()) m_ev_sub →
      cfg.work_base = workPtr → BVWorkspaceOkGen false cfg hdr_ev ab so' aw' ht' lp' →
      hdr_ev.root_node.toNat < so'.length →
      (bytes progPtr progBytes ⋆
        bvBlastMemAt workPtr cfg hdr_ev ab so' aw' ht' lp') m_ev_sub →
      (∀ m2, (Eq m_ev_sub ⋆ Eq m_rest) m2 →
        loadVal m2 i64 (workPtr + 24#64) = some hdr_ev.aig_ptr →
        loadVal m2 i32 (workPtr + 100#64) = some hdr_ev.aig_len →
        wp (Env.ofModule M ((runEnv M).orRun M)) Q (fun _ _ _ _ => False)
          (k (so'.getD hdr_ev.root_node.toNat 0#32)) m2) →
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
    refine ⟨fun r m' => r = (true, ()) ∧ (Eq m_init_sub ⋆ Eq m_rest) m', fun _ _ _ _ => False,
      env_ofModule_runEnv_frame hnd (hCore _ mem_bbCore_initWorkspace) hF
        (interpFn_bbCore_to_mod hnd hCore hinit) (fun _ hm' => ⟨rfl, hm'⟩),
      fun r m1 h1 => ?_, fun _ _ _ _ hx => hx⟩
    rcases h1 with ⟨hr_i, hF1⟩; subst hr_i
    refine wp_jnz_true rfl ⟨_, _, env_ofModule_evalProgram_frame hnd hCore hF1 heval,
      fun r m2 h2 => ?_, fun _ _ _ _ hx => hx⟩
    rcases h2 with ⟨hr_e, hF2⟩; subst hr_e
    refine wp_jnz_true rfl ?_
    have hm2_load := bv_blast_mem_unpack_root hc_wb hok_ev hm_ev hF2
    exact head_wp_add rfl rfl <| head_wp_load rfl (load_hdr_slice_off_ptr hm2_load) <|
      head_wp_add rfl rfl <| head_wp_load rfl (load_hdr_root_node hm2_load) <|
      head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_load rfl (load_slice_off_root hso_lt hm2_load)
        (hk m2 hF2 (load_hdr_aig_ptr hm2_load) (load_hdr_aig_len hm2_load))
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
  · refine ⟨fun r m' => r = (true, ()) ∧ (Eq m_init_sub ⋆ Eq m_rest) m', fun _ _ _ _ => False,
      env_ofModule_runEnv_frame hnd (hCore _ mem_bbCore_initWorkspace) hF
        (interpFn_bbCore_to_mod hnd hCore hinit) (fun _ hm' => ⟨rfl, hm'⟩),
      fun r m1 h1 => ?_, fun _ _ _ _ hx => hx⟩
    rcases h1 with ⟨hr_i, hF1⟩; subst hr_i
    refine wp_jnz_true rfl ⟨_, _, env_ofModule_evalProgram_frame hnd hCore hF1 heval,
      fun r m2 h2 => ?_, fun _ _ _ _ hx => hx⟩
    rcases h2 with ⟨hr_e, hF2⟩; subst hr_e
    exact wp_jnz_false rfl <| bv_solve_bytes_store_val_blast_wp (v := 0#64) (rv := 0#64)
      hc_wb hc_av h128 hw_len64 hok_ev hm_ev hF2 hQ_br
  · refine hto_root hinit heval hc_wb hok_ev hso_lt hm_ev fun m2 hF2 _ _ => ?_
    refine head_wp_cmp_eq rfl rfl <| wp_jnz_true (by rw [hroot0]; rfl) <| head_wp_ret rfl ?_
    obtain ⟨bs, hlen, _, hm_bs⟩ := bvBlastMemAt_to_workBytes hc_wb (hc_av.symm ▸ h128)
      (hc_av.symm ▸ hw_len64) hok_ev (eq_frame_extract hm_ev hF2)
    exact hQ_br bs m2 (hlen.trans hc_av) hm_bs
  · refine hto_root hinit heval hc_wb hok_ev hso_lt hm_ev fun m2 hF2 _ _ => ?_
    refine head_wp_cmp_eq rfl rfl <| wp_jnz_false (by rw [hroot1]; decide) <|
      head_wp_cmp_eq rfl rfl <| wp_jnz_true (by rw [hroot1]; rfl) <|
      bv_solve_bytes_store_val_blast_wp (v := bvTrivialSatMagic) (rv := 10#64)
        hc_wb hc_av h128 hw_len64 hok_ev hm_ev hF2 hQ_br
  · refine hto_root hinit heval hc_wb hok_ev hso_lt hm_ev fun m2 hF2 hl_ap hl_al => ?_
    refine head_wp_cmp_eq rfl rfl <| wp_jnz_false (beq_false_of_ne hne0) <|
      head_wp_cmp_eq rfl rfl <| wp_jnz_false (beq_false_of_ne hne1) ?_
    obtain ⟨_, _, _, _, hmptr_bv, hmptr_toNat, _⟩ :=
      bv_marksPtr_bounds hok_ev haig haig_len_eq (hc_wb ▸ hc_av ▸ hw_fit)
    let marksPtr := cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr_ev.aig_len.toNat)
    let hdr_mp : BVHdrState := { hdr_ev with marks_ptr := marksPtr }
    unfold bvBlastMemAt at hm_ev
    rw [bv_blast_mem_hdr_front] at hm_ev
    obtain ⟨hok_mp_sub, hm_mp_sub⟩ := store_hdr_marks_ptr marksPtr hm_ev
    refine head_wp_add rfl rfl <| head_wp_load rfl hl_ap <|
      head_wp_add rfl rfl <| head_wp_load rfl hl_al <|
      head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_shl_imm (c := 3) rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
    dsimp only [Arg.val, Prod.fst]
    rw [hmptr_bv]
    refine head_wp_store
      (P := Eq (storeMem m_ev_sub i64 (workPtr + 64#64) marksPtr)) (R := Eq m_rest) rfl rfl
      ⟨storeOk_frame hF2 hok_mp_sub, storeMem_frame hF2 hok_mp_sub marksPtr⟩
      fun m_mp hF_mp => ?_
    have hm_mp_blast : (bytes progPtr progBytes ⋆
        bvBlastMemAt workPtr cfg hdr_mp ab so' aw' ht' lp')
        (storeMem m_ev_sub i64 (workPtr + 64#64) marksPtr) := by
      unfold bvBlastMemAt; rwa [← bv_blast_mem_hdr_front] at hm_mp_sub
    have hok_mp : BVWorkspaceOkGen false cfg hdr_mp ab so' aw' ht' lp' := { hok_ev with }
    refine wp_join_group (ts := []) (fun _ ml =>
        (hdr_ev.work_end.toNat < marksPtr.toNat ∨
          hdr_ev.work_end.toNat - marksPtr.toNat < hdr_ev.aig_len.toNat) ∧
        (Eq (storeMem m_ev_sub i64 (workPtr + 64#64) marksPtr) ⋆ Eq m_rest) ml) ?_ ?_
    · intro _ _ ml ⟨hoom_m, hF_ml⟩
      rw [Blocks.get_here]
      rcases cbr with ⟨_, hQ_oom⟩ | ⟨_, _, _, _, _, hbd, _⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbd, _⟩
      · exact bv_solve_bytes_store_val_blast_wp (v := 0#64) (rv := 0#64)
          hc_wb hc_av h128 hw_len64 hok_mp hm_mp_blast hF_ml hQ_oom
      · exact False.elim (nat_oom_contra (hmptr_toNat.symm ▸ hbd) hoom_m)
      · exact False.elim (nat_oom_contra (hmptr_toNat.symm ▸ hbd) hoom_m)
    · intro Js hJs
      have hm_hdr_mp := eq_frame_extract hm_mp_sub hF_mp
      rw [sep_assoc] at hm_hdr_mp
      have hl_mp := load_hdr_marks_ptr hm_hdr_mp
      have hl_we := load_hdr_work_end hm_hdr_mp
      have hl_al2 := load_hdr_aig_len hm_hdr_mp
      clear hm_hdr_mp
      refine head_wp_add rfl rfl <| head_wp_load rfl hl_mp <|
        head_wp_add rfl rfl <| head_wp_load rfl hl_we <|
        head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
          (fun hc => head_wp_jump rfl rfl (hJs _ _ ⟨Or.inl (bv64_ult_of_true hc), hF_mp⟩))
          fun hc => ?_
      have hle1 : marksPtr.toNat ≤ hdr_ev.work_end.toNat := bv64_le_of_ult_false hc
      clear hc
      refine head_wp_add rfl rfl <| head_wp_load rfl hl_al2 <|
        head_wp_zext rfl (by decide) <|
        head_wp_add rfl rfl <| head_wp_load rfl hl_we <|
        head_wp_add rfl rfl <| head_wp_load rfl hl_mp <|
        head_wp_sub rfl rfl <| head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
          (fun hc2 => head_wp_jump rfl rfl
            (hJs _ _ ⟨Or.inr (bv64_sub_ult_zext_of_true hle1 hc2), hF_mp⟩))
          fun hc2 => ?_
      have hle2 : hdr_ev.aig_len.toNat ≤ hdr_ev.work_end.toNat - marksPtr.toNat :=
        bv64_zext_le_sub_of_ult_false hle1 hc2
      clear hc2
      have hcoi_dim : ∀ {f_coi f_dim : Nat} {ret_d : Bool}
          {m_coi_sub m_dim_sub : Mem 64} {k : Tup Val [.bool] → Expr Val Cont [i64]},
          interpFn bbCoreModule f_coi (Tseitin.fns[0])
            ⟨workPtr, so'.getD hdr_ev.root_node.toNat 0#32, ()⟩
            (storeMem m_ev_sub i64 (workPtr + 64#64) marksPtr) = .ok () m_coi_sub →
          interpFn bbCoreModule f_dim (Tseitin.fns[7])
            ⟨workPtr, so'.getD hdr_ev.root_node.toNat 0#32, ()⟩
            m_coi_sub = .ok (ret_d, ()) m_dim_sub →
          (∀ m4, (Eq m_dim_sub ⋆ Eq m_rest) m4 →
            wp (Env.ofModule M ((runEnv M).orRun M)) Q (fun _ _ _ _ => False) (k (ret_d, ())) m4) →
          wp (Env.ofModule M ((runEnv M).orRun M)) Q (fun _ _ _ _ => False)
            (.call "bv_coi_mark" (as := [i64, i32]) (bs := [])
              (.var workPtr, .var (so'.getD hdr_ev.root_node.toNat 0#32), ())
              fun _ => .call "bv_dimacs_write" (as := [i64, i32]) (bs := [.bool])
                (.var workPtr, .var (so'.getD hdr_ev.root_node.toNat 0#32), ()) k) m_mp := by
        intro f_coi f_dim ret_d m_coi_sub m_dim_sub k hcoi hdim hk
        refine ⟨fun _ m' => (Eq m_coi_sub ⋆ Eq m_rest) m', fun _ _ _ _ => False,
          env_ofModule_runEnv_frame hnd (hCore _ mem_bbCore_coiMark) hF_mp
            (interpFn_bbCore_to_mod hnd hCore hcoi) (fun _ hm' => hm'),
          fun _ m3 hF3 => ?_, fun _ _ _ _ hx => hx⟩
        exact ⟨fun r m' => r = (ret_d, ()) ∧ (Eq m_dim_sub ⋆ Eq m_rest) m', fun _ _ _ _ => False,
          env_ofModule_runEnv_frame hnd (hCore _ mem_bbCore_dimacsWrite) hF3
            (interpFn_bbCore_to_mod hnd hCore hdim) (fun _ hm' => ⟨rfl, hm'⟩),
          fun r m4 ⟨hr_d, hF4⟩ => hr_d ▸ hk m4 hF4, fun _ _ _ _ hx => hx⟩
      rcases cbr with ⟨hoom, _⟩ |
          ⟨f_coi, f_dim, m_coi_sub, m_dim_sub, hdr_dim, _, hcoi, hdim, hm_dim, hQ_br⟩ |
          ⟨f_coi, f_dim, fuelK, m_coi_sub, m_dim_sub, m_fin, hdr_dim, preData, dbs, dstart,
            kcap, rK, _, hcoi, hdim, hdstart, hkcap, hdlen, hdend, hd_ge, hpre_len, hm_dim,
            hK, hrunK, hQ_br⟩
      · exact False.elim (nat_oom_contra
          (hmptr_toNat ▸ Nat.add_comm marksPtr.toNat _ ▸ Nat.add_le_of_le_sub hle1 hle2) hoom)
      · refine hcoi_dim hcoi hdim fun m4 hF4 => wp_jnz_false rfl ?_
        obtain ⟨bs, hbs_len, hm_bs⟩ :=
          bvHdr_region_to_workBytes h128 hw_len64 (eq_frame_extract hm_dim hF4)
        have h8 : 8 ≤ bs.length := hbs_len.symm ▸ Nat.le_trans (by decide) h128
        obtain ⟨hst, hm_fin⟩ := store_bytes_u64_head (v := 0#64) h8 (hbs_len.symm ▸ hw_len64)
          (sep_mid_pull _ _ _ ▸ hm_bs)
        refine head_wp_store
          (P := bytes workPtr (Int.toBytes 8 (0#64 : BitVec 64).toInt ++ bs.drop 8))
          (R := bytes progPtr progBytes ⋆ Eq m_rest) rfl rfl ⟨hst, hm_fin⟩
          fun m_end hm_end => head_wp_ret rfl ?_
        exact hQ_br (Int.toBytes 8 (0#64 : BitVec 64).toInt ++ bs.drop 8) m_end
          (by rw [List.length_append, Int.toBytes_length, List.length_drop, Nat.add_sub_of_le h8,
            hbs_len])
          (by rw [List.take_left' (Int.toBytes_length 8 _)]; rfl)
          (by rwa [← sep_mid_pull] at hm_end)
      · refine hcoi_dim hcoi hdim fun m4 hF4 => wp_jnz_true rfl ?_
        have hm_dim_f := sep_l4_r2 _ _ _ _ _ ▸ eq_frame_extract hm_dim hF4
        obtain ⟨hok_sub_w, _⟩ := store_hdr_work_base 0#64 (sep_l3_r2 _ _ _ _ ▸ hm_dim)
        refine head_wp_add rfl rfl <| head_wp_load rfl (load_hdr_dimacs_start hm_dim_f) <|
          head_wp_add rfl rfl <| head_wp_load rfl (load_hdr_dimacs_len hm_dim_f) <|
          head_wp_zext rfl (by decide) <| head_wp_sub rfl rfl <|
          head_wp_store (P := Eq (storeMem m_dim_sub i64 workPtr 0#64)) (R := Eq m_rest) rfl rfl
            ⟨storeOk_frame hF4 hok_sub_w, storeMem_frame hF4 hok_sub_w 0#64⟩
            fun m_k hF_k => ?_
        have hlen64 : hdr_dim.dimacs_len.setWidth 64 = BitVec.ofNat 64 dbs.length := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_zext32_toNat, BitVec.toNat_ofNat, hdlen,
            Nat.mod_eq_of_lt (Nat.lt_trans (hdlen ▸ hdr_dim.dimacs_len.isLt) (by decide))]
        dsimp only [Arg.val, Prod.fst]
        rw [hdstart.symm, hlen64, hkcap.symm]
        have hrun_mod := hrunK _ hF_k
        dsimp only [interpModule] at hrun_mod
        cases hlk : lookupFn M "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] with
        | none => rw [hlk] at hrun_mod; cases hrun_mod
        | some fnBody =>
          rw [hlk] at hrun_mod
          refine ⟨fun r m' => r = (rK, ()) ∧ m' = m_fin, fun _ _ _ _ => False,
            ⟨List.mem_append_left _ hK, Or.inr ⟨fnBody, fuelK, .ok (rK, ()) m_fin, hlk, hrun_mod,
              (by intro h; cases h), ⟨rfl, rfl⟩⟩⟩,
            fun r m_end ⟨hr_k, hm_k_eq⟩ => ?_, fun _ _ _ _ hx => hx⟩
          subst hr_k; subst hm_k_eq
          exact head_wp_ret rfl hQ_br

end LeanQbe.T.Examples.Bitblast.DetReloc
