/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.SolverSpec
public import LeanQbe.T.Det.InlineDet
public import LeanQbe.T.Examples.Bitblast.DetReloc.PreOverlay
public import LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
public import LeanQbe.T.Examples.Kissat.DetReloc.Target
import LeanQbe.T.Examples.Kissat.Proofs.Full
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import Kraken.Mem
import Kraken.Separation

/-!
# Bitblast + Kissat Overlay Relocation Bridge (`Bitblast.DetReloc.Overlay`)

Discharges `BvKissatOverlayHyp` for the plan-inlined combined module
`kbLinkedMod := bitblastPlanLinkedModOfPkg kissatUnsatPkg fullPlan` by:
1. Constructing `DetBuffersFit dstart_i workPtr_i dbs.length kcap.toNat` and `DisjointBytes`
   from `DetBuffersOk progPtr_i workPtr_i progBytes.length workInit.length`.
2. Framing out `bytes progPtr_i progBytes ⋆ R_i` via `interpFlat_frame` and lifting
   `detOutcome kissatModule fnSolveBytes` into `kbLinkedMod` via
   `interpFn_inlinePlan_eq_detOutcome` + `interpFn_append_left`.
3. Combining `kissat_solve_bytes_lt3456_eq` (`kcap < 3456`) with
   `kissat_solve_bytes_reloc_indep_of_ext0_fit` (`3456 ≤ kcap`), packaging
   `bv_solve_bytes_reloc_kbMod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.DetReloc

open Std Std.Internal.Sat Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open Kraken

public section

/-- Plan-inlined combined Kissat + Bitblast module matching `KLinked.kbMod` on both ISAs. -/
@[expose] def kbLinkedMod : Module :=
  bitblastPlanLinkedModOfPkg kissatUnsatPkg fullPlan

private theorem kissat_disj_bitblast_bool :
    (kissatModule.fns.map Fn.name).all
      (fun s => !(bitblastModule.fns.map Fn.name).contains s) = true := by
  t_kernel_rfl

private theorem kissat_disj_bitblast :
    ∀ s ∈ kissatModule.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name := by
  intro s hs hbb
  have h1 := List.all_eq_true.mp kissat_disj_bitblast_bool s hs
  rw [List.contains_iff_mem.mpr hbb] at h1
  cases h1

theorem kbLinkedMod_moduleOk :
    ModuleOk (bitblastLinkedEnvOfPkg kissatUnsatPkg) kbLinkedMod :=
  bitblastPlanLinkedEnv_moduleOk kissatUnsatPkg fullPlan rfl rfl rfl kissat_disj_bitblast

theorem kbLinkedMod_nodup : kbLinkedMod.namesNodup :=
  kbLinkedMod_moduleOk.nodup

theorem kbLinkedMod_bvSolveBytes_mem : bvSolveBytesFn ∈ kbLinkedMod.fns :=
  bvSolveBytesFn_mem_planLinked kissatUnsatPkg fullPlan

theorem kbLinkedMod_bbCore_mem : ∀ fn ∈ bbCoreModule.fns, fn ∈ kbLinkedMod.fns := by
  intro fn hfn
  refine List.mem_append_right _ ?_
  change fn ∈ bitblastFns
  rw [bitblastFns_split]
  exact List.mem_append_left _ hfn

private theorem readU64LE_congr_off {bs1 bs2 : List UInt8} {o1 o2 : Nat}
    (h : ∀ k < 8, bs1[o1 + k]? = bs2[o2 + k]?) :
    readU64LE bs1 o1 = readU64LE bs2 o2 := by
  simp only [readU64LE, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- Congruence between `Bitblast.DetReloc.loadWord64LE` and `LeanQbe.T.readU64LE`. -/
theorem loadWord64LE_eq_readU64LE {bs : List UInt8} {off : Nat} (h : off + 8 ≤ bs.length) :
    loadWord64LE bs off = readU64LE bs off := by
  let sub : List UInt8 := (bs.drop off).take 8
  have hsub_len : sub.length = 8 := by simp [sub, List.length_take, List.length_drop]; omega
  have hfit8 : sub.length ≤ 2 ^ 64 := by rw [hsub_len]; decide
  have h8 : 0 + 8 ≤ sub.length := by rw [hsub_len]; decide
  obtain ⟨v, hlv, hru⟩ :=
    readU64LE_eq_loadVal (bs := sub) (off := 0) (p := 0#64) (R := emp)
      hfit8 (by rw [sep_emp]; rfl) h8
  have hlb : Mem.loadBytes (sub.At 0#64) 0#64 8 = some sub := by
    rw [loadBytes_eq_some_iff]
    refine ⟨hsub_len, fun k hk => ?_⟩
    rw [get?_At_idx sub 0#64 k (by omega) hfit8, List.getElem?_eq_getElem (hsub_len ▸ hk)]
  have hlv' : loadVal (sub.At 0#64) i64 0#64 = some (BitVec.ofInt 64 (Int.ofBytes sub)) :=
    loadVal_i64_of_loadBytes hlb
  have hv_eq : v = BitVec.ofInt 64 (Int.ofBytes sub) := by
    rw [BitVec.add_zero] at hlv
    rw [hlv', Option.some.injEq] at hlv
    exact hlv.symm
  have hru_eq : readU64LE sub 0 = readU64LE bs off := by
    apply readU64LE_congr_off
    intro k hk
    dsimp only [sub]
    rw [Nat.zero_add, List.getElem?_take, List.getElem?_drop]
    split
    · rfl
    · omega
  dsimp only [loadWord64LE]
  rw [← hv_eq, ← hru, hru_eq]

private theorem bv_kbuf_fit {progPtr workPtr dstart kcap : BitVec 64}
    {progBytes workInit dbs : List UInt8}
    (hbuf : DetBuffersOk progPtr workPtr progBytes.length workInit.length)
    (hkdl : kcap.toNat + dbs.length = workInit.length)
    (hdstart : dstart = workPtr + kcap) :
    DetBuffersFit dstart workPtr dbs.length kcap.toNat ∧
      DisjointBytes dstart dbs.length workPtr kcap.toNat := by
  have hwf : workPtr.toNat + workInit.length + 2 ^ 40 < 2 ^ 64 := by
    have := hbuf.work_slack; omega
  have htot : progBytes.length + workInit.length < 2 ^ 56 := hbuf.total_lt
  have hds_nat : dstart.toNat = workPtr.toNat + kcap.toNat := by
    rw [hdstart, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hds_ne : dstart ≠ 0#64 := by
    intro h0
    have hn := congrArg BitVec.toNat h0
    change dstart.toNat = (0#64 : BitVec 64).toNat at hn
    rw [hds_nat, show (0#64 : BitVec 64).toNat = 0 from rfl] at hn
    have hwp_pos : 0 < workPtr.toNat := Nat.pos_of_ne_zero fun hw0 =>
      hbuf.work_ne (BitVec.eq_of_toNat_eq hw0)
    omega
  refine ⟨⟨hds_ne, hbuf.work_ne, hbuf.work_align, ?_, ?_, ?_⟩, .inr (.inr (.inr (by omega)))⟩
  · rw [hds_nat]; omega
  · omega
  · omega

private theorem inlSolveBytesFn_exists :
    ∃ fnInl ∈ (kissatModule.inlinePlan fullPlan).fns,
      fnInl.name = "kissat_solve_bytes" ∧
      fnInl.as = [i64, i64, i64, i64, i64] ∧
      fnInl.rs = [i64] := by
  have hsig := Module.inlinePlan_sigs kissatModule fullPlan
  have hmem : ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈ kissatModule.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem fullSolveBytesFn_mem)
  rw [← hsig] at hmem
  rcases List.mem_append.mp hmem with hfn | hext
  · obtain ⟨fnInl, hfnInl, hsigEq⟩ := List.mem_map.mp hfn
    simp only [Fn.sig, Prod.mk.injEq] at hsigEq
    exact ⟨fnInl, hfnInl, hsigEq.1, hsigEq.2.1, hsigEq.2.2⟩
  · simp [Module.inlinePlan, kissatModule] at hext

private theorem kissat_detOutcome_lift_kbMod
    {dstart dlen workPtr kcap fuel : BitVec 64} {dbs kwork : List UInt8}
    {Frame : Mem 64 → Prop} {m : Mem 64}
    (hd_len : dlen = BitVec.ofNat 64 dbs.length)
    (hkl : kwork.length = kcap.toNat)
    (hd_fit : dstart.toNat + dbs.length < 2 ^ 64)
    (hw_fit : workPtr.toNat + kcap.toNat < 2 ^ 64)
    (hdj : DisjointBytes dstart dbs.length workPtr kcap.toNat)
    (hm : (bytes dstart dbs ⋆ bytes workPtr kwork ⋆ Frame) m) :
    let m_sub := (dbs.At dstart).union (kwork.At workPtr)
    let args : Tup Val [i64, i64, i64, i64, i64] :=
      ⟨dstart, dlen, workPtr, kcap, fuel, ()⟩
    let res := detOutcome kissatModule fnSolveBytes args m_sub
    ∃ (fuelK : Nat) (kworkOut : List UInt8) (m_fin : Mem 64),
      ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈ kbLinkedMod.fns.map Fn.sig ∧
      interpModule kbLinkedMod fuelK "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
        args m = .ok res.1 m_fin ∧
      kworkOut.length = kcap.toNat ∧
      (bytes dstart dbs ⋆ bytes workPtr kworkOut ⋆ Frame) m_fin ∧
      (bytes dstart dbs ⋆ bytes workPtr kworkOut) res.2 := by
  intro m_sub args res
  obtain ⟨m_s, m_fr, hu, hdj_fr, hm_s, hfr⟩ := sep_iff.mp hm
  have hm_s_eq : m_s = m_sub := by
    obtain ⟨m1, m2, hu1, _, h1, h2⟩ := sep_iff.mp hm_s
    change dbs.At dstart = m1 at h1
    change kwork.At workPtr = m2 at h2
    subst h1; subst h2; exact hu1.symm
  subst hm_s_eq
  have hwc_toNat : (BitVec.ofNat 64 kcap.toNat).toNat = kcap.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hargs_eq : args =
      (dstart, BitVec.ofNat 64 dbs.length, workPtr, BitVec.ofNat 64 kcap.toNat, fuel, ()) := by
    rw [← hd_len, show BitVec.ofNat 64 kcap.toNat = kcap from BitVec.eq_of_toNat_eq hwc_toNat]
  have hm_sep_sub : Solver.solveBytesMem dstart workPtr dbs kcap.toNat m_sub := by
    have hdj_cw := bytes_At_inter_empty hd_fit (hkl ▸ hw_fit) (hkl ▸ hdj)
    exact sep_iff.mpr ⟨_, _, rfl, hdj_cw, rfl, ⟨kwork, hkl, rfl⟩⟩
  have hQ_sub : fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] args m_sub
      (fun _ m' => (bytes dstart dbs ⋆ region workPtr kcap.toNat) m') (fun _ _ _ _ => False) := by
    rw [hargs_eq]
    exact fullEnv_solve_bytes_dual_of ⟨(dbs, kcap.toNat), emp,
      ⟨rfl, rfl, hd_fit, hw_fit⟩, by rw [sep_emp]; exact hm_sep_sub,
      fun _ _ m' _ hm' => by rw [sep_emp] at hm'; exact hm'⟩
  obtain ⟨hq_sub, f0, hrun0⟩ := detOutcome_spec full_moduleOk rfl fnSolveBytes_mem hQ_sub
  have hrev : (region workPtr kcap.toNat ⋆ bytes dstart dbs) res.2 := by
    rw [sep_comm]; exact hq_sub
  obtain ⟨kworkOut, hko_len, hm_ko⟩ := region_sep_elim hrev
  have hm_fin_sub : (bytes dstart dbs ⋆ bytes workPtr kworkOut) res.2 := by
    rw [sep_comm]; exact hm_ko
  have hfr_run := interpFlat_frame hdj_fr hrun0
  rw [hu] at hfr_run
  have hdet_full : detOutcome kissatModule fnSolveBytes args m = (res.1, res.2.union m_fr) :=
    detOutcome_eq_of_interpFn hfr_run.2
  have hQ_full : fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] args m
      (fun _ _ => True) (fun _ _ _ _ => False) := by
    rw [hargs_eq]
    refine fullEnv_solve_bytes_dual_of ⟨(dbs, kcap.toNat), Frame,
      ⟨rfl, rfl, hd_fit, hw_fit⟩, ?_, fun _ _ _ _ _ => trivial⟩
    exact sep_iff.mpr ⟨m_sub, m_fr, hu, hdj_fr, hm_sep_sub, hfr⟩
  obtain ⟨fnInl, hfnInl, hnm, has, hrs⟩ := inlSolveBytesFn_exists
  obtain ⟨fuelK, hrunInl⟩ := interpFn_inlinePlan_eq_detOutcome fullPlan full_moduleOk rfl
    kissatModule_opsDet fnSolveBytes_mem hfnInl hnm has hrs hQ_full
  rw [hdet_full] at hrunInl
  have hndKb : (((kissatModule.inlinePlan fullPlan).fns ++ bitblastModule.fns).map Fn.name).Nodup :=
    (List.nodup_append.mp kbLinkedMod_nodup).1
  have hrunKb := interpFn_append_left hndKb hrunInl
  have hsig_mem : ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈
      kbLinkedMod.fns.map Fn.sig := by
    have hmemKb : fnInl ∈ kbLinkedMod.fns := List.mem_append_left _ hfnInl
    have hsigEq : fnInl.sig = ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) := by
      simp [Fn.sig, hnm, has, hrs]
    exact hsigEq ▸ List.mem_map_of_mem hmemKb
  have hlook : lookupFn kbLinkedMod "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] =
      some (cast (by rw [has, hrs]) fnInl.body) := by
    have hl := lookupFn_of_mem kbLinkedMod_nodup (List.mem_append_left _ hfnInl)
    cases fnInl with | mk nm' as' rs' b' =>
    dsimp only at hnm has hrs
    subst hnm; subst has; subst hrs; exact hl
  have hrun_mod : interpModule kbLinkedMod fuelK "kissat_solve_bytes"
      [i64, i64, i64, i64, i64] [i64] args m = .ok res.1 (res.2.union m_fr) := by
    dsimp only [interpModule]
    rw [hlook]
    cases fnInl with | mk nm' as' rs' b' =>
    dsimp only at hnm has hrs
    subst hnm; subst has; subst hrs
    exact hrunKb
  have hm_fin_sep : (bytes dstart dbs ⋆ bytes workPtr kworkOut ⋆ Frame) (res.2.union m_fr) :=
    sep_iff.mpr ⟨res.2, m_fr, rfl, hfr_run.1, hm_fin_sub, hfr⟩
  exact ⟨fuelK, kworkOut, res.2.union m_fr, hsig_mem, hrun_mod, hko_len, hm_fin_sep, hm_fin_sub⟩

private theorem bytes_sep_right_unique {dstart workPtr : BitVec 64}
    {dbs w₁ w₂ : List UInt8} {m : Mem 64}
    (hlen : w₁.length = w₂.length) (hwfit : w₁.length ≤ 2 ^ 64)
    (hm1 : (bytes dstart dbs ⋆ bytes workPtr w₁) m)
    (hm2 : (bytes dstart dbs ⋆ bytes workPtr w₂) m) :
    w₁ = w₂ := by
  have l1 := loadBytes_sep_At hwfit (by rw [sep_comm]; exact hm1)
  have l2 := loadBytes_sep_At (hlen ▸ hwfit) (by rw [sep_comm]; exact hm2)
  rw [hlen, l2, Option.some.injEq] at l1
  exact l1.symm

/-- Discharges `BvKissatOverlayHyp kbLinkedMod` for any valid `DetBuffersOk` buffer pairs. -/
theorem bvKissatOverlayHyp_kbMod {progPtr₁ progPtr₂ workPtr₁ workPtr₂ fuel : BitVec 64}
    {progBytes workInit : List UInt8} {R₁ R₂ : Mem 64 → Prop}
    (hbuf₁ : DetBuffersOk progPtr₁ workPtr₁ progBytes.length workInit.length)
    (hbuf₂ : DetBuffersOk progPtr₂ workPtr₂ progBytes.length workInit.length) :
    BvKissatOverlayHyp kbLinkedMod progPtr₁ progPtr₂ workPtr₁ workPtr₂ progBytes workInit
      fuel R₁ R₂ := by
  intro dstart₁ dstart₂ dlen kcap dbs kwork₁ kwork₂ m₁_k m₂_k
    hd_len _ h128 hkdl hds1 hds2 hkl1 hkl2 htail hm1 hm2
  obtain ⟨hfit_k1, hdj_k1⟩ := bv_kbuf_fit hbuf₁ hkdl hds1
  obtain ⟨hfit_k2, hdj_k2⟩ := bv_kbuf_fit hbuf₂ hkdl hds2
  have hdf1 := hfit_k1.in_fit; have hwf1 := hfit_k1.work_fit
  have hdf2 := hfit_k2.in_fit; have hwf2 := hfit_k2.work_fit
  obtain ⟨f1, kworkOut₁, m₁_fin, hsig_mem, hmod1, hkwo1_len, hm_fin1, hm_sub_fin1⟩ :=
    kissat_detOutcome_lift_kbMod hd_len hkl1 hdf1 hwf1 hdj_k1 hm1
  obtain ⟨f2, kworkOut₂, m₂_fin, _, hmod2, hkwo2_len, hm_fin2, hm_sub_fin2⟩ :=
    kissat_detOutcome_lift_kbMod hd_len hkl2 hdf2 hwf2 hdj_k2 hm2
  let m_sub₁ := (dbs.At dstart₁).union (kwork₁.At workPtr₁)
  let m_sub₂ := (dbs.At dstart₂).union (kwork₂.At workPtr₂)
  let args₁ : Tup Val [i64, i64, i64, i64, i64] :=
    (dstart₁, BitVec.ofNat 64 dbs.length, workPtr₁, BitVec.ofNat 64 kwork₁.length, fuel, ())
  let args₂ : Tup Val [i64, i64, i64, i64, i64] :=
    (dstart₂, BitVec.ofNat 64 dbs.length, workPtr₂, BitVec.ofNat 64 kwork₂.length, fuel, ())
  have hwc_eq1 : BitVec.ofNat 64 kwork₁.length = kcap := by
    rw [hkl1]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hwc_eq2 : BitVec.ofNat 64 kwork₂.length = kcap := by
    rw [hkl2]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hargs₁_eq : ⟨dstart₁, dlen, workPtr₁, kcap, fuel, ()⟩ = args₁ := by
    simp only [args₁, hd_len, hwc_eq1]
  have hargs₂_eq : ⟨dstart₂, dlen, workPtr₂, kcap, fuel, ()⟩ = args₂ := by
    simp only [args₂, hd_len, hwc_eq2]
  by_cases hw_lt : kcap.toNat < 3456
  · have hal1 : workPtr₁.toNat % 8 = 0 := by have := hbuf₁.work_align; omega
    have hal2 : workPtr₂.toNat % 8 = 0 := by have := hbuf₂.work_align; omega
    have hr1 : detOutcome kissatModule fnSolveBytes ⟨dstart₁, dlen, workPtr₁, kcap, fuel, ()⟩
        m_sub₁ = ((0#64, ()), m_sub₁) := by
      rw [hargs₁_eq]
      exact kissat_solve_bytes_lt3456_eq hal1 (hkl1 ▸ hw_lt)
    have hr2 : detOutcome kissatModule fnSolveBytes ⟨dstart₂, dlen, workPtr₂, kcap, fuel, ()⟩
        m_sub₂ = ((0#64, ()), m_sub₂) := by
      rw [hargs₂_eq]
      exact kissat_solve_bytes_lt3456_eq hal2 (hkl2 ▸ hw_lt)
    rw [hr1] at hmod1 hm_sub_fin1
    rw [hr2] at hmod2 hm_sub_fin2
    have hdj_cw1 := bytes_At_inter_empty hdf1 (hkl1 ▸ hwf1) (hkl1 ▸ hdj_k1)
    have hdj_cw2 := bytes_At_inter_empty hdf2 (hkl2 ▸ hwf2) (hkl2 ▸ hdj_k2)
    have hm_sub1_b : (bytes dstart₁ dbs ⋆ bytes workPtr₁ kwork₁) m_sub₁ :=
      sep_iff.mpr ⟨_, _, rfl, hdj_cw1, rfl, rfl⟩
    have hm_sub2_b : (bytes dstart₂ dbs ⋆ bytes workPtr₂ kwork₂) m_sub₂ :=
      sep_iff.mpr ⟨_, _, rfl, hdj_cw2, rfl, rfl⟩
    have hkw1_eq := bytes_sep_right_unique (hkwo1_len.trans hkl1.symm)
      (by rw [hkwo1_len]; omega) hm_sub_fin1 hm_sub1_b
    have hkw2_eq := bytes_sep_right_unique (hkwo2_len.trans hkl2.symm)
      (by rw [hkwo2_len]; omega) hm_sub_fin2 hm_sub2_b
    exact ⟨f1, f2, 0#64, kworkOut₁, kworkOut₂, m₁_fin, m₂_fin, hsig_mem, hmod1, hmod2,
      hkwo1_len, hkwo2_len, hm_fin1, hm_fin2,
      fun _ => ⟨rfl, hkw1_eq, hkw2_eq⟩, fun h10 => by cases h10⟩
  · have hw3456 : 3456 ≤ kwork₁.length := by omega
    have hfit_k1' : DetBuffersFit dstart₁ workPtr₁ dbs.length kwork₁.length := hkl1 ▸ hfit_k1
    have hdj_k1' : DisjointBytes dstart₁ dbs.length workPtr₁ kwork₁.length := hkl1 ▸ hdj_k1
    have hfit_k2' : DetBuffersFit dstart₂ workPtr₂ dbs.length kwork₂.length := hkl2 ▸ hfit_k2
    have hdj_k2' : DisjointBytes dstart₂ dbs.length workPtr₂ kwork₂.length := hkl2 ▸ hdj_k2
    have hlen_eq : kwork₁.length = kwork₂.length := hkl1.trans hkl2.symm
    have htail' : ∀ off, 2304 ≤ off → off < kwork₁.length → kwork₁[off]? = kwork₂[off]? :=
      fun off h1 h2 => htail off h1 (hkl1 ▸ h2)
    obtain ⟨hr_eq, h_ok⟩ := kissat_solve_bytes_reloc_indep_of_ext0_fit (fuel := fuel)
      hfit_k1' hdj_k1' hfit_k2' hdj_k2' hw3456 hlen_eq htail'
    let res₁ := detOutcome kissatModule fnSolveBytes args₁ m_sub₁
    let res₂ := detOutcome kissatModule fnSolveBytes args₂ m_sub₂
    change res₁.1 = res₂.1 at hr_eq
    have hr1_eq : (detOutcome kissatModule fnSolveBytes
        ⟨dstart₁, dlen, workPtr₁, kcap, fuel, ()⟩ m_sub₁).1 = (res₁.1.1, ()) := by
      rw [hargs₁_eq]; exact Prod.ext rfl rfl
    have hr2_eq : (detOutcome kissatModule fnSolveBytes
        ⟨dstart₂, dlen, workPtr₂, kcap, fuel, ()⟩ m_sub₂).1 = (res₁.1.1, ()) := by
      rw [hargs₂_eq]; exact Prod.ext (congrArg Prod.fst hr_eq).symm rfl
    rw [hr1_eq] at hmod1
    rw [hr2_eq] at hmod2
    rw [hargs₁_eq] at hm_sub_fin1
    rw [hargs₂_eq] at hm_sub_fin2
    generalize hrK : res₁.1.1 = rK at hmod1 hmod2
    refine ⟨f1, f2, rK, kworkOut₁, kworkOut₂, m₁_fin, m₂_fin, hsig_mem, hmod1, hmod2,
      hkwo1_len, hkwo2_len, hm_fin1, hm_fin2, fun hlt => absurd hlt hw_lt, fun hr10 => ?_⟩
    subst hrK
    have hfl_ne : fuel ≠ 0#64 := by
      intro hfl0
      subst hfl0
      have h0 : res₁ = ((0#64, ()), m_sub₁) := kissat_solve_bytes_fuel0_eq
      rw [h0] at hr10; cases hr10
    have hiw_ne : (detOutcome kissatModule fnInitWorkspace
        (dstart₁, dstart₁ + BitVec.ofNat 64 dbs.length,
          workPtr₁, BitVec.ofNat 64 kwork₁.length, fuel, ()) m_sub₁).1.1 ≠ 0#64 := by
      intro hiw0
      have hm_sep₁ : Solver.solveBytesMem dstart₁ workPtr₁ dbs kwork₁.length m_sub₁ := by
        have hdj_cw := bytes_At_inter_empty hdf1 (hkl1 ▸ hwf1) hdj_k1'
        exact sep_iff.mpr ⟨_, _, rfl, hdj_cw, rfl, ⟨kwork₁, rfl, rfl⟩⟩
      have hw_toNat : (BitVec.ofNat 64 kwork₁.length).toNat = kwork₁.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hwp_iw : fullEnv "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
          (dstart₁, dstart₁ + BitVec.ofNat 64 dbs.length,
            workPtr₁, BitVec.ofNat 64 kwork₁.length, fuel, ())
          m_sub₁ (fun _ _ => True) (fun _ _ _ _ => False) :=
        fullEnv_has_kissat_init_workspace _ _ _ _
          ⟨dbs, emp, rfl, hfit_k1'.in_fit, hw_toNat.symm ▸ hfit_k1'.work_fit,
            by rw [hw_toNat, sep_emp]; exact hm_sep₁,
            fun _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ => trivial⟩
      obtain ⟨_, f_iw, hiw_run⟩ := detOutcome_spec full_moduleOk rfl fnInitWorkspace_mem hwp_iw
      have hiw_res : (detOutcome kissatModule fnInitWorkspace
          (dstart₁, dstart₁ + BitVec.ofNat 64 dbs.length,
            workPtr₁, BitVec.ofNat 64 kwork₁.length, fuel, ()) m_sub₁).1 = (0#64, ()) :=
        Prod.ext hiw0 rfl
      change interpFn kissatModule f_iw fnInitWorkspace _ _ = .ok _ _ at hiw_run
      rw [hiw_res] at hiw_run
      have hs0 := solveBytes_iw0_eq hfit_k1' hw3456 hfl_ne hiw_run
      change res₁ = ((0#64, ()), _) at hs0
      rw [hs0] at hr10; cases hr10
    obtain ⟨hm_rel, wOut₁, wOut₂, hwl1, hwl2, hm_w1, hm_w2, hm6_eq, hscal_out, _⟩ :=
      h_ok ⟨hfl_ne, hiw_ne⟩
    have hw1_eq : wOut₁ = kworkOut₁ := bytes_sep_right_unique
      (hwl1.trans (hkl1.trans hkwo1_len.symm)) (by rw [hwl1]; omega) hm_w1 hm_sub_fin1
    have hw2_eq : wOut₂ = kworkOut₂ := bytes_sep_right_unique
      (hwl2.trans (hkl2.trans hkwo2_len.symm)) (by rw [hwl2]; omega) hm_w2 hm_sub_fin2
    subst hw1_eq; subst hw2_eq
    let ρ₁ := placementOfBuffers dstart₁ workPtr₁ dbs.length kwork₁.length
    let ρ₂ := placementOfBuffers dstart₂ workPtr₂ dbs.length kwork₂.length
    have hV₁ := placementOfBuffers_valid hfit_k1' hdj_k1' hw3456
    have hm1_sep : (bytes dstart₁ dbs ⋆ region workPtr₁ kwork₁.length ⋆ emp) m_sub₁ := by
      have hdj_cw := bytes_At_inter_empty hdf1 (hkl1 ▸ hwf1) hdj_k1'
      rw [sep_emp]
      exact sep_iff.mpr ⟨_, _, rfl, hdj_cw, rfl, ⟨kwork₁, rfl, rfl⟩⟩
    have hInCnf₁ : InRIn ρ₁ dstart₁ dbs.length := ⟨Nat.le_refl _, by
      change dstart₁.toNat + dbs.length ≤ dstart₁.toNat + dbs.length; omega⟩
    have hwp_vp : detEnv ρ₁ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
        args₁ m_sub₁
        (fun rs m' => rs.1 = 10#64 → ∃ vp : BitVec 64,
          loadVal m' i64 (workPtr₁ + 2368#64) = some vp ∧ (ρ₁.base 2).toNat ≤ vp.toNat)
        (fun _ _ _ _ => False) :=
      detEnv_has_solve_bytes ρ₁ _ _ _ _
        ⟨dbs, kwork₁.length, emp, hV₁, hInCnf₁, rfl,
          by change kwork₁.length = 3456 + (kwork₁.length - 3456); omega, rfl, rfl, rfl,
          hfit_k1'.in_fit, hfit_k1'.work_fit, hm1_sep,
          fun _ _ _ h10 _ hr => (h10 hr).2⟩
    obtain ⟨hvp_ex, _, _⟩ := detOutcome_spec (kissatDetModuleOk ρ₁) rfl fnSolveBytes_mem hwp_vp
    obtain ⟨vp1_det, hlv1_det, hvp1_ge⟩ := hvp_ex hr10
    have hm1_w : (bytes workPtr₁ wOut₁ ⋆ bytes dstart₁ dbs) res₁.2 := by
      rw [sep_comm]; exact hm_sub_fin1
    have hm2_w : (bytes workPtr₂ wOut₂ ⋆ bytes dstart₂ dbs) res₂.2 := by
      rw [sep_comm]; exact hm_sub_fin2
    have h2376_1 : 2368 + 8 ≤ wOut₁.length := by omega
    have h2376_2 : 2368 + 8 ≤ wOut₂.length := by omega
    obtain ⟨vp1, hlv1, hread1⟩ :=
      readU64LE_eq_loadVal (by rw [hwl1]; omega) hm1_w h2376_1
    obtain ⟨vp2, hlv2, hread2⟩ :=
      readU64LE_eq_loadVal (by rw [hwl2]; omega) hm2_w h2376_2
    rw [hlv1_det, Option.some.injEq] at hlv1; subst hlv1
    have hbase2 : (ρ₁.base 2).toNat = workPtr₁.toNat + 3456 := by
      change (workPtr₁ + 3456#64).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 3456 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hvals_ge : 3456 ≤ (loadWord64LE wOut₁ 2368 - workPtr₁).toNat := by
      rw [loadWord64LE_eq_readU64LE h2376_1, hread1]
      rw [hbase2] at hvp1_ge
      have hw_lt : workPtr₁.toNat ≤ vp1_det.toNat := by omega
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hw_lt)]
      omega
    have hq296 : fullM6HdrDesc.slotKind 296 ≠ .scal := by decide
    have hvrel :=
      hm_rel.ptrSlots 1 (by decide) fullM6HdrDesc rfl 296 hq296 vp1_det vp2 hlv1_det hlv2
    have hsk296 : fullM6HdrDesc.slotKind 296 = .ptr 2 false := by decide
    rw [hsk296] at hvrel
    have hvals_eq : loadWord64LE wOut₁ 2368 - workPtr₁ = loadWord64LE wOut₂ 2368 - workPtr₂ := by
      rw [loadWord64LE_eq_readU64LE h2376_1, loadWord64LE_eq_readU64LE h2376_2, hread1, hread2]
      rcases hvrel with ⟨_, hv2⟩
      dsimp only [Placement.delta, ρ₁, ρ₂, placementOfBuffers] at hv2
      rw [hv2]; bv_omega
    refine ⟨?_, ?_, ?_, by omega, hvals_ge, hvals_eq⟩
    · intro off hoff
      have ht := congrArg (fun xs : List UInt8 => xs[off]?) hm6_eq
      rw [List.getElem?_take, List.getElem?_take] at ht
      simpa only [hoff, ↓reduceIte] using ht
    · intro off h1 h2
      have hsc : isKissatScalarOff off = true := by
        unfold isKissatScalarOff
        have hlt : off < 3456 := by omega
        have hsub : (off - 2304) / 8 = 0 := by omega
        simp only [h1, hlt, Bool.and_self, hsub]
        decide
      exact hscal_out.2 off (by omega) hsc
    · intro off h1 h2
      have hsc : isKissatScalarOff off = true := by
        unfold isKissatScalarOff
        have hnot : ¬(2304 ≤ off ∧ off < 3456) := by omega
        simp [hnot]
      exact hscal_out.2 off (by omega) hsc

/-- Top-level QBE-IR relocation theorem for `kbLinkedMod` (`bv_solve_bytes`): for any two
disjoint valid `DetBuffersOk` placements `(progPtr₁, workPtr₁)` and `(progPtr₂, workPtr₂)`,
`detOutcome kbLinkedMod bvSolveBytesFn` yields identical return codes and `BvRelocPost`. -/
theorem bv_solve_bytes_reloc_kbMod
    {progPtr₁ progPtr₂ workPtr₁ workPtr₂ fuel : BitVec 64}
    {progBytes workInit : List UInt8} {R₁ R₂ : Mem 64 → Prop} {m₁ m₂ : Mem 64}
    (h128 : 128 ≤ workInit.length)
    (hbuf₁ : DetBuffersOk progPtr₁ workPtr₁ progBytes.length workInit.length)
    (hbuf₂ : DetBuffersOk progPtr₂ workPtr₂ progBytes.length workInit.length)
    (hm₁ : (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ workInit ⋆ R₁) m₁)
    (hm₂ : (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ workInit ⋆ R₂) m₂) :
    let args₁ : Tup Val [i64, i64, i64, i64, i64] :=
      ⟨progPtr₁, BitVec.ofNat 64 progBytes.length, workPtr₁, BitVec.ofNat 64 workInit.length,
        fuel, ()⟩
    let args₂ : Tup Val [i64, i64, i64, i64, i64] :=
      ⟨progPtr₂, BitVec.ofNat 64 progBytes.length, workPtr₂, BitVec.ofNat 64 workInit.length,
        fuel, ()⟩
    (detOutcome kbLinkedMod bvSolveBytesFn args₁ m₁).1 =
      (detOutcome kbLinkedMod bvSolveBytesFn args₂ m₂).1 ∧
    BvRelocPost progPtr₁ progPtr₂ workPtr₁ workPtr₂ progBytes workInit fuel R₁ R₂
      (detOutcome kbLinkedMod bvSolveBytesFn args₁ m₁).1.1
      (detOutcome kbLinkedMod bvSolveBytesFn args₁ m₁).2
      (detOutcome kbLinkedMod bvSolveBytesFn args₂ m₂).2 := by
  have h0 := bv_solve_bytes_detOutcome_of_overlay (fuel := fuel)
    kbLinkedMod_nodup kbLinkedMod_bbCore_mem
    kbLinkedMod_bvSolveBytes_mem hbuf₁.in_ne hbuf₂.in_ne hbuf₁.work_ne hbuf₂.work_ne
    (Nat.dvd_of_mod_eq_zero hbuf₁.work_align) (Nat.dvd_of_mod_eq_zero hbuf₂.work_align)
    h128
    (by have := hbuf₁.in_slack; unfold relocSlack; omega)
    (by have := hbuf₂.in_slack; unfold relocSlack; omega)
    (by have := hbuf₁.work_slack; unfold relocSlack; omega)
    (by have := hbuf₂.work_slack; unfold relocSlack; omega)
    hbuf₁.total_lt hm₁ hm₂ (bvKissatOverlayHyp_kbMod hbuf₁ hbuf₂)
  exact h0

end

end LeanQbe.T.Examples.Bitblast.DetReloc
