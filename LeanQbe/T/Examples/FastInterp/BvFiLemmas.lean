/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.BvFi
public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.Det.Frame
public import LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
public import LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
public import LeanQbe.T.Examples.Kissat.Proofs.Full
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# Bitblast FastInterp Base-0 Wrapper Proofs (`FastInterp.BvFiLemmas`)

Proofs for `FastInterp.BvFi` (`0` definitions, `<= std3` axioms, parametric over any closed
Bitblast+Kissat module including `bitblastPlanLinkedModOfPkg P plan`, `kbPlanLinkedMod pkg`, and
`kbMod := kbPlanLinkedMod kissatUnsatPkg` — NEVER unfolds the 485-fn module):
1. Structural facts: `bv_solve_fi_{sig,wf,callsOk}`, `bvFiWrapMod_checkAcyclic`,
   `bvFiModOf_{externs,exits,entry_mem}`.
2. `bv_solve_fi_wp` against `bvSolveBytesSpec`.
3. `bvFiModOf_moduleOk` (generic), `bvPlanFiModOf_moduleOk`, `bvUninlFiModOf_moduleOk`,
   `kbPlanFiMod_moduleOk`, and `kbFiMod_moduleOk` via `moduleOk_linkEntry`, plus
   `bvFiEnvOf_noExit` / `kbPlanFiEnv_noExit`.
4. Canonical `FI6`-ready base-0 `Func.wp` (`bv_solve_fi_base0_wp_of`, `bv_solve_fi_base0_wp_pkg`,
   `bv_solve_fi_base0_wp`) and Level-A `detOutcome` corollaries
   (`bv_solve_fi_base0_detOutcome_of`, `bv_solve_fi_base0_detOutcome_pkg`,
   `bv_solve_fi_base0_detOutcome` — `rc = 20 → BVLogicalExpr.Unsat`, trivial-UNSAT liveness,
   restored 3-buffer footprint, finite-fuel termination, assuming only `hfit`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge

/-! ## 1. Well-Formedness, Signature & Structural Facts -/

public theorem bv_solve_fi_sig :
    bv_solve_fi.name = "bv_solve_fi" ∧
    bv_solve_fi.as = [i64, i64, i64, i64, i64, i64] ∧
    bv_solve_fi.rs = [i64] :=
  ⟨rfl, rfl, rfl⟩

public theorem bv_solve_fi_wf : bv_solve_fi.Wf := by
  change Func.Wf bv_solve_fi_body
  c0_wf_reify

public theorem bv_solve_fi_callsOk :
    bv_solve_fi.callsOk [bvSolveBytesExtern.sig] [] := by
  simp [Fn.callsOk, bv_solve_fi, bv_solve_fi_body, Expr.callsOk,
    bvSolveBytesExtern, Extern.sig]

public theorem bvFiWrapMod_checkAcyclic : bvFiWrapMod.checkAcyclic = true := by
  c0_kernel_rfl

public theorem bvFiModOf_externs (M : Module) : (bvFiModOf M).externs = M.externs := rfl
public theorem bvFiModOf_exits (M : Module) : (bvFiModOf M).exits = [] := rfl
public theorem bvFiModOf_entry_mem (M : Module) : bv_solve_fi ∈ (bvFiModOf M).fns :=
  entry_mem_linkEntry M bv_solve_fi bvSolveBytesExtern

/-! ## 2. Arithmetic & Name-Freshness Helpers (Opaque Over 485-Fn Modules) -/

private theorem bv64_sub16_ofNat {n : Nat} (h16 : 16 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 16#64 = BitVec.ofNat 64 (n - 16) := by
  apply BitVec.eq_of_toNat_eq
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hle : (16#64 : BitVec 64) ≤ BitVec.ofNat 64 n :=
    BitVec.le_def.mpr (by rw [hn]; exact h16)
  rw [BitVec.toNat_sub_of_le hle, hn, show (16#64 : BitVec 64).toNat = 16 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_sub_pad_of_le {po n : BitVec 64}
    (hfit : po.toNat + n.toNat < 2 ^ 64) (hle : (fiAlign64Bv po - po).toNat ≤ n.toNat) :
    n - (fiAlign64Bv po - po) = BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat) := by
  have hsub := fiAlign64Bv_sub_toNat_of_le hfit hle
  have hle_bv : fiAlign64Bv po - po ≤ n := BitVec.le_def.mpr hle
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle_bv, hsub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := n.isLt; omega)]

private theorem fiCanon_po_n_fit {len1 len2 n : Nat} (hfit : len1 + len2 + n < 2 ^ 64) :
    (fiPtrOut len1 len2).toNat + (BitVec.ofNat 64 n).toNat < 2 ^ 64 := by
  unfold fiPtrOut
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact hfit

private theorem not_mem_of_elem_false {xs : List String} {s : String} (h : !xs.elem s = true) :
    s ∉ xs := by
  intro hm; rw [List.elem_eq_true_of_mem hm] at h; cases h

private theorem fullSpecs_no_bv_fi : !(fullSpecs.map SpecEntry.name).elem "bv_solve_fi" = true :=
  by t_kernel_rfl

private theorem bitblast_no_bv_fi :
    !(bitblastModule.fns.map Fn.name).elem "bv_solve_fi" = true := by t_kernel_rfl

private theorem inlinePlan_names_of_closed {M : Module} (plan : InlPlan) (hExt : M.externs = []) :
    (M.inlinePlan plan).fns.map Fn.name = M.fns.map Fn.name := by
  have hs := Module.inlinePlan_sigs M plan
  simp only [Module.sigs, Module.inlinePlan, hExt, List.map_nil, List.append_nil] at hs
  have hn := congrArg (List.map Prod.fst) hs
  simpa [Module.inlinePlan, List.map_map, Function.comp_def, Fn.sig] using hn

private theorem not_mem_bitblastPlanLinkedMod_names (P : KissatUnsatPkg) (plan : InlPlan)
    (hExt : P.mod.externs = []) (hFreshP : "bv_solve_fi" ∉ P.mod.fns.map Fn.name) :
    "bv_solve_fi" ∉ (bitblastPlanLinkedModOfPkg P plan).names := by
  intro hm
  simp only [bitblastPlanLinkedModOfPkg, Module.names, List.map_nil, List.append_nil,
    List.map_append, inlinePlan_names_of_closed plan hExt, List.mem_append] at hm
  rcases hm with hP | hB
  · exact hFreshP hP
  · exact not_mem_of_elem_false bitblast_no_bv_fi hB

private theorem not_mem_bitblastLinkedMod_names (P : KissatUnsatPkg)
    (hFreshP : "bv_solve_fi" ∉ P.mod.fns.map Fn.name) :
    "bv_solve_fi" ∉ (bitblastLinkedModOfPkg P).names := by
  intro hm
  simp only [bitblastLinkedModOfPkg, Module.names, List.map_nil, List.append_nil,
    List.map_append, List.mem_append] at hm
  rcases hm with hP | hB
  · exact hFreshP hP
  · exact not_mem_of_elem_false bitblast_no_bv_fi hB

private theorem bvSolveBytesExtern_sig_mem_plan (P : KissatUnsatPkg) (plan : InlPlan) :
    bvSolveBytesExtern.sig ∈ (bitblastPlanLinkedModOfPkg P plan).sigs :=
  List.mem_append_left _
    (List.mem_map.mpr ⟨bvSolveBytesFn, bvSolveBytesFn_mem_planLinked P plan, rfl⟩)

private theorem bvSolveBytesExtern_sig_mem_linked (P : KissatUnsatPkg) :
    bvSolveBytesExtern.sig ∈ (bitblastLinkedModOfPkg P).sigs :=
  List.mem_append_left _ (List.mem_map.mpr ⟨bvSolveBytesFn, bvSolveBytesFn_mem_linked P, rfl⟩)

/-! ## 3. Core WP Proof for `bv_solve_fi` -/

/-- WP soundness for `bv_solve_fi` against any environment providing `bvSolveBytesSpec`
on `"bv_solve_bytes"`. -/
public theorem bv_solve_fi_wp (Γ : Env)
    (hExt : ∀ xs m Q X,
      bvSolveBytesSpec xs m Q X →
      Γ "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, bvFiSpec xs m Q X → Func.wp Γ bv_solve_fi.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X ⟨bs1, R, rfl, rfl, hbs_lt, hpo_fit, hm, hQ⟩
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
  change Func.wp Γ bv_solve_fi_body _ m Q X
  unfold Func.wp bv_solve_fi_body
  c0_hstraight
  refine wp_jnz_iff (bs1.length < 16)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, hlen1]; rfl)
    (fun hlt => by
      c0_hstraight
      exact hQ 0#64 m ⟨fun h => absurd h (by decide), fun h16 _ _ => by omega⟩ hm) ?_
  intro hge16
  have h16 : 16 ≤ bs1.length := by omega
  c0_hstraight
  refine wp_jnz_iff (n.toNat < (fiAlign64Bv po - po).toNat)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq]; rfl)
    (fun hgt => by
      c0_hstraight
      have hbad : n.toNat < fiAlign64PadNat po.toNat := by
        have hiff := fiAlign64Bv_sub_le_iff hpo_fit
        omega
      exact hQ 0#64 m ⟨fun h => absurd h (by decide), fun _ hpad _ => by omega⟩ hm) ?_
  intro hle_raw
  have hle : (fiAlign64Bv po - po).toNat ≤ n.toNat := by omega
  have hpad : fiAlign64PadNat po.toNat ≤ n.toNat := (fiAlign64Bv_sub_le_iff hpo_fit).mp hle
  have hm_top : (bytes 0#64 bs1 ⋆ (region po n.toNat ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hld := loadVal_bytes_u64_zero_readU64LE (by omega) (by omega) hm_top
  refine ⟨readU64LE bs1 0, hld, ?_⟩
  c0_hstraight
  let Rframe : Mem 64 → Prop :=
    bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R
  have hmem_eq :
      (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) =
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ Rframe) := by
    rw [bytes_zero_split16 h16 (by omega), region_align64_split hpo_fit hpad]
    dsimp only [Rframe, fiInnerInPtr]
    ac_rfl
  have hm_in :
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ Rframe) m := by
    rwa [← hmem_eq]
  have harg_in : (0#64 : BitVec 64) + 16#64 = fiInnerInPtr := rfl
  have harg_len : BitVec.ofNat 64 bs1.length - 16#64 = BitVec.ofNat 64 (bs1.length - 16) :=
    bv64_sub16_ofNat h16 hbs_lt
  have harg_cap : n - (fiAlign64Bv po - po) =
      BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat) :=
    bv64_sub_pad_of_le hpo_fit hle
  have hpay_len : (BitVec.ofNat 64 (bs1.length - 16)).toNat = (FiHdr.payload bs1).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [FiHdr.payload, fiHdrSize]
  have hcap_nat : (BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat)).toNat =
      n.toNat - fiAlign64PadNat po.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := n.isLt; omega)]
  refine ⟨fun rs m' => BvFiPost bs1 po n rs.1 ∧
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ Rframe) m',
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · dsimp only [Arg.val]
    change Γ "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      ((0#64 : BitVec 64) + 16#64, BitVec.ofNat 64 bs1.length - 16#64,
        fiAlign64Bv po, n - (fiAlign64Bv po - po), readU64LE bs1 0, ()) m _ X
    rw [harg_in, harg_len, harg_cap]
    refine hExt _ m _ X ⟨FiHdr.payload bs1, Rframe, hpay_len, ?_, ?_⟩
    · rwa [hcap_nat]
    · intro r m' hm' h20 htriv
      rw [hcap_nat] at hm'
      exact ⟨⟨h20, fun _ _ hcond => htriv hcond⟩, hm'⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨hpost, hm'⟩
    c0_hstraight
    rw [← hmem_eq] at hm'
    exact hQ r m' hpost hm'

/-! ## 4. `ModuleOk` & `noExit` for `bvFiModOf` (Parametric & `kbPlanLinkedMod` / `kbMod`) -/

/-- Generic `ModuleOk` for `bvFiModOf M` via `moduleOk_linkEntry`, never unfolding `M`. -/
public theorem bvFiModOf_moduleOk {M : Module} {Γ : Env}
    (hM : ModuleOk Γ M) (hEx : M.exits = [])
    (hFresh : "bv_solve_fi" ∉ M.names)
    (hExtMem : bvSolveBytesExtern.sig ∈ M.sigs)
    (hSpec : ∀ xs m Q X, bvSolveBytesSpec xs m Q X →
      Γ "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ModuleOk (bvFiEnvOf M Γ) (bvFiModOf M) := by
  refine moduleOk_linkEntry hM hEx hFresh hExtMem bv_solve_fi_wf bv_solve_fi_callsOk ?_
  refine bv_solve_fi_wp _ fun xs m Q X hsp => ?_
  exact fiEntryWrapEnv_has_ext bv_solve_fi bvSolveBytesExtern bvFiSpec _ xs m Q X
    (hSpec xs m Q X hsp)

/-- Generic exit-insensitivity for `bvFiEnvOf M Γ`. -/
public theorem bvFiEnvOf_noExit {M : Module} {Γ : Env}
    (hNoExit : ∀ f as bs xs m Q X X', (f, as, bs) ∈ M.sigs →
      Γ f as bs xs m Q X → Γ f as bs xs m Q X') :
    ∀ f as bs xs m Q X X',
      bvFiEnvOf M Γ f as bs xs m Q X → bvFiEnvOf M Γ f as bs xs m Q X' := by
  have hne : bv_solve_fi.name ≠ bvSolveBytesExtern.name := by decide
  refine Env.linkUnion_noExit hNoExit ?_
  intro f as bs xs m Q X X' hsig hG
  simp only [fiEntryWrapMod, List.map_cons, List.map_nil, List.mem_singleton] at hsig
  rcases hG with ⟨has, hrs, hnm, hsp⟩ | ⟨_, _, hnm, _⟩
  · exact Or.inl ⟨has, hrs, hnm, hsp⟩
  · exact absurd (by simpa [Fn.sig] using (congrArg Prod.fst hsig).symm.trans hnm) hne

/-- Parametric closed `ModuleOk` for `bvFiModOf (bitblastPlanLinkedModOfPkg P plan)` over ANY
`P : KissatUnsatPkg` and `plan : InlPlan` (works for 421-fn, plan-inlined, and 460-fn Kissat). -/
public theorem bvPlanFiModOf_moduleOk (P : KissatUnsatPkg) (plan : InlPlan)
    (hEntry : P.entryFn = "kissat_solve_bytes")
    (hExt : P.mod.externs = []) (hEx : P.mod.exits = [])
    (hDisj : ∀ s ∈ P.mod.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name)
    (hFreshP : "bv_solve_fi" ∉ P.mod.fns.map Fn.name) :
    ModuleOk (bvFiEnvOf (bitblastPlanLinkedModOfPkg P plan) (bitblastLinkedEnvOfPkg P))
      (bvFiModOf (bitblastPlanLinkedModOfPkg P plan)) :=
  bvFiModOf_moduleOk (bitblastPlanLinkedEnv_moduleOk P plan hEntry hExt hEx hDisj) rfl
    (not_mem_bitblastPlanLinkedMod_names P plan hExt hFreshP)
    (bvSolveBytesExtern_sig_mem_plan P plan)
    (fun _ _ _ _ hsp => bitblastLinked_bvSolveBytesSpec P hsp)

/-- Parametric closed `ModuleOk` for un-inlined `bvFiModOf (bitblastLinkedModOfPkg P)`. -/
public theorem bvUninlFiModOf_moduleOk (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes")
    (hExt : P.mod.externs = []) (hEx : P.mod.exits = [])
    (hDisj : ∀ s ∈ P.mod.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name)
    (hFreshP : "bv_solve_fi" ∉ P.mod.fns.map Fn.name) :
    ModuleOk (bvFiEnvOf (bitblastLinkedModOfPkg P) (bitblastLinkedEnvOfPkg P))
      (bvFiModOf (bitblastLinkedModOfPkg P)) :=
  bvFiModOf_moduleOk (bitblastLinkedEnv_moduleOk P hEntry hExt hEx hDisj) rfl
    (not_mem_bitblastLinkedMod_names P hFreshP)
    (bvSolveBytesExtern_sig_mem_linked P)
    (fun _ _ _ _ hsp => bitblastLinked_bvSolveBytesSpec P hsp)

/-- Closed `ModuleOk` for `bvFiModOf (kbPlanLinkedMod pkg)` (`486` fns, `0` externs, `0` exits)
matching `KLinked.kbMod` without unfolding the 485-fn module. -/
public theorem kbPlanFiMod_moduleOk (pkg : KissatUnsatPkg)
    (hEntry : pkg.entryFn = "kissat_solve_bytes") (hmod : pkg.mod = kissatModule) :
    ModuleOk (bvFiEnvOf (kbPlanLinkedMod pkg) (kbPlanLinkedEnv pkg))
      (bvFiModOf (kbPlanLinkedMod pkg)) := by
  have hExt : pkg.mod.externs = [] := by rw [hmod]; rfl
  have hFreshP : "bv_solve_fi" ∉ pkg.mod.fns.map Fn.name := by
    rw [hmod, ← fullSpecs_names]
    exact not_mem_of_elem_false fullSpecs_no_bv_fi
  exact bvFiModOf_moduleOk (kbPlanLinked_moduleOk pkg hEntry hmod) rfl
    (not_mem_bitblastPlanLinkedMod_names pkg fullPlan hExt hFreshP)
    (bvSolveBytesExtern_sig_mem_plan pkg fullPlan)
    (fun _ _ _ _ hsp => bitblastLinked_bvSolveBytesSpec pkg hsp)

/-- Concrete closed `ModuleOk` for `bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)`
(definitionally equal to `bvFiModOf kbMod` on both ISAs, arch-free). -/
public theorem kbFiMod_moduleOk :
    ModuleOk (bvFiEnvOf (kbPlanLinkedMod kissatUnsatPkg) (kbPlanLinkedEnv kissatUnsatPkg))
      (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) :=
  kbPlanFiMod_moduleOk kissatUnsatPkg rfl rfl

/-- Exit-insensitivity for `bvFiEnvOf (kbPlanLinkedMod pkg) (kbPlanLinkedEnv pkg)`. -/
public theorem kbPlanFiEnv_noExit (pkg : KissatUnsatPkg) :
    ∀ f as bs xs m Q X X',
      bvFiEnvOf (kbPlanLinkedMod pkg) (kbPlanLinkedEnv pkg) f as bs xs m Q X →
      bvFiEnvOf (kbPlanLinkedMod pkg) (kbPlanLinkedEnv pkg) f as bs xs m Q X' :=
  bvFiEnvOf_noExit
    (fun f as bs xs m Q X X' _ h => bitblastLinkedEnv_noExit pkg f as bs xs m Q X X' h)

/-! ## 5. Canonical `FI6`-Ready Base-0 `Func.wp` & Level-A `detOutcome` Corollaries -/

private theorem bvFiSpec_of_base0 (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    bvFiSpec (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => BvFiBase0Post bs1 bs2 n r.1 m') (fun _ _ _ _ => False) := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  refine ⟨bs1, bytes (fiPtr2 bs1.length) bs2, rfl, rfl, by omega,
    fiCanon_po_n_fit hfit, ?_, ?_⟩
  · rw [hn]; exact sep_cast hm (by ac_rfl)
  · intro r m' hpost hm'
    rw [hn] at hm'
    exact ⟨hpost, sep_cast hm' (by ac_rfl)⟩

/-- Parametric canonical `FI6`-ready base-0 `Func.wp` for `bv_solve_fi` over any `(M, Γ)`. -/
public theorem bv_solve_fi_base0_wp_of {M : Module} {Γ : Env}
    (hM : ModuleOk Γ M) (hEx : M.exits = [])
    (hFresh : "bv_solve_fi" ∉ M.names)
    (hExtMem : bvSolveBytesExtern.sig ∈ M.sigs)
    (hSpec : ∀ xs m Q X, bvSolveBytesSpec xs m Q X →
      Γ "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Func.wp (Env.ofModule (bvFiModOf M) (bvFiEnvOf M Γ))
      bv_solve_fi.body
      (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => BvFiBase0Post bs1 bs2 n r.1 m')
      (fun _ _ _ _ => False) := by
  have hOk := bvFiModOf_moduleOk hM hEx hFresh hExtMem hSpec
  have hMem := bvFiModOf_entry_mem M
  exact hOk.ofModule.wp_mem hMem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hMem),
      linkEntryEnv_entry (bvFiSpec_of_base0 bs1 bs2 n hfit)⟩

/-- Parametric Level-A operational determinism corollary at base-0 over any closed `(M, Γ)`. -/
public theorem bv_solve_fi_base0_detOutcome_of {M : Module} {Γ : Env}
    (hM : ModuleOk Γ M) (hExt : M.externs = []) (hEx : M.exits = [])
    (hFresh : "bv_solve_fi" ∉ M.names)
    (hExtMem : bvSolveBytesExtern.sig ∈ M.sigs)
    (hSpec : ∀ xs m Q X, bvSolveBytesSpec xs m Q X →
      Γ "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome (bvFiModOf M) bv_solve_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    BvFiBase0Post bs1 bs2 n out.1.1 out.2 ∧
      ∃ fuel, interpFn (bvFiModOf M) fuel bv_solve_fi
        (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) =
        .ok out.1 out.2 :=
  detOutcome_spec (bvFiModOf_moduleOk hM hEx hFresh hExtMem hSpec) hExt
    (bvFiModOf_entry_mem M)
    (linkEntryEnv_entry (bvFiSpec_of_base0 bs1 bs2 n hfit))

/-- Canonical base-0 `Func.wp` for `bv_solve_fi` over `kbPlanLinkedMod pkg`. -/
public theorem bv_solve_fi_base0_wp_pkg (pkg : KissatUnsatPkg)
    (hEntry : pkg.entryFn = "kissat_solve_bytes") (hmod : pkg.mod = kissatModule)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Func.wp
      (Env.ofModule (bvFiModOf (kbPlanLinkedMod pkg))
        (bvFiEnvOf (kbPlanLinkedMod pkg) (kbPlanLinkedEnv pkg)))
      bv_solve_fi.body
      (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => BvFiBase0Post bs1 bs2 n r.1 m')
      (fun _ _ _ _ => False) := by
  have hOk := kbPlanFiMod_moduleOk pkg hEntry hmod
  have hMem := bvFiModOf_entry_mem (kbPlanLinkedMod pkg)
  exact hOk.ofModule.wp_mem hMem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hMem),
      linkEntryEnv_entry (bvFiSpec_of_base0 bs1 bs2 n hfit)⟩

/-- Level-A operational determinism corollary at base-0 over `kbPlanLinkedMod pkg`. -/
public theorem bv_solve_fi_base0_detOutcome_pkg (pkg : KissatUnsatPkg)
    (hEntry : pkg.entryFn = "kissat_solve_bytes") (hmod : pkg.mod = kissatModule)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome (bvFiModOf (kbPlanLinkedMod pkg)) bv_solve_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    BvFiBase0Post bs1 bs2 n out.1.1 out.2 ∧
      ∃ fuel, interpFn (bvFiModOf (kbPlanLinkedMod pkg)) fuel bv_solve_fi
        (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) =
        .ok out.1 out.2 :=
  detOutcome_spec (kbPlanFiMod_moduleOk pkg hEntry hmod) rfl
    (bvFiModOf_entry_mem (kbPlanLinkedMod pkg))
    (linkEntryEnv_entry (bvFiSpec_of_base0 bs1 bs2 n hfit))

/-- Concrete canonical `FI6`-ready base-0 `Func.wp` for `bv_solve_fi` over
`bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)` (`= bvFiModOf kbMod`), assuming only `hfit`:
proves `rc = 20 → BVLogicalExpr.Unsat`, trivial-UNSAT liveness, and restored 3-buffer footprint. -/
public theorem bv_solve_fi_base0_wp (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Func.wp
      (Env.ofModule (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg))
        (bvFiEnvOf (kbPlanLinkedMod kissatUnsatPkg) (kbPlanLinkedEnv kissatUnsatPkg)))
      bv_solve_fi.body
      (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => BvFiBase0Post bs1 bs2 n r.1 m')
      (fun _ _ _ _ => False) :=
  bv_solve_fi_base0_wp_pkg kissatUnsatPkg rfl rfl bs1 bs2 n hfit

/-- Concrete Level-A operational determinism corollary at base-0 for
`bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)` (`= bvFiModOf kbMod`), assuming only `hfit`:
`rc = 20 → BVLogicalExpr.Unsat`, restored 3-buffer footprint, and finite-fuel termination. -/
public theorem bv_solve_fi_base0_detOutcome (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) bv_solve_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    BvFiBase0Post bs1 bs2 n out.1.1 out.2 ∧
      ∃ fuel, interpFn (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) fuel bv_solve_fi
        (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) =
        .ok out.1 out.2 :=
  bv_solve_fi_base0_detOutcome_pkg kissatUnsatPkg rfl rfl bs1 bs2 n hfit

end LeanQbe.T.Examples.FastInterp
