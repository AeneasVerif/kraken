/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.CecFi
public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.Det.Frame
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Native.CecFrontDoorProc
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# CEC v2 & Front-Door FastInterp Base-0 Wrapper Proofs (`FastInterp.CecFiLemmas`)

Proofs for `FastInterp.CecFi` (`0` definitions, `<= std3` axioms, parametric over
`cecLinkedModOf K`, `cecPlanLinkedMod`, and `cecFdMod` — NEVER unfolds the 523/544-fn modules):
1. Structural facts: `cec_check_fi_{sig,wf,callsOk}`, `cec_fd_check_fi_{sig,wf,callsOk}`,
   `cecFiWrapMod_checkAcyclic`, `cecFdFiWrapMod_checkAcyclic`, `fiAlign64Bv_mod8`.
2. `cec_check_fi_wp`, `cecFiModOf_moduleOk` (parametric over any `K`), `cecPlanFiMod_moduleOk`,
   `cec_check_fi_base0_wp`, `cec_check_fi_base0_detOutcome` (`20 → MiterEquiv`,
   `10 → MiterNonEquiv`).
3. `cec_fd_check_fi_wp`, `cecFdFiMod_moduleOk`, `cec_fd_check_fi_base0_wp`,
   `cec_fd_check_fi_base0_detOutcome` (`20 → FdStepEquiv` / `TraceEquiv`,
   `10 → FdStepSat` / `MiterNonEquiv`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Native.CecFrontDoorProc

/-! ## 1. Well-Formedness, Signatures, Alignment & Structural Facts -/

public theorem cec_check_fi_sig :
    cec_check_fi.name = "cec_check_fi" ∧
    cec_check_fi.as = [i64, i64, i64, i64, i64, i64] ∧
    cec_check_fi.rs = [i64] :=
  ⟨rfl, rfl, rfl⟩

public theorem cec_check_fi_wf : cec_check_fi.Wf := by
  change Func.Wf cec_check_fi_body
  c0_wf_reify

public theorem cec_check_fi_callsOk :
    cec_check_fi.callsOk [cecCheckBytesExtern.sig] [] := by
  simp [Fn.callsOk, cec_check_fi, cec_check_fi_body, Expr.callsOk,
    cecCheckBytesExtern, Extern.sig]

public theorem cecFiWrapMod_checkAcyclic : cecFiWrapMod.checkAcyclic = true := by
  c0_kernel_rfl

public theorem cec_fd_check_fi_sig :
    cec_fd_check_fi.name = "cec_fd_check_fi" ∧
    cec_fd_check_fi.as = [i64, i64, i64, i64, i64, i64] ∧
    cec_fd_check_fi.rs = [i64] :=
  ⟨rfl, rfl, rfl⟩

public theorem cec_fd_check_fi_wf : cec_fd_check_fi.Wf := by
  change Func.Wf cec_fd_check_fi_body
  c0_wf_reify

public theorem cec_fd_check_fi_callsOk :
    cec_fd_check_fi.callsOk [cecFdCheckBytesExtern.sig] [] := by
  simp [Fn.callsOk, cec_fd_check_fi, cec_fd_check_fi_body, Expr.callsOk,
    cecFdCheckBytesExtern, Extern.sig]

public theorem cecFdFiWrapMod_checkAcyclic : cecFdFiWrapMod.checkAcyclic = true := by
  c0_kernel_rfl

/-- `fiAlign64Bv po` is 8-byte aligned, satisfying `cec_init_ctx`'s strict `(work & 7) == 0`. -/
public theorem fiAlign64Bv_mod8 (po : BitVec 64) : (fiAlign64Bv po).toNat % 8 = 0 := by
  have h64 := fiAlign64Bv_mod64 po
  omega

public theorem cecFiModOf_externs (M : Module) : (cecFiModOf M).externs = M.externs := rfl
public theorem cecFiModOf_exits (M : Module) : (cecFiModOf M).exits = [] := rfl
public theorem cecFiModOf_entry_mem (M : Module) : cec_check_fi ∈ (cecFiModOf M).fns :=
  entry_mem_linkEntry M cec_check_fi cecCheckBytesExtern

public theorem cecFdFiModOf_externs (M : Module) : (cecFdFiModOf M).externs = M.externs := rfl
public theorem cecFdFiModOf_exits (M : Module) : (cecFdFiModOf M).exits = [] := rfl
public theorem cecFdFiModOf_entry_mem (M : Module) : cec_fd_check_fi ∈ (cecFdFiModOf M).fns :=
  entry_mem_linkEntry M cec_fd_check_fi cecFdCheckBytesExtern

/-! ## 2. Arithmetic & Name-Freshness Helpers (Opaque Over 523/544-Fn Modules) -/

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

private theorem names_eq_of_fnSigs_eq {K : Module}
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig) :
    K.fns.map Fn.name = kissatModule.fns.map Fn.name := by
  have := congrArg (List.map Prod.fst) hSigs
  simpa [List.map_map, Function.comp_def, Fn.sig] using this

private theorem inlinePlan_kissat_sigs :
    (kissatModule.inlinePlan fullPlan).fns.map Fn.sig = kissatModule.fns.map Fn.sig := by
  have hs := Module.inlinePlan_sigs kissatModule fullPlan
  simp only [Module.sigs, Module.inlinePlan, kissatModule, List.map_nil, List.append_nil] at hs
  exact hs

private theorem fullSpecs_no_cec_fi : !(fullSpecs.map SpecEntry.name).elem "cec_check_fi" = true :=
  by t_kernel_rfl
private theorem fullSpecs_no_cec_fd_fi :
    !(fullSpecs.map SpecEntry.name).elem "cec_fd_check_fi" = true := by t_kernel_rfl
private theorem bbCore_no_cec_fi : !(bbCoreModule.fns.map Fn.name).elem "cec_check_fi" = true :=
  by t_kernel_rfl
private theorem bbCore_no_cec_fd_fi :
    !(bbCoreModule.fns.map Fn.name).elem "cec_fd_check_fi" = true := by t_kernel_rfl
private theorem cecCore_no_cec_fi : !(cecCoreModule.fns.map Fn.name).elem "cec_check_fi" = true :=
  by t_kernel_rfl
private theorem cecCore_no_cec_fd_fi :
    !(cecCoreModule.fns.map Fn.name).elem "cec_fd_check_fi" = true := by t_kernel_rfl
private theorem fdPair_no_cec_fd_fi :
    !(cecFrontDoorPairModule.fns.map Fn.name).elem "cec_fd_check_fi" = true := by t_kernel_rfl

private theorem not_mem_of_elem_false {xs : List String} {s : String} (h : !xs.elem s = true) :
    s ∉ xs := by
  intro hm; rw [List.elem_eq_true_of_mem hm] at h; cases h

private theorem not_mem_cecLinkedModOf_names {K : Module}
    (hExt : K.externs = []) (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig)
    {s : String} (hK : s ∉ fullSpecs.map SpecEntry.name)
    (hB : s ∉ bbCoreModule.fns.map Fn.name) (hC : s ∉ cecCoreModule.fns.map Fn.name) :
    s ∉ (cecLinkedModOf K).names := by
  have hNames := names_eq_of_fnSigs_eq hSigs
  intro hm
  simp only [cecLinkedModOf, cecKbCoreModOf, Module.link, Module.names, hExt,
    List.map_nil, List.append_nil, List.map_append, hNames, ← fullSpecs_names,
    List.mem_append] at hm
  rcases hm with (h1 | h2) | h3
  · exact hK h1
  · exact hB h2
  · exact hC h3

/-! ## 3. Core WP & `ModuleOk` for `cec_check_fi` (Parametric & `cecPlanLinkedMod`) -/

/-- WP soundness for `cec_check_fi` against any environment providing `cecCheckBytesSpec`
on `"cec_check_bytes"`. -/
public theorem cec_check_fi_wp (Γ : Env)
    (hExt : ∀ xs m Q X,
      cecCheckBytesSpec xs m Q X →
      Γ "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, cecFiSpec xs m Q X → Func.wp Γ cec_check_fi.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X
    ⟨bs1, bs2, R, rfl, rfl, rfl, hbs1_lt, hbs2_lt, hpo_fit, hm, hQ⟩
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt]
  have hlen2 : (BitVec.ofNat 64 bs2.length).toNat = bs2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs2_lt]
  have hzero : CecFiPost bs1 0#64 :=
    ⟨Or.inr (Or.inr rfl), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  change Func.wp Γ cec_check_fi_body _ m Q X
  unfold Func.wp cec_check_fi_body
  c0_hstraight
  refine wp_jnz_iff (bs1.length < 16)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, hlen1]; rfl)
    (fun _ => by c0_hstraight; exact hQ 0#64 m hzero hm) ?_
  intro hge16
  have h16 : 16 ≤ bs1.length := by omega
  c0_hstraight
  refine wp_jnz_iff (n.toNat < (fiAlign64Bv po - po).toNat)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq]; rfl)
    (fun _ => by c0_hstraight; exact hQ 0#64 m hzero hm) ?_
  intro hle_raw
  have hle : (fiAlign64Bv po - po).toNat ≤ n.toNat := by omega
  have hpad : fiAlign64PadNat po.toNat ≤ n.toNat := (fiAlign64Bv_sub_le_iff hpo_fit).mp hle
  let Rframe : Mem 64 → Prop :=
    bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R
  have hmem_eq :
      (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) =
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ Rframe) := by
    rw [bytes_zero_split16 h16 (by omega), region_align64_split hpo_fit hpad]
    dsimp only [Rframe, fiInnerInPtr]
    ac_rfl
  have hm_in :
      (region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆
        (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆ Rframe)) m :=
    sep_cast (hmem_eq ▸ hm) (by ac_rfl)
  obtain ⟨workBs, hworkBs_len, hm_work⟩ := region_sep_elim hm_in
  have hpay_len_nat : (FiHdr.payload bs1).length = bs1.length - 16 := by
    simp [FiHdr.payload, fiHdrSize]
  have hm_bm :
      (bytesMem fiInnerInPtr (FiHdr.payload bs1) ⋆ bytesMem p2 bs2 ⋆
        bytesMem (fiAlign64Bv po) workBs ⋆ Rframe) m := by
    rw [bytesMem_eq_bytes fiInnerInPtr _ (by omega), bytesMem_eq_bytes p2 _ (by omega),
      bytesMem_eq_bytes (fiAlign64Bv po) workBs (by have := n.isLt; omega)]
    have hm_work' : (bytes (fiAlign64Bv po) workBs ⋆
        (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆ Rframe)) m := hm_work
    exact sep_cast hm_work' (by ac_rfl)
  have harg_in : (0#64 : BitVec 64) + 16#64 = fiInnerInPtr := rfl
  have harg_len1 : BitVec.ofNat 64 bs1.length - 16#64 = BitVec.ofNat 64 (bs1.length - 16) :=
    bv64_sub16_ofNat h16 hbs1_lt
  have harg_cap : n - (fiAlign64Bv po - po) =
      BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat) :=
    bv64_sub_pad_of_le hpo_fit hle
  have hpay_len : (FiHdr.payload bs1).length = (BitVec.ofNat 64 (bs1.length - 16)).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hpay_len_nat]
  have hcap_nat : (BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat)).toNat =
      n.toNat - fiAlign64PadNat po.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := n.isLt; omega)]
  refine ⟨fun rs m' => CecFiPost bs1 rs.1 ∧
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ Rframe) m',
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · dsimp only [Arg.val]
    change Γ "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      ((0#64 : BitVec 64) + 16#64, BitVec.ofNat 64 bs1.length - 16#64,
        p2, BitVec.ofNat 64 bs2.length, fiAlign64Bv po, n - (fiAlign64Bv po - po), ()) m _ X
    rw [harg_in, harg_len1, harg_cap]
    refine hExt _ m _ X
      ⟨FiHdr.payload bs1, bs2, workBs, Rframe, hpay_len, hlen2.symm, by rw [hcap_nat, hworkBs_len],
        hm_bm, ?_⟩
    intro res workBs' m' hwl hdom h20 h10 hm'
    rw [hcap_nat] at hwl
    rw [bytesMem_eq_bytes fiInnerInPtr _ (by omega), bytesMem_eq_bytes p2 _ (by omega),
      bytesMem_eq_bytes (fiAlign64Bv po) workBs' (by have := n.isLt; omega)] at hm'
    have hm'_reg :
        (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
          region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ Rframe) m' := by
      have hm_rot : (bytes (fiAlign64Bv po) workBs' ⋆
          (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆ Rframe)) m' :=
        sep_cast hm' (by ac_rfl)
      have hm_r := sep_mono (fun _ hb => by
        have hr := bytes_to_region hb; rwa [hwl] at hr) hm_rot
      exact sep_cast hm_r (by ac_rfl)
    exact ⟨⟨hdom, h20, h10⟩, hm'_reg⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨hpost, hm'⟩
    c0_hstraight
    rw [← hmem_eq] at hm'
    exact hQ r m' hpost hm'

/-- Parametric closed `ModuleOk` for `cecFiModOf (cecLinkedModOf K)` via `moduleOk_linkEntry`,
never unfolding `K` or the 523-fn linked module. -/
public theorem cecFiModOf_moduleOk (K : Module)
    (hOk : ModuleOk fullEnv K) (hExt : K.externs = []) (hEx : K.exits = [])
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig) :
    ModuleOk (cecFiEnvOf (cecLinkedModOf K) (cecLinkedEnvOf K))
      (cecFiModOf (cecLinkedModOf K)) := by
  have hFresh : "cec_check_fi" ∉ (cecLinkedModOf K).names :=
    not_mem_cecLinkedModOf_names hExt hSigs
      (not_mem_of_elem_false fullSpecs_no_cec_fi)
      (not_mem_of_elem_false bbCore_no_cec_fi)
      (not_mem_of_elem_false cecCore_no_cec_fi)
  have hExtMem : cecCheckBytesExtern.sig ∈ (cecLinkedModOf K).sigs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨cecCheckBytesFn, cecCheckBytesFn_mem_linked K, rfl⟩)
  refine moduleOk_linkEntry (cecLinked_moduleOk K hOk hExt hEx hSigs) rfl hFresh hExtMem
    cec_check_fi_wf cec_check_fi_callsOk ?_
  refine cec_check_fi_wp _ fun xs m Q X hsp => ?_
  exact fiEntryWrapEnv_has_ext cec_check_fi cecCheckBytesExtern cecFiSpec _ xs m Q X
    (cecLinkedEnvOf_cecCheckBytesSpec K hsp)

/-- Closed `ModuleOk` for `cecFiModOf cecPlanLinkedMod` (`524` fns, `0` externs, `0` exits). -/
public theorem cecPlanFiMod_moduleOk :
    ModuleOk (cecFiEnvOf cecPlanLinkedMod cecPlanLinkedEnv) (cecFiModOf cecPlanLinkedMod) :=
  cecFiModOf_moduleOk (kissatModule.inlinePlan fullPlan)
    (Module.inlinePlan_ok fullPlan full_moduleOk) rfl rfl inlinePlan_kissat_sigs

/-- Closed `ModuleOk` for un-inlined `cecFiModOf cecLinkedMod`. -/
public theorem cecUninlFiMod_moduleOk :
    ModuleOk (cecFiEnvOf cecLinkedMod cecLinkedEnv) (cecFiModOf cecLinkedMod) :=
  cecFiModOf_moduleOk kissatModule full_moduleOk rfl rfl rfl

/-- Exit-insensitivity of `cecFiEnvOf (cecLinkedModOf K) (cecLinkedEnvOf K)`. -/
public theorem cecFiEnvOf_noExit (K : Module) :
    ∀ f as bs xs m Q X X',
      cecFiEnvOf (cecLinkedModOf K) (cecLinkedEnvOf K) f as bs xs m Q X →
      cecFiEnvOf (cecLinkedModOf K) (cecLinkedEnvOf K) f as bs xs m Q X' := by
  have hne : cec_check_fi.name ≠ cecCheckBytesExtern.name := by decide
  refine Env.linkUnion_noExit
    (fun f as bs xs m Q X X' _ h => cecLinkedEnvOf_noExit K f as bs xs m Q X X' h) ?_
  intro f as bs xs m Q X X' hsig hG
  simp only [fiEntryWrapMod, List.map_cons, List.map_nil, List.mem_singleton] at hsig
  rcases hG with ⟨has, hrs, hnm, hsp⟩ | ⟨_, _, hnm, _⟩
  · exact Or.inl ⟨has, hrs, hnm, hsp⟩
  · exact absurd (by simpa [Fn.sig] using (congrArg Prod.fst hsig).symm.trans hnm) hne

private theorem cecFiSpec_of_base0 (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    cecFiSpec (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => CecFiBase0Post bs1 bs2 n r.1 m') (fun _ _ _ _ => False) := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  refine ⟨bs1, bs2, emp, rfl, rfl, rfl, by omega, by omega, fiCanon_po_n_fit hfit, ?_, ?_⟩
  · rw [hn, Std.ExtHashMap.sep_emp]; exact hm
  · intro r m' hpost hm'
    rw [hn, Std.ExtHashMap.sep_emp] at hm'
    exact ⟨hpost, hm'⟩

/-- Parametric canonical `FI6`-ready base-0 `Func.wp` for `cec_check_fi` over any closed `K`. -/
public theorem cec_check_fi_base0_wp_of (K : Module)
    (hOk : ModuleOk fullEnv K) (hExt : K.externs = []) (hEx : K.exits = [])
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Func.wp
      (Env.ofModule (cecFiModOf (cecLinkedModOf K))
        (cecFiEnvOf (cecLinkedModOf K) (cecLinkedEnvOf K)))
      cec_check_fi.body
      (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => CecFiBase0Post bs1 bs2 n r.1 m')
      (fun _ _ _ _ => False) := by
  have hModOk := cecFiModOf_moduleOk K hOk hExt hEx hSigs
  have hMem := cecFiModOf_entry_mem (cecLinkedModOf K)
  exact hModOk.ofModule.wp_mem hMem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hMem),
      linkEntryEnv_entry (cecFiSpec_of_base0 bs1 bs2 n hfit)⟩

/-- Canonical `FI6`-ready base-0 `Func.wp` for `cec_check_fi` over `cecPlanLinkedMod`:
proves `rc ∈ {20, 10, 0}`, `20 → MiterEquiv`, `10 → MiterNonEquiv`, and restored memory. -/
public theorem cec_check_fi_base0_wp (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Func.wp
      (Env.ofModule (cecFiModOf cecPlanLinkedMod)
        (cecFiEnvOf cecPlanLinkedMod cecPlanLinkedEnv))
      cec_check_fi.body
      (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => CecFiBase0Post bs1 bs2 n r.1 m')
      (fun _ _ _ _ => False) :=
  cec_check_fi_base0_wp_of (kissatModule.inlinePlan fullPlan)
    (Module.inlinePlan_ok fullPlan full_moduleOk) rfl rfl inlinePlan_kissat_sigs bs1 bs2 n hfit

/-- Level-A operational determinism corollary at base-0 for `cecFiModOf cecPlanLinkedMod`. -/
public theorem cec_check_fi_base0_detOutcome (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome (cecFiModOf cecPlanLinkedMod) cec_check_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    CecFiBase0Post bs1 bs2 n out.1.1 out.2 ∧
      ∃ fuel, interpFn (cecFiModOf cecPlanLinkedMod) fuel cec_check_fi
        (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) =
        .ok out.1 out.2 :=
  detOutcome_spec cecPlanFiMod_moduleOk rfl (cecFiModOf_entry_mem cecPlanLinkedMod)
    (linkEntryEnv_entry (cecFiSpec_of_base0 bs1 bs2 n hfit))

/-! ## 4. Core WP & `ModuleOk` for `cec_fd_check_fi` (Over `cecFdMod`) -/

/-- WP soundness for `cec_fd_check_fi` (16-byte lead forwarding) against any environment
providing `cecFdCheckBytesSpec` on `"cec_fd_check_bytes"`. -/
public theorem cec_fd_check_fi_wp (Γ : Env)
    (hExt : ∀ xs m Q X,
      cecFdCheckBytesSpec xs m Q X →
      Γ "cec_fd_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X,
      cecFdFiSpecOf
        (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
          FdStepEquiv a0 a1 rmBs)
        (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
          FdStepSat a0 a1 rmBs)
        xs m Q X →
      Func.wp Γ cec_fd_check_fi.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X
    ⟨bs1, bs2, R, rfl, rfl, rfl, hbs1_lt, hp2_fit, hpo_fit, hm, hQ⟩
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt]
  have hlen2 : (BitVec.ofNat 64 bs2.length).toNat = bs2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hzero : CecFdFiPostOf
      (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
        FdStepEquiv a0 a1 rmBs)
      (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
        FdStepSat a0 a1 rmBs)
      bs1 0#64 :=
    ⟨Or.inr (Or.inr rfl), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  change Func.wp Γ cec_fd_check_fi_body _ m Q X
  unfold Func.wp cec_fd_check_fi_body
  c0_hstraight
  refine wp_jnz_iff (bs1.length < 16)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, hlen1]; rfl)
    (fun _ => by c0_hstraight; exact hQ 0#64 m hzero) ?_
  intro hge16
  have h16 : 16 ≤ bs1.length := by omega
  c0_hstraight
  have hpay_len_nat : (FiHdr.payload bs1).length = bs1.length - 16 := by
    simp [FiHdr.payload, fiHdrSize]
  have harg_in : (0#64 : BitVec 64) + 16#64 = fiInnerInPtr := rfl
  have harg_len1 : BitVec.ofNat 64 bs1.length - 16#64 = BitVec.ofNat 64 (bs1.length - 16) :=
    bv64_sub16_ofNat h16 hbs1_lt
  have hpay_len : (BitVec.ofNat 64 (bs1.length - 16)).toNat = (FiHdr.payload bs1).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hpay_len_nat]
  have hin_fit : fiInnerInPtr.toNat + (FiHdr.payload bs1).length < 2 ^ 64 := by
    rw [hpay_len_nat]; change 16 + (bs1.length - 16) < 2 ^ 64; omega
  have hm_bm :
      (bytesMem fiInnerInPtr (FiHdr.payload bs1) ⋆ bytesMem p2 bs2 ⋆
        bytesMem po (List.replicate n.toNat 0) ⋆ (bytes 0#64 (bs1.take 16) ⋆ R)) m := by
    rw [bytes_zero_split16 h16 (by omega)] at hm
    rw [bytesMem_eq_bytes fiInnerInPtr _ (by omega), bytesMem_eq_bytes p2 _ (by omega),
      bytesMem_eq_bytes po _ (by rw [List.length_replicate]; have := n.isLt; omega)]
    unfold fiInnerInPtr
    exact sep_cast hm (by ac_rfl)
  refine ⟨fun rs m' => CecFdFiPostOf
      (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
        FdStepEquiv a0 a1 rmBs)
      (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
        FdStepSat a0 a1 rmBs)
      bs1 rs.1,
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · dsimp only [Arg.val]
    change Γ "cec_fd_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      ((0#64 : BitVec 64) + 16#64, BitVec.ofNat 64 bs1.length - 16#64,
        p2, BitVec.ofNat 64 bs2.length, po, n, ()) m _ X
    rw [harg_in, harg_len1]
    refine hExt _ m _ X
      ⟨FiHdr.payload bs1, bs2, List.replicate n.toNat 0, bytes 0#64 (bs1.take 16) ⋆ R,
        hpay_len, hlen2, by rw [List.length_replicate], hin_fit, hp2_fit,
        by rw [List.length_replicate]; exact hpo_fit, rfl, hm_bm, ?_⟩
    intro res _ hdom h20 h10
    exact ⟨hdom, h20, h10⟩
  · rintro ⟨r, ⟨⟩⟩ m' hpost
    c0_hstraight
    exact hQ r m' hpost

private theorem cec_fd_check_fi_fresh : "cec_fd_check_fi" ∉ cecFdMod.names := by
  have hPlan : "cec_fd_check_fi" ∉ cecPlanLinkedMod.names :=
    not_mem_cecLinkedModOf_names rfl inlinePlan_kissat_sigs
      (not_mem_of_elem_false fullSpecs_no_cec_fd_fi)
      (not_mem_of_elem_false bbCore_no_cec_fd_fi)
      (not_mem_of_elem_false cecCore_no_cec_fd_fi)
  have hPair : "cec_fd_check_fi" ∉ cecFrontDoorPairModule.fns.map Fn.name :=
    not_mem_of_elem_false fdPair_no_cec_fd_fi
  intro hm
  simp only [cecFdMod, cecFrontDoorLinkedMod, cecFdWrapMod, Module.link, Module.names,
    List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hm
  rcases hm with ((h1 | h2) | h3) | h4
  · exact hPlan (List.mem_append_left _ h1)
  · exact hPair h2
  · exact absurd h3 (by decide)
  · exact hPlan (List.mem_append_right _ h4)

private theorem cecFdCheckBytesExtern_mem_sigs :
    cecFdCheckBytesExtern.sig ∈ cecFdMod.sigs := by
  have hmem : cecFdCheckBytesFn ∈ cecFdMod.fns :=
    List.mem_append_right _ List.mem_cons_self
  exact List.mem_append_left _ (List.mem_map.mpr ⟨cecFdCheckBytesFn, hmem, rfl⟩)

/-- Closed `ModuleOk` for `cecFdFiModOf cecFdMod` (`545` fns, `0` externs, `0` exits) via
`moduleOk_linkEntry`, never unfolding `cecFdMod`. -/
public theorem cecFdFiMod_moduleOk :
    ModuleOk
      (cecFdFiEnvOf cecFdMod cecFdEnv
        (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
          FdStepEquiv a0 a1 rmBs)
        (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
          FdStepSat a0 a1 rmBs))
      (cecFdFiModOf cecFdMod) := by
  refine moduleOk_linkEntry cecFdMod_ok rfl cec_fd_check_fi_fresh
    cecFdCheckBytesExtern_mem_sigs cec_fd_check_fi_wf cec_fd_check_fi_callsOk ?_
  refine cec_fd_check_fi_wp _ fun xs m Q X hsp => ?_
  exact fiEntryWrapEnv_has_ext cec_fd_check_fi cecFdCheckBytesExtern _ _ xs m Q X
    (Env.linkUnion_inr (List.mem_map_of_mem List.mem_cons_self) hsp)

/-- Exit-insensitivity of `cecFdEnv`. -/
public theorem cecFdEnv_noExit :
    ∀ f as bs xs m Q X X',
      cecFdEnv f as bs xs m Q X → cecFdEnv f as bs xs m Q X' := by
  refine Env.linkUnion_noExit
    (fun f as bs xs m Q X X' _ h => cecFrontDoorLinkedEnv_noExit f as bs xs m Q X X' h) ?_
  intro f as bs xs m Q X X' hsig hG
  simp only [cecFdWrapMod, List.map_cons, List.map_nil, List.mem_singleton] at hsig
  have hfeq : f = "cec_fd_check_bytes" ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i64] := by
    simpa [Fn.sig, cecFdCheckBytesFn] using hsig
  rcases hfeq with ⟨rfl, rfl, rfl⟩
  exact hG

/-- Exit-insensitivity of the linked `cec_fd_check_fi` environment on `cecFdMod`. -/
public theorem cecFdFiEnv_noExit (Acc Sat : List UInt8 → Prop) :
    ∀ f as bs xs m Q X X',
      cecFdFiEnvOf cecFdMod cecFdEnv Acc Sat f as bs xs m Q X →
      cecFdFiEnvOf cecFdMod cecFdEnv Acc Sat f as bs xs m Q X' := by
  have hne : cec_fd_check_fi.name ≠ cecFdCheckBytesExtern.name := by decide
  refine Env.linkUnion_noExit (fun f as bs xs m Q X X' _ h => cecFdEnv_noExit f as bs xs m Q X X' h)
    ?_
  intro f as bs xs m Q X X' hsig hG
  simp only [fiEntryWrapMod, List.map_cons, List.map_nil, List.mem_singleton] at hsig
  rcases hG with ⟨has, hrs, hnm, hsp⟩ | ⟨_, _, hnm, _⟩
  · exact Or.inl ⟨has, hrs, hnm, hsp⟩
  · exact absurd (by simpa [Fn.sig] using (congrArg Prod.fst hsig).symm.trans hnm) hne

private theorem cecFdFiSpec_of_base0 (Acc Sat : List UInt8 → Prop)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    cecFdFiSpecOf Acc Sat (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r _ => CecFdFiPostOf Acc Sat bs1 r.1) (fun _ _ _ _ => False) := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hp2_fit : (fiPtr2 bs1.length).toNat + bs2.length < 2 ^ 64 := by
    unfold fiPtr2; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hm : (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
      bytes (fiPtrOut bs1.length bs2.length) (List.replicate n 0))
      ((fiInitBytes bs1 bs2 n).At 0#64) := by
    rw [← fiInitMem_split (by omega)]
  refine ⟨bs1, bs2, emp, rfl, rfl, rfl, by omega, hp2_fit, fiCanon_po_n_fit hfit, ?_, ?_⟩
  · rw [hn, Std.ExtHashMap.sep_emp]; exact hm
  · intro r _ hpost; exact hpost

/-- Canonical `FI6`-ready base-0 `Func.wp` for `cec_fd_check_fi` over `cecFdMod`:
proves `rc ∈ {20, 10, 0}`, `20 → FdStepEquiv` (`TraceEquiv`), and
`10 → FdStepSat` (`MiterNonEquiv`). -/
public theorem cec_fd_check_fi_base0_wp (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Func.wp
      (Env.ofModule (cecFdFiModOf cecFdMod)
        (cecFdFiEnvOf cecFdMod cecFdEnv
          (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
            FdStepEquiv a0 a1 rmBs)
          (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
            FdStepSat a0 a1 rmBs)))
      cec_fd_check_fi.body
      (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r _ => CecFdFiPostOf
        (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
          FdStepEquiv a0 a1 rmBs)
        (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
          FdStepSat a0 a1 rmBs)
        bs1 r.1)
      (fun _ _ _ _ => False) :=
  cecFdFiMod_moduleOk.ofModule.wp_mem (cecFdFiModOf_entry_mem cecFdMod)
    ⟨List.mem_append_left _ (List.mem_map_of_mem (cecFdFiModOf_entry_mem cecFdMod)),
      linkEntryEnv_entry (cecFdFiSpec_of_base0 _ _ bs1 bs2 n hfit)⟩

/-- Level-A operational determinism corollary at base-0 for `cecFdFiModOf cecFdMod`. -/
public theorem cec_fd_check_fi_base0_detOutcome (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome (cecFdFiModOf cecFdMod) cec_fd_check_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    CecFdFiPostOf
        (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
          FdStepEquiv a0 a1 rmBs)
        (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
          FdStepSat a0 a1 rmBs)
        bs1 out.1.1 ∧
      ∃ fuel, interpFn (cecFdFiModOf cecFdMod) fuel cec_fd_check_fi
        (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) =
        .ok out.1 out.2 :=
  detOutcome_spec cecFdFiMod_moduleOk rfl (cecFdFiModOf_entry_mem cecFdMod)
    (linkEntryEnv_entry (cecFdFiSpec_of_base0 _ _ bs1 bs2 n hfit))

end LeanQbe.T.Examples.FastInterp
