/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.CecHybridFi
public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.Det.Frame
public import LeanQbe.T.Examples.Cec.HybLink
public import LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes

/-!
# CEC v2 Hybrid FastInterp Base-0 Wrapper Proofs (`FastInterp.CecHybridFiLemmas`)

Proofs for `FastInterp.CecHybridFi` (`0` definitions, `<= std3` axioms, `0` ISA imports,
parametric over any validated `pkg : AriscaWasmGuestPkg` and any verified Kissat module `K` —
NEVER unfolds the 620-fn host or 310-fn Wasm guest):
1. Structural facts: `cec_hyb_check_fi_{sig,wf,callsOk}`, `cecHybFiWrapMod_checkAcyclic`,
   `cecHybClosedModOf_{externs,exits}`, `cecHybFiModOf_{externs,exits,entry_mem}`,
   `cecHybFiClosedModOf_{externs,exits,entry_mem}`.
2. `cec_hyb_check_fi_wp` against `cecCheckBytesHybridSpec`.
3. Closed guest+host `ModuleOk`: `cecHybClosedModOf_moduleOk` (parametric in `pkg` and `K`),
   `cecHybClosedMod_moduleOk` (plan-inlined `cecHybPlanLinkedMod`), `cecHybClosedUninlMod_moduleOk`,
   plus `cecHybFiModOf_moduleOk`, `cecHybFiMod_moduleOk_of`, `cecHybFiMod_moduleOk`,
   `cecHybFiUninlMod_moduleOk`, and `noExit` lemmas.
4. Canonical `FI6`-ready base-0 `Func.wp` (`cec_hyb_check_fi_base0_wp_of`,
   `cec_hyb_check_fi_base0_wp`) and Level-A `detOutcome` corollaries
   (`cec_hyb_check_fi_base0_detOutcome_of`, `cec_hyb_check_fi_base0_detOutcome`:
   `rc ∈ {20, 10, 0}`, `20 → MiterEquiv`, `10 → MiterNonEquiv`, restored 3-buffer footprint,
   finite-fuel termination, assuming only `hfit` and guest name disjointness/freshness).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.C0HeadStep
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Spec.Lib
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.HybModule
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.HybFull
open LeanQbe.T.Examples.Cec.HybLink

/-! ## 1. Well-Formedness, Signatures & Structural Facts -/

public theorem cec_hyb_check_fi_sig :
    cec_hyb_check_fi.name = "cec_hyb_check_fi" ∧
    cec_hyb_check_fi.as = [i64, i64, i64, i64, i64, i64] ∧
    cec_hyb_check_fi.rs = [i64] :=
  ⟨rfl, rfl, rfl⟩

public theorem cec_hyb_check_fi_wf : cec_hyb_check_fi.Wf := by
  change Func.Wf cec_hyb_check_fi_body
  c0_wf_reify

public theorem cec_hyb_check_fi_callsOk :
    cec_hyb_check_fi.callsOk [cecCheckBytesHybridExtern.sig] [] := by
  simp [Fn.callsOk, cec_hyb_check_fi, cec_hyb_check_fi_body, Expr.callsOk,
    Blocks.callsOk, cecCheckBytesHybridExtern, Extern.sig]

public theorem cecHybFiWrapMod_checkAcyclic : cecHybFiWrapMod.checkAcyclic = true := by
  c0_kernel_rfl

public theorem cecHybClosedModOf_externs (guest host : Module) :
    (cecHybClosedModOf guest host).externs = guest.externs := rfl

public theorem cecHybClosedModOf_exits (guest host : Module) :
    (cecHybClosedModOf guest host).exits = [] := rfl

public theorem cecHybFiModOf_externs (M : Module) :
    (cecHybFiModOf M).externs = M.externs := rfl

public theorem cecHybFiModOf_exits (M : Module) : (cecHybFiModOf M).exits = [] := rfl

public theorem cecHybFiModOf_entry_mem (M : Module) :
    cec_hyb_check_fi ∈ (cecHybFiModOf M).fns :=
  entry_mem_linkEntry M cec_hyb_check_fi cecCheckBytesHybridExtern

public theorem cecHybFiClosedModOf_externs (guest host : Module) :
    (cecHybFiClosedModOf guest host).externs = guest.externs := rfl

public theorem cecHybFiClosedModOf_exits (guest host : Module) :
    (cecHybFiClosedModOf guest host).exits = [] := rfl

public theorem cecHybFiClosedModOf_entry_mem (guest host : Module) :
    cec_hyb_check_fi ∈ (cecHybFiClosedModOf guest host).fns :=
  cecHybFiModOf_entry_mem (cecHybClosedModOf guest host)

/-! ## 2. Arithmetic, Header-Carving & Opaque Name/Wasm Helpers -/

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

private theorem bv64_and_le_self (x mask : BitVec 64) : (x &&& mask).toNat ≤ x.toNat := by
  rw [BitVec.toNat_and]
  exact Nat.and_le_left

private theorem region_carve_split {w k : BitVec 64} {avail : Nat}
    (hle : k.toNat ≤ avail) (havail : avail ≤ 2 ^ 64) :
    region w avail = (region w k.toNat ⋆ region (w + k) (avail - k.toNat)) := by
  have heq : avail = k.toNat + (avail - k.toNat) := by omega
  conv => lhs; rw [heq]
  rw [region_split (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem array64_six_eq (w x0 x1 x2 x3 x4 x5 : BitVec 64) :
    array64 w [x0, x1, x2, x3, x4, x5] =
      (cell64 w x0 ⋆ cell64 (w + 8#64) x1 ⋆ cell64 (w + 16#64) x2 ⋆
        cell64 (w + 24#64) x3 ⋆ cell64 (w + 32#64) x4 ⋆ cell64 (w + 40#64) x5) := by
  simp only [array64_cons, array64_nil, sep_emp]
  have h1 : w + 8#64 + 8#64 = w + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : w + 16#64 + 8#64 = w + 24#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : w + 24#64 + 8#64 = w + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h4 : w + 32#64 + 8#64 = w + 40#64 := by rw [BitVec.add_assoc]; rfl
  change (cell64 w x0 ⋆ (cell64 (w + 8#64) x1 ⋆ (cell64 (w + 8#64 + 8#64) x2 ⋆
    (cell64 (w + 8#64 + 8#64 + 8#64) x3 ⋆ (cell64 (w + 8#64 + 8#64 + 8#64 + 8#64) x4 ⋆
      cell64 (w + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) x5))))) = _
  rw [h1, h2, h3, h4]
  ac_rfl

private theorem array64_three_eq (v y0 y1 y2 : BitVec 64) :
    array64 v [y0, y1, y2] =
      (cell64 v y0 ⋆ cell64 (v + 8#64) y1 ⋆ cell64 (v + 16#64) y2) := by
  simp only [array64_cons, array64_nil, sep_emp]
  have h1 : v + 8#64 + 8#64 = v + 16#64 := by rw [BitVec.add_assoc]; rfl
  change (cell64 v y0 ⋆ (cell64 (v + 8#64) y1 ⋆ cell64 (v + 8#64 + 8#64) y2)) = _
  rw [h1]
  ac_rfl

private theorem hyb_hdr_region_eq (w : BitVec 64) :
    region w 128 =
      (region w 48 ⋆ region (w + 48#64) 16 ⋆
        region (w + 64#64) 24 ⋆ region (w + 88#64) 40) := by
  have h1 : region w 128 = (region w 48 ⋆ region (w + 48#64) 80) := by
    simpa only [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl] using
      region_split_eq (a := w) (n1 := 48) (n2 := 80) (n := 128) rfl (by decide)
  have h2 : region (w + 48#64) 80 = (region (w + 48#64) 16 ⋆ region (w + 64#64) 64) := by
    have hp : (w + 48#64) + BitVec.ofNat 64 16 = w + 64#64 := by rw [BitVec.add_assoc]; rfl
    rw [region_split_eq (a := w + 48#64) (n1 := 16) (n2 := 64) (n := 80) rfl (by decide), hp]
  have h3 : region (w + 64#64) 64 = (region (w + 64#64) 24 ⋆ region (w + 88#64) 40) := by
    have hp : (w + 64#64) + BitVec.ofNat 64 24 = w + 88#64 := by rw [BitVec.add_assoc]; rfl
    rw [region_split_eq (a := w + 64#64) (n1 := 24) (n2 := 40) (n := 64) rfl (by decide), hp]
  rw [h1, h2, h3]
  ac_rfl

private theorem hyb_hdr_split {w : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region w 128 ⋆ R) m) :
    ∃ x0 x1 x2 x3 x4 x5 y0 y1 y2 : BitVec 64,
      (cell64 w x0 ⋆ cell64 (w + 8#64) x1 ⋆ cell64 (w + 16#64) x2 ⋆
        cell64 (w + 24#64) x3 ⋆ cell64 (w + 32#64) x4 ⋆ cell64 (w + 40#64) x5 ⋆
        cell64 (w + 64#64) y0 ⋆ cell64 (w + 64#64 + 8#64) y1 ⋆
        cell64 (w + 64#64 + 16#64) y2 ⋆
        region (w + 48#64) 16 ⋆ region (w + 88#64) 40 ⋆ R) m := by
  rw [hyb_hdr_region_eq w] at hm
  have hm1 : (region w 48 ⋆ (region (w + 64#64) 24 ⋆
      (region (w + 48#64) 16 ⋆ region (w + 88#64) 40 ⋆ R))) m := sep_cast hm (by ac_rfl)
  obtain ⟨m1, m2, hu1, hd1, h48, hr1⟩ := sep_iff.mp hm1
  obtain ⟨xs, hxs_len, hxs⟩ := region_to_array64 6 (by decide) h48
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hxs_len; done)
  rw [array64_six_eq] at hxs
  obtain ⟨m3, m4, hu2, hd2, h24, hr2⟩ := sep_iff.mp hr1
  obtain ⟨ys, hys_len, hys⟩ := region_to_array64 3 (by decide) h24
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hys_len; done)
  rw [array64_three_eq] at hys
  have hm_all := sep_iff.mpr ⟨m1, m2, hu1, hd1, hxs, sep_iff.mpr ⟨m3, m4, hu2, hd2, hys, hr2⟩⟩
  exact ⟨x0, x1, x2, x3, x4, x5, y0, y1, y2, sep_cast hm_all (by ac_rfl)⟩

private theorem hyb_hdr_restore {w : BitVec 64} {d : CecHybDescState}
    {v0 v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cecHybDescMem w d ⋆
      cell64 (w + 64#64) v0 ⋆ cell64 (w + 64#64 + 8#64) v1 ⋆
      cell64 (w + 64#64 + 16#64) v2 ⋆
      region (w + 48#64) 16 ⋆ region (w + 88#64) 40 ⋆ R) m) :
    (region w 128 ⋆ R) m := by
  have hdesc : cecHybDescMem w d =
      array64 w [d.work_ptr, d.work_cap, d.ar_work_ptr, d.ar_work_cap, d.wasm_fuel, d.reserved] :=
    (array64_six_eq w d.work_ptr d.work_cap d.ar_work_ptr d.ar_work_cap d.wasm_fuel d.reserved).symm
  have hvm : (cell64 (w + 64#64) v0 ⋆ cell64 (w + 64#64 + 8#64) v1 ⋆
      cell64 (w + 64#64 + 16#64) v2) = array64 (w + 64#64) [v0, v1, v2] :=
    (array64_three_eq (w + 64#64) v0 v1 v2).symm
  have hm1 : (cecHybDescMem w d ⋆
      ((cell64 (w + 64#64) v0 ⋆ cell64 (w + 64#64 + 8#64) v1 ⋆
          cell64 (w + 64#64 + 16#64) v2) ⋆
        (region (w + 48#64) 16 ⋆ region (w + 88#64) 40 ⋆ R))) m :=
    sep_cast hm (by ac_rfl)
  rw [hdesc, hvm] at hm1
  have hm2 : (region w 48 ⋆
      (array64 (w + 64#64) [v0, v1, v2] ⋆
        (region (w + 48#64) 16 ⋆ region (w + 88#64) 40 ⋆ R))) m :=
    sep_mono (fun _ h => array64_to_region_len (n := 6) rfl (by decide) h) hm1
  have hm3 : (region w 48 ⋆
      (region (w + 64#64) 24 ⋆
        (region (w + 48#64) 16 ⋆ region (w + 88#64) 40 ⋆ R))) m :=
    sep_mono_r
      (fun _ hr => sep_mono (fun _ h => array64_to_region_len (n := 3) rfl (by decide) h) hr) hm2
  rw [hyb_hdr_region_eq w]
  exact sep_cast hm3 (by ac_rfl)

private theorem hyb_wp_group {Γ : Env} {rs : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} (bodies : Tup Cont sig → Blocks Val Cont rs sig)
    (k : Tup Cont sig → Expr Val Cont rs) (m : Mem 64) :
    wp Γ Q X (.group bodies k) m =
      ∀ Js, Closed Γ Q X (bodies Js) Js → wp Γ Q X (k Js) m := rfl

private theorem hyb_closed_cons {Γ : Env} {rs : List Ty} {ts : List Ty}
    {sig : List (List Ty)} {Q : Post rs} {X : XPost}
    (b : Tup Val ts → Expr Val Cont rs)
    (bs : Blocks Val Cont rs sig) (Js : Tup Cont (ts :: sig)) :
    Closed Γ Q X (.cons b bs) Js =
      ((∀ xs m, wp Γ Q X (b xs) m → Js.1 xs m) ∧ Closed Γ Q X bs Js.2) := rfl

private theorem not_mem_of_elem_false {xs : List String} {s : String} (h : !xs.elem s = true) :
    s ∉ xs := by
  intro hm; rw [List.elem_eq_true_of_mem hm] at h; cases h

private theorem baHostMod_no_cec_hyb_fi :
    !(baHostMod.fns.map Fn.name).elem "cec_hyb_check_fi" = true := by t_kernel_rfl

private theorem fullSpecs_no_cec_hyb_fi :
    !(fullSpecs.map SpecEntry.name).elem "cec_hyb_check_fi" = true := by t_kernel_rfl

private theorem cecHyb_no_cec_hyb_fi :
    !(cecHybModule.fns.map Fn.name).elem "cec_hyb_check_fi" = true := by t_kernel_rfl

private theorem cecHyb_no_wasm_guest :
    !(cecHybModule.fns.map Fn.name).elem "arisca_wasm_solve_aig" = true := by t_kernel_rfl

private theorem fullSpecs_no_wasm_guest :
    !(fullSpecs.map SpecEntry.name).elem "arisca_wasm_solve_aig" = true := by t_kernel_rfl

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

private theorem baHost_names_sub_baNative {nm : String}
    (h : nm ∈ baHostMod.fns.map Fn.name) : nm ∈ baNativeHostMod.fns.map Fn.name := by
  change nm ∈ (baHostFns ++ artSolverNativeFns).map Fn.name
  rw [List.map_append]
  exact List.mem_append_left _ h

private theorem cecHybLinked_disj_guest (pkg : AriscaWasmGuestPkg) {K : Module}
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names) :
    ∀ nm ∈ (cecHybLinkedModOf K).fns.map Fn.name, nm ∉ pkg.topoMod.names := by
  have hNames := names_eq_of_fnSigs_eq hSigs
  intro nm hnm
  simp only [cecHybLinkedModOf, cecBaKModOf, Module.link, List.map_append, List.mem_append] at hnm
  rcases hnm with (hBa | hK) | hCec
  · exact pkg.disj_host nm (baHost_names_sub_baNative hBa)
  · obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hK
    have hmemK : fn.name ∈ kissatModule.fns.map Fn.name :=
      hNames ▸ List.mem_map_of_mem (List.mem_filter.mp hfn).1
    rw [← fullSpecs_names] at hmemK
    exact hDisjK fn.name hmemK
  · exact hDisjCec nm hCec

private theorem not_mem_cecHybClosedModOf_names (pkg : AriscaWasmGuestPkg) {K : Module}
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig)
    (hFreshGuest : "cec_hyb_check_fi" ∉ pkg.topoMod.names) :
    "cec_hyb_check_fi" ∉ (cecHybClosedModOf pkg.topoMod (cecHybLinkedModOf K)).names := by
  have hNames := names_eq_of_fnSigs_eq hSigs
  intro hm
  simp only [cecHybClosedModOf, cecHybLinkedModOf, cecBaKModOf, Module.link, Module.names,
    pkg.externs_nil, List.map_nil, List.append_nil, List.map_append, List.mem_append] at hm
  rcases hm with hG | ((hBa | hK) | hCec)
  · exact hFreshGuest (by
      simpa only [Module.names, pkg.externs_nil, List.map_nil, List.append_nil] using hG)
  · exact not_mem_of_elem_false baHostMod_no_cec_hyb_fi hBa
  · obtain ⟨fn, hfn, hnm⟩ := List.mem_map.mp hK
    have hmemK : "cec_hyb_check_fi" ∈ kissatModule.fns.map Fn.name :=
      hNames ▸ List.mem_map.mpr ⟨fn, (List.mem_filter.mp hfn).1, hnm⟩
    rw [← fullSpecs_names] at hmemK
    exact not_mem_of_elem_false fullSpecs_no_cec_hyb_fi hmemK
  · exact not_mem_of_elem_false cecHyb_no_cec_hyb_fi hCec

private theorem ofTable_elim_nodup_hyb {tbl : List SpecEntry} {e : SpecEntry}
    (he : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : Env.ofTable tbl e.name e.as e.rs xs m Q X) : e.eff xs m Q X := by
  induction tbl with
  | nil => nomatch he
  | cons e' es ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · exact (Env.ofTable_cons_self _ _ _ _ _ _).mp h
    · have hne : e'.name ≠ e.name := fun h' => hnd.1 (h' ▸ List.mem_map_of_mem hmem)
      exact ih hmem hnd.2 ((Env.ofTable_cons_ne hne _ _ _ _).mp h)

private theorem cecHybLinkedEnvOf_elim_wasmGuest_of {K : Module}
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig)
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (h : cecHybLinkedEnvOf K "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32]
      xs m Q X) :
    wasmSolveAigSpec xs m Q (fun _ _ _ _ => False) := by
  have hNames := names_eq_of_fnSigs_eq hSigs
  rcases h with ⟨_, hBaK⟩ | ⟨hCec, _⟩
  · rcases hBaK with ⟨_, hBa⟩ | ⟨hK, _⟩
    · rcases hBa with hBaFull | ⟨hEq, _⟩
      · exact ofTable_elim_nodup_hyb
          (e := ⟨"arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32],
            wasmSolveAigSpec, true⟩)
          (List.mem_of_getElem? (i := 114) rfl) baFullSpecTable_nodup hBaFull
      · exact absurd hEq (by decide)
    · obtain ⟨fn, hfn, hsig⟩ := List.mem_map.mp hK
      have hmemK : "arisca_wasm_solve_aig" ∈ kissatModule.fns.map Fn.name :=
        hNames ▸ List.mem_map.mpr ⟨fn, (List.mem_filter.mp hfn).1, congrArg Prod.fst hsig⟩
      rw [← fullSpecs_names] at hmemK
      exact absurd hmemK (not_mem_of_elem_false fullSpecs_no_wasm_guest)
  · obtain ⟨fn, hfn, hsig⟩ := List.mem_map.mp hCec
    have hmemC : "arisca_wasm_solve_aig" ∈ cecHybModule.fns.map Fn.name :=
      List.mem_map.mpr ⟨fn, hfn, congrArg Prod.fst hsig⟩
    exact absurd hmemC (not_mem_of_elem_false cecHyb_no_wasm_guest)

private theorem wasm_tup2_ndrec_hyb {as bs : List Ty} (h : i64 :: i64 :: as = i64 :: i64 :: bs)
    (v0 v1 : BitVec 64) (xs : Tup Val as) :
    ((@Eq.ndrec (List Ty) (i64 :: i64 :: as) (Tup Val) (v0, v1, xs)
      (i64 :: i64 :: bs) h).1 = v0) ∧
    ((@Eq.ndrec (List Ty) (i64 :: i64 :: as) (Tup Val) (v0, v1, xs)
      (i64 :: i64 :: bs) h).2.1 = v1) := by
  have heq : as = bs := (List.cons.inj (List.cons.inj h).2).2
  subst heq
  exact ⟨rfl, rfl⟩

private theorem wasm_post_cast_hyb {m' : Mem 64} {Q : Post [i32, i64, i32]}
    {vmCtx memBase memLen memCap fuel : BitVec 64} {R : Mem 64 → Prop}
    {ft : WFuncTy} (hft : ft = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hb : [i32, i64, i32] = wasmAbiResults ft)
    (hpost : ∀ ys mem',
      WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys mem' → Q ys mem') :
    ∀ ys, WasmPost true vmCtx memBase memLen memCap fuel ft.results R ys m' → (hb ▸ Q) ys m' := by
  subst hft
  intro ys hwp
  exact hpost ys m' hwp

private theorem wasmSolveAigSpec_to_sandboxAny_hyb (pkg : AriscaWasmGuestPkg)
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]}
    {X : XPost} (hsp : wasmSolveAigSpec xs m Q (fun _ _ _ _ => False)) :
    WasmSandboxEnvAny pkg.wm "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32]
      [i32, i64, i32] xs m Q X := by
  rcases xs with ⟨vmCtx, fuel, aigOff, artOff, maxArt, u⟩
  cases u
  rcases hsp with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  have hasEq : wasmAbiParams ((pkg.wm.types[pkg.wf.typeIdx]?).getD {}) =
      [i64, i64, i32, i32, i32] := by
    dsimp only [wasmAbiParams]; rw [pkg.wf_type]; rfl
  have hrsEq : wasmAbiResults ((pkg.wm.types[pkg.wf.typeIdx]?).getD {}) = [i32, i64, i32] := by
    dsimp only [wasmAbiResults]; rw [pkg.wf_type]; rfl
  have hcast := wasm_tup2_ndrec_hyb (as := [i32, i32, i32])
    (bs := ((pkg.wm.types[pkg.wf.typeIdx]?).getD {}).params.map WValTy.toTy)
    hasEq.symm vmCtx fuel (aigOff, artOff, maxArt, ())
  refine ⟨fuel.toNat, pkg.wf, pkg.wf_mem, hasEq.symm, hrsEq.symm, pkg.wf_name.symm,
    Nat.le_of_eq (congrArg BitVec.toNat hcast.2), memBase, memLen, memCap, R, ?_, ?_⟩
  · rw [hcast.1, pkg.has_mem]; exact hinv
  · intro ys m' hwp
    rw [hcast.1, hcast.2, pkg.has_mem] at hwp
    exact wasm_post_cast_hyb pkg.wf_type hrsEq.symm hpost ys hwp

private theorem cecCheckBytesHybridExtern_sig_mem_closed (pkg : AriscaWasmGuestPkg) (K : Module) :
    cecCheckBytesHybridExtern.sig ∈ (cecHybClosedModOf pkg.topoMod (cecHybLinkedModOf K)).sigs := by
  have hmem : cecCheckBytesHybridFn ∈ (cecHybClosedModOf pkg.topoMod (cecHybLinkedModOf K)).fns :=
    List.mem_append_right _ (cecCheckBytesHybridFn_mem_linked K)
  exact List.mem_append_left _ (List.mem_map.mpr ⟨cecCheckBytesHybridFn, hmem, rfl⟩)

private theorem cecHybClosedEnvOf_cecCheckBytesHybrid_of_spec (pkg : AriscaWasmGuestPkg)
    (K : Module) {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : cecCheckBytesHybridSpec xs m Q X) :
    cecHybClosedEnvOf pkg.topoMod (WasmSandboxEnvAny pkg.wm)
      (cecHybLinkedModOf K) (cecHybLinkedEnvOf K)
      "cec_check_bytes_hybrid" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X := by
  have hsig : ("cec_check_bytes_hybrid", [i64, i64, i64, i64, i64, i64], [i64]) ∈
      (cecHybLinkedModOf K).fns.map Fn.sig :=
    List.mem_map.mpr ⟨cecCheckBytesHybridFn, cecCheckBytesHybridFn_mem_linked K, rfl⟩
  exact Env.linkUnion_inr hsig (cecHybLinkedEnvOf_cecCheckBytesHybridSpec K h)

/-! ## 3. Core WP Proof for `cec_hyb_check_fi` -/

/-- WP soundness for `cec_hyb_check_fi` against any environment providing `cecCheckBytesHybridSpec`
on `"cec_check_bytes_hybrid"`. -/
public theorem cec_hyb_check_fi_wp (Γ : Env)
    (hExt : ∀ xs m Q X,
      cecCheckBytesHybridSpec xs m Q X →
      Γ "cec_check_bytes_hybrid" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, cecHybFiSpec xs m Q X → Func.wp Γ cec_hyb_check_fi.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X
    ⟨bs1, bs2, R, rfl, rfl, rfl, hbs1_lt, hbs2_lt, hpo_fit, hm, hQ⟩
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt]
  have hlen2 : (BitVec.ofNat 64 bs2.length).toNat = bs2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs2_lt]
  have hzero : CecHybFiPost bs1 0#64 :=
    ⟨Or.inr (Or.inr rfl), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  change Func.wp Γ cec_hyb_check_fi_body _ m Q X
  unfold Func.wp cec_hyb_check_fi_body
  c0_hstraight
  refine wp_jnz_iff (bs1.length < 16)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, hlen1]; rfl)
    (fun _ => by c0_hstraight; exact hQ 0#64 m hzero hm) ?_
  intro hge16
  have h16 : 16 ≤ bs1.length := by omega
  c0_hstraight
  c0_hsplit
  · c0_hstraight; exact hQ 0#64 m hzero hm
  · clear hc
    c0_hstraight
    refine wp_jnz_iff (n.toNat < (fiAlign64Bv po - po).toNat)
      (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq]; rfl)
      (fun _ => by c0_hstraight; exact hQ 0#64 m hzero hm) ?_
    intro hle_raw
    have hle : (fiAlign64Bv po - po).toNat ≤ n.toNat := by omega
    have hpad : fiAlign64PadNat po.toNat ≤ n.toNat := (fiAlign64Bv_sub_le_iff hpo_fit).mp hle
    let availNat : Nat := n.toNat - fiAlign64PadNat po.toNat
    have havail_bv : n - (fiAlign64Bv po - po) = BitVec.ofNat 64 availNat :=
      bv64_sub_pad_of_le hpo_fit hle
    have havail_nat : (n - (fiAlign64Bv po - po)).toNat = availNat := by
      rw [havail_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := n.isLt; omega)]
    c0_hstraight
    refine wp_jnz_iff (availNat < 256)
      (by
        dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq]
        change (n - (fiAlign64Bv po - po)).toNat < 256 ↔ availNat < 256
        rw [havail_nat])
      (fun _ => by c0_hstraight; exact hQ 0#64 m hzero hm) ?_
    intro havail_raw
    have havail_ge : 256 ≤ availNat := by omega
    let remBV : BitVec 64 := (n - (fiAlign64Bv po - po)) - 128#64
    have h128_le : 128#64 ≤ n - (fiAlign64Bv po - po) :=
      BitVec.le_def.mpr (by rw [havail_nat]; change 128 ≤ availNat; omega)
    have hrem_nat : remBV.toNat = availNat - 128 := by
      dsimp only [remBV]
      rw [BitVec.toNat_sub_of_le h128_le, havail_nat,
        show (128#64 : BitVec 64).toNat = 128 from rfl]
    have hm_top : (bytes 0#64 bs1 ⋆ (bytes p2 bs2 ⋆ region po n.toNat ⋆ R)) m :=
      sep_cast hm (by ac_rfl)
    c0_hstraight
    rw [hyb_wp_group]
    intro Js hJs
    rw [hyb_closed_cons] at hJs
    let w : BitVec 64 := fiAlign64Bv po
    have harg_in : (0#64 : BitVec 64) + 16#64 = fiInnerInPtr := rfl
    have harg_len1 : BitVec.ofNat 64 bs1.length - 16#64 = BitVec.ofNat 64 (bs1.length - 16) :=
      bv64_sub16_ofNat h16 hbs1_lt
    have hpay_len_nat : (FiHdr.payload bs1).length = bs1.length - 16 := by
      simp [FiHdr.payload, fiHdrSize]
    have hpay_len : (FiHdr.payload bs1).length =
        (BitVec.ofNat 64 (bs1.length - 16)).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hpay_len_nat]
    have hContW : ∀ wcapRaw : BitVec 64, Js.1 (wcapRaw, ()) m := by
      intro wcapRaw
      refine hJs.1 (wcapRaw, ()) m ?_
      c0_hstraight
      let wcap : BitVec 64 := wcapRaw &&& ~~~63#64
      c0_hsplit
      · c0_hstraight; exact hQ 0#64 m hzero hm
      · clear hc
        c0_hstraight
        refine wp_jnz_iff (remBV.toNat ≤ wcap.toNat)
          (by
            dsimp only [Arg.val, BitVec.ule]; rw [decide_eq_true_eq]
            rfl)
          (fun _ => by c0_hstraight; exact hQ 0#64 m hzero hm) ?_
        intro hwcap_raw
        have hwcap_lt : wcap.toNat < remBV.toNat := by omega
        let hostRem : BitVec 64 := remBV - wcap
        have hhost_le : wcap ≤ remBV := BitVec.le_def.mpr (by omega)
        have hhost_nat : hostRem.toNat = remBV.toNat - wcap.toNat := by
          dsimp only [hostRem]; rw [BitVec.toNat_sub_of_le hhost_le]
        c0_hstraight
        let workCap : BitVec 64 := (hostRem >>> (1#64 : BitVec 64)) &&& ~~~63#64
        c0_hsplit
        · c0_hstraight; exact hQ 0#64 m hzero hm
        · clear hc
          c0_hstraight
          refine wp_jnz_iff (hostRem.toNat ≤ workCap.toNat)
            (by
              dsimp only [Arg.val, BitVec.ule]; rw [decide_eq_true_eq]
              rfl)
            (fun _ => by c0_hstraight; exact hQ 0#64 m hzero hm) ?_
          intro hwork_raw
          have hwork_lt : workCap.toNat < hostRem.toNat := by omega
          let arWorkCap : BitVec 64 := hostRem - workCap
          have hwk_le : workCap ≤ hostRem := BitVec.le_def.mpr (by omega)
          have har_nat : arWorkCap.toNat = hostRem.toNat - workCap.toNat := by
            dsimp only [arWorkCap]; rw [BitVec.toNat_sub_of_le hwk_le]
          c0_hstraight
          rw [hyb_wp_group]
          intro JsF hJsF
          rw [hyb_closed_cons] at hJsF
          have hContF : ∀ wasmFuel : BitVec 64, JsF.1 (wasmFuel, ()) m := by
            intro wasmFuel
            refine hJsF.1 (wasmFuel, ()) m ?_
            let vmCtx : BitVec 64 := w + 64#64
            let wmemPtr : BitVec 64 := w + 128#64
            let workPtr : BitVec 64 := wmemPtr + wcap
            let arWorkPtr : BitVec 64 := workPtr + workCap
            let memLen : BitVec 64 := wcap &&& ~~~65535#64
            have hml_le : memLen.toNat ≤ wcap.toNat := bv64_and_le_self wcap (~~~65535#64)
            let Rbase : Mem 64 → Prop :=
              bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R
            have hreg_decomp :
                region po n.toNat =
                  (region po (fiAlign64PadNat po.toNat) ⋆ region w 128 ⋆
                    region wmemPtr wcap.toNat ⋆ region workPtr workCap.toNat ⋆
                    region arWorkPtr arWorkCap.toNat) := by
              have h128_eq : (128#64 : BitVec 64).toNat = 128 := rfl
              rw [region_align64_split hpo_fit hpad]
              change (region po (fiAlign64PadNat po.toNat) ⋆ region w availNat) = _
              rw [region_carve_split (w := w) (k := 128#64) (by rw [h128_eq]; omega)
                    (by have := n.isLt; omega), h128_eq, ← hrem_nat,
                  region_carve_split (w := w + 128#64) (k := wcap) (by omega)
                    (by have := remBV.isLt; omega), ← hhost_nat,
                  region_carve_split (w := w + 128#64 + wcap) (k := workCap) (by omega)
                    (by have := hostRem.isLt; omega), ← har_nat]
              dsimp only [wmemPtr, workPtr, arWorkPtr]
              ac_rfl
            have hmem_outer :
                (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) =
                (region w 128 ⋆
                  (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
                    region wmemPtr wcap.toNat ⋆ region workPtr workCap.toNat ⋆
                    region arWorkPtr arWorkCap.toNat ⋆ Rbase)) := by
              rw [bytes_zero_split16 h16 (by omega), hreg_decomp]
              dsimp only [Rbase, fiInnerInPtr]
              ac_rfl
            obtain ⟨x0, x1, x2, x3, x4, x5, y0, y1, y2, hm_cells⟩ :=
              hyb_hdr_split (hmem_outer ▸ hm)
            let Rpad : Mem 64 → Prop :=
              region (w + 48#64) 16 ⋆ region (w + 88#64) 40 ⋆ Rbase
            let Rrest : Mem 64 → Prop :=
              bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
                region wmemPtr wcap.toNat ⋆ region workPtr workCap.toNat ⋆
                region arWorkPtr arWorkCap.toNat ⋆ Rpad
            let d : CecHybDescState :=
              { work_ptr := workPtr, work_cap := workCap, ar_work_ptr := arWorkPtr,
                ar_work_cap := arWorkCap, wasm_fuel := wasmFuel, reserved := 0#64 }
            have hs0 : (cell64 w x0 ⋆ (cell64 (w + 8#64) x1 ⋆ cell64 (w + 16#64) x2 ⋆
                cell64 (w + 24#64) x3 ⋆ cell64 (w + 32#64) x4 ⋆ cell64 (w + 40#64) x5 ⋆
                cell64 vmCtx y0 ⋆ cell64 (vmCtx + 8#64) y1 ⋆
                cell64 (vmCtx + 16#64) y2 ⋆ Rrest)) m := by
              dsimp only [Rrest, Rpad, vmCtx]; exact sep_cast hm_cells (by ac_rfl)
            have ⟨hok0, hm1⟩ := store_cell64 workPtr hs0
            have hs1 : (cell64 (w + 8#64) x1 ⋆ (cell64 w workPtr ⋆ cell64 (w + 16#64) x2 ⋆
                cell64 (w + 24#64) x3 ⋆ cell64 (w + 32#64) x4 ⋆ cell64 (w + 40#64) x5 ⋆
                cell64 vmCtx y0 ⋆ cell64 (vmCtx + 8#64) y1 ⋆
                cell64 (vmCtx + 16#64) y2 ⋆ Rrest)) _ := sep_cast hm1 (by ac_rfl)
            have ⟨hok1, hm2⟩ := store_cell64 workCap hs1
            have hs2 : (cell64 (w + 16#64) x2 ⋆ (cell64 w workPtr ⋆ cell64 (w + 8#64) workCap ⋆
                cell64 (w + 24#64) x3 ⋆ cell64 (w + 32#64) x4 ⋆ cell64 (w + 40#64) x5 ⋆
                cell64 vmCtx y0 ⋆ cell64 (vmCtx + 8#64) y1 ⋆
                cell64 (vmCtx + 16#64) y2 ⋆ Rrest)) _ := sep_cast hm2 (by ac_rfl)
            have ⟨hok2, hm3⟩ := store_cell64 arWorkPtr hs2
            have hs3 : (cell64 (w + 24#64) x3 ⋆ (cell64 w workPtr ⋆ cell64 (w + 8#64) workCap ⋆
                cell64 (w + 16#64) arWorkPtr ⋆ cell64 (w + 32#64) x4 ⋆ cell64 (w + 40#64) x5 ⋆
                cell64 vmCtx y0 ⋆ cell64 (vmCtx + 8#64) y1 ⋆
                cell64 (vmCtx + 16#64) y2 ⋆ Rrest)) _ := sep_cast hm3 (by ac_rfl)
            have ⟨hok3, hm4⟩ := store_cell64 arWorkCap hs3
            have hs4 : (cell64 (w + 32#64) x4 ⋆ (cell64 w workPtr ⋆ cell64 (w + 8#64) workCap ⋆
                cell64 (w + 16#64) arWorkPtr ⋆ cell64 (w + 24#64) arWorkCap ⋆
                cell64 (w + 40#64) x5 ⋆ cell64 vmCtx y0 ⋆ cell64 (vmCtx + 8#64) y1 ⋆
                cell64 (vmCtx + 16#64) y2 ⋆ Rrest)) _ := sep_cast hm4 (by ac_rfl)
            have ⟨hok4, hm5⟩ := store_cell64 wasmFuel hs4
            have hs5 : (cell64 (w + 40#64) x5 ⋆ (cell64 w workPtr ⋆ cell64 (w + 8#64) workCap ⋆
                cell64 (w + 16#64) arWorkPtr ⋆ cell64 (w + 24#64) arWorkCap ⋆
                cell64 (w + 32#64) wasmFuel ⋆ cell64 vmCtx y0 ⋆ cell64 (vmCtx + 8#64) y1 ⋆
                cell64 (vmCtx + 16#64) y2 ⋆ Rrest)) _ := sep_cast hm5 (by ac_rfl)
            have ⟨hok5, hm6⟩ := store_cell64 0#64 hs5
            have hs6 : (cell64 vmCtx y0 ⋆ (cell64 w workPtr ⋆ cell64 (w + 8#64) workCap ⋆
                cell64 (w + 16#64) arWorkPtr ⋆ cell64 (w + 24#64) arWorkCap ⋆
                cell64 (w + 32#64) wasmFuel ⋆ cell64 (w + 40#64) 0#64 ⋆
                cell64 (vmCtx + 8#64) y1 ⋆ cell64 (vmCtx + 16#64) y2 ⋆ Rrest)) _ :=
              sep_cast hm6 (by ac_rfl)
            have ⟨hok6, hm7⟩ := store_cell64 wmemPtr hs6
            have hs7 : (cell64 (vmCtx + 8#64) y1 ⋆ (cell64 w workPtr ⋆ cell64 (w + 8#64) workCap ⋆
                cell64 (w + 16#64) arWorkPtr ⋆ cell64 (w + 24#64) arWorkCap ⋆
                cell64 (w + 32#64) wasmFuel ⋆ cell64 (w + 40#64) 0#64 ⋆
                cell64 vmCtx wmemPtr ⋆ cell64 (vmCtx + 16#64) y2 ⋆ Rrest)) _ :=
              sep_cast hm7 (by ac_rfl)
            have ⟨hok7, hm8⟩ := store_cell64 memLen hs7
            have hs8 : (cell64 (vmCtx + 16#64) y2 ⋆ (cell64 w workPtr ⋆ cell64 (w + 8#64) workCap ⋆
                cell64 (w + 16#64) arWorkPtr ⋆ cell64 (w + 24#64) arWorkCap ⋆
                cell64 (w + 32#64) wasmFuel ⋆ cell64 (w + 40#64) 0#64 ⋆
                cell64 vmCtx wmemPtr ⋆ cell64 (vmCtx + 8#64) memLen ⋆ Rrest)) _ :=
              sep_cast hm8 (by ac_rfl)
            have ⟨hok8, hm9⟩ := store_cell64 wcap hs8
            dsimp only [wp, Op.wp, OpCode.wp, Arg.val, vals]
            refine ⟨hok0, hok1, hok2, hok3, hok4, hok5, hok6, hok7, hok8, ?_⟩
            have hm9_work := sep_cast hm9
              (P' := region workPtr workCap.toNat ⋆
                (cecHybDescMem w d ⋆
                  (cell64 vmCtx wmemPtr ⋆ cell64 (vmCtx + 8#64) memLen ⋆
                    cell64 (vmCtx + 16#64) wcap ⋆ region wmemPtr wcap.toNat ⋆ emp) ⋆
                  bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
                  region arWorkPtr arWorkCap.toNat ⋆ Rpad))
              (by
                dsimp only [cecHybDescMem, d, Rrest, Rpad, vmCtx]
                rw [Std.ExtHashMap.sep_emp]; ac_rfl)
            obtain ⟨workBs, hworkBs_len, hm9_bm0⟩ :=
              region_to_bytesMem_frame (by have := workCap.isLt; omega) hm9_work
            have hw := sep_cast hm9_bm0
              (P' := (cell64 vmCtx wmemPtr ⋆ cell64 (vmCtx + 8#64) memLen ⋆
                  cell64 (vmCtx + 16#64) wcap ⋆ region wmemPtr wcap.toNat ⋆ emp) ⋆
                (cecHybDescMem w d ⋆ bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
                  bytes p2 bs2 ⋆ bytesMem workPtr workBs ⋆
                  region arWorkPtr arWorkCap.toNat ⋆ Rpad))
              (by ac_rfl)
            have hw' := sep_mono
              (fun _ h => (⟨memLen, hml_le, h⟩ : cecWasmMem vmCtx wmemPtr wcap _)) hw
            have hm9_wasm := sep_cast hw'
              (P' := cecHybDescMem w d ⋆ bytesMem fiInnerInPtr (FiHdr.payload bs1) ⋆
                bytesMem p2 bs2 ⋆ bytesMem workPtr workBs ⋆
                region arWorkPtr arWorkCap.toNat ⋆
                cecWasmMem vmCtx wmemPtr wcap ⋆ Rpad)
              (by
                rw [bytesMem_eq_bytes fiInnerInPtr _ (by omega),
                  bytesMem_eq_bytes p2 _ (by omega)]
                ac_rfl)
            refine ⟨fun rs m' => CecHybFiPost bs1 rs.1 ∧
                (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) m',
              X, ?_, ?_, fun _ _ _ _ h => h⟩
            · change Γ "cec_check_bytes_hybrid" [i64, i64, i64, i64, i64, i64] [i64]
                ((0#64 : BitVec 64) + 16#64, BitVec.ofNat 64 bs1.length - 16#64,
                  p2, BitVec.ofNat 64 bs2.length, vmCtx, w, ()) _ _ X
              rw [harg_in, harg_len1]
              refine hExt _ _ _ X
                ⟨d, FiHdr.payload bs1, bs2, workBs, wmemPtr, wcap, Rpad,
                  hpay_len, hlen2.symm, hworkBs_len, hm9_wasm, ?_⟩
              intro res workBs' m' hwl' hdom h20 h10 hm'
              rw [bytesMem_eq_bytes fiInnerInPtr _ (by omega),
                bytesMem_eq_bytes p2 _ (by omega)] at hm'
              have hm'_wk :
                  (bytesMem workPtr workBs' ⋆
                    (cecWasmMem vmCtx wmemPtr wcap ⋆
                      (cecHybDescMem w d ⋆ bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
                        bytes p2 bs2 ⋆ region arWorkPtr arWorkCap.toNat ⋆ Rpad))) m' :=
                sep_cast hm' (by ac_rfl)
              have hm'_r1 :
                  (region workPtr workCap.toNat ⋆
                    (cecWasmMem vmCtx wmemPtr wcap ⋆
                      (cecHybDescMem w d ⋆ bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
                        bytes p2 bs2 ⋆ region arWorkPtr arWorkCap.toNat ⋆ Rpad))) m' :=
                sep_mono
                  (fun _ hb => bytesMem_to_region_len hwl' (by have := workCap.isLt; omega) hb)
                  hm'_wk
              have hm'_w0 :
                  (cecWasmMem vmCtx wmemPtr wcap ⋆
                    (cecHybDescMem w d ⋆ region workPtr workCap.toNat ⋆
                      bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
                      region arWorkPtr arWorkCap.toNat ⋆ Rpad)) m' :=
                sep_cast hm'_r1 (by ac_rfl)
              obtain ⟨mw, mr, hu, hd, ⟨memLen', _, hw_inv⟩, hmr⟩ := sep_iff.mp hm'_w0
              rw [Std.ExtHashMap.sep_emp] at hw_inv
              have hm'_flat := sep_iff.mpr ⟨mw, mr, hu, hd, hw_inv, hmr⟩
              have hm'_hdr := hyb_hdr_restore (w := w) (d := d)
                (v0 := wmemPtr) (v1 := memLen') (v2 := wcap)
                (R := bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
                  region wmemPtr wcap.toNat ⋆ region workPtr workCap.toNat ⋆
                  region arWorkPtr arWorkCap.toNat ⋆ Rbase)
                (sep_cast hm'_flat (by dsimp only [Rpad, vmCtx]; ac_rfl))
              exact ⟨⟨hdom, h20, h10⟩, hmem_outer.symm ▸ hm'_hdr⟩
            · rintro ⟨r, ⟨⟩⟩ m' ⟨hpost, hm'⟩
              c0_hstraight
              exact hQ r m' hpost hm'
          c0_hstraight
          c0_hsplit
          · c0_hstraight; exact hContF 2000000000#64
          · c0_hstraight; exact hContF _
    c0_hstraight
    c0_hsplit
    · c0_hstraight
      rw [hyb_wp_group]
      intro Js2 hJs2
      rw [hyb_closed_cons] at hJs2
      c0_hstraight
      c0_hsplit
      · c0_hstraight
        exact hJs2.1 (0xFFFF0000#64, ()) m (by c0_hstraight; exact hContW 0xFFFF0000#64)
      · c0_hstraight
        exact hJs2.1 (_, ()) m (by c0_hstraight; exact hContW _)
    · c0_hstraight
      exact hContW _

/-! ## 4. Closed Guest+Host & Wrapper `ModuleOk` (`0` Unfolding of 587/310-Fn Modules) -/

/-- Parametric closed `ModuleOk` for `cecHybClosedModOf pkg.topoMod (cecHybLinkedModOf K)`
(`externs = []`, `exits = []`) over ANY validated `pkg : AriscaWasmGuestPkg` and ANY verified
Kissat module `K`, NEVER unfolding `pkg.topoMod` or `cecHybLinkedModOf K`. -/
public theorem cecHybClosedModOf_moduleOk (pkg : AriscaWasmGuestPkg) (K : Module)
    (hOk : ModuleOk Kissat.Proofs.Full.fullEnv K) (hExt : K.externs = []) (hEx : K.exits = [])
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names) :
    ModuleOk
      (cecHybClosedEnvOf pkg.topoMod (WasmSandboxEnvAny pkg.wm)
        (cecHybLinkedModOf K) (cecHybLinkedEnvOf K))
      (cecHybClosedModOf pkg.topoMod (cecHybLinkedModOf K)) := by
  refine ModuleOk.link (guestMod_moduleOk pkg) (cecHybLinked_moduleOk_of K hOk hExt hEx hSigs)
    pkg.exits_nil rfl (cecHybLinked_disj_guest pkg hSigs hDisjK hDisjCec) ?_ ?_
  · intro s hs
    simp only [cecHybLinkedModOf, cecBaKModOf, Module.link, baHostMod, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    have hsig : wasmGuestExtern.sig = (lowerFn pkg.wm pkg.wf).sig := by
      dsimp only [wasmGuestExtern, Extern.sig, Fn.sig, lowerFn, wasmAbiParams, wasmAbiResults]
      rw [pkg.wf_name, pkg.wf_type]; rfl
    rw [hsig]
    exact List.mem_append_left _ (List.mem_map_of_mem pkg.mem_topo)
  · intro e he xs m Q X hsp
    simp only [cecHybLinkedModOf, cecBaKModOf, Module.link, baHostMod, List.mem_cons,
      List.not_mem_nil, or_false] at he
    subst he
    exact wasmSolveAigSpec_to_sandboxAny_hyb pkg (cecHybLinkedEnvOf_elim_wasmGuest_of hSigs hsp)

/-- Closed `ModuleOk` for plan-inlined `cecHybClosedModOf pkg.topoMod cecHybPlanLinkedMod`
(`externs = []`, `exits = []`) over ANY validated `pkg : AriscaWasmGuestPkg`. -/
public theorem cecHybClosedMod_moduleOk (pkg : AriscaWasmGuestPkg)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names) :
    ModuleOk
      (cecHybClosedEnvOf pkg.topoMod (WasmSandboxEnvAny pkg.wm)
        cecHybPlanLinkedMod cecHybPlanLinkedEnv)
      (cecHybClosedModOf pkg.topoMod cecHybPlanLinkedMod) :=
  cecHybClosedModOf_moduleOk pkg (kissatModule.inlinePlan fullPlan)
    (Module.inlinePlan_ok fullPlan full_moduleOk) rfl rfl inlinePlan_kissat_sigs hDisjK hDisjCec

/-- Closed `ModuleOk` for un-inlined `cecHybClosedModOf pkg.topoMod cecHybLinkedMod`. -/
public theorem cecHybClosedUninlMod_moduleOk (pkg : AriscaWasmGuestPkg)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names) :
    ModuleOk
      (cecHybClosedEnvOf pkg.topoMod (WasmSandboxEnvAny pkg.wm)
        cecHybLinkedMod cecHybLinkedEnv)
      (cecHybClosedModOf pkg.topoMod cecHybLinkedMod) :=
  cecHybClosedModOf_moduleOk pkg kissatModule full_moduleOk rfl rfl rfl hDisjK hDisjCec

/-- Generic `ModuleOk` for `cecHybFiModOf M` via `moduleOk_linkEntry`, never unfolding `M`. -/
public theorem cecHybFiModOf_moduleOk {M : Module} {Γ : Env}
    (hM : ModuleOk Γ M) (hEx : M.exits = [])
    (hFresh : "cec_hyb_check_fi" ∉ M.names)
    (hExtMem : cecCheckBytesHybridExtern.sig ∈ M.sigs)
    (hSpec : ∀ xs m Q X, cecCheckBytesHybridSpec xs m Q X →
      Γ "cec_check_bytes_hybrid" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ModuleOk (cecHybFiEnvOf M Γ) (cecHybFiModOf M) := by
  refine moduleOk_linkEntry hM hEx hFresh hExtMem cec_hyb_check_fi_wf
    cec_hyb_check_fi_callsOk ?_
  refine cec_hyb_check_fi_wp _ fun xs m Q X hsp => ?_
  exact fiEntryWrapEnv_has_ext cec_hyb_check_fi cecCheckBytesHybridExtern
    cecHybFiSpec _ xs m Q X (hSpec xs m Q X hsp)

/-- Generic exit-insensitivity for `cecHybFiEnvOf M Γ`. -/
public theorem cecHybFiEnvOf_noExit {M : Module} {Γ : Env}
    (hNoExit : ∀ f as bs xs m Q X X', (f, as, bs) ∈ M.sigs →
      Γ f as bs xs m Q X → Γ f as bs xs m Q X') :
    ∀ f as bs xs m Q X X',
      cecHybFiEnvOf M Γ f as bs xs m Q X → cecHybFiEnvOf M Γ f as bs xs m Q X' := by
  have hne : cec_hyb_check_fi.name ≠ cecCheckBytesHybridExtern.name := by decide
  refine Env.linkUnion_noExit hNoExit ?_
  intro f as bs xs m Q X X' hsig hG
  simp only [fiEntryWrapMod, List.map_cons, List.map_nil, List.mem_singleton] at hsig
  rcases hG with ⟨has, hrs, hnm, hsp⟩ | ⟨_, _, hnm, _⟩
  · exact Or.inl ⟨has, hrs, hnm, hsp⟩
  · exact absurd (by simpa [Fn.sig] using (congrArg Prod.fst hsig).symm.trans hnm) hne

/-- Exit-insensitivity of `cecHybClosedEnvOf pkg.topoMod ... (cecHybLinkedModOf K) ...`. -/
public theorem cecHybClosedEnvOf_noExit (pkg : AriscaWasmGuestPkg) (K : Module) :
    ∀ f as bs xs m Q X X',
      cecHybClosedEnvOf pkg.topoMod (WasmSandboxEnvAny pkg.wm)
        (cecHybLinkedModOf K) (cecHybLinkedEnvOf K) f as bs xs m Q X →
      cecHybClosedEnvOf pkg.topoMod (WasmSandboxEnvAny pkg.wm)
        (cecHybLinkedModOf K) (cecHybLinkedEnvOf K) f as bs xs m Q X' :=
  Env.linkUnion_noExit
    (fun _ _ _ _ _ _ _ _ _ ⟨i, fn, hfn, ha, hb, hnm, hsp⟩ => ⟨i, fn, hfn, ha, hb, hnm, hsp⟩)
    (fun f as bs xs m Q X X' _ h => cecHybLinkedEnvOf_noExit K f as bs xs m Q X X' h)

/-- Exit-insensitivity of `cecHybFiClosedEnvOf pkg.topoMod ... (cecHybLinkedModOf K) ...`. -/
public theorem cecHybFiClosedEnvOf_noExit (pkg : AriscaWasmGuestPkg) (K : Module) :
    ∀ f as bs xs m Q X X',
      cecHybFiClosedEnvOf pkg.topoMod (WasmSandboxEnvAny pkg.wm)
        (cecHybLinkedModOf K) (cecHybLinkedEnvOf K) f as bs xs m Q X →
      cecHybFiClosedEnvOf pkg.topoMod (WasmSandboxEnvAny pkg.wm)
        (cecHybLinkedModOf K) (cecHybLinkedEnvOf K) f as bs xs m Q X' :=
  cecHybFiEnvOf_noExit
    (fun f as bs xs m Q X X' _ h => cecHybClosedEnvOf_noExit pkg K f as bs xs m Q X X' h)

/-- Parametric closed `ModuleOk` for `cecHybFiClosedModOf pkg.topoMod (cecHybLinkedModOf K)`
(`externs = []`, `exits = []`) over ANY validated `pkg : AriscaWasmGuestPkg` and ANY verified `K`.
-/
public theorem cecHybFiMod_moduleOk_of (pkg : AriscaWasmGuestPkg) (K : Module)
    (hOk : ModuleOk Kissat.Proofs.Full.fullEnv K) (hExt : K.externs = []) (hEx : K.exits = [])
    (hSigs : K.fns.map Fn.sig = kissatModule.fns.map Fn.sig)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names)
    (hFreshGuest : "cec_hyb_check_fi" ∉ pkg.topoMod.names) :
    ModuleOk
      (cecHybFiClosedEnvOf pkg.topoMod (WasmSandboxEnvAny pkg.wm)
        (cecHybLinkedModOf K) (cecHybLinkedEnvOf K))
      (cecHybFiClosedModOf pkg.topoMod (cecHybLinkedModOf K)) :=
  cecHybFiModOf_moduleOk
    (cecHybClosedModOf_moduleOk pkg K hOk hExt hEx hSigs hDisjK hDisjCec) rfl
    (not_mem_cecHybClosedModOf_names pkg hSigs hFreshGuest)
    (cecCheckBytesHybridExtern_sig_mem_closed pkg K)
    (fun _ _ _ _ hsp => cecHybClosedEnvOf_cecCheckBytesHybrid_of_spec pkg K hsp)

/-- Closed `ModuleOk` for plan-inlined `cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod`
(`externs = []`, `exits = []`) over ANY validated `pkg : AriscaWasmGuestPkg`, NEVER unfolding
`pkg.topoMod` or `cecHybPlanLinkedMod`. -/
public theorem cecHybFiMod_moduleOk (pkg : AriscaWasmGuestPkg)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names)
    (hFreshGuest : "cec_hyb_check_fi" ∉ pkg.topoMod.names) :
    ModuleOk
      (cecHybFiClosedEnvOf pkg.topoMod (WasmSandboxEnvAny pkg.wm)
        cecHybPlanLinkedMod cecHybPlanLinkedEnv)
      (cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod) :=
  cecHybFiMod_moduleOk_of pkg (kissatModule.inlinePlan fullPlan)
    (Module.inlinePlan_ok fullPlan full_moduleOk) rfl rfl inlinePlan_kissat_sigs
    hDisjK hDisjCec hFreshGuest

/-- Closed `ModuleOk` for un-inlined `cecHybFiClosedModOf pkg.topoMod cecHybLinkedMod`. -/
public theorem cecHybFiUninlMod_moduleOk (pkg : AriscaWasmGuestPkg)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names)
    (hFreshGuest : "cec_hyb_check_fi" ∉ pkg.topoMod.names) :
    ModuleOk
      (cecHybFiClosedEnvOf pkg.topoMod (WasmSandboxEnvAny pkg.wm)
        cecHybLinkedMod cecHybLinkedEnv)
      (cecHybFiClosedModOf pkg.topoMod cecHybLinkedMod) :=
  cecHybFiMod_moduleOk_of pkg kissatModule full_moduleOk rfl rfl rfl hDisjK hDisjCec hFreshGuest

/-! ## 5. Canonical `FI6`-Ready Base-0 `Func.wp` & Level-A `detOutcome` Corollaries -/

private theorem cecHybFiSpec_of_base0 (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    cecHybFiSpec (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => CecHybFiBase0Post bs1 bs2 n r.1 m') (fun _ _ _ _ => False) := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  refine ⟨bs1, bs2, emp, rfl, rfl, rfl, by omega, by omega, fiCanon_po_n_fit hfit, ?_, ?_⟩
  · rw [hn, Std.ExtHashMap.sep_emp]; exact hm
  · intro r m' hpost hm'
    rw [hn, Std.ExtHashMap.sep_emp] at hm'
    exact ⟨hpost, hm'⟩

/-- Parametric canonical `FI6`-ready base-0 `Func.wp` for `cec_hyb_check_fi` over any `(M, Γ)`. -/
public theorem cec_hyb_check_fi_base0_wp_of {M : Module} {Γ : Env}
    (hM : ModuleOk Γ M) (hEx : M.exits = [])
    (hFresh : "cec_hyb_check_fi" ∉ M.names)
    (hExtMem : cecCheckBytesHybridExtern.sig ∈ M.sigs)
    (hSpec : ∀ xs m Q X, cecCheckBytesHybridSpec xs m Q X →
      Γ "cec_check_bytes_hybrid" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Func.wp (Env.ofModule (cecHybFiModOf M) (cecHybFiEnvOf M Γ))
      cec_hyb_check_fi.body
      (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => CecHybFiBase0Post bs1 bs2 n r.1 m')
      (fun _ _ _ _ => False) := by
  have hOk := cecHybFiModOf_moduleOk hM hEx hFresh hExtMem hSpec
  have hMem := cecHybFiModOf_entry_mem M
  exact hOk.ofModule.wp_mem hMem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hMem),
      linkEntryEnv_entry (cecHybFiSpec_of_base0 bs1 bs2 n hfit)⟩

/-- Parametric Level-A operational determinism corollary at base-0 over any closed `(M, Γ)`. -/
public theorem cec_hyb_check_fi_base0_detOutcome_of {M : Module} {Γ : Env}
    (hM : ModuleOk Γ M) (hExt : M.externs = []) (hEx : M.exits = [])
    (hFresh : "cec_hyb_check_fi" ∉ M.names)
    (hExtMem : cecCheckBytesHybridExtern.sig ∈ M.sigs)
    (hSpec : ∀ xs m Q X, cecCheckBytesHybridSpec xs m Q X →
      Γ "cec_check_bytes_hybrid" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome (cecHybFiModOf M) cec_hyb_check_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    CecHybFiBase0Post bs1 bs2 n out.1.1 out.2 ∧
      ∃ fuel, interpFn (cecHybFiModOf M) fuel cec_hyb_check_fi
        (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) =
        .ok out.1 out.2 :=
  detOutcome_spec (cecHybFiModOf_moduleOk hM hEx hFresh hExtMem hSpec) hExt
    (cecHybFiModOf_entry_mem M)
    (linkEntryEnv_entry (cecHybFiSpec_of_base0 bs1 bs2 n hfit))

/-- Canonical `FI6`-ready base-0 `Func.wp` for `cec_hyb_check_fi` over plan-inlined
`cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod`, parametric in any validated
`pkg : AriscaWasmGuestPkg`, assuming only `hfit` and guest name disjointness/freshness: proves
`rc ∈ {20, 10, 0}`, `20 → MiterEquiv`, `10 → MiterNonEquiv`, and restored 3-buffer footprint. -/
public theorem cec_hyb_check_fi_base0_wp (pkg : AriscaWasmGuestPkg)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names)
    (hFreshGuest : "cec_hyb_check_fi" ∉ pkg.topoMod.names)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Func.wp
      (Env.ofModule
        (cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod)
        (cecHybFiClosedEnvOf pkg.topoMod (WasmSandboxEnvAny pkg.wm)
          cecHybPlanLinkedMod cecHybPlanLinkedEnv))
      cec_hyb_check_fi.body
      (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => CecHybFiBase0Post bs1 bs2 n r.1 m')
      (fun _ _ _ _ => False) :=
  cec_hyb_check_fi_base0_wp_of
    (cecHybClosedMod_moduleOk pkg hDisjK hDisjCec) rfl
    (not_mem_cecHybClosedModOf_names pkg inlinePlan_kissat_sigs hFreshGuest)
    (cecCheckBytesHybridExtern_sig_mem_closed pkg (kissatModule.inlinePlan fullPlan))
    (fun _ _ _ _ hsp =>
      cecHybClosedEnvOf_cecCheckBytesHybrid_of_spec pkg (kissatModule.inlinePlan fullPlan) hsp)
    bs1 bs2 n hfit

/-- Level-A operational determinism corollary at base-0 for plan-inlined
`cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod`, parametric in any validated
`pkg : AriscaWasmGuestPkg`, assuming only `hfit` and guest name disjointness/freshness:
`rc ∈ {20, 10, 0}`, `20 → MiterEquiv`, `10 → MiterNonEquiv`, restored 3-buffer footprint, and
finite-fuel termination. -/
public theorem cec_hyb_check_fi_base0_detOutcome (pkg : AriscaWasmGuestPkg)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names)
    (hFreshGuest : "cec_hyb_check_fi" ∉ pkg.topoMod.names)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome (cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod) cec_hyb_check_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    CecHybFiBase0Post bs1 bs2 n out.1.1 out.2 ∧
      ∃ fuel, interpFn (cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod) fuel cec_hyb_check_fi
        (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) =
        .ok out.1 out.2 :=
  cec_hyb_check_fi_base0_detOutcome_of
    (cecHybClosedMod_moduleOk pkg hDisjK hDisjCec) pkg.externs_nil rfl
    (not_mem_cecHybClosedModOf_names pkg inlinePlan_kissat_sigs hFreshGuest)
    (cecCheckBytesHybridExtern_sig_mem_closed pkg (kissatModule.inlinePlan fullPlan))
    (fun _ _ _ _ hsp =>
      cecHybClosedEnvOf_cecCheckBytesHybrid_of_spec pkg (kissatModule.inlinePlan fullPlan) hsp)
    bs1 bs2 n hfit

end LeanQbe.T.Examples.FastInterp
