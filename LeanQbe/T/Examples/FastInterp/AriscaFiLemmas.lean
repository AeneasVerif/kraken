/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.AriscaFi
public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.Det.Frame
public import LeanQbe.T.Examples.Arisca.Proofs.Full
import LeanQbe.T.Examples.Arisca.Proofs.Driver.arisca_check_bytes
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# Arisca FastInterp Base-0 Wrapper Proofs (`FastInterp.AriscaFiLemmas`)

Proofs for `FastInterp.AriscaFi` (`0` definitions, `<= std3` axioms):
1. `arisca_check_fi_sig`, `arisca_check_fi_wf`, `arisca_check_fi_callsOk`,
   `ariscaFiWrapMod_checkAcyclic`.
2. `ariscaModule_rc_ok`: return-code-strengthened `ModuleOk` for `ariscaModule` reusing
   `ariscaModule_ok` and `arisca_check_bytes_rc_wp` (zero edits to `Arisca/`).
3. `arisca_check_fi_wp` and `ariscaFiMod_moduleOk` via `moduleOk_linkEntry` (`ModuleOk.link`).
4. Canonical `FI6`-ready base-0 `Func.wp` (`arisca_check_fi_base0_wp`) and Level-A `detOutcome`
   corollary (`arisca_check_fi_base0_detOutcome`) proving `rc ∈ {0, 20}` and
   `rc = 20 → ariscaCircuitProp ...`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Full
open LeanQbe.T.Examples.Arisca.Proofs.Driver

/-! ## 1. Well-Formedness, Signature & Module Structural Facts -/

public theorem arisca_check_fi_sig :
    arisca_check_fi.name = "arisca_check_fi" ∧
    arisca_check_fi.as = [i64, i64, i64, i64, i64, i64] ∧
    arisca_check_fi.rs = [i64] :=
  ⟨rfl, rfl, rfl⟩

public theorem arisca_check_fi_wf : arisca_check_fi.Wf := by
  change Func.Wf arisca_check_fi_body
  c0_wf_reify

public theorem arisca_check_fi_callsOk :
    arisca_check_fi.callsOk [ariscaCheckBytesExtern.sig] [] := by
  simp [Fn.callsOk, arisca_check_fi, arisca_check_fi_body, Expr.callsOk,
    ariscaCheckBytesExtern, Extern.sig]

public theorem ariscaFiWrapMod_checkAcyclic : ariscaFiWrapMod.checkAcyclic = true := by
  c0_kernel_rfl

public theorem ariscaFiMod_externs : ariscaFiMod.externs = [] := rfl

public theorem ariscaFiMod_entry_mem : arisca_check_fi ∈ ariscaFiMod.fns :=
  entry_mem_linkEntry ariscaModule arisca_check_fi ariscaCheckBytesExtern

/-! ## 2. Return-Code-Strengthened `ModuleOk` for `ariscaModule` -/

private theorem eq_of_mem_nodup_name {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {f g : Fn} (hf : f ∈ fs) (hg : g ∈ fs) (hnm : f.name = g.name) : f = g := by
  induction fs with
  | nil => nomatch hf
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact absurd (hnm ▸ List.mem_map_of_mem hg') hnd.1
    · exact absurd (hnm.symm ▸ List.mem_map_of_mem hf') hnd.1
    · exact ih hnd.2 hf' hg'

private theorem ariscaCheckBytesFn_mem_mod :
    (⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      Arisca.Src.Driver.arisca_check_bytes_body⟩ : Fn) ∈ ariscaModule.fns := by
  have hmem : (⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      Arisca.Src.Driver.arisca_check_bytes_body⟩ : Fn) ∈ Arisca.Src.Driver.fns :=
    List.mem_of_getElem? (i := 13) (by rfl)
  rw [ariscaModule_fns, ariscaFns]
  exact List.mem_append_right _ hmem

/-- `ModuleOk` for `ariscaModule` under `ariscaRcEnvOf ariscaEnv`, adding `rc ∈ {0, 20}` via
`arisca_check_bytes_rc_wp` without modifying `Arisca/`. -/
public theorem ariscaModule_rc_ok : ModuleOk (ariscaRcEnvOf ariscaEnv) ariscaModule := by
  refine ⟨ariscaModule_ok.nodup, fun pre fn post hsplit => ?_⟩
  have hbase := ariscaModule_ok.fnsOk pre fn post hsplit
  refine ⟨hbase.1, hbase.2.1, fun xs m Q X h => ?_⟩
  rcases h with hOrig | ⟨has, hrs, hnm, hrc⟩
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg) (hbase.2.2 xs m Q X hOrig)
  · have hnd : (ariscaModule.fns.map Fn.name).Nodup :=
      (List.nodup_append.mp ariscaModule_ok.nodup).1
    have hfnMem : fn ∈ ariscaModule.fns := by rw [hsplit]; exact List.mem_append_right _ (.head _)
    have hfnEq : fn = ⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
        Arisca.Src.Driver.arisca_check_bytes_body⟩ :=
      eq_of_mem_nodup_name hnd hfnMem ariscaCheckBytesFn_mem_mod hnm
    subst hfnEq
    cases has; cases hrs
    rcases xs with ⟨aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩⟩
    rcases hrc with ⟨aigBytes, artBytes, R, haigLen, hartLen, hm, hQ⟩
    have hMain : ∀ ys m' Q' X', arCheckMainSpec ys m' Q' X' →
        ariscaRcEnvOf ariscaEnv "ar_check_main" [i64, i64, i64, i64, i64] [.bool] ys m' Q' X' :=
      fun ys m' Q' X' hM => Or.inl (ariscaEnv_row_at 43
        ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool], arCheckMainSpec, true⟩
        (by rfl) (fun _ _ _ _ hx => hx) ys m' Q' X' hM)
    exact arisca_check_bytes_rc_wp (ariscaRcEnvOf ariscaEnv) hMain haigLen hartLen hm hQ

/-- Exit-insensitivity of `ariscaRcEnvOf ariscaEnv`. -/
public theorem ariscaRcEnv_noExit :
    ∀ f as bs xs m Q X X',
      ariscaRcEnvOf ariscaEnv f as bs xs m Q X → ariscaRcEnvOf ariscaEnv f as bs xs m Q X' := by
  intro f as bs xs m Q X X' h
  rcases h with hOrig | ⟨has, hrs, hnm, hrc⟩
  · exact Or.inl (ariscaEnv_noExit f as bs xs m Q X X' hOrig)
  · exact Or.inr ⟨has, hrs, hnm, hrc⟩

/-! ## 3. Core WP Proof for `arisca_check_fi` & `ModuleOk` via `ModuleOk.link` -/

/-- WP soundness for `arisca_check_fi` against any environment providing
`ariscaCheckBytesRcSpec` on `"arisca_check_bytes"`. -/
public theorem arisca_check_fi_wp (Γ : Env)
    (hExt : ∀ xs m Q X,
      ariscaCheckBytesRcSpec xs m Q X →
      Γ "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, ariscaFiSpec xs m Q X → Func.wp Γ arisca_check_fi.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X
    ⟨bs1, bs2, R, rfl, rfl, rfl, hbs1_lt, hbs2_lt, hpo_fit, hm, hQ⟩
  refine wrap6_wp_of_reify (callee := "arisca_check_bytes")
    (by funext _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩; rfl) rfl Γ
    (fun bs1 bs2 _ _ _ r => AriscaFiPost bs1 bs2 r)
    (fun _ _ _ _ _ _ => ⟨Or.inl rfl, fun h => absurd h (by decide)⟩)
    ?_ bs1 bs2 p2 po n R m Q X hbs1_lt hbs2_lt hpo_fit hm hQ
  intro bs1' bs2' p2' po' n' R' m' Q' X' h16 hbs1' hbs2' _ _ hm' hQ'
  have hpay_len : (BitVec.ofNat 64 (bs1'.length - 16)).toNat = (FiHdr.payload bs1').length := by
    rw [bv64_toNat_ofNat_lt (by omega)]; simp [FiHdr.payload, fiHdrSize]
  have hlen2 := bv64_toNat_ofNat_lt hbs2'
  have hcap_nat := bv64_toNat_ofNat_lt (by have := n'.isLt; omega :
    n'.toNat - fiAlign64PadNat po'.toNat < 2 ^ 64)
  refine hExt _ m' Q' X' ⟨FiHdr.payload bs1', bs2', R', hpay_len, hlen2, hcap_nat.symm ▸ hm', ?_⟩
  intro ret m'' hdom h20 hm''
  rw [hcap_nat] at hm''
  exact hQ' ret m'' ⟨hdom, h20⟩ hm''

private theorem arisca_check_fi_fresh_bool :
    !ariscaModule.names.elem "arisca_check_fi" = true := by
  t_kernel_rfl

private theorem arisca_check_fi_fresh : "arisca_check_fi" ∉ ariscaModule.names :=
  not_mem_of_elem_false arisca_check_fi_fresh_bool

private theorem ariscaCheckBytesExtern_mem_sigs :
    ariscaCheckBytesExtern.sig ∈ ariscaModule.sigs :=
  List.mem_append_left _ (List.mem_map.mpr
    ⟨⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      Arisca.Src.Driver.arisca_check_bytes_body⟩, ariscaCheckBytesFn_mem_mod, rfl⟩)

/-- Closed `ModuleOk` for `ariscaFiMod` (`ariscaModule.link ariscaFiWrapMod`) via
`moduleOk_linkEntry` (`ModuleOk.link`). -/
public theorem ariscaFiMod_moduleOk :
    ModuleOk (ariscaFiEnvOf ariscaModule ariscaEnv) ariscaFiMod := by
  refine moduleOk_linkEntry ariscaModule_rc_ok rfl arisca_check_fi_fresh
    ariscaCheckBytesExtern_mem_sigs arisca_check_fi_wf arisca_check_fi_callsOk ?_
  refine arisca_check_fi_wp _ fun xs m Q X hrc => ?_
  exact fiEntryWrapEnv_has_ext arisca_check_fi ariscaCheckBytesExtern ariscaFiSpec _ xs m Q X
    (Or.inr ⟨rfl, rfl, rfl, hrc⟩)

/-- Exit-insensitivity of `ariscaFiEnvOf ariscaModule ariscaEnv`. -/
public theorem ariscaFiEnv_noExit :
    ∀ f as bs xs m Q X X',
      ariscaFiEnvOf ariscaModule ariscaEnv f as bs xs m Q X →
      ariscaFiEnvOf ariscaModule ariscaEnv f as bs xs m Q X' :=
  linkEntryEnv_noExit (by decide) (fun _ _ _ _ _ h => h)
    (fun f as bs xs m Q X X' _ h => ariscaRcEnv_noExit f as bs xs m Q X X' h)

/-! ## 4. Canonical `FI6`-Ready Base-0 `Func.wp` & Level-A `detOutcome` Corollaries -/

private theorem ariscaFiSpec_of_base0 (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    ariscaFiSpec (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => AriscaFiBase0Post bs1 bs2 n r.1 m') (fun _ _ _ _ => False) := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  refine ⟨bs1, bs2, emp, rfl, rfl, rfl, by omega, by omega, fiCanon_po_n_fit hfit, ?_, ?_⟩
  · rw [hn, Std.ExtHashMap.sep_emp]; exact hm
  · intro r m' hpost hm'
    rw [hn, Std.ExtHashMap.sep_emp] at hm'
    exact ⟨hpost, hm'⟩

/-- Canonical `FI6`-ready base-0 `Func.wp` for `arisca_check_fi`: proves `rc ∈ {0, 20}`,
`rc = 20 → ariscaCircuitProp ...`, and restored base-0 memory at
`(0, len1, len1, len2, len1+len2, n)`. -/
public theorem arisca_check_fi_base0_wp (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Func.wp (Env.ofModule ariscaFiMod (ariscaFiEnvOf ariscaModule ariscaEnv))
      arisca_check_fi.body
      (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => AriscaFiBase0Post bs1 bs2 n r.1 m')
      (fun _ _ _ _ => False) :=
  ariscaFiMod_moduleOk.ofModule.wp_mem ariscaFiMod_entry_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem ariscaFiMod_entry_mem),
      linkEntryEnv_entry (ariscaFiSpec_of_base0 bs1 bs2 n hfit)⟩

/-- Level-A operational determinism corollary at base-0 for `ariscaFiMod`: `detOutcome`
satisfies `AriscaFiBase0Post` (`rc ∈ {0, 20}`, `20 → ariscaCircuitProp`) and terminates in
finite fuel. -/
public theorem arisca_check_fi_base0_detOutcome (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome ariscaFiMod arisca_check_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    AriscaFiBase0Post bs1 bs2 n out.1.1 out.2 ∧
      ∃ fuel, interpFn ariscaFiMod fuel arisca_check_fi
        (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) =
        .ok out.1 out.2 := by
  haveI : ModuleNoStackAlloc ariscaFiMod := ⟨by t_kernel_rfl⟩
  exact detOutcome_spec ariscaFiMod_moduleOk rfl ariscaFiMod_entry_mem
    (linkEntryEnv_entry (ariscaFiSpec_of_base0 bs1 bs2 n hfit))

end LeanQbe.T.Examples.FastInterp
