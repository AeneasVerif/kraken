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
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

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
open LeanQbe.T.C0HeadStep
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

public theorem ariscaFiMod_exits : ariscaFiMod.exits = [] := rfl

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

/-- WP soundness for `arisca_check_fi` against any environment providing
`ariscaCheckBytesRcSpec` on `"arisca_check_bytes"`. -/
public theorem arisca_check_fi_wp (Γ : Env)
    (hExt : ∀ xs m Q X,
      ariscaCheckBytesRcSpec xs m Q X →
      Γ "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, ariscaFiSpec xs m Q X → Func.wp Γ arisca_check_fi.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X
    ⟨bs1, bs2, R, rfl, rfl, rfl, hbs1_lt, hbs2_lt, hpo_fit, hm, hQ⟩
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt]
  have hlen2 : (BitVec.ofNat 64 bs2.length).toNat = bs2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs2_lt]
  have hzero : AriscaFiPost bs1 bs2 0#64 := ⟨Or.inl rfl, fun h => absurd h (by decide)⟩
  change Func.wp Γ arisca_check_fi_body _ m Q X
  unfold Func.wp arisca_check_fi_body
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
  have hmem_eq :
      (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) =
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆
        (bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R)) := by
    rw [bytes_zero_split16 h16 (by omega), region_align64_split hpo_fit hpad]
    unfold fiInnerInPtr
    ac_rfl
  have hm_in :
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆
        (bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R)) m := by
    rwa [← hmem_eq]
  have harg_in : (0#64 : BitVec 64) + 16#64 = fiInnerInPtr := rfl
  have harg_len1 : BitVec.ofNat 64 bs1.length - 16#64 = BitVec.ofNat 64 (bs1.length - 16) :=
    bv64_sub16_ofNat h16 hbs1_lt
  have harg_cap : n - (fiAlign64Bv po - po) =
      BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat) :=
    bv64_sub_pad_of_le hpo_fit hle
  have hpay_len : (BitVec.ofNat 64 (bs1.length - 16)).toNat = (FiHdr.payload bs1).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [FiHdr.payload, fiHdrSize]
  have hcap_nat : (BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat)).toNat =
      n.toNat - fiAlign64PadNat po.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := n.isLt; omega)]
  refine ⟨fun rs m' => AriscaFiPost bs1 bs2 rs.1 ∧
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆ bytes p2 bs2 ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆
        (bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R)) m',
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · dsimp only [Arg.val]
    change Γ "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      ((0#64 : BitVec 64) + 16#64, BitVec.ofNat 64 bs1.length - 16#64,
        p2, BitVec.ofNat 64 bs2.length, fiAlign64Bv po, n - (fiAlign64Bv po - po), ()) m _ X
    rw [harg_in, harg_len1, harg_cap]
    refine hExt _ m _ X ⟨FiHdr.payload bs1, bs2,
      bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R,
      hpay_len, hlen2, ?_, ?_⟩
    · rw [hcap_nat]; exact hm_in
    · intro ret m' hdom h20 hm'
      rw [hcap_nat] at hm'
      exact ⟨⟨hdom, h20⟩, hm'⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨hpost, hm'⟩
    c0_hstraight
    rw [← hmem_eq] at hm'
    exact hQ r m' hpost hm'

private theorem arisca_check_fi_fresh_bool :
    !ariscaModule.names.elem "arisca_check_fi" = true := by
  t_kernel_rfl

private theorem arisca_check_fi_fresh : "arisca_check_fi" ∉ ariscaModule.names := by
  intro hmem
  have h := arisca_check_fi_fresh_bool
  rw [List.elem_eq_true_of_mem hmem] at h
  cases h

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
      ariscaFiEnvOf ariscaModule ariscaEnv f as bs xs m Q X' := by
  have hne : arisca_check_fi.name ≠ ariscaCheckBytesExtern.name := by decide
  refine Env.linkUnion_noExit
    (fun f as bs xs m Q X X' _ h => ariscaRcEnv_noExit f as bs xs m Q X X' h) ?_
  intro f as bs xs m Q X X' hsig hG
  simp only [fiEntryWrapMod, List.map_cons, List.map_nil, List.mem_singleton] at hsig
  rcases hG with ⟨has, hrs, hnm, hsp⟩ | ⟨_, _, hnm, _⟩
  · exact Or.inl ⟨has, hrs, hnm, hsp⟩
  · exact absurd (by simpa [Fn.sig] using (congrArg Prod.fst hsig).symm.trans hnm) hne

/-! ## 4. Canonical `FI6`-Ready Base-0 `Func.wp` & Level-A `detOutcome` Corollaries -/

private theorem fiCanon_po_n_fit {len1 len2 n : Nat} (hfit : len1 + len2 + n < 2 ^ 64) :
    (fiPtrOut len1 len2).toNat + (BitVec.ofNat 64 n).toNat < 2 ^ 64 := by
  unfold fiPtrOut
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact hfit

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
        .ok out.1 out.2 :=
  detOutcome_spec ariscaFiMod_moduleOk rfl ariscaFiMod_entry_mem
    (linkEntryEnv_entry (ariscaFiSpec_of_base0 bs1 bs2 n hfit))

end LeanQbe.T.Examples.FastInterp
