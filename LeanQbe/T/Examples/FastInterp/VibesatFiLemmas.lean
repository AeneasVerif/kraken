/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.VibesatFi
public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.Det.Frame
public import LeanQbe.T.Examples.Vibesat.Proofs.Full
public import LeanQbe.T.Examples.Vibesat.DetReloc.DetEnv
import LeanQbe.T.FastInterp.DetBridgeLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Vibesat FastInterp Base-0 Wrapper Proofs (`FastInterp.VibesatFiLemmas`)

Proofs for `FastInterp.VibesatFi` (`0` definitions aside from runtime-compiled `Verified6` bundles,
`<= std3` axioms, `0` unsafe, `0` ISA imports, parametric over BOTH any `KissatUnsatPkg`/
`KissatDualPkg` and any validated acyclic Wasm guest linked via `vibesatLinkedMod` or
`linkGuestWithHost` — NEVER unfolds the `472`-fn host):
1. Structural facts (`vibesat_solve_fi_{sig,wf,callsOk}`, `vibesatFiWrapMod_checkAcyclic`,
   `linkGuestWithHost_eq_vibesatLinkedMod`, `vibesatHostFns_no_vibesat_solve_fi`).
2. `vibesat_solve_fi_wp_pass`, `vibesat_solve_fi_wp`, `vibesat_solve_fi_dual_wp`.
3. `ModuleOk` & base-0 `Spec6At` / `Verified6` / `runFastInterp*` soundness (`XPost := False`):
   - Generic over `P : KissatUnsatPkg` / `P : KissatDualPkg` (`vibesatFiModOf_moduleOk`,
     `vibesatFiModOfDual_moduleOk`, `vibesatFiPkg_verified6`).
   - Parametric over any validated acyclic Wasm guest (`vibesatLinkedMod_moduleOk`,
     `vibesatFiLinked_moduleOk`, `vibesatFi_spec6At`, `vibesatFi_verified6`,
     `vibesatFi_runFastInterpRc_sound`, `vibesatFi_runFastInterpWith_unsat`,
     `vibesatFi_runFastInterpWith_sound`, `vibesatFi_runFastInterpRc_eq_detOutcome`).
   - Direct `decodeNormalizeAndLowerWasm` + `linkGuestWithHost` specialization
     (`vibesatFiLinkedModOf_*`).
4. Pure-Lean checked-model soundness (`vibesatFiRecheckModel_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FastInterp
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Full
open LeanQbe.T.Examples.Vibesat.DetReloc


/-! ## 1. Well-Formedness, Signatures & Structural Facts -/

/-- Canonical signature of `vibesat_solve_fi`. -/
public theorem vibesat_solve_fi_sig :
    vibesat_solve_fi.name = "vibesat_solve_fi" ∧
    vibesat_solve_fi.as = [i64, i64, i64, i64, i64, i64] ∧
    vibesat_solve_fi.rs = [i64] :=
  ⟨rfl, rfl, rfl⟩

/-- PHOAS well-formedness of `vibesat_solve_fi`. -/
public theorem vibesat_solve_fi_wf : vibesat_solve_fi.Wf := by
  change Func.Wf vibesat_solve_fi_body
  c0_wf_reify

/-- Call-signature safety of `vibesat_solve_fi` against `[vibesatSolveBytesExtern.sig]`. -/
public theorem vibesat_solve_fi_callsOk :
    vibesat_solve_fi.callsOk [vibesatSolveBytesExtern.sig] [] := by
  simp [Fn.callsOk, vibesat_solve_fi, vibesat_solve_fi_body, Expr.callsOk,
    vibesatSolveBytesExtern, Extern.sig]

/-- Standalone 1-function wrapper module `vibesatFiWrapMod` is acyclic. -/
public theorem vibesatFiWrapMod_checkAcyclic : vibesatFiWrapMod.checkAcyclic = true := by
  c0_kernel_rfl

/-- `vibesatFiModOf M` preserves `M.externs`. -/
public theorem vibesatFiModOf_externs (M : Module) :
    (vibesatFiModOf M).externs = M.externs := rfl

/-- `vibesatFiModOf M` has `exits = []`. -/
public theorem vibesatFiModOf_exits (M : Module) :
    (vibesatFiModOf M).exits = [] := rfl

/-- `vibesat_solve_fi` is a member of `(vibesatFiModOf M).fns`. -/
public theorem vibesatFiModOf_entry_mem (M : Module) :
    vibesat_solve_fi ∈ (vibesatFiModOf M).fns :=
  entry_mem_linkEntry M vibesat_solve_fi vibesatSolveBytesExtern

/-- `vibesatFiLinkedModOf guestFns` is closed (`externs = []`). -/
public theorem vibesatFiLinkedModOf_externs (guestFns : List Fn) :
    (vibesatFiLinkedModOf guestFns).externs = [] := rfl

/-- `vibesatFiLinkedModOf guestFns` has `exits = []`. -/
public theorem vibesatFiLinkedModOf_exits (guestFns : List Fn) :
    (vibesatFiLinkedModOf guestFns).exits = [] := rfl

/-- `vibesat_solve_fi` is a member of `(vibesatFiLinkedModOf guestFns).fns`. -/
public theorem vibesatFiLinkedModOf_entry_mem (guestFns : List Fn) :
    vibesat_solve_fi ∈ (vibesatFiLinkedModOf guestFns).fns :=
  vibesatFiModOf_entry_mem (linkGuestWithHost guestFns)

/-- `linkGuestWithHost guestFns` is definitionally equal to
`vibesatLinkedMod (vibesatTopoGuestMod guestFns)`. -/
public theorem linkGuestWithHost_eq_vibesatLinkedMod (guestFns : List Fn) :
    linkGuestWithHost guestFns = vibesatLinkedMod (vibesatTopoGuestMod guestFns) := rfl

/-- `vibesatFiLinkedModOf guestFns` is definitionally equal to
`vibesatFiModOf (vibesatLinkedMod (vibesatTopoGuestMod guestFns))`. -/
public theorem vibesatFiLinkedModOf_eq_fiLinked (guestFns : List Fn) :
    vibesatFiLinkedModOf guestFns =
      vibesatFiModOf (vibesatLinkedMod (vibesatTopoGuestMod guestFns)) := rfl

/-- When `topoMod.externs = []`, `vibesatLinkedMod topoMod` coincides with
`topoMod.link vibesatHostModule`. -/
public theorem vibesatLinkedMod_eq_closed {topoMod : Module} (hext : topoMod.externs = [])
    (hro : topoMod.rodata = [] := by rfl) :
    vibesatLinkedMod topoMod = topoMod.link vibesatHostModule := by
  cases topoMod
  simp only [vibesatLinkedMod, Module.link, vibesatHostModule] at hext hro ⊢
  rw [hext, hro]; simp

private theorem vibesatHostSpecs_no_vibesat_solve_fi :
    !(vibesatHostSpecs.map SpecEntry.name).elem "vibesat_solve_fi" = true := by
  t_kernel_rfl

/-- `"vibesat_solve_fi"` does not occur in `vibesatHostFns.map Fn.name`. -/
public theorem vibesatHostFns_no_vibesat_solve_fi :
    "vibesat_solve_fi" ∉ vibesatHostFns.map Fn.name := by
  intro hm
  rw [← vibesatHostSpecs_names] at hm
  have h := vibesatHostSpecs_no_vibesat_solve_fi
  rw [List.elem_eq_true_of_mem hm] at h
  cases h

/-- Freshness of `"vibesat_solve_fi"` in `vibesatLinkedMod topoMod` reduces to freshness in
`topoMod.fns.map Fn.name`. -/
public theorem vibesatLinkedMod_fresh_fi {topoMod : Module}
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name) :
    "vibesat_solve_fi" ∉ (vibesatLinkedMod topoMod).names := by
  simp only [Module.names, vibesatLinkedMod, List.map_nil, List.append_nil, List.map_append,
    List.mem_append, not_or]
  exact ⟨hFresh, vibesatHostFns_no_vibesat_solve_fi⟩

/-- `vibesatSolveBytesExtern.sig` belongs to `(vibesatLinkedMod topoMod).sigs`. -/
public theorem vibesatSolveBytesExtern_sig_mem_linked (topoMod : Module) :
    vibesatSolveBytesExtern.sig ∈ (vibesatLinkedMod topoMod).sigs := by
  have hsig : vibesat_solve_bytes.sig = vibesatSolveBytesExtern.sig := rfl
  refine List.mem_append_left _ (hsig ▸ List.mem_map_of_mem ?_)
  exact List.mem_append_right _ vibesat_solve_bytes_mem_entry

/-! ## 2. Arithmetic & Core Pass-Through WP Proof (`vibesat_solve_fi_wp_pass`) -/

/-- Pass-through WP soundness for `vibesat_solve_fi_body` under any caller postcondition
`(Q, X)` satisfied by early-return `0#64` (preserving `m`) and by the aligned inner
`vibesat_solve_bytes` call. Shared between specification WP and Theorem B framing. -/
public theorem vibesat_solve_fi_wp_pass (Γ : Env)
    (bs1 : List UInt8) (p2 len2 po n : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hbs_lt : bs1.length < 2 ^ 64) (hpo_fit : po.toNat + n.toNat < 2 ^ 64)
    (hm : (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m)
    (hEarly : (bs1.length < 16 ∨ n.toNat < fiAlign64PadNat po.toNat) → Q (0#64, ()) m)
    (hInner : 16 ≤ bs1.length → fiAlign64PadNat po.toNat ≤ n.toNat →
      Γ "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
        (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), fiAlign64Bv po,
          BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat), readU64LE bs1 0, ()) m Q X) :
    Func.wp Γ vibesat_solve_fi.body
      (0#64, BitVec.ofNat 64 bs1.length, p2, len2, po, n, ()) m Q X := by
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
  change Func.wp Γ vibesat_solve_fi_body
    (0#64, BitVec.ofNat 64 bs1.length, p2, len2, po, n, ()) m Q X
  unfold Func.wp vibesat_solve_fi_body
  c0_hstraight
  refine wp_jnz_iff (bs1.length < 16)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, hlen1]; rfl)
    (fun hlt => by c0_hstraight; exact hEarly (Or.inl hlt)) ?_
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
      exact hEarly (Or.inr hbad)) ?_
  intro hle_raw
  have hle : (fiAlign64Bv po - po).toNat ≤ n.toNat := by omega
  have hpad : fiAlign64PadNat po.toNat ≤ n.toNat := (fiAlign64Bv_sub_le_iff hpo_fit).mp hle
  have hm_top : (bytes 0#64 bs1 ⋆ (region po n.toNat ⋆ R)) m := by fperm hm
  have hld := loadVal_bytes_u64_zero_readU64LE (by omega) (by omega) hm_top
  refine ⟨readU64LE bs1 0, hld, ?_⟩
  c0_hstraight
  have harg_in : (0#64 : BitVec 64) + 16#64 = fiInnerInPtr := rfl
  have harg_len : BitVec.ofNat 64 bs1.length - 16#64 = BitVec.ofNat 64 (bs1.length - 16) :=
    bv64_sub16_ofNat h16 hbs_lt
  have harg_cap : n - (fiAlign64Bv po - po) =
      BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat) :=
    bv64_sub_pad_of_le hpo_fit hle
  refine ⟨Q, X, ?_, ?_, fun _ _ _ _ h => h⟩
  · dsimp only [Arg.val]
    change Γ "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      ((0#64 : BitVec 64) + 16#64, BitVec.ofNat 64 bs1.length - 16#64,
        fiAlign64Bv po, n - (fiAlign64Bv po - po), readU64LE bs1 0, ()) m Q X
    rw [harg_in, harg_len, harg_cap]
    exact hInner h16 hpad
  · rintro ⟨r, ⟨⟩⟩ m' hq
    c0_hstraight
    exact hq

private theorem vibesat_solve_fi_wp_core (Γ : Env)
    (PostPred : List UInt8 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (hZero : ∀ bs1 po n,
      (bs1.length < 16 ∨ n.toNat < fiAlign64PadNat po.toNat) → PostPred bs1 po n 0#64)
    (hCall : ∀ (bs1 : List UInt8) (po n : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      16 ≤ bs1.length → bs1.length < 2 ^ 64 →
      po.toNat + n.toNat < 2 ^ 64 → fiAlign64PadNat po.toNat ≤ n.toNat →
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ R) m →
      (∀ r m', PostPred bs1 po n r →
        (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
          region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆ R) m' → Q (r, ()) m') →
      Γ "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
        (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), fiAlign64Bv po,
          BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat), readU64LE bs1 0, ()) m Q X) :
    ∀ (bs1 : List UInt8) (p2 len2 po n : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      bs1.length < 2 ^ 64 → po.toNat + n.toNat < 2 ^ 64 →
      (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m →
      (∀ r m', PostPred bs1 po n r → (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m' → Q (r, ()) m') →
      Func.wp Γ vibesat_solve_fi.body
        (0#64, BitVec.ofNat 64 bs1.length, p2, len2, po, n, ()) m Q X := by
  intro bs1 p2 len2 po n R m Q X hbs_lt hpo_fit hm hQ
  refine vibesat_solve_fi_wp_pass Γ bs1 p2 len2 po n R m Q X hbs_lt hpo_fit hm
    (fun hbad => hQ 0#64 m (hZero bs1 po n hbad) hm) (fun h16 hpad => ?_)
  have hmem_eq :
      (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) =
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆
        (bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R)) := by
    rw [bytes_zero_split16 h16 (by omega), region_align64_split hpo_fit hpad]
    sep_perm [fiInnerInPtr]
  have hm_in :
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆
        (bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R)) m := by
    rwa [← hmem_eq]
  refine hCall bs1 po n _ m Q X h16 hbs_lt hpo_fit hpad hm_in fun r m' hpost hm' => ?_
  rw [← hmem_eq] at hm'
  exact hQ r m' hpost hm'

private theorem vibesat_inner_bounds {bs1 : List UInt8} {po n : BitVec 64}
    (h16 : 16 ≤ bs1.length) (hbs_lt : bs1.length < 2 ^ 64)
    (hpo_fit : po.toNat + n.toNat < 2 ^ 64) (hpad : fiAlign64PadNat po.toNat ≤ n.toNat) :
    (FiHdr.payload bs1).length = bs1.length - 16 ∧
    fiInnerInPtr.toNat + (FiHdr.payload bs1).length < 2 ^ 64 ∧
    (fiAlign64Bv po).toNat + (n.toNat - fiAlign64PadNat po.toNat) < 2 ^ 64 := by
  have hle := (fiAlign64Bv_sub_le_iff hpo_fit).mpr hpad
  have hin_len : (FiHdr.payload bs1).length = bs1.length - 16 := by simp [FiHdr.payload, fiHdrSize]
  refine ⟨hin_len, ?_, ?_⟩
  · rw [hin_len]; change 16 + (bs1.length - 16) < 2 ^ 64; omega
  · rw [fiAlign64Bv_work_fit_of_le hpo_fit hle]; exact hpo_fit

/-- UNSAT-only + `UnitUnsatForced` WP soundness for `vibesat_solve_fi` against ANY
`P : KissatUnsatPkg` (e.g. `vibesatUnsatPkg`). -/
public theorem vibesat_solve_fi_wp (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "vibesat_solve_bytes")
    (Γ : Env)
    (hExt : ∀ xs m Q X,
      P.env "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X →
      Γ "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, vibesatFiSpec xs m Q X → Func.wp Γ vibesat_solve_fi.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X ⟨bs1, R, rfl, rfl, hbs_lt, hpo_fit, hm, hQ⟩
  refine vibesat_solve_fi_wp_core Γ VibesatFiPost ?_ ?_ bs1 p2 len2 po n R m Q X
    hbs_lt hpo_fit hm hQ
  · intro bs1' po' n' hbad
    refine ⟨Or.inl rfl, fun h => absurd h (by decide), fun h16 hpad _ => by omega⟩
  · intro bs1' po' n' R' m' Q' X' h16 hbs_lt' hpo_fit' hpad' hm' hQ'
    obtain ⟨hin_len, hin_fit, hw_fit⟩ := vibesat_inner_bounds h16 hbs_lt' hpo_fit' hpad'
    refine hExt _ m' Q' X' ?_
    rw [← hEntry, ← hin_len]
    refine P.solve_intro hin_fit hw_fit hm' fun r m'' hdom h20 hunit hm'' => ?_
    refine hQ' r m'' ⟨hdom, h20, fun _ _ hu => ?_⟩ hm''
    rcases hu with ⟨mv, nc, i0, hc, hw, hfl, hsz, hi0, hhdr, htr⟩
    exact hunit mv nc i0 hc hw hfl hsz hi0 hhdr htr

/-- Dual SAT+UNSAT + `UnitUnsatForced` WP soundness for `vibesat_solve_fi` against ANY
`P : KissatDualPkg` (e.g. `vibesatDualPkg`). -/
public theorem vibesat_solve_fi_dual_wp (P : KissatDualPkg)
    (hEntry : P.entryFn = "vibesat_solve_bytes")
    (Γ : Env)
    (hExt : ∀ xs m Q X,
      P.env "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X →
      Γ "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, vibesatFiDualSpec xs m Q X → Func.wp Γ vibesat_solve_fi.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X ⟨bs1, R, rfl, rfl, hbs_lt, hpo_fit, hm, hQ⟩
  refine vibesat_solve_fi_wp_core Γ VibesatFiDualPost ?_ ?_ bs1 p2 len2 po n R m Q X
    hbs_lt hpo_fit hm hQ
  · intro bs1' po' n' hbad
    refine ⟨⟨Or.inl rfl, fun h => absurd h (by decide), fun h16 hpad _ => by omega⟩,
      fun h => absurd h (by decide)⟩
  · intro bs1' po' n' R' m' Q' X' h16 hbs_lt' hpo_fit' hpad' hm' hQ'
    obtain ⟨hin_len, hin_fit, hw_fit⟩ := vibesat_inner_bounds h16 hbs_lt' hpo_fit' hpad'
    refine hExt _ m' Q' X' ?_
    rw [← hEntry, ← hin_len]
    refine P.solve_dual_intro hin_fit hw_fit hm' fun r m'' hdom h20 h10 hunit hm'' => ?_
    refine hQ' r m'' ⟨⟨hdom, h20, fun _ _ hu => ?_⟩, h10⟩ hm''
    rcases hu with ⟨mv, nc, i0, hc, hw, hfl, hsz, hi0, hhdr, htr⟩
    exact hunit mv nc i0 hc hw hfl hsz hi0 hhdr htr

/-! ## 3. Generic Package `ModuleOk` & Closed Wasm-Guest+Host `ModuleOk` -/

private theorem pkg_entry_sig_mem (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "vibesat_solve_bytes") :
    vibesatSolveBytesExtern.sig ∈ P.mod.sigs := by
  have ⟨hnm, has, hrs⟩ := P.entryFn_sig
  have hsig : P.entryFn_fn.sig = vibesatSolveBytesExtern.sig := by
    simp [Fn.sig, vibesatSolveBytesExtern, Extern.sig, hnm, hEntry, has, hrs]
  exact List.mem_append_left _ (hsig ▸ List.mem_map_of_mem P.entry_mem)

/-- Generic `ModuleOk` for `vibesatFiModOf P.mod` against any `P : KissatUnsatPkg`. -/
public theorem vibesatFiModOf_moduleOk (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "vibesat_solve_bytes") (hEx : P.mod.exits = [])
    (hFresh : "vibesat_solve_fi" ∉ P.mod.names) :
    ModuleOk (vibesatFiUnsatEnvOf P.mod P.env) (vibesatFiModOf P.mod) := by
  refine moduleOk_linkEntry P.moduleOk hEx hFresh (pkg_entry_sig_mem P hEntry)
    vibesat_solve_fi_wf vibesat_solve_fi_callsOk ?_
  exact vibesat_solve_fi_wp P hEntry _
    (fiEntryWrapEnv_has_ext vibesat_solve_fi vibesatSolveBytesExtern vibesatFiSpec _)

/-- Generic dual SAT+UNSAT `ModuleOk` for `vibesatFiModOf P.mod` against any `P : KissatDualPkg`. -/
public theorem vibesatFiModOfDual_moduleOk (P : KissatDualPkg)
    (hEntry : P.entryFn = "vibesat_solve_bytes") (hEx : P.mod.exits = [])
    (hFresh : "vibesat_solve_fi" ∉ P.mod.names) :
    ModuleOk (vibesatFiEnvOf P.mod P.env) (vibesatFiModOf P.mod) := by
  refine moduleOk_linkEntry P.moduleOk hEx hFresh
    (pkg_entry_sig_mem P.toKissatUnsatPkg hEntry)
    vibesat_solve_fi_wf vibesat_solve_fi_callsOk ?_
  exact vibesat_solve_fi_dual_wp P hEntry _
    (fiEntryWrapEnv_has_ext vibesat_solve_fi vibesatSolveBytesExtern vibesatFiDualSpec _)

/-- Name uniqueness of `vibesatLinkedMod topoMod` derived from `hacyc`, `hext`, and host
disjointness `hdisj`. -/
public theorem vibesatLinkedMod_namesNodup_of_disj {topoMod : Module}
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostFns.map Fn.name) :
    ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup := by
  have hnd_g : (topoMod.fns.map Fn.name).Nodup := by
    have := Module.namesNodup_of_checkNamesNodup (Bool.and_eq_true_iff.mp hacyc).1
    simpa [Module.namesNodup, Module.names, hext] using this
  have hnd_hf : (vibesatHostFns.map Fn.name).Nodup :=
    (List.nodup_append.mp vibesatHostModule_namesNodup).1
  rw [List.map_append, List.nodup_append]
  refine ⟨hnd_g, hnd_hf, fun nm hg nm' hh heq => ?_⟩
  subst heq
  exact hdisj nm hg hh

/-- Closed `ModuleOk (vibesatFullEnv topoMod) (vibesatLinkedMod topoMod)` parametric over any
validated acyclic Wasm guest `topoMod` whose names are disjoint from `vibesatHostFns`. -/
public theorem vibesatLinkedMod_moduleOk {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostFns.map Fn.name) :
    ModuleOk (vibesatFullEnv topoMod) (vibesatLinkedMod topoMod) :=
  vibesatFullModuleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
    (vibesatLinkedMod_namesNodup_of_disj hacyc hext hdisj)

/-- Closed `ModuleOk` for `vibesatFiModOf (vibesatLinkedMod topoMod)` parametric over any
validated acyclic Wasm guest `topoMod` disjoint from `vibesatHostFns` and `"vibesat_solve_fi"`. -/
public theorem vibesatFiLinked_moduleOk {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name) :
    ModuleOk (vibesatFiEnvOf (vibesatLinkedMod topoMod) (vibesatFullEnv topoMod))
      (vibesatFiModOf (vibesatLinkedMod topoMod)) := by
  have hModOk := vibesatLinkedMod_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty
    hfEntry hdisj
  refine moduleOk_linkEntry hModOk rfl (vibesatLinkedMod_fresh_fi hFresh)
    (vibesatSolveBytesExtern_sig_mem_linked topoMod)
    vibesat_solve_fi_wf vibesat_solve_fi_callsOk ?_
  refine vibesat_solve_fi_dual_wp vibesatDualPkg rfl _ (fun xs m Q X h => ?_)
  exact fiEntryWrapEnv_has_ext vibesat_solve_fi vibesatSolveBytesExtern vibesatFiDualSpec
    (vibesatFullEnv topoMod "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
    xs m Q X (vibesatHostEnv_le_full topoMod _ _ _ xs m Q X h)

/-! ## 4. Canonical `FI6`-Ready Base-0 `Spec6At`, `Verified6` & `runFastInterp*` Soundness -/

private theorem vibesatFiDualSpec_of_base0 (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    vibesatFiDualSpec (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => VibesatFiBase0DualPost bs1 bs2 n r.1 m') (fun _ _ _ _ => False) := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  refine ⟨bs1, bytes (fiPtr2 bs1.length) bs2, rfl, rfl, by omega,
    fiCanon_po_n_fit hfit, by rw [hn]; fperm hm, fun _ _ hpost hm' => ?_⟩
  rw [hn] at hm'; exact ⟨hpost, by fperm hm'⟩

/-- Canonical `FI6`-ready base-0 `Func.wp` for `vibesat_solve_fi` over any closed
`vibesatFiModOf (vibesatLinkedMod topoMod)` (`XPost := False`). -/
public theorem vibesat_solve_fi_base0_wp {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Func.wp
      (Env.ofModule (vibesatFiModOf (vibesatLinkedMod topoMod))
        (vibesatFiEnvOf (vibesatLinkedMod topoMod) (vibesatFullEnv topoMod)))
      vibesat_solve_fi.body
      (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => VibesatFiBase0DualPost bs1 bs2 n r.1 m')
      (fun _ _ _ _ => False) := by
  have hOk := vibesatFiLinked_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
    hdisj hFresh
  have hMem := vibesatFiModOf_entry_mem (vibesatLinkedMod topoMod)
  exact hOk.ofModule.wp_mem hMem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hMem),
      linkEntryEnv_entry (vibesatFiDualSpec_of_base0 bs1 bs2 n hfit)⟩

/-- Level-A dual SAT+UNSAT operational determinism corollary at base-0 for any closed
`vibesatFiModOf (vibesatLinkedMod topoMod)`. -/
public theorem vibesat_solve_fi_base0_detOutcome {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name)
    [hnoG : ModuleNoStackAlloc topoMod]
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome (vibesatFiModOf (vibesatLinkedMod topoMod)) vibesat_solve_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    VibesatFiBase0DualPost bs1 bs2 n out.1.1 out.2 ∧
      ∃ fuel, interpFn (vibesatFiModOf (vibesatLinkedMod topoMod)) fuel vibesat_solve_fi
        (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) =
        .ok out.1 out.2 := by
  have hHostNoSa : ModuleNoStackAlloc vibesatHostModule :=
    ModuleNoStackAlloc.of_opsDet
      (Module.opsDet_of_exprOpsDet vibesatHostModule_wf (by t_kernel_rfl))
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) :=
    ⟨by simp only [vibesatLinkedMod, Module.noStackAlloc, List.all_append, Bool.and_eq_true]
        exact ⟨hnoG.noStackAlloc, hHostNoSa.noStackAlloc⟩⟩
  haveI : ModuleNoStackAlloc (vibesatFiModOf (vibesatLinkedMod topoMod)) :=
    linkEntry_noStackAlloc vibesat_solve_fi vibesatSolveBytesExtern rfl
  exact detOutcome_spec
    (vibesatFiLinked_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj
      hFresh)
    rfl (vibesatFiModOf_entry_mem (vibesatLinkedMod topoMod))
    (linkEntryEnv_entry (vibesatFiDualSpec_of_base0 bs1 bs2 n hfit))

/-- `Spec6At` (`XPost := False`) for `vibesatFiModOf (vibesatLinkedMod topoMod)` parametric over
any validated acyclic Wasm guest `topoMod`. -/
public theorem vibesatFi_spec6At {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name) :
    Spec6At
      (vibesatFiEnvOf (vibesatLinkedMod topoMod) (vibesatFullEnv topoMod))
      (vibesatFiModOf (vibesatLinkedMod topoMod))
      vibesat_solve_fi (fun _ _ _ => True) VibesatFiBase0DualPost := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact vibesat_solve_fi_base0_wp hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj
    hFresh bs1 bs2 n hfit

/-- Runtime-compiled `Verified6` bundle for `vibesatFiModOf (vibesatLinkedMod topoMod)`. -/
@[expose] public def vibesatFi_verified6 {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name)
    {prog : Prog}
    (hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod topoMod)) = .ok prog) :
    Verified6 :=
  Verified6.ofSpec
    (vibesatFiLinked_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj hFresh)
    rfl (vibesatFiModOf_entry_mem (vibesatLinkedMod topoMod))
    (vibesatFi_spec6At hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj hFresh) hc

/-- End-to-end dual SAT+UNSAT soundness of `runFastInterpRc` on
`vibesatFiModOf (vibesatLinkedMod topoMod)`: `rc ∈ {0, 10, 20}`, `rc = 20 → Unsat`,
and `rc = 10 → Sat`. -/
public theorem vibesatFi_runFastInterpRc_sound {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name)
    {prog : Prog}
    (hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod topoMod)) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc
      (vibesatFi_verified6 hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj hFresh
        hc)
      bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) := by
  intro rc
  obtain ⟨_, _, _, _, ⟨⟨hrcDom, h20, _⟩, h10⟩, _⟩ := runFastInterpRc_post
    (vibesatFi_verified6 hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj hFresh hc)
    bs1 bs2 n trivial hFit
  refine ⟨?_, fun h => h20 (congrArg UInt64.toBitVec h),
    fun h => h10 (congrArg UInt64.toBitVec h)⟩
  rcases hrcDom with h0' | h10' | h20'
  · exact Or.inl (u64_eq_of_bv64 h0')
  · exact Or.inr (Or.inl (u64_eq_of_bv64 h10'))
  · exact Or.inr (Or.inr (u64_eq_of_bv64 h20'))

/-- Zero-copy `runFastInterpWith` dual SAT+UNSAT soundness on
`vibesatFiModOf (vibesatLinkedMod topoMod)`. -/
public theorem vibesatFi_runFastInterpWith_sound {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name)
    {prog : Prog}
    (hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod topoMod)) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    runFastInterpWith
      (vibesatFi_verified6 hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj hFresh
        hc)
      bs1 bs2 n trivial hFit
      (fun rc _ =>
        (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
        (rc = 10 → ∃ cnf α,
          parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α)) := by
  obtain ⟨rc, mem', m', heq, _, _, ⟨⟨_, h20, _⟩, h10⟩, _⟩ := runFastInterpWith_sound
    (vibesatFi_verified6 hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj hFresh hc)
    bs1 bs2 n trivial hFit
    (fun rc _ =>
      (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
      (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α))
  rw [heq]
  exact ⟨fun h => h20 (congrArg UInt64.toBitVec h), fun h => h10 (congrArg UInt64.toBitVec h)⟩

/-- Zero-copy `runFastInterpWith` UNSAT soundness on `vibesatFiModOf (vibesatLinkedMod topoMod)`. -/
public theorem vibesatFi_runFastInterpWith_unsat {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name)
    {prog : Prog}
    (hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod topoMod)) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    runFastInterpWith
      (vibesatFi_verified6 hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj hFresh
        hc)
      bs1 bs2 n trivial hFit
      (fun rc _ => rc = 20 →
        ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) := by
  obtain ⟨rc, mem', m', heq, _, _, ⟨⟨_, h20, _⟩, _⟩, _⟩ := runFastInterpWith_sound
    (vibesatFi_verified6 hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj hFresh hc)
    bs1 bs2 n trivial hFit
    (fun rc _ => rc = 20 →
      ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat)
  rw [heq]
  exact fun h => h20 (congrArg UInt64.toBitVec h)

/-- Return-code agreement with `detOutcome` for `vibesatFiModOf (vibesatLinkedMod topoMod)`. -/
public theorem vibesatFi_runFastInterpRc_eq_detOutcome
    {wm : WModule} (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name)
    {prog : Prog}
    (hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod topoMod)) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpRc
      (vibesatFi_verified6 hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj hFresh
        hc)
      bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (vibesatFiModOf (vibesatLinkedMod topoMod)) vibesat_solve_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 :=
  runFastInterp_eq_detOutcome_of_spec
    (vibesatFiLinked_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj
      hFresh)
    rfl (vibesatFiModOf_entry_mem (vibesatLinkedMod topoMod))
    (vibesatFi_spec6At hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hdisj hFresh)
    hc bs1 bs2 n trivial hFit

/-! ## 5. Direct `decodeNormalizeAndLowerWasm` + `linkGuestWithHost` Specialization -/

/-- `ModuleOk` for `vibesatFiLinkedModOf qm.fns` (`vibesatFiModOf (linkGuestWithHost qm.fns)`)
directly from `decodeNormalizeAndLowerWasm`. -/
public theorem vibesatFiLinkedModOf_moduleOk {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hacyc : (vibesatTopoGuestMod qm.fns).checkAcyclic = true)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ (vibesatTopoGuestMod qm.fns).fns)
    (hdisj : ∀ nm ∈ (vibesatTopoGuestMod qm.fns).fns.map Fn.name,
      nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ (vibesatTopoGuestMod qm.fns).fns.map Fn.name) :
    ModuleOk
      (vibesatFiEnvOf (linkGuestWithHost qm.fns) (vibesatFullEnv (vibesatTopoGuestMod qm.fns)))
      (vibesatFiLinkedModOf qm.fns) :=
  let ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  vibesatFiLinked_moduleOk hv haux (fun _ hf => hqm ▸ topoSortFns_mem hf)
    hacyc rfl rfl hwf hnm hmem hty hfEntry hdisj hFresh

/-- `Spec6At` (`XPost := False`) for `vibesatFiLinkedModOf qm.fns`. -/
public theorem vibesatFiLinkedModOf_spec6At {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hacyc : (vibesatTopoGuestMod qm.fns).checkAcyclic = true)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ (vibesatTopoGuestMod qm.fns).fns)
    (hdisj : ∀ nm ∈ (vibesatTopoGuestMod qm.fns).fns.map Fn.name,
      nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ (vibesatTopoGuestMod qm.fns).fns.map Fn.name) :
    Spec6At
      (vibesatFiEnvOf (linkGuestWithHost qm.fns) (vibesatFullEnv (vibesatTopoGuestMod qm.fns)))
      (vibesatFiLinkedModOf qm.fns)
      vibesat_solve_fi (fun _ _ _ => True) VibesatFiBase0DualPost :=
  let ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  vibesatFi_spec6At hv haux (fun _ hf => hqm ▸ topoSortFns_mem hf)
    hacyc rfl rfl hwf hnm hmem hty hfEntry hdisj hFresh

/-- Runtime-compiled `Verified6` bundle for `vibesatFiLinkedModOf qm.fns`. -/
@[expose] public def vibesatFiLinkedModOf_verified6 {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hacyc : (vibesatTopoGuestMod qm.fns).checkAcyclic = true)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ (vibesatTopoGuestMod qm.fns).fns)
    (hdisj : ∀ nm ∈ (vibesatTopoGuestMod qm.fns).fns.map Fn.name,
      nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ (vibesatTopoGuestMod qm.fns).fns.map Fn.name)
    {prog : Prog} (hc : FastInterp.compile (vibesatFiLinkedModOf qm.fns) = .ok prog) :
    Verified6 :=
  let ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  vibesatFi_verified6 hv haux (fun _ hf => hqm ▸ topoSortFns_mem hf)
    hacyc rfl rfl hwf hnm hmem hty hfEntry hdisj hFresh hc

/-- End-to-end dual SAT+UNSAT soundness of `runFastInterpRc` on `vibesatFiLinkedModOf qm.fns`. -/
public theorem vibesatFiLinkedModOf_runFastInterpRc_sound {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hacyc : (vibesatTopoGuestMod qm.fns).checkAcyclic = true)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ (vibesatTopoGuestMod qm.fns).fns)
    (hdisj : ∀ nm ∈ (vibesatTopoGuestMod qm.fns).fns.map Fn.name,
      nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ (vibesatTopoGuestMod qm.fns).fns.map Fn.name)
    {prog : Prog} (hc : FastInterp.compile (vibesatFiLinkedModOf qm.fns) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc
      (vibesatFiLinkedModOf_verified6 hdec haux hacyc hwf hnm hmem hty hfEntry hdisj hFresh hc)
      bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) :=
  let ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  vibesatFi_runFastInterpRc_sound hv haux (fun _ hf => hqm ▸ topoSortFns_mem hf)
    hacyc rfl rfl hwf hnm hmem hty hfEntry hdisj hFresh hc bs1 bs2 n hFit

/-- Zero-copy `runFastInterpWith` dual SAT+UNSAT soundness on `vibesatFiLinkedModOf qm.fns`. -/
public theorem vibesatFiLinkedModOf_runFastInterpWith_sound
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hacyc : (vibesatTopoGuestMod qm.fns).checkAcyclic = true)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ (vibesatTopoGuestMod qm.fns).fns)
    (hdisj : ∀ nm ∈ (vibesatTopoGuestMod qm.fns).fns.map Fn.name,
      nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ (vibesatTopoGuestMod qm.fns).fns.map Fn.name)
    {prog : Prog} (hc : FastInterp.compile (vibesatFiLinkedModOf qm.fns) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    runFastInterpWith
      (vibesatFiLinkedModOf_verified6 hdec haux hacyc hwf hnm hmem hty hfEntry hdisj hFresh hc)
      bs1 bs2 n trivial hFit
      (fun rc _ =>
        (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
        (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α)) :=
  let ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  vibesatFi_runFastInterpWith_sound hv haux (fun _ hf => hqm ▸ topoSortFns_mem hf)
    hacyc rfl rfl hwf hnm hmem hty hfEntry hdisj hFresh hc bs1 bs2 n hFit

/-- Zero-copy `runFastInterpWith` UNSAT soundness on `vibesatFiLinkedModOf qm.fns`. -/
public theorem vibesatFiLinkedModOf_runFastInterpWith_unsat
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hacyc : (vibesatTopoGuestMod qm.fns).checkAcyclic = true)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ (vibesatTopoGuestMod qm.fns).fns)
    (hdisj : ∀ nm ∈ (vibesatTopoGuestMod qm.fns).fns.map Fn.name,
      nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ (vibesatTopoGuestMod qm.fns).fns.map Fn.name)
    {prog : Prog} (hc : FastInterp.compile (vibesatFiLinkedModOf qm.fns) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    runFastInterpWith
      (vibesatFiLinkedModOf_verified6 hdec haux hacyc hwf hnm hmem hty hfEntry hdisj hFresh hc)
      bs1 bs2 n trivial hFit
      (fun rc _ => rc = 20 →
        ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) :=
  let ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  vibesatFi_runFastInterpWith_unsat hv haux (fun _ hf => hqm ▸ topoSortFns_mem hf)
    hacyc rfl rfl hwf hnm hmem hty hfEntry hdisj hFresh hc bs1 bs2 n hFit

/-- Return-code agreement with `detOutcome` for `vibesatFiLinkedModOf qm.fns`. -/
public theorem vibesatFiLinkedModOf_runFastInterpRc_eq_detOutcome
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hacyc : (vibesatTopoGuestMod qm.fns).checkAcyclic = true)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ (vibesatTopoGuestMod qm.fns).fns)
    (hdisj : ∀ nm ∈ (vibesatTopoGuestMod qm.fns).fns.map Fn.name,
      nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ (vibesatTopoGuestMod qm.fns).fns.map Fn.name)
    {prog : Prog} (hc : FastInterp.compile (vibesatFiLinkedModOf qm.fns) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpRc
      (vibesatFiLinkedModOf_verified6 hdec haux hacyc hwf hnm hmem hty hfEntry hdisj hFresh hc)
      bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (vibesatFiLinkedModOf qm.fns) vibesat_solve_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 :=
  let ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  vibesatFi_runFastInterpRc_eq_detOutcome hv haux (fun _ hf => hqm ▸ topoSortFns_mem hf)
    hacyc rfl rfl hwf hnm hmem hty hfEntry hdisj hFresh hc bs1 bs2 n hFit

/-! ## 6. Checked-Model Soundness (`vibesatFiRecheckModel_sound`) -/

/-- Whenever `vibesatFiRecheckModel` accepts `(cnfBytes, model)`, the DIMACS formula parses and
is satisfied by `kissatModelAssign model`. -/
public theorem vibesatFiRecheckModel_sound {cnfBytes model : List UInt8}
    (hok : vibesatFiRecheckModel cnfBytes model = true) :
    ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Sat (kissatModelAssign model) := by
  unfold vibesatFiRecheckModel kissatFiRecheckModel at hok
  cases hp : parseDimacs cnfBytes with
  | none => rw [hp] at hok; cases hok
  | some cnf =>
    rw [hp] at hok
    exact ⟨cnf, rfl, hok⟩

/-! ## 7. Unified `Pack64` Corollaries -/

/-- `Pack64` dual SAT+UNSAT soundness on `vibesatFiLinkedModOf qm.fns`. -/
public theorem vibesatFiLinkedModOf_runFastInterpPackedRc_sound
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hacyc : (vibesatTopoGuestMod qm.fns).checkAcyclic = true)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ (vibesatTopoGuestMod qm.fns).fns)
    (hdisj : ∀ nm ∈ (vibesatTopoGuestMod qm.fns).fns.map Fn.name,
      nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ (vibesatTopoGuestMod qm.fns).fns.map Fn.name)
    {prog : Prog} (hc : FastInterp.compile (vibesatFiLinkedModOf qm.fns) = .ok prog)
    (pp : PackedProg := (vibesatFiLinkedModOf_verified6 hdec haux hacyc hwf hnm hmem hty hfEntry
      hdisj hFresh hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpPackedRc
      (vibesatFiLinkedModOf_verified6 hdec haux hacyc hwf hnm hmem hty hfEntry hdisj hFresh hc)
      pp bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) := by
  dsimp only
  have heq := runFastInterpPackedRc_eq
    (vibesatFiLinkedModOf_verified6 hdec haux hacyc hwf hnm hmem hty hfEntry hdisj hFresh hc)
    pp bs1 bs2 n trivial hFit
  rw [heq]
  exact vibesatFiLinkedModOf_runFastInterpRc_sound hdec haux hacyc hwf hnm hmem hty hfEntry hdisj
    hFresh hc bs1 bs2 n hFit

/-- `Pack64` return-code agreement with `detOutcome` on `vibesatFiLinkedModOf qm.fns`. -/
public theorem vibesatFiLinkedModOf_runFastInterpPackedRc_eq_detOutcome
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hacyc : (vibesatTopoGuestMod qm.fns).checkAcyclic = true)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ (vibesatTopoGuestMod qm.fns).fns)
    (hdisj : ∀ nm ∈ (vibesatTopoGuestMod qm.fns).fns.map Fn.name,
      nm ∉ vibesatHostFns.map Fn.name)
    (hFresh : "vibesat_solve_fi" ∉ (vibesatTopoGuestMod qm.fns).fns.map Fn.name)
    {prog : Prog} (hc : FastInterp.compile (vibesatFiLinkedModOf qm.fns) = .ok prog)
    (pp : PackedProg := (vibesatFiLinkedModOf_verified6 hdec haux hacyc hwf hnm hmem hty hfEntry
      hdisj hFresh hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpPackedRc
      (vibesatFiLinkedModOf_verified6 hdec haux hacyc hwf hnm hmem hty hfEntry hdisj hFresh hc)
      pp bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (vibesatFiLinkedModOf qm.fns) vibesat_solve_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 := by
  have heq := runFastInterpPackedRc_eq
    (vibesatFiLinkedModOf_verified6 hdec haux hacyc hwf hnm hmem hty hfEntry hdisj hFresh hc)
    pp bs1 bs2 n trivial hFit
  rw [heq]
  exact vibesatFiLinkedModOf_runFastInterpRc_eq_detOutcome hdec haux hacyc hwf hnm hmem hty hfEntry
    hdisj hFresh hc bs1 bs2 n hFit

private theorem vibesatFiLemmas_std3_bundle : True := by
  let _ := @vibesat_solve_fi_wp; let _ := @vibesat_solve_fi_dual_wp
  let _ := @vibesatFiModOf_moduleOk; let _ := @vibesatFiModOfDual_moduleOk
  let _ := @vibesatFiLinked_moduleOk; let _ := @vibesat_solve_fi_base0_wp
  let _ := @vibesat_solve_fi_base0_detOutcome; let _ := @vibesatFi_spec6At
  let _ := @vibesatFiLinkedModOf_moduleOk; let _ := @vibesatFiLinkedModOf_spec6At
  let _ := @vibesatFiRecheckModel_sound
  trivial

#assert_std3 vibesatFiLemmas_std3_bundle

end LeanQbe.T.Examples.FastInterp
