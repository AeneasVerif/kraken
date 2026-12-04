/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.KissatFi
public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.Det.Frame
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# Kissat FastInterp Base-0 Wrapper Proofs (`FastInterp.KissatFiLemmas`)

Proofs for `FastInterp.KissatFi` (`0` definitions, `<= std3` axioms, parametric over any
`P : KissatUnsatPkg` or `P : KissatDualPkg` — works identically for 421-fn, plan-inlined, and
future 460-fn Kissat):
1. `kissat_solve_fi_wf`, `kissat_solve_fi_callsOk`, `kissat_solve_fi_sig`.
2. `kissat_solve_fi_wp` (UNSAT + `UnitUnsatForced`) and `kissat_solve_fi_dual_wp` (dual SAT+UNSAT).
3. `kissatFiModOf_moduleOk` / `kissatFiModOfDual_moduleOk` via `moduleOk_linkEntry`.
4. Canonical `FI6`-ready base-0 `Func.wp` (`kissat_solve_fi_base0_wp`,
   `kissat_solve_fi_base0_dual_wp`) and Level-A `detOutcome` corollaries
   (`kissat_solve_fi_base0_detOutcome`, `kissat_solve_fi_base0_dual_detOutcome`).
5. Pure-Lean checked-model soundness (`kissatFiRecheckModel_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Solver

/-! ## 1. Well-Formedness, Signature & `callsOk` -/

public theorem kissat_solve_fi_sig :
    kissat_solve_fi.name = "kissat_solve_fi" ∧
    kissat_solve_fi.as = [i64, i64, i64, i64, i64, i64] ∧
    kissat_solve_fi.rs = [i64] :=
  ⟨rfl, rfl, rfl⟩

public theorem kissat_solve_fi_wf : kissat_solve_fi.Wf := by
  change Func.Wf kissat_solve_fi_body
  c0_wf_reify

public theorem kissat_solve_fi_callsOk :
    kissat_solve_fi.callsOk [kissatSolveBytesExtern.sig] [] := by
  simp [Fn.callsOk, kissat_solve_fi, kissat_solve_fi_body, Expr.callsOk,
    kissatSolveBytesExtern, Extern.sig]

public theorem kissatFiWrapMod_checkAcyclic : kissatFiWrapMod.checkAcyclic = true := by
  c0_kernel_rfl

public theorem kissatFiModOf_externs (P : KissatUnsatPkg) :
    (kissatFiModOf P).externs = P.mod.externs := rfl

public theorem kissatFiModOf_entry_mem (P : KissatUnsatPkg) :
    kissat_solve_fi ∈ (kissatFiModOf P).fns :=
  entry_mem_linkEntry P.mod kissat_solve_fi kissatSolveBytesExtern

/-! ## 2. Core WP Proof for `kissat_solve_fi` -/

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

/-- Generic WP soundness for `kissat_solve_fi_body` parameterized by any callee postcondition
`PostPred` satisfied by early-return `0#64` and by the inner `kissat_solve_bytes` call. -/
private theorem kissat_solve_fi_wp_core (Γ : Env)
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
      Γ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
        (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), fiAlign64Bv po,
          BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat), readU64LE bs1 0, ()) m Q X) :
    ∀ (bs1 : List UInt8) (p2 len2 po n : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      bs1.length < 2 ^ 64 → po.toNat + n.toNat < 2 ^ 64 →
      (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m →
      (∀ r m', PostPred bs1 po n r → (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m' → Q (r, ()) m') →
      Func.wp Γ kissat_solve_fi_body
        (0#64, BitVec.ofNat 64 bs1.length, p2, len2, po, n, ()) m Q X := by
  intro bs1 p2 len2 po n R m Q X hbs_lt hpo_fit hm hQ
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
  unfold Func.wp kissat_solve_fi_body
  c0_hstraight
  refine wp_jnz_iff (bs1.length < 16)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, hlen1]; rfl)
    (fun hlt => by c0_hstraight; exact hQ 0#64 m (hZero bs1 po n (Or.inl hlt)) hm) ?_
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
      exact hQ 0#64 m (hZero bs1 po n (Or.inr hbad)) hm) ?_
  intro hle_raw
  have hle : (fiAlign64Bv po - po).toNat ≤ n.toNat := by omega
  have hpad : fiAlign64PadNat po.toNat ≤ n.toNat := (fiAlign64Bv_sub_le_iff hpo_fit).mp hle
  have hm_top : (bytes 0#64 bs1 ⋆ (region po n.toNat ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hld := loadVal_bytes_u64_zero_readU64LE (by omega) (by omega) hm_top
  refine ⟨readU64LE bs1 0, hld, ?_⟩
  c0_hstraight
  have hmem_eq :
      (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) =
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆
        (bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R)) := by
    rw [bytes_zero_split16 h16 (by omega), region_align64_split hpo_fit hpad]
    unfold fiInnerInPtr
    ac_rfl
  have hm_in :
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆
        (bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R)) m := by
    rwa [← hmem_eq]
  have harg_in : (0#64 : BitVec 64) + 16#64 = fiInnerInPtr := rfl
  have harg_len : BitVec.ofNat 64 bs1.length - 16#64 = BitVec.ofNat 64 (bs1.length - 16) :=
    bv64_sub16_ofNat h16 hbs_lt
  have harg_cap : n - (fiAlign64Bv po - po) =
      BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat) :=
    bv64_sub_pad_of_le hpo_fit hle
  refine ⟨fun rs m' => PostPred bs1 po n rs.1 ∧
      (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
        region (fiAlign64Bv po) (n.toNat - fiAlign64PadNat po.toNat) ⋆
        (bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R)) m',
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · dsimp only [Arg.val]
    change Γ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      ((0#64 : BitVec 64) + 16#64, BitVec.ofNat 64 bs1.length - 16#64,
        fiAlign64Bv po, n - (fiAlign64Bv po - po), readU64LE bs1 0, ()) m _ X
    rw [harg_in, harg_len, harg_cap]
    exact hCall bs1 po n _ m _ X h16 hbs_lt hpo_fit hpad hm_in
      (fun r m' hpost hm' => ⟨hpost, hm'⟩)
  · rintro ⟨r, ⟨⟩⟩ m' ⟨hpost, hm'⟩
    c0_hstraight
    rw [← hmem_eq] at hm'
    exact hQ r m' hpost hm'

/-- UNSAT-only + `UnitUnsatForced` WP soundness for `kissat_solve_fi` against ANY
`P : KissatUnsatPkg` (works for 421-fn, plan-inlined, and future 460-fn Kissat). -/
public theorem kissat_solve_fi_wp (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes")
    (Γ : Env)
    (hExt : ∀ xs m Q X,
      P.env "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X →
      Γ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, kissatFiSpec xs m Q X → Func.wp Γ kissat_solve_fi.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X ⟨bs1, R, rfl, rfl, hbs_lt, hpo_fit, hm, hQ⟩
  refine kissat_solve_fi_wp_core Γ KissatFiPost ?_ ?_ bs1 p2 len2 po n R m Q X hbs_lt hpo_fit hm hQ
  · intro bs1' po' n' hbad
    refine ⟨Or.inl rfl, fun h => absurd h (by decide), fun h16 hpad _ => by omega⟩
  · intro bs1' po' n' R' m' Q' X' h16 hbs_lt' hpo_fit' hpad' hm' hQ'
    have hle' := (fiAlign64Bv_sub_le_iff hpo_fit').mpr hpad'
    have hin_len : (FiHdr.payload bs1').length = bs1'.length - 16 := by
      simp [FiHdr.payload, fiHdrSize]
    have hin_fit : fiInnerInPtr.toNat + (FiHdr.payload bs1').length < 2 ^ 64 := by
      rw [hin_len]; change 16 + (bs1'.length - 16) < 2 ^ 64; omega
    have hw_fit : (fiAlign64Bv po').toNat + (n'.toNat - fiAlign64PadNat po'.toNat) < 2 ^ 64 := by
      rw [fiAlign64Bv_work_fit_of_le hpo_fit' hle']; exact hpo_fit'
    refine hExt _ m' Q' X' ?_
    rw [← hEntry, ← hin_len]
    refine P.solve_intro hin_fit hw_fit hm' fun r m'' hdom h20 hunit hm'' => ?_
    refine hQ' r m'' ⟨hdom, h20, fun _ _ hu => ?_⟩ hm''
    rcases hu with ⟨mv, nc, i0, hc, hw, hfl, hsz, hi0, hhdr, htr⟩
    exact hunit mv nc i0 hc hw hfl hsz hi0 hhdr htr

/-- Dual SAT+UNSAT + `UnitUnsatForced` WP soundness for `kissat_solve_fi` against ANY
`P : KissatDualPkg`. -/
public theorem kissat_solve_fi_dual_wp (P : KissatDualPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes")
    (Γ : Env)
    (hExt : ∀ xs m Q X,
      P.env "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X →
      Γ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, kissatFiDualSpec xs m Q X → Func.wp Γ kissat_solve_fi.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X ⟨bs1, R, rfl, rfl, hbs_lt, hpo_fit, hm, hQ⟩
  refine kissat_solve_fi_wp_core Γ KissatFiDualPost ?_ ?_ bs1 p2 len2 po n R m Q X
    hbs_lt hpo_fit hm hQ
  · intro bs1' po' n' hbad
    refine ⟨⟨Or.inl rfl, fun h => absurd h (by decide), fun h16 hpad _ => by omega⟩,
      fun h => absurd h (by decide)⟩
  · intro bs1' po' n' R' m' Q' X' h16 hbs_lt' hpo_fit' hpad' hm' hQ'
    have hle' := (fiAlign64Bv_sub_le_iff hpo_fit').mpr hpad'
    have hin_len : (FiHdr.payload bs1').length = bs1'.length - 16 := by
      simp [FiHdr.payload, fiHdrSize]
    have hin_fit : fiInnerInPtr.toNat + (FiHdr.payload bs1').length < 2 ^ 64 := by
      rw [hin_len]; change 16 + (bs1'.length - 16) < 2 ^ 64; omega
    have hw_fit : (fiAlign64Bv po').toNat + (n'.toNat - fiAlign64PadNat po'.toNat) < 2 ^ 64 := by
      rw [fiAlign64Bv_work_fit_of_le hpo_fit' hle']; exact hpo_fit'
    refine hExt _ m' Q' X' ?_
    rw [← hEntry, ← hin_len]
    refine P.solve_dual_intro hin_fit hw_fit hm' fun r m'' hdom h20 h10 hunit hm'' => ?_
    refine hQ' r m'' ⟨⟨hdom, h20, fun _ _ hu => ?_⟩, h10⟩ hm''
    rcases hu with ⟨mv, nc, i0, hc, hw, hfl, hsz, hi0, hhdr, htr⟩
    exact hunit mv nc i0 hc hw hfl hsz hi0 hhdr htr

/-! ## 3. `ModuleOk` of `kissatFiModOf P` via `ModuleOk.link` -/

private theorem entry_sig_mem_mod (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") :
    kissatSolveBytesExtern.sig ∈ P.mod.sigs := by
  have ⟨hnm, has, hrs⟩ := P.entryFn_sig
  have hsig : P.entryFn_fn.sig = kissatSolveBytesExtern.sig := by
    simp [Fn.sig, kissatSolveBytesExtern, Extern.sig, hnm, hEntry, has, hrs]
  exact List.mem_append_left _ (hsig ▸ List.mem_map_of_mem P.entry_mem)

/-- `ModuleOk` for `kissatFiModOf P` (`P.mod.link kissatFiWrapMod`) via `ModuleOk.link`
for ANY `P : KissatUnsatPkg`. -/
public theorem kissatFiModOf_moduleOk (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hEx : P.mod.exits = [])
    (hFresh : "kissat_solve_fi" ∉ P.mod.names) :
    ModuleOk (kissatFiEnvOf P) (kissatFiModOf P) := by
  refine moduleOk_linkEntry P.moduleOk hEx hFresh (entry_sig_mem_mod P hEntry)
    kissat_solve_fi_wf kissat_solve_fi_callsOk ?_
  exact kissat_solve_fi_wp P hEntry _
    (fiEntryWrapEnv_has_ext kissat_solve_fi kissatSolveBytesExtern kissatFiSpec _)

/-- `ModuleOk` for `kissatFiModOfDual P` via `ModuleOk.link` for ANY `P : KissatDualPkg`. -/
public theorem kissatFiModOfDual_moduleOk (P : KissatDualPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hEx : P.mod.exits = [])
    (hFresh : "kissat_solve_fi" ∉ P.mod.names) :
    ModuleOk (kissatFiDualEnvOf P) (kissatFiModOfDual P) := by
  refine moduleOk_linkEntry P.moduleOk hEx hFresh
    (entry_sig_mem_mod P.toKissatUnsatPkg hEntry)
    kissat_solve_fi_wf kissat_solve_fi_callsOk ?_
  exact kissat_solve_fi_dual_wp P hEntry _
    (fiEntryWrapEnv_has_ext kissat_solve_fi kissatSolveBytesExtern kissatFiDualSpec _)

private theorem pkg_sigs_noExit (P : KissatUnsatPkg) (hExt : P.mod.externs = []) :
    ∀ f as bs xs m Q X X',
      (f, as, bs) ∈ P.mod.sigs → P.env f as bs xs m Q X → P.env f as bs xs m Q X' := by
  intro f as bs xs m Q X X' hsig hG
  have hmem : (f, as, bs) ∈ P.mod.fns.map Fn.sig := by
    simpa [Module.sigs, hExt] using hsig
  obtain ⟨fn, hfn, hfeq⟩ := List.mem_map.mp hmem
  simp only [Fn.sig, Prod.mk.injEq] at hfeq
  rcases hfeq with ⟨rfl, rfl, rfl⟩
  exact P.noExit fn hfn xs m Q X X' hG

/-- Exit-insensitivity of `kissatFiEnvOf P` for any closed `P : KissatUnsatPkg`. -/
public theorem kissatFiEnvOf_noExit (P : KissatUnsatPkg) (hExt : P.mod.externs = []) :
    ∀ f as bs xs m Q X X',
      kissatFiEnvOf P f as bs xs m Q X → kissatFiEnvOf P f as bs xs m Q X' := by
  have hne : kissat_solve_fi.name ≠ kissatSolveBytesExtern.name := by decide
  refine Env.linkUnion_noExit (pkg_sigs_noExit P hExt) ?_
  intro f as bs xs m Q X X' hsig hG
  simp only [fiEntryWrapMod, List.map_cons, List.map_nil, List.mem_singleton] at hsig
  rcases hG with ⟨has, hrs, hnm, hsp⟩ | ⟨_, _, hnm, _⟩
  · exact Or.inl ⟨has, hrs, hnm, hsp⟩
  · exact absurd (by simpa [Fn.sig] using (congrArg Prod.fst hsig).symm.trans hnm) hne

/-- Exit-insensitivity of `kissatFiDualEnvOf P` for any closed `P : KissatDualPkg`. -/
public theorem kissatFiDualEnvOf_noExit (P : KissatDualPkg) (hExt : P.mod.externs = []) :
    ∀ f as bs xs m Q X X',
      kissatFiDualEnvOf P f as bs xs m Q X → kissatFiDualEnvOf P f as bs xs m Q X' := by
  have hne : kissat_solve_fi.name ≠ kissatSolveBytesExtern.name := by decide
  refine Env.linkUnion_noExit (pkg_sigs_noExit P.toKissatUnsatPkg hExt) ?_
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

private theorem kissatFiSpec_of_base0 (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    kissatFiSpec (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => KissatFiBase0Post bs1 bs2 n r.1 m') (fun _ _ _ _ => False) := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  refine ⟨bs1, bytes (fiPtr2 bs1.length) bs2, rfl, rfl, by omega,
    fiCanon_po_n_fit hfit, ?_, ?_⟩
  · rw [hn]; exact sep_cast hm (by ac_rfl)
  · intro r m' hpost hm'
    rw [hn] at hm'
    exact ⟨hpost, sep_cast hm' (by ac_rfl)⟩

private theorem kissatFiDualSpec_of_base0 (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    kissatFiDualSpec (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => KissatFiBase0DualPost bs1 bs2 n r.1 m') (fun _ _ _ _ => False) := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  refine ⟨bs1, bytes (fiPtr2 bs1.length) bs2, rfl, rfl, by omega,
    fiCanon_po_n_fit hfit, ?_, ?_⟩
  · rw [hn]; exact sep_cast hm (by ac_rfl)
  · intro r m' hpost hm'
    rw [hn] at hm'
    exact ⟨hpost, sep_cast hm' (by ac_rfl)⟩

/-- Canonical `FI6`-ready base-0 `Func.wp` for `kissat_solve_fi` over ANY `P : KissatUnsatPkg`:
proves `rc ∈ {0, 10, 20}`, `rc = 20 → Unsat`, `UnitUnsatForced → rc = 20`, and restored memory
at `(0, len1, len1, len2, len1+len2, n)`. -/
public theorem kissat_solve_fi_base0_wp (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hEx : P.mod.exits = [])
    (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Func.wp (Env.ofModule (kissatFiModOf P) (kissatFiEnvOf P))
      kissat_solve_fi.body
      (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => KissatFiBase0Post bs1 bs2 n r.1 m')
      (fun _ _ _ _ => False) := by
  have hOk := kissatFiModOf_moduleOk P hEntry hEx hFresh
  have hMem := kissatFiModOf_entry_mem P
  exact hOk.ofModule.wp_mem hMem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hMem),
      linkEntryEnv_entry (kissatFiSpec_of_base0 bs1 bs2 n hfit)⟩

/-- Canonical `FI6`-ready base-0 `Func.wp` with dual SAT+UNSAT soundness over ANY
`P : KissatDualPkg`. -/
public theorem kissat_solve_fi_base0_dual_wp (P : KissatDualPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hEx : P.mod.exits = [])
    (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Func.wp (Env.ofModule (kissatFiModOfDual P) (kissatFiDualEnvOf P))
      kissat_solve_fi.body
      (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => KissatFiBase0DualPost bs1 bs2 n r.1 m')
      (fun _ _ _ _ => False) := by
  have hOk := kissatFiModOfDual_moduleOk P hEntry hEx hFresh
  have hMem := kissatFiModOf_entry_mem P.toKissatUnsatPkg
  exact hOk.ofModule.wp_mem hMem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hMem),
      linkEntryEnv_entry (kissatFiDualSpec_of_base0 bs1 bs2 n hfit)⟩

/-- Level-A operational determinism corollary at base-0 for any closed `P : KissatUnsatPkg`:
`detOutcome` satisfies `KissatFiBase0Post` and terminates in finite fuel. -/
public theorem kissat_solve_fi_base0_detOutcome (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hExt : P.mod.externs = [])
    (hEx : P.mod.exits = []) (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome (kissatFiModOf P) kissat_solve_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    KissatFiBase0Post bs1 bs2 n out.1.1 out.2 ∧
      ∃ fuel, interpFn (kissatFiModOf P) fuel kissat_solve_fi
        (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) =
        .ok out.1 out.2 :=
  detOutcome_spec (kissatFiModOf_moduleOk P hEntry hEx hFresh) hExt
    (kissatFiModOf_entry_mem P)
    (linkEntryEnv_entry (kissatFiSpec_of_base0 bs1 bs2 n hfit))

/-- Level-A dual SAT+UNSAT operational determinism corollary at base-0 for any closed
`P : KissatDualPkg`. -/
public theorem kissat_solve_fi_base0_dual_detOutcome (P : KissatDualPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hExt : P.mod.externs = [])
    (hEx : P.mod.exits = []) (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome (kissatFiModOfDual P) kissat_solve_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    KissatFiBase0DualPost bs1 bs2 n out.1.1 out.2 ∧
      ∃ fuel, interpFn (kissatFiModOfDual P) fuel kissat_solve_fi
        (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) =
        .ok out.1 out.2 :=
  detOutcome_spec (kissatFiModOfDual_moduleOk P hEntry hEx hFresh) hExt
    (kissatFiModOf_entry_mem P.toKissatUnsatPkg)
    (linkEntryEnv_entry (kissatFiDualSpec_of_base0 bs1 bs2 n hfit))

/-! ## 5. Checked-Model Soundness (`kissatFiRecheckModel_sound`) -/

/-- Whenever the pure-Lean linear-time re-checker accepts `(cnfBytes, model)`, the DIMACS formula
parses and is satisfied by `kissatModelAssign model`. -/
public theorem kissatFiRecheckModel_sound {cnfBytes model : List UInt8}
    (hok : kissatFiRecheckModel cnfBytes model = true) :
    ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Sat (kissatModelAssign model) := by
  unfold kissatFiRecheckModel at hok
  cases hp : parseDimacs cnfBytes with
  | none => rw [hp] at hok; cases hok
  | some cnf =>
    rw [hp] at hok
    exact ⟨cnf, rfl, hok⟩

end LeanQbe.T.Examples.FastInterp
