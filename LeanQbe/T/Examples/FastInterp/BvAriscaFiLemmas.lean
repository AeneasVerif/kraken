/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.BvAriscaFi
public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.Det.Frame
public import LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# Bitblast+Arisca FastInterp Base-0 Wrapper Proofs (`FastInterp.BvAriscaFiLemmas`)

Proofs for `FastInterp.BvAriscaFi` (`0` definitions, `<= std3` axioms, `0` ISA/`Kissat` imports,
parametric over any closed Bitblast+Arisca module including `baClosedMod pkg` for any validated
`pkg : AriscaWasmGuestPkg` — NEVER unfolds the full module):
1. Structural facts: `bv_arisca_solve_fi_{sig,wf,callsOk}`, `bvAriscaFiWrapMod_checkAcyclic`,
   `bvAriscaFiModOf_{externs,exits,entry_mem}`.
2. `bv_arisca_solve_fi_wp` against `bvSolveBytesAriscaNativeSpec`.
3. `bvAriscaFiModOf_moduleOk` (generic) and `baClosedFiMod_moduleOk (pkg : AriscaWasmGuestPkg)`
   via `moduleOk_linkEntry`, plus `bvAriscaFiEnvOf_noExit` / `baClosedEnv_noExit` /
   `baClosedFiEnv_noExit`.
4. Canonical `FI6`-ready base-0 `Func.wp` (`bv_arisca_solve_fi_base0_wp_of`,
   `bv_arisca_solve_fi_base0_wp`) and Level-A `detOutcome` corollaries
   (`bv_arisca_solve_fi_base0_detOutcome_of`, `bv_arisca_solve_fi_base0_detOutcome`:
   `rc = 20 → BVLogicalExpr.Unsat`, restored 3-buffer footprint, finite-fuel termination,
   assuming only `hfit` and guest name freshness).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative

/-! ## 1. Well-Formedness, Signature & Structural Facts -/

public theorem bv_arisca_solve_fi_sig :
    bv_arisca_solve_fi.name = "bv_arisca_solve_fi" ∧
    bv_arisca_solve_fi.as = [i64, i64, i64, i64, i64, i64] ∧
    bv_arisca_solve_fi.rs = [i64] :=
  ⟨rfl, rfl, rfl⟩

public theorem bv_arisca_solve_fi_wf : bv_arisca_solve_fi.Wf := by
  change Func.Wf bv_arisca_solve_fi_body
  c0_wf_reify

public theorem bv_arisca_solve_fi_callsOk :
    bv_arisca_solve_fi.callsOk [bvSolveBytesAriscaNativeExtern.sig] [] := by
  simp [Fn.callsOk, bv_arisca_solve_fi, bv_arisca_solve_fi_body, Expr.callsOk,
    Blocks.callsOk, bvSolveBytesAriscaNativeExtern, Extern.sig]

public theorem bvAriscaFiWrapMod_checkAcyclic : bvAriscaFiWrapMod.checkAcyclic = true := by
  c0_kernel_rfl

public theorem bvAriscaFiModOf_externs (M : Module) :
    (bvAriscaFiModOf M).externs = M.externs := rfl

public theorem bvAriscaFiModOf_exits (M : Module) : (bvAriscaFiModOf M).exits = [] := rfl

public theorem bvAriscaFiModOf_entry_mem (M : Module) :
    bv_arisca_solve_fi ∈ (bvAriscaFiModOf M).fns :=
  entry_mem_linkEntry M bv_arisca_solve_fi bvSolveBytesAriscaNativeExtern

/-! ## 2. Arithmetic & Name-Freshness Helpers (Opaque Over `baClosedMod pkg`) -/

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

private theorem region_carve_split {w wcap : BitVec 64} {avail : Nat}
    (hlt : wcap.toNat < avail) (havail : avail ≤ 2 ^ 64) :
    region w avail = (region w wcap.toNat ⋆ region (w + wcap) (avail - wcap.toNat)) := by
  have heq : avail = wcap.toNat + (avail - wcap.toNat) := by omega
  conv => lhs; rw [heq]
  rw [region_split (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem not_mem_of_elem_false {xs : List String} {s : String} (h : !xs.elem s = true) :
    s ∉ xs := by
  intro hm; rw [List.elem_eq_true_of_mem hm] at h; cases h

private theorem baNativeHostMod_no_bv_arisca_fi :
    !(baNativeHostMod.fns.map Fn.name).elem "bv_arisca_solve_fi" = true := by
  t_kernel_rfl

private theorem not_mem_baClosedMod_names (pkg : AriscaWasmGuestPkg)
    (hFreshGuest : "bv_arisca_solve_fi" ∉ pkg.topoMod.names) :
    "bv_arisca_solve_fi" ∉ (baClosedMod pkg).names := by
  intro hm
  simp only [baClosedMod, Module.link, Module.names, pkg.externs_nil, List.map_nil,
    List.append_nil, List.map_append, List.mem_append] at hm
  rcases hm with hG | hH
  · exact hFreshGuest (by
      simpa only [Module.names, pkg.externs_nil, List.map_nil, List.append_nil] using hG)
  · exact not_mem_of_elem_false baNativeHostMod_no_bv_arisca_fi hH

private theorem bvSolveBytesAriscaNativeExtern_sig_mem_closed (pkg : AriscaWasmGuestPkg) :
    bvSolveBytesAriscaNativeExtern.sig ∈ (baClosedMod pkg).sigs := by
  have hmem : bvSolveBytesAriscaNativeFn ∈ (baClosedMod pkg).fns :=
    List.mem_append_right _ bvSolveBytesAriscaNativeFn_mem
  have hsig : bvSolveBytesAriscaNativeExtern.sig = bvSolveBytesAriscaNativeFn.sig := by
    simp only [bvSolveBytesAriscaNativeExtern, Extern.sig, Fn.sig,
      bvSolveBytesAriscaNativeFn_name, bvSolveBytesAriscaNativeFn_as,
      bvSolveBytesAriscaNativeFn_rs]
  rw [hsig]
  exact List.mem_append_left _ (List.mem_map_of_mem hmem)

private theorem ba_wp_group {Γ : Env} {rs : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} (bodies : Tup Cont sig → Blocks Val Cont rs sig)
    (k : Tup Cont sig → Expr Val Cont rs) (m : Mem 64) :
    wp Γ Q X (.group bodies k) m =
      ∀ Js, Closed Γ Q X (bodies Js) Js → wp Γ Q X (k Js) m := rfl

private theorem ba_closed_cons {Γ : Env} {rs : List Ty} {ts : List Ty}
    {sig : List (List Ty)} {Q : Post rs} {X : XPost}
    (b : Tup Val ts → Expr Val Cont rs)
    (bs : Blocks Val Cont rs sig) (Js : Tup Cont (ts :: sig)) :
    Closed Γ Q X (.cons b bs) Js =
      ((∀ xs m, wp Γ Q X (b xs) m → Js.1 xs m) ∧ Closed Γ Q X bs Js.2) := rfl

/-! ## 3. Core WP Proof for `bv_arisca_solve_fi` -/

/-- WP soundness for `bv_arisca_solve_fi` against any environment providing
`bvSolveBytesAriscaNativeSpec` on `"bv_solve_bytes_arisca_native"`. -/
public theorem bv_arisca_solve_fi_wp (Γ : Env)
    (hExt : ∀ xs m Q X,
      bvSolveBytesAriscaNativeSpec xs m Q X →
      Γ "bv_solve_bytes_arisca_native" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, bvAriscaFiSpec xs m Q X → Func.wp Γ bv_arisca_solve_fi.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X ⟨bs1, R, rfl, rfl, hbs_lt, hpo_fit, hm, hQ⟩
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
  have hzero : BvAriscaFiPost bs1 0#64 := fun h => absurd h (by decide)
  change Func.wp Γ bv_arisca_solve_fi_body _ m Q X
  unfold Func.wp bv_arisca_solve_fi_body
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
    have hm_top : (bytes 0#64 bs1 ⋆ (region po n.toNat ⋆ R)) m := sep_cast hm (by ac_rfl)
    have hld := loadVal_bytes_u64_zero_readU64LE (by omega) (by omega) hm_top
    c0_hstraight
    refine ⟨readU64LE bs1 0, hld, ?_⟩
    c0_hstraight
    rw [ba_wp_group]
    intro Js hJs
    rw [ba_closed_cons] at hJs
    let availNat : Nat := n.toNat - fiAlign64PadNat po.toNat
    have havail_bv : n - (fiAlign64Bv po - po) = BitVec.ofNat 64 availNat :=
      bv64_sub_pad_of_le hpo_fit hle
    have havail_nat : (n - (fiAlign64Bv po - po)).toNat = availNat := by
      rw [havail_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := n.isLt; omega)]
    have harg_in : (0#64 : BitVec 64) + 16#64 = fiInnerInPtr := rfl
    have harg_len : BitVec.ofNat 64 bs1.length - 16#64 = BitVec.ofNat 64 (bs1.length - 16) :=
      bv64_sub16_ofNat h16 hbs_lt
    have hpay_len : (BitVec.ofNat 64 (bs1.length - 16)).toNat = (FiHdr.payload bs1).length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [FiHdr.payload, fiHdrSize]
    let Rframe : Mem 64 → Prop :=
      bytes 0#64 (bs1.take 16) ⋆ region po (fiAlign64PadNat po.toNat) ⋆ R
    have hCont : ∀ wcapRaw : BitVec 64, Js.1 (wcapRaw, ()) m := by
      intro wcapRaw
      refine hJs.1 (wcapRaw, ()) m ?_
      c0_hstraight
      let wcap : BitVec 64 := wcapRaw &&& ~~~63#64
      c0_hsplit
      · c0_hstraight; exact hQ 0#64 m hzero hm
      · clear hc
        c0_hstraight
        c0_hsplit
        · c0_hstraight; exact hQ 0#64 m hzero hm
        · have hwlt : wcap.toNat < availNat := by
            have hnot : ¬ availNat ≤ wcap.toNat := by
              rw [← havail_nat]
              exact hc
            omega
          have hle_bv : wcap ≤ n - (fiAlign64Bv po - po) :=
            BitVec.le_def.mpr (by rw [havail_nat]; omega)
          have hwork_cap_nat : ((n - (fiAlign64Bv po - po)) - wcap).toNat =
              availNat - wcap.toNat := by
            rw [BitVec.toNat_sub_of_le hle_bv, havail_nat]
          have hmem_eq :
              (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) =
              (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
                region (fiAlign64Bv po) wcap.toNat ⋆
                region (fiAlign64Bv po + wcap) (availNat - wcap.toNat) ⋆ Rframe) := by
            rw [bytes_zero_split16 h16 (by omega), region_align64_split hpo_fit hpad,
              region_carve_split hwlt (by have := n.isLt; omega)]
            dsimp only [Rframe, fiInnerInPtr]
            ac_rfl
          have hm_in :
              (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
                region (fiAlign64Bv po) wcap.toNat ⋆
                region (fiAlign64Bv po + wcap) (availNat - wcap.toNat) ⋆ Rframe) m := by
            rwa [← hmem_eq]
          c0_hstraight
          refine ⟨fun rs m' => BvAriscaFiPost bs1 rs.1 ∧
              (bytes fiInnerInPtr (FiHdr.payload bs1) ⋆
                region (fiAlign64Bv po) wcap.toNat ⋆
                region (fiAlign64Bv po + wcap) (availNat - wcap.toNat) ⋆ Rframe) m',
            X, ?_, ?_, fun _ _ _ _ h => h⟩
          · dsimp only [Arg.val]
            change Γ "bv_solve_bytes_arisca_native" [i64, i64, i64, i64, i64, i64] [i64]
              ((0#64 : BitVec 64) + 16#64, BitVec.ofNat 64 bs1.length - 16#64,
                fiAlign64Bv po, wcap, fiAlign64Bv po + wcap,
                (n - (fiAlign64Bv po - po)) - wcap, ()) m _ X
            rw [harg_in, harg_len]
            refine hExt _ m _ X ⟨FiHdr.payload bs1, Rframe, hpay_len, ?_, ?_⟩
            · rwa [hwork_cap_nat]
            · intro r m' h20 hm'
              rw [hwork_cap_nat] at hm'
              exact ⟨h20, hm'⟩
          · rintro ⟨r, ⟨⟩⟩ m' ⟨hpost, hm'⟩
            c0_hstraight
            rw [← hmem_eq] at hm'
            exact hQ r m' hpost hm'
    c0_hstraight
    c0_hsplit
    · c0_hstraight
      rw [ba_wp_group]
      intro Js2 hJs2
      rw [ba_closed_cons] at hJs2
      c0_hstraight
      c0_hsplit
      · c0_hstraight
        exact hJs2.1 (0xFFFF0000#64, ()) m (by c0_hstraight; exact hCont 0xFFFF0000#64)
      · c0_hstraight
        exact hJs2.1 (_, ()) m (by c0_hstraight; exact hCont _)
    · c0_hstraight
      exact hCont (readU64LE bs1 0)

/-! ## 4. `ModuleOk` & `noExit` for `bvAriscaFiModOf` & `baClosedMod pkg` -/

/-- Generic `ModuleOk` for `bvAriscaFiModOf M` via `moduleOk_linkEntry`, never unfolding `M`. -/
public theorem bvAriscaFiModOf_moduleOk {M : Module} {Γ : Env}
    (hM : ModuleOk Γ M) (hEx : M.exits = [])
    (hFresh : "bv_arisca_solve_fi" ∉ M.names)
    (hExtMem : bvSolveBytesAriscaNativeExtern.sig ∈ M.sigs)
    (hSpec : ∀ xs m Q X, bvSolveBytesAriscaNativeSpec xs m Q X →
      Γ "bv_solve_bytes_arisca_native" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ModuleOk (bvAriscaFiEnvOf M Γ) (bvAriscaFiModOf M) := by
  refine moduleOk_linkEntry hM hEx hFresh hExtMem bv_arisca_solve_fi_wf
    bv_arisca_solve_fi_callsOk ?_
  refine bv_arisca_solve_fi_wp _ fun xs m Q X hsp => ?_
  exact fiEntryWrapEnv_has_ext bv_arisca_solve_fi bvSolveBytesAriscaNativeExtern
    bvAriscaFiSpec _ xs m Q X (hSpec xs m Q X hsp)

/-- Generic exit-insensitivity for `bvAriscaFiEnvOf M Γ`. -/
public theorem bvAriscaFiEnvOf_noExit {M : Module} {Γ : Env}
    (hNoExit : ∀ f as bs xs m Q X X', (f, as, bs) ∈ M.sigs →
      Γ f as bs xs m Q X → Γ f as bs xs m Q X') :
    ∀ f as bs xs m Q X X',
      bvAriscaFiEnvOf M Γ f as bs xs m Q X → bvAriscaFiEnvOf M Γ f as bs xs m Q X' := by
  have hne : bv_arisca_solve_fi.name ≠ bvSolveBytesAriscaNativeExtern.name := by decide
  refine Env.linkUnion_noExit hNoExit ?_
  intro f as bs xs m Q X X' hsig hG
  simp only [fiEntryWrapMod, List.map_cons, List.map_nil, List.mem_singleton] at hsig
  rcases hG with ⟨has, hrs, hnm, hsp⟩ | ⟨_, _, hnm, _⟩
  · exact Or.inl ⟨has, hrs, hnm, hsp⟩
  · exact absurd (by simpa [Fn.sig] using (congrArg Prod.fst hsig).symm.trans hnm) hne

/-- Parametric closed `ModuleOk` for `bvAriscaFiModOf (baClosedMod pkg)` (`externs = []`,
`exits = []`) over ANY validated `pkg : AriscaWasmGuestPkg`, NEVER unfolding `baClosedMod pkg`. -/
public theorem baClosedFiMod_moduleOk (pkg : AriscaWasmGuestPkg)
    (hFreshGuest : "bv_arisca_solve_fi" ∉ pkg.topoMod.names) :
    ModuleOk (bvAriscaFiEnvOf (baClosedMod pkg) (baClosedEnv pkg))
      (bvAriscaFiModOf (baClosedMod pkg)) :=
  bvAriscaFiModOf_moduleOk (baClosedMod_ok pkg) (baClosedMod_exits pkg)
    (not_mem_baClosedMod_names pkg hFreshGuest)
    (bvSolveBytesAriscaNativeExtern_sig_mem_closed pkg)
    (fun _ _ _ _ hsp => baClosedEnv_bvSolveBytesAriscaNative_of_spec pkg hsp)

/-- Exit-insensitivity of `baClosedEnv pkg`. -/
public theorem baClosedEnv_noExit (pkg : AriscaWasmGuestPkg) :
    ∀ f as bs xs m Q X X',
      baClosedEnv pkg f as bs xs m Q X → baClosedEnv pkg f as bs xs m Q X' :=
  Env.linkUnion_noExit
    (fun _ _ _ _ _ _ _ _ _ ⟨i, fn, hfn, ha, hb, hnm, hsp⟩ => ⟨i, fn, hfn, ha, hb, hnm, hsp⟩)
    (fun f as bs xs m Q X X' _ h => baNativeEnv_noExit f as bs xs m Q X X' h)

/-- Exit-insensitivity of `bvAriscaFiEnvOf (baClosedMod pkg) (baClosedEnv pkg)`. -/
public theorem baClosedFiEnv_noExit (pkg : AriscaWasmGuestPkg) :
    ∀ f as bs xs m Q X X',
      bvAriscaFiEnvOf (baClosedMod pkg) (baClosedEnv pkg) f as bs xs m Q X →
      bvAriscaFiEnvOf (baClosedMod pkg) (baClosedEnv pkg) f as bs xs m Q X' :=
  bvAriscaFiEnvOf_noExit
    (fun f as bs xs m Q X X' _ h => baClosedEnv_noExit pkg f as bs xs m Q X X' h)

/-! ## 5. Canonical `FI6`-Ready Base-0 `Func.wp` & Level-A `detOutcome` Corollaries -/

private theorem bvAriscaFiSpec_of_base0 (bs1 bs2 : List UInt8) (n : Nat)
    (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    bvAriscaFiSpec (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => BvAriscaFiBase0Post bs1 bs2 n r.1 m') (fun _ _ _ _ => False) := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  refine ⟨bs1, bytes (fiPtr2 bs1.length) bs2, rfl, rfl, by omega,
    fiCanon_po_n_fit hfit, ?_, ?_⟩
  · rw [hn]; exact sep_cast hm (by ac_rfl)
  · intro r m' hpost hm'
    rw [hn] at hm'
    exact ⟨hpost, sep_cast hm' (by ac_rfl)⟩

/-- Parametric canonical `FI6`-ready base-0 `Func.wp` for `bv_arisca_solve_fi` over any
`(M, Γ)`. -/
public theorem bv_arisca_solve_fi_base0_wp_of {M : Module} {Γ : Env}
    (hM : ModuleOk Γ M) (hEx : M.exits = [])
    (hFresh : "bv_arisca_solve_fi" ∉ M.names)
    (hExtMem : bvSolveBytesAriscaNativeExtern.sig ∈ M.sigs)
    (hSpec : ∀ xs m Q X, bvSolveBytesAriscaNativeSpec xs m Q X →
      Γ "bv_solve_bytes_arisca_native" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Func.wp (Env.ofModule (bvAriscaFiModOf M) (bvAriscaFiEnvOf M Γ))
      bv_arisca_solve_fi.body
      (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => BvAriscaFiBase0Post bs1 bs2 n r.1 m')
      (fun _ _ _ _ => False) := by
  have hOk := bvAriscaFiModOf_moduleOk hM hEx hFresh hExtMem hSpec
  have hMem := bvAriscaFiModOf_entry_mem M
  exact hOk.ofModule.wp_mem hMem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hMem),
      linkEntryEnv_entry (bvAriscaFiSpec_of_base0 bs1 bs2 n hfit)⟩

/-- Parametric Level-A operational determinism corollary at base-0 over any closed `(M, Γ)`. -/
public theorem bv_arisca_solve_fi_base0_detOutcome_of {M : Module} {Γ : Env}
    (hM : ModuleOk Γ M) (hExt : M.externs = []) (hEx : M.exits = [])
    (hFresh : "bv_arisca_solve_fi" ∉ M.names)
    (hExtMem : bvSolveBytesAriscaNativeExtern.sig ∈ M.sigs)
    (hSpec : ∀ xs m Q X, bvSolveBytesAriscaNativeSpec xs m Q X →
      Γ "bv_solve_bytes_arisca_native" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome (bvAriscaFiModOf M) bv_arisca_solve_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    BvAriscaFiBase0Post bs1 bs2 n out.1.1 out.2 ∧
      ∃ fuel, interpFn (bvAriscaFiModOf M) fuel bv_arisca_solve_fi
        (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) =
        .ok out.1 out.2 :=
  detOutcome_spec (bvAriscaFiModOf_moduleOk hM hEx hFresh hExtMem hSpec) hExt
    (bvAriscaFiModOf_entry_mem M)
    (linkEntryEnv_entry (bvAriscaFiSpec_of_base0 bs1 bs2 n hfit))

/-- Canonical `FI6`-ready base-0 `Func.wp` for `bv_arisca_solve_fi` over `baClosedMod pkg`,
parametric in any validated `pkg : AriscaWasmGuestPkg`, assuming only `hfit` and guest name
freshness: proves `rc = 20 → BVLogicalExpr.Unsat` and restored 3-buffer footprint. -/
public theorem bv_arisca_solve_fi_base0_wp (pkg : AriscaWasmGuestPkg)
    (hFreshGuest : "bv_arisca_solve_fi" ∉ pkg.topoMod.names)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    Func.wp
      (Env.ofModule (bvAriscaFiModOf (baClosedMod pkg))
        (bvAriscaFiEnvOf (baClosedMod pkg) (baClosedEnv pkg)))
      bv_arisca_solve_fi.body
      (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64)
      (fun r m' => BvAriscaFiBase0Post bs1 bs2 n r.1 m')
      (fun _ _ _ _ => False) :=
  bv_arisca_solve_fi_base0_wp_of (baClosedMod_ok pkg) (baClosedMod_exits pkg)
    (not_mem_baClosedMod_names pkg hFreshGuest)
    (bvSolveBytesAriscaNativeExtern_sig_mem_closed pkg)
    (fun _ _ _ _ hsp => baClosedEnv_bvSolveBytesAriscaNative_of_spec pkg hsp)
    bs1 bs2 n hfit

/-- Level-A operational determinism corollary at base-0 for `bvAriscaFiModOf (baClosedMod pkg)`,
parametric in any validated `pkg : AriscaWasmGuestPkg`, assuming only `hfit` and guest name
freshness: `rc = 20 → BVLogicalExpr.Unsat`, restored 3-buffer footprint, and finite-fuel
termination. -/
public theorem bv_arisca_solve_fi_base0_detOutcome (pkg : AriscaWasmGuestPkg)
    (hFreshGuest : "bv_arisca_solve_fi" ∉ pkg.topoMod.names)
    (bs1 bs2 : List UInt8) (n : Nat) (hfit : bs1.length + bs2.length + n < 2 ^ 64) :
    let out := detOutcome (bvAriscaFiModOf (baClosedMod pkg)) bv_arisca_solve_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64)
    BvAriscaFiBase0Post bs1 bs2 n out.1.1 out.2 ∧
      ∃ fuel, interpFn (bvAriscaFiModOf (baClosedMod pkg)) fuel bv_arisca_solve_fi
        (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) =
        .ok out.1 out.2 :=
  bv_arisca_solve_fi_base0_detOutcome_of (baClosedMod_ok pkg) (baClosedMod_externs pkg)
    (baClosedMod_exits pkg) (not_mem_baClosedMod_names pkg hFreshGuest)
    (bvSolveBytesAriscaNativeExtern_sig_mem_closed pkg)
    (fun _ _ _ _ hsp => baClosedEnv_bvSolveBytesAriscaNative_of_spec pkg hsp)
    bs1 bs2 n hfit

end LeanQbe.T.Examples.FastInterp
