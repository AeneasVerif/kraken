/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.ClaimTypes
public import LeanQbe.T.Examples.Kissat.DetReloc.InitCarve
public import LeanQbe.T.Examples.Kissat.DetReloc.PlacementHelpers
public import LeanQbe.T.Examples.Kissat.DetReloc.DetEnv
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Kissat Callee Boundary Relocation Proofs (`Kissat.DetReloc.BoundaryCallees`)

Instantiates `CalleeBoundaryReloc` for all `14` leaf/phase callees + `kissat_init_arenas`
via `Proofs.Full.full_moduleOk` & `kissat_fnRelocLockstep`, then chains `Fn.relocCheckEntry_cal`
through `kissat_init_state_impl → kissat_init_state → kissat_init_workspace →
kissat_solve_bytes_seeded` to export `cal_tbl_solveBytes` and the `5` boundary wrapper
`relocCheckEntry` checks.

Zero `Kissat.Proof.*` imports (`module`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full

/-! ## 1. Compact `20`-Entry Boundary Signature Table & Wrapper Checks -/

@[expose] public def tblInitStateImpl : SigTable :=
  [ ("kissat_parse_header", mkSig [kInPtr, kInPtr, kHdr] [kScal])
  , ("kissat_fixed_bytes", pureScalSig 1 1)
  , ("kissat_calc_max_vars", pureScalSig 4 1)
  , ("kissat_calc_extend_cap", pureScalSig 1 1)
  , ("kissat_calc_scratch_cap", pureScalSig 1 1)
  , ("kissat_init_arenas", mkSig [kHdr, kHdr, kScal, kScal] [])
  , ("kissat_init_header", hdrScalSig 4 0)
  , ("kissat_zero_tables_part1", hdrScalSig 1 0)
  , ("kissat_zero_tables_part2", hdrScalSig 1 0) ]

@[expose] public def tblInitState : SigTable :=
  ("kissat_init_state_impl", mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]) ::
    tblInitStateImpl

@[expose] public def tblInitWorkspace : SigTable :=
  ("kissat_init_state", mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]) ::
  ("kissat_tiers_init", hdrScalSig 1 0) ::
    tblInitState

@[expose] public def tblSolveBytesSeeded : SigTable :=
  ("kissat_init_workspace",
    mkSig [kInPtr, kInPtr, kWork, .scal (.baseCap 1 0), kScal] [.optHdr 1 2304]) ::
  ("kissat_parse_dimacs_body", mkSig [kHdr, kInPtr] [kScal]) ::
  ("kissat_preprocess", hdrScalSig 1 1) ::
  ("kissat_search", hdrScalSig 1 1) ::
  ("kissat_extend", hdrScalSig 1 0) ::
  ("kissat_check_model", mkSig [kInPtr, kInPtr, kHdr, kDataPtr, kScal] [kScal]) ::
    tblInitWorkspace

@[expose] public def tblSolveBytes : SigTable :=
  ("kissat_solve_bytes_seeded",
    mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal, kScal] [kScal]) ::
    tblSolveBytesSeeded

@[expose] public def kissatBoundaryTbl : SigTable :=
  ("kissat_solve_bytes",
    mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal] [kScal]) ::
    tblSolveBytes

public theorem bnd_init_state_impl_chk :
    fnInitStateImpl.relocCheckEntry kissatRelocCfg tblInitStateImpl.lookup .empty
      (mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]) = true := by
  t_kernel_rfl

public theorem bnd_init_state_chk :
    fnInitState.relocCheckEntry kissatRelocCfg tblInitState.lookup .empty
      (mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]) = true := by
  t_kernel_rfl

public theorem bnd_init_workspace_chk :
    fnInitWorkspace.relocCheckEntry kissatRelocCfg tblInitWorkspace.lookup .empty
      (mkSig [kInPtr, kInPtr, kWork, .scal (.baseCap 1 0), kScal] [.optHdr 1 2304]) = true := by
  t_kernel_rfl

public theorem bnd_solve_bytes_seeded_chk :
    fnSolveBytesSeeded.relocCheckEntry kissatRelocCfg tblSolveBytesSeeded.lookup .empty
      (mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal, kScal]
        [kScal]) = true := by
  t_kernel_rfl

public theorem bnd_solve_bytes_chk :
    fnSolveBytes.relocCheckEntry kissatRelocCfg tblSolveBytes.lookup .empty
      (mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal] [kScal]) =
      true := by
  t_kernel_rfl

/-! ## 2. Environment Extraction, Memory & Transfer Helpers -/

private theorem detNewSpecs_nodup' (ρ₁ : Placement) :
    ((detNewSpecs ρ₁).map SpecEntry.name).Nodup := by
  change overridden12Names.Nodup
  decide

private theorem fullEnv_sat : fullEnv.Sat Proofs.Full.fullSpecs :=
  Env.Sat.ofTable Proofs.Full.fullSpecs_nodup (fun _ h => h)

private theorem fullEnv_sat_parse : fullEnv.Sat Spec.Parse.specs := by
  have h := fullEnv_sat.left.right
  unfold Proofs.FullLeaf.postPropLeafSpecs at h
  exact h.left.left.left.left.left.left.left.left.left.left.left.left.left.left.left.left.left
    |>.left.left.left.left.left.left.left.left.left.left

private theorem fullEnv_sat_extend : fullEnv.Sat Spec.Extend.specs := by
  have h := fullEnv_sat.left.right
  unfold Proofs.FullLeaf.postPropLeafSpecs at h
  exact h.left.left.left.left.left.left.left.left.left.left.left.left.left.left.left.left.left
    |>.right

private theorem fullEnv_has_parse_header :
    fullEnv.Has "kissat_parse_header" kissatParseHeaderSpec :=
  Spec.Dimacs.has_kissat_parse_header fullEnv_sat_dimacs

private theorem fullEnv_has_zt1 :
    fullEnv.Has "kissat_zero_tables_part1" kissatZeroTables1Spec :=
  Env.Sat.has fullEnv_sat_internal List.mem_cons_self kissatZeroTables1Spec_xfree

private theorem fullEnv_has_zt2 :
    fullEnv.Has "kissat_zero_tables_part2" kissatZeroTables2Spec :=
  Env.Sat.has fullEnv_sat_internal (.tail _ List.mem_cons_self) kissatZeroTables2Spec_xfree

private theorem fullEnv_has_tiers_init :
    fullEnv.Has "kissat_tiers_init" tiersInitSpec :=
  Env.Sat.has fullEnv_sat_tiers List.mem_cons_self tiersInitSpec_xfree

private theorem fullEnv_has_parse_dimacs_body :
    fullEnv.Has "kissat_parse_dimacs_body" parseDimacsBodySpec :=
  Env.Sat.has fullEnv_sat_parse (e := ⟨"kissat_parse_dimacs_body", [i64, i64], [i64],
    parseDimacsBodySpec, true⟩) (by simp [Spec.Parse.specs])
    (by unfold parseDimacsBodySpec; xfree)

private theorem fullEnv_has_preprocess :
    fullEnv.Has "kissat_preprocess" preprocessSpec :=
  Spec.Search.has_kissat_preprocess_dual fullEnv_sat.right

private theorem fullEnv_has_search :
    fullEnv.Has "kissat_search" searchSpec :=
  Spec.Search.has_kissat_search_dual fullEnv_sat.right

private theorem fullEnv_has_extend :
    fullEnv.Has "kissat_extend" extendSpec :=
  Spec.Extend.has_kissat_extend fullEnv_sat_extend

private theorem fullEnv_has_check_model :
    fullEnv.Has "kissat_check_model" kissatCheckModelSpec :=
  Spec.Dimacs.has_kissat_check_model fullEnv_sat_dimacs

private theorem fullSpecs_mem_dimacs {e : SpecEntry} (he : e ∈ Spec.Dimacs.specs) :
    e ∈ Proofs.Full.fullSpecs := by
  unfold Proofs.Full.fullSpecs Proofs.Full.fullLeafSpecs Proofs.FullLeaf.prePropLeafSpecs
  simp [he]

private theorem fullSpecs_mem_internal {e : SpecEntry} (he : e ∈ Spec.Internal.fullSpecs) :
    e ∈ Proofs.Full.fullSpecs := by
  unfold Proofs.Full.fullSpecs Proofs.Full.fullLeafSpecs Proofs.FullLeaf.prePropLeafSpecs
  simp [he]

private theorem fullSpecs_mem_tiers {e : SpecEntry} (he : e ∈ Spec.Tiers.specs) :
    e ∈ Proofs.Full.fullSpecs := by
  unfold Proofs.Full.fullSpecs Proofs.Full.fullLeafSpecs Proofs.FullLeaf.prePropLeafSpecs
  simp [he]

private theorem bv64_add_ofNat_assoc_b (b : BitVec 64) (m n : Nat) :
    (b + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = b + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem kHdr_eq {ρ₁ ρ₂ : Placement} {x₁ x₂ : BitVec 64}
    (h : ValRel kissatRelocCfg ρ₁ ρ₂ kHdr i64 x₁ x₂) :
    x₁ = ρ₁.base 1 + 2304#64 ∧ x₂ = ρ₂.base 1 + 2304#64 := by
  dsimp only [kHdr, ValRel] at h
  rcases h with ⟨_, o, hlo, hhi, _, _, rfl, rfl⟩
  have ho : o = 2304 := by omega
  subst ho; exact ⟨rfl, rfl⟩

private theorem kInPtr_rel {ρ₁ ρ₂ : Placement} (hV₁ : ValidPlacement kissatRelocCfg ρ₁)
    (hV₂ : ValidPlacement kissatRelocCfg ρ₂) (hsz0 : ρ₁.size 0 = ρ₂.size 0)
    {c₁ e₁ c₂ e₂ : BitVec 64} {len : Nat}
    (hc : ValRel kissatRelocCfg ρ₁ ρ₂ kInPtr i64 c₁ c₂)
    (he : ValRel kissatRelocCfg ρ₁ ρ₂ kInPtr i64 e₁ e₂)
    (he_eq : e₁ = c₁ + BitVec.ofNat 64 len) (hfit₁ : c₁.toNat + len < 2 ^ 64) :
    InRIn ρ₁ c₁ len ∧ c₂ = c₁ + ρ₁.delta ρ₂ 0 ∧
      e₂ = c₂ + BitVec.ofNat 64 len ∧ c₂.toNat + len < 2 ^ 64 := by
  dsimp only [kInPtr, ValRel, PtrBndRel] at hc he
  rcases hc with ⟨_, _, o1, _, ho1, rfl, rfl⟩
  rcases he with ⟨_, _, o2, _, ho2, rfl, he2⟩
  have hf₁ := hV₁.fits 0 (by decide)
  have hf₂ := hV₂.fits 0 (by decide)
  have hb0₁ : (ρ₁.base 0 + BitVec.ofNat 64 o1).toNat = (ρ₁.base 0).toNat + o1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hb0₂ : (ρ₁.base 0 + BitVec.ofNat 64 o2).toNat = (ρ₁.base 0).toNat + o2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have he_nat := congrArg BitVec.toNat he_eq
  rw [hb0₂, BitVec.toNat_add, hb0₁, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he_nat
  have hle : o1 + len ≤ ρ₁.size 0 := by omega
  have ho2_eq : o2 = o1 + len := by omega
  have hshift : ρ₂.base 0 + BitVec.ofNat 64 o1 =
      (ρ₁.base 0 + BitVec.ofNat 64 o1) + ρ₁.delta ρ₂ 0 := by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 o1), ← BitVec.add_assoc,
      Placement.base_add_delta]
  have h2_nat : (ρ₂.base 0 + BitVec.ofNat 64 o1).toNat = (ρ₂.base 0).toNat + o1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by omega, by omega⟩, hshift, ?_, by omega⟩
  rw [he2, ho2_eq, bv64_add_ofNat_assoc_b]

private theorem memRel_bytes_rdata_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {p₁ : BitVec 64} {bs : List UInt8} (hin : InRData ρ₁ p₁ bs.length)
    {Q_rem : Mem 64 → Prop} (h1 : (bytes p₁ bs ⋆ Q_rem) m₁) :
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (bytes (p₁ + ρ₁.delta ρ₂ 2) bs ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  have hr2 : 2 < kissatRelocCfg.numRegions := by decide
  have hfit2 := hvp.valid₁.fits 2 hr2
  have hlo := hin.1; have hhi := hin.2
  have hplt := p₁.isLt; have hb2lt := (ρ₁.base 2).isLt
  obtain ⟨off, hoff, hp1_eq⟩ :
      ∃ off : Nat, off + bs.length ≤ ρ₁.size 2 ∧ p₁ = ρ₁.base 2 + BitVec.ofNat 64 off :=
    ⟨p₁.toNat - (ρ₁.base 2).toNat, by omega, by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega⟩
  subst hp1_eq
  have hshift : (ρ₁.base 2 + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ 2 =
      ρ₂.base 2 + BitVec.ofNat 64 off := by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), ← BitVec.add_assoc,
      Placement.base_add_delta]
  rw [hshift]
  exact memRel_bytesAt_strip hvp hm hr2 hoff (fun _ _ => rfl) (fun h => by cases h) h1

private theorem sep_eq_subst_b {P Q : Mem 64 → Prop} {r m : Mem 64}
    (h1 : (P ⋆ Eq r) m) (h2 : Q r) : (P ⋆ Q) m :=
  sep_mono_r (fun _ hx => Eq.subst hx h2) h1

private theorem strip_arr_tag {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {h : FullHdr} (a : ArrayFieldTag) (ha_in : DataArrInRData ρ₁ h a)
    {t : Ty} (ht : t = a.elemTy) (xs : List (Val t))
    (hxlen : t.bytes * xs.length = a.elemTy.bytes * expectedArrLen h a)
    {Q_rem : Mem 64 → Prop} (h1 : (array (t := t) (a.ptr h) xs ⋆ Q_rem) m₁) :
    let h' := relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (array (t := t) (a.ptr h') xs ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  subst ht
  have hin : InRData ρ₁ (a.ptr h) (a.elemTy.bytes * xs.length) := by
    rw [hxlen, Nat.mul_comm]; exact ha_in
  obtain ⟨rf1, rf2, hrem, hm2, hmrel⟩ := memRel_array_inRData_strip hvp hm hin h1
  rw [← ArrayFieldTag.ptr_relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2) a] at hm2
  exact ⟨rf1, rf2, hrem, hm2, hmrel⟩

private theorem strip_arr64_tag {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {h : FullHdr} (a : ArrayFieldTag) (ha_in : DataArrInRData ρ₁ h a)
    (ht : a.elemTy = i64) (xs : List (BitVec 64))
    (hxlen : 8 * xs.length = 8 * expectedArrLen h a)
    {Q_rem : Mem 64 → Prop} (h1 : (array64 (a.ptr h) xs ⋆ Q_rem) m₁) :
    let h' := relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (array64 (a.ptr h') xs ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  dsimp only
  simp only [array64_eq_array] at h1 ⊢
  exact strip_arr_tag hvp hm a ha_in ht.symm xs (by simp [ht, Ty.bytes, Ty.size, hxlen]) h1

/-! ## 3. All `19` `CalleeBoundaryReloc` Instantiations & `tblSolveBytes` Chain -/

private theorem boundary_callee_of_phase {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁)
    {fn : Fn} (hfn : fn ∈ kissatModule.fns) {sig : RelocSig}
    (hsig : kissatPhaseTbl.lookup fn.name = some sig)
    (htr_arg : sig.argKinds.all RKind.isTransitive = true)
    (htr_ret : sig.retKinds.all RKind.isTransitive = true)
    (hmove : ∀ xs₁ m₁ Q₁,
      detEnv ρ₁ fn.name fn.as fn.rs xs₁ m₁ Q₁ (fun _ _ _ _ => False) →
      ∀ ρ xs m, ValidPlacement kissatRelocCfg ρ →
        (∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ.size r) →
        TupValRel kissatRelocCfg ρ₁ ρ sig.argKinds fn.as xs₁ xs →
        MemRel kissatRelocCfg ρ₁ ρ m₁ m →
        ∃ Q, fullEnv fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == fn.name then some sig else none) := by
  refine calleeBoundary_of_fn (kissatDetModuleOk ρ₁).nodup hfn
    fun xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm fuel₁ r₁ m₁' h1 => ?_
  have hlock := kissat_fnRelocLockstep hfn hsig
  obtain ⟨r₂, m₂', h2, _, _, hret, hm'⟩ :=
    Fn.detOutcome_reloc_any_valid hlock hV₁ hV₂ hsz hfit kissatRelocCfg_fieldRangesScalar
      htr_arg htr_ret hargs hm h1
      (fun ρ xs m hV hsz' ha' hm' => by
        obtain ⟨Q, hQ⟩ := hmove xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' ha' hm'
        exact full_moduleOk.interpFn_not_ub rfl hfn hQ fuel₁)
  exact ⟨fuel₁, r₂, m₂', h2, hret, hm'⟩

private theorem fnMem_dimacs5 : Src.Dimacs.fns[5] ∈ kissatModule.fns := by
  rw [kissatModule_fns]; unfold kissatFns
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  simp [List.getElem_mem]

private theorem fnMem_dimacs7 : Src.Dimacs.fns[7] ∈ kissatModule.fns := by
  rw [kissatModule_fns]; unfold kissatFns
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  simp [List.getElem_mem]

private theorem fnMem_internal (i : Nat) (hi : i < Src.Internal.fns.length) :
    Src.Internal.fns[i] ∈ kissatModule.fns := by
  rw [kissatModule_fns]; unfold kissatFns
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  simp [List.getElem_mem hi]

private theorem fnMem_tiers0 : Src.Tiers.fns[0] ∈ kissatModule.fns := by
  rw [kissatModule_fns]; unfold kissatFns
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  simp [List.getElem_mem]

private theorem fnMem_parse4 : Src.Parse.fns[4] ∈ kissatModule.fns := by
  rw [kissatModule_fns]; unfold kissatFns
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  simp [List.getElem_mem]

private theorem fnMem_extend4 : Src.Extend.fns[4] ∈ kissatModule.fns := by
  rw [kissatModule_fns]; unfold kissatFns
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  simp [List.getElem_mem]

private theorem fnMem_search (i : Nat) (hi : i < Src.Search.fns.length) :
    Src.Search.fns[i] ∈ kissatModule.fns := by
  rw [kissatModule_fns]; unfold kissatFns
  exact List.mem_append_right _ (List.getElem_mem hi)

private theorem cal_parse_header {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_parse_header" then
        some (mkSig [kInPtr, kInPtr, kHdr] [kScal]) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit fnMem_dimacs5 (by t_kernel_rfl)
    (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  have hfull : fullEnv "kissat_parse_header" [i64, i64, i64] [.bool] xs₁ m₁ Q₁ _ :=
    (detEnv_eq_fullEnv_of_not_mem (by decide)).mp hΓ
  have hspec := ofTable_extract
    (e := ⟨"kissat_parse_header", [i64, i64, i64], [.bool], kissatParseHeaderSpec, true⟩)
    (fullSpecs_mem_dimacs (by simp [Spec.Dimacs.specs])) Proofs.Full.fullSpecs_nodup rfl
    kissatParseHeaderSpec_xfree hfull
  rcases xs₁ with ⟨c₁, e₁, d₁, ⟨⟩⟩
  rcases xs with ⟨c, e, d, ⟨⟩⟩
  rcases hargs with ⟨hc, he, hd, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq hd
  rcases hspec with ⟨dm, cbs, R, he_eq, hc_fit, hm1, _⟩
  obtain ⟨hin, hc_sh, he_sh, hc_fit2⟩ :=
    kInPtr_rel hV₁ hV (hsz' 0 (by decide)) hc he he_eq hc_fit
  have hm1' : (bytes c₁ cbs ⋆ (Eq (dm.At (ρ₁.base 1 + 2304#64)) ⋆ R)) m₁ :=
    sep_cast hm1 (by ac_rfl)
  obtain ⟨_, rf2a, hr_a, hm2a, hmrel⟩ :=
    memRel_bytes_in_strip ⟨hV₁, hV, hsz'⟩ hm hin.1 hin.2 hm1'
  rw [← hc_sh] at hm2a
  obtain ⟨_, _, rf2b, _, hm2b, _⟩ :=
    memRel_dimacs_strip ⟨hV₁, hV, hsz'⟩ hmrel (d₁ := dm) hr_a
  refine ⟨fun _ _ => True, fullEnv_has_parse_header _ _ _ _
    ⟨{ dm with cur := dm.cur + ρ₁.delta ρ 0 }, cbs, Eq rf2b, he_sh, hc_fit2, ?_, ?_⟩⟩
  · exact sep_cast (sep_eq_subst_b hm2a hm2b) (by ac_rfl)
  · cases parseHeader cbs with
    | none => intro _ _ _; trivial
    | some _ => intro _ _ _ _ _ _ _; trivial

private theorem cal_fixed_bytes {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_fixed_bytes" then some (pureScalSig 1 1) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_internal 2 (by decide))
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m _ _ hargs _ => ?_
  have hfull : fullEnv "kissat_fixed_bytes" [i64] [i64] xs₁ m₁ Q₁ _ :=
    (detEnv_eq_fullEnv_of_not_mem (by decide)).mp hΓ
  have hspec := ofTable_extract
    (e := ⟨"kissat_fixed_bytes", [i64], [i64], kissatFixedBytesSpec, true⟩)
    (fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) Proofs.Full.fullSpecs_nodup rfl
    kissatFixedBytesSpec_xfree hfull
  rcases xs₁ with ⟨mv, ⟨⟩⟩; rcases xs with ⟨mv2, ⟨⟩⟩
  rcases hargs with ⟨hmv, _⟩
  rcases hmv with ⟨rfl, _⟩
  exact ⟨fun _ _ => True, fullEnv_has_fixed_bytes _ _ _ _ ⟨hspec.1, trivial⟩⟩

private theorem cal_calc_max_vars {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_calc_max_vars" then some (pureScalSig 4 1) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_internal 5 (by decide))
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m _ _ hargs _ => ?_
  have hfull : fullEnv "kissat_calc_max_vars" [i64, i64, i64, i64] [i64] xs₁ m₁ Q₁ _ :=
    (detEnv_eq_fullEnv_of_not_mem (by decide)).mp hΓ
  have hspec := ofTable_extract
    (e := ⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64], kissatCalcMaxVarsSpec, true⟩)
    (fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) Proofs.Full.fullSpecs_nodup rfl
    kissatCalcMaxVarsSpec_xfree hfull
  rcases xs₁ with ⟨a1, a2, a3, a4, ⟨⟩⟩; rcases xs with ⟨b1, b2, b3, b4, ⟨⟩⟩
  rcases hargs with ⟨⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, _⟩
  exact ⟨fun _ _ => True, fullEnv_has_calc_max_vars _ _ _ _
    ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, fun _ _ _ _ => trivial⟩⟩

private theorem cal_calc_extend_cap {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_calc_extend_cap" then some (pureScalSig 1 1) else none) :=
  boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_internal 6 (by decide))
    (by t_kernel_rfl) (by decide) (by decide) fun _ _ _ _ _ xs m _ _ _ _ =>
    ⟨fun _ _ => True, fullEnv_has_calc_extend_cap xs m _ _ fun _ _ _ _ => trivial⟩

private theorem cal_calc_scratch_cap {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_calc_scratch_cap" then some (pureScalSig 1 1) else none) :=
  boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_internal 7 (by decide))
    (by t_kernel_rfl) (by decide) (by decide) fun _ _ _ _ _ xs m _ _ _ _ =>
    ⟨fun _ _ => True, fullEnv_has_calc_scratch_cap xs m _ _ fun _ _ _ _ => trivial⟩

private theorem cal_init_header {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_init_header" then some (hdrScalSig 4 0) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_internal 4 (by decide))
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  have hfull : fullEnv "kissat_init_header" [i64, i64, i64, i64] [] xs₁ m₁ Q₁ _ :=
    (detEnv_eq_fullEnv_of_not_mem (by decide)).mp hΓ
  have hspec := ofTable_extract
    (e := ⟨"kissat_init_header", [i64, i64, i64, i64], [], kissatInitHeaderSpec, true⟩)
    (fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) Proofs.Full.fullSpecs_nodup rfl
    kissatInitHeaderSpec_xfree hfull
  rcases xs₁ with ⟨hp₁, mv₁, mx₁, fl₁, ⟨⟩⟩; rcases xs with ⟨hp, mv, mx, fl, ⟨⟩⟩
  rcases hargs with ⟨hhp, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq hhp
  rcases hspec with ⟨hd, R, hm1, _⟩
  obtain ⟨_, _, rf2, _, hm2, _⟩ := memRel_fullHdr_strip ⟨hV₁, hV, hsz'⟩ hm (hd₁ := hd) hm1
  exact ⟨fun _ _ => True, fullEnv_has_init_header _ _ _ _ ⟨_, Eq rf2, hm2, fun _ _ => trivial⟩⟩

private theorem cal_tiers_init {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_tiers_init" then some (hdrScalSig 1 0) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit fnMem_tiers0 (by t_kernel_rfl)
    (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  have hfull : fullEnv "kissat_tiers_init" [i64] [] xs₁ m₁ Q₁ _ :=
    (detEnv_eq_fullEnv_of_not_mem (by decide)).mp hΓ
  have hspec := ofTable_extract
    (e := ⟨"kissat_tiers_init", [i64], [], tiersInitSpec, true⟩)
    (fullSpecs_mem_tiers (by simp [Spec.Tiers.specs])) Proofs.Full.fullSpecs_nodup rfl
    tiersInitSpec_xfree hfull
  rcases xs₁ with ⟨hp₁, ⟨⟩⟩; rcases xs with ⟨hp, ⟨⟩⟩
  rcases hargs with ⟨hhp, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq hhp
  rcases hspec with ⟨sw, ext, R, hext, hm1, _⟩
  obtain ⟨_, rf2, _, hm2, _⟩ := memRel_wmMem_false_strip ⟨hV₁, hV, hsz'⟩ hm hext hm1
  exact ⟨fun _ _ => True,
    fullEnv_has_tiers_init _ _ _ _ ⟨sw, ext, Eq rf2, hext, hm2, fun _ _ => trivial⟩⟩

private theorem cal_zt1 {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_zero_tables_part1" then some (hdrScalSig 1 0) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_internal 0 (by decide))
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  have hdet := ofTable_extract
    (e := ⟨"kissat_zero_tables_part1", [i64], [], detZeroTables1Spec ρ₁, true⟩)
    (by simp [detNewSpecs]) (detNewSpecs_nodup' ρ₁) rfl
    (by unfold detZeroTables1Spec; xfree)
    ((Env.override_pos (f := "kissat_zero_tables_part1") (by decide)).mp hΓ)
  rcases xs₁ with ⟨hp₁, ⟨⟩⟩; rcases xs with ⟨hp, ⟨⟩⟩
  rcases hargs with ⟨hhp, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq hhp
  rcases hdet with ⟨h, vals, wvals, lmrk, wvec, repr, tmk, trc, wstk, mstk, gu, ll, R,
    hAll, hmx, hmd, hwc, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hm1, _⟩
  have hvp : ValidPair kissatRelocCfg ρ₁ ρ := ⟨hV₁, hV, hsz'⟩
  have hm1' : (Eq (h.At (ρ₁.base 1 + 2304#64)) ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i8) h.walk_vals wvals ⋆ (array (t := i8) h.lit_mark lmrk ⋆
      (array (t := i32) h.watch_vec wvec ⋆ (array (t := i32) h.repr repr ⋆
      (array (t := i32) h.tarjan_mark tmk ⋆ (array (t := i32) h.tarjan_reach trc ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.min_stk mstk ⋆
      (array (t := i32) h.glue_used gu ⋆ (array (t := i32) h.last_learned ll ⋆ R)))))))))))) m₁ :=
    sep_cast hm1 (by ac_rfl)
  obtain ⟨_, r1, s0, hr1, hm2_0, hrel0⟩ := memRel_fullHdr_strip hvp hm (hd₁ := h) hm1'
  let h' := relocateFullHdr h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2)
  obtain ⟨r2, s1, hr2, hm2_1, hrel1⟩ := strip_arr_tag hvp hrel0 .values (hAll .values) rfl vals
    (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l1]) hr1
  obtain ⟨r3, s2, hr3, hm2_2, hrel2⟩ := strip_arr_tag hvp hrel1 .walk_vals (hAll .walk_vals)
    rfl wvals (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l2]) hr2
  obtain ⟨r4, s3, hr4, hm2_3, hrel3⟩ := strip_arr_tag hvp hrel2 .lit_mark (hAll .lit_mark)
    rfl lmrk (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l3]) hr3
  obtain ⟨r5, s4, hr5, hm2_4, hrel4⟩ := strip_arr_tag hvp hrel3 .watch_vec (hAll .watch_vec)
    rfl wvec (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l4]) hr4
  obtain ⟨r6, s5, hr6, hm2_5, hrel5⟩ := strip_arr_tag hvp hrel4 .repr (hAll .repr)
    rfl repr (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l5]) hr5
  obtain ⟨r7, s6, hr7, hm2_6, hrel6⟩ := strip_arr_tag hvp hrel5 .tarjan_mark (hAll .tarjan_mark)
    rfl tmk (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l6]) hr6
  obtain ⟨r8, s7, hr8, hm2_7, hrel7⟩ := strip_arr_tag hvp hrel6 .tarjan_reach (hAll .tarjan_reach)
    rfl trc (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l7]) hr7
  obtain ⟨r9, s8, hr9, hm2_8, hrel8⟩ := strip_arr_tag hvp hrel7 .watch_stk (hAll .watch_stk)
    rfl wstk (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l8]) hr8
  obtain ⟨r10, s9, hr10, hm2_9, hrel9⟩ := strip_arr_tag hvp hrel8 .min_stk (hAll .min_stk)
    rfl mstk (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l9]) hr9
  obtain ⟨r11, s10, hr11, hm2_10, hrel10⟩ := strip_arr_tag hvp hrel9 .glue_used (hAll .glue_used)
    rfl gu (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l10]) hr10
  obtain ⟨_, s11, _, hm2_11, _⟩ := strip_arr_tag hvp hrel10 .last_learned (hAll .last_learned)
    rfl ll (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l11]) hr11
  have hm_out : (Eq (h'.At (ρ.base 1 + 2304#64)) ⋆ array (t := i8) h'.values vals ⋆
      array (t := i8) h'.walk_vals wvals ⋆ array (t := i8) h'.lit_mark lmrk ⋆
      array (t := i32) h'.watch_vec wvec ⋆ array (t := i32) h'.repr repr ⋆
      array (t := i32) h'.tarjan_mark tmk ⋆ array (t := i32) h'.tarjan_reach trc ⋆
      array (t := i32) h'.watch_stk wstk ⋆ array (t := i32) h'.min_stk mstk ⋆
      array (t := i32) h'.glue_used gu ⋆ array (t := i32) h'.last_learned ll ⋆ Eq s11) m := by
    have h10' := sep_eq_subst_b hm2_10 hm2_11
    have h9' := sep_eq_subst_b hm2_9 h10'
    have h8' := sep_eq_subst_b hm2_8 h9'
    have h7' := sep_eq_subst_b hm2_7 h8'
    have h6' := sep_eq_subst_b hm2_6 h7'
    have h5' := sep_eq_subst_b hm2_5 h6'
    have h4' := sep_eq_subst_b hm2_4 h5'
    have h3' := sep_eq_subst_b hm2_3 h4'
    have h2' := sep_eq_subst_b hm2_2 h3'
    have h1' := sep_eq_subst_b hm2_1 h2'
    have h0' := sep_eq_subst_b hm2_0 h1'
    dsimp only [ArrayFieldTag.ptr, ArrayFieldTag.elemTy] at h0'
    exact sep_cast h0' (by dsimp only [h']; ac_rfl)
  refine ⟨fun _ _ => True, fullEnv_has_zt1 _ _ _ _
    ⟨h', vals, wvals, lmrk, wvec, repr, tmk, trc, wstk, mstk, gu, ll, Eq s11,
      hmx, hmd, hwc, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hm_out, fun _ _ => trivial⟩⟩

private theorem cal_zt2 {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_zero_tables_part2" then some (hdrScalSig 1 0) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_internal 1 (by decide))
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  have hdet := ofTable_extract
    (e := ⟨"kissat_zero_tables_part2", [i64], [], detZeroTables2Spec ρ₁, true⟩)
    (by simp [detNewSpecs]) (detNewSpecs_nodup' ρ₁) rfl
    (by unfold detZeroTables2Spec; xfree)
    ((Env.override_pos (f := "kissat_zero_tables_part2") (by decide)).mp hΓ)
  rcases xs₁ with ⟨hp₁, ⟨⟩⟩; rcases xs with ⟨hp, ⟨⟩⟩
  rcases hargs with ⟨hhp, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq hhp
  rcases hdet with ⟨h, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, hpa, pos, qp, qn, qs,
    ftrl, fdec, sc, sig, R, hAll, hmx, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12,
    l13, l14, l15, l16, l17, hm1, _⟩
  have hvp : ValidPair kissatRelocCfg ρ₁ ρ := ⟨hV₁, hV, hsz'⟩
  have hm1' : (Eq (h.At (ρ₁.base 1 + 2304#64)) ⋆ (array (t := i8) h.mark mrk ⋆
      (array (t := i8) h.phases ph ⋆ (array (t := i8) h.phases_target ptgt ⋆
      (array (t := i8) h.phases_best pbst ⋆ (array (t := i8) h.walk_best wbst ⋆
      (array (t := i32) h.flags fl ⋆ (array (t := i32) h.level lvl ⋆
      (array (t := i32) h.reason rsns ⋆ (array (t := i32) h.heap hpa ⋆
      (array (t := i32) h.pos pos ⋆ (array (t := i32) h.q_prev qp ⋆
      (array (t := i32) h.q_next qn ⋆ (array (t := i32) h.q_stamp qs ⋆
      (array (t := i32) h.frame_trail ftrl ⋆ (array (t := i32) h.frame_dec fdec ⋆
      (array64 h.score sc ⋆ (array64 h.sim_sig sig ⋆ R)))))))))))))))))) m₁ :=
    sep_cast hm1 (by ac_rfl)
  obtain ⟨_, r1, s0, hr1, hm2_0, hrel0⟩ := memRel_fullHdr_strip hvp hm (hd₁ := h) hm1'
  let h' := relocateFullHdr h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2)
  obtain ⟨r2, s1, hr2, hm2_1, hrel1⟩ := strip_arr_tag hvp hrel0 .mark (hAll .mark) rfl mrk
    (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l1]) hr1
  obtain ⟨r3, s2, hr3, hm2_2, hrel2⟩ := strip_arr_tag hvp hrel1 .phases (hAll .phases) rfl ph
    (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l2]) hr2
  obtain ⟨r4, s3, hr4, hm2_3, hrel3⟩ := strip_arr_tag hvp hrel2 .phases_target
    (hAll .phases_target) rfl ptgt
    (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l3]) hr3
  obtain ⟨r5, s4, hr5, hm2_4, hrel4⟩ := strip_arr_tag hvp hrel3 .phases_best
    (hAll .phases_best) rfl pbst
    (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l4]) hr4
  obtain ⟨r6, s5, hr6, hm2_5, hrel5⟩ := strip_arr_tag hvp hrel4 .walk_best (hAll .walk_best)
    rfl wbst (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l5]) hr5
  obtain ⟨r7, s6, hr7, hm2_6, hrel6⟩ := strip_arr_tag hvp hrel5 .flags (hAll .flags) rfl fl
    (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l6]) hr6
  obtain ⟨r8, s7, hr8, hm2_7, hrel7⟩ := strip_arr_tag hvp hrel6 .level (hAll .level) rfl lvl
    (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l7]) hr7
  obtain ⟨r9, s8, hr9, hm2_8, hrel8⟩ := strip_arr_tag hvp hrel7 .reason (hAll .reason) rfl rsns
    (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l8]) hr8
  obtain ⟨r10, s9, hr10, hm2_9, hrel9⟩ := strip_arr_tag hvp hrel8 .heap (hAll .heap) rfl hpa
    (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l9]) hr9
  obtain ⟨r11, s10, hr11, hm2_10, hrel10⟩ := strip_arr_tag hvp hrel9 .pos (hAll .pos) rfl pos
    (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l10]) hr10
  obtain ⟨r12, s11, hr12, hm2_11, hrel11⟩ := strip_arr_tag hvp hrel10 .q_prev (hAll .q_prev)
    rfl qp (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l11]) hr11
  obtain ⟨r13, s12, hr13, hm2_12, hrel12⟩ := strip_arr_tag hvp hrel11 .q_next (hAll .q_next)
    rfl qn (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l12]) hr12
  obtain ⟨r14, s13, hr14, hm2_13, hrel13⟩ := strip_arr_tag hvp hrel12 .q_stamp (hAll .q_stamp)
    rfl qs (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l13]) hr13
  obtain ⟨r15, s14, hr15, hm2_14, hrel14⟩ := strip_arr_tag hvp hrel13 .frame_trail
    (hAll .frame_trail) rfl ftrl
    (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l14]) hr14
  obtain ⟨r16, s15, hr16, hm2_15, hrel15⟩ := strip_arr_tag hvp hrel14 .frame_dec
    (hAll .frame_dec) rfl fdec
    (by dsimp only [ArrayFieldTag.elemTy, expectedArrLen]; rw [l15]) hr15
  obtain ⟨r17, s16, hr17, hm2_16, hrel16⟩ := strip_arr64_tag hvp hrel15 .score (hAll .score)
    rfl sc (by dsimp only [expectedArrLen]; rw [l16]) hr16
  obtain ⟨_, s17, _, hm2_17, _⟩ := strip_arr64_tag hvp hrel16 .sim_sig (hAll .sim_sig)
    rfl sig (by dsimp only [expectedArrLen]; rw [l17]) hr17
  have hm_out : (Eq (h'.At (ρ.base 1 + 2304#64)) ⋆ array (t := i8) h'.mark mrk ⋆
      array (t := i8) h'.phases ph ⋆ array (t := i8) h'.phases_target ptgt ⋆
      array (t := i8) h'.phases_best pbst ⋆ array (t := i8) h'.walk_best wbst ⋆
      array (t := i32) h'.flags fl ⋆ array (t := i32) h'.level lvl ⋆
      array (t := i32) h'.reason rsns ⋆ array (t := i32) h'.heap hpa ⋆
      array (t := i32) h'.pos pos ⋆ array (t := i32) h'.q_prev qp ⋆
      array (t := i32) h'.q_next qn ⋆ array (t := i32) h'.q_stamp qs ⋆
      array (t := i32) h'.frame_trail ftrl ⋆ array (t := i32) h'.frame_dec fdec ⋆
      array64 h'.score sc ⋆ array64 h'.sim_sig sig ⋆ Eq s17) m := by
    have k16 := sep_eq_subst_b hm2_16 hm2_17
    have k15 := sep_eq_subst_b hm2_15 k16
    have k14 := sep_eq_subst_b hm2_14 k15
    have k13 := sep_eq_subst_b hm2_13 k14
    have k12 := sep_eq_subst_b hm2_12 k13
    have k11 := sep_eq_subst_b hm2_11 k12
    have k10 := sep_eq_subst_b hm2_10 k11
    have k9 := sep_eq_subst_b hm2_9 k10
    have k8 := sep_eq_subst_b hm2_8 k9
    have k7 := sep_eq_subst_b hm2_7 k8
    have k6 := sep_eq_subst_b hm2_6 k7
    have k5 := sep_eq_subst_b hm2_5 k6
    have k4 := sep_eq_subst_b hm2_4 k5
    have k3 := sep_eq_subst_b hm2_3 k4
    have k2 := sep_eq_subst_b hm2_2 k3
    have k1 := sep_eq_subst_b hm2_1 k2
    have k0 := sep_eq_subst_b hm2_0 k1
    dsimp only [ArrayFieldTag.ptr, ArrayFieldTag.elemTy] at k0
    exact sep_cast k0 (by dsimp only [h']; ac_rfl)
  refine ⟨fun _ _ => True, fullEnv_has_zt2 _ _ _ _
    ⟨h', mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, hpa, pos, qp, qn, qs, ftrl, fdec, sc, sig,
      Eq s17, hmx, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17,
      hm_out, fun _ _ => trivial⟩⟩

private theorem cal_parse_dimacs_body {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_parse_dimacs_body" then some (mkSig [kHdr, kInPtr] [kScal])
        else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit fnMem_parse4
    (sig := mkSig [kHdr, kInPtr] [kScal]) (by t_kernel_rfl)
    (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  have hdet := ofTable_extract
    (e := ⟨"kissat_parse_dimacs_body", [i64, i64], [i64], detParseDimacsBodySpec ρ₁, true⟩)
    (by simp [detNewSpecs]) (detNewSpecs_nodup' ρ₁) rfl
    (by unfold detParseDimacsBodySpec; xfree)
    ((Env.override_pos (f := "kissat_parse_dimacs_body") (by decide)).mp hΓ)
  rcases xs₁ with ⟨hp₁, ce₁, ⟨⟩⟩; rcases xs with ⟨hp, ce, ⟨⟩⟩
  rcases hargs with ⟨hhp, hce, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq hhp
  rcases hdet with ⟨cp₁, cbs, i0, h, ext, vs, R, hInCnf, hAll, hpre, hm1, _⟩
  have hvp : ValidPair kissatRelocCfg ρ₁ ρ := ⟨hV₁, hV, hsz'⟩
  have hs0 := hsz' 0 (by decide)
  have hcp_rel : ValRel kissatRelocCfg ρ₁ ρ kInPtr i64 cp₁ (cp₁ + ρ₁.delta ρ 0) := by
    have hfit0 := hV₁.fits 0 (by decide)
    have hcplt := cp₁.isLt; have hb0lt := (ρ₁.base 0).isLt
    have hcnf1 := hInCnf.1; have hcnf2 := hInCnf.2
    obtain ⟨off, hoff, hcp_eq⟩ :
        ∃ off : Nat, off + cbs.length ≤ ρ₁.size 0 ∧ cp₁ = ρ₁.base 0 + BitVec.ofNat 64 off :=
      ⟨cp₁.toNat - (ρ₁.base 0).toNat, by omega, by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega⟩
    have hsh :
        ρ.base 0 + BitVec.ofNat 64 off = (ρ₁.base 0 + BitVec.ofNat 64 off) + ρ₁.delta ρ 0 := by
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), ← BitVec.add_assoc,
        Placement.base_add_delta]
    refine ⟨Nat.zero_lt_succ _, by decide, off, Nat.zero_le _, by omega, hcp_eq, ?_⟩
    rw [← hcp_eq] at hsh; exact hsh.symm
  obtain ⟨_, _, hce_eq, hc_fit2⟩ :=
    kInPtr_rel hV₁ hV hs0 hcp_rel hce hpre.cend_eq hpre.cnf_fit
  have hm1' : (bytes cp₁ cbs ⋆ (ParseM6Mem (ρ₁.base 1 + 2304#64) h ext vs ⋆ R)) m₁ :=
    sep_cast hm1 (by ac_rfl)
  obtain ⟨r_a, rf2a, hr_a, hm2a, hrel_a⟩ :=
    memRel_bytes_in_strip hvp hm hInCnf.1 hInCnf.2 hm1'
  have hm1_m6 : ((Eq (h.At (ρ₁.base 1 + 2304#64)) ⋆
      array64 ((ρ₁.base 1 + 2304#64) - 2304#64) ext ⋆
      ArrSet h Spec.Parse.parseArrs vs) ⋆ R) r_a := by
    dsimp only [ParseM6Mem] at hr_a; exact hr_a
  obtain ⟨_, rf2b, _, hm2b, _⟩ := memRel_m6Mem_strip hvp hrel_a hpre.m6.2
    hpre.lens (fun a _ => hAll a) hm1_m6
  let δ₀ := ρ₁.delta ρ 0
  let δ₂ := ρ₁.delta ρ 2
  let h' := relocateFullHdr h δ₀ δ₂
  have hm_m6' : (ParseM6Mem (ρ.base 1 + 2304#64) h' ext vs ⋆ Eq rf2b) rf2a := hm2b
  have hm_full : (bytes (cp₁ + δ₀) cbs ⋆ ParseM6Mem (ρ.base 1 + 2304#64) h' ext vs ⋆ Eq rf2b) m :=
    sep_cast (sep_eq_subst_b hm2a hm_m6') (by ac_rfl)
  have hpre' : ParseBodyPre (ρ.base 1 + 2304#64) ce (cp₁ + δ₀) cbs i0 h' ext vs :=
    { m6 := m6Geom_relocate hV rfl hpre.m6.2
      bounds := parseHdrBounds_relocate h δ₀ δ₂ hpre.bounds
      lens := arrLensOk_relocate h δ₀ δ₂ hpre.lens
      cend_eq := hce_eq
      cnf_fit := hc_fit2
      i0_le := hpre.i0_le
      header_ok := hpre.header_ok
      cur_vars_eq := hpre.cur_vars_eq
      d_cur_eq := by
        change h.d.cur + δ₀ = (cp₁ + δ₀) + BitVec.ofNat 64 i0
        rw [hpre.d_cur_eq, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i0),
          ← BitVec.add_assoc]
      cur_level_zero := hpre.cur_level_zero
      trail_end_zero := hpre.trail_end_zero
      propagated_zero := hpre.propagated_zero
      arena_len_zero := hpre.arena_len_zero
      oom_zero := hpre.oom_zero
      probing_zero := hpre.probing_zero
      inconsistent_zero := hpre.inconsistent_zero
      values_zero := hpre.values_zero
      wvec_zero := hpre.wvec_zero
      sparse := parseSparseInv_relocate h δ₀ δ₂ hpre.sparse }
  exact ⟨fun _ _ => True, fullEnv_has_parse_dimacs_body _ _ _ _
    ⟨cp₁ + δ₀, cbs, i0, h', ext, vs, Eq rf2b, hpre', hm_full, fun _ _ _ _ _ _ _ => trivial⟩⟩

private theorem cal_preprocess {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_preprocess" then some (hdrScalSig 1 1) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_search 0 (by decide))
    (sig := hdrScalSig 1 1) (by t_kernel_rfl)
    (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  have hdet := ofTable_extract
    (e := ⟨"kissat_preprocess", [i64], [i64], detPreprocessSpec ρ₁, true⟩)
    (by simp [detNewSpecs]) (detNewSpecs_nodup' ρ₁) rfl
    (by unfold detPreprocessSpec; xfree)
    ((Env.override_pos (f := "kissat_preprocess") (by decide)).mp hΓ)
  rcases xs₁ with ⟨hp₁, ⟨⟩⟩; rcases xs with ⟨hp, ⟨⟩⟩
  rcases hargs with ⟨hhp, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq hhp
  rcases hdet with ⟨F0, h, ext, vs, R, hAll, hSwp, hm6, hb, hl, hsp, hcl, hm1, _⟩
  have hvp : ValidPair kissatRelocCfg ρ₁ ρ := ⟨hV₁, hV, hsz'⟩
  obtain ⟨_, rf2, _, hm2, _⟩ :=
    memRel_m6SwpMem_strip hvp hm hm6.2 hl (fun a _ => hAll a) hSwp hm1
  exact ⟨fun _ _ => True, fullEnv_has_preprocess _ _ _ _
    ⟨F0, _, ext, vs, Eq rf2, m6Geom_relocate hV rfl hm6.2,
      searchHdrBounds_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hb,
      arrLensOk_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hl,
      searchSparseInv_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hsp, hcl, hm2,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩

private theorem cal_search {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_search" then some (hdrScalSig 1 1) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_search 2 (by decide))
    (sig := hdrScalSig 1 1) (by t_kernel_rfl)
    (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  have hdet := ofTable_extract
    (e := ⟨"kissat_search", [i64], [i64], detSearchSpec ρ₁, true⟩)
    (by simp [detNewSpecs]) (detNewSpecs_nodup' ρ₁) rfl
    (by unfold detSearchSpec; xfree)
    ((Env.override_pos (f := "kissat_search") (by decide)).mp hΓ)
  rcases xs₁ with ⟨hp₁, ⟨⟩⟩; rcases xs with ⟨hp, ⟨⟩⟩
  rcases hargs with ⟨hhp, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq hhp
  rcases hdet with ⟨F0, h, ext, vs, R, hAll, hSwp, hm6, hb, hl, hsp, hcl, hm1, _⟩
  have hvp : ValidPair kissatRelocCfg ρ₁ ρ := ⟨hV₁, hV, hsz'⟩
  obtain ⟨_, rf2, _, hm2, _⟩ :=
    memRel_m6SwpMem_strip hvp hm hm6.2 hl (fun a _ => hAll a) hSwp hm1
  exact ⟨fun _ _ => True, fullEnv_has_search _ _ _ _
    ⟨F0, _, ext, vs, Eq rf2, m6Geom_relocate hV rfl hm6.2,
      searchHdrBounds_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hb,
      arrLensOk_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hl,
      searchSparseInv_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hsp, hcl, hm2,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩

private theorem cal_extend {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_extend" then some (hdrScalSig 1 0) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit fnMem_extend4 (sig := hdrScalSig 1 0)
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  have hdet := ofTable_extract
    (e := ⟨"kissat_extend", [i64], [], detExtendSpec ρ₁, true⟩)
    (by simp [detNewSpecs]) (detNewSpecs_nodup' ρ₁) rfl
    (by unfold detExtendSpec; xfree)
    ((Env.override_pos (f := "kissat_extend") (by decide)).mp hΓ)
  rcases xs₁ with ⟨hp₁, ⟨⟩⟩; rcases xs with ⟨hp, ⟨⟩⟩
  rcases hargs with ⟨hhp, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq hhp
  rcases hdet with ⟨h, vals, fl, ext, R, hAll, hok, hm1, _⟩
  have hvp : ValidPair kissatRelocCfg ρ₁ ρ := ⟨hV₁, hV, hsz'⟩
  have hm1' : (Eq (h.At (ρ₁.base 1 + 2304#64)) ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.flags fl ⋆ (array (t := i32) h.extend_stk ext ⋆ R)))) m₁ :=
    sep_cast hm1 (by ac_rfl)
  obtain ⟨_, r1, s0, hr1, hm2_0, hrel0⟩ := memRel_fullHdr_strip hvp hm (hd₁ := h) hm1'
  let h' := relocateFullHdr h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2)
  have hlen_vals : i8.bytes * vals.length = ArrayFieldTag.values.elemTy.bytes *
      expectedArrLen h .values := by
    simp [expectedArrLen, ArrayFieldTag.elemTy, hok.vals_len]
  have hlen_fl : i32.bytes * fl.length = ArrayFieldTag.flags.elemTy.bytes *
      expectedArrLen h .flags := by
    simp [expectedArrLen, ArrayFieldTag.elemTy, hok.fl_len]
  have hlen_ext : i32.bytes * ext.length = ArrayFieldTag.extend_stk.elemTy.bytes *
      expectedArrLen h .extend_stk := by
    simp [expectedArrLen, ArrayFieldTag.elemTy, hok.ext_len]
  obtain ⟨r2, s1, hr2, hm2_1, hrel1⟩ :=
    strip_arr_tag hvp hrel0 .values (hAll .values) rfl vals hlen_vals hr1
  obtain ⟨r3, s2, hr3, hm2_2, hrel2⟩ :=
    strip_arr_tag hvp hrel1 .flags (hAll .flags) rfl fl hlen_fl hr2
  obtain ⟨_, s3, _, hm2_3, _⟩ :=
    strip_arr_tag hvp hrel2 .extend_stk (hAll .extend_stk) rfl ext hlen_ext hr3
  have hm_out : (Eq (h'.At (ρ.base 1 + 2304#64)) ⋆ array (t := i8) h'.values vals ⋆
      array (t := i32) h'.flags fl ⋆ array (t := i32) h'.extend_stk ext ⋆ Eq s3) m := by
    have k2 := sep_eq_subst_b hm2_2 hm2_3
    have k1 := sep_eq_subst_b hm2_1 k2
    exact sep_cast (sep_eq_subst_b hm2_0 k1) (by ac_rfl)
  exact ⟨fun _ _ => True, fullEnv_has_extend _ _ _ _
    ⟨h', vals, fl, ext, Eq s3, extendStackOk_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hok,
      hm_out, fun _ _ _ _ => trivial⟩⟩

private theorem cal_check_model {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_check_model" then
        some (mkSig [kInPtr, kInPtr, kHdr, kDataPtr, kScal] [kScal]) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit fnMem_dimacs7
    (sig := mkSig [kInPtr, kInPtr, kHdr, kDataPtr, kScal] [kScal]) (by t_kernel_rfl)
    (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  have hdet := ofTable_extract
    (e := ⟨"kissat_check_model", [i64, i64, i64, i64, i64], [i64], detCheckModelSpec ρ₁, true⟩)
    (by simp [detNewSpecs]) (detNewSpecs_nodup' ρ₁) rfl
    (by unfold detCheckModelSpec; xfree)
    ((Env.override_pos (f := "kissat_check_model") (by decide)).mp hΓ)
  rcases xs₁ with ⟨c₁, e₁, d₁, v₁, mv₁, ⟨⟩⟩
  rcases xs with ⟨c, e, d, v, mv, ⟨⟩⟩
  rcases hargs with ⟨hc, he, hd, hv, ⟨rfl, _⟩, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq hd
  rcases hdet with ⟨dm, cbs, vbs, R, hInV, he_eq, hc_fit, hmv_le, hv_le, hm1, _⟩
  have hvp : ValidPair kissatRelocCfg ρ₁ ρ := ⟨hV₁, hV, hsz'⟩
  obtain ⟨hin, hc_sh, he_sh, hc_fit2⟩ :=
    kInPtr_rel hV₁ hV (hsz' 0 (by decide)) hc he he_eq hc_fit
  dsimp only [kDataPtr, ValRel] at hv
  rcases hv with ⟨_, hv_sh⟩
  have hm1' : (bytes c₁ cbs ⋆ (Eq (dm.At (ρ₁.base 1 + 2304#64)) ⋆ (bytes v₁ vbs ⋆ R))) m₁ :=
    sep_cast hm1 (by ac_rfl)
  obtain ⟨r1, _, hr1, hm2_0, hrel0⟩ :=
    memRel_bytes_in_strip hvp hm hin.1 hin.2 hm1'
  rw [← hc_sh] at hm2_0
  obtain ⟨_, _, _, hr2, hm2_1, hrel1⟩ := memRel_dimacs_strip hvp hrel0 (d₁ := dm) hr1
  obtain ⟨_, s2, _, hm2_2, _⟩ := memRel_bytes_rdata_strip hvp hrel1 hInV hr2
  rw [← hv_sh] at hm2_2
  have hm_out : (bytes c cbs ⋆ Eq ({ dm with cur := dm.cur + ρ₁.delta ρ 0 }.At
      (ρ.base 1 + 2304#64)) ⋆ bytes v vbs ⋆ Eq s2) m :=
    sep_cast (sep_eq_subst_b hm2_0 (sep_eq_subst_b hm2_1 hm2_2)) (by ac_rfl)
  exact ⟨fun _ _ => True, fullEnv_has_check_model _ _ _ _
    ⟨_, cbs, vbs, Eq s2, he_sh, hc_fit2, hmv_le, hv_le, hm_out, fun _ _ _ _ _ => trivial⟩⟩

private theorem cal_init_arenas {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64)
    (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_init_arenas" then
        some (mkSig [kHdr, kHdr, kScal, kScal] []) else none) := by
  have hSpec : ∀ xs m Q X,
      detEnv ρ₁ "kissat_init_arenas" [i64, i64, i64, i64] [] xs m Q X ↔
        kissatInitArenasSpec xs m Q X := fun xs m Q X => by
    rw [detEnv_eq_fullEnv_of_not_mem (by decide)]
    exact ⟨fun h => ofTable_extract
      (e := ⟨"kissat_init_arenas", [i64, i64, i64, i64], [], kissatInitArenasSpec, true⟩)
      (fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) Proofs.Full.fullSpecs_nodup rfl
      kissatInitArenasSpec_xfree h,
      fun h => fullEnv_has_init_arenas xs m Q X h⟩
  exact kissat_init_arenas_calleeBoundary (kissatDetModuleOk ρ₁) rfl hSpec fnInitArenas_mem hvp
    hcarve₁ hcarve₂

private theorem cal_cons {c : RelocCfg} {ρ₁ ρ₂ : Placement} {Γ : Env} {M : Module}
    {name : Sym} {sig : RelocSig} {rest : SigTable}
    (hhead : CalleeBoundaryReloc c ρ₁ ρ₂ Γ M (fun g => if g == name then some sig else none))
    (htail : CalleeBoundaryReloc c ρ₁ ρ₂ Γ M (SigTable.lookup rest)) :
    CalleeBoundaryReloc c ρ₁ ρ₂ Γ M (SigTable.lookup ((name, sig) :: rest)) := by
  have heq : SigTable.lookup ((name, sig) :: rest) =
      (fun g => (if g == name then some sig else none).or (SigTable.lookup rest g)) := by
    funext g
    dsimp only [SigTable.lookup]
    by_cases h : name = g
    · subst h; simp
    · have h1 : (name == g) = false := beq_false_of_ne h
      have h2 : (g == name) = false := beq_false_of_ne (Ne.symm h)
      rw [h1, h2]
      rcases rest with _ | ⟨⟨nm, sig'⟩, _⟩
      · rfl
      · by_cases h' : nm = g
        · subst h'; simp [List.lookup]
        · have h3 : (nm == g) = false := beq_false_of_ne h'
          have h4 : (g == nm) = false := beq_false_of_ne (Ne.symm h')
          simp [List.lookup, h3, h4]
  rw [heq]
  exact hhead.union htail

public theorem cal_tbl_solveBytes {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64)
    (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (SigTable.lookup tblSolveBytes) := by
  have hM := kissatDetModuleOk ρ₁
  have hvp : ValidPair kissatRelocCfg ρ₁ ρ₂ := ⟨hV₁, hV₂, hsz⟩
  have hnil : CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (SigTable.lookup ([] : SigTable)) :=
    CalleeBoundaryReloc.empty
  have htbl_isi : CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (SigTable.lookup tblInitStateImpl) :=
    cal_cons (cal_parse_header hV₁ hV₂ hsz hfit)
      (cal_cons (cal_fixed_bytes hV₁ hV₂ hsz hfit)
        (cal_cons (cal_calc_max_vars hV₁ hV₂ hsz hfit)
          (cal_cons (cal_calc_extend_cap hV₁ hV₂ hsz hfit)
            (cal_cons (cal_calc_scratch_cap hV₁ hV₂ hsz hfit)
              (cal_cons (cal_init_arenas hvp hcarve₁ hcarve₂)
                (cal_cons (cal_init_header hV₁ hV₂ hsz hfit)
                  (cal_cons (cal_zt1 hV₁ hV₂ hsz hfit)
                    (cal_cons (cal_zt2 hV₁ hV₂ hsz hfit) hnil))))))))
  have c_isi :=
    Fn.relocCheckEntry_cal hM rfl hvp htbl_isi fnInitStateImpl_mem bnd_init_state_impl_chk
  have htbl_is : CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (SigTable.lookup tblInitState) := cal_cons c_isi htbl_isi
  have c_is := Fn.relocCheckEntry_cal hM rfl hvp htbl_is fnInitState_mem bnd_init_state_chk
  have htbl_iw : CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (SigTable.lookup tblInitWorkspace) :=
    cal_cons c_is (cal_cons (cal_tiers_init hV₁ hV₂ hsz hfit) htbl_is)
  have c_iw := Fn.relocCheckEntry_cal hM rfl hvp htbl_iw fnInitWorkspace_mem bnd_init_workspace_chk
  have htbl_sbs : CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (SigTable.lookup tblSolveBytesSeeded) :=
    cal_cons c_iw
      (cal_cons (cal_parse_dimacs_body hV₁ hV₂ hsz hfit)
        (cal_cons (cal_preprocess hV₁ hV₂ hsz hfit)
          (cal_cons (cal_search hV₁ hV₂ hsz hfit)
            (cal_cons (cal_extend hV₁ hV₂ hsz hfit)
              (cal_cons (cal_check_model hV₁ hV₂ hsz hfit) htbl_iw)))))
  have c_sbs :=
    Fn.relocCheckEntry_cal hM rfl hvp htbl_sbs fnSolveBytesSeeded_mem bnd_solve_bytes_seeded_chk
  exact cal_cons c_sbs htbl_sbs

end LeanQbe.T.Examples.Kissat.DetReloc
