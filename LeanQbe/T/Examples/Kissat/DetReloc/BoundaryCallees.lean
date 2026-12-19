/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.SolverSpec
public import LeanQbe.T.Examples.Kissat.DetReloc.InitCarve
public import LeanQbe.T.Examples.Kissat.DetReloc.PlacementHelpers
public import LeanQbe.T.Examples.Kissat.DetReloc.DetEnv
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Examples.Kissat.DetReloc.PlacementBridge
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

open Std.Internal.Sat Std.ExtHashMap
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

private theorem bnd_init_state_impl_chk :
    fnInitStateImpl.relocCheckEntry kissatRelocCfg tblInitStateImpl.lookup .empty
      (mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]) = true := by
  t_kernel_rfl

private theorem bnd_init_state_chk :
    fnInitState.relocCheckEntry kissatRelocCfg tblInitState.lookup .empty
      (mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]) = true := by
  t_kernel_rfl

private theorem bnd_init_workspace_chk :
    fnInitWorkspace.relocCheckEntry kissatRelocCfg tblInitWorkspace.lookup .empty
      (mkSig [kInPtr, kInPtr, kWork, .scal (.baseCap 1 0), kScal] [.optHdr 1 2304]) = true := by
  t_kernel_rfl

private theorem bnd_solve_bytes_seeded_chk :
    fnSolveBytesSeeded.relocCheckEntry kissatRelocCfg tblSolveBytesSeeded.lookup .empty
      (mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal, kScal]
        [kScal]) = true := by
  t_kernel_rfl

public theorem bnd_solve_bytes_chk :
    fnSolveBytes.relocCheckEntry kissatRelocCfg tblSolveBytes.lookup .empty
      (mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal] [kScal]) =
      true := by
  t_kernel_rfl

/-! ## 2. Environment Extraction, Arithmetic & `MemRelLift` Helpers -/

private theorem fullEnv_has_parse_dimacs_body :
    fullEnv.Has "kissat_parse_dimacs_body" parseDimacsBodySpec :=
  Env.Sat.has fullEnv_sat_parse (List.mem_of_getElem? (i := 4) rfl) (fun _ _ _ _ _ h => h)

private theorem fullEnv_has_preprocess :
    fullEnv.Has "kissat_preprocess" preprocessSpec :=
  Env.Sat.has fullEnv_sat.right (List.mem_of_getElem? (i := 0) rfl) (fun _ _ _ _ _ h => h)

private theorem fullEnv_has_search :
    fullEnv.Has "kissat_search" searchSpec :=
  Env.Sat.has fullEnv_sat.right (List.mem_of_getElem? (i := 2) rfl) (fun _ _ _ _ _ h => h)

private theorem fullEnv_has_extend :
    fullEnv.Has "kissat_extend" extendSpec :=
  Env.Sat.has fullEnv_sat_extend (List.mem_of_getElem? (i := 4) rfl) (fun _ _ _ _ _ h => h)

private theorem fullEnv_has_check_model :
    fullEnv.Has "kissat_check_model" kissatCheckModelSpec :=
  Env.Sat.has fullEnv_sat_dimacs (List.mem_of_getElem? (i := 7) rfl) (fun _ _ _ _ _ h => h)

private theorem fullSpecs_mem_preProp {e : SpecEntry}
    (he : e ∈ Proofs.FullLeaf.prePropLeafSpecs) : e ∈ Proofs.Full.fullSpecs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))

private theorem fullSpecs_mem_dimacs {e : SpecEntry} (he : e ∈ Spec.Dimacs.specs) :
    e ∈ Proofs.Full.fullSpecs :=
  fullSpecs_mem_preProp (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ he))))))))))

private theorem fullSpecs_mem_internal {e : SpecEntry} (he : e ∈ Spec.Internal.fullSpecs) :
    e ∈ Proofs.Full.fullSpecs :=
  fullSpecs_mem_preProp (List.mem_append_right _ he)

private theorem fullSpecs_mem_tiers {e : SpecEntry} (he : e ∈ Spec.Tiers.specs) :
    e ∈ Proofs.Full.fullSpecs :=
  fullSpecs_mem_preProp
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))

private theorem extract_fullSpec {ρ₁ : Placement} {nm : Sym} {as rs : List Ty}
    {s : Spec as rs} {xs m Q X} (hout : nm ∉ overridden12Names)
    (hmem : ⟨nm, as, rs, s, true⟩ ∈ Proofs.Full.fullSpecs)
    (hxf : Spec.XFree s) (hΓ : detEnv ρ₁ nm as rs xs m Q X) : s xs m Q X :=
  ofTable_extract hmem Proofs.Full.fullSpecs_nodup rfl hxf
    ((detEnv_eq_fullEnv_of_not_mem hout).mp hΓ)

private theorem extract_detSpec {ρ₁ : Placement} {nm : Sym} {as rs : List Ty}
    {s : Spec as rs} {xs m Q X} (hin : nm ∈ overridden12Names)
    (hmem : ⟨nm, as, rs, s, true⟩ ∈ detNewSpecs ρ₁)
    (hxf : Spec.XFree s) (hΓ : detEnv ρ₁ nm as rs xs m Q X) : s xs m Q X :=
  ofTable_extract hmem (detNewSpecs_nodup ρ₁) rfl hxf
    ((Env.override_pos (f := nm) hin).mp hΓ)

private theorem ex_map2 {α₁ α₂ : Type} {p q : α₁ → α₂ → Prop}
    (f : ∀ x₁ x₂, p x₁ x₂ → q x₁ x₂) (h : ∃ x₁ x₂, p x₁ x₂) : ∃ x₁ x₂, q x₁ x₂ := by
  rcases h with ⟨x₁, x₂, hp⟩; exact ⟨x₁, x₂, f x₁ x₂ hp⟩

private theorem ex_map3 {α₁ α₂ α₃ : Type} {p q : α₁ → α₂ → α₃ → Prop}
    (f : ∀ x₁ x₂ x₃, p x₁ x₂ x₃ → q x₁ x₂ x₃) (h : ∃ x₁ x₂ x₃, p x₁ x₂ x₃) :
    ∃ x₁ x₂ x₃, q x₁ x₂ x₃ := by
  rcases h with ⟨x₁, x₂, x₃, hp⟩; exact ⟨x₁, x₂, x₃, f x₁ x₂ x₃ hp⟩

private theorem ex_map5 {α₁ α₂ α₃ α₄ α₅ : Type} {p q : α₁ → α₂ → α₃ → α₄ → α₅ → Prop}
    (f : ∀ x₁ x₂ x₃ x₄ x₅, p x₁ x₂ x₃ x₄ x₅ → q x₁ x₂ x₃ x₄ x₅)
    (h : ∃ x₁ x₂ x₃ x₄ x₅, p x₁ x₂ x₃ x₄ x₅) : ∃ x₁ x₂ x₃ x₄ x₅, q x₁ x₂ x₃ x₄ x₅ := by
  rcases h with ⟨x₁, x₂, x₃, x₄, x₅, hp⟩; exact ⟨x₁, x₂, x₃, x₄, x₅, f x₁ x₂ x₃ x₄ x₅ hp⟩

private theorem and5_ex {α : Type} {A₁ A₂ A₃ A₄ A₅ B : Prop} {C : α → Prop}
    (h : A₁ ∧ A₂ ∧ A₃ ∧ A₄ ∧ A₅ ∧ B)
    (f : A₁ → A₂ → A₃ → A₄ → A₅ → B → ∃ x, C x) :
    ∃ x, A₁ ∧ A₂ ∧ A₃ ∧ A₄ ∧ A₅ ∧ C x := by
  obtain ⟨x, hx⟩ := f h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  exact ⟨x, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hx⟩

private theorem and3_ex {α : Type} {A₁ A₂ A₃ B : Prop} {C : α → Prop}
    (h : A₁ ∧ A₂ ∧ A₃ ∧ B) (f : A₁ → A₂ → A₃ → B → ∃ x, C x) :
    ∃ x, A₁ ∧ A₂ ∧ A₃ ∧ C x := by
  obtain ⟨x, hx⟩ := f h.1 h.2.1 h.2.2.1 h.2.2.2
  exact ⟨x, h.1, h.2.1, h.2.2.1, hx⟩

private theorem and1_ex {α : Type} {A B : Prop} {C : α → Prop}
    (h : A ∧ B) (f : A → B → ∃ x, C x) : ∃ x, A ∧ C x := by
  obtain ⟨x, hx⟩ := f h.1 h.2
  exact ⟨x, h.1, hx⟩

private theorem bv64_add_ofNat_toNat {b : BitVec 64} {n : Nat}
    (h : b.toNat + n < 2 ^ 64) : (b + BitVec.ofNat 64 n).toNat = b.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n b.toNat) h),
    Nat.mod_eq_of_lt h]

private theorem region_off_of_bounds {base p : BitVec 64} {sz len : Nat}
    (hlo : base.toNat ≤ p.toNat) (hhi : p.toNat + len ≤ base.toNat + sz) :
    ∃ off : Nat, off + len ≤ sz ∧ p = base + BitVec.ofNat 64 off := by
  refine ⟨p.toNat - base.toNat, ?_, ?_⟩
  · have h1 : base.toNat + ((p.toNat - base.toNat) + len) ≤ base.toNat + sz := by
      rw [← Nat.add_assoc, Nat.add_sub_of_le hlo]; exact hhi
    exact Nat.le_of_add_le_add_left h1
  · apply BitVec.eq_of_toNat_eq
    have hsum : base.toNat + (p.toNat - base.toNat) = p.toNat := Nat.add_sub_of_le hlo
    have hlt : base.toNat + (p.toNat - base.toNat) < 2 ^ 64 := by rw [hsum]; exact p.isLt
    rw [bv64_add_ofNat_toNat hlt, hsum]

private theorem base_add_delta_comm (ρ₁ ρ₂ : Placement) (r : RegionId) (off : Nat) :
    (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r = ρ₂.base r + BitVec.ofNat 64 off := by
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), ← BitVec.add_assoc,
    Placement.base_add_delta]

private theorem kHdr_eq {ρ₁ ρ₂ : Placement} {x₁ x₂ : BitVec 64}
    (h : ValRel kissatRelocCfg ρ₁ ρ₂ kHdr i64 x₁ x₂) :
    x₁ = ρ₁.base 1 + 2304#64 ∧ x₂ = ρ₂.base 1 + 2304#64 := by
  dsimp only [kHdr, ValRel] at h
  rcases h with ⟨_, o, hlo, hhi, _, _, rfl, rfl⟩
  have ho : o = 2304 := Nat.le_antisymm hhi hlo
  subst ho; exact ⟨rfl, rfl⟩

private theorem kInPtr_rel {ρ₁ ρ₂ : Placement} (hV₁ : ValidPlacement kissatRelocCfg ρ₁)
    (hV₂ : ValidPlacement kissatRelocCfg ρ₂) (hsz0 : ρ₁.size 0 = ρ₂.size 0)
    {c₁ e₁ c₂ e₂ : BitVec 64} {len : Nat}
    (hc : ValRel kissatRelocCfg ρ₁ ρ₂ kInPtr i64 c₁ c₂)
    (he : ValRel kissatRelocCfg ρ₁ ρ₂ kInPtr i64 e₁ e₂)
    (he_eq : e₁ = c₁ + BitVec.ofNat 64 len) (hfit₁ : c₁.toNat + len < 2 ^ 64) :
    InRIn ρ₁ c₁ len ∧ c₂ = c₁ + ρ₁.delta ρ₂ 0 ∧
      e₂ = c₂ + BitVec.ofNat 64 len ∧ c₂.toNat + len < 2 ^ 64 := by
  rcases hc with ⟨_, _, o1, _, ho1, hc1, hc2⟩
  rcases he with ⟨_, _, o2, _, ho2, he1, he2⟩
  have hf₁ := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV₁.fits 0 (by decide))
  have hf₂ := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV₂.fits 0 (by decide))
  have hb0₁ : (ρ₁.base 0 + BitVec.ofNat 64 o1).toNat = (ρ₁.base 0).toNat + o1 :=
    bv64_add_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left ho1 _) hf₁)
  have hb0₂ : (ρ₁.base 0 + BitVec.ofNat 64 o2).toNat = (ρ₁.base 0).toNat + o2 :=
    bv64_add_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left ho2 _) hf₁)
  have he_nat : (ρ₁.base 0 + BitVec.ofNat 64 o2).toNat =
      (ρ₁.base 0 + BitVec.ofNat 64 o1 + BitVec.ofNat 64 len).toNat := by
    rw [← he1, ← hc1, he_eq]
  rw [hb0₂, bv64_add_ofNat_toNat (hc1 ▸ hfit₁), hb0₁, Nat.add_assoc] at he_nat
  have ho2_eq : o2 = o1 + len := Nat.add_left_cancel he_nat
  have hle : o1 + len ≤ ρ₁.size 0 := ho2_eq ▸ ho2
  have h2_nat : (ρ₂.base 0 + BitVec.ofNat 64 o1).toNat = (ρ₂.base 0).toNat + o1 :=
    bv64_add_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left (hsz0 ▸ ho1) _) hf₂)
  refine ⟨⟨hc1.symm ▸ hb0₁ ▸ Nat.le_add_right _ _, ?_⟩, ?_, ?_, ?_⟩
  · rw [hc1, hb0₁, Nat.add_assoc]; exact Nat.add_le_add_left hle _
  · rw [hc1, hc2]; exact (base_add_delta_comm ρ₁ ρ₂ 0 o1).symm
  · rw [he2, hc2, ho2_eq, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc]
  · rw [hc2, h2_nat, Nat.add_assoc]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (hsz0 ▸ hle) _) hf₂

private theorem memRel_bytes_rdata_strip {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂)
    {p₁ : BitVec 64} {bs : List UInt8} (hin : InRData ρ₁ p₁ bs.length)
    {Q_rem : Mem 64 → Prop} (h1 : (bytes p₁ bs ⋆ Q_rem) m₁) :
    ∃ (rf₁ rf₂ : Mem 64),
      Q_rem rf₁ ∧
      (bytes (p₁ + ρ₁.delta ρ₂ 2) bs ⋆ Eq rf₂) m₂ ∧
      MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  obtain ⟨off, hoff, rfl⟩ := region_off_of_bounds hin.1 hin.2
  rw [base_add_delta_comm ρ₁ ρ₂ 2 off]
  exact memRel_bytesAt_strip hvp hm (by decide) hoff (fun _ _ => rfl) (fun h => by cases h) h1

private theorem sep_eq_subst_b {P Q : Mem 64 → Prop} {r m : Mem 64}
    (h1 : (P ⋆ Eq r) m) (h2 : Q r) : (P ⋆ Q) m :=
  sep_mono_r (fun _ hx => Eq.subst hx h2) h1

private def MemRelLift (ρ₁ ρ₂ : Placement) (P₁ P₂ : Mem 64 → Prop) : Prop :=
  ∀ m₁ m₂ Q_rem, MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂ → (P₁ ⋆ Q_rem) m₁ →
    ∃ rf₁ rf₂, Q_rem rf₁ ∧ (P₂ ⋆ Eq rf₂) m₂ ∧ MemRel kissatRelocCfg ρ₁ ρ₂ rf₁ rf₂

private theorem lift_sep {ρ₁ ρ₂ : Placement} {P₁ P₂ A₁ A₂ : Mem 64 → Prop}
    (hP : MemRelLift ρ₁ ρ₂ P₁ P₂) (hA : MemRelLift ρ₁ ρ₂ A₁ A₂) :
    MemRelLift ρ₁ ρ₂ (P₁ ⋆ A₁) (P₂ ⋆ A₂) := fun m₁ m₂ Q_rem hm h1 => by
  obtain ⟨r1, s1, hr1, hm2_1, hrel1⟩ :=
    hP m₁ m₂ (A₁ ⋆ Q_rem) hm ((congrFun (sep_assoc P₁ A₁ Q_rem) m₁).mp h1)
  obtain ⟨r2, s2, hr2, hm2_2, hrel2⟩ := hA r1 s1 Q_rem hrel1 hr1
  exact ⟨r2, s2, hr2,
    (congrFun (sep_assoc P₂ A₂ (Eq s2)) m₂).mpr (sep_eq_subst_b hm2_1 hm2_2), hrel2⟩

private theorem lift_fullHdr {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    (h : FullHdr) :
    MemRelLift ρ₁ ρ₂ (Eq (h.At (ρ₁.base 1 + 2304#64)))
      (Eq ((relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)).At (ρ₂.base 1 + 2304#64))) :=
  fun _ _ _ hm h1 => (memRel_fullHdr_strip hvp hm h1).2

private theorem lift_dimacs {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    (dm : KissatDimacs) :
    MemRelLift ρ₁ ρ₂ (Eq (dm.At (ρ₁.base 1 + 2304#64)))
      (Eq ({ dm with cur := dm.cur + ρ₁.delta ρ₂ 0 }.At (ρ₂.base 1 + 2304#64))) :=
  fun _ _ _ hm h1 => (memRel_dimacs_strip hvp hm h1).2

private theorem lift_bytes_in {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {p₁ : BitVec 64} {bs : List UInt8} (hin : InRIn ρ₁ p₁ bs.length) :
    MemRelLift ρ₁ ρ₂ (bytes p₁ bs) (bytes (p₁ + ρ₁.delta ρ₂ 0) bs) :=
  fun _ _ _ hm h1 => memRel_bytes_in_strip hvp hm hin.1 hin.2 h1

private theorem lift_bytes_rdata {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {p₁ : BitVec 64} {bs : List UInt8} (hin : InRData ρ₁ p₁ bs.length) :
    MemRelLift ρ₁ ρ₂ (bytes p₁ bs) (bytes (p₁ + ρ₁.delta ρ₂ 2) bs) :=
  fun _ _ _ hm h1 => memRel_bytes_rdata_strip hvp hm hin h1

private theorem lift_arr_one {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {h : FullHdr} (a : ArrayFieldTag) (ha : DataArrInRData ρ₁ h a)
    {xs : List (Val a.elemTy)} (hlen : xs.length = expectedArrLen h a) :
    MemRelLift ρ₁ ρ₂ (array (t := a.elemTy) (a.ptr h) xs)
      (array (t := a.elemTy)
        (a.ptr (relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2))) xs) := fun _ _ _ hm h1 => by
  have hin : InRData ρ₁ (a.ptr h) (a.elemTy.bytes * xs.length) := by
    rw [hlen, Nat.mul_comm]; exact ha
  obtain ⟨rf1, rf2, hrem, hm2, hmrel⟩ := memRel_array_inRData_strip hvp hm hin h1
  rw [← ArrayFieldTag.ptr_relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2) a] at hm2
  exact ⟨rf1, rf2, hrem, hm2, hmrel⟩

private theorem lift_arr {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {P₁ P₂ : Mem 64 → Prop} {h : FullHdr} (a : ArrayFieldTag) (ha : DataArrInRData ρ₁ h a)
    {xs : List (Val a.elemTy)} (hlen : xs.length = expectedArrLen h a)
    (hP : MemRelLift ρ₁ ρ₂ P₁ P₂) :
    MemRelLift ρ₁ ρ₂ (P₁ ⋆ array (t := a.elemTy) (a.ptr h) xs)
      (P₂ ⋆ array (t := a.elemTy)
        (a.ptr (relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2))) xs) :=
  lift_sep hP (lift_arr_one hvp a ha hlen)

private theorem lift_arr64 {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    {P₁ P₂ : Mem 64 → Prop} {h : FullHdr} (a : ArrayFieldTag) (ha : DataArrInRData ρ₁ h a)
    (ht : a.elemTy = i64) {xs : List (BitVec 64)} (hlen : xs.length = expectedArrLen h a)
    (hP : MemRelLift ρ₁ ρ₂ P₁ P₂) :
    MemRelLift ρ₁ ρ₂ (P₁ ⋆ array64 (a.ptr h) xs)
      (P₂ ⋆ array64 (a.ptr (relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2))) xs) :=
  lift_sep hP fun _ _ _ hm h1 => by
    have hin : InRData ρ₁ (a.ptr h) (i64.bytes * xs.length) := by
      rw [hlen, ← ht, Nat.mul_comm]; exact ha
    rw [array64_eq_array] at h1 ⊢
    obtain ⟨rf1, rf2, hrem, hm2, hmrel⟩ := memRel_array_inRData_strip hvp hm hin h1
    rw [← ArrayFieldTag.ptr_relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2) a] at hm2
    exact ⟨rf1, rf2, hrem, hm2, hmrel⟩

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

private theorem cal_hdr1 {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁)
    {fn : Fn} (hfn : fn ∈ kissatModule.fns) {rs : List Ty}
    (has : fn.as = [i64]) (hrs : fn.rs = rs)
    {n : Nat} (hsig : kissatPhaseTbl.lookup fn.name = some (hdrScalSig 1 n))
    (htr_ret : (hdrScalSig 1 n).retKinds.all RKind.isTransitive = true)
    {s₂ : Spec [i64] rs} (hhas : fullEnv.Has fn.name s₂)
    (hrel : ∀ ρ m₁ m₂ Q₁, ValidPair kissatRelocCfg ρ₁ ρ →
      MemRel kissatRelocCfg ρ₁ ρ m₁ m₂ →
      detEnv ρ₁ fn.name [i64] rs (ρ₁.base 1 + 2304#64, ()) m₁ Q₁ (fun _ _ _ _ => False) →
      s₂ (ρ.base 1 + 2304#64, ()) m₂ (fun _ _ => True) (fun _ _ _ _ => False)) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == fn.name then some (hdrScalSig 1 n) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit hfn hsig rfl htr_ret
    fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  cases fn with
  | mk nm as' rs' body =>
    dsimp only at has hrs hhas hΓ hargs ⊢
    subst has; subst hrs
    rcases xs₁ with ⟨hp₁, ⟨⟩⟩; rcases xs with ⟨hp, ⟨⟩⟩
    have hhp := hargs.1; clear hargs
    obtain ⟨rfl, rfl⟩ := kHdr_eq hhp
    exact ⟨fun _ _ => True, hhas _ _ _ _ (hrel ρ m₁ m Q₁ ⟨hV₁, hV, hsz'⟩ hm hΓ)⟩

private theorem cal_hdr1_det {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit kissatRelocCfg ρ₁)
    {fn : Fn} (hfn : fn ∈ kissatModule.fns) {rs : List Ty}
    (has : fn.as = [i64]) (hrs : fn.rs = rs)
    {n : Nat} (hsig : kissatPhaseTbl.lookup fn.name = some (hdrScalSig 1 n))
    (htr_ret : (hdrScalSig 1 n).retKinds.all RKind.isTransitive = true)
    {s₁ s₂ : Spec [i64] rs} (hin : fn.name ∈ overridden12Names)
    (hmem : ⟨fn.name, [i64], rs, s₁, true⟩ ∈ detNewSpecs ρ₁)
    (hxf : Spec.XFree s₁) (hhas : fullEnv.Has fn.name s₂)
    (hrel : ∀ ρ m₁ m₂ Q₁, ValidPair kissatRelocCfg ρ₁ ρ →
      MemRel kissatRelocCfg ρ₁ ρ m₁ m₂ →
      s₁ (ρ₁.base 1 + 2304#64, ()) m₁ Q₁ (fun _ _ _ _ => False) →
      s₂ (ρ.base 1 + 2304#64, ()) m₂ (fun _ _ => True) (fun _ _ _ _ => False)) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == fn.name then some (hdrScalSig 1 n) else none) :=
  cal_hdr1 hV₁ hV₂ hsz hfit hfn has hrs hsig htr_ret hhas
    fun ρ m₁ m₂ Q₁ hvp hm hΓ => hrel ρ m₁ m₂ Q₁ hvp hm (extract_detSpec hin hmem hxf hΓ)

private theorem mem_appL {f : Fn} {a b : List Fn} (h : f ∈ a) : f ∈ a ++ b :=
  List.mem_append_left b h

private theorem mem_appL5 {f : Fn} {a b c d e g : List Fn} (h : f ∈ a) :
    f ∈ a ++ b ++ c ++ d ++ e ++ g :=
  mem_appL (mem_appL (mem_appL (mem_appL (mem_appL h))))

private theorem fnMem_from_extend {f : Fn}
    (h : f ∈ Float64.fns ++ Dimacs.fns ++ Limits.fns ++ Arena.fns ++ Watch.fns ++ Heap.fns ++
      Backtrack.fns ++ Clause.fns ++ Tiers.fns ++ Bump.fns ++ Internal.fns ++ PropSearch.fns ++
      Parse.fns ++ Collect.fns ++ Compact.fns ++ Reduce.fns ++ Deduce.fns ++ Minimize.fns ++
      Learn.fns ++ Analyze.fns ++ Decide.fns ++ Restart.fns ++ Extend.fns) :
    f ∈ kissatModule.fns :=
  kissatModule_fns.symm ▸
    mem_appL5 (mem_appL5 (mem_appL5 (mem_appL (mem_appL (mem_appL h)))))

private theorem fnMem_from_parse {f : Fn}
    (h : f ∈ Float64.fns ++ Dimacs.fns ++ Limits.fns ++ Arena.fns ++ Watch.fns ++ Heap.fns ++
      Backtrack.fns ++ Clause.fns ++ Tiers.fns ++ Bump.fns ++ Internal.fns ++ PropSearch.fns ++
      Parse.fns) :
    f ∈ kissatModule.fns :=
  fnMem_from_extend (mem_appL5 (mem_appL5 h))

private theorem fnMem_from_internal {f : Fn}
    (h : f ∈ Float64.fns ++ Dimacs.fns ++ Limits.fns ++ Arena.fns ++ Watch.fns ++ Heap.fns ++
      Backtrack.fns ++ Clause.fns ++ Tiers.fns ++ Bump.fns ++ Internal.fns) :
    f ∈ kissatModule.fns :=
  fnMem_from_parse (mem_appL (mem_appL h))

private theorem fnMem_dimacs (i : Nat) (hi : i < Src.Dimacs.fns.length) :
    Src.Dimacs.fns[i] ∈ kissatModule.fns :=
  fnMem_from_internal
    (mem_appL5 (mem_appL (mem_appL (mem_appL (mem_appL (List.mem_append_right _
      (List.getElem_mem hi)))))))

private theorem fnMem_internal (i : Nat) (hi : i < Src.Internal.fns.length) :
    Src.Internal.fns[i] ∈ kissatModule.fns :=
  fnMem_from_internal (List.mem_append_right _ (List.getElem_mem hi))

private theorem fnMem_parse4 : Src.Parse.fns[4] ∈ kissatModule.fns :=
  fnMem_from_parse (List.mem_append_right _ (List.getElem_mem (by decide)))

private theorem fnMem_extend4 : Src.Extend.fns[4] ∈ kissatModule.fns :=
  fnMem_from_extend (List.mem_append_right _ (List.getElem_mem (by decide)))

private theorem fnMem_search (i : Nat) (hi : i < Src.Search.fns.length) :
    Src.Search.fns[i] ∈ kissatModule.fns :=
  kissatModule_fns.symm ▸ List.mem_append_right _ (List.getElem_mem hi)

private theorem reloc_m6Swp_body {ρ₁ ρ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ)
    {m₁ m : Mem 64} (hm : MemRel kissatRelocCfg ρ₁ ρ m₁ m) {as : List ArrayFieldTag}
    {F0 : CNF Nat} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop}
    (hAll : AllDataArrsInRData ρ₁ h) (hSwp : SwpSchedInRData ρ₁ h)
    (hm6 : M6Geom (ρ₁.base 1 + 2304#64) ext) (hb : SearchHdrBounds h)
    (hl : ArrLensOk h as vs) (hsp : SearchSparseInv F0 h vs)
    (hm1 : ((Eq (h.At (ρ₁.base 1 + 2304#64)) ⋆
      array64 ((ρ₁.base 1 + 2304#64) - 2304#64) ext ⋆
      ArrSet h as vs ⋆ swpSchedRegion h) ⋆ R) m₁) :
    let h' := relocateFullHdr h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2)
    ∃ rf2, M6Geom (ρ.base 1 + 2304#64) ext ∧ SearchHdrBounds h' ∧ ArrLensOk h' as vs ∧
      SearchSparseInv F0 h' vs ∧
      ((Eq (h'.At (ρ.base 1 + 2304#64)) ⋆ array64 ((ρ.base 1 + 2304#64) - 2304#64) ext ⋆
        ArrSet h' as vs ⋆ swpSchedRegion h') ⋆ Eq rf2) m := by
  obtain ⟨_, rf2, _, hm2, _⟩ :=
    memRel_m6SwpMem_strip hvp hm hm6.2 hl (fun a _ => hAll a) hSwp hm1
  exact ⟨rf2, m6Geom_relocate hvp.valid₂ rfl hm6.2,
    searchHdrBounds_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hb,
    arrLensOk_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hl,
    searchSparseInv_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hsp, hm2⟩

section CalleeInst

variable {ρ₁ ρ₂ : Placement}
  (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
  (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
  (hfit : RelocMidFit kissatRelocCfg ρ₁)

include hV₁ hV₂ hsz hfit

private theorem cal_parse_header :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_parse_header" then
        some (mkSig [kInPtr, kInPtr, kHdr] [kScal]) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_dimacs 5 (by decide)) (by t_kernel_rfl)
    (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  rcases xs₁ with ⟨c₁, e₁, d₁, ⟨⟩⟩; rcases xs with ⟨c, e, d, ⟨⟩⟩
  have hc := hargs.1; have he := hargs.2.1; have hd := hargs.2.2.1; clear hargs
  obtain ⟨rfl, rfl⟩ := kHdr_eq hd
  refine ⟨fun _ _ => True, fullEnv_has_parse_header _ _ _ _ ?_⟩
  have hspec := extract_fullSpec (s := kissatParseHeaderSpec) (by decide)
    (fullSpecs_mem_dimacs (List.mem_of_getElem? (i := 5) rfl)) (fun _ _ _ _ _ h => h) hΓ
  rcases hspec with ⟨dm, cbs, R, hr⟩
  obtain ⟨hin, hc_sh, he_sh, hc_fit2⟩ :=
    kInPtr_rel hV₁ hV (hsz' 0 (by decide)) hc he hr.1 hr.2.1
  have hvp : ValidPair kissatRelocCfg ρ₁ ρ := ⟨hV₁, hV, hsz'⟩
  obtain ⟨_, rf2b, _, hm2, _⟩ :=
    lift_sep (lift_bytes_in hvp hin) (lift_dimacs hvp dm) m₁ m R hm hr.2.2.1
  rw [← hc_sh] at hm2
  refine ⟨{ dm with cur := dm.cur + ρ₁.delta ρ 0 }, cbs, Eq rf2b, he_sh, hc_fit2, hm2, ?_⟩
  cases parseHeader cbs with
  | none => intro _ _ _; trivial
  | some _ => intro _ _ _ _ _ _ _; trivial

private theorem cal_fixed_bytes :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_fixed_bytes" then some (pureScalSig 1 1) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_internal 2 (by decide))
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m _ _ hargs _ => ?_
  rcases xs₁ with ⟨mv, ⟨⟩⟩; rcases xs with ⟨mv2, ⟨⟩⟩
  have h1 := hargs.1.1; clear hargs; subst h1
  have hspec := extract_fullSpec (s := kissatFixedBytesSpec) (by decide)
    (fullSpecs_mem_internal (List.mem_of_getElem? (i := 2) rfl)) (fun _ _ _ _ _ h => h) hΓ
  exact ⟨fun _ _ => True, fullEnv_has_fixed_bytes _ _ _ _ ⟨hspec.1, trivial⟩⟩

private theorem cal_calc_max_vars :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_calc_max_vars" then some (pureScalSig 4 1) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_internal 5 (by decide))
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m _ _ hargs _ => ?_
  rcases xs₁ with ⟨a1, a2, a3, a4, ⟨⟩⟩; rcases xs with ⟨b1, b2, b3, b4, ⟨⟩⟩
  have h1 := hargs.1.1; have h2 := hargs.2.1.1
  have h3 := hargs.2.2.1.1; have h4 := hargs.2.2.2.1.1; clear hargs
  subst h1; subst h2; subst h3; subst h4
  have hspec := extract_fullSpec (s := kissatCalcMaxVarsSpec) (by decide)
    (fullSpecs_mem_internal (List.mem_of_getElem? (i := 5) rfl)) (fun _ _ _ _ _ h => h) hΓ
  exact ⟨fun _ _ => True, fullEnv_has_calc_max_vars _ _ _ _
    ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, fun _ _ _ _ => trivial⟩⟩

private theorem cal_calc_extend_cap :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_calc_extend_cap" then some (pureScalSig 1 1) else none) :=
  boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_internal 6 (by decide))
    (by t_kernel_rfl) (by decide) (by decide) fun _ _ _ _ _ xs m _ _ _ _ =>
    ⟨fun _ _ => True, fullEnv_has_calc_extend_cap xs m _ _ fun _ _ _ _ => trivial⟩

private theorem cal_calc_scratch_cap :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_calc_scratch_cap" then some (pureScalSig 1 1) else none) :=
  boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_internal 7 (by decide))
    (by t_kernel_rfl) (by decide) (by decide) fun _ _ _ _ _ xs m _ _ _ _ =>
    ⟨fun _ _ => True, fullEnv_has_calc_scratch_cap xs m _ _ fun _ _ _ _ => trivial⟩

private theorem cal_init_header :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_init_header" then some (hdrScalSig 4 0) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_internal 4 (by decide))
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  rcases xs₁ with ⟨hp₁, mv₁, mx₁, fl₁, ⟨⟩⟩; rcases xs with ⟨hp, mv, mx, fl, ⟨⟩⟩
  have hhp := hargs.1; have h2 := hargs.2.1.1
  have h3 := hargs.2.2.1.1; have h4 := hargs.2.2.2.1.1; clear hargs
  obtain ⟨rfl, rfl⟩ := kHdr_eq hhp
  subst h2; subst h3; subst h4
  refine ⟨fun _ _ => True, fullEnv_has_init_header _ _ _ _ ?_⟩
  rcases extract_fullSpec (s := kissatInitHeaderSpec) (by decide)
    (fullSpecs_mem_internal (List.mem_of_getElem? (i := 4) rfl))
    (fun _ _ _ _ _ h => h) hΓ with ⟨hd, R, hr⟩
  obtain ⟨_, _, rf2, _, hm2, _⟩ := memRel_fullHdr_strip ⟨hV₁, hV, hsz'⟩ hm (hd₁ := hd) hr.1
  exact ⟨_, Eq rf2, hm2, fun _ _ => trivial⟩

private theorem cal_tiers_init :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_tiers_init" then some (hdrScalSig 1 0) else none) :=
  cal_hdr1 hV₁ hV₂ hsz hfit fnMem_tiers0 rfl rfl (by t_kernel_rfl) (by decide)
    fullEnv_has_tiers_init fun _ _ _ _ hvp hm hΓ => by
      rcases extract_fullSpec (s := tiersInitSpec) (by decide)
        (fullSpecs_mem_tiers (List.mem_of_getElem? (i := 0) rfl))
        (fun _ _ _ _ _ h => h) hΓ with ⟨sw, ext, R, hr⟩
      obtain ⟨_, rf2, _, hm2, _⟩ := memRel_wmMem_false_strip hvp hm hr.1 hr.2.1
      exact ⟨sw, ext, Eq rf2, hr.1, hm2, fun _ _ => trivial⟩

private theorem cal_zt1 :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_zero_tables_part1" then some (hdrScalSig 1 0) else none) :=
  cal_hdr1_det hV₁ hV₂ hsz hfit (fnMem_internal 0 (by decide)) rfl rfl (by t_kernel_rfl)
    (by decide) (by decide) (List.mem_of_getElem? (i := 0) rfl)
    (fun _ _ _ _ _ h => h) fullEnv_has_zt1 fun ρ m₁ m _ hvp hm hdet => by
      rcases hdet with ⟨h, hdet⟩
      refine ⟨relocateFullHdr h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2),
        ex_map5 (fun vals wvals lmrk wvec repr =>
          ex_map5 (fun tmk trc wstk mstk gu =>
            fun hll => by
              rcases hll with ⟨ll, R, hAll, h0⟩
              refine ⟨ll, and3_ex h0 fun _ _ _ h1 =>
                and5_ex h1 fun l1 l2 l3 l4 l5 h2 =>
                  and5_ex h2 fun l6 l7 l8 l9 l10 h3 => ?_⟩
              obtain ⟨_, s11, _, hm_out, _⟩ :=
                (lift_fullHdr hvp h
                  |> lift_arr hvp .values (hAll .values) l1
                  |> lift_arr hvp .walk_vals (hAll .walk_vals) l2
                  |> lift_arr hvp .lit_mark (hAll .lit_mark) l3
                  |> lift_arr hvp .watch_vec (hAll .watch_vec) l4
                  |> lift_arr hvp .repr (hAll .repr) l5
                  |> lift_arr hvp .tarjan_mark (hAll .tarjan_mark) l6
                  |> lift_arr hvp .tarjan_reach (hAll .tarjan_reach) l7
                  |> lift_arr hvp .watch_stk (hAll .watch_stk) l8
                  |> lift_arr hvp .min_stk (hAll .min_stk) l9
                  |> lift_arr hvp .glue_used (hAll .glue_used) l10
                  |> lift_arr hvp .last_learned (hAll .last_learned) h3.1) m₁ m R hm h3.2.1
              exact ⟨Eq s11, h3.1, hm_out, fun _ _ => trivial⟩)) hdet⟩

private theorem cal_zt2 :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_zero_tables_part2" then some (hdrScalSig 1 0) else none) :=
  cal_hdr1_det hV₁ hV₂ hsz hfit (fnMem_internal 1 (by decide)) rfl rfl (by t_kernel_rfl)
    (by decide) (by decide) (List.mem_of_getElem? (i := 1) rfl)
    (fun _ _ _ _ _ h => h) fullEnv_has_zt2 fun ρ m₁ m _ hvp hm hdet => by
      rcases hdet with ⟨h, hdet⟩
      refine ⟨relocateFullHdr h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2),
        ex_map5 (fun mrk ph ptgt pbst wbst =>
          ex_map5 (fun fl lvl rsns hpa pos =>
            ex_map5 (fun qp qn qs ftrl fdec =>
              ex_map2 (fun sc sig hR => by
                rcases hR with ⟨R, hAll, h0⟩
                refine and1_ex h0 fun _ h1 =>
                  and5_ex h1 fun l1 l2 l3 l4 l5 h2 =>
                    and5_ex h2 fun l6 l7 l8 l9 l10 h3 =>
                      and5_ex h3 fun l11 l12 l13 l14 l15 h4 => ?_
                obtain ⟨_, s17, _, hm_out, _⟩ :=
                  (lift_fullHdr hvp h
                    |> lift_arr hvp .mark (hAll .mark) l1
                    |> lift_arr hvp .phases (hAll .phases) l2
                    |> lift_arr hvp .phases_target (hAll .phases_target) l3
                    |> lift_arr hvp .phases_best (hAll .phases_best) l4
                    |> lift_arr hvp .walk_best (hAll .walk_best) l5
                    |> lift_arr hvp .flags (hAll .flags) l6
                    |> lift_arr hvp .level (hAll .level) l7
                    |> lift_arr hvp .reason (hAll .reason) l8
                    |> lift_arr hvp .heap (hAll .heap) l9
                    |> lift_arr hvp .pos (hAll .pos) l10
                    |> lift_arr hvp .q_prev (hAll .q_prev) l11
                    |> lift_arr hvp .q_next (hAll .q_next) l12
                    |> lift_arr hvp .q_stamp (hAll .q_stamp) l13
                    |> lift_arr hvp .frame_trail (hAll .frame_trail) l14
                    |> lift_arr hvp .frame_dec (hAll .frame_dec) l15
                    |> lift_arr64 hvp .score (hAll .score) rfl h4.1
                    |> lift_arr64 hvp .sim_sig (hAll .sim_sig) rfl h4.2.1) m₁ m R hm h4.2.2.1
                exact ⟨Eq s17, h4.1, h4.2.1, hm_out, fun _ _ => trivial⟩)))) hdet⟩

private theorem cal_parse_dimacs_body :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_parse_dimacs_body" then some (mkSig [kHdr, kInPtr] [kScal])
        else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit fnMem_parse4
    (sig := mkSig [kHdr, kInPtr] [kScal]) (by t_kernel_rfl)
    (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  rcases xs₁ with ⟨hp₁, ce₁, ⟨⟩⟩; rcases xs with ⟨hp, ce, ⟨⟩⟩
  have hhp := hargs.1; have hce := hargs.2.1; clear hargs
  obtain ⟨rfl, rfl⟩ := kHdr_eq hhp
  refine ⟨fun _ _ => True, fullEnv_has_parse_dimacs_body _ _ _ _ ?_⟩
  rcases extract_detSpec (s := detParseDimacsBodySpec ρ₁) (by decide)
    (List.mem_of_getElem? (i := 2) rfl) (fun _ _ _ _ _ h => h) hΓ
    with ⟨cp₁, cbs, i0, h, ext, vs, R, hr⟩
  have hInCnf := hr.1; have hAll := hr.2.1; have hpre := hr.2.2.1
  have hvp : ValidPair kissatRelocCfg ρ₁ ρ := ⟨hV₁, hV, hsz'⟩
  have hcp_rel : ValRel kissatRelocCfg ρ₁ ρ kInPtr i64 cp₁ (cp₁ + ρ₁.delta ρ 0) := by
    obtain ⟨off, hoff, hcp_eq⟩ := region_off_of_bounds hInCnf.1 hInCnf.2
    refine ⟨Nat.zero_lt_succ _, Nat.zero_le _, off, Nat.zero_le _,
      Nat.le_trans (Nat.le_add_right off cbs.length) hoff, hcp_eq, ?_⟩
    rw [hcp_eq, base_add_delta_comm ρ₁ ρ 0 off]
  obtain ⟨_, _, hce_eq, hc_fit2⟩ :=
    kInPtr_rel hV₁ hV (hsz' 0 (by decide)) hcp_rel hce hpre.cend_eq hpre.cnf_fit
  obtain ⟨_, rf2b, _, hm_full, _⟩ :=
    lift_sep (lift_bytes_in hvp hInCnf)
      (fun _ _ _ hm' h1' => memRel_m6Mem_strip hvp hm' hpre.m6.2 hpre.lens (fun a _ => hAll a) h1')
      m₁ m R hm hr.2.2.2.1
  let δ₀ := ρ₁.delta ρ 0
  let δ₂ := ρ₁.delta ρ 2
  let h' := relocateFullHdr h δ₀ δ₂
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
  exact ⟨cp₁ + δ₀, cbs, i0, h', ext, vs, Eq rf2b, hpre', hm_full, fun _ _ _ _ _ _ _ => trivial⟩

private theorem cal_preprocess :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_preprocess" then some (hdrScalSig 1 1) else none) :=
  cal_hdr1_det hV₁ hV₂ hsz hfit (fnMem_search 0 (by decide)) rfl rfl (by t_kernel_rfl)
    (by decide) (by decide) (List.mem_of_getElem? (i := 3) rfl)
    (fun _ _ _ _ _ h => h) fullEnv_has_preprocess fun ρ m₁ m _ hvp hm hdet => by
      rcases hdet with ⟨F0, h, ext, vs, R, hr⟩
      obtain ⟨rf2, hm6', hb', hl', hsp', hm2⟩ := reloc_m6Swp_body hvp hm hr.1 hr.2.1
        hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1
      exact ⟨F0, _, ext, vs, Eq rf2, hm6', hb', hl', hsp', hr.2.2.2.2.2.2.1, hm2,
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩

private theorem cal_search :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_search" then some (hdrScalSig 1 1) else none) :=
  cal_hdr1_det hV₁ hV₂ hsz hfit (fnMem_search 2 (by decide)) rfl rfl (by t_kernel_rfl)
    (by decide) (by decide) (List.mem_of_getElem? (i := 4) rfl)
    (fun _ _ _ _ _ h => h) fullEnv_has_search fun ρ m₁ m _ hvp hm hdet => by
      rcases hdet with ⟨F0, h, ext, vs, R, hr⟩
      obtain ⟨rf2, hm6', hb', hl', hsp', hm2⟩ := reloc_m6Swp_body hvp hm hr.1 hr.2.1
        hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1
      exact ⟨F0, _, ext, vs, Eq rf2, hm6', hb', hl', hsp', hr.2.2.2.2.2.2.1, hm2,
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩

private theorem cal_extend :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_extend" then some (hdrScalSig 1 0) else none) :=
  cal_hdr1_det hV₁ hV₂ hsz hfit fnMem_extend4 rfl rfl (by t_kernel_rfl)
    (by decide) (by decide) (List.mem_of_getElem? (i := 5) rfl)
    (fun _ _ _ _ _ h => h) fullEnv_has_extend fun ρ m₁ m _ hvp hm hdet => by
      rcases hdet with ⟨h, hdet⟩
      refine ⟨relocateFullHdr h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2),
        ex_map3 (fun vals fl ext hR => by
          rcases hR with ⟨R, hAll, hok, hm1, _⟩
          obtain ⟨_, s3, _, hm_out, _⟩ :=
            (lift_fullHdr hvp h
              |> lift_arr hvp .values (hAll .values) hok.vals_len
              |> lift_arr hvp .flags (hAll .flags) hok.fl_len
              |> lift_arr hvp .extend_stk (hAll .extend_stk) hok.ext_len) m₁ m R hm hm1
          exact ⟨Eq s3, extendStackOk_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hok, hm_out,
            fun _ _ _ _ => trivial⟩) hdet⟩

private theorem cal_check_model :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_check_model" then
        some (mkSig [kInPtr, kInPtr, kHdr, kDataPtr, kScal] [kScal]) else none) := by
  refine boundary_callee_of_phase hV₁ hV₂ hsz hfit (fnMem_dimacs 7 (by decide))
    (sig := mkSig [kInPtr, kInPtr, kHdr, kDataPtr, kScal] [kScal]) (by t_kernel_rfl)
    (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  rcases xs₁ with ⟨c₁, e₁, d₁, v₁, mv₁, ⟨⟩⟩; rcases xs with ⟨c, e, d, v, mv, ⟨⟩⟩
  have hc := hargs.1; have he := hargs.2.1; have hd := hargs.2.2.1
  have hv_sh := hargs.2.2.2.1.2; have hmv := hargs.2.2.2.2.1.1; clear hargs
  obtain ⟨rfl, rfl⟩ := kHdr_eq hd; subst hmv
  refine ⟨fun _ _ => True, fullEnv_has_check_model _ _ _ _ ?_⟩
  rcases extract_detSpec (s := detCheckModelSpec ρ₁) (by decide)
    (List.mem_of_getElem? (i := 6) rfl) (fun _ _ _ _ _ h => h) hΓ
    with ⟨dm, cbs, vbs, R, hr⟩
  have hvp : ValidPair kissatRelocCfg ρ₁ ρ := ⟨hV₁, hV, hsz'⟩
  obtain ⟨hin, hc_sh, he_sh, hc_fit2⟩ :=
    kInPtr_rel hV₁ hV (hsz' 0 (by decide)) hc he hr.2.1 hr.2.2.1
  obtain ⟨_, s2, _, hm_out, _⟩ :=
    lift_sep (lift_sep (lift_bytes_in hvp hin) (lift_dimacs hvp dm))
      (lift_bytes_rdata hvp hr.1) m₁ m R hm hr.2.2.2.2.2.1
  rw [← hc_sh, ← hv_sh] at hm_out
  exact ⟨_, cbs, vbs, Eq s2, he_sh, hc_fit2, hr.2.2.2.1, hr.2.2.2.2.1, hm_out,
    fun _ _ _ _ _ => trivial⟩

end CalleeInst

private theorem cal_init_arenas {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64)
    (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      (fun g => if g == "kissat_init_arenas" then
        some (mkSig [kHdr, kHdr, kScal, kScal] []) else none) := by
  have hSpec : ∀ xs m Q X,
      detEnv ρ₁ "kissat_init_arenas" [i64, i64, i64, i64] [] xs m Q X ↔
        kissatInitArenasSpec xs m Q X := fun xs m Q X =>
    ⟨fun h => extract_fullSpec (s := kissatInitArenasSpec) (by decide)
        (fullSpecs_mem_internal (List.mem_of_getElem? (i := 8) rfl)) (fun _ _ _ _ _ h => h) h,
     fun h => (detEnv_eq_fullEnv_of_not_mem (by decide)).mpr (fullEnv_has_init_arenas xs m Q X h)⟩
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
    by_cases h : g = name
    · subst h; rw [beq_self_eq_true]; rfl
    · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
      rcases rest with _ | ⟨⟨nm, sig'⟩, rest'⟩
      · rfl
      · dsimp only [List.lookup, Option.none_or]
        by_cases h' : nm = g
        · subst h'; rw [beq_self_eq_true]; rfl
        · rw [beq_false_of_ne h', beq_false_of_ne (Ne.symm h')]; rfl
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
