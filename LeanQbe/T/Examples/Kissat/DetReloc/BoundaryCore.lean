/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.BoundaryMem
public import LeanQbe.T.Examples.Kissat.DetReloc.BoundaryCallees
import LeanQbe.T.Examples.Kissat.DetReloc.PlacementBridge
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Kissat End-to-End Boundary Core (`Kissat.DetReloc.BoundaryCore`)

Proves the short-buffer early return (`kissat_solve_bytes_lt3456_eq`), generic flat-step
framing (`interpFlat_frame`), and canonical-placement relocation theorem
(`kissat_solve_bytes_reloc_canon`).

Zero `Kissat.Proof.*` imports (`module`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Det.BoundaryKit
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full

/-! ## 1. Short-Buffer Early Return (`wlen < 3456`) -/

/-- When `wlen < 3456` and `workPtr` is `8`-aligned, `kissat_solve_bytes` returns `0#64`
immediately with completely untouched memory `m`. -/
public theorem kissat_solve_bytes_lt3456_eq
    {cnfPtr workPtr fuel : BitVec 64} {cnfLen wlen : Nat} {m : Mem 64}
    (hal : workPtr.toNat % 8 = 0) (hwlt : wlen < fullM6HdrBytes) :
    detOutcome kissatModule fnSolveBytes
      (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m =
      ((0#64, ()), m) := by
  have hw_bv : (BitVec.ofNat 64 wlen).toNat < fullM6HdrBytes := by
    rw [BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hwlt
  have hlt' : (BitVec.ofNat 64 wlen).ult (((8 - (workPtr &&& 7)) &&& 7) + 3456) = true := by
    rw [bv64_mod8_0 hal]; exact decide_eq_true hw_bv
  let Γ := Env.ofModule kissatModule (runEnv kissatModule)
  let Q : Post [i64] := fun r m' => r = (0#64, ()) ∧ m' = m
  let X : XPost := fun _ _ _ _ => False
  let peelPure : Nat → Expr Val Cont [i64] → Expr Val Cont [i64] :=
    Nat.rec (fun e => e) fun _ ih e =>
      @Expr.casesOn Val Cont [i64] (fun _ => Expr Val Cont [i64]) e
        (fun op k => Option.casesOn (op.code.eval? (vals op.args)) .hlt fun r => ih (k r))
        (fun _ _ => e) (fun _ _ => e) (fun _ _ _ => e) (fun _ _ _ => e)
        (fun _ _ _ _ _ _ => e) (fun _ _ _ _ _ _ => e) (fun _ _ _ _ _ => e) (fun _ _ _ _ _ => e)
        (fun _ _ _ => e) (fun _ _ => e) (fun _ => e) (fun _ _ _ => e) e (fun _ _ => e)
  let peelFalse (n : Nat) (e : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
    @Expr.casesOn Val Cont [i64] (fun _ => Expr Val Cont [i64]) (peelPure n e)
      (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
      (fun _ _ _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ f => f) (fun _ _ => .hlt)
      (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt (fun _ _ => .hlt)
  let e0 := Src.Search.kissat_solve_bytes_seeded_body Val Cont
    (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
  let e1 := peelFalse 6 e0; let e2 := peelFalse 6 e1; let e3 := peelFalse 6 e2
  let e4 := peelFalse 6 e3; let e5 := peelFalse 6 e4; let e6 := peelFalse 6 e5
  have h5 : wp Γ Q X e5 m := jnz_true (B := wp Γ Q X e6 m) hlt' ⟨rfl, rfl⟩
  have h4 : wp Γ Q X e4 m := @And.intro (_ → Q (0#64, ()) m) (_ → wp Γ Q X e5 m)
    (fun _ => ⟨rfl, rfl⟩) (fun _ => h5)
  have h3 : wp Γ Q X e3 m := @And.intro (_ → Q (0#64, ()) m) (_ → wp Γ Q X e4 m)
    (fun _ => ⟨rfl, rfl⟩) (fun _ => h4)
  have h2 : wp Γ Q X e2 m := @And.intro (_ → Q (0#64, ()) m) (_ → wp Γ Q X e3 m)
    (fun _ => ⟨rfl, rfl⟩) (fun _ => h3)
  have h1 : wp Γ Q X e1 m := @And.intro (_ → Q (0#64, ()) m) (_ → wp Γ Q X e2 m)
    (fun _ => ⟨rfl, rfl⟩) (fun _ => h2)
  have hwp_sbs : Func.wp Γ fnSolveBytesSeeded.body
      (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ()) m Q X :=
    @And.intro (_ → Q (0#64, ()) m) (_ → wp Γ Q X e1 m) (fun _ => ⟨rfl, rfl⟩) (fun _ => h1)
  obtain ⟨_, _, _, hrun, h1', h2'⟩ :=
    interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnSolveBytesSeeded_mem hwp_sbs
  have hwp : Func.wp Γ fnSolveBytes.body
      (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m Q X :=
    ⟨Q, X, runEnv_call_intro fnSolveBytesSeeded_mem hrun ⟨h1', h2'⟩,
      fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact detOutcome_eq_of_wp runEnv_kissat_moduleOk rfl fnSolveBytes_mem hwp

/-! ## 2. Canonical Relocation Theorem (`3456 ≤ wlen`, `canonWorkInit`) -/

private theorem solveBytesSpec_canon {inPtr workPtr : BitVec 64}
    {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length) :
    (bytes inPtr cnfBytes ⋆ region workPtr wInit.length ⋆ emp)
      ((cnfBytes.At inPtr).union
        ((canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length wInit.length)
          wInit).At workPtr)) :=
  solveBytesSpec_mem
    (canonWorkInit_length (placementOfBuffers inPtr workPtr cnfBytes.length wInit.length) wInit)
    hbuf.in_fit hbuf.work_fit hdj

private theorem solveBytes_canon_core
    {ρ₁ ρ₂ : Placement} {inPtr₁ workPtr₁ inPtr₂ workPtr₂ fuel : BitVec 64}
    {cnfBytes : List UInt8} {wlen₁ wlen₂ : Nat} {m₁ m₂ : Mem 64}
    (hV₁ : ValidPlacement kissatRelocCfg ρ₁) (hV₂ : ValidPlacement kissatRelocCfg ρ₂)
    (hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hcal : CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ (detEnv ρ₁) kissatModule
      tblSolveBytes.lookup)
    (hwp₁ : detEnv ρ₁ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wlen₁, fuel, ()) m₁
      (fun rs m' =>
        (rs.1 = 10#64 → ∃ vp : BitVec 64,
          loadVal m' i64 (workPtr₁ + 2368#64) = some vp ∧ (ρ₁.base 2).toNat ≤ vp.toNat) ∧
        (bytes inPtr₁ cnfBytes ⋆ region workPtr₁ wlen₁ ⋆ emp) m')
      (fun _ _ _ _ => False))
    (hwp₂ : detEnv ρ₂ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 wlen₂, fuel, ()) m₂
      (fun _ m' => (bytes inPtr₂ cnfBytes ⋆ region workPtr₂ wlen₂ ⋆ emp) m')
      (fun _ _ _ _ => False))
    (hargs : TupValRel kissatRelocCfg ρ₁ ρ₂
      [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal]
      [i64, i64, i64, i64, i64]
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wlen₁, fuel, ())
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 wlen₂, fuel, ()))
    (hm_rel : MemRel kissatRelocCfg ρ₁ ρ₂ m₁ m₂) :
    let res₁ := detOutcome kissatModule fnSolveBytes
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wlen₁, fuel, ()) m₁
    let res₂ := detOutcome kissatModule fnSolveBytes
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 wlen₂, fuel, ()) m₂
    res₁.1 = res₂.1 ∧
    MemRel kissatRelocCfg ρ₁ ρ₂ res₁.2 res₂.2 ∧
    (res₁.1.1 = 10#64 → ∃ vp : BitVec 64,
      loadVal res₁.2 i64 (workPtr₁ + 2368#64) = some vp ∧ (ρ₁.base 2).toNat ≤ vp.toNat) ∧
    (region workPtr₁ wlen₁ ⋆ bytes inPtr₁ cnfBytes) res₁.2 ∧
    (region workPtr₂ wlen₂ ⋆ bytes inPtr₂ cnfBytes) res₂.2 := by
  intro res₁ res₂
  obtain ⟨hq₁, _, _⟩ := detOutcome_spec (kissatDetModuleOk ρ₁) rfl fnSolveBytes_mem hwp₁
  obtain ⟨hq₂, _, _⟩ := detOutcome_spec (kissatDetModuleOk ρ₂) rfl fnSolveBytes_mem hwp₂
  have hreloc := Fn.relocCheckEntry_sound_valid (kissatDetModuleOk ρ₁) rfl hV₁ hV₂ hsz hcal
    fnSolveBytes_mem bnd_solve_bytes_chk hwp₁ hargs hm_rel
  change TupValRel kissatRelocCfg ρ₁ ρ₂ [kScal] [i64] res₁.1 res₂.1 ∧
    MemRel kissatRelocCfg ρ₁ ρ₂ res₁.2 res₂.2 at hreloc
  have hr_eq : res₁.1 = res₂.1 := Prod.ext hreloc.1.1.1 rfl
  rcases hq₁ with ⟨hvp10, hm₁'_sep⟩
  have hm₁_r : (region workPtr₁ wlen₁ ⋆ bytes inPtr₁ cnfBytes) res₁.2 := by
    rw [sep_emp] at hm₁'_sep; rw [sep_comm]; exact hm₁'_sep
  have hm₂_r : (region workPtr₂ wlen₂ ⋆ bytes inPtr₂ cnfBytes) res₂.2 := by
    rw [sep_emp] at hq₂; rw [sep_comm]; exact hq₂
  exact ⟨hr_eq, hreloc.2, hvp10, hm₁_r, hm₂_r⟩

public theorem kissat_solve_bytes_reloc_canon
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ fuel : BitVec 64}
    {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wInit₁.length)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length wInit₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wInit₂.length)
    (hw3456 : fullM6HdrBytes ≤ wInit₁.length) (hw_len : wInit₁.length = wInit₂.length)
    (hscal_in : kissatScalarBytesEq wInit₁ wInit₂) :
    let ρ₁ := placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length wInit₁.length
    let ρ₂ := placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length wInit₂.length
    let m₁ := (cnfBytes.At inPtr₁).union ((canonWorkInit ρ₁ wInit₁).At workPtr₁)
    let m₂ := (cnfBytes.At inPtr₂).union ((canonWorkInit ρ₂ wInit₂).At workPtr₂)
    let res₁ := detOutcome kissatModule fnSolveBytes
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁,
        BitVec.ofNat 64 wInit₁.length, fuel, ()) m₁
    let res₂ := detOutcome kissatModule fnSolveBytes
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂,
        BitVec.ofNat 64 wInit₂.length, fuel, ()) m₂
    res₁.1 = res₂.1 ∧
    MemRel kissatRelocCfg ρ₁ ρ₂ res₁.2 res₂.2 ∧
    ∃ wOut₁ wOut₂ : List UInt8,
      wOut₁.length = wInit₁.length ∧ wOut₂.length = wInit₂.length ∧
      (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wOut₁) res₁.2 ∧
      (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wOut₂) res₂.2 ∧
      kissatScalarBytesEq wOut₁ wOut₂ ∧
      (res₁.1.1 = 10#64 →
        extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂) := by
  intro ρ₁ ρ₂ m₁ m₂ res₁ res₂
  have hw2_3456 : fullM6HdrBytes ≤ wInit₂.length := hw_len ▸ hw3456
  have hV₁ := placementOfBuffers_valid hbuf₁ hdj₁ hw3456
  have hV₂ := placementOfBuffers_valid hbuf₂ hdj₂ hw2_3456
  have hsz := placementOfBuffers_size_eq hw_len
    (inPtr₁ := inPtr₁) (workPtr₁ := workPtr₁) (inPtr₂ := inPtr₂) (workPtr₂ := workPtr₂)
    (inLen := cnfBytes.length)
  have hfit := placementOfBuffers_relocMidFit hbuf₁ hw3456
  have hcal := cal_tbl_solveBytes hV₁ hV₂ hsz hfit rfl rfl
  have hm_rel := memRel_canonWorkInit hbuf₁ hbuf₂ hdj₁ hdj₂ hw_len hw3456 hscal_in
  have hm₁_sep := solveBytesSpec_canon hbuf₁ hdj₁
  have hm₂_sep := solveBytesSpec_canon hbuf₂ hdj₂
  have hInCnf₁ : InRIn ρ₁ inPtr₁ cnfBytes.length := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hInCnf₂ : InRIn ρ₂ inPtr₂ cnfBytes.length := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hwp₁ : detEnv ρ₁ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wInit₁.length, fuel, ())
      m₁ (fun rs m' =>
        (rs.1 = 10#64 → ∃ vp : BitVec 64,
          loadVal m' i64 (workPtr₁ + 2368#64) = some vp ∧ (ρ₁.base 2).toNat ≤ vp.toNat) ∧
        (bytes inPtr₁ cnfBytes ⋆ region workPtr₁ wInit₁.length ⋆ emp) m')
      (fun _ _ _ _ => False) :=
    detEnv_has_solve_bytes ρ₁ _ _ _ _
      ⟨cnfBytes, wInit₁.length, emp, hV₁, hInCnf₁, rfl, (Nat.add_sub_of_le hw3456).symm,
        rfl, rfl, rfl, hbuf₁.in_fit, hbuf₁.work_fit, hm₁_sep,
        fun r m' _ h10 hm' => ⟨fun hr => (h10 hr).2, hm'⟩⟩
  have hwp₂ : detEnv ρ₂ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 wInit₂.length, fuel, ())
      m₂ (fun _ m' => (bytes inPtr₂ cnfBytes ⋆ region workPtr₂ wInit₂.length ⋆ emp) m')
      (fun _ _ _ _ => False) :=
    detEnv_has_solve_bytes ρ₂ _ _ _ _
      ⟨cnfBytes, wInit₂.length, emp, hV₂, hInCnf₂, rfl, (Nat.add_sub_of_le hw2_3456).symm,
        rfl, rfl, rfl, hbuf₂.in_fit, hbuf₂.work_fit, hm₂_sep,
        fun _ _ _ _ hm' => hm'⟩
  have hbuf₂' : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length wInit₁.length := hw_len ▸ hbuf₂
  have hρ₂ : placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length wInit₁.length = ρ₂ := by
    dsimp only [ρ₂]; rw [hw_len]
  have htc : ScalRel kissatRelocCfg ρ₁ ρ₂ (.baseCap 1 0) i64 (BitVec.ofNat 64 wInit₁.length) :=
    hρ₂ ▸ placementOfBuffers_scalRel_baseCap1 hbuf₁ hbuf₂' hw3456
  have hrc : ScalRel kissatRelocCfg ρ₁ ρ₂ (.regCap 0 0) i64 (BitVec.ofNat 64 cnfBytes.length) :=
    hρ₂ ▸ placementOfBuffers_scalRel_regCap (inPtr₂ := inPtr₂) (workPtr₂ := workPtr₂) hbuf₁
  have hargs : TupValRel kissatRelocCfg ρ₁ ρ₂
      [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal]
      [i64, i64, i64, i64, i64]
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wInit₁.length, fuel, ())
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂,
        BitVec.ofNat 64 wInit₂.length, fuel, ()) :=
    ⟨valRel_regionBase_mk (by decide) ρ₁ ρ₂, ⟨rfl, hrc⟩,
     valRel_regionBase_mk (by decide) ρ₁ ρ₂, ⟨congrArg (BitVec.ofNat 64) hw_len, htc⟩,
     ⟨rfl, trivial⟩, trivial⟩
  obtain ⟨hr_eq, hm'_rel, hvp10, hm₁_r, hm₂_r⟩ :=
    solveBytes_canon_core hV₁ hV₂ hsz hcal hwp₁ hwp₂ hargs hm_rel
  obtain ⟨wOut₁, hw1_len, hm1_w⟩ := region_sep_elim hm₁_r
  obtain ⟨wOut₂, hw2_len', hm2_w⟩ := region_sep_elim hm₂_r
  have hm1_b : (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wOut₁) res₁.2 :=
    sep_comm (bytes workPtr₁ wOut₁) (bytes inPtr₁ cnfBytes) ▸ hm1_w
  have hm2_b : (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wOut₂) res₂.2 :=
    sep_comm (bytes workPtr₂ wOut₂) (bytes inPtr₂ cnfBytes) ▸ hm2_w
  have hm'_rel' : MemRel kissatRelocCfg ρ₁
      (placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length wInit₁.length) res₁.2 res₂.2 :=
    hρ₂.symm ▸ hm'_rel
  have hscal_out := kissatScalarBytesEq_of_memRel hbuf₁ hbuf₂' hw3456 hw1_len
    (hw_len ▸ hw2_len') hm'_rel' hm1_w hm2_w
  refine ⟨hr_eq, hm'_rel, wOut₁, wOut₂, hw1_len, hw2_len', hm1_b, hm2_b, hscal_out, fun hr10 => ?_⟩
  obtain ⟨vp, hlv, hge⟩ := hvp10 hr10
  have hw_fit₁ : wOut₁.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (hw1_len ▸ hbuf₁.work_fit))
  obtain ⟨_, hlv', hread⟩ := readU64LE_eq_loadVal hw_fit₁ hm1_w
    (Nat.le_trans (by decide : 2368 + 8 ≤ fullM6HdrBytes) (hw1_len ▸ hw3456))
  rw [hlv, Option.some.injEq] at hlv'; subst hlv'
  have hbase2 : (ρ₁.base 2).toNat = workPtr₁.toNat + fullM6HdrBytes := by
    change (workPtr₁ + fullM6HdrBytes64).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : fullM6HdrBytes < 2 ^ 64),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hw3456 _) hbuf₁.work_fit)]
  have hvals_ge : fullM6HdrBytes ≤ (readU64LE wOut₁ 2368 - workPtr₁).toNat := by
    rw [hread]
    rw [hbase2] at hge
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (Nat.le_add_right _ _) hge))]
    exact Nat.le_sub_of_add_le' hge
  exact extractSolverModel_eq_of_memRel hbuf₁ hbuf₂' hw3456 hw1_len (hw_len ▸ hw2_len') hm'_rel'
    hm1_w hm2_w hvals_ge

end LeanQbe.T.Examples.Kissat.DetReloc
