/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.ClaimTypes
public import LeanQbe.T.Examples.Kissat.DetReloc.BoundaryCallees
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# Kissat End-to-End Boundary Core (`Kissat.DetReloc.BoundaryCore`)

Proves the short-buffer early return (`kissat_solve_bytes_lt3456_eq`), generic flat-step
framing (`interpFlat_frame`), and canonical-placement relocation theorem
(`kissat_solve_bytes_reloc_canon`).

Zero `Kissat.Proof.*` imports (`module`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.C0HeadStep
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full

/-! ## 1. Short-Buffer Early Return (`wlen < 3456`) & `interpFlat_frame` -/

private def ltSeededSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (_, _, w, wl, _, _, ()) m Q _ =>
    w.toNat % 8 = 0 ∧ wl.toNat < fullM6HdrBytes ∧ Q (0#64, ()) m

private def ltSeededEnv : Env :=
  Env.ofTable
    [⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64], ltSeededSpec, true⟩]

private theorem ltSeededEnv_has :
    ltSeededEnv.Has "kissat_solve_bytes_seeded" ltSeededSpec :=
  (Env.Sat.ofTable_self (by decide)).has List.mem_cons_self
    (by unfold ltSeededSpec; xfree)

public theorem bv64_mod8_0 {w : BitVec 64} (hw : w.toNat % 8 = 0) :
    ((8 - (w &&& 7) &&& 7 : BitVec 64)) = 0 := by
  have h0 : (w &&& 7 : BitVec 64) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0 : BitVec 64).toNat = 0 from rfl]
    omega
  rw [h0]
  decide

public theorem fn_eq_of_name_eq' :
    ∀ {fs : List Fn}, (fs.map Fn.name).Nodup →
      ∀ {f₁ f₂ : Fn}, f₁ ∈ fs → f₂ ∈ fs → f₁.name = f₂.name → f₁ = f₂
  | [], _, _, _, h1, _, _ => nomatch h1
  | _ :: _, hnd, f₁, f₂, h1, h2, hname => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact False.elim (hnd.1 ⟨f₂, h2', hname.symm⟩)
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact False.elim (hnd.1 ⟨f₁, h1', hname⟩)
      · exact fn_eq_of_name_eq' hnd.2 h1' h2' hname

private theorem ltSeeded_moduleOk : ModuleOk ltSeededEnv kissatModule := by
  refine ⟨full_moduleOk.nodup, fun pre fn post hsplit => ?_⟩
  obtain ⟨hwf, hcalls, _⟩ := full_moduleOk.fnsOk pre fn post hsplit
  refine ⟨hwf, hcalls, fun xs m Q X hspec => ?_⟩
  rcases hspec with ⟨⟨hnm, has, hrs⟩, hc⟩ | hfalse
  · have hfnd : (kissatModule.fns.map Fn.name).Nodup :=
      (List.nodup_append.mp full_moduleOk.nodup).1
    have hfn : fn ∈ kissatModule.fns := by rw [hsplit]; simp
    have heq : fn = fnSolveBytesSeeded :=
      fn_eq_of_name_eq' hfnd hfn fnSolveBytesSeeded_mem hnm.symm
    subst heq
    have hlt := ofTable_extract
      (tbl := [⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
        ltSeededSpec, true⟩])
      (e := ⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
        ltSeededSpec, true⟩)
      List.mem_cons_self (by decide) rfl (by unfold ltSeededSpec; xfree)
      (Or.inl ⟨⟨hnm, has, hrs⟩, hc⟩)
    rcases xs with ⟨c, cl, w, wl, fl, _, ⟨⟩⟩
    rcases hlt with ⟨hmod8, hwlt, hQ⟩
    rw [show fnSolveBytesSeeded.body = Src.Search.kissat_solve_bytes_seeded_body from rfl]
    unfold Func.wp Src.Search.kissat_solve_bytes_seeded_body
    c0_hstraight
    refine wp_jnz_iff (fl = 0#64) (by simp [Arg.val, beq_iff_eq])
      (fun _ => by c0_hstraight; exact hQ) fun _ => ?_
    c0_hstraight
    refine wp_jnz_iff (c = 0#64) (by simp [Arg.val, beq_iff_eq])
      (fun _ => by c0_hstraight; exact hQ) fun _ => ?_
    c0_hstraight
    refine wp_jnz_iff (w = 0#64) (by simp [Arg.val, beq_iff_eq])
      (fun _ => by c0_hstraight; exact hQ) fun _ => ?_
    c0_hstraight
    refine wp_jnz_iff (~~~(0 : BitVec 64) - c < cl)
      (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, BitVec.lt_def])
      (fun _ => by c0_hstraight; exact hQ) fun _ => ?_
    c0_hstraight
    refine wp_jnz_iff (~~~(0 : BitVec 64) - w < wl)
      (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, BitVec.lt_def])
      (fun _ => by c0_hstraight; exact hQ) fun _ => ?_
    c0_hstraight
    rw [bv64_mod8_0 hmod8, show (0 : BitVec 64) + 3456 = fullM6HdrBytes64 from rfl]
    have hlt' : wl < fullM6HdrBytes64 := by
      rw [BitVec.lt_def]; change wl.toNat < fullM6HdrBytes; exact hwlt
    refine wp_jnz_true (by dsimp only [Arg.val, BitVec.ult]; exact decide_eq_true hlt')
      (by c0_hstraight; exact hQ)
  · exact nomatch hfalse.2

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
  have hsig_mem : ("kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64]) ∈
      kissatModule.sigs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨fnSolveBytesSeeded, fnSolveBytesSeeded_mem, rfl⟩)
  have hCall : (Env.ofModule kissatModule ltSeededEnv).Has "kissat_solve_bytes_seeded"
      ltSeededSpec := fun xs m Q X hspec =>
    ⟨hsig_mem, ltSeededEnv_has xs m Q X hspec⟩
  have hwp : Func.wp (Env.ofModule kissatModule ltSeededEnv)
      fnSolveBytes.body
      (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m
      (fun r m' => r = (0#64, ()) ∧ m' = m) (fun _ _ _ _ => False) := by
    rw [show fnSolveBytes.body = Src.Search.kissat_solve_bytes_body from rfl]
    unfold Func.wp Src.Search.kissat_solve_bytes_body
    c0_hcall hCall
    refine ⟨hal, hw_bv, ?_⟩
    c0_hfast_nogrp
    exact ⟨rfl, rfl⟩
  obtain ⟨fuel', res, m', hrun, hok⟩ :=
    interpFn_terminates_of_wp ltSeeded_moduleOk rfl fnSolveBytes_mem hwp
  rw [detOutcome_eq_of_interpFn hrun, hok.1, hok.2]; rfl

public theorem interpFlat_frame {M : Module} :
    ∀ {fuel : Nat} {rs : List Ty} {ls : List (GroupFrame rs)}
      {vs : List ((t : Ty) × Val t)} {tf : TFlat rs} {m F m' : Mem 64} {r : Tup Val rs},
      m.inter F = ∅ →
      interpFlat M fuel ls vs tf m = .ok r m' →
      m'.inter F = ∅ ∧
      interpFlat M fuel ls vs tf (m.union F) = .ok r (m'.union F)
  | 0, _, _, _, _, _, _, _, _, _, hrun => by cases hrun
  | fuel + 1, rs, ls, vs, tf, m, F, m', r, hdj, hrun => by
    cases tf with
    | let_ op k =>
      dsimp only [interpFlat] at hrun ⊢
      cases hev : evalOp vs op with
      | none => rw [hev] at hrun; cases hrun
      | some v =>
        rw [hev] at hrun; dsimp only at hrun ⊢
        exact interpFlat_frame hdj hrun
    | load t a k =>
      dsimp only [interpFlat] at hrun ⊢
      cases ha : evalArg vs a with
      | none => rw [ha] at hrun; cases hrun
      | some av =>
        rw [ha] at hrun; dsimp only at hrun ⊢
        cases hl : loadVal m t av with
        | none => rw [hl] at hrun; cases hrun
        | some v =>
          rw [hl] at hrun; dsimp only at hrun ⊢
          have hsep : (Eq m ⋆ Eq F) (m.union F) := sep_iff.mpr ⟨m, F, rfl, hdj, rfl, rfl⟩
          rw [loadVal_frame hsep hl]
          exact interpFlat_frame hdj hrun
    | store v a k =>
      dsimp only [interpFlat] at hrun ⊢
      cases hv : evalArg vs v with
      | none => rw [hv] at hrun; cases hrun
      | some vv =>
        cases ha : evalArg vs a with
        | none => rw [hv, ha] at hrun; cases hrun
        | some av =>
          rw [hv, ha] at hrun; dsimp only at hrun ⊢
          cases hl : m.loadInt av _ with
          | none => rw [hl] at hrun; cases hrun
          | some iv =>
            rw [hl] at hrun; dsimp only at hrun ⊢
            have hsep : (Eq m ⋆ Eq F) (m.union F) := sep_iff.mpr ⟨m, F, rfl, hdj, rfl, rfl⟩
            have hst_ok : storeOk m _ av := ⟨iv, hl⟩
            obtain ⟨_, hl'⟩ := storeOk_frame hsep hst_ok
            rw [hl']; dsimp only
            have hst_f := storeMem_frame hsep hst_ok vv
            rw [sep_iff] at hst_f
            obtain ⟨m1, _, hu1, hdj1, rfl, rfl⟩ := hst_f
            rw [← hu1]
            exact interpFlat_frame hdj1 hrun
    | call f bs args k =>
      dsimp only [interpFlat] at hrun ⊢
      cases ha : evalArgs vs args with
      | none => rw [ha] at hrun; cases hrun
      | some vargs =>
        rw [ha] at hrun; dsimp only at hrun ⊢
        cases hlook : lookupFn M f _ bs with
        | none => rw [hlook] at hrun; cases hrun
        | some body =>
          rw [hlook] at hrun; dsimp only at hrun ⊢
          cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc body) m with
          | outOfFuel => rw [hc] at hrun; cases hrun
          | ub => rw [hc] at hrun; cases hrun
          | exit _ _ _ => rw [hc] at hrun; cases hrun
          | ok _ _ =>
            rw [hc] at hrun; dsimp only at hrun ⊢
            obtain ⟨hdj_mid, hc'⟩ := interpFlat_frame hdj hc
            rw [hc']; dsimp only
            exact interpFlat_frame hdj_mid hrun
    | jnz c t e =>
      dsimp only [interpFlat] at hrun ⊢
      cases hc : evalArg vs c with
      | none => rw [hc] at hrun; cases hrun
      | some b =>
        rw [hc] at hrun
        cases b <;> dsimp only at hrun ⊢ <;> exact interpFlat_frame hdj hrun
    | jump j args =>
      dsimp only [interpFlat] at hrun ⊢
      cases ha : evalArgs vs args with
      | none => rw [ha] at hrun; cases hrun
      | some vargs =>
        rw [ha] at hrun; dsimp only at hrun ⊢
        cases hl : lookupLabel ls j with
        | none => rw [hl] at hrun; cases hrun
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at hrun; dsimp only at hrun ⊢
          cases hdec : listTyDecEq ts' _ with
          | isFalse _ => rw [hdec] at hrun; cases hrun
          | isTrue _ =>
            rw [hdec] at hrun; dsimp only at hrun ⊢
            exact interpFlat_frame hdj hrun
    | ret vs' =>
      dsimp only [interpFlat] at hrun ⊢
      cases ha : evalArgs vs vs' with
      | none => rw [ha] at hrun; cases hrun
      | some _ =>
        rw [ha] at hrun; cases hrun; exact ⟨hdj, rfl⟩
    | exit _ _ => dsimp only [interpFlat] at hrun; split at hrun <;> cases hrun
    | hlt => dsimp only [interpFlat] at hrun; cases hrun
    | group bodies k =>
      dsimp only [interpFlat] at hrun ⊢
      exact interpFlat_frame hdj hrun

/-! ## 2. Canonical Relocation Theorem (`3456 ≤ wlen`, `canonWorkInit`) -/

public theorem bytes_At_inter_empty {p₁ p₂ : BitVec 64} {bs₁ bs₂ : List UInt8}
    (h1 : p₁.toNat + bs₁.length < 2 ^ 64) (h2 : p₂.toNat + bs₂.length < 2 ^ 64)
    (hdj : DisjointBytes p₁ bs₁.length p₂ bs₂.length) :
    (bs₁.At p₁).inter (bs₂.At p₂) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]
  intro a ha
  rw [inter_eq, mem_inter_iff, mem_At_iff, mem_At_iff] at ha
  rcases ha with ⟨⟨i, hi, rfl⟩, ⟨j, hj, hij⟩⟩
  have hnat := congrArg BitVec.toNat hij
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  rcases hdj with h0 | h0 | hlt | hlt <;> omega

public theorem solveBytesSpec_mem {inPtr workPtr : BitVec 64}
    {cnfBytes w : List UInt8} {wlen : Nat}
    (hwl : w.length = wlen)
    (hin_fit : inPtr.toNat + cnfBytes.length < 2 ^ 64)
    (hw_fit : workPtr.toNat + wlen < 2 ^ 64)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen) :
    (bytes inPtr cnfBytes ⋆ region workPtr wlen ⋆ emp)
      ((cnfBytes.At inPtr).union (w.At workPtr)) := by
  subst hwl
  have hdisj := bytes_At_inter_empty hin_fit hw_fit hdj
  have hm_b : (bytes inPtr cnfBytes ⋆ bytes workPtr w) ((cnfBytes.At inPtr).union (w.At workPtr)) :=
    sep_iff.mpr ⟨cnfBytes.At inPtr, w.At workPtr, rfl, hdisj, rfl, rfl⟩
  have hreg : (bytes inPtr cnfBytes ⋆ region workPtr w.length)
      ((cnfBytes.At inPtr).union (w.At workPtr)) :=
    sep_mono_r (fun _ hb => bytes_to_region hb) hm_b
  rwa [sep_emp]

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
  have hsz : ∀ r < kissatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r := by
    intro r hr; change r < 3 at hr
    match r with
    | 0 => rfl
    | 1 => rfl
    | 2 => change wInit₁.length - fullM6HdrBytes = wInit₂.length - fullM6HdrBytes; rw [hw_len]
    | n + 3 => omega
  have hfit := placementOfBuffers_relocMidFit hbuf₁ hw3456
  have hcal := cal_tbl_solveBytes hV₁ hV₂ hsz hfit rfl rfl
  have hm_rel := memRel_canonWorkInit hbuf₁ hbuf₂ hdj₁ hdj₂ hw_len hw3456 hscal_in
  have hm₁_sep := solveBytesSpec_canon hbuf₁ hdj₁
  have hm₂_sep := solveBytesSpec_canon hbuf₂ hdj₂
  have hInCnf₁ : InRIn ρ₁ inPtr₁ cnfBytes.length := ⟨Nat.le_refl _, by
    change inPtr₁.toNat + cnfBytes.length ≤ inPtr₁.toNat + cnfBytes.length; omega⟩
  have hInCnf₂ : InRIn ρ₂ inPtr₂ cnfBytes.length := ⟨Nat.le_refl _, by
    change inPtr₂.toNat + cnfBytes.length ≤ inPtr₂.toNat + cnfBytes.length; omega⟩
  have hwp₁ : detEnv ρ₁ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wInit₁.length, fuel, ())
      m₁ (fun rs m' =>
        (rs.1 = 10#64 → ∃ vp : BitVec 64,
          loadVal m' i64 (workPtr₁ + 2368#64) = some vp ∧ (ρ₁.base 2).toNat ≤ vp.toNat) ∧
        (bytes inPtr₁ cnfBytes ⋆ region workPtr₁ wInit₁.length ⋆ emp) m')
      (fun _ _ _ _ => False) :=
    detEnv_has_solve_bytes ρ₁ _ _ _ _
      ⟨cnfBytes, wInit₁.length, emp, hV₁, hInCnf₁, rfl,
        by change wInit₁.length = fullM6HdrBytes + (wInit₁.length - fullM6HdrBytes); omega,
        rfl, rfl, rfl,
        hbuf₁.in_fit, hbuf₁.work_fit, hm₁_sep,
        fun r m' _ h10 hm' => ⟨fun hr => (h10 hr).2, hm'⟩⟩
  have hwp₂ : detEnv ρ₂ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 wInit₂.length, fuel, ())
      m₂ (fun _ m' => (bytes inPtr₂ cnfBytes ⋆ region workPtr₂ wInit₂.length ⋆ emp) m')
      (fun _ _ _ _ => False) :=
    detEnv_has_solve_bytes ρ₂ _ _ _ _
      ⟨cnfBytes, wInit₂.length, emp, hV₂, hInCnf₂, rfl,
        by change wInit₂.length = fullM6HdrBytes + (wInit₂.length - fullM6HdrBytes); omega,
        rfl, rfl, rfl,
        hbuf₂.in_fit, hbuf₂.work_fit, hm₂_sep,
        fun _ _ _ _ hm' => hm'⟩
  have hρ₂ : placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length wInit₁.length = ρ₂ := by
    dsimp only [ρ₂]; rw [hw_len]
  have htc : ScalRel kissatRelocCfg ρ₁ ρ₂ (.baseCap 1 0) i64 (BitVec.ofNat 64 wInit₁.length) := by
    have hbuf₂' : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length wInit₁.length := hw_len ▸ hbuf₂
    have h0 := placementOfBuffers_scalRel_baseCap1 hbuf₁ hbuf₂' hw3456
    rwa [hρ₂] at h0
  have hrc : ScalRel kissatRelocCfg ρ₁ ρ₂ (.regCap 0 0) i64 (BitVec.ofNat 64 cnfBytes.length) := by
    have h0 := placementOfBuffers_scalRel_regCap (inPtr₂ := inPtr₂) (workPtr₂ := workPtr₂) hbuf₁
    rwa [hρ₂] at h0
  have hargs : TupValRel kissatRelocCfg ρ₁ ρ₂
      [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal]
      [i64, i64, i64, i64, i64]
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wInit₁.length, fuel, ())
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂,
        BitVec.ofNat 64 wInit₂.length, fuel, ()) :=
    ⟨⟨by decide, 0, Nat.le_refl _, Nat.le_refl _, Nat.dvd_refl _, Nat.zero_le _,
       (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩,
     ⟨rfl, hrc⟩,
     ⟨by decide, 0, Nat.le_refl _, Nat.le_refl _, Nat.dvd_refl _, Nat.zero_le _,
       (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩,
     ⟨congrArg (BitVec.ofNat 64) hw_len, htc⟩,
     ⟨rfl, trivial⟩, trivial⟩
  obtain ⟨hr_eq, hm'_rel, hvp10, hm₁_r, hm₂_r⟩ :=
    solveBytes_canon_core hV₁ hV₂ hsz hcal hwp₁ hwp₂ hargs hm_rel
  obtain ⟨wOut₁, hw1_len, hm1_w⟩ := region_sep_elim hm₁_r
  obtain ⟨wOut₂, hw2_len', hm2_w⟩ := region_sep_elim hm₂_r
  change (bytes workPtr₁ wOut₁ ⋆ bytes inPtr₁ cnfBytes) res₁.2 at hm1_w
  change (bytes workPtr₂ wOut₂ ⋆ bytes inPtr₂ cnfBytes) res₂.2 at hm2_w
  have hm1_b : (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wOut₁) res₁.2 := by
    rw [sep_comm]; exact hm1_w
  have hm2_b : (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wOut₂) res₂.2 := by
    rw [sep_comm]; exact hm2_w
  have hbuf₂' : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length wInit₁.length := hw_len ▸ hbuf₂
  have hm'_rel' : MemRel kissatRelocCfg ρ₁
      (placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length wInit₁.length) res₁.2 res₂.2 :=
    hρ₂.symm ▸ hm'_rel
  have hscal_out := kissatScalarBytesEq_of_memRel hbuf₁ hbuf₂' hw3456 hw1_len
    (hw_len ▸ hw2_len') hm'_rel' hm1_w hm2_w
  refine ⟨hr_eq, hm'_rel, wOut₁, wOut₂, hw1_len, hw2_len', hm1_b, hm2_b, hscal_out, fun hr10 => ?_⟩
  obtain ⟨vp, hlv, hge⟩ := hvp10 hr10
  have hw_fit₁ : wOut₁.length ≤ 2 ^ 64 := by have := hbuf₁.work_fit; omega
  obtain ⟨_, hlv', hread⟩ := readU64LE_eq_loadVal hw_fit₁ hm1_w
    (by have : 3456 ≤ wInit₁.length := hw3456; omega : 2368 + 8 ≤ wOut₁.length)
  rw [hlv, Option.some.injEq] at hlv'; subst hlv'
  have hbase2 : (ρ₁.base 2).toNat = workPtr₁.toNat + fullM6HdrBytes := by
    change (workPtr₁ + fullM6HdrBytes64).toNat = _
    have := hbuf₁.work_fit
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : fullM6HdrBytes < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hvals_ge : fullM6HdrBytes ≤ (readU64LE wOut₁ 2368 - workPtr₁).toNat := by
    rw [hread]
    rw [hbase2] at hge
    have hw_lt : workPtr₁.toNat ≤ vp.toNat := by omega
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hw_lt)]
    omega
  exact extractSolverModel_eq_of_memRel hbuf₁ hbuf₂' hw3456 hw1_len (hw_len ▸ hw2_len') hm'_rel'
    hm1_w hm2_w hvals_ge

end LeanQbe.T.Examples.Kissat.DetReloc
