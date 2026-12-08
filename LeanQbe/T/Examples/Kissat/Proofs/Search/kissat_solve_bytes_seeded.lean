/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_solve_bytes_seeded
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_preprocess
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_search
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_extend
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_check_model
public import LeanQbe.T.Examples.Kissat.Src.Search
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Search.SolveBytesHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Search.SeededStages
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_solve_bytes_seeded`
(`Proofs.Search.kissat_solve_bytes_seeded`)

Verifies `kissat_solve_bytes_seeded_body` against `Spec.Search.solveBytesSeededSpec`
using `set_option framecalc.check true` and zero `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Search

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC

local macro "step_lets" : tactic =>
  `(tactic| (
    repeat (first | rw [wp_let_cmp_eq] | rw [wp_let_add_eq] |
      rw [wp_let_sub_eq] | rw [wp_let_and_eq] | rw [wp_ret])
    try simp only [i64, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte,
      cast_eq, lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool, Arg.val, vals]))
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Src.Search

private theorem bv64_ugt_sub_allOnes_false (a b : BitVec 64)
    (hfit : a.toNat + b.toNat < 2 ^ 64) :
    (~~~0#64 - a).ult b = false := by
  have hle : a ≤ ~~~0#64 := by
    rw [BitVec.le_def]
    have hlt := a.isLt
    have h1 : (~~~0#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  have hsub : (~~~0#64 - a).toNat = 2 ^ 64 - 1 - a.toNat := by
    rw [BitVec.toNat_sub_of_le hle]
    have h1 : (~~~0#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  change decide ((~~~0#64 - a) < b) = false
  rw [decide_eq_false_iff_not, BitVec.lt_def, hsub]
  omega

/-- Frame-parameterized dual SAT+UNSAT WP soundness proof for `kissat_solve_bytes_seeded`. -/
public theorem kissat_solve_bytes_seeded_dual_wp_framed (Γ : Env)
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop) (hOk : CompactOkFrame Ok)
    (hInit : Γ.Has "kissat_init_workspace" (initWorkspaceSpecWith Ok))
    (hParseBody : ∀ Pad, Γ.Has "kissat_parse_dimacs_body"
      (parseDimacsBodySpecWith (extraArrFrame Ok preprocessArrs Pad)))
    (hPrep : ∀ Pad, Γ.Has "kissat_preprocess"
      (preprocessSpecWith (extraArrFrame Ok preprocessArrs Pad)))
    (hSearch : ∀ Pad, Γ.Has "kissat_search"
      (searchSpecWith (extraArrFrame Ok searchArrs Pad)))
    (hExtend : Γ.Has "kissat_extend" extendSpec)
    (hCheck : Γ.Has "kissat_check_model" kissatCheckModelSpec) :
    ∀ xs m Q X, Solver.solveBytesSeededDualSpec xs m Q X →
      Func.wp Γ kissat_solve_bytes_seeded_body xs m Q X := by
  intro xs m Q X hs
  rcases xs with ⟨cnf_ptr, cnf_len, work_ptr, work_len, fuel, seed, ⟨⟩⟩
  unfold Solver.solveBytesSeededDualSpec FnContract.toSpec at hs
  obtain ⟨⟨cnfBytes, wlen⟩, R, ⟨rfl, rfl, hfit_cnf, hfit_w⟩, hm0, hk_raw⟩ := hs
  dsimp only [Solver.solveBytesMem] at hm0
  have hk_done : ∀ r m',
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
      (Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r = 20#64) →
      (seed >>> 63#64 = 0#64 → r = 10#64 →
        ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r, ()) m' :=
    fun r m' hr h20 hunit h10 hm' => hk_raw (r, ()) () m' ⟨⟨hr, h20, hunit⟩, h10⟩ hm'
  have hret0 : (Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → False) →
      Q (0#64, ()) m := fun hno =>
    hk_done 0#64 m (.inl rfl) (fun h => absurd h (by decide))
      (fun h => False.elim (hno h)) (fun _ h => absurd h (by decide)) hm0
  have hwlen : wlen ≤ 2 ^ 64 := by omega
  have hw_lt : wlen < 2 ^ 64 := by omega
  have hc_lt : cnfBytes.length < 2 ^ 64 := by omega
  have hpad_lt : alignPad work_ptr < 8 := alignPad_lt8 work_ptr
  unfold Func.wp kissat_solve_bytes_seeded_body
  step_lets
  refine wp_jnz_iff (fuel = 0#64) (by dsimp only [Arg.val]; erw [decide_eq_true_eq]; rfl) ?_ ?_
  · intro hfl0
    step_lets
    exact hret0 (fun ⟨_, _, _, _, _, hf, _⟩ => by rw [hfl0] at hf; simp at hf)
  intro _
  step_lets
  refine wp_jnz_iff (cnf_ptr = 0#64) (by dsimp only [Arg.val]; erw [decide_eq_true_eq]; rfl) ?_ ?_
  · intro hc0
    step_lets
    exact hret0 (fun ⟨_, _, _, hc, _⟩ => hc hc0)
  intro _
  step_lets
  refine wp_jnz_iff (work_ptr = 0#64) (by dsimp only [Arg.val]; erw [decide_eq_true_eq]; rfl) ?_ ?_
  · intro hw0
    step_lets
    exact hret0 (fun ⟨_, _, _, _, hw, _⟩ => hw hw0)
  intro _
  step_lets
  refine wp_jnz_false ?_ ?_
  · exact bv64_ugt_sub_allOnes_false cnf_ptr (BitVec.ofNat 64 cnfBytes.length)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt]; exact hfit_cnf)
  step_lets
  refine wp_jnz_false ?_ ?_
  · exact bv64_ugt_sub_allOnes_false work_ptr (BitVec.ofNat 64 wlen)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]; exact hfit_w)
  step_lets
  refine wp_jnz_iff (wlen < alignPad work_ptr + 3456) ?_ ?_ ?_
  · dsimp only [Arg.val]
    rw [align_pad_bv_eq work_ptr]
    change decide (BitVec.ofNat 64 wlen < BitVec.ofNat 64 (alignPad work_ptr) + 3456#64) = true ↔ _
    rw [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt,
      Nat.mod_eq_of_lt (by omega : alignPad work_ptr < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 3456 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  · intro hlt
    step_lets
    exact hret0 (fun ⟨mv, _, _, _, _, _, ⟨hneed, _⟩, _⟩ => by
      have hfx := fullFixedBytes_ge_1472 mv
      have hext : fullM6ExtBytes = 2304 := rfl
      omega)
  intro hge
  have hm6 : m6HdrTotalBytes = 3456 := rfl
  have hfit_w' : alignPad work_ptr ≤ wlen := by omega
  step_lets
  rw [align_pad_bv_eq work_ptr]
  let work_base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
  let avail := BitVec.ofNat 64 wlen - BitVec.ofNat 64 (alignPad work_ptr)
  have hav_eq : avail.toNat = wlen - alignPad work_ptr := by
    have hle : BitVec.ofNat 64 (alignPad work_ptr) ≤ BitVec.ofNat 64 wlen := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    change (BitVec.ofNat 64 wlen - BitVec.ofNat 64 (alignPad work_ptr)).toNat = _
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hwb_fit : work_base.toNat + avail.toNat < 2 ^ 64 := by
    have hwb : work_base.toNat = work_ptr.toNat + alignPad work_ptr := by
      change (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    omega
  have hm_split : (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆
      (region work_ptr (alignPad work_ptr) ⋆ R)) m := by
    have hsp := region_split (a := work_ptr) (n1 := alignPad work_ptr)
      (n2 := wlen - alignPad work_ptr) (by omega)
    have heq : alignPad work_ptr + (wlen - alignPad work_ptr) = wlen := by omega
    rw [heq] at hsp
    rw [hsp, ← hav_eq] at hm0
    dsimp only [work_base]
    framecalc using hm0
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply hInit
  refine ⟨cnfBytes, region work_ptr (alignPad work_ptr) ⋆ R,
    rfl, hfit_cnf, hwb_fit, hm_split, ?_, ?_⟩
  · intro m' hm' hfail
    step_lets
    refine wp_jnz_true rfl ?_
    step_lets
    have hm_reg : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' := by
      have hr1 : ((region work_ptr (alignPad work_ptr) ⋆ region work_base avail.toNat) ⋆
          (bytes cnf_ptr cnfBytes ⋆ R)) m' := by
        framecalc using hm'
      rw [hav_eq] at hr1
      dsimp only [work_base] at hr1
      rw [region_merge_eq (by omega) hwlen] at hr1
      framecalc using hr1
    refine hk_done 0#64 m' (.inl rfl) (fun h => absurd h (by decide))
      (by
        rintro ⟨mv, nc, i0, _, _, _, ⟨hfit, hnc⟩, _, hhdr, _⟩
        exfalso
        rw [hav_eq] at hfail
        rcases hfail with hsmall | hshort
        · have := fullFixedBytes_ge_1472 mv
          have hext : fullM6ExtBytes = 2304 := rfl
          omega
        · have hext : fullM6ExtBytes = 2304 := rfl
          exact not_fullInitAvailInsufficient_of_le (by omega) hnc
            (hshort mv nc (cnfBytes.drop i0) hhdr))
      (fun _ h => absurd h (by decide)) hm_reg
  intro h0 ext0 vs0 j rest Pad m' hp hne0 hok0 hm60 hb0 hmd0 hl0 hsp0 hph0 hj hdrop
    hcv0 hdcur0 halen0 hwlen0 hte0 hpr0 hlvl0 hfl0 hoom0 hinc0 hprob0 hvals0 hwvec0
    hreg_raw hm'
  have hreg : ∀ m_body,
      (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes) 1152 ⋆
       region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes - 2304#64) 2304 ⋆
       ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr))
        (wlen - alignPad work_ptr) m_body := by
    intro m_body hbdy
    rw [← hav_eq]
    exact hreg_raw m_body hbdy
  dsimp only [hp, work_base] at hne0 hok0 hm60 hm' ⊢
  exact solve_bytes_after_init_dual_wp Ok hOk Pad (hParseBody Pad) (hPrep Pad) (hSearch Pad)
    hExtend hCheck hfit_cnf hfit_w' hwlen hne0 hok0 hm60 hb0 hmd0 hl0 hsp0 hph0 hj hdrop
    hcv0 hdcur0 halen0 hte0 hpr0 hlvl0 hoom0 hinc0 hprob0 hvals0 hwvec0 hreg
    (by framecalc using hm') hk_done

private theorem preprocessSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactCfgFrame F) :
    (preprocessSpecWith F).Le preprocessSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl, hm, hQ⟩
  refine ⟨F0, h, ext, vs, F hp h ⋆ R, hm6, hb, hl, hsp, hcl,
    sep_cast hm (by ac_rfl),
    fun r h' ext' vs' m' hm6' hc' hb' hl' hr' hfl' h20 h1 h10 hm' => ?_⟩
  refine hQ r h' ext' vs' m' hm6' hc' hb' hl' hr' hfl' h20 h1 h10 ?_
  exact sep_cast (sep_mono_r (P := SearchPrepMem hp h' ext' vs')
    (Q := F hp h ⋆ R) (Q' := F hp h' ⋆ R)
    (fun _ hx => sep_mono (fun _ hy => hF hp h h' hc' _ hy) hx) hm') (by ac_rfl)

private theorem searchSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactCfgFrame F) :
    (searchSpecWith F).Le searchSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl, hm, hQ⟩
  refine ⟨F0, h, ext, vs, F hp h ⋆ R, hm6, hb, hl, hsp, hcl,
    sep_cast hm (by ac_rfl),
    fun r h' ext' vs' m' hm6' hc' hb' hl' hr' h20 h10 hm' => ?_⟩
  refine hQ r h' ext' vs' m' hm6' hc' hb' hl' hr' h20 h10 ?_
  exact sep_cast (sep_mono_r (P := SearchMem hp h' ext' vs')
    (Q := F hp h ⋆ R) (Q' := F hp h' ⋆ R)
    (fun _ hx => sep_mono (fun _ hy => hF hp h h' hc' _ hy) hx) hm') (by ac_rfl)

/-- Frame-parameterized WP soundness proof for `kissat_solve_bytes_seeded`. -/
public theorem kissat_solve_bytes_seeded_wp_framed (Γ : Env)
    (Ok : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop) (hOk : CompactOkFrame Ok)
    (hInit : Γ.Has "kissat_init_workspace" (initWorkspaceSpecWith Ok))
    (hParseBody : ∀ Pad, Γ.Has "kissat_parse_dimacs_body"
      (parseDimacsBodySpecWith (extraArrFrame Ok preprocessArrs Pad)))
    (hPrep : ∀ Pad, Γ.Has "kissat_preprocess"
      (preprocessSpecWith (extraArrFrame Ok preprocessArrs Pad)))
    (hSearch : ∀ Pad, Γ.Has "kissat_search"
      (searchSpecWith (extraArrFrame Ok searchArrs Pad)))
    (hExtend : Γ.Has "kissat_extend" extendSpec)
    (hCheck : Γ.Has "kissat_check_model" kissatCheckModelSpec) :
    ∀ xs m Q X, solveBytesSeededSpec xs m Q X →
      Func.wp Γ kissat_solve_bytes_seeded_body xs m Q X :=
  fun xs m Q X hs =>
    kissat_solve_bytes_seeded_dual_wp_framed Γ Ok hOk hInit hParseBody hPrep hSearch hExtend
      hCheck xs m Q X <| by
        rcases xs with ⟨p0, p1, p2, p3, p4, p5, ⟨⟩⟩
        unfold solveBytesSeededSpec FnContract.toSpec at hs
        obtain ⟨w, R, hpre, hm, hk⟩ := hs
        exact ⟨w, R, hpre, hm, fun r _ m' hp hm' => hk r () m' hp.1 hm'⟩

/-- Dual SAT+UNSAT WP soundness proof for `kissat_solve_bytes_seeded` against
`Spec.Solver.solveBytesSeededDualSpec`. -/
public theorem kissat_solve_bytes_seeded_dual_wp (Γ : Env)
    (hInit : Γ.Has "kissat_init_workspace" initWorkspaceSpec)
    (hParseBody : Γ.Has "kissat_parse_dimacs_body" parseDimacsBodySpec)
    (hPrep : Γ.Has "kissat_preprocess" preprocessSpec)
    (hSearch : Γ.Has "kissat_search" searchSpec)
    (hExtend : Γ.Has "kissat_extend" extendSpec)
    (hCheck : Γ.Has "kissat_check_model" kissatCheckModelSpec) :
    ∀ xs m Q X, Solver.solveBytesSeededDualSpec xs m Q X →
      Func.wp Γ kissat_solve_bytes_seeded_body xs m Q X := by
  intro xs m Q X hs
  rcases xs with ⟨p0, p1, p2, p3, p4, p5, ⟨⟩⟩
  unfold Solver.solveBytesSeededDualSpec FnContract.toSpec at hs
  exact kissat_solve_bytes_seeded_dual_wp_framed Γ (fun _ _ _ => True)
    (fun _ _ _ _ _ h => h)
    (hInit.of_le initWorkspaceSpecWith_true_of_spec)
    (fun Pad => hParseBody.of_le (parseDimacsBodySpecWith_of_spec
      (extraArrFrame_ok (fun _ _ _ _ _ h => h) preprocessArrs Pad)))
    (fun Pad => hPrep.of_le (preprocessSpecWith_of_spec
      (extraArrFrame_ok (fun _ _ _ _ _ h => h) preprocessArrs Pad)))
    (fun Pad => hSearch.of_le (searchSpecWith_of_spec
      (extraArrFrame_ok (fun _ _ _ _ _ h => h) searchArrs Pad)))
    hExtend hCheck (p0, p1, p2, p3, p4, p5, ()) m Q X hs

/-- WP soundness proof for `kissat_solve_bytes_seeded` against
`Spec.Search.solveBytesSeededSpec`. -/
public theorem kissat_solve_bytes_seeded_wp (Γ : Env)
    (hInit : Γ.Has "kissat_init_workspace" initWorkspaceSpec)
    (hParseBody : Γ.Has "kissat_parse_dimacs_body" parseDimacsBodySpec)
    (hPrep : Γ.Has "kissat_preprocess" preprocessSpec)
    (hSearch : Γ.Has "kissat_search" searchSpec)
    (hExtend : Γ.Has "kissat_extend" extendSpec)
    (hCheck : Γ.Has "kissat_check_model" kissatCheckModelSpec) :
    ∀ xs m Q X, solveBytesSeededSpec xs m Q X →
      Func.wp Γ kissat_solve_bytes_seeded_body xs m Q X :=
  kissat_solve_bytes_seeded_wp_framed Γ (fun _ _ _ => True) (fun _ _ _ _ _ h => h)
    (hInit.of_le initWorkspaceSpecWith_true_of_spec)
    (fun Pad => hParseBody.of_le (parseDimacsBodySpecWith_of_spec
      (extraArrFrame_ok (fun _ _ _ _ _ h => h) preprocessArrs Pad)))
    (fun Pad => hPrep.of_le (preprocessSpecWith_of_spec
      (extraArrFrame_ok (fun _ _ _ _ _ h => h) preprocessArrs Pad)))
    (fun Pad => hSearch.of_le (searchSpecWith_of_spec
      (extraArrFrame_ok (fun _ _ _ _ _ h => h) searchArrs Pad)))
    hExtend hCheck

end LeanQbe.T.Examples.Kissat.Proofs.Search
