/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.BoundaryCore
public import LeanQbe.T.Examples.Kissat.DetReloc.InitScalarBridge
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_tiers_init
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Det.BoundaryTactics
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Kissat End-to-End Boundary Determinism (`Kissat.DetReloc.Boundary`)

Completes Theorem B PR-3a atop `BoundaryCore` and `InitScalarBridge`:
- `same_placement_scalar_eq`: single-placement invariance for `wInit` vs `canonWorkInit ρ wInit`
- `kissat_solve_bytes_reloc`: pairwise placement invariance (incl. `wlen < 3456` returning `0#64`)
- `kissat_solve_bytes_reloc_indep_of_ext0`: Bitblast `[0, 2304)` overlay corollary

Zero `Kissat.Proof.*` imports (`module`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Det.BoundaryKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full

/-! ## 1. Arithmetic, BitVec & Workspace Init Helpers -/

private theorem pow64_lt_3456 : 3456 < 2 ^ 64 := by decide

private theorem le_2304_of_3456 {n : Nat} (h : 3456 ≤ n) : 2304 ≤ n :=
  Nat.le_trans (by decide) h

private theorem add_lt_of_le {a b c d : Nat} (h : a + c < d) (hle : b ≤ c) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hle a) h

private theorem snd_lt_of_add_lt {a b c : Nat} (h : a + b < c) : b < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_left b a) h

private theorem ofNat64_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem workPtr_add_2304_toNat {w : BitVec 64} {n : Nat}
    (hfit : w.toNat + n < 2 ^ 64) (h3456 : 3456 ≤ n) :
    (w + 2304#64).toNat = w.toNat + 2304 := by
  rw [BitVec.toNat_add, show (2304#64 : BitVec 64).toNat = 2304 from rfl,
    Nat.mod_eq_of_lt (add_lt_of_le hfit (le_2304_of_3456 h3456))]

private theorem workPtr_add_2304_ne_zero {w : BitVec 64} {n : Nat}
    (hfit : w.toNat + n < 2 ^ 64) (h3456 : 3456 ≤ n) :
    w + 2304#64 ≠ 0#64 := fun h0 => by
  have hnat := congrArg BitVec.toNat h0
  rw [workPtr_add_2304_toNat hfit h3456, show (0#64 : BitVec 64).toNat = 0 from rfl] at hnat
  exact Nat.ne_of_gt (Nat.add_pos_right w.toNat (by decide)) hnat

private theorem hdr_add_1152_toNat {w : BitVec 64} {n : Nat}
    (hfit : w.toNat + n < 2 ^ 64) (h3456 : 3456 ≤ n) :
    (w + 2304#64 + 1152#64).toNat = w.toNat + 3456 := by
  rw [BitVec.toNat_add, workPtr_add_2304_toNat hfit h3456,
    show (1152#64 : BitVec 64).toNat = 1152 from rfl, Nat.add_assoc,
    Nat.mod_eq_of_lt (add_lt_of_le hfit h3456)]

private theorem hdr_add_1152_fit {w : BitVec 64} {n : Nat}
    (hfit : w.toNat + n < 2 ^ 64) (h3456 : 3456 ≤ n) :
    (w + 2304#64).toNat + 1152 < 2 ^ 64 := by
  rw [workPtr_add_2304_toNat hfit h3456, Nat.add_assoc]
  exact add_lt_of_le hfit h3456

private theorem tail_fit_of_work_fit {w : BitVec 64} {n : Nat}
    (hfit : w.toNat + n < 2 ^ 64) (h3456 : 3456 ≤ n) :
    (w + 2304#64).toNat + (n - 2304) < 2 ^ 64 := by
  rw [workPtr_add_2304_toNat hfit h3456, Nat.add_assoc,
    Nat.add_sub_of_le (le_2304_of_3456 h3456)]
  exact hfit

private theorem bv64_sub_2304 {wlen : Nat} (hwlt : wlen < 2 ^ 64) (hw3456 : 3456 ≤ wlen) :
    BitVec.ofNat 64 wlen - (2304 : BitVec 64) = BitVec.ofNat 64 (wlen - 2304) := by
  apply BitVec.eq_of_toNat_eq
  have h2304le : (2304 : BitVec 64) ≤ BitVec.ofNat 64 wlen := by
    rw [BitVec.le_def, show (2304 : BitVec 64).toNat = 2304 from rfl, ofNat64_toNat hwlt]
    exact le_2304_of_3456 hw3456
  rw [BitVec.toNat_sub_of_le h2304le, show (2304 : BitVec 64).toNat = 2304 from rfl,
    ofNat64_toNat hwlt, ofNat64_toNat (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hwlt)]

private theorem disjointBytes_sub {a b b' : BitVec 64} {la lb lb' off : Nat}
    (hdj : DisjointBytes a la b lb) (hlb : 0 < lb)
    (hb' : b'.toNat = b.toNat + off) (hsub : off + lb' ≤ lb) :
    DisjointBytes a la b' lb' := by
  rcases hdj with h | h | h | h
  · exact .inl h
  · exact absurd h (Nat.ne_of_gt hlb)
  · exact .inr (.inr (.inl (hb' ▸ Nat.le_trans h (Nat.le_add_right _ _))))
  · exact .inr (.inr (.inr (by
      rw [hb', Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left hsub b.toNat) h)))

private theorem isKissatScalarOff_lt2304 {i : Nat} (hi : i < 2304) :
    isKissatScalarOff i = true := by
  dsimp only [isKissatScalarOff]
  rw [Bool.and_eq_false_iff.mpr (.inl (decide_eq_false (Nat.not_le.mpr hi)))]
  rfl

private theorem isKissatScalarOff_ge3456 {i : Nat} (hi : 3456 ≤ i) :
    isKissatScalarOff i = true := by
  dsimp only [isKissatScalarOff]
  rw [Bool.and_eq_false_iff.mpr (.inr (decide_eq_false (Nat.not_lt.mpr hi)))]
  rfl

private theorem not_mem_fullHdrDataPtrQs_of_scalar {off : Nat}
    (hge : 2304 ≤ off) (hlt : off < 3456) (hsc : isKissatScalarOff off = true) :
    (off - 2304) / 8 ∉ fullHdrDataPtrQs := by
  dsimp only [isKissatScalarOff] at hsc
  rw [decide_eq_true hge, decide_eq_true hlt, Bool.and_self] at hsc
  change (!kissatHdrPtrSlots.contains ((off - 2304) / 8)) = true at hsc
  intro hm41
  have hqs : kissatHdrPtrSlots = 2 :: fullHdrDataPtrQs := by decide
  have hc : kissatHdrPtrSlots.contains ((off - 2304) / 8) = true := by
    rw [List.contains_iff_mem, hqs]; exact List.mem_cons_of_mem _ hm41
  rw [hc] at hsc; exact Bool.false_ne_true hsc

private theorem take1152_append_drop3456 (xs : List UInt8) :
    (xs.drop 2304).take 1152 ++ xs.drop 3456 = xs.drop 2304 := by
  have h := List.take_append_drop 1152 (xs.drop 2304)
  rw [List.drop_drop] at h; exact h

private theorem sep_rot_r {P Q R : Mem 64 → Prop} : (P ⋆ (Q ⋆ R)) = ((P ⋆ R) ⋆ Q) := by
  rw [sep_comm Q R, ← sep_assoc]

private theorem sep_swap_r {P Q R : Mem 64 → Prop} : ((P ⋆ Q) ⋆ R) = ((P ⋆ R) ⋆ Q) := by
  rw [sep_assoc, sep_comm Q R, ← sep_assoc]

private theorem sep_pull_mid {P Q R : Mem 64 → Prop} : (P ⋆ Q ⋆ R ⋆ emp) = (Q ⋆ (P ⋆ R)) := by
  rw [sep_emp, sep_comm P Q, sep_assoc]

private theorem sep_ins_mid {P Q R : Mem 64 → Prop} : (Q ⋆ (P ⋆ R)) = ((P ⋆ Q) ⋆ R) := by
  rw [← sep_assoc, sep_comm Q P]

private theorem sep_repack4 {A B C D : Mem 64 → Prop} :
    (((A ⋆ B) ⋆ C) ⋆ D) = (A ⋆ ((D ⋆ B) ⋆ C)) := by
  rw [sep_assoc A, sep_assoc A, sep_comm _ D, ← sep_assoc D]

private theorem canonWorkInit_take_2304 (ρ : Placement) (w : List UInt8) :
    (canonWorkInit ρ w).take 2304 = w.take 2304 := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < 2304
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi]
    exact canonWorkInit_scalar ρ w (isKissatScalarOff_lt2304 hi)
  · have hge : 2304 ≤ i := Nat.le_of_not_lt hi
    have hnone : ∀ xs : List UInt8, (xs.take 2304).length ≤ i := fun xs =>
      List.length_take.symm ▸ Nat.le_trans (Nat.min_le_left _ _) hge
    rw [List.getElem?_eq_none (hnone _), List.getElem?_eq_none (hnone _)]

private theorem split_work_ext {inPtr workPtr : BitVec 64} {cnfBytes w ext tail : List UInt8}
    {wlen : Nat} (hfit_c : inPtr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w : workPtr.toNat + wlen < 2 ^ 64)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen)
    (hwl : w.length = wlen) (he_l : ext.length = 2304)
    (hwe : w.take 2304 = ext) (hwt : w.drop 2304 = tail) :
    (cnfBytes.At inPtr).union (w.At workPtr) =
      ((cnfBytes.At inPtr).union (tail.At (workPtr + 2304#64))).union (ext.At workPtr) ∧
    ((cnfBytes.At inPtr).union (tail.At (workPtr + 2304#64))).inter (ext.At workPtr) = ∅ := by
  have happ : ext ++ tail = w := hwe ▸ hwt ▸ List.take_append_drop 2304 w
  have htl : ext.length + tail.length = w.length := by rw [← happ, List.length_append]
  have hw_sep : bytes workPtr w = (bytes workPtr ext ⋆ bytes (workPtr + 2304#64) tail) := by
    rw [← happ]
    exact bytes_append_sep_mem he_l rfl (by rw [htl, hwl]; exact hfit_w)
  have hdj_cw : (cnfBytes.At inPtr).inter (w.At workPtr) = ∅ :=
    bytes_At_inter_empty hfit_c (hwl ▸ hfit_w) (hwl ▸ hdj)
  have hm_w : (bytes inPtr cnfBytes ⋆ (bytes workPtr ext ⋆ bytes (workPtr + 2304#64) tail))
      ((cnfBytes.At inPtr).union (w.At workPtr)) := by
    rw [← hw_sep]; exact sep_iff.mpr ⟨_, _, rfl, hdj_cw, rfl, rfl⟩
  rw [sep_rot_r] at hm_w
  rcases sep_iff.mp hm_w with ⟨ma, _, hu, hdj_ab, hma, rfl⟩
  rcases sep_iff.mp hma with ⟨_, _, hu_a, _, rfl, rfl⟩
  rw [← hu_a] at hu hdj_ab; exact ⟨hu.symm, hdj_ab⟩

private theorem initWorkspace_wp_core
    {env : Env} {inPtr inEnd workPtr wlenBv fuel : BitVec 64}
    (hlt_av : wlenBv.ult 3456 = false)
    (hlt_ov : ((18446744073709551615 : BitVec 64) - wlenBv).ult workPtr = false)
    {m_in m_out m_fin : Mem 64} {r_is : Bool} {ret : BitVec 64} {Q : Post [i64]}
    (his : env "kissat_init_state" [i64, i64, i64, i64, i64] [.bool]
      (inPtr, inEnd, workPtr + 2304#64, wlenBv - 2304#64, fuel, ()) m_in
      (fun r m' => r = (r_is, ()) ∧ m' = m_out) (fun _ _ _ _ => False))
    (hcont : if r_is then
        ret = workPtr + 2304#64 ∧
        env "kissat_tiers_init" [i64] [] (workPtr + 2304#64, ()) m_out
          (fun _ m'' => m'' = m_fin) (fun _ _ _ _ => False)
      else ret = 0#64 ∧ m_fin = m_out)
    (hq : Q (ret, PUnit.unit) m_fin) :
    Func.wp env Src.Internal.kissat_init_workspace_body
      (inPtr, inEnd, workPtr, wlenBv, fuel, ()) m_in Q (fun _ _ _ _ => False) := by
  dsimp only [Func.wp, Src.Internal.kissat_init_workspace_body]
  fsteps_straight
  refine jnz_false hlt_av ?_
  fsteps_straight
  refine jnz_false hlt_ov ?_
  fsteps_straight
  refine ⟨_, _, his, ?_, fun _ _ _ _ h => h⟩
  rintro r m' ⟨rfl, rfl⟩
  cases r_is with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hcont
    rcases hcont with ⟨rfl, rfl⟩; fguard; fsteps_straight; exact hq
  | true =>
    simp only [ite_true] at hcont
    rcases hcont with ⟨rfl, hti⟩; fguard; fsteps_straight
    refine ⟨_, _, hti, ?_, fun _ _ _ _ h => h⟩
    rintro _ m'' rfl; fsteps_straight; exact hq

private theorem initWorkspace_step_of_initState
    {inPtr workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen) (hw3456 : 3456 ≤ wlen)
    {m_in m_out m_fin : Mem 64} {r_is : Bool} {ret : BitVec 64} {f_is : Nat}
    (hris : interpFn kissatModule f_is fnInitState
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wlen - 2304), fuel, ()) m_in =
      .ok (r_is, ()) m_out)
    (hcont : if r_is then
        ret = workPtr + 2304#64 ∧
        ∃ f_ti, interpFn kissatModule f_ti Src.Tiers.fns[0] (workPtr + 2304#64, ()) m_out =
          .ok () m_fin
      else ret = 0#64 ∧ m_fin = m_out) :
    ∃ f_iw, interpFn kissatModule f_iw fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ())
      m_in = .ok (ret, ()) m_fin := by
  have hwlt : wlen < 2 ^ 64 := snd_lt_of_add_lt hbuf.work_fit
  have hsub := bv64_sub_2304 hwlt hw3456
  rw [← hsub] at hris
  have hwp_iw := initWorkspace_wp_core
    (Q := fun (r : Tup Val [i64]) m' => r = (ret, PUnit.unit) ∧ m' = m_fin)
    (bv64_ult_const_false hwlt pow64_lt_3456 hw3456)
    (bv64_ult_sub_allOnes_false (BitVec.ofNat 64 wlen) workPtr
      (by rw [ofNat64_toNat hwlt, Nat.add_comm]; exact hbuf.work_fit))
    (runEnv_call_intro (P := fun r m' => r = (r_is, ()) ∧ m' = m_out)
      fnInitState_mem hris ⟨rfl, rfl⟩)
    (by
      cases r_is with
      | false => exact hcont
      | true =>
        simp only [ite_true] at hcont ⊢
        rcases hcont with ⟨hr, f_ti, hti⟩
        exact ⟨hr, runEnv_call_intro (P := fun _ m'' => m'' = m_fin) fnMem_tiers0 hti rfl⟩)
    ⟨rfl, rfl⟩
  obtain ⟨f_iw, r_iw, m_iw, hiw_run, hok⟩ :=
    interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnInitWorkspace_mem hwp_iw
  rw [hok.1, hok.2] at hiw_run; exact ⟨f_iw, hiw_run⟩

private theorem initState_wp_core
    {env : Env} {a0 a1 a2 a3 a4 : BitVec 64} {m_in m_out : Mem 64} {r_is : Bool} {Q : Post [.bool]}
    (hisi : env "kissat_init_state_impl" [i64, i64, i64, i64, i64] [.bool]
      (a0, a1, a2, a3, a4, ()) m_in
      (fun r m' => r = (r_is, ()) ∧ m' = m_out) (fun _ _ _ _ => False))
    (hq : Q (r_is, ()) m_out) :
    Func.wp env Src.Internal.kissat_init_state_body (a0, a1, a2, a3, a4, ()) m_in Q
      (fun _ _ _ _ => False) := by
  dsimp only [Func.wp, Src.Internal.kissat_init_state_body]
  fsteps_straight
  refine ⟨_, _, hisi, ?_, fun _ _ _ _ h => h⟩
  rintro r m' ⟨rfl, rfl⟩; fsteps_straight; exact hq

private theorem run_initState_of_initStateImpl
    {a0 a1 a2 a3 a4 : BitVec 64} {m_in m_out : Mem 64} {r_is : Bool} {f_isi : Nat}
    (hisi : interpFn kissatModule f_isi fnInitStateImpl (a0, a1, a2, a3, a4, ()) m_in =
      .ok (r_is, ()) m_out) :
    ∃ f_is, interpFn kissatModule f_is fnInitState (a0, a1, a2, a3, a4, ()) m_in =
      .ok (r_is, ()) m_out := by
  have hwp_is := initState_wp_core
    (Q := fun r m' => r = (r_is, ()) ∧ m' = m_out)
    (runEnv_call_intro (P := fun r m' => r = (r_is, ()) ∧ m' = m_out)
      fnMem_initStateImpl' hisi ⟨rfl, rfl⟩)
    ⟨rfl, rfl⟩
  obtain ⟨f_is, r_out, m_out', hrun_out, hok_out⟩ :=
    interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnInitState_mem hwp_is
  rw [hok_out.1, hok_out.2] at hrun_out; exact ⟨f_is, hrun_out⟩

private theorem run_tiers_init_of_hdr
    {workPtr : BitVec 64} {hd : FullHdr} {ext : List UInt8} {m_ext m_rest : Mem 64}
    (he_len : ext.length = 2304) (hm_ext : Eq (ext.At workPtr) m_ext)
    (hm_full : (Eq (hd.At (workPtr + 2304#64)) ⋆ Eq m_rest)
      ((hd.At (workPtr + 2304#64)).union m_rest))
    (hdj_e : ((hd.At (workPtr + 2304#64)).union m_rest).inter m_ext = ∅) :
    ∃ m_pt f_ti, interpFn kissatModule f_ti Src.Tiers.fns[0] (workPtr + 2304#64, ())
      (((hd.At (workPtr + 2304#64)).union m_rest).union m_ext) = .ok () m_pt := by
  let hdr_addr := workPtr + 2304#64
  have heq_base : hdr_addr - 2304#64 = workPtr := BitVec.add_sub_cancel workPtr 2304#64
  obtain ⟨ew, hew_len, hew⟩ := region_to_array64 288 (by decide) ⟨ext, he_len, hm_ext.symm⟩
  have hsep_in : (Eq (hd.At hdr_addr) ⋆ array64 (hdr_addr - 2304#64) ew ⋆ Eq m_rest)
      (((hd.At hdr_addr).union m_rest).union m_ext) := by
    rw [heq_base]
    have hs1 : ((Eq (hd.At hdr_addr) ⋆ Eq m_rest) ⋆ array64 workPtr ew)
        (((hd.At hdr_addr).union m_rest).union m_ext) :=
      sep_iff.mpr ⟨_, _, rfl, hdj_e, hm_full, hew⟩
    rwa [sep_swap_r] at hs1
  let rf : Mem 64 → Prop :=
    bytes hdr_addr ((Spec.FullHdr.toBytes hd).take 560) ⋆
    bytes (hdr_addr + 568#64) ((Spec.FullHdr.toBytes hd).drop 568) ⋆ Eq m_rest
  have hwm : (wmMem false hdr_addr hd.switched ew ⋆ rf)
      (((hd.At hdr_addr).union m_rest).union m_ext) :=
    (congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hdr_addr ew (Eq m_rest)) _).mp hsep_in
  have hwp_ti : fullEnv "kissat_tiers_init" [i64] [] (hdr_addr, ())
      (((hd.At hdr_addr).union m_rest).union m_ext) (fun _ _ => True) (fun _ _ _ _ => False) :=
    fullEnv_has_tiers_init _ _ _ _ ⟨hd.switched, ew, rf, hew_len, hwm, fun _ _ => trivial⟩
  obtain ⟨_, f_ti, hrun_ti⟩ := detOutcome_spec full_moduleOk rfl fnMem_tiers0 hwp_ti
  exact ⟨_, f_ti, hrun_ti⟩

private theorem initState_tail_spec
    {inPtr workPtr fuel : BitVec 64} {cnfBytes tail : List UInt8} {wlen : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen)
    (hw3456 : 3456 ≤ wlen) (htail_len : tail.length = wlen - 2304) :
    let hdr_addr := workPtr + 2304#64
    let mTail := (cnfBytes.At inPtr).union (tail.At hdr_addr)
    ∃ f_is r_is mTail',
      interpFn kissatModule f_is fnInitState
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
          hdr_addr, BitVec.ofNat 64 (wlen - 2304), fuel, ()) mTail =
        .ok (r_is, ()) mTail' ∧
      (r_is = true → ∀ ext : List UInt8, ext.length = 2304 →
        mTail'.inter (ext.At workPtr) = ∅ →
        ∃ m_pt f_ti, interpFn kissatModule f_ti Src.Tiers.fns[0] (hdr_addr, ())
          (mTail'.union (ext.At workPtr)) = .ok () m_pt) := by
  intro hdr_addr mTail
  have hfit_c := hbuf.in_fit; have hfit_w := hbuf.work_fit
  have hhdr_nat := workPtr_add_2304_toNat hfit_w hw3456
  have hav_lt : wlen - 2304 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (snd_lt_of_add_lt hfit_w)
  have hav_toNat : (BitVec.ofNat 64 (wlen - 2304)).toNat = wlen - 2304 := ofNat64_toNat hav_lt
  have hdj_ct : (cnfBytes.At inPtr).inter (tail.At hdr_addr) = ∅ :=
    bytes_At_inter_empty hfit_c (htail_len.symm ▸ tail_fit_of_work_fit hfit_w hw3456)
      (htail_len.symm ▸ disjointBytes_sub hdj (Nat.lt_of_lt_of_le (by decide) hw3456)
        hhdr_nat (Nat.le_of_eq (Nat.add_sub_of_le (le_2304_of_3456 hw3456))))
  have hmTail_sep : (bytes inPtr cnfBytes ⋆
      region hdr_addr (BitVec.ofNat 64 (wlen - 2304)).toNat ⋆ emp) mTail := by
    rw [sep_emp, hav_toNat]
    exact sep_iff.mpr ⟨_, _, rfl, hdj_ct, rfl, ⟨tail, htail_len, rfl⟩⟩
  let Q_is : Post [.bool] := fun ok m' =>
    if ok.1 then
      ∃ (hd : FullHdr)
        (a : Spec.Internal.InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
          hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
        (j : Nat) (rest : List UInt8),
        Spec.Internal.InitStateHdrOk hd hdr_addr (wlen - 2304) inPtr cnfBytes j rest fuel ∧
        (bytes inPtr cnfBytes ⋆ Eq (hd.At hdr_addr) ⋆
          Spec.Internal.initStateArrsMem hd (wlen - 2304) a ⋆ emp) m'
    else True
  have hwp_is : fullEnv "kissat_init_state" [i64, i64, i64, i64, i64] [.bool]
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, hdr_addr,
        BitVec.ofNat 64 (wlen - 2304), fuel, ()) mTail Q_is (fun _ _ _ _ => False) :=
    fullEnv_has_init_state _ _ _ _
      ⟨cnfBytes, emp, rfl, hfit_c,
        by rw [hav_toNat]; exact tail_fit_of_work_fit hfit_w hw3456,
        by rw [hav_toNat]; exact Nat.le_sub_of_add_le hw3456, hmTail_sep,
        fun _ _ _ => trivial,
        fun hd a j rest _ hsOk hm' => by
          dsimp only [Q_is]; rw [hav_toNat] at hsOk hm'; exact ⟨hd, a, j, rest, hsOk, hm'⟩⟩
  obtain ⟨hq_is, f_is, hrun_is⟩ := detOutcome_spec full_moduleOk rfl fnInitState_mem hwp_is
  let res := detOutcome kissatModule fnInitState
    (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, hdr_addr,
      BitVec.ofNat 64 (wlen - 2304), fuel, ()) mTail
  refine ⟨f_is, res.1.1, res.2, hrun_is, fun htrue ext he_len hdj_e => ?_⟩
  change Q_is res.1 res.2 at hq_is
  dsimp only [Q_is] at hq_is
  rw [htrue] at hq_is
  simp only [ite_true] at hq_is
  obtain ⟨hd, a, _, _, _, hm_tail'⟩ := hq_is
  rw [sep_pull_mid] at hm_tail'
  obtain ⟨m_rest, hm_rest_eq, hdj_rest, _⟩ := sep_eq_eq_l hm_tail'
  have hm_split : (Eq (hd.At hdr_addr) ⋆ Eq m_rest) ((hd.At hdr_addr).union m_rest) :=
    sep_iff.mpr ⟨_, _, rfl, hdj_rest, rfl, rfl⟩
  rw [hm_rest_eq] at hdj_e
  obtain ⟨m_pt, f_ti, hti⟩ := run_tiers_init_of_hdr he_len rfl hm_split hdj_e
  rw [← hm_rest_eq] at hti
  exact ⟨m_pt, f_ti, hti⟩

private theorem scalar_fail_sub2_eq
    {inPtr workPtr : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (hw3456 : 3456 ≤ wInit.length)
    {d' : KissatDimacs} {bs1' bs2' : List UInt8} {mTail₁' mTail₂' : Mem 64}
    (hbs1' : bs1'.length = 1152) (hbs2' : bs2'.length = 1152)
    (hscal_bs : ∀ q, 4 ≤ q → q < 144 → q ∉ fullHdrDataPtrQs →
      (bs1'.drop (8 * q)).take 8 = (bs2'.drop (8 * q)).take 8)
    (hm1 : (bytes inPtr cnfBytes ⋆ Eq (d'.At (workPtr + 2304#64)) ⋆
      Eq (hdrRangeMem (workPtr + 2304#64) bs1' 4 140 false) ⋆
      Eq (hdrRangeMem (workPtr + 2304#64) bs1' 4 140 true) ⋆
      Eq ((wInit.drop 3456).At (workPtr + 2304#64 + 1152#64))) mTail₁')
    (hm2 : (bytes inPtr cnfBytes ⋆ Eq (d'.At (workPtr + 2304#64)) ⋆
      Eq (hdrRangeMem (workPtr + 2304#64) bs2' 4 140 false) ⋆
      Eq (hdrRangeMem (workPtr + 2304#64) bs2' 4 140 true) ⋆
      Eq ((wInit.drop 3456).At (workPtr + 2304#64 + 1152#64))) mTail₂') :
    let ρ := placementOfBuffers inPtr workPtr cnfBytes.length wInit.length
    let ext := wInit.take 2304
    let m₁ := mTail₁'.union (ext.At workPtr)
    let m₂ := mTail₂'.union ((canonWorkInit ρ wInit |>.take 2304).At workPtr)
    ∃ wOut₁ wOut₂ : List UInt8,
      wOut₁.length = wInit.length ∧ wOut₂.length = wInit.length ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₁) m₁ ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂) m₂ ∧
      kissatScalarBytesEq wOut₁ wOut₂ := by
  intro ρ ext m₁ m₂
  have hfit_c := hbuf.in_fit; have hfit_w := hbuf.work_fit
  let hdr_addr := workPtr + 2304#64
  let tail := wInit.drop 3456
  have he_eq : (canonWorkInit ρ wInit).take 2304 = ext := canonWorkInit_take_2304 ρ wInit
  have he_len : ext.length = 2304 := List.length_take_of_le (le_2304_of_3456 hw3456)
  have htail_len : tail.length = wInit.length - 3456 := List.length_drop
  have hh_nat := workPtr_add_2304_toNat hfit_w hw3456
  have hfit_h1152 := hdr_add_1152_fit hfit_w hw3456
  have htail_nat := hdr_add_1152_toNat hfit_w hw3456
  have hfit_ext : workPtr.toNat + ext.length < 2 ^ 64 :=
    he_len.symm ▸ add_lt_of_le hfit_w (le_2304_of_3456 hw3456)
  have pack_hdr : ∀ {bs : List UInt8} {m : Mem 64},
      (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr) ⋆
        Eq (hdrRangeMem hdr_addr bs 4 140 false) ⋆ Eq (hdrRangeMem hdr_addr bs 4 140 true) ⋆
        Eq (tail.At (hdr_addr + 1152#64))) m →
      ∃ m_h, (Eq (d'.At hdr_addr) ⋆ Eq (hdrRangeMem hdr_addr bs 4 140 false) ⋆
        Eq (hdrRangeMem hdr_addr bs 4 140 true)) m_h ∧
        (bytes inPtr cnfBytes ⋆ Eq m_h ⋆ Eq (tail.At (hdr_addr + 1152#64))) m := by
    intro bs m hm
    have hs := sep_pack_hdr_tail hm
    rcases sep_iff.mp hs with ⟨ma, mb, hu, hdj_ab, hma, hmb⟩
    refine ⟨ma, hma, ?_⟩
    have hm' : (Eq ma ⋆ (bytes inPtr cnfBytes ⋆ Eq (tail.At (hdr_addr + 1152#64)))) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj_ab, rfl, hmb⟩
    rwa [sep_ins_mid] at hm'
  obtain ⟨m_h1, hmh1_sep, hm1_re⟩ := pack_hdr hm1
  obtain ⟨m_h2, hmh2_sep, hm2_re⟩ := pack_hdr hm2
  have hfit_h1152_le : hdr_addr.toNat + 1152 ≤ 2 ^ 64 := Nat.le_of_lt hfit_h1152
  obtain ⟨hd1, hd1_d, hd1_non41, hm_hd1⟩ := fullHdr_of_dimacs_range hbs1' hfit_h1152_le hmh1_sep
  obtain ⟨hd2, hd2_d, hd2_non41, hm_hd2⟩ := fullHdr_of_dimacs_range hbs2' hfit_h1152_le hmh2_sep
  have hcombine : ∀ {hd : FullHdr} {m_tail m_h : Mem 64},
      Eq (hd.At hdr_addr) m_h →
      (bytes inPtr cnfBytes ⋆ Eq m_h ⋆ Eq (tail.At (hdr_addr + 1152#64))) m_tail →
      (bytes inPtr cnfBytes ⋆ bytes workPtr (ext ++ hd.toBytes ++ tail))
        (m_tail.union (ext.At workPtr)) := by
    intro hd m_tail m_h hh hm_t
    have hhd_len : hd.toBytes.length = 1152 := FullHdr.toBytes_length hd
    have hm_t' : (bytes inPtr cnfBytes ⋆ bytes hdr_addr hd.toBytes ⋆
        bytes (hdr_addr + 1152#64) tail) m_tail := by
      rw [hh.symm] at hm_t; exact hm_t
    have hdj_te : m_tail.inter (ext.At workPtr) = ∅ := by
      have hdj_cw : (cnfBytes.At inPtr).inter (ext.At workPtr) = ∅ :=
        bytes_At_inter_empty hfit_c hfit_ext
          (disjointBytes_sub hdj (Nat.lt_of_lt_of_le (by decide) hw3456)
            (Nat.add_zero _).symm (by rw [Nat.zero_add, he_len]; exact le_2304_of_3456 hw3456))
      have hdj_he : ((hd.toBytes).At hdr_addr).inter (ext.At workPtr) = ∅ :=
        bytes_At_inter_empty (hhd_len.symm ▸ hfit_h1152) hfit_ext
          (.inr (.inr (.inr (by rw [hh_nat, he_len]; exact Nat.le_refl _))))
      have hdj_le : (tail.At (hdr_addr + 1152#64)).inter (ext.At workPtr) = ∅ :=
        bytes_At_inter_empty
          (by rw [htail_nat, htail_len, Nat.add_assoc, Nat.add_sub_of_le hw3456]; exact hfit_w)
          hfit_ext
          (.inr (.inr (.inr (by rw [htail_nat, he_len]; exact Nat.add_le_add_left (by decide) _))))
      rw [eq_empty_iff_forall_not_mem]; intro a ha
      rw [inter_eq, mem_inter_iff] at ha
      rcases sep_iff.mp hm_t' with ⟨mab, mc, hu, _, hmab, hmc⟩
      rcases sep_iff.mp hmab with ⟨ma, mb, hu_ab, _, hma, hmb⟩
      rw [← hu, union_eq, mem_union_iff, ← hu_ab, union_eq, mem_union_iff] at ha
      rcases ha.1 with (ha_c | ha_b) | ha_l
      · exact eq_empty_iff_forall_not_mem.mp hdj_cw a
          (by rw [inter_eq, mem_inter_iff]; exact ⟨hma ▸ ha_c, ha.2⟩)
      · exact eq_empty_iff_forall_not_mem.mp hdj_he a
          (by rw [inter_eq, mem_inter_iff]; exact ⟨hmb ▸ ha_b, ha.2⟩)
      · exact eq_empty_iff_forall_not_mem.mp hdj_le a
          (by rw [inter_eq, mem_inter_iff]; exact ⟨hmc ▸ ha_l, ha.2⟩)
    have hm_all : ((bytes inPtr cnfBytes ⋆ bytes hdr_addr hd.toBytes ⋆
        bytes (hdr_addr + 1152#64) tail) ⋆ bytes workPtr ext) (m_tail.union (ext.At workPtr)) :=
      sep_iff.mpr ⟨_, _, rfl, hdj_te, hm_t', rfl⟩
    have happ1 : bytes workPtr (ext ++ hd.toBytes) =
        (bytes workPtr ext ⋆ bytes hdr_addr hd.toBytes) :=
      bytes_append_sep_mem he_len rfl
        (by rw [he_len, hhd_len]; exact add_lt_of_le hfit_w hw3456)
    have happ2 : bytes workPtr ((ext ++ hd.toBytes) ++ tail) =
        (bytes workPtr (ext ++ hd.toBytes) ⋆ bytes (hdr_addr + 1152#64) tail) := by
      have hsep := Mem.At_append_sep (ext ++ hd.toBytes) tail workPtr
        (by
          rw [List.length_append, he_len, hhd_len, htail_len, Nat.add_sub_of_le hw3456]
          exact Nat.le_of_lt (snd_lt_of_add_lt hfit_w))
      have ha_eq : workPtr + BitVec.ofNat 64 (ext ++ hd.toBytes).length = hdr_addr + 1152#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [List.length_append, he_len, hhd_len, BitVec.toNat_add,
          show (BitVec.ofNat 64 (2304 + 1152)).toNat = 3456 from rfl,
          Nat.mod_eq_of_lt (add_lt_of_le hfit_w hw3456), htail_nat]
      rwa [ha_eq] at hsep
    rw [sep_repack4, ← happ1, ← happ2] at hm_all
    exact hm_all
  let wOut₁ := ext ++ hd1.toBytes ++ tail
  let wOut₂ := ext ++ hd2.toBytes ++ tail
  have hm1_out := hcombine hm_hd1 hm1_re
  have hm2_out : (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂) m₂ := by
    dsimp only [m₂]; rw [he_eq]; exact hcombine hm_hd2 hm2_re
  have hl1 : wOut₁.length = wInit.length := by
    rw [List.length_append, List.length_append, he_len, FullHdr.toBytes_length, htail_len]
    exact Nat.add_sub_of_le hw3456
  have hl2 : wOut₂.length = wInit.length := by
    rw [List.length_append, List.length_append, he_len, FullHdr.toBytes_length, htail_len]
    exact Nat.add_sub_of_le hw3456
  have hehd1 : (ext ++ hd1.toBytes).length = 3456 := by
    rw [List.length_append, he_len, FullHdr.toBytes_length]
  have hehd2 : (ext ++ hd2.toBytes).length = 3456 := by
    rw [List.length_append, he_len, FullHdr.toBytes_length]
  refine ⟨wOut₁, wOut₂, hl1, hl2, hm1_out, hm2_out, hl1.trans hl2.symm, fun off _ hsc => ?_⟩
  by_cases hlt2304 : off < 2304
  · have hlt3456 : off < 3456 := Nat.lt_trans hlt2304 (by decide)
    rw [List.getElem?_append_left (hehd1.symm ▸ hlt3456),
      List.getElem?_append_left (he_len.symm ▸ hlt2304),
      List.getElem?_append_left (hehd2.symm ▸ hlt3456),
      List.getElem?_append_left (he_len.symm ▸ hlt2304)]
  · by_cases hlt3456 : off < 3456
    · have hge2304 : 2304 ≤ off := Nat.le_of_not_lt hlt2304
      let q := (off - 2304) / 8
      let k := (off - 2304) % 8
      have hqk : 8 * q + k = off - 2304 := Nat.div_add_mod (off - 2304) 8
      have hq144 : q < 144 :=
        Nat.div_lt_of_lt_mul (Nat.sub_lt_left_of_lt_add hge2304 hlt3456)
      have hk8 : k < 8 := Nat.mod_lt _ (by decide)
      have hnot41 : q ∉ fullHdrDataPtrQs :=
        not_mem_fullHdrDataPtrQs_of_scalar hge2304 hlt3456 hsc
      have hslice_hd : (hd1.toBytes.drop (8 * q)).take 8 = (hd2.toBytes.drop (8 * q)).take 8 := by
        rw [hd1_non41 q hq144 hnot41, hd2_non41 q hq144 hnot41]
        by_cases hq4 : q < 4
        · simp only [hq4, ↓reduceIte]
        · simp only [hq4, ↓reduceIte]
          exact hscal_bs q (Nat.le_of_not_lt hq4) hq144 hnot41
      have hgetk := congrArg (fun xs : List UInt8 => xs[k]?) hslice_hd
      simp only [List.getElem?_take_of_lt hk8, List.getElem?_drop, hqk] at hgetk
      rw [List.getElem?_append_left (hehd1.symm ▸ hlt3456),
        List.getElem?_append_right (he_len.symm ▸ hge2304),
        List.getElem?_append_left (hehd2.symm ▸ hlt3456),
        List.getElem?_append_right (he_len.symm ▸ hge2304), he_len]
      exact hgetk
    · have hge3456 : 3456 ≤ off := Nat.le_of_not_lt hlt3456
      rw [List.getElem?_append_right (hehd1.symm ▸ hge3456),
        List.getElem?_append_right (hehd2.symm ▸ hge3456), hehd1, hehd2]

/-! ## 2. Single-Placement Canonicalization Bridge (`same_placement_scalar_eq`) -/

/-- Replacing `[2304, 3456)` pointer-slot garbage in `wInit` by canonical `0`
(`canonWorkInit ρ wInit`) preserves the return code, preserves `kissat_init_workspace` success,
preserves `cnfBytes` and all scalar output bytes (`kissatScalarBytesEq`), and preserves the exact
post-memory whenever `fuel ≠ 0#64` and `kissat_init_workspace` succeeds. -/
public theorem same_placement_scalar_eq
    {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (hw3456 : 3456 ≤ wInit.length) :
    let ρ := placementOfBuffers inPtr workPtr cnfBytes.length wInit.length
    let m₁ := (cnfBytes.At inPtr).union (wInit.At workPtr)
    let m₂ := (cnfBytes.At inPtr).union ((canonWorkInit ρ wInit).At workPtr)
    let res₁ := detOutcome kissatModule fnSolveBytes
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ()) m₁
    let res₂ := detOutcome kissatModule fnSolveBytes
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ()) m₂
    res₁.1 = res₂.1 ∧
    ((detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr,
          BitVec.ofNat 64 wInit.length, fuel, ()) m₁).1.1 ≠ 0#64 ↔
      (detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr,
          BitVec.ofNat 64 wInit.length, fuel, ()) m₂).1.1 ≠ 0#64) ∧
    ((fuel ≠ 0#64 ∧ (detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr,
          BitVec.ofNat 64 wInit.length, fuel, ()) m₁).1.1 ≠ 0#64) →
      res₁.2 = res₂.2) ∧
    (∃ wOut₁ wOut₂ : List UInt8,
      wOut₁.length = wInit.length ∧ wOut₂.length = wInit.length ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₁) res₁.2 ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂) res₂.2 ∧
      kissatScalarBytesEq wOut₁ wOut₂) := by
  intro ρ m₁ m₂ res₁ res₂
  have hfit_c := hbuf.in_fit; have hfit_w := hbuf.work_fit
  have hw_len_c : (canonWorkInit ρ wInit).length = wInit.length := canonWorkInit_length ρ wInit
  have hdj₁ : (cnfBytes.At inPtr).inter (wInit.At workPtr) = ∅ :=
    bytes_At_inter_empty hfit_c hfit_w hdj
  have hdj₂ : (cnfBytes.At inPtr).inter ((canonWorkInit ρ wInit).At workPtr) = ∅ :=
    bytes_At_inter_empty hfit_c (by rw [hw_len_c]; exact hfit_w) (by rw [hw_len_c]; exact hdj)
  have hV := placementOfBuffers_valid hbuf hdj hw3456
  let ext := wInit.take 2304
  let bs1 := (wInit.drop 2304).take 1152
  let bs2 := ((canonWorkInit ρ wInit).drop 2304).take 1152
  let tail := wInit.drop 3456
  have he_eq : (canonWorkInit ρ wInit).take 2304 = ext := canonWorkInit_take_2304 ρ wInit
  have he_len : ext.length = 2304 := List.length_take_of_le (le_2304_of_3456 hw3456)
  have htail_eq2 : (canonWorkInit ρ wInit).drop 3456 = tail := by
    apply List.ext_getElem?; intro i
    rw [List.getElem?_drop, List.getElem?_drop]
    by_cases hi : 3456 + i < wInit.length
    · exact canonWorkInit_scalar ρ wInit (isKissatScalarOff_ge3456 (Nat.le_add_right 3456 i))
    · have hge : wInit.length ≤ 3456 + i := Nat.le_of_not_lt hi
      rw [List.getElem?_eq_none (hw_len_c.symm ▸ hge), List.getElem?_eq_none hge]
  have hbs_app1 : bs1 ++ tail = wInit.drop 2304 := take1152_append_drop3456 wInit
  have hbs_app2 : bs2 ++ tail = (canonWorkInit ρ wInit).drop 2304 :=
    htail_eq2 ▸ take1152_append_drop3456 (canonWorkInit ρ wInit)
  have hm1_eq := split_work_ext hfit_c hfit_w hdj rfl he_len rfl rfl
  have hm2_eq := split_work_ext hfit_c hfit_w hdj hw_len_c he_len he_eq rfl
  rw [← hbs_app1] at hm1_eq
  rw [← hbs_app2] at hm2_eq
  obtain ⟨r_is, mTail₁', mTail₂', ⟨f1, h1⟩, ⟨f2, h2⟩, hm_cases⟩ :=
    initStateImpl_lockstep_ok_ge (fuel := fuel) hbuf hdj hw3456
  obtain ⟨f_is1, his1⟩ := run_initState_of_initStateImpl h1
  obtain ⟨f_is2, his2⟩ := run_initState_of_initStateImpl h2
  obtain ⟨hdj_1, his1_f⟩ := interpFlat_frame hm1_eq.2 his1
  obtain ⟨_, his2_f⟩ := interpFlat_frame hm2_eq.2 his2
  rw [← hm1_eq.1] at his1_f
  rw [← hm2_eq.1] at his2_f
  have hsc_w : kissatScalarBytesEq wInit (canonWorkInit ρ wInit) :=
    ⟨hw_len_c.symm, fun off _ hsc => (canonWorkInit_scalar ρ wInit hsc).symm⟩
  have hfuel0 : fuel = 0#64 →
      res₁.1 = res₂.1 ∧
      ((fuel ≠ 0#64 ∧ (detOutcome kissatModule fnInitWorkspace
          (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr,
            BitVec.ofNat 64 wInit.length, fuel, ()) m₁).1.1 ≠ 0#64) →
        res₁.2 = res₂.2) ∧
      (∃ wOut₁ wOut₂ : List UInt8,
        wOut₁.length = wInit.length ∧ wOut₂.length = wInit.length ∧
        (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₁) res₁.2 ∧
        (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂) res₂.2 ∧
        kissatScalarBytesEq wOut₁ wOut₂) := by
    intro hfl0; subst hfl0
    have hr1 : res₁ = ((0#64, ()), m₁) := kissat_solve_bytes_fuel0_eq
    have hr2 : res₂ = ((0#64, ()), m₂) := kissat_solve_bytes_fuel0_eq
    exact ⟨by rw [hr1, hr2], fun ⟨hf, _⟩ => absurd rfl hf,
      wInit, canonWorkInit ρ wInit, rfl, hw_len_c,
      by rw [hr1]; exact sep_iff.mpr ⟨_, _, rfl, hdj₁, rfl, rfl⟩,
      by rw [hr2]; exact sep_iff.mpr ⟨_, _, rfl, hdj₂, rfl, rfl⟩, hsc_w⟩
  have hsb2_spec : fuel ≠ 0#64 →
      (∃ f_sb2, interpFn kissatModule f_sb2 fnSolveBytes
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
        m₂ = .ok res₂.1 res₂.2) ∧
      (∃ wOut₂ : List UInt8, wOut₂.length = wInit.length ∧
        (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂) res₂.2) := by
    intro _
    have hm2_sep := solveBytesSpec_mem hw_len_c hfit_c hfit_w hdj
    have hwp₂ : detEnv ρ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
        m₂ (fun _ m' => (bytes inPtr cnfBytes ⋆ region workPtr wInit.length ⋆ emp) m')
        (fun _ _ _ _ => False) :=
      detEnv_has_solve_bytes ρ _ _ _ _
        ⟨cnfBytes, wInit.length, emp, hV, ⟨Nat.le_refl _, Nat.le_refl _⟩,
          rfl, (Nat.add_sub_of_le hw3456).symm, rfl, rfl, rfl,
          hfit_c, hfit_w, hm2_sep, fun _ _ _ _ hm' => hm'⟩
    obtain ⟨hq₂, f_sb2, hrun_sb2⟩ :=
      detOutcome_spec (kissatDetModuleOk ρ) rfl fnSolveBytes_mem hwp₂
    rw [sep_emp, sep_comm] at hq₂
    obtain ⟨wOut₂, hwl, hm⟩ := region_sep_elim hq₂
    exact ⟨⟨f_sb2, hrun_sb2⟩, wOut₂, hwl, by
      change (bytes workPtr wOut₂ ⋆ bytes inPtr cnfBytes) res₂.2 at hm
      rwa [sep_comm] at hm⟩
  cases r_is with
  | false =>
    obtain ⟨_, hiw1⟩ := initWorkspace_step_of_initState hbuf hw3456 his1_f ⟨rfl, rfl⟩
    obtain ⟨_, hiw2⟩ := initWorkspace_step_of_initState hbuf hw3456 his2_f ⟨rfl, rfl⟩
    have hiw1_0 := detOutcome_eq_of_interpFn hiw1
    have hiw_iff : (detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr,
          BitVec.ofNat 64 wInit.length, fuel, ()) m₁).1.1 ≠ 0#64 ↔
      (detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr,
          BitVec.ofNat 64 wInit.length, fuel, ()) m₂).1.1 ≠ 0#64 := by
      rw [hiw1_0, detOutcome_eq_of_interpFn hiw2]
    by_cases hfl0 : fuel = 0#64
    · obtain ⟨h1, h2, h3⟩ := hfuel0 hfl0; exact ⟨h1, hiw_iff, h2, h3⟩
    · have hr1 : res₁ = ((0#64, ()), mTail₁'.union (ext.At workPtr)) :=
        solveBytes_iw0_eq hbuf hw3456 hfl0 hiw1
      have hr2 : res₂ = ((0#64, ()), mTail₂'.union (ext.At workPtr)) :=
        solveBytes_iw0_eq hbuf hw3456 hfl0 hiw2
      have hne0_1 : (detOutcome kissatModule fnInitWorkspace
          (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr,
            BitVec.ofNat 64 wInit.length, fuel, ()) m₁).1.1 = 0#64 := by rw [hiw1_0]
      rcases hm_cases with hmt | ⟨_, hm_sub⟩
      · subst hmt
        obtain ⟨_, wOut₂, hw2_len, hm2_b⟩ := hsb2_spec hfl0
        have hm_eq : res₁.2 = res₂.2 := by rw [hr1, hr2]
        exact ⟨by rw [hr1, hr2], hiw_iff, fun _ => hm_eq,
          wOut₂, wOut₂, hw2_len, hw2_len, hm_eq.symm ▸ hm2_b, hm2_b, kissatScalarBytesEq_refl wOut₂⟩
      · rcases hm_sub with ⟨rfl, rfl⟩ | ⟨d', bs1', bs2', hb1', hb2', hsc', hm1_d', hm2_d'⟩
        · rw [← hm1_eq.1] at hr1; rw [← hm2_eq.1] at hr2
          exact ⟨by rw [hr1, hr2], hiw_iff, fun ⟨_, hne⟩ => absurd hne0_1 hne,
            wInit, canonWorkInit ρ wInit, rfl, hw_len_c,
            by rw [hr1]; exact sep_iff.mpr ⟨_, _, rfl, hdj₁, rfl, rfl⟩,
            by rw [hr2]; exact sep_iff.mpr ⟨_, _, rfl, hdj₂, rfl, rfl⟩, hsc_w⟩
        · obtain ⟨wOut₁, wOut₂, hw1_l, hw2_l, hm1_b, hm2_b, hsc⟩ :=
            scalar_fail_sub2_eq hbuf hdj hw3456 hb1' hb2' hsc' hm1_d' hm2_d'
          rw [he_eq] at hm2_b
          exact ⟨by rw [hr1, hr2], hiw_iff, fun ⟨_, hne⟩ => absurd hne0_1 hne,
            wOut₁, wOut₂, hw1_l, hw2_l, by rw [hr1]; exact hm1_b, by rw [hr2]; exact hm2_b, hsc⟩
  | true =>
    have hmt : mTail₁' = mTail₂' := by
      rcases hm_cases with hmt | ⟨hrf, _⟩
      · exact hmt
      · cases hrf
    subst hmt
    have hbt_len : (bs1 ++ tail).length = wInit.length - 2304 := by
      rw [hbs_app1, List.length_drop]
    obtain ⟨f_is, r_is', mTail', hrun, htiers⟩ :=
      initState_tail_spec (fuel := fuel) hbuf hdj hw3456 hbt_len
    have heq := (detOutcome_eq_of_interpFn hrun).symm.trans (detOutcome_eq_of_interpFn his1)
    have hr_t : r_is' = true := congrArg (fun p => p.1.1) heq
    have hm_eq' : mTail' = mTail₁' := congrArg Prod.snd heq
    subst hm_eq'
    obtain ⟨m_pt, hti⟩ := htiers hr_t ext he_len hdj_1
    obtain ⟨_, hiw1⟩ := initWorkspace_step_of_initState hbuf hw3456 his1_f ⟨rfl, hti⟩
    obtain ⟨_, hiw2⟩ := initWorkspace_step_of_initState hbuf hw3456 his2_f ⟨rfl, hti⟩
    have hiw_iff : (detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr,
          BitVec.ofNat 64 wInit.length, fuel, ()) m₁).1.1 ≠ 0#64 ↔
      (detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr,
          BitVec.ofNat 64 wInit.length, fuel, ()) m₂).1.1 ≠ 0#64 := by
      rw [detOutcome_eq_of_interpFn hiw1, detOutcome_eq_of_interpFn hiw2]
    by_cases hfl0 : fuel = 0#64
    · obtain ⟨h1, h2, h3⟩ := hfuel0 hfl0; exact ⟨h1, hiw_iff, h2, h3⟩
    · obtain ⟨⟨_, hrun_sb2⟩, wOut₂, hw2_len, hm2_b⟩ := hsb2_spec hfl0
      have heq_sb := solveBytes_eq_of_iw_eq hbuf hw3456 hfl0 hrun_sb2 hiw1 hiw2
      have hm_eq : res₁.2 = res₂.2 := congrArg Prod.snd heq_sb
      exact ⟨congrArg Prod.fst heq_sb, hiw_iff, fun _ => hm_eq,
        wOut₂, wOut₂, hw2_len, hw2_len, hm_eq.symm ▸ hm2_b, hm2_b, kissatScalarBytesEq_refl wOut₂⟩

/-! ## 3. Public Top-Level Determinism & Bitblast Overlay Theorems -/

private theorem solveBytes_ne0_implies_init_ne0
    {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (hw3456 : 3456 ≤ wInit.length)
    (hne0 : (detOutcome kissatModule fnSolveBytes
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
      ((cnfBytes.At inPtr).union (wInit.At workPtr))).1.1 ≠ 0#64) :
    fuel ≠ 0#64 ∧ (detOutcome kissatModule fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
      ((cnfBytes.At inPtr).union (wInit.At workPtr))).1.1 ≠ 0#64 := by
  refine ⟨fun hfl0 => ?_, fun hiw0 => ?_⟩
  · subst hfl0; rw [kissat_solve_bytes_fuel0_eq] at hne0; exact hne0 rfl
  · have hfl_ne : fuel ≠ 0#64 := fun hfl0 => by
      subst hfl0; rw [kissat_solve_bytes_fuel0_eq] at hne0; exact hne0 rfl
    have hm_sep := solveBytesSpec_mem rfl hbuf.in_fit hbuf.work_fit hdj
    have hw_toNat := ofNat64_toNat (snd_lt_of_add_lt hbuf.work_fit)
    have hwp_iw : fullEnv "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
          workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
        ((cnfBytes.At inPtr).union (wInit.At workPtr)) (fun _ _ => True) (fun _ _ _ _ => False) :=
      fullEnv_has_kissat_init_workspace _ _ _ _
        ⟨cnfBytes, emp, rfl, hbuf.in_fit, hw_toNat.symm ▸ hbuf.work_fit,
          hw_toNat.symm ▸ hm_sep, fun _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ => trivial⟩
    obtain ⟨_, f_iw, hiw_run⟩ := detOutcome_spec full_moduleOk rfl fnInitWorkspace_mem hwp_iw
    have hiw_res : (detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
          workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
        ((cnfBytes.At inPtr).union (wInit.At workPtr))).1 = (0#64, ()) :=
      Prod.ext hiw0 rfl
    change interpFn kissatModule f_iw fnInitWorkspace _ _ = .ok _ _ at hiw_run
    rw [hiw_res] at hiw_run
    rw [solveBytes_iw0_eq hbuf hw3456 hfl_ne hiw_run] at hne0
    exact hne0 rfl

private theorem initWorkspace_ext0_ne0
    {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit₁.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit₁.length)
    (hw3456 : 3456 ≤ wInit₁.length) (hw_len : wInit₁.length = wInit₂.length)
    (htail : ∀ off, 2304 ≤ off → off < wInit₁.length → wInit₁[off]? = wInit₂[off]?)
    (hne0 : (detOutcome kissatModule fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr, BitVec.ofNat 64 wInit₁.length, fuel, ())
      ((cnfBytes.At inPtr).union (wInit₁.At workPtr))).1.1 ≠ 0#64) :
    (detOutcome kissatModule fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr, BitVec.ofNat 64 wInit₁.length, fuel, ())
      ((cnfBytes.At inPtr).union (wInit₂.At workPtr))).1.1 ≠ 0#64 := by
  have hfit_c := hbuf.in_fit; have hfit_w := hbuf.work_fit
  let ext₁ := wInit₁.take 2304
  let ext₂ := wInit₂.take 2304
  let tail := wInit₁.drop 2304
  have he1_len : ext₁.length = 2304 := List.length_take_of_le (le_2304_of_3456 hw3456)
  have he2_len : ext₂.length = 2304 := List.length_take_of_le (hw_len ▸ le_2304_of_3456 hw3456)
  have htail_eq2 : wInit₂.drop 2304 = tail := by
    apply List.ext_getElem?; intro i
    rw [List.getElem?_drop, List.getElem?_drop]
    by_cases hi : 2304 + i < wInit₁.length
    · exact (htail (2304 + i) (Nat.le_add_right 2304 i) hi).symm
    · have hge : wInit₁.length ≤ 2304 + i := Nat.le_of_not_lt hi
      rw [List.getElem?_eq_none (hw_len ▸ hge), List.getElem?_eq_none hge]
  obtain ⟨f_is, r_is, mTail', hrun_is, htiers⟩ :=
    initState_tail_spec (fuel := fuel) hbuf hdj hw3456 (tail := tail) List.length_drop
  have hm1_eq := split_work_ext hfit_c hfit_w hdj rfl he1_len rfl rfl
  have hm2_eq := split_work_ext hfit_c hfit_w hdj hw_len.symm he2_len rfl htail_eq2
  obtain ⟨_, hrun_is1⟩ := interpFlat_frame hm1_eq.2 hrun_is
  obtain ⟨hdj2', hrun_is2⟩ := interpFlat_frame hm2_eq.2 hrun_is
  rw [← hm1_eq.1] at hrun_is1
  rw [← hm2_eq.1] at hrun_is2
  cases r_is with
  | false =>
    obtain ⟨_, hiw1⟩ := initWorkspace_step_of_initState hbuf hw3456 hrun_is1 ⟨rfl, rfl⟩
    rw [detOutcome_eq_of_interpFn hiw1] at hne0
    exact absurd rfl hne0
  | true =>
    obtain ⟨m_pt2, hti2⟩ := htiers rfl ext₂ he2_len hdj2'
    obtain ⟨_, hiw2⟩ := initWorkspace_step_of_initState hbuf hw3456 hrun_is2 ⟨rfl, hti2⟩
    rw [detOutcome_eq_of_interpFn hiw2]
    exact workPtr_add_2304_ne_zero hfit_w hw3456

private theorem initWorkspace_canon_reloc_ne0
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ fuel : BitVec 64} {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wInit₁.length)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length wInit₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wInit₂.length)
    (hw3456 : 3456 ≤ wInit₁.length) (hw_len : wInit₁.length = wInit₂.length)
    (hscal_in : kissatScalarBytesEq wInit₁ wInit₂)
    (hne0 : (detOutcome kissatModule fnInitWorkspace
      (inPtr₁, inPtr₁ + BitVec.ofNat 64 cnfBytes.length,
        workPtr₁, BitVec.ofNat 64 wInit₁.length, fuel, ())
      ((cnfBytes.At inPtr₁).union
        ((canonWorkInit (placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
          wInit₁).At workPtr₁))).1.1 ≠ 0#64) :
    (detOutcome kissatModule fnInitWorkspace
      (inPtr₂, inPtr₂ + BitVec.ofNat 64 cnfBytes.length,
        workPtr₂, BitVec.ofNat 64 wInit₂.length, fuel, ())
      ((cnfBytes.At inPtr₂).union
        ((canonWorkInit (placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length wInit₂.length)
          wInit₂).At workPtr₂))).1.1 ≠ 0#64 := by
  let ρ₁ := placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length wInit₁.length
  let ρ₂ := placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length wInit₂.length
  let mc₁ := (cnfBytes.At inPtr₁).union ((canonWorkInit ρ₁ wInit₁).At workPtr₁)
  let mc₂ := (cnfBytes.At inPtr₂).union ((canonWorkInit ρ₂ wInit₂).At workPtr₂)
  have hw2_3456 : 3456 ≤ wInit₂.length := hw_len ▸ hw3456
  have hV₁ := placementOfBuffers_valid hbuf₁ hdj₁ hw3456
  have hV₂ := placementOfBuffers_valid hbuf₂ hdj₂ hw2_3456
  have hsz := placementOfBuffers_size_eq hw_len
    (inPtr₁ := inPtr₁) (workPtr₁ := workPtr₁) (inPtr₂ := inPtr₂) (workPtr₂ := workPtr₂)
    (inLen := cnfBytes.length)
  have hfit := placementOfBuffers_relocMidFit hbuf₁ hw3456
  have hcal := cal_tbl_solveBytes hV₁ hV₂ hsz hfit rfl rfl
  have hm_rel := memRel_canonWorkInit hbuf₁ hbuf₂ hdj₁ hdj₂ hw_len hw3456 hscal_in
  have hρ₂ : placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length wInit₁.length = ρ₂ := by
    dsimp only [ρ₂]; rw [hw_len]
  have htc : ScalRel kissatRelocCfg ρ₁ ρ₂ (.baseCap 1 0) i64 (BitVec.ofNat 64 wInit₁.length) := by
    have h0 := placementOfBuffers_scalRel_baseCap1 hbuf₁ (hw_len ▸ hbuf₂) hw3456
    rwa [hρ₂] at h0
  have hcend_rel : ValRel kissatRelocCfg ρ₁ ρ₂ kInPtr i64
      (inPtr₁ + BitVec.ofNat 64 cnfBytes.length) (inPtr₂ + BitVec.ofNat 64 cnfBytes.length) := by
    refine ⟨by decide, Nat.zero_le _, cnfBytes.length, Nat.zero_le _, Nat.le_refl _, ?_, ?_⟩
    · dsimp only [ρ₁, placementOfBuffers]; rfl
    · dsimp only [ρ₂, placementOfBuffers]; rfl
  have hargs : TupValRel kissatRelocCfg ρ₁ ρ₂
      [kInPtr, kInPtr, kWork, .scal (.baseCap 1 0), kScal]
      [i64, i64, i64, i64, i64]
      (inPtr₁, inPtr₁ + BitVec.ofNat 64 cnfBytes.length,
        workPtr₁, BitVec.ofNat 64 wInit₁.length, fuel, ())
      (inPtr₂, inPtr₂ + BitVec.ofNat 64 cnfBytes.length,
        workPtr₂, BitVec.ofNat 64 wInit₂.length, fuel, ()) :=
    ⟨⟨by decide, Nat.zero_le _, 0, Nat.le_refl _, Nat.zero_le _,
       (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩,
     hcend_rel,
     ⟨by decide, 0, Nat.le_refl _, Nat.le_refl _, Nat.dvd_refl _, Nat.zero_le _,
       (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩,
     ⟨congrArg (BitVec.ofNat 64) hw_len, htc⟩,
     ⟨rfl, trivial⟩, trivial⟩
  have hw_toNat := ofNat64_toNat (snd_lt_of_add_lt hbuf₁.work_fit)
  have hm1_reg : (bytes inPtr₁ cnfBytes ⋆ region workPtr₁ (BitVec.ofNat 64 wInit₁.length).toNat ⋆
      emp) mc₁ := by
    rw [hw_toNat]
    exact solveBytesSpec_mem (canonWorkInit_length ρ₁ wInit₁) hbuf₁.in_fit hbuf₁.work_fit hdj₁
  have hspec_iw : detEnv ρ₁ "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
      (inPtr₁, inPtr₁ + BitVec.ofNat 64 cnfBytes.length,
        workPtr₁, BitVec.ofNat 64 wInit₁.length, fuel, ())
      mc₁ (fun _ _ => True) (fun _ _ _ _ => False) :=
    detEnv_has_init_workspace ρ₁ _ _ _ _
      ⟨cnfBytes, emp, rfl,
        by rw [hw_toNat]; exact Nat.le_of_eq (Nat.add_sub_of_le hw3456).symm,
        rfl, hbuf₁.in_fit, hw_toNat.symm ▸ hbuf₁.work_fit,
        hm1_reg, fun _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩
  have hmod_iw : Env.ofModule kissatModule (detEnv ρ₁) "kissat_init_workspace"
      [i64, i64, i64, i64, i64] [i64]
      (inPtr₁, inPtr₁ + BitVec.ofNat 64 cnfBytes.length,
        workPtr₁, BitVec.ofNat 64 wInit₁.length, fuel, ())
      mc₁ (fun _ _ => True) (fun _ _ _ _ => False) :=
    ⟨List.mem_append_left _ (List.mem_map_of_mem fnInitWorkspace_mem), hspec_iw⟩
  obtain ⟨body, hlook, hrel⟩ :=
    hcal "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
      (mkSig [kInPtr, kInPtr, kWork, .scal (.baseCap 1 0), kScal] [.optHdr 1 2304])
      (by decide) _ _ mc₁ mc₂ _ hmod_iw hargs hm_rel
  have hbody : body = fnInitWorkspace.body := by
    have hl := lookupFn_of_mem (kissatDetModuleOk ρ₁).nodup fnInitWorkspace_mem
    change lookupFn kissatModule "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64] =
      some fnInitWorkspace.body at hl
    rw [hl] at hlook; exact (Option.some.inj hlook).symm
  subst hbody
  obtain ⟨_, f1, hiw1⟩ :=
    detOutcome_spec (kissatDetModuleOk ρ₁) rfl fnInitWorkspace_mem hspec_iw
  obtain ⟨f2, r2, m2', hiw2, htv, _⟩ := hrel f1 _ _ hiw1
  have hdet2 := detOutcome_eq_of_interpFn (fn := fnInitWorkspace) hiw2
  rw [hdet2]
  change ValRel kissatRelocCfg ρ₁ ρ₂ (.optHdr 1 2304) i64 _ r2.1 ∧ _ at htv
  rcases htv.1 with ⟨_, ⟨h0, _⟩ | ⟨_, _, hr2_eq⟩⟩
  · exact absurd h0 hne0
  · rw [hr2_eq]; exact workPtr_add_2304_ne_zero hbuf₂.work_fit hw2_3456

/-- **Theorem B PR-3a (`kissat_solve_bytes_reloc`)**:
For any two disjoint buffer placements `(inPtr₁, workPtr₁)` and `(inPtr₂, workPtr₂)` and any
scalar-equivalent initial work buffers `wInit₁, wInit₂` (`kissatScalarBytesEq wInit₁ wInit₂`,
covering all `wlen` including `wlen < 3456`), `kissat_solve_bytes` produces:
- identical return codes (`res₁.1 = res₂.1`),
- preserved input `cnfBytes` and scalar-equivalent work output bytes (`kissatScalarBytesEq`),
- identical extracted assignment model (`extractSolverModel`) whenever `res₁.1.1 = 10#64` (SAT). -/
public theorem kissat_solve_bytes_reloc
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ fuel : BitVec 64}
    {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hbuf₁ : DetBuffersOk inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wInit₁.length)
    (hbuf₂ : DetBuffersOk inPtr₂ workPtr₂ cnfBytes.length wInit₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wInit₂.length)
    (hw_len : wInit₁.length = wInit₂.length)
    (hscal_in : kissatScalarBytesEq wInit₁ wInit₂) :
    let m₁ := (cnfBytes.At inPtr₁).union (wInit₁.At workPtr₁)
    let m₂ := (cnfBytes.At inPtr₂).union (wInit₂.At workPtr₂)
    let res₁ := detOutcome kissatModule fnSolveBytes
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁,
        BitVec.ofNat 64 wInit₁.length, fuel, ()) m₁
    let res₂ := detOutcome kissatModule fnSolveBytes
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂,
        BitVec.ofNat 64 wInit₂.length, fuel, ()) m₂
    res₁.1 = res₂.1 ∧
    ∃ wOut₁ wOut₂ : List UInt8,
      wOut₁.length = wInit₁.length ∧ wOut₂.length = wInit₂.length ∧
      (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wOut₁) res₁.2 ∧
      (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wOut₂) res₂.2 ∧
      kissatScalarBytesEq wOut₁ wOut₂ ∧
      (res₁.1.1 = 10#64 →
        extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂) := by
  intro m₁ m₂ res₁ res₂
  by_cases hw3456 : 3456 ≤ wInit₁.length
  · have hw2_3456 : 3456 ≤ wInit₂.length := hw_len ▸ hw3456
    obtain ⟨hr1_c, _, hmem1_c, wS1, wc1, hwl_s1, hwl_c1, hm_s1, hm_c1, hsc_sc1⟩ :=
      same_placement_scalar_eq (DetBuffersOk.toFit hbuf₁) hdj₁ hw3456
    obtain ⟨hr2_c, _, hmem2_c, wS2, wc2, hwl_s2, hwl_c2, hm_s2, hm_c2, hsc_sc2⟩ :=
      same_placement_scalar_eq (DetBuffersOk.toFit hbuf₂) hdj₂ hw2_3456
    obtain ⟨hrc_eq, _, wC1, wC2, hwl_C1, hwl_C2, hm_C1, hm_C2, hsc_C, hmod_C⟩ :=
      kissat_solve_bytes_reloc_canon (DetBuffersOk.toFit hbuf₁) hdj₁
        (DetBuffersOk.toFit hbuf₂) hdj₂ hw3456 hw_len hscal_in
    have hr_eq : res₁.1 = res₂.1 := hr1_c.trans (hrc_eq.trans hr2_c.symm)
    refine ⟨hr_eq, ?_⟩
    by_cases h10 : res₁.1.1 = 10#64
    · have hr2_10 : res₂.1.1 = 10#64 := by rw [← hr_eq]; exact h10
      have hne1 : res₁.1.1 ≠ 0#64 := by rw [h10]; decide
      have hne2 : res₂.1.1 ≠ 0#64 := by rw [hr2_10]; decide
      have hm1_eq := hmem1_c
        (solveBytes_ne0_implies_init_ne0 (DetBuffersOk.toFit hbuf₁) hdj₁ hw3456 hne1)
      have hm2_eq := hmem2_c
        (solveBytes_ne0_implies_init_ne0 (DetBuffersOk.toFit hbuf₂) hdj₂ hw2_3456 hne2)
      refine ⟨wC1, wC2, hwl_C1, hwl_C2, by rw [hm1_eq]; exact hm_C1,
        by rw [hm2_eq]; exact hm_C2, hsc_C, fun _ => ?_⟩
      exact hmod_C (by rw [← hr1_c]; exact h10)
    · have bytes_uniq : ∀ (ip wp : BitVec 64) {w₁ w₂ : List UInt8} {m : Mem 64},
          w₁.length = w₂.length → w₁.length ≤ 2 ^ 64 →
          (bytes ip cnfBytes ⋆ bytes wp w₁) m → (bytes ip cnfBytes ⋆ bytes wp w₂) m →
          w₁ = w₂ := by
        intro ip wp w₁ w₂ m hlen hfit hm1 hm2
        have l1 := loadBytes_sep_At hfit (by rw [sep_comm]; exact hm1)
        have l2 := loadBytes_sep_At (hlen ▸ hfit) (by rw [sep_comm]; exact hm2)
        rw [hlen, l2, Option.some.injEq] at l1; exact l1.symm
      have heq_c1 : wc1 = wC1 := bytes_uniq inPtr₁ workPtr₁ (hwl_c1.trans hwl_C1.symm)
        (hwl_c1.symm ▸ Nat.le_of_lt (snd_lt_of_add_lt hbuf₁.work_fit)) hm_c1 hm_C1
      have heq_c2 : wc2 = wC2 := bytes_uniq inPtr₂ workPtr₂ (hwl_c2.trans hwl_C2.symm)
        (hwl_c2.symm ▸ Nat.le_of_lt (snd_lt_of_add_lt hbuf₂.work_fit)) hm_c2 hm_C2
      have hsc_12 : kissatScalarBytesEq wS1 wS2 :=
        kissatScalarBytesEq_trans (heq_c1 ▸ hsc_sc1)
          (kissatScalarBytesEq_trans hsc_C (kissatScalarBytesEq_symm (heq_c2 ▸ hsc_sc2)))
      exact ⟨wS1, wS2, hwl_s1, hwl_s2, hm_s1, hm_s2, hsc_12, fun hr => absurd hr h10⟩
  · have hw1_lt : wInit₁.length < 3456 := Nat.lt_of_not_le hw3456
    have hw2_lt : wInit₂.length < 3456 := hw_len ▸ hw1_lt
    have hal1 : workPtr₁.toNat % 8 = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨8, rfl⟩ (Nat.dvd_of_mod_eq_zero hbuf₁.work_align))
    have hal2 : workPtr₂.toNat % 8 = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨8, rfl⟩ (Nat.dvd_of_mod_eq_zero hbuf₂.work_align))
    have hr1 : res₁ = ((0#64, ()), m₁) := kissat_solve_bytes_lt3456_eq hal1 hw1_lt
    have hr2 : res₂ = ((0#64, ()), m₂) := kissat_solve_bytes_lt3456_eq hal2 hw2_lt
    have hdj_1 := bytes_At_inter_empty hbuf₁.in_fit hbuf₁.work_fit hdj₁
    have hdj_2 := bytes_At_inter_empty hbuf₂.in_fit hbuf₂.work_fit hdj₂
    have hm1_b : (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wInit₁) m₁ :=
      sep_iff.mpr ⟨_, _, rfl, hdj_1, rfl, rfl⟩
    have hm2_b : (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wInit₂) m₂ :=
      sep_iff.mpr ⟨_, _, rfl, hdj_2, rfl, rfl⟩
    exact ⟨by rw [hr1, hr2], wInit₁, wInit₂, rfl, rfl, by rw [hr1]; exact hm1_b,
      by rw [hr2]; exact hm2_b, hscal_in, fun h => by rw [hr1] at h; cases h⟩

/-- **Bitblast Overlay Corollary (`kissat_solve_bytes_reloc_indep_of_ext0`)**:
If two initial work buffers `W₁, W₂` of length `wlen ≥ 3456` agree on all offsets `off ≥ 2304`
(even if they differ arbitrarily on `[0, 2304)`, e.g. stale `BVHdr` absolute pointers) at any two
valid disjoint placements `(inPtr₁, workPtr₁)` and `(inPtr₂, workPtr₂)`:
1. `kissat_solve_bytes` returns the exact same return code `res₁.1 = res₂.1` unconditionally.
2. Whenever `fuel ≠ 0#64` and `kissat_init_workspace` succeeds (`hiw₁.1.1 ≠ 0#64`, covering
   in particular all `ret = 10#64` SAT, `ret = 20#64` UNSAT, and `ret ≠ 0#64` outcomes):
   - post-memories are relocation-equivalent (`MemRel kissatRelocCfg ρ₁ ρ₂ res₁.2 res₂.2`),
   - post `[0, 2304)` `M6HdrExt` bytes are bit-identical (`wOut₁.take 2304 = wOut₂.take 2304`),
   - all scalar bytes are identical (`kissatScalarBytesEq wOut₁ wOut₂`),
   - input `cnfBytes` is preserved unmodified, and
   - for `ret = 10#64`, `extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂`. -/
public theorem kissat_solve_bytes_reloc_indep_of_ext0_fit
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ fuel : BitVec 64}
    {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wInit₁.length)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length wInit₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wInit₂.length)
    (hw3456 : 3456 ≤ wInit₁.length) (hw_len : wInit₁.length = wInit₂.length)
    (htail : ∀ off, 2304 ≤ off → off < wInit₁.length → wInit₁[off]? = wInit₂[off]?) :
    let ρ₁ := placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length wInit₁.length
    let ρ₂ := placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length wInit₂.length
    let m₁ := (cnfBytes.At inPtr₁).union (wInit₁.At workPtr₁)
    let m₂ := (cnfBytes.At inPtr₂).union (wInit₂.At workPtr₂)
    let res₁ := detOutcome kissatModule fnSolveBytes
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁,
        BitVec.ofNat 64 wInit₁.length, fuel, ()) m₁
    let res₂ := detOutcome kissatModule fnSolveBytes
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂,
        BitVec.ofNat 64 wInit₂.length, fuel, ()) m₂
    let hiw₁ := detOutcome kissatModule fnInitWorkspace
      (inPtr₁, inPtr₁ + BitVec.ofNat 64 cnfBytes.length, workPtr₁,
        BitVec.ofNat 64 wInit₁.length, fuel, ()) m₁
    res₁.1 = res₂.1 ∧
    ((fuel ≠ 0#64 ∧ hiw₁.1.1 ≠ 0#64) →
      MemRel kissatRelocCfg ρ₁ ρ₂ res₁.2 res₂.2 ∧
      ∃ wOut₁ wOut₂ : List UInt8,
        wOut₁.length = wInit₁.length ∧ wOut₂.length = wInit₂.length ∧
        (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wOut₁) res₁.2 ∧
        (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wOut₂) res₂.2 ∧
        wOut₁.take 2304 = wOut₂.take 2304 ∧
        kissatScalarBytesEq wOut₁ wOut₂ ∧
        (res₁.1.1 = 10#64 →
          extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂)) := by
  intro ρ₁ ρ₂ m₁ m₂ res₁ res₂ hiw₁
  have hw2_3456 : 3456 ≤ wInit₂.length := hw_len ▸ hw3456
  have hbuf₁' : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length wInit₂.length := hw_len ▸ hbuf₁
  have hdj₁' : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wInit₂.length := hw_len ▸ hdj₁
  obtain ⟨hr_ext0, hmem_ext0, _⟩ :=
    kissat_solve_bytes_ext0_same_placement hbuf₁ hdj₁ hw3456 hw_len htail
  let m₁' := (cnfBytes.At inPtr₁).union (wInit₂.At workPtr₁)
  let res₁' := detOutcome kissatModule fnSolveBytes
    (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁,
      BitVec.ofNat 64 wInit₂.length, fuel, ()) m₁'
  obtain ⟨hr1_c, hiw1_c, hmem1_c, _⟩ := same_placement_scalar_eq hbuf₁' hdj₁' hw2_3456
  obtain ⟨hr2_c, hiw2_c, hmem2_c, _⟩ := same_placement_scalar_eq hbuf₂ hdj₂ hw2_3456
  obtain ⟨hrc_eq, hm_rel, wC1, wC2, hwl_C1, hwl_C2, hm_C1, hm_C2, hsc_C, hmod_C⟩ :=
    kissat_solve_bytes_reloc_canon hbuf₁' hdj₁' hbuf₂ hdj₂ hw2_3456 rfl
      (kissatScalarBytesEq_refl wInit₂)
  have hr_eq : res₁.1 = res₂.1 :=
    hr_ext0.trans (hr1_c.trans (hrc_eq.trans hr2_c.symm))
  refine ⟨hr_eq, fun ⟨hfl, hiw1_ne⟩ => ?_⟩
  have hm1_eq1' : res₁.2 = res₁'.2 := hmem_ext0 ⟨hfl, hiw1_ne⟩
  have hiw1'_ne : (detOutcome kissatModule fnInitWorkspace
      (inPtr₁, inPtr₁ + BitVec.ofNat 64 cnfBytes.length, workPtr₁,
        BitVec.ofNat 64 wInit₂.length, fuel, ()) m₁').1.1 ≠ 0#64 := by
    have h0 := initWorkspace_ext0_ne0 hbuf₁ hdj₁ hw3456 hw_len htail hiw1_ne
    have h_eq : BitVec.ofNat 64 wInit₁.length = BitVec.ofNat 64 wInit₂.length :=
      congrArg (BitVec.ofNat 64) hw_len
    rwa [← h_eq]
  have hm1_eq2 : res₁'.2 = (detOutcome kissatModule fnSolveBytes
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 wInit₂.length, fuel, ())
      ((cnfBytes.At inPtr₁).union
        ((canonWorkInit (placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length wInit₂.length)
          wInit₂).At workPtr₁))).2 := hmem1_c ⟨hfl, hiw1'_ne⟩
  have hiwc1_ne := hiw1_c.mp hiw1'_ne
  have hiwc2_ne := initWorkspace_canon_reloc_ne0 hbuf₁' hdj₁' hbuf₂ hdj₂ hw2_3456 rfl
    (kissatScalarBytesEq_refl wInit₂) hiwc1_ne
  have hm2_eq : res₂.2 = (detOutcome kissatModule fnSolveBytes
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 wInit₂.length, fuel, ())
      ((cnfBytes.At inPtr₂).union
        ((canonWorkInit (placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length wInit₂.length)
          wInit₂).At workPtr₂))).2 := hmem2_c ⟨hfl, hiw2_c.mpr hiwc2_ne⟩
  have hρ₁' : placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length wInit₂.length = ρ₁ := by
    dsimp only [ρ₁]; rw [hw_len]
  have hρ₁₂_rel : MemRel kissatRelocCfg ρ₁ ρ₂ res₁.2 res₂.2 := by
    rw [hm1_eq1', hm1_eq2, hm2_eq, ← hρ₁']; exact hm_rel
  have hm_rel' := hρ₁' ▸ hρ₁₂_rel
  have hm1_w : (bytes workPtr₁ wC1 ⋆ bytes inPtr₁ cnfBytes) res₁.2 := by
    rw [sep_comm, hm1_eq1', hm1_eq2]; exact hm_C1
  have hm2_w : (bytes workPtr₂ wC2 ⋆ bytes inPtr₂ cnfBytes) res₂.2 := by
    rw [sep_comm, hm2_eq]; exact hm_C2
  have hm6_eq : wC1.take 2304 = wC2.take 2304 :=
    m6ExtBytes_eq_of_memRel hbuf₁' hbuf₂ hw2_3456 hwl_C1 hwl_C2 hm_rel' hm1_w hm2_w
  refine ⟨hρ₁₂_rel, wC1, wC2, hw_len ▸ hwl_C1, hwl_C2,
    by rw [hm1_eq1', hm1_eq2]; exact hm_C1, by rw [hm2_eq]; exact hm_C2, hm6_eq, hsc_C,
    fun h10 => hmod_C (by rw [← hr1_c]; exact (congrArg (fun x => x.1) hr_ext0).symm.trans h10)⟩

public theorem kissat_solve_bytes_reloc_indep_of_ext0
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ fuel : BitVec 64}
    {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hbuf₁ : DetBuffersOk inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wInit₁.length)
    (hbuf₂ : DetBuffersOk inPtr₂ workPtr₂ cnfBytes.length wInit₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wInit₂.length)
    (hw3456 : 3456 ≤ wInit₁.length) (hw_len : wInit₁.length = wInit₂.length)
    (htail : ∀ off, 2304 ≤ off → off < wInit₁.length → wInit₁[off]? = wInit₂[off]?) :
    let ρ₁ := placementOfBuffers inPtr₁ workPtr₁ cnfBytes.length wInit₁.length
    let ρ₂ := placementOfBuffers inPtr₂ workPtr₂ cnfBytes.length wInit₂.length
    let m₁ := (cnfBytes.At inPtr₁).union (wInit₁.At workPtr₁)
    let m₂ := (cnfBytes.At inPtr₂).union (wInit₂.At workPtr₂)
    let res₁ := detOutcome kissatModule fnSolveBytes
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁,
        BitVec.ofNat 64 wInit₁.length, fuel, ()) m₁
    let res₂ := detOutcome kissatModule fnSolveBytes
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂,
        BitVec.ofNat 64 wInit₂.length, fuel, ()) m₂
    let hiw₁ := detOutcome kissatModule fnInitWorkspace
      (inPtr₁, inPtr₁ + BitVec.ofNat 64 cnfBytes.length, workPtr₁,
        BitVec.ofNat 64 wInit₁.length, fuel, ()) m₁
    res₁.1 = res₂.1 ∧
    ((fuel ≠ 0#64 ∧ hiw₁.1.1 ≠ 0#64) →
      MemRel kissatRelocCfg ρ₁ ρ₂ res₁.2 res₂.2 ∧
      ∃ wOut₁ wOut₂ : List UInt8,
        wOut₁.length = wInit₁.length ∧ wOut₂.length = wInit₂.length ∧
        (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wOut₁) res₁.2 ∧
        (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wOut₂) res₂.2 ∧
        wOut₁.take 2304 = wOut₂.take 2304 ∧
        kissatScalarBytesEq wOut₁ wOut₂ ∧
        (res₁.1.1 = 10#64 →
          extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂)) :=
  kissat_solve_bytes_reloc_indep_of_ext0_fit
    (DetBuffersOk.toFit hbuf₁) hdj₁ (DetBuffersOk.toFit hbuf₂) hdj₂ hw3456 hw_len htail

end LeanQbe.T.Examples.Kissat.DetReloc