/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.BoundaryWasm
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_tiers_init
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.Search.CarveStages
import LeanQbe.T.Examples.Vibesat.Proofs.Full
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
# Vibesat Wasm-Level Same-Placement Canonicalization & Recombination
(`Vibesat.DetReloc.BoundaryCanon`)

Provides helpers for `Vibesat.DetReloc.Boundary`:
- `bytesInt64V`, `zero_wasm_loop_zeros_wp` (exact `List.replicate 16384 0` postcondition),
- `vibesat_wasmMemInv_recombine`, and
- `same_placement_wasm_scalar_eq`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.C0HeadStep
open scoped LeanQbe.T.FC
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Full

/-! ## 0. Byte, Loop, & Kissat-in-Vibesat Init Helpers -/

private theorem bv64_add_ofNat_assoc_b (b : BitVec 64) (m n : Nat) :
    (b + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = b + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

public def bytesInt64V (xs : List (BitVec 64)) : List UInt8 :=
  xs.flatMap fun v => Int.toBytes 8 v.toInt

public theorem bytesInt64V_length (xs : List (BitVec 64)) :
    (bytesInt64V xs).length = 8 * xs.length := by
  induction xs with
  | nil => simp [bytesInt64V]
  | cons x xs ih =>
    simp only [bytesInt64V, List.flatMap_cons, List.length_append, Int.toBytes_length] at ih ⊢
    rw [ih, List.length_cons, Nat.mul_succ]; omega

private theorem array64_eq_bytesInt64V (a : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = Eq ((bytesInt64V xs).At a) := by
  induction xs generalizing a with
  | nil => rw [array64_isArray.nil, bytesInt64V, List.flatMap_nil, eq_nil_At]
  | cons x xs ih =>
    have hl := bytesInt64V_length xs
    have h' : 8 * xs.length + 8 ≤ 2 ^ 64 := Nat.mul_succ 8 xs.length ▸ h
    rw [array64_isArray.cons, bytesInt64V, List.flatMap_cons, ih _ (by omega)]
    change Eq ((Int.toBytes 8 x.toInt).At a) ⋆ Eq ((bytesInt64V xs).At (a + 8#64)) =
      Eq ((Int.toBytes 8 x.toInt ++ bytesInt64V xs).At a)
    rw [Mem.At_append_sep _ _ _ (by rw [Int.toBytes_length, hl]; omega), Int.toBytes_length]

private theorem bv64_mul8_eq_ofNat_b {i : BitVec 64} :
    i * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from by decide,
    BitVec.toNat_ofNat, Nat.mul_comm]

private theorem replicate_get?_set {α : Type _} (xs : List α) {i j : Nat} (v : α)
    (hi : i < xs.length) (hj : j < i + 1)
    (hprev : ∀ k < i, xs[k]? = some v) :
    (xs.set i v)[j]? = some v := by
  by_cases hji : j = i
  · subst hji; rw [List.getElem?_set_self hi]
  · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hprev j (by omega)

public theorem zero_wasm_loop_zeros_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region base 16384 ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (bytes base (List.replicate 16384 0) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Jlp => Blocks.cons (fun p =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.fst, .imm 2048, ())) fun cnd =>
          .jnz (.var cnd.fst)
            (.let_ (op2 (.mul i64) (.var p.fst) (.imm 8)) fun off =>
              .let_ (op2 (.add i64) (.var base) (.var off.fst)) fun addr =>
                .store (t := i64) (.imm 0) (.var addr.fst)
                  (.let_ (op2 (.add i64) (.var p.fst) (.imm 1)) fun nxt =>
                    .jump Jlp.fst (.var nxt.fst, ())))
            k) .nil)
        (fun Jlp => .jump Jlp.fst (.imm 0, ()))) m := by
  have hm0_ex : ∃ xs0 : List (BitVec 64), xs0.length = 2048 ∧ (array64 base xs0 ⋆ R) m := by
    have hm1 := sep_mono (fun _ hr => region_to_array64 2048 (by decide) hr) hm
    simp only [sep_ex_l, sep_pure_l] at hm1; exact hm1
  obtain ⟨xs0, hlen0, hm0⟩ := hm0_ex
  refine wp_while_state1 (fun i : BitVec 64 => i) (fun i => 2048 - i.toNat)
    (fun i m' => i.toNat ≤ 2048 ∧ ∃ xs : List (BitVec 64), xs.length = 2048 ∧
      (∀ j < i.toNat, xs[j]? = some 0#64) ∧ (array64 base xs ⋆ R) m')
    (fun J hJ => by
      c0_hstraight; exact hJ 0#64 m ⟨by decide, xs0, hlen0, fun _ h => by simp at h, hm0⟩)
    (fun J i m' ⟨hi, xs, hxlen, hprev, hmx⟩ ih => ?_)
  dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, lift2, Ty.hasFloat, liftCmp, CmpOp.evalBits]
  refine ⟨fun hc => ?_, fun hge => ?_⟩
  · have hlt := of_decide_eq_true hc
    have hlt_n : i.toNat < 2048 := by simpa [Arg.val] using hlt
    have hi_lt : i.toNat < xs.length := by omega
    have hmul : (i * 8#64) = BitVec.ofNat 64 (8 * i.toNat) := bv64_mul8_eq_ofNat_b
    c0_hstraight
    have hi1_le : (i + 1#64).toNat ≤ 2048 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hlt_m : 2048 - (i + 1#64).toNat < 2048 - i.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ih (i + 1#64) _ hlt_m ⟨hi1_le, xs.set i.toNat 0#64, by simp [hxlen], ?_,
      by framecalc⟩
    intro j hj
    exact replicate_get?_set xs 0#64 hi_lt
      (by rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)] at hj; omega)
      hprev
  · have hge' := BitVec.not_lt.mp (of_decide_eq_false hge)
    c0_hstraight
    have hi2048 : i.toNat = 2048 := by
      dsimp only [Arg.val] at hge'; change 2048 ≤ i.toNat at hge'; omega
    have hxs_eq : xs = List.replicate 2048 (0#64 : BitVec 64) := by
      apply List.ext_getElem?; intro j
      by_cases hj : j < 2048
      · rw [List.getElem?_replicate]; split
        · exact hprev j (hi2048 ▸ hj)
        · contradiction
      · rw [List.getElem?_eq_none (by omega),
          List.getElem?_eq_none (by rw [List.length_replicate]; omega)]
    rw [hxs_eq] at hmx
    have hfit : 8 * (List.replicate 2048 (0#64 : BitVec 64)).length ≤ 2 ^ 64 := by
      rw [List.length_replicate]; decide
    have hrep_add : ∀ m n : Nat,
        List.replicate m (0 : UInt8) ++ List.replicate n 0 = List.replicate (m + n) 0 := by
      intro m n; induction m with
      | zero => simp
      | succ m ihm => rw [List.replicate_succ, List.cons_append, ihm, Nat.succ_add]; rfl
    have hzero_bytes : bytesInt64V (List.replicate 2048 (0#64 : BitVec 64)) =
        List.replicate 16384 (0 : UInt8) := by
      have hunit : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 (0 : UInt8) := by
        decide
      have hgen : ∀ n, bytesInt64V (List.replicate n (0#64 : BitVec 64)) =
          List.replicate (8 * n) (0 : UInt8) := by
        intro n; induction n with
        | zero => simp [bytesInt64V]
        | succ n ih =>
          rw [List.replicate_succ]; dsimp only [bytesInt64V] at ih ⊢
          rw [List.flatMap_cons, ih, hunit, Nat.mul_succ, Nat.add_comm (8 * n) 8, hrep_add]
      exact hgen 2048
    have harr : array64 base (List.replicate 2048 0#64) =
        bytes base (List.replicate 16384 0) := by
      rw [array64_eq_bytesInt64V base _ hfit, hzero_bytes]; rfl
    rw [harr] at hmx
    exact hk m' hmx

private theorem canonWorkInit_take_2304_v (ρ : Placement) (w : List UInt8) :
    (canonWorkInit ρ w).take 2304 = w.take 2304 := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < 2304
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi]
    refine canonWorkInit_scalar ρ w ?_
    unfold isKissatScalarOff
    have hnot : (2304 ≤ i && i < 3456) = false := by
      rw [Bool.and_eq_false_iff]; exact .inl (decide_eq_false (by omega))
    simp [hnot]
  · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
      List.getElem?_eq_none (by simp only [List.length_take]; omega)]

private theorem split_work_ext_v {inPtr workPtr : BitVec 64} {cnfBytes w ext tail : List UInt8}
    {wlen : Nat} (hfit_c : inPtr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w : workPtr.toNat + wlen < 2 ^ 64)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen)
    (hwl : w.length = wlen) (he_l : ext.length = 2304)
    (hwe : w.take 2304 = ext) (hwt : w.drop 2304 = tail) :
    (cnfBytes.At inPtr).union (w.At workPtr) =
      ((cnfBytes.At inPtr).union (tail.At (workPtr + 2304#64))).union (ext.At workPtr) ∧
    ((cnfBytes.At inPtr).union (tail.At (workPtr + 2304#64))).inter (ext.At workPtr) = ∅ := by
  have happ : ext ++ tail = w := by simpa [hwe, hwt] using List.take_append_drop 2304 w
  have htl : ext.length + tail.length = w.length := by rw [← happ, List.length_append]
  have hw_sep : bytes workPtr w = (bytes workPtr ext ⋆ bytes (workPtr + 2304#64) tail) := by
    rw [← happ]; exact bytes_append_sep_mem he_l rfl (by omega)
  have hdj_cw : (cnfBytes.At inPtr).inter (w.At workPtr) = ∅ :=
    bytes_At_inter_empty hfit_c (hwl ▸ hfit_w) (hwl ▸ hdj)
  have hm_w : (bytes inPtr cnfBytes ⋆ (bytes workPtr ext ⋆ bytes (workPtr + 2304#64) tail))
      ((cnfBytes.At inPtr).union (w.At workPtr)) := by
    rw [← hw_sep]; exact sep_iff.mpr ⟨_, _, rfl, hdj_cw, rfl, rfl⟩
  have hm_re : ((bytes inPtr cnfBytes ⋆ bytes (workPtr + 2304#64) tail) ⋆ bytes workPtr ext)
      ((cnfBytes.At inPtr).union (w.At workPtr)) := sep_cast hm_w (by ac_rfl)
  rcases sep_iff.mp hm_re with ⟨ma, _, hu, hdj_ab, hma, rfl⟩
  rcases sep_iff.mp hma with ⟨_, _, hu_a, _, rfl, rfl⟩
  rw [← hu_a] at hu hdj_ab; exact ⟨hu.symm, hdj_ab⟩

public theorem wp_jnz_var1_false_iff_v {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {b : Bool} {t e : Expr Val Cont rs} {m : Mem 64} (hb : b = false) :
    wp Γ Q X (.jnz (Arg.var (b, ()).fst) t e) m ↔ wp Γ Q X e m := by
  rw [wp_jnz]; subst hb; simp

private theorem run_initState_of_initStateImpl_v
    {inPtr workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen) (hw3456 : 3456 ≤ wlen)
    {m_in m_out : Mem 64} {r_is : Bool} {f_isi : Nat}
    (hisi : interpFn kissatModule f_isi fnInitStateImpl
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wlen - 2304), fuel, ()) m_in =
      .ok (r_is, ()) m_out) :
    ∃ f_is, interpFn kissatModule f_is fnInitState
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wlen - 2304), fuel, ()) m_in =
      .ok (r_is, ()) m_out := by
  have hwp_is : Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Internal.kissat_init_state_body
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wlen - 2304), fuel, ()) m_in
      (fun r m' => r = (r_is, ()) ∧ m' = m_out) (fun _ _ _ _ => False) := by
    have := hbuf.work_fit; have _ : 3456 ≤ wlen := hw3456
    unfold Func.wp Src.Internal.kissat_init_state_body
    c0_hstraight
    refine ⟨_, _, runEnv_call_intro (P := fun r m' => r = (r_is, ()) ∧ m' = m_out)
      fnMem_initStateImpl' hisi ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
    rintro r m' ⟨rfl, rfl⟩; c0_hstraight; exact ⟨rfl, rfl⟩
  obtain ⟨f_is, r_out, m_out', hrun_out, hok_out⟩ :=
    interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnInitState_mem hwp_is
  rw [hok_out.1, hok_out.2] at hrun_out; exact ⟨f_is, hrun_out⟩

private theorem initWorkspace_step_of_initState_v
    {inPtr workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen) (hw3456 : 3456 ≤ wlen)
    {m_in m_out : Mem 64} {r_is : Bool}
    (hris : ∃ f_is, interpFn kissatModule f_is fnInitState
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wlen - 2304), fuel, ()) m_in =
      .ok (r_is, ()) m_out) :
    (r_is = false → ∃ f_iw, interpFn kissatModule f_iw fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ())
      m_in = .ok (0#64, ()) m_out) ∧
    (r_is = true → ∀ m_pt,
      (∃ f_ti, interpFn kissatModule f_ti Src.Tiers.fns[0] (workPtr + 2304#64, ()) m_out =
        .ok () m_pt) →
      ∃ f_iw, interpFn kissatModule f_iw fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ())
        m_in = .ok (workPtr + 2304#64, ()) m_pt) := by
  have hfit_w := hbuf.work_fit
  have hwlt : wlen < 2 ^ 64 := by omega
  have hlt_av' : (BitVec.ofNat 64 wlen).ult 3456 = false :=
    bv64_ult_const_false hwlt (by decide : 3456 < 2 ^ 64) hw3456
  have hlt_ov' : ((18446744073709551615 : BitVec 64) - BitVec.ofNat 64 wlen).ult workPtr =
      false :=
    bv64_ult_sub_allOnes_false (BitVec.ofNat 64 wlen) workPtr
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwlt]; omega)
  have hsub_av : BitVec.ofNat 64 wlen - (2304 : BitVec 64) = BitVec.ofNat 64 (wlen - 2304) := by
    apply BitVec.eq_of_toNat_eq
    have h2304 : (2304 : BitVec 64).toNat = 2304 := by decide
    have h2304le : (2304 : BitVec 64) ≤ BitVec.ofNat 64 wlen := by
      rw [BitVec.le_def, h2304, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwlt]; omega
    rw [BitVec.toNat_sub_of_le h2304le, h2304, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hwlt, Nat.mod_eq_of_lt (by omega)]
  rcases hris with ⟨f_is, hris⟩
  let hdr_addr := workPtr + 2304#64
  constructor
  · intro hf_is
    have hwp_iw : Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
        Src.Internal.kissat_init_workspace_body
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
          workPtr, BitVec.ofNat 64 wlen, fuel, ()) m_in
        (fun (r : Tup Val [i64]) m' => r = (0#64, PUnit.unit) ∧ m' = m_out)
        (fun _ _ _ _ => False) := by
      unfold Func.wp Src.Internal.kissat_init_workspace_body
      c0_hstraight; rw [wp_jnz_var1_false_iff_v hlt_av']
      c0_hstraight; rw [wp_jnz_var1_false_iff_v hlt_ov']
      c0_hstraight; rw [show workPtr + (2304 : BitVec 64) = hdr_addr from rfl, hsub_av]
      dsimp only [wp]
      refine ⟨_, _, runEnv_call_intro (P := fun r m' => r = (r_is, ()) ∧ m' = m_out)
          fnInitState_mem hris ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
      rintro r m' ⟨rfl, rfl⟩; c0_hstraight
      refine ⟨fun h => ?_, fun _ => by c0_hstraight; exact ⟨rfl, rfl⟩⟩
      dsimp only [Arg.val] at h; rw [hf_is] at h; cases h
    obtain ⟨f_iw, _, _, hiw_run, hok⟩ :=
      interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnInitWorkspace_mem hwp_iw
    rw [hok.1, hok.2] at hiw_run; exact ⟨f_iw, hiw_run⟩
  · intro ht_is m_pt ⟨f_ti, hti⟩
    have hwp_iw : Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
        Src.Internal.kissat_init_workspace_body
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
          workPtr, BitVec.ofNat 64 wlen, fuel, ()) m_in
        (fun (r : Tup Val [i64]) m' => r = (workPtr + 2304#64, PUnit.unit) ∧ m' = m_pt)
        (fun _ _ _ _ => False) := by
      unfold Func.wp Src.Internal.kissat_init_workspace_body
      c0_hstraight; rw [wp_jnz_var1_false_iff_v hlt_av']
      c0_hstraight; rw [wp_jnz_var1_false_iff_v hlt_ov']
      c0_hstraight; rw [show workPtr + (2304 : BitVec 64) = hdr_addr from rfl, hsub_av]
      dsimp only [wp]
      refine ⟨_, _, runEnv_call_intro (P := fun r m' => r = (r_is, ()) ∧ m' = m_out)
          fnInitState_mem hris ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
      rintro r m' ⟨rfl, rfl⟩; c0_hstraight
      refine ⟨fun _ => ?_, fun h => ?_⟩
      · c0_hstraight
        refine ⟨_, _, runEnv_call_intro (P := fun r' m'' => r' = () ∧ m'' = m_pt)
            fnMem_tiers0' hti ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
        rintro r' m'' ⟨rfl, rfl⟩; c0_hstraight; exact ⟨rfl, rfl⟩
      · dsimp only [Arg.val] at h; rw [ht_is] at h; cases h
    obtain ⟨f_iw, _, _, hiw_run, hok⟩ :=
      interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnInitWorkspace_mem hwp_iw
    rw [hok.1, hok.2] at hiw_run; exact ⟨f_iw, hiw_run⟩

private theorem run_tiers_init_of_hdr_v
    {workPtr : BitVec 64} {hd : FullHdr} {ext : List UInt8} {m_ext m_rest : Mem 64}
    (he_len : ext.length = 2304) (hm_ext : Eq (ext.At workPtr) m_ext)
    (hm_full : (Eq (hd.At (workPtr + 2304#64)) ⋆ Eq m_rest)
      ((hd.At (workPtr + 2304#64)).union m_rest))
    (hdj_e : ((hd.At (workPtr + 2304#64)).union m_rest).inter m_ext = ∅) :
    ∃ m_pt,
      (∃ f_ti, interpFn kissatModule f_ti Src.Tiers.fns[0] (workPtr + 2304#64, ())
        (((hd.At (workPtr + 2304#64)).union m_rest).union m_ext) = .ok () m_pt) ∧
      (Eq (hd.At (workPtr + 2304#64)) ⋆
        Eq ((bytesInt64V (Spec.Tiers.m6InitExt hd.switched)).At workPtr) ⋆
        Eq m_rest) m_pt := by
  let hdr_addr := workPtr + 2304#64
  have heq_base : hdr_addr - 2304#64 = workPtr := BitVec.add_sub_cancel workPtr 2304#64
  have hext_arr : ∃ ew : List (BitVec 64), ew.length = 288 ∧ array64 workPtr ew m_ext :=
    region_to_array64 288 (by decide) ⟨ext, he_len, hm_ext.symm⟩
  obtain ⟨ew, hew_len, hew⟩ := hext_arr
  have hsep_in : (Eq (hd.At hdr_addr) ⋆ array64 (hdr_addr - 2304#64) ew ⋆ Eq m_rest)
      (((hd.At hdr_addr).union m_rest).union m_ext) := by
    rw [heq_base]
    have hs1 : ((Eq (hd.At hdr_addr) ⋆ Eq m_rest) ⋆ array64 workPtr ew)
        (((hd.At hdr_addr).union m_rest).union m_ext) :=
      sep_iff.mpr ⟨_, _, rfl, hdj_e, hm_full, hew⟩
    exact sep_cast hs1 (by ac_rfl)
  let rf : Mem 64 → Prop :=
    bytes hdr_addr ((Spec.FullHdr.toBytes hd).take 560) ⋆
    bytes (hdr_addr + 568#64) ((Spec.FullHdr.toBytes hd).drop 568) ⋆ Eq m_rest
  have hwm : (wmMem false hdr_addr hd.switched ew ⋆ rf)
      (((hd.At hdr_addr).union m_rest).union m_ext) :=
    (congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hdr_addr ew (Eq m_rest)) _).mp hsep_in
  have hwp_ti : fullEnv "kissat_tiers_init" [i64] [] (hdr_addr, ())
      (((hd.At hdr_addr).union m_rest).union m_ext)
      (fun _ m' => (wmMem false hdr_addr hd.switched
        (Spec.Tiers.m6InitExt hd.switched) ⋆ rf) m')
      (fun _ _ _ _ => False) :=
    fullEnv_has_tiers_init' _ _ _ _ ⟨hd.switched, ew, rf, hew_len, hwm, fun m' hm' => hm'⟩
  obtain ⟨hm'_ti, f_ti, hrun_ti⟩ := detOutcome_spec full_moduleOk rfl fnMem_tiers0' hwp_ti
  have hback : (Eq (hd.At hdr_addr) ⋆
      array64 (hdr_addr - 2304#64) (Spec.Tiers.m6InitExt hd.switched) ⋆ Eq m_rest)
      (detOutcome kissatModule Src.Tiers.fns[0] (hdr_addr, ())
        (((hd.At hdr_addr).union m_rest).union m_ext)).2 :=
    (congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hdr_addr
      (Spec.Tiers.m6InitExt hd.switched) (Eq m_rest)) _).mpr hm'_ti
  rw [heq_base] at hback
  have hlen_m6 : 8 * (Spec.Tiers.m6InitExt hd.switched).length ≤ 2 ^ 64 := by
    have hl : (Spec.Tiers.m6InitExt hd.switched).length = 288 :=
      Proofs.Tiers.m6InitExt_len hd.switched
    rw [hl]; decide
  rw [array64_eq_bytesInt64V workPtr _ hlen_m6] at hback
  exact ⟨_, ⟨f_ti, hrun_ti⟩, hback⟩

private theorem same_placement_true_iw_v
    {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (hw3456 : 3456 ≤ wInit.length)
    {m_in₁ m_in₂ mTail₁' : Mem 64} {f_is1 f_is2 : Nat}
    (his1 : interpFn kissatModule f_is1 fnInitState
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wInit.length - 2304), fuel, ())
      ((cnfBytes.At inPtr).union (((wInit.drop 2304).take 1152 ++ wInit.drop 3456).At
        (workPtr + 2304#64))) = .ok (true, ()) mTail₁')
    (his1_f : interpFn kissatModule f_is1 fnInitState
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wInit.length - 2304), fuel, ()) m_in₁ =
      .ok (true, ()) (mTail₁'.union ((wInit.take 2304).At workPtr)))
    (his2_f : interpFn kissatModule f_is2 fnInitState
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
        workPtr + 2304#64, BitVec.ofNat 64 (wInit.length - 2304), fuel, ()) m_in₂ =
      .ok (true, ()) (mTail₁'.union ((wInit.take 2304).At workPtr)))
    (hdj_1 : mTail₁'.inter ((wInit.take 2304).At workPtr) = ∅) :
    ∃ m_pt,
      (∃ f_iw1, interpFn kissatModule f_iw1 fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
          workPtr, BitVec.ofNat 64 wInit.length, fuel, ()) m_in₁ =
        .ok (workPtr + 2304#64, ()) m_pt) ∧
      (∃ f_iw2, interpFn kissatModule f_iw2 fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length,
          workPtr, BitVec.ofNat 64 wInit.length, fuel, ()) m_in₂ =
        .ok (workPtr + 2304#64, ()) m_pt) := by
  have hfit_c := hbuf.in_fit; have hfit_w := hbuf.work_fit
  let ext := wInit.take 2304
  let hdr_addr := workPtr + 2304#64
  let bs1 := (wInit.drop 2304).take 1152
  let tail := wInit.drop 3456
  have he_len : ext.length = 2304 := List.length_take_of_le (by omega)
  have hbs1_len : bs1.length = 1152 := by
    dsimp only [bs1]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have htail_len : tail.length = wInit.length - 3456 := List.length_drop
  have hhdr_nat : hdr_addr.toNat = workPtr.toNat + 2304 := by
    dsimp only [hdr_addr]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 2304 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hav_toNat : (BitVec.ofNat 64 (wInit.length - 2304)).toNat = wInit.length - 2304 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbt_len : (bs1 ++ tail).length = wInit.length - 2304 := by
    rw [List.length_append, hbs1_len, htail_len]; omega
  have hdj_bt : (cnfBytes.At inPtr).inter ((bs1 ++ tail).At hdr_addr) = ∅ := by
    refine bytes_At_inter_empty hfit_c (by rw [hbt_len, hhdr_nat]; omega)
      (by rcases hdj with h | h | h | h
          · exact .inl h
          · omega
          · exact .inr (.inr (.inl (by rw [hhdr_nat]; omega)))
          · exact .inr (.inr (.inr (by rw [hbt_len, hhdr_nat]; omega))))
  have hmTail_sep : (bytes inPtr cnfBytes ⋆
      region hdr_addr (BitVec.ofNat 64 (wInit.length - 2304)).toNat ⋆ emp)
      ((cnfBytes.At inPtr).union ((bs1 ++ tail).At hdr_addr)) := by
    rw [sep_emp, hav_toNat]
    exact sep_iff.mpr ⟨_, _, rfl, hdj_bt, rfl, ⟨bs1 ++ tail, hbt_len, rfl⟩⟩
  let Q_is : Post [.bool] := fun ok m' =>
    if ok.1 then
      ∃ (hd : FullHdr)
        (a : Spec.Internal.InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
          hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat
          hd.scratch_cap.toNat) (j : Nat) (rest : List UInt8),
        Spec.Internal.InitStateHdrOk hd hdr_addr (wInit.length - 2304) inPtr cnfBytes
          j rest fuel ∧
        (bytes inPtr cnfBytes ⋆ Eq (hd.At hdr_addr) ⋆
          Spec.Internal.initStateArrsMem hd (wInit.length - 2304) a ⋆ emp) m'
    else True
  have hwp_is : fullEnv "kissat_init_state" [i64, i64, i64, i64, i64] [.bool]
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, hdr_addr,
        BitVec.ofNat 64 (wInit.length - 2304), fuel, ())
      ((cnfBytes.At inPtr).union ((bs1 ++ tail).At hdr_addr))
      Q_is (fun _ _ _ _ => False) :=
    fullEnv_has_init_state _ _ _ _
      ⟨cnfBytes, emp, rfl, hfit_c, (by omega),
        by rw [hav_toNat]; omega, hmTail_sep,
        fun _ _ _ => by dsimp only [Q_is]; exact trivial,
        fun hd a j rest _ hsOk hm' => by
          dsimp only [Q_is]; rw [hav_toNat] at hsOk hm'; exact ⟨hd, a, j, rest, hsOk, hm'⟩⟩
  obtain ⟨hq_is, _, _⟩ := detOutcome_spec full_moduleOk rfl fnInitState_mem hwp_is
  rw [detOutcome_eq_of_interpFn his1] at hq_is
  have hq_t : ∃ (hd : FullHdr)
      (a : Spec.Internal.InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
        hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat
        hd.scratch_cap.toNat) (j : Nat) (rest : List UInt8),
      Spec.Internal.InitStateHdrOk hd hdr_addr (wInit.length - 2304) inPtr cnfBytes
        j rest fuel ∧
      (bytes inPtr cnfBytes ⋆ Eq (hd.At hdr_addr) ⋆
        Spec.Internal.initStateArrsMem hd (wInit.length - 2304) a ⋆ emp) mTail₁' := by
    simpa only [Q_is, ite_true] using hq_is
  obtain ⟨hd, a, _, _, _, hm_tail'⟩ := hq_t
  have hm_hd : (Eq (hd.At hdr_addr) ⋆
      (bytes inPtr cnfBytes ⋆ Spec.Internal.initStateArrsMem hd (wInit.length - 2304) a))
      mTail₁' := by rw [sep_emp] at hm_tail'; exact sep_cast hm_tail' (by ac_rfl)
  obtain ⟨m_rest, hm_rest_eq, hdj_rest, _⟩ := sep_eq_eq_l hm_hd
  have hm_split : (Eq (hd.At hdr_addr) ⋆ Eq m_rest) mTail₁' :=
    by rw [hm_rest_eq]; exact sep_iff.mpr ⟨_, _, rfl, hdj_rest, rfl, rfl⟩
  rw [hm_rest_eq] at hm_split hdj_1
  obtain ⟨m_pt, hti, _⟩ := run_tiers_init_of_hdr_v he_len rfl hm_split hdj_1
  rw [← hm_rest_eq] at hti
  exact ⟨m_pt,
    (initWorkspace_step_of_initState_v hbuf hw3456 ⟨f_is1, his1_f⟩).2 rfl _ hti,
    (initWorkspace_step_of_initState_v hbuf hw3456 ⟨f_is2, his2_f⟩).2 rfl _ hti⟩

private theorem vibesat_scalar_fail_sub2_eq
    {inPtr workPtr : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (hw3456 : 3456 ≤ wInit.length)
    {d' : KissatDimacs} {mTail₁' mTail₂' : Mem 64}
    (hm1 : (bytes inPtr cnfBytes ⋆ Eq (d'.At (workPtr + 2304#64)) ⋆
      Eq (hdrRangeMem (workPtr + 2304#64) ((wInit.drop 2304).take 1152) 4 140 false) ⋆
      Eq (hdrRangeMem (workPtr + 2304#64) ((wInit.drop 2304).take 1152) 4 140 true) ⋆
      Eq ((wInit.drop 3456).At (workPtr + 2304#64 + 1152#64))) mTail₁')
    (hm2 : (bytes inPtr cnfBytes ⋆ Eq (d'.At (workPtr + 2304#64)) ⋆
      Eq (hdrRangeMem (workPtr + 2304#64) ((wInit.drop 2304).take 1152) 4 140 false) ⋆
      Eq (hdrRangeMem (workPtr + 2304#64)
        (((canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length wInit.length)
          wInit).drop 2304).take 1152) 4 140 true) ⋆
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
  let bs1 := (wInit.drop 2304).take 1152
  let bs2 := ((canonWorkInit ρ wInit).drop 2304).take 1152
  let tail := wInit.drop 3456
  have hw_len_c : (canonWorkInit ρ wInit).length = wInit.length := canonWorkInit_length ρ wInit
  have he_eq : (canonWorkInit ρ wInit).take 2304 = ext := canonWorkInit_take_2304_v ρ wInit
  have he_len : ext.length = 2304 := List.length_take_of_le (by omega)
  have hbs1 : bs1.length = 1152 := by
    dsimp only [bs1]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have hbs2 : bs2.length = 1152 := by
    dsimp only [bs2]; rw [List.length_take_of_le (by rw [List.length_drop, hw_len_c]; omega)]
  have htail_len : tail.length = wInit.length - 3456 := List.length_drop
  have hh_nat : hdr_addr.toNat = workPtr.toNat + 2304 := by
    dsimp only [hdr_addr]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 2304 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hfit_h1152 : hdr_addr.toNat + 1152 < 2 ^ 64 := by omega
  have hfalse_eq : hdrRangeMem hdr_addr bs2 4 140 false =
      hdrRangeMem hdr_addr bs1 4 140 false := by
    dsimp only [bs1, bs2]
    exact (canonWorkInit_hdrRangeMem_false (inPtr := inPtr) (workPtr := workPtr)
      (hdr_addr := hdr_addr) (cnfBytes := cnfBytes) hw3456).symm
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
    framecalc using hm'
  obtain ⟨m_h1, hmh1_sep, hm1_re⟩ := pack_hdr hm1
  rw [← hfalse_eq] at hm2
  obtain ⟨m_h2, hmh2_sep, hm2_re⟩ := pack_hdr hm2
  have hfit_h1152_le : hdr_addr.toNat + 1152 ≤ 2 ^ 64 := Nat.le_of_lt hfit_h1152
  obtain ⟨hd1, _, hd1_non41, hm_hd1⟩ := fullHdr_of_dimacs_range hbs1 hfit_h1152_le hmh1_sep
  obtain ⟨hd2, _, hd2_non41, hm_hd2⟩ := fullHdr_of_dimacs_range hbs2 hfit_h1152_le hmh2_sep
  have hcombine : ∀ {hd : FullHdr} {m_tail m_h : Mem 64},
      Eq (hd.At hdr_addr) m_h →
      (bytes inPtr cnfBytes ⋆ Eq m_h ⋆ Eq (tail.At (hdr_addr + 1152#64))) m_tail →
      (bytes inPtr cnfBytes ⋆ bytes workPtr (ext ++ hd.toBytes ++ tail))
        (m_tail.union (ext.At workPtr)) := by
    intro hd m_tail m_h hh hm_t
    have hhd_len : hd.toBytes.length = 1152 := FullHdr.toBytes_length hd
    have hm_h_eq : m_h = hd.toBytes.At hdr_addr := hh.symm
    have hm_t' : (bytes inPtr cnfBytes ⋆ bytes hdr_addr hd.toBytes ⋆
        bytes (hdr_addr + 1152#64) tail) m_tail := by rw [hm_h_eq] at hm_t; exact hm_t
    have hdj_te : m_tail.inter (ext.At workPtr) = ∅ := by
      have hdj_cw : (cnfBytes.At inPtr).inter (ext.At workPtr) = ∅ :=
        bytes_At_inter_empty hfit_c (by omega)
          (by rcases hdj with h | h | h | h
              · exact .inl h
              · omega
              · exact .inr (.inr (.inl h))
              · exact .inr (.inr (.inr (by omega))))
      have hdj_he : ((hd.toBytes).At hdr_addr).inter (ext.At workPtr) = ∅ :=
        bytes_At_inter_empty (by rw [hhd_len]; exact hfit_h1152) (by omega)
          (.inr (.inr (.inr (by rw [hh_nat, he_len]; omega))))
      have htail_nat : (hdr_addr + 1152#64).toNat = workPtr.toNat + 3456 := by
        rw [BitVec.toNat_add, hh_nat, show (1152#64 : BitVec 64).toNat = 1152 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hdj_le : (tail.At (hdr_addr + 1152#64)).inter (ext.At workPtr) = ∅ :=
        bytes_At_inter_empty (by rw [htail_nat, htail_len]; omega) (by omega)
          (.inr (.inr (.inr (by rw [htail_nat, he_len]; omega))))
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
      bytes_append_sep_mem he_len rfl (by rw [he_len, hhd_len]; omega)
    have happ2 : bytes workPtr ((ext ++ hd.toBytes) ++ tail) =
        (bytes workPtr (ext ++ hd.toBytes) ⋆ bytes (hdr_addr + 1152#64) tail) := by
      have hsep := Mem.At_append_sep (ext ++ hd.toBytes) tail workPtr
        (by rw [List.length_append, he_len, hhd_len, htail_len]; omega)
      have ha_eq : workPtr + BitVec.ofNat 64 (ext ++ hd.toBytes).length = hdr_addr + 1152#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [List.length_append, he_len, hhd_len, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 3456 < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
          BitVec.toNat_add, hh_nat, show (1152#64 : BitVec 64).toNat = 1152 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      rwa [ha_eq] at hsep
    have hm_re : (bytes inPtr cnfBytes ⋆ ((bytes workPtr ext ⋆ bytes hdr_addr hd.toBytes) ⋆
        bytes (hdr_addr + 1152#64) tail)) (m_tail.union (ext.At workPtr)) := by
      framecalc using hm_all
    rw [← happ1, ← happ2] at hm_re; exact hm_re
  let wOut₁ := ext ++ hd1.toBytes ++ tail
  let wOut₂ := ext ++ hd2.toBytes ++ tail
  have hm1_out := hcombine hm_hd1 hm1_re
  have hm2_out : (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂) m₂ := by
    dsimp only [m₂]; rw [he_eq]; exact hcombine hm_hd2 hm2_re
  have hl1 : wOut₁.length = wInit.length := by
    rw [List.length_append, List.length_append, he_len, FullHdr.toBytes_length, htail_len]; omega
  have hl2 : wOut₂.length = wInit.length := by
    rw [List.length_append, List.length_append, he_len, FullHdr.toBytes_length, htail_len]; omega
  have hehd1 : (ext ++ hd1.toBytes).length = 3456 := by
    rw [List.length_append, he_len, FullHdr.toBytes_length]
  have hehd2 : (ext ++ hd2.toBytes).length = 3456 := by
    rw [List.length_append, he_len, FullHdr.toBytes_length]
  refine ⟨wOut₁, wOut₂, hl1, hl2, hm1_out, hm2_out, hl1.trans hl2.symm, fun off hoff hsc => ?_⟩
  by_cases hlt2304 : off < 2304
  · dsimp only [wOut₁, wOut₂]
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  · by_cases hlt3456 : off < 3456
    · have hge2304 : 2304 ≤ off := by omega
      let q := (off - 2304) / 8; let k := (off - 2304) % 8
      have hqk : 8 * q + k = off - 2304 := by omega
      have hq144 : q < 144 := by omega
      have hk8 : k < 8 := Nat.mod_lt _ (by decide)
      have hnot41 : q ∉ fullHdrDataPtrQs := by
        unfold isKissatScalarOff at hsc
        simp only [decide_eq_true hge2304, decide_eq_true hlt3456, Bool.and_self, ↓reduceIte]
          at hsc
        intro hm41
        have hc : kissatHdrPtrSlots.contains q = true := by
          rw [List.contains_iff_mem]
          have hqs : kissatHdrPtrSlots = 2 :: fullHdrDataPtrQs := by decide
          rw [hqs]; exact List.mem_cons_of_mem _ hm41
        have hsc' : (!kissatHdrPtrSlots.contains ((off - 2304) / 8)) = true := by
          simpa [isKissatScalarOff, hge2304, hlt3456] using hsc
        rw [show (off - 2304) / 8 = q from rfl, hc] at hsc'; cases hsc'
      have hslice_hd : (hd1.toBytes.drop (8 * q)).take 8 = (hd2.toBytes.drop (8 * q)).take 8 := by
        rw [hd1_non41 q hq144 hnot41, hd2_non41 q hq144 hnot41]
        by_cases hq4 : q < 4
        · simp only [hq4, ↓reduceIte]
        · simp only [hq4, ↓reduceIte]
          apply List.ext_getElem?; intro idx
          by_cases hidx : idx < 8
          · rw [List.getElem?_take_of_lt hidx, List.getElem?_take_of_lt hidx,
              List.getElem?_drop, List.getElem?_drop]
            dsimp only [bs1, bs2]
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
              List.getElem?_drop, List.getElem?_drop,
              show 2304 + (8 * q + idx) = 2304 + 8 * q + idx by omega]
            have hsc_idx : isKissatScalarOff (2304 + 8 * q + idx) = true := by
              have hnq : ¬ q ∈ kissatHdrPtrSlots := by
                intro hm
                have hqs : kissatHdrPtrSlots = 2 :: fullHdrDataPtrQs := by decide
                rw [hqs, List.mem_cons] at hm
                exact hm.elim (by omega) hnot41
              have h1 : decide (2304 ≤ 2304 + 8 * q + idx) = true := decide_eq_true (by omega)
              have h2 : decide (2304 + 8 * q + idx < 3456) = true := decide_eq_true (by omega)
              have hq_eq : (2304 + 8 * q + idx - 2304) / 8 = q := by omega
              have hc : kissatHdrPtrSlots.contains q = false :=
                Bool.eq_false_iff.mpr fun h => hnq (List.contains_iff_mem.mp h)
              simp only [isKissatScalarOff, h1, h2, hq_eq, Bool.and_self, ↓reduceIte, hc]; rfl
            exact (canonWorkInit_scalar ρ wInit hsc_idx).symm
          · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
              List.getElem?_eq_none (by simp only [List.length_take]; omega)]
      have hh1_q : hd1.toBytes[off - 2304]? = ((hd1.toBytes.drop (8 * q)).take 8)[k]? := by
        rw [List.getElem?_take_of_lt hk8, List.getElem?_drop, hqk]
      have hh2_q : hd2.toBytes[off - 2304]? = ((hd2.toBytes.drop (8 * q)).take 8)[k]? := by
        rw [List.getElem?_take_of_lt hk8, List.getElem?_drop, hqk]
      have hd_eq_off : hd1.toBytes[off - 2304]? = hd2.toBytes[off - 2304]? := by
        rw [hh1_q, hh2_q, hslice_hd]
      have hw1 : wOut₁[off]? = hd1.toBytes[off - 2304]? := by
        dsimp only [wOut₁]
        rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), he_len]
      have hw2 : wOut₂[off]? = hd2.toBytes[off - 2304]? := by
        dsimp only [wOut₂]
        rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), he_len]
      rw [hw1, hw2]; exact hd_eq_off
    · dsimp only [wOut₁, wOut₂]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        hehd1, hehd2]

/-! ## 1. `vibesat_solve_bytes_wasm` Same-Placement Canonicalization & Carving Step -/

private theorem fnMem_initWorkspace_v {topoMod : Module} :
    fnInitWorkspace ∈ (vibesatLinkedMod topoMod).fns :=
  kissat40Fns_sub_vibesat (by
    unfold kissat40Fns
    simp [findFnByName_mem (xs := Src.Internal.fns) (name := "kissat_init_workspace") rfl])

public theorem fnMem_parseHeader_v {topoMod : Module} :
    Src.Dimacs.fns[5] ∈ (vibesatLinkedMod topoMod).fns :=
  kissat40Fns_sub_vibesat (by unfold kissat40Fns; simp [List.getElem_mem])

public theorem fnMem_fixedBytes_v {topoMod : Module} :
    Src.Internal.fns[10] ∈ (vibesatLinkedMod topoMod).fns :=
  kissat40Fns_sub_vibesat (by unfold kissat40Fns; simp [List.getElem_mem])

private theorem vibesat_solve_bytes_wasm_iw0_eq {wm : WModule} {topoMod : Module} {wf : WFunc}
    (hv : validateModule wm = true) (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel vmCtx : BitVec 64} {cnfBytes : List UInt8} {ka : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length ka) (hka : 3456 ≤ ka)
    (hfl0 : fuel ≠ 0#64) {m m_iw : Mem 64} {f_iw : Nat}
    (hiw : interpFn kissatModule f_iw fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, ()) m =
      .ok (0#64, ()) m_iw) :
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m =
      ((0#64, ()), m_iw) := by
  have hiw_v : interpFn (vibesatLinkedMod topoMod) f_iw fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, ()) m =
      .ok (0#64, ()) m_iw :=
    interpFn_kissat40_to_vibesat hnd (by
      unfold kissat40Fns
      simp [findFnByName_mem (xs := Src.Internal.fns) (name := "kissat_init_workspace") rfl]) hiw
  have hModOk := runEnv_vibesat_moduleOk hv hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
    hops_g
  have hfit_c := hbuf.in_fit; have hfit_w := hbuf.work_fit
  have hwp : Func.wp (Env.ofModule (vibesatLinkedMod topoMod) (runEnv (vibesatLinkedMod topoMod)))
      vibesat_solve_bytes_wasm_body
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m
      (fun r m' => r = (0#64, ()) ∧ m' = m_iw) (fun _ _ _ _ => False) := by
    have hfl_b : (fuel == 0#64) = false := beq_false_of_ne hfl0
    have hcb : (inPtr == 0#64) = false := beq_false_of_ne hbuf.1
    have hwb : (workPtr == 0#64) = false := beq_false_of_ne hbuf.2.1
    have hc_ov : ((~~~(0 : BitVec 64) - inPtr).ult (BitVec.ofNat 64 cnfBytes.length)) = false :=
      bv64_ugt_sub_allOnes_false inPtr _
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hfit_c)
    have hw_ov : ((~~~(0 : BitVec 64) - workPtr).ult (BitVec.ofNat 64 ka)) = false :=
      bv64_ugt_sub_allOnes_false workPtr _
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hfit_w)
    have hpad0 : (8 - (workPtr &&& 7)) &&& 7 = 0 :=
      bv64_mod8_0 (by have := hbuf.2.2.1; omega)
    have hka_lt : (BitVec.ofNat 64 ka).ult (0#64 + 3456#64) = false :=
      bv64_ult_const_false (by omega) (by decide : 3456 < 2 ^ 64) hka
    unfold Func.wp vibesat_solve_bytes_wasm_body
    c0_hstraight
    refine wp_jnz_iff (fuel = 0#64) (by simp [Arg.val, beq_iff_eq])
      (fun h => absurd h hfl0) fun _ => ?_
    c0_hstraight
    refine wp_jnz_iff (inPtr = 0#64) (by simp [Arg.val, beq_iff_eq])
      (fun h => absurd h hbuf.1) fun _ => ?_
    c0_hstraight
    refine wp_jnz_iff (workPtr = 0#64) (by simp [Arg.val, beq_iff_eq])
      (fun h => absurd h hbuf.2.1) fun _ => ?_
    c0_hstraight
    refine wp_jnz_false hc_ov ?_
    c0_hstraight
    refine wp_jnz_false hw_ov ?_
    c0_hstraight
    simp only [hpad0]
    refine wp_jnz_false hka_lt ?_
    c0_hstraight
    rw [show workPtr + (0 : BitVec 64) = workPtr from BitVec.add_zero _,
      show BitVec.ofNat 64 ka - (0 : BitVec 64) = BitVec.ofNat 64 ka from BitVec.sub_zero _]
    dsimp only [wp]
    refine ⟨_, _, runEnv_vibesat_call_intro (P := fun r m' => r = (0#64, ()) ∧ m' = m_iw)
        (X := fun _ _ _ _ => False) hModOk.nodup fnMem_initWorkspace_v hiw_v ⟨rfl, rfl⟩,
      ?_, fun _ _ _ _ h => h⟩
    rintro ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩
    injection hr with hr'; subst hr'; subst hm'; dsimp only; c0_hstraight
    dsimp only [Op.wp, OpCode.wp, Ty.hasFloat, liftCmp, CmpOp.evalBits, Arg.val, vals]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩
  obtain ⟨_, _, _, hrun, hok⟩ :=
    interpFn_terminates_of_wp hModOk rfl (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hwp
  rw [detOutcome_eq_of_interpFn hrun, hok.1, hok.2]; rfl

private theorem runEnv_vibesat_call_extract {M : Module} (hnd : M.namesNodup)
    {fn : Fn} (hfn : fn ∈ M.fns) {args : Tup Val fn.as} {m : Mem 64}
    {P : Post fn.rs} {X : XPost} {f0 : Nat} {r0 : Tup Val fn.rs} {m0 : Mem 64}
    (hdet0 : interpFn M f0 fn args m = .ok r0 m0)
    (hcall : (Env.ofModule M (runEnv M)) fn.name fn.as fn.rs args m P X) : P r0 m0 := by
  rcases hcall with ⟨_, fn1, f1, res1, hlu, hrun1, hnot, hp⟩
  rw [lookupFn_of_mem hnd hfn, Option.some.injEq] at hlu; subst hlu
  change interpFn M f1 fn args m = res1 at hrun1
  have h1 := interpFn_mono (Nat.le_max_left f0 f1) (by rw [hdet0]; intro h; cases h)
  have h2 := interpFn_mono (Nat.le_max_right f0 f1) (by rw [hrun1]; exact hnot)
  rw [hdet0] at h1; rw [hrun1] at h2
  have heq : res1 = .ok r0 m0 := h2.symm.trans h1
  rw [heq] at hp; exact hp

local macro "unfold_h2" : tactic => `(tactic| repeat (first
  | rw [LeanQbe.T.op1_eq_mk] at h2 | rw [LeanQbe.T.op2_eq_mk] at h2
  | rw [LeanQbe.T.wp_let_cmp_eq] at h2 | rw [LeanQbe.T.wp_let_not_eq] at h2
  | rw [LeanQbe.T.wp_let_sub_eq] at h2 | rw [LeanQbe.T.wp_let_and_eq] at h2
  | rw [LeanQbe.T.wp_let_add_eq] at h2 | rw [hf_ty, h_if] at h2 | rw [cast_eq] at h2))

private theorem vibesat_solve_bytes_wasm_eq_of_iw_eq {wm : WModule} {topoMod : Module}
    {wf : WFunc} (hv : validateModule wm = true)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel vmCtx : BitVec 64} {cnfBytes : List UInt8} {ka : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length ka) (hka : 3456 ≤ ka) (hfl0 : fuel ≠ 0#64)
    {m₁ m₂ m_pt : Mem 64} {f_sb2 f_iw1 f_iw2 : Nat}
    (hrun2 : interpFn (vibesatLinkedMod topoMod) f_sb2 fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m₂ =
      .ok (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).1
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).2)
    (hiw1 : interpFn kissatModule f_iw1 fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, ()) m₁ =
      .ok (workPtr + 2304#64, ()) m_pt)
    (hiw2 : interpFn kissatModule f_iw2 fnInitWorkspace
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, ()) m₂ =
      .ok (workPtr + 2304#64, ()) m_pt) :
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m₁ =
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
      m₂ := by
  have hiw1_v := interpFn_kissat40_to_vibesat hnd
    (by unfold kissat40Fns
        simp [findFnByName_mem (xs := Src.Internal.fns) (name := "kissat_init_workspace") rfl]) hiw1
  have hiw2_v := interpFn_kissat40_to_vibesat hnd
    (by unfold kissat40Fns
        simp [findFnByName_mem (xs := Src.Internal.fns) (name := "kissat_init_workspace") rfl]) hiw2
  have hModOk := runEnv_vibesat_moduleOk hv hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
    hops_g
  have h2 := hModOk.ofModule.wp_mem (fnVibesatSolveBytesWasm_mem (topoMod := topoMod))
    (runEnv_vibesat_call_intro
      (P := fun r m' =>
        r = (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).1 ∧
        m' = (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).2)
      (X := fun _ _ _ _ => False)
      hModOk.nodup (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hrun2 ⟨rfl, rfl⟩)
  rw [show fnVibesatSolveBytesWasm.body = vibesat_solve_bytes_wasm_body from rfl] at h2
  unfold Func.wp vibesat_solve_bytes_wasm_body at h2
  have hwp : Func.wp (Env.ofModule (vibesatLinkedMod topoMod) (runEnv (vibesatLinkedMod topoMod)))
      vibesat_solve_bytes_wasm_body
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m₁
      (fun r m' => r = (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).1 ∧
        m' = (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).2)
      (fun _ _ _ _ => False) := by
    unfold Func.wp vibesat_solve_bytes_wasm_body
    have hf_ty : Ty.hasFloat i64 = false := rfl
    have h_if : ∀ {A : Prop}, (if false then False else A) = A := fun {_} => rfl
    have hfl_b : (fuel == 0#64) = false := beq_false_of_ne hfl0
    have hcb : (inPtr == 0#64) = false := beq_false_of_ne hbuf.1
    have hwb : (workPtr == 0#64) = false := beq_false_of_ne hbuf.2.1
    have hc_ov : ((~~~(0 : BitVec 64) - inPtr).ult (BitVec.ofNat 64 cnfBytes.length)) = false :=
      bv64_ugt_sub_allOnes_false inPtr _ (by
        have := hbuf.in_fit; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact this)
    have hw_ov : ((~~~(0 : BitVec 64) - workPtr).ult (BitVec.ofNat 64 ka)) = false :=
      bv64_ugt_sub_allOnes_false workPtr _ (by
        have := hbuf.work_fit; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact this)
    have hpad0 : (8 - (workPtr &&& 7)) &&& 7 = 0 :=
      bv64_mod8_0 (by have := hbuf.2.2.1; omega)
    have hka_lt : (BitVec.ofNat 64 ka).ult (0#64 + 3456#64) = false := by
      have := hbuf.work_fit; exact bv64_ult_const_false (by omega) (by decide : 3456 < 2 ^ 64) hka
    unfold_h2; c0_hstraight
    have h2 := h2.2 (by simp only [Arg.val, liftCmp, CmpOp.evalBits]; exact hfl_b)
    refine wp_jnz_false hfl_b ?_; unfold_h2; c0_hstraight
    have h2 := h2.2 (by simp only [Arg.val, liftCmp, CmpOp.evalBits]; exact hcb)
    refine wp_jnz_false hcb ?_; unfold_h2; c0_hstraight
    have h2 := h2.2 (by simp only [Arg.val, liftCmp, CmpOp.evalBits]; exact hwb)
    refine wp_jnz_false hwb ?_; unfold_h2; c0_hstraight
    have h2 := h2.2 (by simp only [Arg.val, liftCmp, lift1, lift2, CmpOp.evalBits]; exact hc_ov)
    refine wp_jnz_false hc_ov ?_; unfold_h2; c0_hstraight
    have h2 := h2.2 (by simp only [Arg.val, liftCmp, lift1, lift2, CmpOp.evalBits]; exact hw_ov)
    refine wp_jnz_false hw_ov ?_; unfold_h2; c0_hstraight
    have hlt_a : ((BitVec.ofNat 64 ka).ult ((8 - (workPtr &&& 7) &&& 7) + 3456)) = false := by
      rw [hpad0, show (0 : BitVec 64) + 3456 = 3456 from rfl]; exact hka_lt
    have h2 := h2.2 (by simp only [Arg.val, liftCmp, lift2, CmpOp.evalBits]; exact hlt_a)
    refine wp_jnz_false hlt_a ?_; unfold_h2
    simp only [LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.OpCode.wp, LeanQbe.T.vals_cons,
      LeanQbe.T.vals_nil, LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Ty.hasFloat,
      Bool.false_eq_true, ite_false, LeanQbe.T.lift2, hpad0,
      show workPtr + (0 : BitVec 64) = workPtr from BitVec.add_zero workPtr,
      show BitVec.ofNat 64 ka - (0 : BitVec 64) = BitVec.ofNat 64 ka from BitVec.sub_zero _] at h2
    c0_hstraight
    rw [hpad0, show workPtr + (0 : BitVec 64) = workPtr from BitVec.add_zero workPtr,
      show BitVec.ofNat 64 ka - (0 : BitVec 64) = BitVec.ofNat 64 ka from BitVec.sub_zero _]
    obtain ⟨_, _, hcall_iw, hcont_iw, _⟩ := h2
    exact ⟨_, _, runEnv_vibesat_call_intro hModOk.nodup fnMem_initWorkspace_v hiw1_v
      (runEnv_vibesat_call_extract hModOk.nodup fnMem_initWorkspace_v hiw2_v hcall_iw), hcont_iw,
      fun _ _ _ _ h => h⟩
  obtain ⟨f1, r1, m1', h1, hok1⟩ :=
    interpFn_terminates_of_wp hModOk rfl (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hwp
  rw [detOutcome_eq_of_interpFn h1, detOutcome_eq_of_interpFn hrun2, hok1.1, hok1.2]

public theorem vibesat_wasmMemInv_recombine {carve : Bool} {inPtr workPtr memLen' : BitVec 64}
    {cnfBytes : List UInt8} {wlen : Nat} {m : Mem 64}
    (hfit_w : workPtr.toNat + wlen < 2 ^ 64) (hsh : VibesatCarveShape carve wlen)
    (hinv : if carve then
      WasmMemInv true (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen))
        (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)) memLen'
        (BitVec.ofNat 64 (vibesatWasmBytes wlen))
        (fun hm => (solveBytesMem inPtr workPtr cnfBytes (vibesatWasmMemOff wlen) ⋆
          (region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) +
            BitVec.ofNat 64 (vibesatWasmBytes wlen))
            (vibesatVmBaseOff wlen - (vibesatWasmMemOff wlen + vibesatWasmBytes wlen)) ⋆
          region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) + 24#64)
            (wlen - (vibesatVmBaseOff wlen + 24)))) hm) m
    else
      WasmMemInv false 0#64 0#64 0#64 0#64
        (fun hm => (solveBytesMem inPtr workPtr cnfBytes wlen ⋆ emp) hm) m) :
    ∃ wOut : List UInt8, wOut.length = wlen ∧ (bytes inPtr cnfBytes ⋆ bytes workPtr wOut) m := by
  cases hcarve : carve <;> rw [hcarve] at hinv
  · simp only [Bool.false_eq_true, ↓reduceIte, WasmMemInv, sep_emp, Solver.solveBytesMem] at hinv
    have hrev : (region workPtr wlen ⋆ bytes inPtr cnfBytes) m := by rw [sep_comm]; exact hinv
    obtain ⟨wOut, hwlen, hm⟩ := region_sep_elim hrev
    exact ⟨wOut, hwlen, by change (bytes workPtr wOut ⋆ bytes inPtr cnfBytes) m at hm
                           rw [sep_comm]; exact hm⟩
  · simp only [↓reduceIte, WasmMemInv] at hinv
    rcases hinv with ⟨_, hm_cells⟩
    have hs := hsh.2 hcarve
    have hvm := vibesatVmBaseOff_bounds hs.1
    have hwb_b := vibesatWasmBytes_bounds wlen
    let off_w := vibesatWasmMemOff wlen; let wbytes := vibesatWasmBytes wlen
    let off_v := vibesatVmBaseOff wlen
    let b2 := workPtr + BitVec.ofNat 64 off_w; let b3 := b2 + BitVec.ofNat 64 wbytes
    let gap1 := off_v - (off_w + wbytes); let vm := workPtr + BitVec.ofNat 64 off_v
    let tailRem := wlen - (off_v + 24)
    have hwb_le_v : wbytes ≤ off_v := by dsimp only [wbytes, vibesatWasmBytes]; omega
    have hwo_le : off_w + wbytes ≤ off_v := by dsimp only [off_w, vibesatWasmMemOff]; omega
    have hwb_toNat : (BitVec.ofNat 64 wbytes).toNat = wbytes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsum : off_w + (wbytes + (gap1 + (24 + tailRem))) = wlen := by omega
    have hm_cells' : ((cell64 vm b2 ⋆ cell64 (vm + 8#64) memLen' ⋆
          cell64 (vm + 16#64) (BitVec.ofNat 64 wbytes)) ⋆
        (region b2 wbytes ⋆ bytes inPtr cnfBytes ⋆ region workPtr off_w ⋆
          region b3 gap1 ⋆ region (vm + 24#64) tailRem)) m := by
      rw [hwb_toNat] at hm_cells
      have hm_c0 : ((cell64 vm b2 ⋆ cell64 (vm + 8#64) memLen' ⋆
            cell64 (vm + 16#64) (BitVec.ofNat 64 wbytes)) ⋆ region b2 wbytes ⋆
          (solveBytesMem inPtr workPtr cnfBytes off_w ⋆
            (region b3 gap1 ⋆ region (vm + 24#64) tailRem))) m := hm_cells
      dsimp only [Solver.solveBytesMem] at hm_c0
      framecalc using hm_c0
    have hm_r24 : (region vm 24 ⋆
        (region b2 wbytes ⋆ bytes inPtr cnfBytes ⋆ region workPtr off_w ⋆
          region b3 gap1 ⋆ region (vm + 24#64) tailRem)) m :=
      sep_mono (fun _ h => cells3_to_region24 h) hm_cells'
    have h1 := region_split (a := vm) (n1 := 24) (n2 := tailRem) (by
      have hvm_nat : vm.toNat = workPtr.toNat + off_v := by
        dsimp only [vm, off_v]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      omega)
    have h2 := region_split (a := b3) (n1 := gap1) (n2 := 24 + tailRem) (by
      have hb3_nat : b3.toNat = workPtr.toNat + off_w + wbytes := by
        dsimp only [b3, b2, off_w, wbytes]
        rw [bv64_add_ofNat_assoc_b, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      omega)
    have h3 := region_split (a := b2) (n1 := wbytes) (n2 := gap1 + (24 + tailRem)) (by
      have hb2_nat : b2.toNat = workPtr.toNat + off_w := by
        dsimp only [b2, off_w]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      omega)
    have h4 := region_split (a := workPtr) (n1 := off_w)
      (n2 := wbytes + (gap1 + (24 + tailRem))) (by omega)
    have hvm_eq : b3 + BitVec.ofNat 64 gap1 = vm := by
      dsimp only [b3, b2, vm, gap1]
      rw [bv64_add_ofNat_assoc_b, bv64_add_ofNat_assoc_b,
        show off_w + (wbytes + (off_v - (off_w + wbytes))) = off_v by omega]
    have ht : (bytes inPtr cnfBytes ⋆
        (region workPtr off_w ⋆ (region b2 wbytes ⋆
          (region b3 gap1 ⋆ (region vm 24 ⋆ region (vm + 24#64) tailRem))))) m := by
      framecalc using hm_r24
    rw [← h1, ← hvm_eq, ← h2, ← show b2 + BitVec.ofNat 64 wbytes = b3 from rfl, ← h3,
      ← show workPtr + BitVec.ofNat 64 off_w = b2 from rfl, ← h4, hsum] at ht
    have hrev : (region workPtr wlen ⋆ bytes inPtr cnfBytes) m := by rw [sep_comm]; exact ht
    obtain ⟨wOut, hwlen, hm⟩ := region_sep_elim hrev
    exact ⟨wOut, hwlen, by change (bytes workPtr wOut ⋆ bytes inPtr cnfBytes) m at hm
                           rw [sep_comm]; exact hm⟩

private theorem union_inter_empty_34 {inPtr workPtr : BitVec 64} {cnfBytes wa tail34 : List UInt8}
    {m_iw : Mem 64} {ka wlen : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen)
    (hka_le : ka ≤ wlen) (hwa_l : wa.length = ka) (ht_l : tail34.length = wlen - ka)
    (hm : (bytes inPtr cnfBytes ⋆ bytes workPtr wa) m_iw) :
    m_iw.inter (tail34.At (workPtr + BitVec.ofNat 64 ka)) = ∅ := by
  rcases sep_iff.mp hm with ⟨_, _, hu, _, rfl, rfl⟩
  rw [← hu, eq_empty_iff_forall_not_mem]; intro a ha
  rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at ha
  have hka_nat : (workPtr + BitVec.ofNat 64 ka).toNat = workPtr.toNat + ka := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega),
      Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega)]
  rcases ha.1 with h_c | h_w
  · have hdj_c : (cnfBytes.At inPtr).inter (tail34.At (workPtr + BitVec.ofNat 64 ka)) = ∅ :=
      bytes_At_inter_empty hbuf.in_fit
        (by rw [ht_l, hka_nat]; have := hbuf.work_fit; omega)
        (by rcases hdj with h | h | h | h
            · exact .inl h
            · exact .inr (.inl (by rw [ht_l]; omega))
            · exact .inr (.inr (.inl (Nat.le_trans h (by rw [hka_nat]; omega))))
            · exact .inr (.inr (.inr (by rw [hka_nat, ht_l]; omega))))
    exact eq_empty_iff_forall_not_mem.mp hdj_c a
      (by rw [inter_eq, mem_inter_iff]; exact ⟨h_c, ha.2⟩)
  · have hdj_w : (wa.At workPtr).inter (tail34.At (workPtr + BitVec.ofNat 64 ka)) = ∅ :=
      bytes_At_inter_empty (by rw [hwa_l]; have := hbuf.work_fit; omega)
        (by rw [ht_l, hka_nat]; have := hbuf.work_fit; omega)
        (.inr (.inr (.inl (by rw [hwa_l, hka_nat]; exact Nat.le_refl _))))
    exact eq_empty_iff_forall_not_mem.mp hdj_w a
      (by rw [inter_eq, mem_inter_iff]; exact ⟨h_w, ha.2⟩)

private theorem bytes_append_sep_any {b1 : BitVec 64} {xs ys : List UInt8} {n : Nat}
    (hxs : xs.length = n) (hfit : xs.length + ys.length ≤ 2 ^ 64) :
    bytes b1 (xs ++ ys) = (bytes b1 xs ⋆ bytes (b1 + BitVec.ofNat 64 n) ys) := by
  have hs := Mem.At_append_sep xs ys b1 hfit
  change Eq ((xs ++ ys).At b1) = (Eq (xs.At b1) ⋆ Eq (ys.At (b1 + BitVec.ofNat 64 n)))
  rw [← hxs]; exact hs

private theorem vibesat_recombine_34 {inPtr workPtr : BitVec 64} {cnfBytes wDrop : List UInt8}
    {ka wlen : Nat} (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen) (hle : ka ≤ wlen)
    {wa : List UInt8} {m_iw : Mem 64} (hwl : wa.length = ka) (hwdl : wDrop.length = wlen - ka)
    (hm_a : (bytes inPtr cnfBytes ⋆ bytes workPtr wa) m_iw) :
    (bytes inPtr cnfBytes ⋆ bytes workPtr (wa ++ wDrop))
      (m_iw.union (wDrop.At (workPtr + BitVec.ofNat 64 ka))) := by
  have hdj_iw := union_inter_empty_34 hbuf hdj hle hwl hwdl hm_a
  have hm_all : ((bytes inPtr cnfBytes ⋆ bytes workPtr wa) ⋆
      Eq (wDrop.At (workPtr + BitVec.ofNat 64 ka)))
      (m_iw.union (wDrop.At (workPtr + BitVec.ofNat 64 ka))) :=
    sep_iff.mpr ⟨_, _, rfl, hdj_iw, hm_a, rfl⟩
  have happ := bytes_append_sep_any (b1 := workPtr) (ys := wDrop) hwl
    (by rw [hwl, hwdl]; have := hbuf.work_fit; omega)
  have hm_re : (bytes inPtr cnfBytes ⋆
      (bytes workPtr wa ⋆ bytes (workPtr + BitVec.ofNat 64 ka) wDrop))
      (m_iw.union (wDrop.At (workPtr + BitVec.ofNat 64 ka))) := by framecalc using hm_all
  rwa [← happ] at hm_re

private theorem vibesat_wasmMemInv_post_m2 {wm : WModule} {topoMod : Module} {wf : WFunc}
    (hv : validateModule wm = true) (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    {carve : Bool} {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hsh : VibesatCarveShape carve wInit.length)
    (hbuf_ka : DetBuffersFit inPtr workPtr cnfBytes.length
      (if carve then vibesatWasmMemOff wInit.length else wInit.length))
    {m₂ : Mem 64}
    (hm₂_inv : if carve then
        WasmMemInv true (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length))
          (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length))
          (BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
          (BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
          (fun hm => (solveBytesMem inPtr workPtr cnfBytes (vibesatWasmMemOff wInit.length) ⋆
            (region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) +
              BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
              (vibesatVmBaseOff wInit.length -
                (vibesatWasmMemOff wInit.length + vibesatWasmBytes wInit.length)) ⋆
            region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length)) + 24#64)
              (wInit.length - (vibesatVmBaseOff wInit.length + 24)))) hm) m₂
      else
        WasmMemInv false 0#64 0#64 0#64 0#64
          (fun hm => (solveBytesMem inPtr workPtr cnfBytes wInit.length ⋆ emp) hm) m₂) :
    let ka := if carve then vibesatWasmMemOff wInit.length else wInit.length
    let vmCtx := if carve then workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length) else 0#64
    ∃ (wOut₂ : List UInt8) (f_sb2 : Nat),
      wOut₂.length = wInit.length ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂)
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).2 ∧
      interpFn (vibesatLinkedMod topoMod) f_sb2 fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
        m₂ =
        .ok (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
            (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
            m₂).1
          (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
            (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
            m₂).2 := by
  have hFull := vibesatFullModuleOk hv hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
  have hsb_mem : (⟨"vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64],
      vibesatSolveBytesWasmSpec, true⟩ : SpecEntry) ∈ vibesatHostTable :=
    List.mem_append_left _ (List.mem_append_right _ (by simp [Vibesat.Spec.Search.specs]))
  have hPre_ka : SolveBytesPre inPtr (BitVec.ofNat 64 cnfBytes.length) workPtr
      (BitVec.ofNat 64 (if carve then vibesatWasmMemOff wInit.length else wInit.length))
      cnfBytes (if carve then vibesatWasmMemOff wInit.length else wInit.length) :=
    ⟨rfl, rfl, hbuf.in_fit, hbuf_ka.work_fit⟩
  let Q_w : Post [i64] := fun _ m' => ∃ wOut : List UInt8,
    wOut.length = wInit.length ∧ (bytes inPtr cnfBytes ⋆ bytes workPtr wOut) m'
  have hspec2 : vibesatFullEnv topoMod "vibesat_solve_bytes_wasm"
      [i64, i64, i64, i64, i64, i64] [i64]
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr,
        BitVec.ofNat 64 (if carve then vibesatWasmMemOff wInit.length else wInit.length), fuel,
        (if carve then workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length) else 0#64), ())
      m₂ Q_w (fun _ _ _ _ => False) := by
    refine vibesatHostEnv_le_full topoMod _ _ _ _ _ _ _
      (Env.ofTable_of_mem hsb_mem vibesatHostTable_nodup ?_)
    cases hcarve : carve
    · simp only [hcarve, Bool.false_eq_true, ↓reduceIte] at hm₂_inv hPre_ka ⊢
      refine ⟨cnfBytes, wInit.length, 0#64, 0#64, 0#64, emp, hPre_ka, hm₂_inv,
        fun r memLen' m' _ _ hm' => ?_⟩
      exact vibesat_wasmMemInv_recombine (carve := false) (memLen' := 0#64) hbuf.work_fit
        (hcarve ▸ hsh)
        (by dsimp only [WasmMemInv] at hm' ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at hm' ⊢; exact hm')
    · simp only [hcarve, ↓reduceIte] at hm₂_inv hPre_ka ⊢
      have hs := hsh.2 hcarve
      have hvm := vibesatVmBaseOff_bounds hs.1
      have hwb_b := vibesatWasmBytes_bounds wInit.length
      have hb_vm :
          ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length)) != 0#64) = true := by
        refine bne_iff_ne.mpr fun hz => ?_
        have hn := congrArg BitVec.toNat hz
        have hvm_nat : (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length)).toNat =
            workPtr.toNat + vibesatVmBaseOff wInit.length := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega),
            Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega)]
        change (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length)).toNat =
          (0#64 : BitVec 64).toNat at hn
        rw [hvm_nat, show (0#64 : BitVec 64).toNat = 0 from rfl] at hn; omega
      refine ⟨cnfBytes, vibesatWasmMemOff wInit.length,
        workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length),
        BitVec.ofNat 64 (vibesatWasmBytes wInit.length),
        BitVec.ofNat 64 (vibesatWasmBytes wInit.length),
        region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) +
          BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
          (vibesatVmBaseOff wInit.length -
            (vibesatWasmMemOff wInit.length + vibesatWasmBytes wInit.length)) ⋆
        region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length)) + 24#64)
          (wInit.length - (vibesatVmBaseOff wInit.length + 24)),
        hPre_ka,
        by dsimp only [WasmMemInv] at hm₂_inv ⊢; rw [hb_vm]; exact hm₂_inv,
        fun r memLen' m' _ _ hm' => vibesat_wasmMemInv_recombine (carve := true) hbuf.work_fit
          (hcarve ▸ hsh) (by dsimp only [WasmMemInv] at hm' ⊢; rw [hb_vm] at hm'; exact hm')⟩
  obtain ⟨⟨wOut₂, hw2_len, hm2_out⟩, f_sb2, hrun2⟩ :=
    detOutcome_spec hFull rfl (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hspec2
  exact ⟨wOut₂, f_sb2, hw2_len, hm2_out, hrun2⟩

private theorem same_placement_wasm_scalar_eq_aux {wm : WModule} {topoMod : Module} {wf : WFunc}
    (hv : validateModule wm = true) (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel vmCtx : BitVec 64} {cnfBytes wInit wSub ext tail wOut₂ : List UInt8}
    {ka : Nat} {m₁ m₂ mTail_34 : Mem 64} {f_sb2 : Nat}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (hka_le : ka ≤ wInit.length) (hka3456 : 3456 ≤ ka)
    (hbuf_ka : DetBuffersFit inPtr workPtr cnfBytes.length ka)
    (hdj_ka : DisjointBytes inPtr cnfBytes.length workPtr ka)
    (hfl0 : fuel ≠ 0#64) (hsub_len : wSub.length = ka)
    (hc_sub_len :
      (canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).length = ka)
    (he_len : ext.length = 2304) (he_wsub : wSub.take 2304 = ext)
    (he_eq : (canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).take 2304 =
      ext)
    (htail_wsub : wSub.drop 3456 = tail)
    (htail_c :
      (canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).drop 3456 = tail)
    (htail_eq : mTail_34 = (wInit.drop ka).At (workPtr + BitVec.ofNat 64 ka))
    (hm1_split : m₁ = ((cnfBytes.At inPtr).union (wSub.At workPtr)).union mTail_34)
    (hm2_split : m₂ = ((cnfBytes.At inPtr).union
      ((canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).At workPtr)).union
      mTail_34)
    (hdj1_34 : ((cnfBytes.At inPtr).union (wSub.At workPtr)).inter mTail_34 = ∅)
    (hdj2_34 : ((cnfBytes.At inPtr).union
      ((canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).At workPtr)).inter
      mTail_34 = ∅)
    (hw2_len : wOut₂.length = wInit.length)
    (hm2_out : (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂)
      (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
        m₂).2)
    (hrun2 : interpFn (vibesatLinkedMod topoMod) f_sb2 fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m₂ =
      .ok (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).1
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).2) :
    (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
      m₁).1 =
      (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
        m₂).1 ∧
    ((detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, ())
        m₁).1.1 ≠ 0#64 →
      (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
        m₁).2 =
      (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
        m₂).2) ∧
    (∃ wOut₁ wOut₂ : List UInt8, wOut₁.length = wInit.length ∧ wOut₂.length = wInit.length ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₁)
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₁).2 ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂)
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₂).2 ∧
      vibesatScalarBytesEq wOut₁ wOut₂) := by
  have hbs_app1 : (wSub.drop 2304).take 1152 ++ tail = wSub.drop 2304 := by
    simpa [htail_wsub, List.drop_drop, show 2304 + 1152 = 3456 by decide] using
      List.take_append_drop 1152 (wSub.drop 2304)
  have hbs_app2 :
      ((canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).drop 2304).take
          1152 ++ tail =
        (canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).drop 2304 := by
    rw [← htail_c]
    simpa [List.drop_drop, show 2304 + 1152 = 3456 by decide] using
      List.take_append_drop 1152
        ((canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub).drop 2304)
  have hm1_sub :=
    split_work_ext_v hbuf_ka.in_fit hbuf_ka.work_fit hdj_ka hsub_len he_len he_wsub rfl
  have hm2_sub :=
    split_work_ext_v hbuf_ka.in_fit hbuf_ka.work_fit hdj_ka hc_sub_len he_len he_eq rfl
  rw [← hbs_app1] at hm1_sub; rw [← hbs_app2] at hm2_sub
  have hbuf_sub : DetBuffersFit inPtr workPtr cnfBytes.length wSub.length := hsub_len ▸ hbuf_ka
  have hdj_sub : DisjointBytes inPtr cnfBytes.length workPtr wSub.length := hsub_len ▸ hdj_ka
  have hsub3456 : 3456 ≤ wSub.length := hsub_len ▸ hka3456
  obtain ⟨r_is, mTail₁', mTail₂', ⟨f1, h1⟩, ⟨f2, h2⟩, hm_cases⟩ :=
    initStateImpl_lockstep_ok_ge (fuel := fuel) (wInit := wSub) hbuf_sub hdj_sub hsub3456
  rw [hsub_len] at h1 h2 hm_cases
  obtain ⟨f_is1, his1⟩ := run_initState_of_initStateImpl_v hbuf_ka hka3456 h1
  obtain ⟨f_is2, his2⟩ := run_initState_of_initStateImpl_v hbuf_ka hka3456 h2
  rw [htail_wsub] at his1 his2
  obtain ⟨hdj_1, his1_f⟩ := interpFlat_frame hm1_sub.2 his1
  obtain ⟨hdj_2, his2_f⟩ := interpFlat_frame hm2_sub.2 his2
  rw [← hm1_sub.1] at his1_f; rw [← hm2_sub.1] at his2_f
  cases r_is with
  | false =>
    obtain ⟨f_iw1_s, hiw1_s⟩ :=
      (initWorkspace_step_of_initState_v hbuf_ka hka3456 ⟨f_is1, his1_f⟩).1 rfl
    obtain ⟨f_iw2_s, hiw2_s⟩ :=
      (initWorkspace_step_of_initState_v hbuf_ka hka3456 ⟨f_is2, his2_f⟩).1 rfl
    obtain ⟨_, hiw1_full⟩ := interpFlat_frame hdj1_34 hiw1_s
    obtain ⟨_, hiw2_full⟩ := interpFlat_frame hdj2_34 hiw2_s
    rw [← hm1_split] at hiw1_full; rw [← hm2_split] at hiw2_full
    have hr1 := vibesat_solve_bytes_wasm_iw0_eq hv hsub hacyc hext hexits hwf hnm hmem hty hfEntry
      hnd hops_g (vmCtx := vmCtx) hbuf_ka hka3456 hfl0 hiw1_full
    have hr2 := vibesat_solve_bytes_wasm_iw0_eq hv hsub hacyc hext hexits hwf hnm hmem hty hfEntry
      hnd hops_g (vmCtx := vmCtx) hbuf_ka hka3456 hfl0 hiw2_full
    have hniw : ¬((detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, ())
        m₁).1.1 ≠ 0#64) := by
      rw [detOutcome_eq_of_interpFn hiw1_full]; exact Classical.not_not.mpr rfl
    rcases hm_cases with hmt | ⟨_, ⟨rfl, rfl⟩ | ⟨d', hm1_d', hm2_d'⟩⟩
    · subst hmt
      have hm_eq : (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
          m₁).2 =
          (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
            (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
            m₂).2 := by rw [hr1, hr2]
      refine ⟨by rw [hr1, hr2], fun h => absurd h hniw, wOut₂, wOut₂, hw2_len, hw2_len,
        by rw [hm_eq]; exact hm2_out, hm2_out, vibesatScalarBytesEq_refl wOut₂⟩
    · have hsc_c : vibesatScalarBytesEq (wSub ++ wInit.drop ka)
          (canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub ++
            wInit.drop ka) := by
        refine ⟨by simp [hsub_len, hc_sub_len], fun off hoff hsc => ?_⟩
        by_cases hlt : off < ka
        · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
          exact (canonWorkInit_scalar _ wSub ((Bool.and_eq_true _ _).mp hsc).1).symm
        · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            hsub_len, hc_sub_len]
      refine ⟨by rw [hr1, hr2], fun h => absurd h hniw,
        wSub ++ wInit.drop ka,
        canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka) wSub ++ wInit.drop ka,
        by rw [List.length_append, hsub_len, List.length_drop]; omega,
        by rw [List.length_append, hc_sub_len, List.length_drop]; omega, ?_, ?_, hsc_c⟩
      · rw [hr1, htail_wsub, htail_eq, ← hm1_sub.1]
        exact vibesat_recombine_34 hbuf hdj hka_le hsub_len List.length_drop
          (sep_iff.mpr ⟨_, _, rfl,
            bytes_At_inter_empty hbuf_ka.in_fit (by rw [hsub_len]; exact hbuf_ka.work_fit)
              (by rw [hsub_len]; exact hdj_ka), rfl, rfl⟩)
      · rw [hr2, htail_wsub, htail_eq, ← hm2_sub.1]
        exact vibesat_recombine_34 hbuf hdj hka_le hc_sub_len List.length_drop
          (sep_iff.mpr ⟨_, _, rfl,
            bytes_At_inter_empty hbuf_ka.in_fit (by rw [hc_sub_len]; exact hbuf_ka.work_fit)
              (by rw [hc_sub_len]; exact hdj_ka), rfl, rfl⟩)
    · rw [← hsub_len] at hm2_d'
      obtain ⟨wa1, wa2, hl1, hl2, hm1_a, hm2_a, hsc_a⟩ :=
        vibesat_scalar_fail_sub2_eq (wInit := wSub) hbuf_sub hdj_sub hsub3456 hm1_d' hm2_d'
      rw [hsub_len] at hm2_a; rw [he_wsub] at hm1_a; rw [he_eq] at hm2_a
      have hwa1_l : wa1.length = ka := by omega
      have hwa2_l : wa2.length = ka := by omega
      have hsc_full : vibesatScalarBytesEq (wa1 ++ wInit.drop ka) (wa2 ++ wInit.drop ka) := by
        refine ⟨by simp [hwa1_l, hwa2_l], fun off _ hsc => ?_⟩
        by_cases hlt : off < ka
        · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
          exact hsc_a.2 off (by omega) ((Bool.and_eq_true _ _).mp hsc).1
        · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            hwa1_l, hwa2_l]
      refine ⟨by rw [hr1, hr2], fun h => absurd h hniw,
        wa1 ++ wInit.drop ka, wa2 ++ wInit.drop ka,
        by rw [List.length_append, hwa1_l, List.length_drop]; omega,
        by rw [List.length_append, hwa2_l, List.length_drop]; omega, ?_, ?_, hsc_full⟩
      · rw [hr1, htail_eq]
        exact vibesat_recombine_34 hbuf hdj hka_le hwa1_l List.length_drop hm1_a
      · rw [hr2, htail_eq]
        exact vibesat_recombine_34 hbuf hdj hka_le hwa2_l List.length_drop hm2_a
  | true =>
    rcases hm_cases with hmt | ⟨hfalse, _⟩
    · subst hmt
      rw [← htail_wsub, ← hsub_len] at his1
      rw [← he_wsub] at his1_f his2_f hdj_1; rw [← hsub_len] at his1_f his2_f
      obtain ⟨m_pt, ⟨_, hiw1_s⟩, ⟨_, hiw2_s⟩⟩ :=
        same_placement_true_iw_v hbuf_sub hdj_sub hsub3456 his1 his1_f his2_f hdj_1
      rw [hsub_len] at hiw1_s hiw2_s
      obtain ⟨_, hiw1_full⟩ := interpFlat_frame hdj1_34 hiw1_s
      obtain ⟨_, hiw2_full⟩ := interpFlat_frame hdj2_34 hiw2_s
      rw [← hm1_split] at hiw1_full; rw [← hm2_split] at hiw2_full
      have hdet_eq := vibesat_solve_bytes_wasm_eq_of_iw_eq hv hsub hacyc hext hexits hwf hnm hmem
        hty hfEntry hnd hops_g hbuf_ka hka3456 hfl0 hrun2 hiw1_full hiw2_full
      refine ⟨congrArg Prod.fst hdet_eq, fun _ => congrArg Prod.snd hdet_eq,
        wOut₂, wOut₂, hw2_len, hw2_len, ?_, hm2_out, vibesatScalarBytesEq_refl wOut₂⟩
      rw [congrArg Prod.snd hdet_eq]; exact hm2_out
    · cases hfalse

private theorem list_take_drop_append_eq {α : Type _} {xs ys : List α} {n : Nat}
    (h : xs.length = n) : (xs ++ ys).take n = xs ∧ (xs ++ ys).drop n = ys := by
  subst h; exact ⟨(List.take_append_of_le_length (Nat.le_refl _)).trans
      (List.take_of_length_le (Nat.le_refl _)),
    by rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _),
      List.nil_append]⟩

public theorem same_placement_wasm_scalar_eq {wm : WModule} {topoMod : Module} {wf : WFunc}
    (hv : validateModule wm = true) (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (hops_g : topoMod.opsDet = true)
    {carve : Bool} {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (hsh : VibesatCarveShape carve wInit.length) (hfl0 : fuel ≠ 0#64)
    (hm₂_inv : let ka := if carve then vibesatWasmMemOff wInit.length else wInit.length
      let wCanon := canonWorkInit (placementOfBuffers inPtr workPtr cnfBytes.length ka)
        (wInit.take ka) ++ wInit.drop ka
      let m₂ := (cnfBytes.At inPtr).union (wCanon.At workPtr)
      if carve then
        WasmMemInv true (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length))
          (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length))
          (BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
          (BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
          (fun hm => (solveBytesMem inPtr workPtr cnfBytes (vibesatWasmMemOff wInit.length) ⋆
            (region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) +
              BitVec.ofNat 64 (vibesatWasmBytes wInit.length))
              (vibesatVmBaseOff wInit.length -
                (vibesatWasmMemOff wInit.length + vibesatWasmBytes wInit.length)) ⋆
            region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length)) + 24#64)
              (wInit.length - (vibesatVmBaseOff wInit.length + 24)))) hm) m₂
      else
        WasmMemInv false 0#64 0#64 0#64 0#64
          (fun hm => (solveBytesMem inPtr workPtr cnfBytes wInit.length ⋆ emp) hm) m₂) :
    let ka := if carve then vibesatWasmMemOff wInit.length else wInit.length
    let vmCtx := if carve then workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length) else 0#64
    let ρk := placementOfBuffers inPtr workPtr cnfBytes.length ka
    let wCanon := canonWorkInit ρk (wInit.take ka) ++ wInit.drop ka
    let m₁ := (cnfBytes.At inPtr).union (wInit.At workPtr)
    let m₂ := (cnfBytes.At inPtr).union (wCanon.At workPtr)
    let res₁ := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m₁
    let res₂ := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ()) m₂
    res₁.1 = res₂.1 ∧
    ((detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, ())
        m₁).1.1 ≠ 0#64 → res₁.2 = res₂.2) ∧
    (∃ wOut₁ wOut₂ : List UInt8,
      wOut₁.length = wInit.length ∧ wOut₂.length = wInit.length ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₁) res₁.2 ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂) res₂.2 ∧
      vibesatScalarBytesEq wOut₁ wOut₂) := by
  intro ka vmCtx ρk wCanon m₁ m₂
  have ⟨hka3456, hka_le⟩ : 3456 ≤ ka ∧ ka ≤ wInit.length := by
    cases hcarve : carve <;> simp only [ka, hcarve, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨hsh.1, Nat.le_refl _⟩
    · have hs := hsh.2 hcarve; have hvm := vibesatVmBaseOff_bounds hs.1; exact ⟨hs.2.1, by omega⟩
  have hbuf_ka : DetBuffersFit inPtr workPtr cnfBytes.length ka :=
    ⟨hbuf.1, hbuf.2.1, hbuf.2.2.1, hbuf.2.2.2.1, by have := hbuf.2.2.2.2.1; omega,
     by have := hbuf.2.2.2.2.2; omega⟩
  have hdj_ka : DisjointBytes inPtr cnfBytes.length workPtr ka := by
    rcases hdj with h | h | h | h <;> first
      | exact .inl h | exact .inr (.inl (by omega))
      | exact .inr (.inr (.inl h)) | exact .inr (.inr (.inr (by omega)))
  let wSub := wInit.take ka
  let mTail_34 := (wInit.drop ka).At (workPtr + BitVec.ofNat 64 ka)
  have hsub_len : wSub.length = ka := List.length_take_of_le hka_le
  have hc_sub_len : (canonWorkInit ρk wSub).length = ka := by rw [canonWorkInit_length, hsub_len]
  have hwCanon_eq : wCanon = canonWorkInit ρk wSub ++ wInit.drop ka :=
    congrArg (fun x => canonWorkInit ρk x ++ wInit.drop ka) (rfl : wInit.take ka = wSub)
  have hwCanon_len : wCanon.length = wInit.length := by
    rw [hwCanon_eq, List.length_append, hc_sub_len, List.length_drop]; omega
  obtain ⟨htake_c, hdrop_c⟩ := list_take_drop_append_eq (ys := wInit.drop ka) hc_sub_len
  have hsplit_ka : ∀ {wa : List UInt8}, wa.length = wInit.length → wa.drop ka = wInit.drop ka →
      (cnfBytes.At inPtr).union (wa.At workPtr) =
        ((cnfBytes.At inPtr).union ((wa.take ka).At workPtr)).union mTail_34 ∧
      ((cnfBytes.At inPtr).union ((wa.take ka).At workPtr)).inter mTail_34 = ∅ := by
    intro wa hwl hwd
    have hwa_app : wa.take ka ++ wInit.drop ka = wa := by
      simpa [hwd] using List.take_append_drop ka wa
    have ht_len : (wa.take ka).length = ka := List.length_take_of_le (by omega)
    have h34_len : (wInit.drop ka).length = wInit.length - ka := List.length_drop
    have hka_nat : (workPtr + BitVec.ofNat 64 ka).toNat = workPtr.toNat + ka := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega),
        Nat.mod_eq_of_lt (by have := hbuf.work_fit; omega)]
    have hdj_34_c : (cnfBytes.At inPtr).inter mTail_34 = ∅ :=
      bytes_At_inter_empty hbuf.in_fit (by rw [h34_len, hka_nat]; have := hbuf.work_fit; omega)
        (by rcases hdj with h | h | h | h
            · exact .inl h
            · exact .inr (.inl (by rw [h34_len]; omega))
            · exact .inr (.inr (.inl (Nat.le_trans h (by rw [hka_nat]; omega))))
            · exact .inr (.inr (.inr (by rw [hka_nat, h34_len]; omega))))
    have hw_sep : bytes workPtr wa =
        (bytes workPtr (wa.take ka) ⋆ bytes (workPtr + BitVec.ofNat 64 ka) (wInit.drop ka)) := by
      have hfit_app : (wa.take ka).length + (wInit.drop ka).length ≤ 2 ^ 64 := by
        rw [ht_len, h34_len]; have := hbuf.work_fit; omega
      rw [← bytes_append_sep_any ht_len hfit_app, hwa_app]
    have hdj_cw : (cnfBytes.At inPtr).inter (wa.At workPtr) = ∅ :=
      bytes_At_inter_empty hbuf.in_fit (by rw [hwl]; exact hbuf.work_fit)
        (by rw [hwl]; exact hdj)
    have hm_w : (bytes inPtr cnfBytes ⋆ (bytes workPtr (wa.take ka) ⋆
        bytes (workPtr + BitVec.ofNat 64 ka) (wInit.drop ka)))
        ((cnfBytes.At inPtr).union (wa.At workPtr)) := by
      rw [← hw_sep]; exact sep_iff.mpr ⟨_, _, rfl, hdj_cw, rfl, rfl⟩
    have hm_re : ((bytes inPtr cnfBytes ⋆ bytes workPtr (wa.take ka)) ⋆
        bytes (workPtr + BitVec.ofNat 64 ka) (wInit.drop ka))
        ((cnfBytes.At inPtr).union (wa.At workPtr)) := sep_cast hm_w (by ac_rfl)
    rcases sep_iff.mp hm_re with ⟨ma, _, hu, hdj_ab, hma, rfl⟩
    rcases sep_iff.mp hma with ⟨_, _, hu_a, _, rfl, rfl⟩
    rw [← hu_a] at hu hdj_ab
    exact ⟨hu.symm, hdj_ab⟩
  obtain ⟨hm1_split, hdj1_34⟩ := hsplit_ka (wa := wInit) rfl rfl
  obtain ⟨hm2_split, hdj2_34⟩ :=
    hsplit_ka (wa := wCanon) hwCanon_len (by rw [hwCanon_eq, hdrop_c])
  rw [hwCanon_eq, htake_c] at hm2_split hdj2_34
  have he_len : (wSub.take 2304).length = 2304 := List.length_take_of_le (by omega)
  have he_eq := canonWorkInit_take_2304_v ρk wSub
  have htail_eq2 : (canonWorkInit ρk wSub).drop 3456 = wSub.drop 3456 := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < ka - 3456
    · rw [List.getElem?_drop, List.getElem?_drop]; exact canonWorkInit_scalar ρk wSub
        (by unfold isKissatScalarOff; simp [show ¬(3456 + i < 3456) by omega])
    · rw [List.getElem?_eq_none (by rw [List.length_drop, hc_sub_len]; omega),
        List.getElem?_eq_none (by rw [List.length_drop, hsub_len]; omega)]
  obtain ⟨wOut₂, f_sb2, hw2_len, hm2_out, hrun2⟩ := vibesat_wasmMemInv_post_m2 hv hsub hacyc hext
    hexits hwf hnm hmem hty hfEntry hnd hbuf hsh hbuf_ka hm₂_inv
  exact same_placement_wasm_scalar_eq_aux hv hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
    hops_g hbuf hdj hka_le hka3456 hbuf_ka hdj_ka hfl0 hsub_len hc_sub_len he_len rfl he_eq
    rfl htail_eq2 rfl hm1_split hm2_split hdj1_34 hdj2_34 hw2_len hm2_out hrun2
end LeanQbe.T.Examples.Vibesat.DetReloc
