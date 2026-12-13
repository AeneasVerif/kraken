/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
public import LeanQbe.T.Examples.LratBytes.Spec.Prog
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors

/-!
# Module Well-Formedness & Unsigned LEB128 Decoder Proofs (`LratBytes.Proofs.Lib.Leb128`)

Coalesces `lratBytesModule` well-formedness/acyclicity theorems and `readLeb128` pure bounds +
WP stepper.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.LratBytes

/-! ## 1. Module Well-Formedness & Acyclicity (`lratBytesModule`) -/

public theorem lbParseDimacsHeader_wf : Func.Wf lbParseDimacsHeader := by t_wf_reify
public theorem lbParseDimacsBody_wf : Func.Wf lbParseDimacsBody := by t_wf_reify
public theorem lbReadAddLits_wf : Func.Wf lbReadAddLits := by t_wf_reify
public theorem lbRatExhaustive_wf : Func.Wf lbRatExhaustive := by t_wf_reify
public theorem lbRatCheck_wf : Func.Wf lbRatCheck := by t_wf_reify
public theorem lbRupCheck_wf : Func.Wf lbRupCheck := by t_wf_reify
public theorem lbCheckPrf_wf : Func.Wf lbCheckPrf := by t_wf_reify
public theorem lratCheckBytes_wf : Func.Wf lratCheckBytes := by t_wf_reify

public theorem lratBytesFns_allWf : AllFns Fn.Wf lratBytesFns :=
  ⟨lbParseDimacsHeader_wf, lbParseDimacsBody_wf, lbReadAddLits_wf, lbRatExhaustive_wf,
    lbRatCheck_wf, lbRupCheck_wf, lbCheckPrf_wf, lratCheckBytes_wf, trivial⟩

public theorem lratBytesFns_wf : ∀ f ∈ lratBytesFns, Fn.Wf f := by
  intro f hf
  simp only [lratBytesFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lbParseDimacsHeader_wf
  · exact lbParseDimacsBody_wf
  · exact lbReadAddLits_wf
  · exact lbRatExhaustive_wf
  · exact lbRatCheck_wf
  · exact lbRupCheck_wf
  · exact lbCheckPrf_wf
  · exact lratCheckBytes_wf

public theorem lratBytesModule_namesNodup : lratBytesModule.namesNodup := by
  simp only [Module.namesNodup, Module.names, lratBytesModule, lratBytesFns]; decide

public theorem lratBytesModule_checkAcyclic : lratBytesModule.checkAcyclic = true := rfl

/-! ## 2. Unsigned LEB128 Pure Bounds & WP Stepper (`readLeb128_spec`) -/

private theorem lo7_shift_lt {x sh : Nat} (hsh : sh ≤ 21) :
    (x &&& 127) <<< sh < 2 ^ 28 := by
  rw [Nat.shiftLeft_eq]
  have h1 : x &&& 127 < 2 ^ 7 := Nat.and_lt_two_pow x (n := 7) (by decide)
  have h2 : 2 ^ sh ≤ 2 ^ 21 := Nat.pow_le_pow_right (by decide) hsh
  have _ : (x &&& 127) * 2 ^ sh < 2 ^ 7 * 2 ^ 21 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h2)
      (Nat.mul_lt_mul_of_pos_right h1 (by decide))
  wnf_omega

private theorem readLeb128Aux_some {fuel acc sh : Nat} {bs bs' : List UInt8} {u : Nat}
    (hacc : acc < 2 ^ 28) (hsh : sh + 7 * fuel ≤ 28)
    (h : readLeb128Aux fuel acc sh bs = some (u, bs')) :
    u < 2 ^ 28 ∧ ∃ k, 0 < k ∧ k ≤ bs.length ∧ bs' = bs.drop k := by
  induction fuel generalizing acc sh bs with
  | zero => nomatch h
  | succ fuel ih =>
    cases bs with
    | nil => nomatch h
    | cons b rest =>
      have hacc2 : (acc ||| ((b.toNat &&& 127) <<< sh)) < 2 ^ 28 :=
        Nat.or_lt_two_pow hacc (lo7_shift_lt (by wnf_omega))
      simp only [readLeb128Aux] at h
      split at h
      · split at h
        · obtain ⟨hu, k, hk0, hkle, rfl⟩ := ih hacc2 (by wnf_omega) h
          exact ⟨hu, k + 1, by wnf_omega, by simp only [List.length_cons]; wnf_omega,
            by simp only [List.drop_succ_cons]⟩
        · nomatch h
      · injection h with hp; injection hp with hu_eq hbs_eq; subst hu_eq hbs_eq
        exact ⟨hacc2, 1, by decide, by simp only [List.length_cons]; wnf_omega,
          by simp only [List.drop_succ_cons, List.drop_zero]⟩

public theorem readLeb128Pure_some {bs bs' : List UInt8} {u : Nat}
    (h : readLeb128Pure bs = some (u, bs')) :
    u < 2 ^ 28 ∧ bs'.length < bs.length ∧
    ∃ k, 0 < k ∧ k ≤ bs.length ∧ bs' = bs.drop k := by
  obtain ⟨hu, k, hk0, hkle, rfl⟩ := readLeb128Aux_some (by decide) (by decide) h
  exact ⟨hu, by rw [List.length_drop]; wnf_omega, k, hk0, hkle, rfl⟩

public theorem readLeb128Pure_drop {prfBytes : List UInt8} {idx u : Nat} {bs' : List UInt8}
    (hidx : idx ≤ prfBytes.length)
    (h : readLeb128Pure (prfBytes.drop idx) = some (u, bs')) :
    u < 2 ^ 28 ∧
    bs'.length < (prfBytes.drop idx).length ∧
    prfBytes.length - bs'.length ≤ prfBytes.length ∧
    idx < prfBytes.length - bs'.length ∧
    bs' = prfBytes.drop (prfBytes.length - bs'.length) := by
  obtain ⟨hu, hlt, k, hk0, hkle, hdrop⟩ := readLeb128Pure_some h
  have hlen_eq : bs'.length = (prfBytes.drop idx).length - k := by
    rw [hdrop, List.length_drop]
  rw [List.length_drop] at hkle hlt hlen_eq; rw [List.drop_drop] at hdrop
  refine ⟨hu, by rw [List.length_drop]; exact hlt, Nat.sub_le _ _, by wnf_omega, ?_⟩
  rwa [show idx + k = prfBytes.length - bs'.length by wnf_omega] at hdrop

public theorem readLeb128_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {fail : Cont []}
    {cur pend prf_ptr : BitVec 64} {prfBytes : List UInt8} {idx : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {done : BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (hfit : prf_ptr.toNat + prfBytes.length < 2 ^ 64)
    (hidx : idx ≤ prfBytes.length)
    (hcur : cur = prf_ptr + BitVec.ofNat 64 idx)
    (hpend : pend = prf_ptr + BitVec.ofNat 64 prfBytes.length)
    (hm : (Eq (prfBytes.At prf_ptr) ⋆ R) m)
    (hfail : readLeb128Pure (prfBytes.drop idx) = none → fail () m)
    (hdone : ∀ u bs',
      readLeb128Pure (prfBytes.drop idx) = some (u, bs') →
      u < 2 ^ 28 →
      bs'.length < (prfBytes.drop idx).length →
      bs' = prfBytes.drop (prfBytes.length - bs'.length) →
      idx < prfBytes.length - bs'.length →
      wp Γ Q X (done (BitVec.ofNat 64 u)
        (prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))) m) :
    wp Γ Q X (readLeb128 fail cur pend done) m := by
  subst hcur hpend; unfold readLeb128
  refine wp_join_group (fun (u_v, cur_v, ()) m' => ∃ u idx',
    u_v = BitVec.ofNat 64 u ∧ cur_v = prf_ptr + BitVec.ofNat 64 idx' ∧
    m' = m ∧ idx' ≤ prfBytes.length ∧
    readLeb128Pure (prfBytes.drop idx) = some (u, prfBytes.drop idx')) ?_ ?_
  · rintro _ ⟨u_v, cur_v, ⟨⟩⟩ _ ⟨u, idx', rfl, rfl, rfl, hidx', hres⟩
    dsimp only [Blocks.get_here]
    obtain ⟨hu, hlt, _, hgt, hdrop⟩ := readLeb128Pure_drop hidx hres
    rw [← show prfBytes.length - (prfBytes.drop idx').length = idx' by
      rw [List.length_drop, Nat.sub_sub_self hidx']]
    exact hdone u (prfBytes.drop idx') hres hu hlt hdrop hgt
  · intro Jdone hJdone
    refine wp_loop_group (fun fuel (p_v, acc_v, sh_v, ()) m' => ∃ i acc sh,
      1 ≤ fuel ∧ sh + 7 * fuel = 28 ∧ acc < 2 ^ 28 ∧
      i ≤ prfBytes.length ∧ m' = m ∧
      p_v = prf_ptr + BitVec.ofNat 64 i ∧ acc_v = BitVec.ofNat 64 acc ∧ sh_v = BitVec.ofNat 64 sh ∧
      readLeb128Pure (prfBytes.drop idx) = readLeb128Aux fuel acc sh (prfBytes.drop i)) ?_ ?_
    · rintro Jleb fuel ⟨p_v, acc_v, sh_v, ⟨⟩⟩ _ ih
        ⟨i, acc, sh, hfuel1, hsh_eq, hacc, hi, rfl, rfl, rfl, rfl, hpure⟩
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by wnf_omega⟩
      dsimp only [Blocks.get_here]
      refine wp_cursor_loadu8 hfit hi hm ?_ fun hilt hdrop => ?_
      · exact fun _ hnil => hfail (by simpa [hnil, readLeb128Aux] using hpure)
      rw [hdrop] at hpure
      have hlo_lt : prfBytes[i].toNat &&& 127 < 128 :=
        Nat.and_lt_two_pow prfBytes[i].toNat (n := 7) (by decide)
      have hacc2_lt : (acc ||| ((prfBytes[i].toNat &&& 127) <<< sh)) < 2 ^ 28 :=
        Nat.or_lt_two_pow hacc (lo7_shift_lt (by wnf_omega))
      have hhi_lt : prfBytes[i].toNat &&& 128 < 256 :=
        Nat.and_lt_two_pow prfBytes[i].toNat (n := 8) (by decide)
      have hlo_bv : BitVec.ofNat 64 prfBytes[i].toNat &&& (127 : BitVec 64) =
          BitVec.ofNat 64 (prfBytes[i].toNat &&& 127) := BitVec.eq_of_toNat_eq (by simp)
      have hhi_bv : BitVec.ofNat 64 prfBytes[i].toNat &&& (128 : BitVec 64) =
          BitVec.ofNat 64 (prfBytes[i].toNat &&& 128) := BitVec.eq_of_toNat_eq (by simp)
      have hsl : BitVec.ofNat 64 (prfBytes[i].toNat &&& 127) <<<
            ((BitVec.ofNat 64 sh).toNat % 64) =
          BitVec.ofNat 64 ((prfBytes[i].toNat &&& 127) <<< sh) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega), Nat.mod_eq_of_lt (by wnf_omega),
          bv_shl_ofNat (by wnf_omega) (by wnf_omega)]
      have hacc2_bv : BitVec.ofNat 64 acc ||| BitVec.ofNat 64 ((prfBytes[i].toNat &&& 127) <<< sh) =
          BitVec.ofNat 64 (acc ||| ((prfBytes[i].toNat &&& 127) <<< sh)) :=
        BitVec.eq_of_toNat_eq (by simp)
      have hsh7 : BitVec.ofNat 64 sh + 7 = BitVec.ofNat 64 (sh + 7) := bv_add_ofNat sh 7
      have ⟨hmore_b, hnmore_b⟩ := bv_eq_zero_branch (v := prfBytes[i].toNat &&& 128)
        (P := ((prfBytes[i].toNat &&& 128) != 0) = false)
        (Q := ((prfBytes[i].toNat &&& 128) != 0) = true)
        (by wnf_omega)
        (fun h0 => by fsimp [lbCond, h0])
        (fun hnz => by simp only [bne_iff_ne, ne_eq, hnz, not_false_eq_true])
      sym =>
        fsteps
        · ftactic =>
            rw [hhi_bv] at *; fsimp [lbCond, readLeb128Aux, hnmore_b ‹_›] at hpure
            have hlt28 : sh + 7 < 28 := by wnf_omega
            fsimp [lbCond, hlt28] at hpure; rw [ptr_step_1, hlo_bv, hsl, hacc2_bv, hsh7]
            exact ih fuel' _ _ (by wnf_omega)
              ⟨i + 1, _, sh + 7, by wnf_omega, by wnf_omega, hacc2_lt, hilt,
                rfl, rfl, rfl, rfl, hpure⟩
        · ftactic =>
            rw [hhi_bv] at *; fsimp [lbCond, readLeb128Aux, hnmore_b ‹_›] at hpure
            have hnlt28 : ¬ sh + 7 < 28 := by wnf_omega
            fsimp [lbCond, hnlt28] at hpure; exact hpure
        · ftactic =>
            rw [hhi_bv] at *
            fsimp [lbCond, readLeb128Aux, hmore_b ‹_›] at hpure
            rw [hlo_bv, hsl, hacc2_bv]
            exact ⟨_, i + 1, rfl, ptr_step_1 _ _, rfl, hilt, hpure⟩
    · intro Jleb hJleb; rw [wp_jump]
      exact hJleb 4 _ _ ⟨idx, 0, 0, by decide, by decide, by decide, hidx, rfl, rfl, rfl, rfl, rfl⟩

end LeanQbe.T.Examples.LratBytes
