/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_parse_dimacs_header
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.DimacsScan
import LeanQbe.T.Logic.C0HeadStep
meta import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lb_parse_dimacs_header` (`LratBytes.Proofs.Prog.lb_parse_dimacs_header`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap Std.Sat
open Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.C0HeadStep
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes

@[local framecalc norm] private theorem fc_word8Array_eq_array64
    (a : BitVec 64) (xs : List (BitVec 64)) :
    word8Array a xs = array64 a xs :=
  (array64_eq_word8Array a xs).symm

private def parseHeaderAfterCnf (bs3 : List UInt8) : Option (Nat × Nat × List UInt8) := do
  let bs4 ← skipWs1 bs3; let (mv, bs5) ← parseNat bs4
  let bs6 ← skipWs1 bs5; let (nc, bs7) ← parseNat bs6; some (mv, nc, bs7)

private theorem bind_cnf_none {α : Type} {bs : List UInt8} {f : List UInt8 → Option α}
    (h : bs = [] ∨ (∃ b t, bs = b :: t ∧ b ≠ 99) ∨
      (∃ b t, bs = 99 :: b :: t ∧ b ≠ 110) ∨ (∃ b t, bs = 99 :: 110 :: b :: t ∧ b ≠ 102)) :
    (some bs).bind (fun | 99 :: 110 :: 102 :: bs3 => f bs3 | _ => none) = none := by
  rcases h with rfl | ⟨b, t, rfl, _⟩ | ⟨b, t, rfl, _⟩ | ⟨b, t, rfl, _⟩ <;> simp_all [Option.bind]

/-- Canonical WP proof for `lb_parse_dimacs_header` against `lbParseDimacsHeaderSpec`. -/
public theorem lb_parse_dimacs_header_wp (Γ : Env) :
    ∀ args m Q X, lbParseDimacsHeaderSpec args m Q X →
      Func.wp Γ lbParseDimacsHeader args m Q X := by
  rintro _ m Q X ⟨cnf_ptr, hdr, cnfBytes, R, rfl, hcnf, _, hm, hpost⟩
  unfold lbParseDimacsHeader Func.wp
  have hm_cnf : (Eq (cnfBytes.At cnf_ptr) ⋆ (region hdr 80 ⋆ R)) m := by
    framecalc [-FC.region_open]
  refine wp_join0 (fun m' => m' = m ∧ parseHeader cnfBytes = none)
    (fun _ m' ⟨hm', hnone⟩ => by
      subst m'; c0_hstraight; apply hpost; rw [hnone]; exact ⟨rfl, hm⟩) ?_
  intro Jfail hJfail
  have hfail_of : parseHeader cnfBytes = none → Jfail () m := fun h => hJfail m ⟨rfl, h⟩
  conv => arg 4; arg 1; rw [show cnf_ptr = cnf_ptr + BitVec.ofNat 64 0 by simp]
  refine skipWsCommentsQbe_spec (i0 := 0) hcnf (Nat.zero_le _) hm_cnf fun i1 _ hi1 hsw1 => ?_
  simp only [List.drop_zero] at hsw1; wp_unfold
  refine expectByte_step 112 hcnf hi1 hm_cnf
    (fun hnil => hfail_of (by unfold parseHeader; rw [← hsw1, hnil]))
    (fun _ _ hd hne => hfail_of (by
      unfold parseHeader; rw [← hsw1, hd]; split
      · exact absurd (List.cons.inj ‹_›).1 hne
      · rfl))
    (fun hi1' hd1 => ?_)
  have hph1 : parseHeader cnfBytes = (skipWs1 (cnfBytes.drop (i1 + 1))).bind
      (fun | 99 :: 110 :: 102 :: bs3 => parseHeaderAfterCnf bs3 | _ => none) := by
    unfold parseHeader; rw [← hsw1, hd1]; rfl
  rw [ptr_step_1]
  refine skipWs1Qbe_spec hcnf hi1' hm_cnf (fun hn => hfail_of (by rw [hph1, hn]; rfl))
    fun i2 bs2 hbs2 _ hi2 hd2 => ?_
  wp_unfold
  refine expectByte_step 99 hcnf hi2 hm_cnf
    (fun hn => hfail_of (by rw [hph1, hbs2, ← hd2, hn]; rfl))
    (fun _ _ hd hne => hfail_of (by
      rw [hph1, hbs2, ← hd2, hd]; exact bind_cnf_none (Or.inr (Or.inl ⟨_, _, rfl, hne⟩))))
    (fun hi2_1 hd2_0 => ?_)
  rw [ptr_step_1]
  refine expectByte_step 110 hcnf hi2_1 hm_cnf
    (fun hn => hfail_of (by rw [hph1, hbs2, ← hd2, hd2_0, hn]; rfl))
    (fun _ _ hd hne => hfail_of (by
      rw [hph1, hbs2, ← hd2, hd2_0, hd]
      exact bind_cnf_none (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, hne⟩)))))
    (fun hi2_2 hd2_1 => ?_)
  rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ptr_add_ofNat]
  refine expectByte_step 102 hcnf hi2_2 hm_cnf
    (fun hn => hfail_of (by rw [hph1, hbs2, ← hd2, hd2_0, hd2_1, hn]; rfl))
    (fun _ _ hd hne => hfail_of (by
      rw [hph1, hbs2, ← hd2, hd2_0, hd2_1, hd]
      exact bind_cnf_none (Or.inr (Or.inr (Or.inr ⟨_, _, rfl, hne⟩)))))
    (fun hi2_3 hd2_2 => ?_)
  have hph2 : parseHeader cnfBytes = parseHeaderAfterCnf (cnfBytes.drop (i2 + 3)) := by
    rw [hph1, hbs2, ← hd2, hd2_0, hd2_1, hd2_2]; rfl
  rw [show (3 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ptr_add_ofNat]
  refine skipWs1Qbe_spec hcnf hi2_3 hm_cnf
    (fun hn => hfail_of (by rw [hph2]; simp [parseHeaderAfterCnf, hn]))
    fun i3 bs4 hbs4 _ hi3 hd3 => ?_
  subst hd3; refine readDimacsNat_spec hcnf hi3 hm_cnf
    (fun hn => hfail_of (by rw [hph2]; simp [parseHeaderAfterCnf, hbs4, hn]))
    fun mv i4 bs5 hbs5 hmv _ hi4 hd4 => ?_
  subst hd4; refine skipWs1Qbe_spec hcnf hi4 hm_cnf
    (fun hn => hfail_of (by rw [hph2]; simp [parseHeaderAfterCnf, hbs4, hbs5, hn]))
    fun i5 bs6 hbs6 _ hi5 hd5 => ?_
  subst hd5; refine readDimacsNat_spec hcnf hi5 hm_cnf
    (fun hn => hfail_of (by rw [hph2]; simp [parseHeaderAfterCnf, hbs4, hbs5, hbs6, hn]))
    fun nc i6 bs7 hbs7 hnc _ _ hd6 => ?_
  have hph_ok : parseHeader cnfBytes = some (mv, nc, bs7) := by
    rw [hph2]; simp [parseHeaderAfterCnf, hbs4, hbs5, hbs6, hbs7]
  have hm_ws : ∃ ws : List (BitVec 64), ws.length = 10 ∧
      (Eq (cnfBytes.At cnf_ptr) ⋆ array64 hdr ws ⋆ R) m := by
    change (Eq (cnfBytes.At cnf_ptr) ⋆ region hdr (8 * 10) ⋆ R) m at hm
    framecalc using hm [→ region_to_array64]
  rcases hm_ws with ⟨ws, hws_len, hm_ws⟩
  clear hm hm_cnf
  sym =>
    fsteps
    ftactic =>
      rw [hph_ok]
      have hi6_eq : cnfBytes.length - bs7.length = i6 := by rw [← hd6, List.length_drop]; omega
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ |
        ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hws_len
      refine ⟨rfl, hmv, hnc, by rw [hi6_eq, hd6], by rw [← hd6, List.length_drop]; omega,
        w2, w3, w4, w5, w6, w7, w8, ?_⟩
      rw [hi6_eq]
      have hset : ∀ (a b c : BitVec 64),
          ([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9].set (0 / 8) a |>.set (8 / 8) b |>.set
            (72 / 8) c) = [a, b, w2, w3, w4, w5, w6, w7, w8, c] := fun _ _ _ => rfl
      simp_all only
      framecalc

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
