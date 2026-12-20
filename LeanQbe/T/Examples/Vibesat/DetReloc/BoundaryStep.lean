/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.BoundaryCarve
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.Search.CarveStages
import LeanQbe.T.Examples.Kissat.Spec.Dimacs
import LeanQbe.T.Examples.Kissat.Spec.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Full
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Vibesat Carving-Prelude Stepping (`Vibesat.DetReloc.BoundaryStep`)
Steps `vibesat_solve_bytes` deterministically to its tail call `vibesat_solve_bytes_wasm`.
-/

set_option autoImplicit false
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Wasm
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Internal LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Solver LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Src LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Src.Full LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search LeanQbe.T.Examples.Vibesat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Full

public section

private theorem sep_left_comm (P Q R : Mem 64 → Prop) :
    (P ⋆ (Q ⋆ R)) = (Q ⋆ (P ⋆ R)) := by
  rw [← sep_assoc, sep_comm P Q, sep_assoc]

private theorem sep_4_swap_mid {C A D B : Mem 64 → Prop} :
    (((C ⋆ A) ⋆ D) ⋆ B) = ((C ⋆ D) ⋆ (A ⋆ B)) := by
  rw [sep_assoc C A D, sep_comm A D, ← sep_assoc C D A, sep_assoc (C ⋆ D) A B]

private theorem sep_4_to_splice {C D A B : Mem 64 → Prop} :
    ((C ⋆ D) ⋆ (A ⋆ B)) = (C ⋆ ((A ⋆ D) ⋆ B)) := by
  rw [sep_assoc C D (A ⋆ B), ← sep_assoc D A B, sep_comm D A]

private theorem sep_carve_pre_rearrange {C A R1 B R2 D : Mem 64 → Prop} :
    (C ⋆ (A ⋆ (R1 ⋆ (B ⋆ (R2 ⋆ D))))) = (R1 ⋆ (R2 ⋆ (((C ⋆ A) ⋆ B) ⋆ D))) := by
  rw [sep_left_comm B R2 D, sep_left_comm A R1 _, sep_left_comm A R2 _,
    sep_left_comm C R1 _, sep_left_comm C R2 _, ← sep_assoc C A _, ← sep_assoc (C ⋆ A) B D]

private theorem sep_carve_rearrange {V Z C A B D : Mem 64 → Prop} :
    (V ⋆ (Z ⋆ (((C ⋆ A) ⋆ B) ⋆ D))) = (C ⋆ ((((A ⋆ Z) ⋆ B) ⋆ V) ⋆ D)) := by
  rw [sep_assoc C A B, sep_assoc C (A ⋆ B) D, sep_left_comm Z C _, sep_left_comm V C _,
    ← sep_assoc Z (A ⋆ B) D, ← sep_assoc Z A B, sep_comm Z A,
    ← sep_assoc V ((A ⋆ Z) ⋆ B) D, sep_comm V ((A ⋆ Z) ⋆ B)]

private theorem sep_3cells_to_left {c0 c1 c2 R : Mem 64 → Prop} :
    (c2 ⋆ (c1 ⋆ (c0 ⋆ R))) = (((c0 ⋆ c1) ⋆ c2) ⋆ R) := by
  rw [sep_left_comm c1 c0 R, ← sep_assoc c0 c1 R, sep_left_comm c2 (c0 ⋆ c1) R,
    ← sep_assoc (c0 ⋆ c1) c2 R]

private theorem parseHeader_mem_kissat40 : Src.Dimacs.fns[5] ∈ kissat40Fns := by
  unfold kissat40Fns; simp [List.getElem_mem]

private theorem fixedBytes_mem_kissat40 : Src.Internal.fns[2] ∈ kissat40Fns := by
  unfold kissat40Fns; simp [List.getElem_mem]

private theorem nat_lt_of_add_lt {a b c : Nat} (h : a + b < c) : b < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_left b a) h

private theorem nat_add_lt_of_le {a b c d : Nat} (h1 : b ≤ c) (h2 : a + c < d) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left h1 a) h2

private theorem nat_add_sub_add {a b c : Nat} (h : a + b ≤ c) : b + (c - (a + b)) = c - a := by
  rw [← Nat.sub_sub, Nat.add_sub_of_le (Nat.le_sub_of_add_le' h)]

private theorem nat_sub_add_sub {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    (b - a) + (c - b) = c - a := by
  apply Nat.add_left_cancel (n := a)
  rw [← Nat.add_assoc, Nat.add_sub_of_le hab, Nat.add_sub_of_le hbc,
    Nat.add_sub_of_le (Nat.le_trans hab hbc)]

private theorem le_or_lt_of_not_mem_range {a b x : Nat} (h : ¬(a ≤ x ∧ x < b)) :
    b ≤ x ∨ x < a := by
  cases Nat.lt_or_ge x a with
  | inl hlt => exact .inr hlt
  | inr hge =>
    cases Nat.lt_or_ge x b with
    | inl hlt => exact absurd ⟨hge, hlt⟩ h
    | inr hge2 => exact .inl hge2

private theorem bv64_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv64_toNat_add_ofNat {b : BitVec 64} {n : Nat} (h : b.toNat + n < 2 ^ 64) :
    (b + BitVec.ofNat 64 n).toNat = b.toNat + n := by
  rw [BitVec.toNat_add, bv64_toNat_ofNat_lt (nat_lt_of_add_lt h), Nat.mod_eq_of_lt h]

private theorem bv64_add_ofNat_sub_self (b : BitVec 64) (n : Nat) :
    b + BitVec.ofNat 64 n - b = BitVec.ofNat 64 n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem bv64_ofNat_sub {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have ha' := bv64_toNat_ofNat_lt ha
  have hb' := bv64_toNat_ofNat_lt (Nat.lt_of_le_of_lt hba ha)
  have hle : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def, ha', hb']; exact hba
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle, ha', hb',
    bv64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]

private theorem bv64_toInt_ofNat_of_lt {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  have h64 : n < 2 ^ 64 := Nat.lt_trans h (by decide : 2 ^ 63 < 2 ^ 64)
  have h2 : 2 * n < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2))
      (by decide : 2 * 2 ^ 63 ≤ 2 ^ 64)
  dsimp only [BitVec.toInt]
  rw [bv64_toNat_ofNat_lt h64, ite_eq_left h2]

private theorem alignPad_eq_zero_of_mod64 {p : BitVec 64} (h : p.toNat % 64 = 0) :
    alignPad p = 0 := by
  dsimp only [alignPad]
  rw [← Nat.mod_mod_of_dvd p.toNat (by decide : 8 ∣ 64), h]

private theorem fullFixedBytes_lt_pow64 {mv : Nat} (hmv : mv < dimacsBound) :
    Kissat.Spec.Internal.fullFixedBytes mv < 2 ^ 64 := by
  have hdim : dimacsBound ≤ 10 ^ 9 := by dsimp only [dimacsBound]; decide
  have hm : mv ≤ 10 ^ 9 := Nat.le_of_lt (Nat.lt_of_lt_of_le hmv hdim)
  have hv : Kissat.Spec.Internal.valsBytes mv ≤ 2 * 10 ^ 9 + 7 :=
    Nat.le_trans (Nat.div_mul_le_self _ 8)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) 7)
  have hmk : Kissat.Spec.Internal.markBytes mv ≤ 10 ^ 9 + 7 :=
    Nat.le_trans (Nat.div_mul_le_self _ 8) (Nat.add_le_add_right hm 7)
  have hu : Kissat.Spec.Internal.u32FullBytes mv ≤ 4 * (10 ^ 9 + 1) + 7 :=
    Nat.le_trans (Nat.div_mul_le_self _ 8)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hm 1)) 7)
  have hmd : Kissat.Spec.Internal.fullMinDepthOf mv ≤ 1000 := by
    dsimp only [Kissat.Spec.Internal.fullMinDepthOf]
    by_cases h : mv + 1 < 1000
    · rw [ite_eq_left h]; exact Nat.le_of_lt h
    · rw [ite_eq_right h]; exact Nat.le_refl 1000
  dsimp only [Kissat.Spec.Internal.fullFixedBytes]
  have hsum : 1472 + 3 * Kissat.Spec.Internal.valsBytes mv +
      5 * Kissat.Spec.Internal.markBytes mv + 16 * Kissat.Spec.Internal.u32FullBytes mv +
      80 * mv + 8 * Kissat.Spec.Internal.fullMinDepthOf mv ≤
      1472 + 3 * (2 * 10 ^ 9 + 7) + 5 * (10 ^ 9 + 7) +
      16 * (4 * (10 ^ 9 + 1) + 7) + 80 * 10 ^ 9 + 8 * 1000 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hv) 1472)
      (Nat.mul_le_mul_left 5 hmk))
      (Nat.mul_le_mul_left 16 hu))
      (Nat.mul_le_mul_left 80 hm))
      (Nat.mul_le_mul_left 8 hmd)
  exact Nat.lt_of_le_of_lt hsum (by decide)

private theorem vibesat_step_parse_hdr {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Inv : Tup Val [i64, i64] → Mem 64 → Prop}
    {inPtr cnf_len workPtr : BitVec 64} {wlen : Nat}
    {phRes : Bool} {m m_ph : Mem 64} {Js2 : Cont [i64, i64]}
    (hJs2 : ∀ xs m', Inv xs m' → Js2 xs m')
    (hph : Γ "kissat_parse_header" [i64, i64, i64] [.bool]
      (inPtr, inPtr + cnf_len, workPtr + 2304#64, ()) m
      (fun r m'' => r = (phRes, ()) ∧ m'' = m_ph) X)
    (hfalse : phRes = false → Inv (BitVec.ofNat 64 wlen, 0#64, ()) m_ph)
    (htrue : phRes = true → ∃ (mv nc : Nat),
      loadVal m_ph i64 (workPtr + 2304#64) = some (BitVec.ofNat 64 mv) ∧
      loadVal m_ph i64 (workPtr + 2304#64 + 8#64) = some (BitVec.ofNat 64 nc) ∧
      Γ "kissat_fixed_bytes" [i64] [i64] (BitVec.ofNat 64 mv, ()) m_ph
        (fun r m'' => r = (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv), ()) ∧
          m'' = m_ph) X ∧
      ((workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) - workPtr) - 2304) =
        BitVec.ofNat 64 (vibesatWasmMemOff wlen - 2304) ∧
      (BitVec.ofNat 64 (vibesatWasmMemOff wlen - 2304)).toNat = vibesatWasmMemOff wlen - 2304 ∧
      (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv)).toNat =
        Kissat.Spec.Internal.fullFixedBytes mv ∧
      (BitVec.ofNat 64 nc * 40#64 + 136#64).toNat = nc * 40 + 136 ∧
      ((¬(Kissat.Spec.Internal.fullFixedBytes mv ≤ vibesatWasmMemOff wlen - 2304 ∧
          nc * 40 + 136 ≤ (vibesatWasmMemOff wlen - 2304) -
            Kissat.Spec.Internal.fullFixedBytes mv) ∧
        Inv (BitVec.ofNat 64 wlen, 0#64, ()) m_ph) ∨
       (Kissat.Spec.Internal.fullFixedBytes mv ≤ vibesatWasmMemOff wlen - 2304 ∧
        nc * 40 + 136 ≤ (vibesatWasmMemOff wlen - 2304) -
          Kissat.Spec.Internal.fullFixedBytes mv ∧
        ∃ Rrest : Mem 64 → Prop,
          (region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)) 16384 ⋆
            (region (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) 24 ⋆ Rrest)) m_ph ∧
          ∀ m5, ((cell64 (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen))
              (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)) ⋆
            cell64 (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) + 8#64)
              (BitVec.ofNat 64 (vibesatWasmBytes wlen)) ⋆
            cell64 (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) + 16#64)
              (BitVec.ofNat 64 (vibesatWasmBytes wlen))) ⋆
            (bytes (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen))
              (List.replicate 16384 0) ⋆ Rrest)) m5 →
            Inv (BitVec.ofNat 64 (vibesatWasmMemOff wlen),
              workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen), ()) m5))) :
    wp Γ Q X
      (vibesatCarveParseHdrExpr inPtr cnf_len (BitVec.ofNat 64 wlen)
        (BitVec.ofNat 64 (vibesatWasmBytes wlen))
        (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen))
        (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)) (workPtr + 2304#64)
        (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) - workPtr) Js2) m := by
  dsimp only [vibesatCarveParseHdrExpr]
  refine wp_join_group Inv
    (fun _ xs m' hp => by fsteps_straight; exact hJs2 xs m' hp) fun Js3 hJs3 => ?_
  fsteps_straight
  refine ⟨_, _, hph, ?_, fun _ _ _ _ h => h⟩
  rintro _ _ ⟨hr, hm''⟩; cases hr; cases hm''
  cases phRes
  · fguard; fsteps_straight
    exact hJs3 (BitVec.ofNat 64 wlen, 0#64, ()) m_ph (hfalse rfl)
  · obtain ⟨mv, nc, hld_mv, hld_nc, hfb, hba_sub, hba_nat, hfb_nat, hcl_nat, hcond⟩ := htrue rfl
    fguard
    refine ⟨BitVec.ofNat 64 mv, hld_mv, ?_⟩
    fsteps_straight
    refine ⟨BitVec.ofNat 64 nc, hld_nc, ?_⟩
    fsteps_straight
    refine ⟨_, _, hfb, ?_, fun _ _ _ _ h => h⟩
    rintro _ _ ⟨hr, hm''⟩; cases hr; cases hm''
    fsteps_straight
    rw [hba_sub]
    refine wp_join_group Inv
      (fun _ xs m' hp => by fsteps_straight; exact hJs3 xs m' hp) fun Js4 hJs4 => ?_
    rcases hcond with ⟨hfail, hinv⟩ | ⟨hge1, hge2, Rrest, hm_split, hm_post⟩
    · fguard_split h1 _
      · rw [hfb_nat, hba_nat] at h1
        have hle_sub : BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv) ≤
            BitVec.ofNat 64 (vibesatWasmMemOff wlen - 2304) := by
          rw [BitVec.le_def, hfb_nat, hba_nat]; exact h1
        fguard_split h2, _ =>
          rw [hcl_nat, BitVec.toNat_sub_of_le hle_sub, hba_nat, hfb_nat] at h2
          exact absurd ⟨h1, h2⟩ hfail
        fsteps_straight
        exact hJs4 (BitVec.ofNat 64 wlen, 0#64, ()) m_ph hinv
      · fsteps_straight
        exact hJs4 (BitVec.ofNat 64 wlen, 0#64, ()) m_ph hinv
    · fsteps_straight
      have hle_sub : BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv) ≤
          BitVec.ofNat 64 (vibesatWasmMemOff wlen - 2304) := by
        rw [BitVec.le_def, hfb_nat, hba_nat]; exact hge1
      refine wp_jnz_true (by dsimp only [Arg.val]; rw [BitVec.ule_iff_le]; exact hle_sub) ?_
      fsteps_straight
      refine wp_jnz_true (by
        dsimp only [Arg.val]
        rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_sub_of_le hle_sub, hba_nat, hfb_nat,
          show (BitVec.ofNat 64 nc * 40 + 136 : BitVec 64).toNat = nc * 40 + 136 from hcl_nat]
        exact hge2) ?_
      dsimp only [vibesatCarveZeroExpr]
      refine zero_wasm_loop_zeros_wp hm_split fun m2 hm2 => ?_
      rw [sep_left_comm] at hm2
      have h24 := sep_mono (fun _ hr => region24_to_cells3 hr) hm2
      simp only [sep_ex_l] at h24
      rcases h24 with ⟨v0, v1, v2, hm2_c⟩
      rw [sep_assoc, sep_assoc] at hm2_c
      fsteps_straight
      let vW := workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)
      let vB := BitVec.ofNat 64 (vibesatWasmBytes wlen)
      let vmC := workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)
      rw [show (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 0) * 8 : BitVec 64) = 0#64
            from by decide, BitVec.add_zero]
      refine ⟨(store_cell64 vW hm2_c).1, ?_⟩
      fsteps_straight
      rw [show (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1) * 8 : BitVec 64) = 8#64
            from by decide]
      have hm3 := (store_cell64 vW hm2_c).2
      rw [sep_left_comm] at hm3
      refine ⟨(store_cell64 vB hm3).1, ?_⟩
      fsteps_straight
      rw [show (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 2) * 8 : BitVec 64) = 16#64
            from by decide]
      have hm4 := (store_cell64 vB hm3).2
      rw [sep_left_comm (cell64 vmC vW), sep_left_comm (cell64 (vmC + 8#64) vB)] at hm4
      refine ⟨(store_cell64 vB hm4).1, ?_⟩
      have hm5 := (store_cell64 vB hm4).2
      rw [sep_3cells_to_left] at hm5
      rw [bv64_add_ofNat_sub_self]
      exact hJs4 _ _ (hm_post _ hm5)

private theorem vibesat_step_carve_body {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Inv : Tup Val [i64, i64] → Mem 64 → Prop}
    {inPtr cnf_len workPtr : BitVec 64} {wlen : Nat} {m : Mem 64} {Jpar : Cont [i64, i64]}
    (hw_fit : workPtr.toNat + wlen < 2 ^ 64) (h1m : 1048576 ≤ wlen)
    (hwm_bv : (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) -
        BitVec.ofNat 64 (vibesatWasmBytes wlen)) &&& ~~~(15 : BitVec 64) =
      workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen))
    (hJpar : ∀ xs m', Inv xs m' → Jpar xs m')
    (hk : ∀ Js2 : Cont [i64, i64], (∀ xs m', Inv xs m' → Js2 xs m') →
      wp Γ Q X
        (vibesatCarveParseHdrExpr inPtr cnf_len (BitVec.ofNat 64 wlen)
          (BitVec.ofNat 64 (vibesatWasmBytes wlen))
          (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen))
          (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)) (workPtr + 2304#64)
          (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) - workPtr) Js2) m) :
    wp Γ Q X
      (vibesatCarveBodyExpr inPtr cnf_len workPtr (BitVec.ofNat 64 wlen)
        (BitVec.ofNat 64 (vibesatWasmBytes wlen))
        (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) Jpar) m := by
  have hvm_b := vibesatVmBaseOff_bounds h1m
  have hwb_b := vibesatWasmBytes_bounds wlen
  have hg := vibesatCarveGeom_of_ge h1m
  have hV_le_w : vibesatVmBaseOff wlen ≤ wlen := Nat.le_trans (Nat.le_add_right _ 32) hvm_b.2.2.1
  have hW_wb_le_w : vibesatWasmMemOff wlen + vibesatWasmBytes wlen ≤ wlen :=
    Nat.le_trans hg.2.2 hV_le_w
  have hW_le_w : vibesatWasmMemOff wlen ≤ wlen := Nat.le_trans (Nat.le_add_right _ _) hW_wb_le_w
  have h68992_wb_le_w : 68992 + vibesatWasmBytes wlen ≤ wlen :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hg.1 hV_le_w)
  have h68992_le_w : 68992 ≤ wlen := Nat.le_trans (Nat.le_add_right _ _) h68992_wb_le_w
  dsimp only [vibesatCarveBodyExpr]
  fsteps_straight
  refine wp_join_group Inv
    (fun _ xs m' hp => by fsteps_straight; exact hJpar xs m' hp) fun Js1 hJs1 => ?_
  fsteps_straight
  have hvm_nat : (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)).toNat =
      workPtr.toNat + vibesatVmBaseOff wlen :=
    bv64_toNat_add_ofNat (nat_add_lt_of_le hV_le_w hw_fit)
  have hwb_nat : (BitVec.ofNat 64 (vibesatWasmBytes wlen)).toNat = vibesatWasmBytes wlen :=
    bv64_toNat_ofNat_lt (Nat.lt_of_le_of_lt hwb_b.2 (by decide : 16777216 < 2 ^ 64))
  have hwm_nat : (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)).toNat =
      workPtr.toNat + vibesatWasmMemOff wlen :=
    bv64_toNat_add_ofNat (nat_add_lt_of_le hW_le_w hw_fit)
  have h68992_nat : (workPtr + ((3456 : BitVec 64) + 65536)).toNat = workPtr.toNat + 68992 := by
    rw [show ((3456 : BitVec 64) + 65536 : BitVec 64) = BitVec.ofNat 64 68992 from rfl]
    exact bv64_toNat_add_ofNat (nat_add_lt_of_le h68992_le_w hw_fit)
  have hp17_nat : (workPtr + ((3456 : BitVec 64) + 65536) +
      BitVec.ofNat 64 (vibesatWasmBytes wlen)).toNat =
      workPtr.toNat + 68992 + vibesatWasmBytes wlen := by
    rw [BitVec.toNat_add, h68992_nat, hwb_nat,
      Nat.mod_eq_of_lt (by rw [Nat.add_assoc]; exact nat_add_lt_of_le h68992_wb_le_w hw_fit)]
  refine wp_jnz_true (by
    dsimp only [Arg.val, BitVec.ult]
    rw [decide_eq_true_eq, hp17_nat, hvm_nat, Nat.add_assoc]
    exact Nat.add_lt_add_left hg.1 workPtr.toNat) ?_
  fsteps_straight
  rw [hwm_bv]
  refine wp_join_group Inv
    (fun _ xs m' hp => by fsteps_straight; exact hJs1 xs m' hp) fun Js2 hJs2 => ?_
  fsteps_straight
  refine wp_jnz_true (by
    dsimp only [Arg.val]
    rw [BitVec.ule_iff_le, BitVec.le_def, h68992_nat, hwm_nat]
    exact Nat.add_le_add_left hg.2.1 workPtr.toNat) ?_
  fsteps_straight
  refine wp_jnz_true (by
    dsimp only [Arg.val]
    rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_add, hwm_nat, hwb_nat, hvm_nat,
      Nat.mod_eq_of_lt (by rw [Nat.add_assoc]; exact nat_add_lt_of_le hW_wb_le_w hw_fit),
      Nat.add_assoc]
    exact Nat.add_le_add_left hg.2.2 workPtr.toNat) ?_
  fsteps_straight
  exact hk Js2 hJs2

private theorem vibesat_step_outer {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Inv : Tup Val [i64, i64] → Mem 64 → Prop}
    {inPtr cnf_len workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat} {m : Mem 64}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen) (hw3456 : 3456 ≤ wlen)
    (hfl0 : fuel ≠ 0#64) (hclen : cnf_len = BitVec.ofNat 64 cnfBytes.length)
    (hJpar : ∀ (xs : Tup Val [i64, i64]) m', Inv xs m' →
      wp Γ Q X
        (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "vibesat_solve_bytes_wasm"
          (.var inPtr, .var cnf_len, .var workPtr, .var xs.fst, .var fuel, .var xs.snd.fst, ())
          fun r => .ret (.var r.fst, ())) m')
    (hbranch :
      (wlen < 1048576 ∧ Inv (BitVec.ofNat 64 wlen, 0#64, ()) m) ∨
      (1048576 ≤ wlen ∧ ∀ Js2 : Cont [i64, i64], (∀ xs m', Inv xs m' → Js2 xs m') →
        wp Γ Q X
          (vibesatCarveParseHdrExpr inPtr cnf_len (BitVec.ofNat 64 wlen)
            (BitVec.ofNat 64 (vibesatWasmBytes wlen))
            (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen))
            (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)) (workPtr + 2304#64)
            (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) - workPtr) Js2) m)) :
    Func.wp Γ vibesat_solve_bytes_body (inPtr, cnf_len, workPtr, BitVec.ofNat 64 wlen, fuel, ())
      m Q X := by
  have hc_lt : cnfBytes.length < 2 ^ 64 := nat_lt_of_add_lt hbuf.in_fit
  have hw_lt : wlen < 2 ^ 64 := nat_lt_of_add_lt hbuf.work_fit
  have hpad0 : alignPad workPtr = 0 := alignPad_eq_zero_of_mod64 hbuf.workAlign64
  dsimp only [Func.wp, vibesat_solve_bytes_body]
  fguard_split h => exact absurd h hfl0
  fguard_split h => exact absurd h hbuf.inNe0
  fguard_split h => exact absurd h hbuf.2.1
  fsteps_straight
  refine wp_jnz_false (by
    rw [hclen]
    exact Proofs.Search.bv64_ugt_sub_allOnes_false inPtr (BitVec.ofNat 64 cnfBytes.length)
      (by rw [bv64_toNat_ofNat_lt hc_lt]; exact hbuf.in_fit)) ?_
  fsteps_straight
  refine wp_jnz_false (Proofs.Search.bv64_ugt_sub_allOnes_false workPtr (BitVec.ofNat 64 wlen)
    (by rw [bv64_toNat_ofNat_lt hw_lt]; exact hbuf.work_fit)) ?_
  have hpad_bv : (8#64 - (workPtr &&& 7#64) &&& 7#64) = 0#64 :=
    (align_pad_bv_eq workPtr).trans (by rw [hpad0])
  fguard_split hlt, _ =>
    rw [hpad_bv, BitVec.zero_add, bv64_toNat_ofNat_lt hw_lt,
      show (3456#64 : BitVec 64).toNat = 3456 from rfl] at hlt
    exact absurd hlt (Nat.not_lt_of_le hw3456)
  fsteps_straight
  rw [align_pad_bv_eq workPtr, hpad0, show BitVec.ofNat 64 0 = 0#64 from rfl,
    BitVec.add_zero, BitVec.sub_zero]
  refine wp_join_group Inv (fun _ xs m' hp => hJpar xs m' hp) fun Jpar hJpar => ?_
  rcases hbranch with ⟨hwlt1m, hinv⟩ | ⟨h1m, hk⟩
  · fguard_split hle, _ =>
      rw [bv64_toNat_ofNat_lt hw_lt] at hle; exact absurd hle (Nat.not_le_of_lt hwlt1m)
    fsteps_straight; exact hJpar (BitVec.ofNat 64 wlen, 0#64, ()) m hinv
  · fsteps_straight
    refine wp_jnz_true (by
      dsimp only [Arg.val]
      rw [BitVec.ule_iff_le, BitVec.le_def, bv64_toNat_ofNat_lt hw_lt,
        show (1048576 : BitVec 64).toNat = 1048576 from rfl]; exact h1m) ?_
    fsteps_straight
    have ⟨hvm_eq, hwb_eq, hwm_eq⟩ :=
      carve_geom_bv64 (workPtr := workPtr) (wlen := wlen) hbuf.workAlign64 hbuf.work_fit h1m
    let vmCtxBv := ((workPtr + BitVec.ofNat 64 wlen) - 32#64) &&& ~~~31#64
    let mem0 := (BitVec.ofNat 64 wlen >>> BitVec.signExtend 64 2#32) &&& ~~~65535#64
    let wasmBytesBv :=
      if mem0 < 524288#64 then 524288#64
      else if 16777216#64 < mem0 then 16777216#64 else mem0
    let m1Bv := if mem0 < 524288#64 then 524288#64 else mem0
    have hwasm_eq : (if 16777216#64 < m1Bv then 16777216#64 else m1Bv) = wasmBytesBv := by
      by_cases h1 : mem0 < 524288#64
      · simp only [m1Bv, wasmBytesBv, h1, ↓reduceIte,
          show ¬ (16777216#64 : BitVec 64) < 524288#64 from by decide]
      · simp only [m1Bv, wasmBytesBv, h1, ↓reduceIte]
    have hwm_bv : (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) -
        BitVec.ofNat 64 (vibesatWasmBytes wlen)) &&& ~~~(15 : BitVec 64) =
      workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) := by
      rw [← hvm_eq, ← hwb_eq]; exact hwm_eq
    refine wp_join_group (fun ys m' => ys = (m1Bv, ()) ∧ m' = m) ?_ ?_
    · intro _ ys m' ⟨hys, hm'⟩; cases hys; cases hm'
      fsteps_straight
      refine wp_join_group (fun zs m'' => zs = (wasmBytesBv, ()) ∧ m'' = m) ?_ ?_
      · intro _ zs m'' ⟨hzs, hm''⟩; cases hzs; cases hm''
        simp only [Blocks.get]
        rw [show (workPtr + BitVec.ofNat 64 wlen - 32 &&& ~~~31 : BitVec 64) =
            workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) from hvm_eq,
          show wasmBytesBv = BitVec.ofNat 64 (vibesatWasmBytes wlen) from hwb_eq]
        exact vibesat_step_carve_body hbuf.work_fit h1m hwm_bv hJpar hk
      · intro Js2 hJs2
        fguard_split hgt, hle =>
          exact hJs2 (16777216#64, ()) m
            ⟨by rw [← hwasm_eq, ite_eq_left (BitVec.lt_def.mpr
                (show (16777216#64 : BitVec 64).toNat < m1Bv.toNat from hgt))], rfl⟩
        fsteps_straight
        exact hJs2 (m1Bv, ()) m
          ⟨by rw [← hwasm_eq, ite_eq_right (fun h =>
              Nat.not_lt_of_le (show m1Bv.toNat ≤ (16777216#64 : BitVec 64).toNat from hle)
                (BitVec.lt_def.mp h))], rfl⟩
    · intro Js1 hJs1
      fguard_split hlt, hge =>
        exact hJs1 (524288#64, ()) m
          ⟨by dsimp only [m1Bv]
              rw [ite_eq_left (BitVec.lt_def.mpr
                (show mem0.toNat < (524288#64 : BitVec 64).toNat from hlt))], rfl⟩
      fsteps_straight
      exact hJs1 (mem0, ()) m
        ⟨by dsimp only [m1Bv]
            rw [ite_eq_right (fun h =>
              Nat.not_lt_of_le (show (524288#64 : BitVec 64).toNat ≤ mem0.toNat from hge)
                (BitVec.lt_def.mp h))], rfl⟩

private theorem vibesat_solve_bytes_det_step {topoMod : Module}
    (hModOk : ModuleOk (runEnv (vibesatLinkedMod topoMod)) (vibesatLinkedMod topoMod))
    (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen f_w : Nat}
    {xs0 : Tup Val [i64, i64]} {m m0 : Mem 64}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen) (hw3456 : 3456 ≤ wlen)
    (hfl0 : fuel ≠ 0#64)
    (hrun_w : interpFn (vibesatLinkedMod topoMod) f_w fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, xs0.fst, fuel, xs0.snd.fst, ()) m0 =
      .ok (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, xs0.fst, fuel, xs0.snd.fst, ()) m0).1
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, xs0.fst, fuel, xs0.snd.fst, ()) m0).2)
    (hbranch :
      (wlen < 1048576 ∧ xs0 = (BitVec.ofNat 64 wlen, 0#64, ()) ∧ m0 = m) ∨
      (1048576 ≤ wlen ∧ ∃ (phRes : Bool) (m_ph : Mem 64) (f_ph : Nat),
        interpFn (vibesatLinkedMod topoMod) f_ph Src.Dimacs.fns[5]
          (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ()) m =
          .ok (phRes, ()) m_ph ∧
        (phRes = false → xs0 = (BitVec.ofNat 64 wlen, 0#64, ()) ∧ m0 = m_ph) ∧
        (phRes = true → ∃ (mv nc f_fb : Nat),
          loadVal m_ph i64 (workPtr + 2304#64) = some (BitVec.ofNat 64 mv) ∧
          loadVal m_ph i64 (workPtr + 2304#64 + 8#64) = some (BitVec.ofNat 64 nc) ∧
          interpFn (vibesatLinkedMod topoMod) f_fb Src.Internal.fns[2]
            (BitVec.ofNat 64 mv, ()) m_ph =
            .ok (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv), ()) m_ph ∧
          ((workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) - workPtr) - 2304) =
            BitVec.ofNat 64 (vibesatWasmMemOff wlen - 2304) ∧
          (BitVec.ofNat 64 (vibesatWasmMemOff wlen - 2304)).toNat =
            vibesatWasmMemOff wlen - 2304 ∧
          (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv)).toNat =
            Kissat.Spec.Internal.fullFixedBytes mv ∧
          (BitVec.ofNat 64 nc * 40#64 + 136#64).toNat = nc * 40 + 136 ∧
          ((¬(Kissat.Spec.Internal.fullFixedBytes mv ≤ vibesatWasmMemOff wlen - 2304 ∧
              nc * 40 + 136 ≤ (vibesatWasmMemOff wlen - 2304) -
                Kissat.Spec.Internal.fullFixedBytes mv) ∧
            xs0 = (BitVec.ofNat 64 wlen, 0#64, ()) ∧ m0 = m_ph) ∨
           (Kissat.Spec.Internal.fullFixedBytes mv ≤ vibesatWasmMemOff wlen - 2304 ∧
            nc * 40 + 136 ≤ (vibesatWasmMemOff wlen - 2304) -
              Kissat.Spec.Internal.fullFixedBytes mv ∧
            xs0 = (BitVec.ofNat 64 (vibesatWasmMemOff wlen),
              workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen), ()) ∧
            ∃ Rrest : Mem 64 → Prop,
              (region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)) 16384 ⋆
                (region (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) 24 ⋆ Rrest)) m_ph ∧
              ∀ m5, ((cell64 (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen))
                  (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)) ⋆
                cell64 (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) + 8#64)
                  (BitVec.ofNat 64 (vibesatWasmBytes wlen)) ⋆
                cell64 (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) + 16#64)
                  (BitVec.ofNat 64 (vibesatWasmBytes wlen))) ⋆
                (bytes (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen))
                  (List.replicate 16384 0) ⋆ Rrest)) m5 → m5 = m0))))) :
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m =
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, xs0.fst, fuel, xs0.snd.fst, ()) m0 := by
  let resW := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
    (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, xs0.fst, fuel, xs0.snd.fst, ()) m0
  have hwp : Func.wp (Env.ofModule (vibesatLinkedMod topoMod) (runEnv (vibesatLinkedMod topoMod)))
      vibesat_solve_bytes_body
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m
      (fun r m' => r = resW.1 ∧ m' = resW.2) (fun _ _ _ _ => False) := by
    refine vibesat_step_outer (Inv := fun xs m' => xs = xs0 ∧ m' = m0) hbuf hw3456 hfl0 rfl ?_ ?_
    · rintro _ _ ⟨rfl, rfl⟩
      refine ⟨_, _, runEnv_vibesat_call_intro
          (P := fun (r : Tup Val [i64]) m'' => r = resW.1 ∧ m'' = resW.2)
          hModOk.nodup (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hrun_w ⟨rfl, rfl⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro r m'' ⟨rfl, rfl⟩; fsteps_straight; exact ⟨rfl, rfl⟩
    · rcases hbranch with ⟨hwlt1m, hxs0, hm0⟩ | ⟨h1m, phRes, m_ph, f_ph, hph_v, hfalse, htrue⟩
      · exact .inl ⟨hwlt1m, hxs0.symm, hm0.symm⟩
      · refine .inr ⟨h1m, fun Js2 hJs2 => vibesat_step_parse_hdr hJs2
          (runEnv_vibesat_call_intro (P := fun r m'' => r = (phRes, ()) ∧ m'' = m_ph)
            hModOk.nodup (fnMem_parseHeader_v (topoMod := topoMod)) hph_v ⟨rfl, rfl⟩)
          (fun hf => ⟨(hfalse hf).1.symm, (hfalse hf).2.symm⟩) fun ht => ?_⟩
        obtain ⟨mv, nc, f_fb, hld_mv, hld_nc, hfb_v, hba_sub, hba_nat, hfb_nat, hcl_nat, hcond⟩ :=
          htrue ht
        refine ⟨mv, nc, hld_mv, hld_nc, runEnv_vibesat_call_intro
            (P := fun r m'' => r = (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv), ()) ∧
              m'' = m_ph)
            hModOk.nodup fnMem_fixedBytes_bnd hfb_v ⟨rfl, rfl⟩,
          hba_sub, hba_nat, hfb_nat, hcl_nat, ?_⟩
        rcases hcond with ⟨hfail, hxs0, hm0⟩ | ⟨hge1, hge2, hxs0, Rrest, hm_split, hm_post⟩
        · exact .inl ⟨hfail, hxs0.symm, hm0.symm⟩
        · exact .inr ⟨hge1, hge2, Rrest, hm_split, fun m5 hm5 => ⟨hxs0.symm, hm_post m5 hm5⟩⟩
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) :=
    ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet hops_g)
  obtain ⟨_, _, _, hrun, hok⟩ :=
    interpFn_terminates_of_wp hModOk rfl (fnVibesatSolveBytes_mem (topoMod := topoMod)) hwp
  rw [detOutcome_eq_of_interpFn hrun, hok.1, hok.2]; rfl

theorem vibesat_solve_bytes_step_lt1m_eq {wm : WModule} {topoMod : Module} {wf : WFunc}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat} {m : Mem 64}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen)
    (hw3456 : 3456 ≤ wlen) (hwlt1m : wlen < 1048576) (hfl0 : fuel ≠ 0#64)
    {f_w : Nat}
    (hrun_w : interpFn (vibesatLinkedMod topoMod) f_w fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ()) m =
      .ok (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
          m).1
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
          m).2) :
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m =
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
      m :=
  vibesat_solve_bytes_det_step
    (runEnv_vibesat_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd hops_g)
    hops_g hbuf hw3456 hfl0 (xs0 := (BitVec.ofNat 64 wlen, 0#64, ())) hrun_w
    (.inl ⟨hwlt1m, rfl, rfl⟩)

theorem vibesat_solve_bytes_step_parseHeader_false {wm : WModule} {topoMod : Module}
    {wf : WFunc} (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat} {m m_ph : Mem 64}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen) (h1m : 1048576 ≤ wlen)
    (hfl0 : fuel ≠ 0#64) {f_ph f_w : Nat}
    (hph : interpFn kissatModule f_ph Src.Dimacs.fns[5]
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ()) m =
      .ok (false, ()) m_ph)
    (hrun_w : interpFn (vibesatLinkedMod topoMod) f_w fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
      m_ph =
      .ok (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
          m_ph).1
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
          m_ph).2) :
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m =
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
      m_ph :=
  vibesat_solve_bytes_det_step
    (runEnv_vibesat_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd hops_g)
    hops_g hbuf (Nat.le_trans (by decide : 3456 ≤ 1048576) h1m) hfl0
    (xs0 := (BitVec.ofNat 64 wlen, 0#64, ())) hrun_w
    (.inr ⟨h1m, false, m_ph, f_ph,
      interpFn_kissat40_to_vibesat hnd parseHeader_mem_kissat40 hph,
      fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩)

private theorem step_carve_post_mem_eq {inPtr workPtr : BitVec 64}
    {cnfBytes wAfterHdr : List UInt8} {wlen offW wb offV : Nat} {m_ph : Mem 64}
    (hwah_len : wAfterHdr.length = wlen)
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen)
    (hm_ph_eq : m_ph = (cnfBytes.At inPtr).union (wAfterHdr.At workPtr))
    (hwb_ge : 16384 ≤ wb) (hwb_le : offW + wb ≤ offV)
    (hoffV : offV + 32 ≤ wlen) (hwb_lt : wb < 2 ^ 63) :
    let vmBytes : List UInt8 :=
      Int.toBytes 8 (workPtr + BitVec.ofNat 64 offW).toInt ++
      Int.toBytes 8 (wb : Int) ++ Int.toBytes 8 (wb : Int)
    let wZ := spliceBytes wAfterHdr offW (List.replicate 16384 0)
    let wPost := spliceBytes wZ offV vmBytes
    (region (workPtr + BitVec.ofNat 64 offW) 16384 ⋆
      (region (workPtr + BitVec.ofNat 64 offV) 24 ⋆
        (bytes inPtr cnfBytes ⋆ bytes workPtr (wAfterHdr.take offW) ⋆
          bytes (workPtr + BitVec.ofNat 64 (offW + 16384))
            ((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))) ⋆
          bytes (workPtr + BitVec.ofNat 64 (offV + 24)) (wAfterHdr.drop (offV + 24))))) m_ph ∧
    ∀ m_out,
      ((cell64 (workPtr + BitVec.ofNat 64 offV) (workPtr + BitVec.ofNat 64 offW) ⋆
        cell64 (workPtr + BitVec.ofNat 64 offV + 8#64) (BitVec.ofNat 64 wb) ⋆
        cell64 (workPtr + BitVec.ofNat 64 offV + 16#64) (BitVec.ofNat 64 wb)) ⋆
       (bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0) ⋆
        (bytes inPtr cnfBytes ⋆ bytes workPtr (wAfterHdr.take offW) ⋆
         bytes (workPtr + BitVec.ofNat 64 (offW + 16384))
           ((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))) ⋆
         bytes (workPtr + BitVec.ofNat 64 (offV + 24)) (wAfterHdr.drop (offV + 24))))) m_out →
      m_out = (cnfBytes.At inPtr).union (wPost.At workPtr) := by
  intro vmBytes wZ wPost
  have hw_fit := hbuf.work_fit
  have hw_lt : wlen < 2 ^ 64 := nat_lt_of_add_lt hw_fit
  have hW16_le_V : offW + 16384 ≤ offV :=
    Nat.le_trans (Nat.add_le_add_left hwb_ge offW) hwb_le
  have hV24_le_w : offV + 24 ≤ wlen :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 32) offV) hoffV
  have hV_le_w : offV ≤ wlen := Nat.le_trans (Nat.le_add_right offV 24) hV24_le_w
  have hW16_le_w : offW + 16384 ≤ wlen := Nat.le_trans hW16_le_V hV_le_w
  have hW_le_V : offW ≤ offV := Nat.le_trans (Nat.le_add_right offW 16384) hW16_le_V
  have hW_le_w : offW ≤ wlen := Nat.le_trans hW_le_V hV_le_w
  have hW16_add_sub : offW + 16384 + (offV - (offW + 16384)) = offV :=
    Nat.add_sub_of_le hW16_le_V
  have hvmB_l : vmBytes.length = 24 := by simp [vmBytes, Int.toBytes_length]
  have hwZ_l : wZ.length = wlen := by
    rw [spliceBytes_length (by rw [List.length_replicate, hwah_len]; exact hW16_le_w), hwah_len]
  have hwb_toInt : (BitVec.ofNat 64 wb).toInt = (wb : Int) := bv64_toInt_ofNat_of_lt hwb_lt
  refine ⟨?_, fun m_out hm_out => ?_⟩
  · have hsplit_a : wAfterHdr =
        wAfterHdr.take offW ++
        (((wAfterHdr.drop offW).take 16384) ++
        (((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))) ++
        (((wAfterHdr.drop offV).take 24) ++
        wAfterHdr.drop (offV + 24)))) := by
      have s1 := List.take_append_drop offW wAfterHdr
      have s2 := List.take_append_drop 16384 (wAfterHdr.drop offW)
      have s3 := List.take_append_drop (offV - (offW + 16384)) (wAfterHdr.drop (offW + 16384))
      have s4 := List.take_append_drop 24 (wAfterHdr.drop offV)
      rw [List.drop_drop] at s2 s3 s4
      rw [hW16_add_sub] at s3
      rw [s4, s3, s2, s1]
    have hl1 : (wAfterHdr.take offW).length = offW :=
      List.length_take_of_le (hwah_len ▸ hW_le_w)
    have hl2 : ((wAfterHdr.drop offW).take 16384).length = 16384 :=
      List.length_take_of_le (by
        rw [List.length_drop, hwah_len]; exact Nat.le_sub_of_add_le' hW16_le_w)
    have hl3 : ((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))).length =
        offV - (offW + 16384) :=
      List.length_take_of_le (by
        rw [List.length_drop, hwah_len]; exact Nat.sub_le_sub_right hV_le_w _)
    have hl4 : ((wAfterHdr.drop offV).take 24).length = 24 :=
      List.length_take_of_le (by
        rw [List.length_drop, hwah_len]; exact Nat.le_sub_of_add_le' hV24_le_w)
    have h4_len : 24 + (wlen - (offV + 24)) = wlen - offV := nat_add_sub_add hV24_le_w
    have h3_len : (offV - (offW + 16384)) + (wlen - offV) = wlen - (offW + 16384) :=
      nat_sub_add_sub hW16_le_V hV_le_w
    have h2_len : 16384 + (wlen - (offW + 16384)) = wlen - offW := nat_add_sub_add hW16_le_w
    have h1_len : offW + (wlen - offW) = wlen := Nat.add_sub_of_le hW_le_w
    have hsub_le64 : ∀ k, wlen - k ≤ 2 ^ 64 :=
      fun k => Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le wlen k) hw_lt)
    have hm_base : (bytes inPtr cnfBytes ⋆ bytes workPtr (wAfterHdr.take offW ++
        (((wAfterHdr.drop offW).take 16384) ++
        (((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))) ++
        (((wAfterHdr.drop offV).take 24) ++
        wAfterHdr.drop (offV + 24)))))) m_ph := by
      rw [← hsplit_a]
      exact sep_iff.mpr ⟨_, _, hm_ph_eq.symm,
        bytes_At_inter_empty hbuf.in_fit (hwah_len ▸ hbuf.work_fit) (hwah_len ▸ hdj), rfl, rfl⟩
    rw [bytes_append_sep_bnd hl1 (by
          simp only [List.length_append, hl1, hl2, hl3, hl4, List.length_drop, hwah_len,
            h4_len, h3_len, h2_len, h1_len]
          exact Nat.le_of_lt hw_lt),
      bytes_append_sep_bnd hl2 (by
          simp only [List.length_append, hl2, hl3, hl4, List.length_drop, hwah_len,
            h4_len, h3_len, h2_len]
          exact hsub_le64 _),
      bytes_append_sep_bnd hl3 (by
          simp only [List.length_append, hl3, hl4, List.length_drop, hwah_len, h4_len, h3_len]
          exact hsub_le64 _),
      bytes_append_sep_bnd hl4 (by
          rw [hl4, List.length_drop, hwah_len, h4_len]; exact hsub_le64 _)] at hm_base
    simp only [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, hW16_add_sub] at hm_base
    have hr2 : ∀ m_r, bytes (workPtr + BitVec.ofNat 64 offW)
          ((wAfterHdr.drop offW).take 16384) m_r →
        region (workPtr + BitVec.ofNat 64 offW) 16384 m_r :=
      fun _ h => by unfold bytes at h; exact ⟨_, hl2, h.symm⟩
    have hr4 : ∀ m_r, bytes (workPtr + BitVec.ofNat 64 offV)
          ((wAfterHdr.drop offV).take 24) m_r →
        region (workPtr + BitVec.ofNat 64 offV) 24 m_r :=
      fun _ h => by unfold bytes at h; exact ⟨_, hl4, h.symm⟩
    have hm_reg1 :=
      sep_mono_r (fun _ h1 => sep_mono_r (fun _ h2 => sep_mono hr2 h2) h1) hm_base
    have hm_reg := sep_mono_r (fun _ h1 => sep_mono_r (fun _ h2 =>
      sep_mono_r (fun _ h3 => sep_mono_r (fun _ h4 => sep_mono hr4 h4) h3) h2) h1) hm_reg1
    rw [sep_carve_pre_rearrange] at hm_reg
    exact hm_reg
  · have hvm_b_at :
        (cell64 (workPtr + BitVec.ofNat 64 offV) (workPtr + BitVec.ofNat 64 offW) ⋆
         cell64 (workPtr + BitVec.ofNat 64 offV + 8#64) (BitVec.ofNat 64 wb) ⋆
         cell64 (workPtr + BitVec.ofNat 64 offV + 16#64) (BitVec.ofNat 64 wb)) =
        bytes (workPtr + BitVec.ofNat 64 offV) vmBytes := by
      symm; dsimp only [vmBytes]
      rw [← hwb_toInt, List.append_assoc,
        bytes_append_sep_bnd (Int.toBytes_length 8 _) (by
          simp only [List.length_append, Int.toBytes_length]; decide),
        bytes_append_sep_bnd (Int.toBytes_length 8 _) (by rw [Int.toBytes_length]; decide),
        show (workPtr + BitVec.ofNat 64 offV + 8#64) + 8#64 =
          workPtr + BitVec.ofNat 64 offV + 16#64 from by rw [BitVec.add_assoc]; rfl,
        ← sep_assoc]; rfl
    have hwpost_bytes : bytes workPtr wPost =
        (bytes workPtr (wAfterHdr.take offW) ⋆
         bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0) ⋆
         bytes (workPtr + BitVec.ofNat 64 (offW + 16384))
           ((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))) ⋆
         bytes (workPtr + BitVec.ofNat 64 offV) vmBytes ⋆
         bytes (workPtr + BitVec.ofNat 64 (offV + 24)) (wAfterHdr.drop (offV + 24))) := by
      have hl1 : (wAfterHdr.take offW).length = offW :=
        List.length_take_of_le (hwah_len ▸ hW_le_w)
      have hl2 : (List.replicate 16384 (0 : UInt8)).length = 16384 := List.length_replicate
      have hl3 : ((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))).length =
          offV - (offW + 16384) :=
        List.length_take_of_le (by
          rw [List.length_drop, hwah_len]; exact Nat.sub_le_sub_right hV_le_w _)
      have hz_eq : wZ.take offV =
          wAfterHdr.take offW ++ List.replicate 16384 0 ++
            (wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384)) := by
        apply List.ext_getElem?; intro i
        by_cases h1 : i < offW
        · rw [List.getElem?_take_of_lt (Nat.lt_of_lt_of_le h1 hW_le_V),
            spliceBytes_get?_lt (hwah_len ▸ hW_le_w) h1,
            List.getElem?_append_left (by
              rw [List.length_append, hl1, hl2]
              exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)),
            List.getElem?_append_left (by rw [hl1]; exact h1),
            List.getElem?_take_of_lt h1]
        · by_cases h2 : i < offW + 16384
          · rw [List.getElem?_take_of_lt (Nat.lt_of_lt_of_le h2 hW16_le_V),
              spliceBytes_get?_mid (hwah_len ▸ hW_le_w) (Nat.le_of_not_lt h1)
                (by rw [List.length_replicate]; exact h2),
              List.getElem?_append_left (by rw [List.length_append, hl1, hl2]; exact h2),
              List.getElem?_append_right (by rw [hl1]; exact Nat.le_of_not_lt h1), hl1]
          · by_cases h3 : i < offV
            · rw [List.getElem?_take_of_lt h3,
                spliceBytes_get?_ge (by rw [List.length_replicate, hwah_len]; exact hW16_le_w)
                  (by rw [List.length_replicate]; exact Nat.le_of_not_lt h2),
                List.getElem?_append_right (by
                  rw [List.length_append, hl1, hl2]; exact Nat.le_of_not_lt h2),
                List.length_append, hl1, hl2,
                List.getElem?_take_of_lt (Nat.sub_lt_sub_right (Nat.le_of_not_lt h2) h3),
                List.getElem?_drop]
              exact congrArg (wAfterHdr[·]?) (Nat.add_sub_of_le (Nat.le_of_not_lt h2)).symm
            · rw [List.getElem?_eq_none (by
                  rw [List.length_take, hwZ_l]
                  exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_not_lt h3)),
                List.getElem?_eq_none (by
                  rw [List.length_append, List.length_append, hl1, hl2, hl3, hW16_add_sub]
                  exact Nat.le_of_not_lt h3)]
      have hz_drop : wZ.drop (offV + 24) = wAfterHdr.drop (offV + 24) := by
        apply List.ext_getElem?; intro i
        rw [List.getElem?_drop, List.getElem?_drop]
        exact spliceBytes_get?_ge (by rw [List.length_replicate, hwah_len]; exact hW16_le_w)
          (by rw [List.length_replicate]
              exact Nat.le_trans hW16_le_V
                (Nat.le_trans (Nat.le_add_right _ 24) (Nat.le_add_right _ i)))
      dsimp only [wPost]
      rw [spliceBytes_sep (by rw [hwZ_l]; exact hbuf.work_fit)
          (by rw [hvmB_l, hwZ_l]; exact hV24_le_w),
        hvmB_l, hz_eq, hz_drop,
        bytes_append_sep_bnd (n := offW + 16384) (by rw [List.length_append, hl1, hl2])
          (by rw [List.length_append, hl1, hl2, hl3, hW16_add_sub]
              exact Nat.le_of_lt (Nat.lt_of_le_of_lt hV_le_w hw_lt)),
        bytes_append_sep_bnd hl1 (by
          rw [hl1, hl2]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt hW16_le_w hw_lt))]
    have hm_all : (bytes inPtr cnfBytes ⋆ bytes workPtr wPost) m_out := by
      rw [hvm_b_at, sep_carve_rearrange] at hm_out
      rw [hwpost_bytes]; exact hm_out
    rcases sep_iff.mp hm_all with ⟨_, _, hu, _, rfl, rfl⟩
    exact hu.symm

private theorem vibesat_solve_bytes_step_parseHeader_some_carve
    {wm : WModule} {topoMod : Module} {wf : WFunc}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (h1m : 1048576 ≤ wInit.length) (hfl0 : fuel ≠ 0#64)
    {mv nc : Nat} {rest : List UInt8}
    (hph : Ref.parseHeader cnfBytes = some (mv, nc, rest))
    (hcarve : vibesatCarveCondBool cnfBytes wInit.length = true)
    {d' : KissatDimacs} {m_ph : Mem 64}
    (hmv_b : mv < dimacsBound) (hnc_b : nc < dimacsBound)
    (hdmv : d'.mv = BitVec.ofNat 64 mv) (hdnc : d'.nc = BitVec.ofNat 64 nc)
    (hdval : d'.val = BitVec.ofNat 64 nc)
    (hm_ph_eq : m_ph = (cnfBytes.At inPtr).union ((spliceBytes wInit 2304 d'.toBytes).At workPtr))
    {f_ph f_fb : Nat}
    (hph_v : interpFn (vibesatLinkedMod topoMod) f_ph Src.Dimacs.fns[5]
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ())
      ((cnfBytes.At inPtr).union (wInit.At workPtr)) = .ok (true, ()) m_ph)
    (hfb_v : interpFn (vibesatLinkedMod topoMod) f_fb Src.Internal.fns[2]
      (BitVec.ofNat 64 mv, ()) m_ph =
      .ok (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv), ()) m_ph)
    (hModOk : ModuleOk (runEnv (vibesatLinkedMod topoMod)) (vibesatLinkedMod topoMod))
    (hld_mv : loadVal m_ph i64 (workPtr + 2304#64) = some (BitVec.ofNat 64 mv))
    (hld_nc : loadVal m_ph i64 (workPtr + 2304#64 + 8#64) = some (BitVec.ofNat 64 nc))
    (hba_sub : ((workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) - workPtr) - 2304) =
      BitVec.ofNat 64 (vibesatWasmMemOff wInit.length - 2304))
    (hba_nat : (BitVec.ofNat 64 (vibesatWasmMemOff wInit.length - 2304)).toNat =
      vibesatWasmMemOff wInit.length - 2304)
    (hfb_nat : (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv)).toNat =
      Kissat.Spec.Internal.fullFixedBytes mv)
    (hcl_nat : (BitVec.ofNat 64 nc * 40#64 + 136#64).toNat = nc * 40 + 136)
    (hsh_c : VibesatCarveShape (vibesatCarveCondBool cnfBytes wInit.length) wInit.length) :
    ∃ (dOut : KissatDimacs) (wPost : List UInt8),
      mv < dimacsBound ∧ nc < dimacsBound ∧
      dOut.mv = BitVec.ofNat 64 mv ∧ dOut.nc = BitVec.ofNat 64 nc ∧
      dOut.val = BitVec.ofNat 64 nc ∧ wPost.length = wInit.length ∧
      (∀ off, off < wInit.length → off < 2304 ∨
        (2336 ≤ off ∧ (true = false ∨
          (¬(vibesatWasmMemOff wInit.length ≤ off ∧ off < vibesatWasmMemOff wInit.length + 16384) ∧
           ¬(vibesatVmBaseOff wInit.length ≤ off ∧ off < vibesatVmBaseOff wInit.length + 24)))) →
        wPost[off]? = wInit[off]?) ∧
      (∀ off, 2304 ≤ off → off < 2336 → wPost[off]? = dOut.toBytes[off - 2304]?) ∧
      (true = true →
        (wPost.drop (vibesatWasmMemOff wInit.length)).take 16384 = List.replicate 16384 0 ∧
        (wPost.drop (vibesatVmBaseOff wInit.length)).take 24 =
          Int.toBytes 8 (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length)).toInt ++
          Int.toBytes 8 (vibesatWasmBytes wInit.length) ++
          Int.toBytes 8 (vibesatWasmBytes wInit.length)) ∧
      detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
        ((cnfBytes.At inPtr).union (wInit.At workPtr)) =
      detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr,
          BitVec.ofNat 64 (vibesatWasmMemOff wInit.length), fuel,
          workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length), ())
        ((cnfBytes.At inPtr).union (wPost.At workPtr)) := by
  have hvm_b := vibesatVmBaseOff_bounds h1m
  have hwb_b := vibesatWasmBytes_bounds wInit.length
  have hg := vibesatCarveGeom_of_ge h1m
  let offW := vibesatWasmMemOff wInit.length
  let wb := vibesatWasmBytes wInit.length
  let offV := vibesatVmBaseOff wInit.length
  have h2336_le_w : 2304 + 32 ≤ wInit.length := Nat.le_trans (by decide : 2304 + 32 ≤ 1048576) h1m
  have h2304_le_w : 2304 ≤ wInit.length := Nat.le_trans (by decide : 2304 ≤ 2304 + 32) h2336_le_w
  have h2336_le_W : 2336 ≤ offW := Nat.le_trans (by decide : 2336 ≤ 68992) hg.2.1
  have h2304_le_W : 2304 ≤ offW := Nat.le_trans (by decide : 2304 ≤ 2336) h2336_le_W
  have h16k_le_wb : 16384 ≤ wb := Nat.le_trans (by decide : 16384 ≤ 524288) hwb_b.1
  have hwb_lt63 : wb < 2 ^ 63 := Nat.lt_of_le_of_lt hwb_b.2 (by decide : 16777216 < 2 ^ 63)
  have hW16_le_V : offW + 16384 ≤ offV := Nat.le_trans (Nat.add_le_add_left h16k_le_wb offW) hg.2.2
  have hV24_le_w : offV + 24 ≤ wInit.length :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 32) offV) hvm_b.2.2.1
  have hV_le_w : offV ≤ wInit.length := Nat.le_trans (Nat.le_add_right offV 24) hV24_le_w
  have hW16_le_w : offW + 16384 ≤ wInit.length := Nat.le_trans hW16_le_V hV_le_w
  have hW_le_V : offW ≤ offV := Nat.le_trans (Nat.le_add_right offW 16384) hW16_le_V
  have hW_le_w : offW ≤ wInit.length := Nat.le_trans hW_le_V hV_le_w
  have hW_lt_w : offW < wInit.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 16384)) hW16_le_w
  let wAfterHdr := spliceBytes wInit 2304 d'.toBytes
  have hwah_len : wAfterHdr.length = wInit.length :=
    spliceBytes_length (by rw [KissatDimacs.toBytes_length]; exact h2336_le_w)
  have hcc : vibesatWasmCarveCond cnfBytes wInit.length :=
    vibesatCarveCondBool_true_iff.mp hcarve
  have hs := hsh_c.2 hcarve
  let vmBytes : List UInt8 :=
    Int.toBytes 8 (workPtr + BitVec.ofNat 64 offW).toInt ++
    Int.toBytes 8 (wb : Int) ++ Int.toBytes 8 (wb : Int)
  have hvmB_l : vmBytes.length = 24 := by simp [vmBytes, Int.toBytes_length]
  let wZ := spliceBytes wAfterHdr offW (List.replicate 16384 0)
  have hwZ_l : wZ.length = wInit.length := by
    rw [spliceBytes_length (by rw [List.length_replicate, hwah_len]; exact hW16_le_w), hwah_len]
  let wPost := spliceBytes wZ offV vmBytes
  have hwPost_l : wPost.length = wInit.length := by
    rw [spliceBytes_length (by rw [hvmB_l, hwZ_l]; exact hV24_le_w), hwZ_l]
  have hwb_toInt : (BitVec.ofNat 64 wb).toInt = (wb : Int) := bv64_toInt_ofNat_of_lt hwb_lt63
  have hw_sub : Kissat.Spec.Internal.fullFixedBytes mv ≤ offW - 2304 ∧
      nc * 40 + 136 ≤ (offW - 2304) - Kissat.Spec.Internal.fullFixedBytes mv := by
    rcases hcc with ⟨_, _, _, _, mv', nc', rest', hph', hf0', hnc'⟩
    rw [hph] at hph'; cases hph'; exact ⟨hf0', hnc'⟩
  obtain ⟨hm_ph_split, hm_post_eq⟩ :=
    step_carve_post_mem_eq (offW := offW) (wb := wb) (offV := offV)
      hwah_len hbuf hdj hm_ph_eq h16k_le_wb hg.2.2 hvm_b.2.2.1 hwb_lt63
  let mPost := (cnfBytes.At inPtr).union (wPost.At workPtr)
  have hpost_z : (wPost.drop offW).take 16384 = List.replicate 16384 0 := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < 16384
    · rw [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_replicate]
      simp only [hi, ↓reduceIte]
      have hlt_v : offW + i < offV :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi offW) hW16_le_V
      dsimp only [wPost, wZ]
      rw [spliceBytes_get?_lt (hwZ_l ▸ hV_le_w) hlt_v,
        spliceBytes_get?_mid (hwah_len ▸ hW_le_w) (Nat.le_add_right offW i)
          (by rw [List.length_replicate]; exact Nat.add_lt_add_left hi offW),
        Nat.add_sub_cancel_left, List.getElem?_replicate]
      simp only [hi, ↓reduceIte]
    · have hl_none : ((wPost.drop offW).take 16384).length ≤ i := by
        rw [List.length_take]
        exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_not_lt hi)
      rw [List.getElem?_eq_none hl_none,
        List.getElem?_eq_none (by rw [List.length_replicate]; exact Nat.le_of_not_lt hi)]
  have hpost_vm : (wPost.drop offV).take 24 = vmBytes := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < 24
    · rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
      dsimp only [wPost]
      rw [spliceBytes_get?_mid (hwZ_l ▸ hV_le_w) (Nat.le_add_right offV i)
          (by rw [hvmB_l]; exact Nat.add_lt_add_left hi offV),
        Nat.add_sub_cancel_left]
    · have hl_none : ((wPost.drop offV).take 24).length ≤ i := by
        rw [List.length_take]
        exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_not_lt hi)
      rw [List.getElem?_eq_none hl_none,
        List.getElem?_eq_none (by rw [hvmB_l]; exact Nat.le_of_not_lt hi)]
  have hm_inv : WasmMemInv true (workPtr + BitVec.ofNat 64 offV)
      (workPtr + BitVec.ofNat 64 offW) (BitVec.ofNat 64 wb) (BitVec.ofNat 64 wb)
      (fun hm => (solveBytesMem inPtr workPtr cnfBytes offW ⋆
        (region (workPtr + BitVec.ofNat 64 offW + BitVec.ofNat 64 wb)
          (offV - (offW + wb)) ⋆
        region ((workPtr + BitVec.ofNat 64 offV) + 24#64) (wInit.length - (offV + 24)))) hm)
      mPost := by
    have hsh_t : VibesatCarveShape true wInit.length := by rw [← hcarve]; exact hsh_c
    have hinv := vibesat_wasmMemInv_of_prefix (inPtr := inPtr) (workPtr := workPtr)
      (cnfBytes := cnfBytes) (wInit := wPost) (wPre := wPost.take offW) (ka := offW)
      (hwPost_l ▸ hbuf) (hwPost_l ▸ hdj) hs.2.1 (hwPost_l ▸ hW_le_w)
      (List.length_take_of_le (hwPost_l ▸ hW_le_w))
      (fun _ => ⟨hwPost_l ▸ hsh_t, by rw [hwPost_l], hpost_z, by
        simpa only [hwPost_l, ← hwb_toInt] using hpost_vm⟩)
    have hlt_w : decide (offW < wPost.length) = true := decide_eq_true (hwPost_l ▸ hW_lt_w)
    simp only [hlt_w, ↓reduceIte, List.take_append_drop] at hinv
    simpa only [hwPost_l] using hinv
  have hsh_t : VibesatCarveShape true wInit.length := by rw [← hcarve]; exact hsh_c
  obtain ⟨⟨f_w, hrun_w⟩, _⟩ := vibesat_wasm_run_of_inv hv haux hsub hacyc hext hexits hwf hnm hmem
    hty hfEntry hnd hops_g hbuf hsh_t (carve := true) (fuel := fuel) (m := mPost)
    (by simpa only [↓reduceIte] using hm_inv)
  simp only [↓reduceIte] at hrun_w
  have hret_eq : detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
      ((cnfBytes.At inPtr).union (wInit.At workPtr)) =
      detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 offW,
          fuel, workPtr + BitVec.ofNat 64 offV, ()) mPost :=
    vibesat_solve_bytes_det_step hModOk hops_g hbuf
      (Nat.le_trans (by decide : 3456 ≤ 1048576) h1m) hfl0
      (xs0 := (BitVec.ofNat 64 offW, workPtr + BitVec.ofNat 64 offV, ())) hrun_w
      (.inr ⟨h1m, true, m_ph, f_ph, hph_v, fun h => Bool.noConfusion h, fun _ =>
        ⟨mv, nc, f_fb, hld_mv, hld_nc, hfb_v, hba_sub, hba_nat, hfb_nat, hcl_nat,
          .inr ⟨hw_sub.1, hw_sub.2, rfl, _, hm_ph_split, hm_post_eq⟩⟩⟩)
  refine ⟨d', wPost, hmv_b, hnc_b, hdmv, hdnc, hdval, hwPost_l, ?_, ?_,
    fun _ => ⟨hpost_z, by simpa only [← hwb_toInt] using hpost_vm⟩, hret_eq⟩
  · intro off _ hor
    rcases hor with hlt | ⟨hge2336, hor'⟩
    · dsimp only [wPost, wZ, wAfterHdr]
      have hltW : off < offW := Nat.lt_of_lt_of_le hlt h2304_le_W
      rw [spliceBytes_get?_lt (by rw [hwZ_l]; exact hV_le_w) (Nat.lt_of_lt_of_le hltW hW_le_V),
        spliceBytes_get?_lt (by rw [hwah_len]; exact hW_le_w) hltW,
        spliceBytes_get?_lt h2304_le_w hlt]
    · rcases hor' with hc_f | ⟨hnoW, hnoV⟩
      · exact Bool.noConfusion hc_f
      · dsimp only [wPost, wZ, wAfterHdr]
        rcases le_or_lt_of_not_mem_range hnoV with hgeV | hltV
        · have hgeW : offW + 16384 ≤ off :=
            Nat.le_trans hW16_le_V (Nat.le_trans (Nat.le_add_right offV 24) hgeV)
          rw [spliceBytes_get?_ge (by rw [hvmB_l, hwZ_l]; exact hV24_le_w)
              (by rw [hvmB_l]; exact hgeV),
            spliceBytes_get?_ge (by rw [List.length_replicate, hwah_len]; exact hW16_le_w)
              (by rw [List.length_replicate]; exact hgeW),
            spliceBytes_get?_ge (by rw [KissatDimacs.toBytes_length]; exact h2336_le_w)
              (by rw [KissatDimacs.toBytes_length]; exact hge2336)]
        · rw [spliceBytes_get?_lt (by rw [hwZ_l]; exact hV_le_w) hltV]
          rcases le_or_lt_of_not_mem_range hnoW with hgeW | hltW
          · rw [spliceBytes_get?_ge (by rw [List.length_replicate, hwah_len]; exact hW16_le_w)
                (by rw [List.length_replicate]; exact hgeW),
              spliceBytes_get?_ge (by rw [KissatDimacs.toBytes_length]; exact h2336_le_w)
                (by rw [KissatDimacs.toBytes_length]; exact hge2336)]
          · rw [spliceBytes_get?_lt (by rw [hwah_len]; exact hW_le_w) hltW,
              spliceBytes_get?_ge (by rw [KissatDimacs.toBytes_length]; exact h2336_le_w)
                (by rw [KissatDimacs.toBytes_length]; exact hge2336)]
  · intro off hlo hhi
    dsimp only [wPost, wZ, wAfterHdr]
    have hltW : off < offW := Nat.lt_of_lt_of_le hhi h2336_le_W
    rw [spliceBytes_get?_lt (by rw [hwZ_l]; exact hV_le_w) (Nat.lt_of_lt_of_le hltW hW_le_V),
      spliceBytes_get?_lt (by rw [hwah_len]; exact hW_le_w) hltW,
      spliceBytes_get?_mid h2304_le_w hlo (by rw [KissatDimacs.toBytes_length]; exact hhi)]

theorem vibesat_solve_bytes_step_parseHeader_some {wm : WModule} {topoMod : Module}
    {wf : WFunc} (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (h1m : 1048576 ≤ wInit.length) (hfl0 : fuel ≠ 0#64)
    {mv nc : Nat} {rest : List UInt8}
    (hph : Ref.parseHeader cnfBytes = some (mv, nc, rest)) :
    let carve := vibesatCarveCondBool cnfBytes wInit.length
    let ka := if carve then vibesatWasmMemOff wInit.length else wInit.length
    let vmCtx := if carve then workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length) else 0#64
    let m₁ := (cnfBytes.At inPtr).union (wInit.At workPtr)
    ∃ (d' : KissatDimacs) (wPost : List UInt8),
      mv < dimacsBound ∧ nc < dimacsBound ∧
      d'.mv = BitVec.ofNat 64 mv ∧ d'.nc = BitVec.ofNat 64 nc ∧ d'.val = BitVec.ofNat 64 nc ∧
      wPost.length = wInit.length ∧
      (∀ off, off < wInit.length → off < 2304 ∨
        (2336 ≤ off ∧ (carve = false ∨
          (¬(vibesatWasmMemOff wInit.length ≤ off ∧ off < vibesatWasmMemOff wInit.length + 16384) ∧
           ¬(vibesatVmBaseOff wInit.length ≤ off ∧ off < vibesatVmBaseOff wInit.length + 24)))) →
        wPost[off]? = wInit[off]?) ∧
      (∀ off, 2304 ≤ off → off < 2336 → wPost[off]? = d'.toBytes[off - 2304]?) ∧
      (carve = true →
        (wPost.drop (vibesatWasmMemOff wInit.length)).take 16384 = List.replicate 16384 0 ∧
        (wPost.drop (vibesatVmBaseOff wInit.length)).take 24 =
          Int.toBytes 8 (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length)).toInt ++
          Int.toBytes 8 (vibesatWasmBytes wInit.length) ++
          Int.toBytes 8 (vibesatWasmBytes wInit.length)) ∧
      detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
        m₁ =
      detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
        ((cnfBytes.At inPtr).union (wPost.At workPtr)) := by
  intro carve ka vmCtx m₁
  have hw_lt : wInit.length < 2 ^ 64 := nat_lt_of_add_lt hbuf.work_fit
  have hvm_b := vibesatVmBaseOff_bounds h1m
  have hg := vibesatCarveGeom_of_ge h1m
  have hw3456 : 3456 ≤ wInit.length := Nat.le_trans (by decide : 3456 ≤ 1048576) h1m
  have h2336_le_w : 2304 + 32 ≤ wInit.length := Nat.le_trans (by decide : 2304 + 32 ≤ 1048576) h1m
  have h2304_le_w : 2304 ≤ wInit.length := Nat.le_trans (by decide : 2304 ≤ 2304 + 32) h2336_le_w
  let wPre := wInit.take 2304
  let wD := (wInit.drop 2304).take 32
  let wPost2336 := wInit.drop 2336
  have hpre_l : wPre.length = 2304 := List.length_take_of_le h2304_le_w
  have hwd_l : wD.length = 32 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h2336_le_w)
  have hpo_l : wPost2336.length = wInit.length - 2336 := List.length_drop
  have hw_app : wPre ++ wD ++ wPost2336 = wInit := by
    have h1 := List.take_append_drop 2304 wInit
    have h2 := List.take_append_drop 32 (wInit.drop 2304)
    rw [List.drop_drop] at h2
    dsimp only [wPre, wD, wPost2336]
    rw [List.append_assoc, h2, h1]
  have hdj_cw : (cnfBytes.At inPtr).inter (wInit.At workPtr) = ∅ :=
    bytes_At_inter_empty hbuf.in_fit hbuf.work_fit hdj
  have hm_sep : (bytes inPtr cnfBytes ⋆ bytes workPtr wInit) m₁ :=
    sep_iff.mpr ⟨_, _, rfl, hdj_cw, rfl, rfl⟩
  have hm_split : (bytes inPtr cnfBytes ⋆ bytes workPtr wPre ⋆ bytes (workPtr + 2304#64) wD ⋆
      bytes (workPtr + 2336#64) wPost2336) m₁ := by
    rw [← hw_app] at hm_sep
    rw [bytes_append_sep_bnd (by rw [List.length_append, hpre_l, hwd_l]) (by
          rw [List.length_append, hpre_l, hwd_l, hpo_l, Nat.add_sub_of_le h2336_le_w]
          exact Nat.le_of_lt hw_lt),
      bytes_append_sep_bnd hpre_l (by rw [hpre_l, hwd_l]; decide)] at hm_sep
    simpa only [show BitVec.ofNat 64 2304 = 2304#64 from rfl,
      show BitVec.ofNat 64 (2304 + 32) = 2336#64 from rfl, sep_assoc] using hm_sep
  obtain ⟨d0, hd0_eq⟩ := KissatDimacs.of_region (⟨wD, hwd_l, rfl⟩ : region (workPtr + 2304#64) 32 _)
  have hd0_eq' : Eq (d0.At (workPtr + 2304#64)) = bytes (workPtr + 2304#64) wD := by
    change Eq (d0.toBytes.At (workPtr + 2304#64)) = Eq (wD.At (workPtr + 2304#64)); rw [hd0_eq]
  have hwp_ph : fullEnv "kissat_parse_header" [i64, i64, i64] [.bool]
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ()) m₁
      (fun r m' => r = (true, ()) ∧ ∃ (j : Nat), mv < dimacsBound ∧ nc < dimacsBound ∧
        j ≤ cnfBytes.length ∧
        ((bytes inPtr cnfBytes ⋆
          Eq ({ d0 with mv := BitVec.ofNat 64 mv, nc := BitVec.ofNat 64 nc,
                        cur := inPtr + BitVec.ofNat 64 j,
                        val := BitVec.ofNat 64 nc }.At (workPtr + 2304#64))) ⋆
          (bytes workPtr wPre ⋆ bytes (workPtr + 2336#64) wPost2336)) m')
      (fun _ _ _ _ => False) := by
    refine fullEnv_has_parse_header _ _ _ _
      ⟨d0, cnfBytes, bytes workPtr wPre ⋆ bytes (workPtr + 2336#64) wPost2336,
        rfl, hbuf.in_fit, by rw [hd0_eq', ← sep_4_swap_mid]; exact hm_split, ?_⟩
    rw [hph]
    exact fun j m' hmv hnc hj _ hm' => ⟨rfl, j, hmv, hnc, hj, hm'⟩
  obtain ⟨⟨hph_fst, j, hmv_b, hnc_b, _, hm_ph⟩, f_ph, hrun_ph⟩ :=
    detOutcome_spec full_moduleOk rfl fnMem_parseHeader hwp_ph
  let d' : KissatDimacs :=
    { d0 with mv := BitVec.ofNat 64 mv, nc := BitVec.ofNat 64 nc,
              cur := inPtr + BitVec.ofNat 64 j, val := BitVec.ofNat 64 nc }
  let m_ph := (detOutcome kissatModule Src.Dimacs.fns[5]
    (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ()) m₁).2
  rw [hph_fst] at hrun_ph
  change interpFn kissatModule f_ph Src.Dimacs.fns[5]
    (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ()) m₁ =
    .ok (true, ()) m_ph at hrun_ph
  change ((bytes inPtr cnfBytes ⋆ Eq (d'.At (workPtr + 2304#64))) ⋆
    (bytes workPtr wPre ⋆ bytes (workPtr + 2336#64) wPost2336)) m_ph at hm_ph
  have hph_v := interpFn_kissat40_to_vibesat hnd parseHeader_mem_kissat40 hrun_ph
  let wAfterHdr := spliceBytes wInit 2304 d'.toBytes
  have hwah_len : wAfterHdr.length = wInit.length :=
    spliceBytes_length (by rw [KissatDimacs.toBytes_length]; exact h2336_le_w)
  have hm_ph_eq : m_ph = (cnfBytes.At inPtr).union (wAfterHdr.At workPtr) := by
    have hsp : bytes workPtr wAfterHdr = (bytes workPtr wPre ⋆
        Eq (d'.At (workPtr + 2304#64)) ⋆ bytes (workPtr + 2336#64) wPost2336) := by
      dsimp only [wAfterHdr]
      rw [spliceBytes_sep hbuf.work_fit (by rw [KissatDimacs.toBytes_length]; exact h2336_le_w),
        KissatDimacs.toBytes_length]
      rfl
    have hm_a : (bytes inPtr cnfBytes ⋆ bytes workPtr wAfterHdr) m_ph := by
      rw [hsp, ← sep_4_to_splice]; exact hm_ph
    rcases sep_iff.mp hm_a with ⟨_, _, hu, _, rfl, rfl⟩
    exact hu.symm
  have hdim_b : dimacsBound ≤ 10 ^ 9 := by dsimp only [dimacsBound]; decide
  have hfb_lt : Kissat.Spec.Internal.fullFixedBytes mv < 2 ^ 64 := fullFixedBytes_lt_pow64 hmv_b
  have hmv_lt64 : mv < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hmv_b (Nat.le_trans hdim_b (by decide : 10 ^ 9 ≤ 2 ^ 64))
  have hwp_fb : fullEnv "kissat_fixed_bytes" [i64] [i64] (BitVec.ofNat 64 mv, ()) m_ph
      (fun r m' => r = (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv), ()) ∧ m' = m_ph)
      (fun _ _ _ _ => False) := by
    refine fullEnv_has_fixed_bytes _ _ _ _ ⟨by
      rw [bv64_toNat_ofNat_lt hmv_lt64]
      exact Nat.lt_of_lt_of_le hmv_b (Nat.le_mul_of_pos_left dimacsBound (by decide : 0 < 2)), ?_⟩
    rw [bv64_toNat_ofNat_lt hmv_lt64]; exact ⟨rfl, rfl⟩
  obtain ⟨⟨hr_fb, hm_fb⟩, f_fb, hrun_fb⟩ :=
    detOutcome_spec full_moduleOk rfl fnMem_fixedBytes hwp_fb
  rw [hr_fb, hm_fb] at hrun_fb
  have hfb_v := interpFn_kissat40_to_vibesat hnd fixedBytes_mem_kissat40 hrun_fb
  have hModOk := runEnv_vibesat_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
    hnd hops_g
  have hm_cells : (cell64 (workPtr + 2304#64) d'.mv ⋆
      (cell64 (workPtr + 2304#64 + 8#64) d'.nc ⋆
       (cell64 (workPtr + 2304#64 + 16#64) d'.cur ⋆
        (cell64 (workPtr + 2304#64 + 24#64) d'.val ⋆
         (bytes inPtr cnfBytes ⋆ (bytes workPtr wPre ⋆ bytes (workPtr + 2336#64) wPost2336))))))
      m_ph := by
    have hm_d := hm_ph
    rw [sep_comm (bytes inPtr cnfBytes), sep_assoc, dimacs_At_cells d' (workPtr + 2304#64),
      sep_assoc, sep_assoc, sep_assoc] at hm_d
    exact hm_d
  have hld_mv : loadVal m_ph i64 (workPtr + 2304#64) = some (BitVec.ofNat 64 mv) :=
    loadVal_cell64 hm_cells
  have hld_nc : loadVal m_ph i64 (workPtr + 2304#64 + 8#64) = some (BitVec.ofNat 64 nc) :=
    loadVal_cell64 (by rw [sep_left_comm] at hm_cells; exact hm_cells)
  have hW_le_w : vibesatWasmMemOff wInit.length ≤ wInit.length :=
    Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans hg.2.2 (Nat.le_trans (Nat.le_add_right _ 32) hvm_b.2.2.1))
  have hW_lt64 : vibesatWasmMemOff wInit.length < 2 ^ 64 := Nat.lt_of_le_of_lt hW_le_w hw_lt
  have h2304_le_W : 2304 ≤ vibesatWasmMemOff wInit.length :=
    Nat.le_trans (by decide : 2304 ≤ 68992) hg.2.1
  have hba_sub :
      ((workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) - workPtr) - 2304) =
      BitVec.ofNat 64 (vibesatWasmMemOff wInit.length - 2304) := by
    rw [bv64_add_ofNat_sub_self]
    exact bv64_ofNat_sub h2304_le_W hW_lt64
  have hba_nat : (BitVec.ofNat 64 (vibesatWasmMemOff wInit.length - 2304)).toNat =
      vibesatWasmMemOff wInit.length - 2304 :=
    bv64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ 2304) hW_lt64)
  have hfb_nat : (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv)).toNat =
      Kissat.Spec.Internal.fullFixedBytes mv :=
    bv64_toNat_ofNat_lt hfb_lt
  have hcl_nat : (BitVec.ofNat 64 nc * 40#64 + 136#64).toNat = nc * 40 + 136 := by
    have hnc_le : nc ≤ 10 ^ 9 := Nat.le_of_lt (Nat.lt_of_lt_of_le hnc_b hdim_b)
    have hnc_lt : nc < 2 ^ 64 := Nat.lt_of_le_of_lt hnc_le (by decide : 10 ^ 9 < 2 ^ 64)
    have hnc40_lt : nc * 40 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 40 hnc_le) (by decide : 10 ^ 9 * 40 < 2 ^ 64)
    have hnc136_lt : nc * 40 + 136 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right 40 hnc_le) 136)
        (by decide : 10 ^ 9 * 40 + 136 < 2 ^ 64)
    rw [BitVec.toNat_add, BitVec.toNat_mul, bv64_toNat_ofNat_lt hnc_lt,
      show (40#64 : BitVec 64).toNat = 40 from rfl,
      show (136#64 : BitVec 64).toNat = 136 from rfl,
      Nat.mod_eq_of_lt hnc40_lt, Nat.mod_eq_of_lt hnc136_lt]
  have hsh_c := vibesatCarveShape_of_condBool (cnfBytes := cnfBytes) hw3456
  cases hcarve : carve
  · have hm_inv : WasmMemInv false 0#64 0#64 0#64 0#64
        (fun hm => (solveBytesMem inPtr workPtr cnfBytes wInit.length ⋆ emp) hm) m_ph := by
      simp only [WasmMemInv, Bool.false_eq_true, ↓reduceIte, sep_emp, Solver.solveBytesMem]
      exact sep_iff.mpr ⟨_, _, hm_ph_eq.symm,
        bytes_At_inter_empty hbuf.in_fit (hwah_len ▸ hbuf.work_fit) (hwah_len ▸ hdj),
        rfl, ⟨wAfterHdr, hwah_len, rfl⟩⟩
    obtain ⟨⟨f_w, hrun_w⟩, _⟩ := vibesat_wasm_run_of_inv hv haux hsub hacyc hext hexits hwf hnm hmem
      hty hfEntry hnd hops_g hbuf (hcarve ▸ hsh_c) (carve := false) (fuel := fuel) hm_inv
    have hfail_cond :
        ¬(Kissat.Spec.Internal.fullFixedBytes mv ≤ vibesatWasmMemOff wInit.length - 2304 ∧
          nc * 40 + 136 ≤ (vibesatWasmMemOff wInit.length - 2304) -
            Kissat.Spec.Internal.fullFixedBytes mv) := by
      intro ⟨h1, h2⟩
      have hct : vibesatCarveCondBool cnfBytes wInit.length = true := by
        unfold vibesatCarveCondBool; rw [hph]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h1m, h1, h2⟩
      change carve = true at hct; rw [hcarve] at hct; cases hct
    have hret_eq : detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
        m₁ =
        detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length,
            fuel, 0#64, ()) m_ph :=
      vibesat_solve_bytes_det_step hModOk hops_g hbuf hw3456 hfl0
        (xs0 := (BitVec.ofNat 64 wInit.length, 0#64, ())) hrun_w
        (.inr ⟨h1m, true, m_ph, f_ph, hph_v, fun h => Bool.noConfusion h, fun _ =>
          ⟨mv, nc, f_fb, hld_mv, hld_nc, hfb_v, hba_sub, hba_nat, hfb_nat, hcl_nat,
            .inl ⟨hfail_cond, rfl, rfl⟩⟩⟩)
    refine ⟨d', wAfterHdr, hmv_b, hnc_b, rfl, rfl, rfl, hwah_len, ?_, ?_,
      fun h => Bool.noConfusion h, ?_⟩
    · intro off _ hor
      have hge2336 : 2336 ≤ off ∨ off < 2304 := by
        rcases hor with hlt | ⟨hge, _⟩
        · exact .inr hlt
        · exact .inl hge
      rcases hge2336 with hge | hlt
      · exact spliceBytes_get?_ge (by rw [KissatDimacs.toBytes_length]; exact h2336_le_w)
          (by rw [KissatDimacs.toBytes_length]; exact hge)
      · exact spliceBytes_get?_lt h2304_le_w hlt
    · intro off hlo hhi
      rw [spliceBytes_get?_mid h2304_le_w hlo (by rw [KissatDimacs.toBytes_length]; exact hhi)]
    · simpa [carve, ka, vmCtx, hcarve, hm_ph_eq] using hret_eq
  · have hc_res := vibesat_solve_bytes_step_parseHeader_some_carve hv haux hsub hacyc hext hexits
      hwf hnm hmem hty hfEntry hnd hops_g hbuf hdj h1m hfl0 hph hcarve hmv_b hnc_b rfl rfl rfl
      hm_ph_eq hph_v hfb_v hModOk hld_mv hld_nc hba_sub hba_nat hfb_nat hcl_nat hsh_c
    simpa only [carve, ka, vmCtx, m₁, hcarve, ↓reduceIte] using hc_res

end

end LeanQbe.T.Examples.Vibesat.DetReloc
