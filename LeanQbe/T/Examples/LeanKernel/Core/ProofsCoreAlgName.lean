/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Proofs: `Core/Name.lean` Complete Certification (`ProofsCoreAlgName.lean`)

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` FrameCalc WP soundness proofs for
`Core/Name.lean`:
- `lk_string_cmp` (exact `lkBytesCmp` UTF-8 lexicographic order)
- `lk_nat_cmp` (exact `compare na nb` via `lk_nat_beq` + `lk_nat_ble`)
- `lk_name_eq` (exact structural `LkName` equality with hash fast-fail & pointer-eq fast-path)
- `lk_name_quick_cmp` & `lk_name_quick_lt` (exact `LkName.quickCmp` / `LkName.quickLt`)
- `lk_name_get_root` (exact `LkName.getRoot`)
- `lk_name_is_prefix_of` (exact `LkName.isPrefixOf`)
- `lk_name_lt` (exact `lk_name_cmp` wrapper)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open scoped LeanQbe.T.FC

public section

/-! ## 1. Ordering Encoding & `lk_string_cmp` / `lk_nat_cmp` -/

/-- Convert Lean `Ordering` to `Core/Name.lean` `LK_ORD_*` (`LT=0, EQ=1, GT=2`). -/
@[expose] def lkOrdToU32 : Ordering → BitVec 32
  | .lt => 0#32
  | .eq => 1#32
  | .gt => 2#32

private theorem bv64_add_off0_n (p : BitVec 64) :
    p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]

private theorem bv64_add_off1_n (p : BitVec 64) :
    p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem u8_setWidth32_lt_iff (a b : UInt8) :
    (a.toBitVec.setWidth 32).ult (b.toBitVec.setWidth 32) = true ↔ a < b := by
  unfold BitVec.ult
  have ha := a.toBitVec.isLt; have hb := b.toBitVec.isLt
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toBitVec.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32), decide_eq_true_eq]
  rfl

private theorem cell64_val_eq {p v1 v2 : BitVec 64} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ F1) m) (h2 : (cell64 p v2 ⋆ F2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem cell8_val_eq {p : BitVec 64} {v1 v2 : BitVec 8} {F1 F2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (cell (t := i8) p v1 ⋆ F1) m) (h2 : (cell (t := i8) p v2 ⋆ F2) m) :
    v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) h1).symm.trans (loadVal_cell (by decide) h2))

private theorem lkStringMemAt_eq_of_ptr_eq {p : BitVec 64} {sa sb : List UInt8} {m : Mem 64}
    (hsa : lkStringMemAt p sa m) (hsb : lkStringMemAt p sb m) : sa = sb := by
  rcases hsa with ⟨hla, F1, hm1⟩
  rcases hsb with ⟨hlb, F2, hm2⟩
  have hm1' : (cell64 (p + 8#64) (BitVec.ofNat 64 (sa.length + 1)) ⋆
      (bytes (p + 32#64) sa ⋆ F1)) m := sep_cast hm1 (by ac_rfl)
  have hm2' : (cell64 (p + 8#64) (BitVec.ofNat 64 (sb.length + 1)) ⋆
      (bytes (p + 32#64) sb ⋆ F2)) m := sep_cast hm2 (by ac_rfl)
  have hszEq : BitVec.ofNat 64 (sa.length + 1) = BitVec.ofNat 64 (sb.length + 1) :=
    cell64_val_eq hm1' hm2'
  have hlen : sa.length = sb.length := by
    have ht := congrArg BitVec.toNat hszEq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hla, Nat.mod_eq_of_lt hlb] at ht
    omega
  exact List.ext_getElem hlen fun k hk1 hk2 => by
    obtain ⟨R1, hc1⟩ := bytes_get_cell hk1 (by omega)
      (F := cell64 (p + 8#64) (BitVec.ofNat 64 (sa.length + 1)) ⋆ F1)
      (sep_cast hm1 (by ac_rfl))
    obtain ⟨R2, hc2⟩ := bytes_get_cell hk2 (by omega)
      (F := cell64 (p + 8#64) (BitVec.ofNat 64 (sb.length + 1)) ⋆ F2)
      (sep_cast hm2 (by ac_rfl))
    exact UInt8.eq_of_toBitVec_eq (cell8_val_eq hc1 hc2)

private theorem lkBytesCmp_refl (xs : List UInt8) : lkBytesCmp xs xs = .eq := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold lkBytesCmp
    have h1 : ¬ (x < x) := Nat.lt_irrefl x.toNat
    simp [h1, ih]

private theorem lkBytesCmp_eq_of_prefix_eq :
    ∀ (xs ys : List UInt8) (i : Nat),
      i ≤ xs.length → i ≤ ys.length →
      (∀ k, k < i → ∀ (hk2 : k < xs.length) (hk3 : k < ys.length), xs[k] = ys[k]) →
      lkBytesCmp xs ys = lkBytesCmp (xs.drop i) (ys.drop i)
  | xs, ys, 0, _, _, _ => by simp
  | [], _, i + 1, h1, _, _ => by simp at h1
  | _, [], i + 1, _, h2, _ => by simp at h2
  | x :: xs, y :: ys, i + 1, h1, h2, hpre => by
    have hxy : x = y := hpre 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    subst hxy
    simp only [List.drop_succ_cons]
    change (if x < x then Ordering.lt else if x < x then Ordering.gt else lkBytesCmp xs ys) = _
    have hirr : ¬ (x < x) := Nat.lt_irrefl x.toNat
    simp only [hirr, ↓reduceIte]
    exact lkBytesCmp_eq_of_prefix_eq xs ys i (Nat.le_of_succ_le_succ h1)
      (Nat.le_of_succ_le_succ h2)
      (fun k hk1 hk2 hk3 => hpre (k + 1) (Nat.succ_lt_succ hk1)
        (Nat.succ_lt_succ hk2) (Nat.succ_lt_succ hk3))

private theorem bv64_sub1_pos {n : Nat} (hlt : n + 1 < 2 ^ 64) :
    (0#64 : BitVec 64).ult (BitVec.ofNat 64 (n + 1)) = true ∧
    BitVec.ofNat 64 (n + 1) - (1 : BitVec 64) = BitVec.ofNat 64 n := by
  have h1 : (BitVec.ofNat 64 (n + 1)).toNat = n + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h0 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by unfold BitVec.ult; rw [h1]; simp, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; change 1 ≤ _; omega), h1, h0]
  change n + 1 - 1 = n; omega

@[expose] def lkStringCmpSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    if a = b then Q (1#32, ()) m
    else
      ∃ (bsA bsB : List UInt8),
        lkStringMemAt a bsA m ∧ lkStringMemAt b bsB m ∧
        Q (lkOrdToU32 (lkBytesCmp bsA bsB), ()) m

theorem lk_string_cmp_wp (Γ : Env)
    (hSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec) :
    ∀ xs m Q X, lkStringCmpSpec xs m Q X → Func.wp Γ lk_string_cmp.body xs m Q X := by
  dsimp [lk_string_cmp]; rintro ⟨a, b, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_string_cmp_body; dsimp only [lkStringCmpSpec] at hspec
  by_cases hab : a = b
  · rw [ite_eq_left hab] at hspec; subst hab; sym => fsteps
  · rw [ite_eq_right hab] at hspec
    rcases hspec with ⟨bsA, bsB, ⟨hla, Fa, hma⟩, ⟨hlb, Fb, hmb⟩, hQ⟩
    obtain ⟨hsaPos, hlaSub⟩ := bv64_sub1_pos hla
    obtain ⟨hsbPos, hlbSub⟩ := bv64_sub1_pos hlb
    have hlaTn : (BitVec.ofNat 64 bsA.length).toNat = bsA.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlbTn : (BitVec.ofNat 64 bsB.length).toNat = bsB.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    let n := Nat.min bsA.length bsB.length
    have hn_le_a : n ≤ bsA.length := Nat.min_le_left _ _
    have hn_le_b : n ≤ bsB.length := Nat.min_le_right _ _
    have hnTn : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
        refine ⟨BitVec.ofNat 64 (bsA.length + 1), bytes (a + 32#64) bsA ⋆ Fa,
          sep_cast hma (by ac_rfl), ?_⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
            refine ⟨BitVec.ofNat 64 (bsB.length + 1), bytes (b + 32#64) bsB ⋆ Fb,
              sep_cast hmb (by ac_rfl), ?_⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                  (fun v m1 => v = BitVec.ofNat 64 bsA.length ∧ m = m1) ?_ ?_
                · rintro _J1 la _ ⟨rfl, rfl⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                        (fun v m1 => v = BitVec.ofNat 64 bsB.length ∧ m = m1) ?_ ?_
                      · rintro _J2 lb _ ⟨rfl, rfl⟩
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                              (fun v m1 => v = BitVec.ofNat 64 n ∧ m = m1) ?_ ?_
                            · rintro _J3 nv _ ⟨rfl, rfl⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_while_record (ts := [i64]) (α := BitVec 64)
                                    (fun i => (i, ())) (fun i => n - i.toNat)
                                    (fun i => i.toNat ≤ n ∧
                                      ∀ k (hk1 : k < i.toNat) (hk2 : k < bsA.length)
                                        (hk3 : k < bsB.length), bsA[k] = bsB[k])
                                    (fun _ => Eq m) emp
                                    (fun _L hL => hL 0#64 m
                                      ⟨Nat.zero_le _, fun _ hk _ _ => by simp at hk⟩
                                      (by rw [sep_emp]))
                                    fun _L i m2 ⟨hi_le, hpre⟩ hm2 ih => ?_
                                  rw [sep_emp] at hm2; subst hm2
                                  dsimp only [Blocks.get] at hi_le hpre ⊢
                                  by_cases hilt : i.toNat < n
                                  · have hult : i.ult (BitVec.ofNat 64 n) = true := by
                                      unfold BitVec.ult; rw [hnTn]; simp [hilt]
                                    have hltA : i.toNat < bsA.length := by dsimp [n] at hilt; omega
                                    have hltB : i.toNat < bsB.length := by dsimp [n] at hilt; omega
                                    have hiBv : BitVec.ofNat 64 i.toNat = i :=
                                      BitVec.eq_of_toNat_eq
                                        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt])
                                    obtain ⟨Ra, hca⟩ := bytes_get_cell hltA (by omega)
                                      (F := cell64 (a + 8#64)
                                        (BitVec.ofNat 64 (bsA.length + 1)) ⋆ Fa)
                                      (sep_cast hma (by ac_rfl))
                                    obtain ⟨Rb, hcb⟩ := bytes_get_cell hltB (by omega)
                                      (F := cell64 (b + 8#64)
                                        (BitVec.ofNat 64 (bsB.length + 1)) ⋆ Fb)
                                      (sep_cast hmb (by ac_rfl))
                                    rw [hiBv] at hca hcb
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        apply wp_call_of_spec; apply hAt
                                        dsimp only [vals, Arg.val, lkStringByteAtSpec]
                                        refine ⟨bsA[i.toNat].toBitVec, Ra, hca, ?_⟩
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            apply wp_call_of_spec; apply hAt
                                            dsimp only [vals, Arg.val, lkStringByteAtSpec]
                                            refine ⟨bsB[i.toNat].toBitVec, Rb, hcb, ?_⟩
                                            have hcmp := lkBytesCmp_eq_of_prefix_eq bsA bsB i.toNat
                                              (by omega) (by omega) hpre
                                            rw [List.drop_eq_getElem_cons hltA,
                                              List.drop_eq_getElem_cons hltB] at hcmp
                                            by_cases hlt1 : bsA[i.toNat] < bsB[i.toNat]
                                            · have hult1 := (u8_setWidth32_lt_iff _ _).mpr hlt1
                                              have hres : lkBytesCmp bsA bsB = .lt := by
                                                rw [hcmp]; unfold lkBytesCmp; simp [hlt1]
                                              rw [hres] at hQ; clear ih; sym => fsteps
                                            · have hult1 :
                                                  (bsA[i.toNat].toBitVec.setWidth 32).ult
                                                    (bsB[i.toNat].toBitVec.setWidth 32) = false :=
                                                Bool.eq_false_iff.mpr fun h =>
                                                  hlt1 ((u8_setWidth32_lt_iff _ _).mp h)
                                              by_cases hgt1 : bsB[i.toNat] < bsA[i.toNat]
                                              · have hult2 := (u8_setWidth32_lt_iff _ _).mpr hgt1
                                                have hres : lkBytesCmp bsA bsB = .gt := by
                                                  rw [hcmp]; unfold lkBytesCmp; simp [hlt1, hgt1]
                                                rw [hres] at hQ; clear ih; sym => fsteps
                                              · have hult2 :
                                                    (bsB[i.toNat].toBitVec.setWidth 32).ult
                                                      (bsA[i.toNat].toBitVec.setWidth 32) = false :=
                                                  Bool.eq_false_iff.mpr fun h =>
                                                    hgt1 ((u8_setWidth32_lt_iff _ _).mp h)
                                                have hbeq : bsA[i.toNat] = bsB[i.toNat] := by
                                                  apply UInt8.eq_of_toBitVec_eq
                                                  apply BitVec.eq_of_toNat_eq
                                                  have h1 :
                                                      ¬ (bsA[i.toNat].toNat < bsB[i.toNat].toNat) :=
                                                    hlt1
                                                  have h2 :
                                                      ¬ (bsB[i.toNat].toNat < bsA[i.toNat].toNat) :=
                                                    hgt1
                                                  change bsA[i.toNat].toNat = bsB[i.toNat].toNat
                                                  omega
                                                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                                                  rw [BitVec.toNat_add,
                                                    show (1#64 : BitVec 64).toNat = 1 from rfl,
                                                    Nat.mod_eq_of_lt (by omega)]
                                                have hih : _L (i + 1#64, ()) m :=
                                                  ih (i + 1#64) m (by rw [hi1]; omega)
                                                    ⟨by rw [hi1]; omega, fun k hk1 hk2 hk3 => by
                                                      rw [hi1] at hk1
                                                      by_cases hki : k = i.toNat
                                                      · subst hki; exact hbeq
                                                      · exact hpre k (by omega) hk2 hk3⟩
                                                    (by rw [sep_emp])
                                                clear ih; sym => fsteps
                                  · have hult : i.ult (BitVec.ofNat 64 n) = false := by
                                      unfold BitVec.ult; rw [hnTn]; simp [hilt]
                                    have hin : i.toNat = n := by omega
                                    have hcmp := lkBytesCmp_eq_of_prefix_eq bsA bsB n
                                      (by dsimp [n]; omega) (by dsimp [n]; omega) (hin ▸ hpre)
                                    clear ih
                                    by_cases hltL : bsA.length < bsB.length
                                    · have hultL : (BitVec.ofNat 64 bsA.length).ult
                                          (BitVec.ofNat 64 bsB.length) = true := by
                                        unfold BitVec.ult; rw [hlaTn, hlbTn]; simp [hltL]
                                      have hnA : n = bsA.length := by dsimp [n]; omega
                                      have hres : lkBytesCmp bsA bsB = .lt := by
                                        rw [hcmp, hnA, List.drop_length,
                                          List.drop_eq_getElem_cons hltL]; rfl
                                      rw [hres] at hQ; sym => fsteps
                                    · have hultL : (BitVec.ofNat 64 bsA.length).ult
                                          (BitVec.ofNat 64 bsB.length) = false := by
                                        unfold BitVec.ult; rw [hlaTn, hlbTn]; simp [hltL]
                                      by_cases hgtL : bsB.length < bsA.length
                                      · have hultR : (BitVec.ofNat 64 bsB.length).ult
                                            (BitVec.ofNat 64 bsA.length) = true := by
                                          unfold BitVec.ult; rw [hlaTn, hlbTn]; simp [hgtL]
                                        have hnB : n = bsB.length := by dsimp [n]; omega
                                        have hres : lkBytesCmp bsA bsB = .gt := by
                                          rw [hcmp, hnB, List.drop_length,
                                            List.drop_eq_getElem_cons hgtL]; rfl
                                        rw [hres] at hQ; sym => fsteps
                                      · have hultR : (BitVec.ofNat 64 bsB.length).ult
                                            (BitVec.ofNat 64 bsA.length) = false := by
                                          unfold BitVec.ult; rw [hlaTn, hlbTn]; simp [hgtL]
                                        have hlenEq : bsA.length = bsB.length := by omega
                                        have hnA : n = bsA.length := by dsimp [n]; omega
                                        have hres : lkBytesCmp bsA bsB = .eq := by
                                          rw [hcmp, hnA, List.drop_length, hlenEq, List.drop_length]
                                          rfl
                                        rw [hres] at hQ; sym => fsteps
                            · intro J3 hJ3
                              by_cases hltL : bsA.length < bsB.length
                              · have hultL : (BitVec.ofNat 64 bsA.length).ult
                                    (BitVec.ofNat 64 bsB.length) = true := by
                                  unfold BitVec.ult; rw [hlaTn, hlbTn]; simp [hltL]
                                have hne : n = bsA.length := by dsimp [n]; omega
                                have hJ := hJ3 (BitVec.ofNat 64 bsA.length) m ⟨by rw [hne], rfl⟩
                                sym => fsteps; tactic => exact hJ
                              · have hultL : (BitVec.ofNat 64 bsA.length).ult
                                    (BitVec.ofNat 64 bsB.length) = false := by
                                  unfold BitVec.ult; rw [hlaTn, hlbTn]; simp [hltL]
                                have hne : n = bsB.length := by dsimp [n]; omega
                                have hJ := hJ3 (BitVec.ofNat 64 bsB.length) m ⟨by rw [hne], rfl⟩
                                sym => fsteps; tactic => exact hJ
                      · intro J2 hJ2
                        have hJ := hJ2 (BitVec.ofNat 64 bsB.length) m ⟨rfl, rfl⟩
                        sym => fsteps; tactic => rw [hlbSub]; exact hJ
                · intro J1 hJ1
                  have hJ := hJ1 (BitVec.ofNat 64 bsA.length) m ⟨rfl, rfl⟩
                  sym => fsteps; tactic => rw [hlaSub]; exact hJ

@[expose] def lkNatCmpSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, a, b, ()) m Q _ =>
    if a = b then Q (1#32, ()) m
    else
      ∃ (na nb : Nat) (R : Mem 64 → Prop),
        (LkNatPairMem a b na nb ⋆ R) m ∧ Q (lkOrdToU32 (compare na nb), ()) m

theorem lk_nat_cmp_wp (Γ : Env)
    (hBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec)
    (hBle : Γ.Has "lk_nat_ble" lkNatBleSpec) :
    ∀ xs m Q X, lkNatCmpSpec xs m Q X → Func.wp Γ lk_nat_cmp.body xs m Q X := by
  dsimp [lk_nat_cmp]; rintro ⟨pool, a, b, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_nat_cmp_body; dsimp only [lkNatCmpSpec] at hspec
  by_cases hab : a = b
  · rw [ite_eq_left hab] at hspec; subst hab; sym => fsteps
  · rw [ite_eq_right hab] at hspec
    rcases hspec with ⟨na, nb, R, hm, hQ⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hBeq; dsimp only [vals, Arg.val, lkNatBeqSpec]
        refine ⟨na, nb, R, hm, ?_⟩
        by_cases heq : na = nb
        · subst heq
          rw [ite_eq_left rfl]
          have hcmp : compare na na = .eq := by simp [compare, compareOfLessAndEq]
          rw [hcmp] at hQ; dsimp only [lkOrdToU32] at hQ
          clear hm; sym => fsteps
        · rw [ite_eq_right heq]
          have hm_keep := hm; clear hm
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hBle; dsimp only [vals, Arg.val, lkNatBleSpec]
              refine ⟨na, nb, R, hm_keep, ?_⟩
              by_cases hle : na ≤ nb
              · rw [ite_eq_left hle]
                have hlt : na < nb := by omega
                have hcmp : compare na nb = .lt := by simp [compare, compareOfLessAndEq, hlt]
                rw [hcmp] at hQ; dsimp only [lkOrdToU32] at hQ
                clear hm_keep; sym => fsteps
              · rw [ite_eq_right hle]
                have hcmp : compare na nb = .gt := by
                  simp [compare, compareOfLessAndEq, show ¬ (na < nb) by omega, heq]
                rw [hcmp] at hQ; dsimp only [lkOrdToU32] at hQ
                clear hm_keep; sym => fsteps

/-! ## 2. Direct Memory Model `lkNameMemAt` & `Name` Equality / QuickCmp / Root / Prefix -/

/-- Direct memory view of `LkName` parameterized by a `Nat` predicate `NatAt` (instantiated with
`fun p n => ∃ R, (LkNatMem p n ⋆ R) m`). -/
@[expose] def lkNameMemAt (NatAt : BitVec 64 → Nat → Prop) (m : Mem 64) :
    LkName → BitVec 64 → Prop
  | .anonymous, p => p = 1#64
  | .str pre s, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (pp sp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆
       cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) sp ⋆
       cell64 (p + 24#64) (LkName.str pre s).hash ⋆ R) m ∧
      lkNameMemAt NatAt m pre pp ∧ lkStringMemAt sp s m
  | .num pre k, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (pp np : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆
       cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) np ⋆
       cell64 (p + 24#64) (LkName.num pre k).hash ⋆ R) m ∧
      lkNameMemAt NatAt m pre pp ∧ NatAt np k

/-- Pairwise compatibility and determinism of `NatAt` with `LkNatPairMem` (holds for any valid
`LkHeapZoneInv`). -/
@[expose] def LkNatPairCompat (NatAt : BitVec 64 → Nat → Prop) (m : Mem 64) : Prop :=
  (∀ p1 p2 k1 k2, NatAt p1 k1 → NatAt p2 k2 → ∃ R, (LkNatPairMem p1 p2 k1 k2 ⋆ R) m) ∧
  (∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2)

/-- Determinism of `lkNameMemAt` at any shared pointer (implied by `lkName_realizes_det`). -/
@[expose] def LkNameMemDet (NatAt : BitVec 64 → Nat → Prop) (m : Mem 64) : Prop :=
  ∀ n1 n2 p, lkNameMemAt NatAt m n1 p → lkNameMemAt NatAt m n2 p → n1 = n2

@[expose] def lkNameDepth : LkName → Nat
  | .anonymous => 0
  | .str pre _ => lkNameDepth pre + 1
  | .num pre _ => lkNameDepth pre + 1

private theorem lkNameMemAt_hash {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    {n : LkName} {p : BitVec 64} (h : lkNameMemAt NatAt m n p)
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost} (hQ : Q (n.hash, ()) m) :
    lkNameHashSpec (p, ()) m Q X := by
  dsimp only [lkNameHashSpec]
  cases n with
  | anonymous =>
    subst h; rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]; exact hQ
  | str pre s =>
    rcases h with ⟨hns, hdr, pp, sp, R, _, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    exact ⟨(LkName.str pre s).hash,
      LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) sp ⋆ R,
      by sep_ac hm, hQ⟩
  | num pre k =>
    rcases h with ⟨hns, hdr, pp, np, R, _, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    exact ⟨(LkName.num pre k).hash,
      LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) np ⋆ R,
      by sep_ac hm, hQ⟩

private theorem lkNameMemAt_tag {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    {n : LkName} {p : BitVec 64} (h : lkNameMemAt NatAt m n p)
    {Q : Tup Val [i32] → Mem 64 → Prop} {X : XPost}
    (hQ : Q (match n with | .anonymous => 0#32 | .str _ _ => 1#32 | .num _ _ => 2#32, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  dsimp only [lkObjTagSpec]
  cases n with
  | anonymous =>
    subst h; rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]; exact hQ
  | str pre s =>
    rcases h with ⟨hns, hdr, pp, sp, R, ht, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) sp ⋆
      cell64 (p + 24#64) (LkName.str pre s).hash ⋆ R, by sep_ac hm, ?_⟩
    rw [ht]; exact hQ
  | num pre k =>
    rcases h with ⟨hns, hdr, pp, np, R, ht, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) np ⋆
      cell64 (p + 24#64) (LkName.num pre k).hash ⋆ R, by sep_ac hm, ?_⟩
    rw [ht]; exact hQ

@[expose] def lkNameEqSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (na nb : LkName),
      LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
      lkNameMemAt NatAt m na a ∧ lkNameMemAt NatAt m nb b ∧
      Q (if na == nb then 1#32 else 0#32, ()) m

theorem lk_name_eq_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec) :
    ∀ xs m Q X, lkNameEqSpec xs m Q X → Func.wp Γ lk_name_eq.body xs m Q X := by
  dsimp [lk_name_eq]
  rintro ⟨pool, a0, b0, ⟨⟩⟩ m Q X ⟨NatAt, na0, nb0, hCompat, hDet, ha0, hb0, hQ0⟩
  unfold Func.wp lk_name_eq_body
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkName × LkName)
    (fun st => (st.1, st.2.1, ())) (fun st => lkNameDepth st.2.2.1 + lkNameDepth st.2.2.2)
    (fun st => lkNameMemAt NatAt m st.2.2.1 st.1 ∧ lkNameMemAt NatAt m st.2.2.2 st.2.1 ∧
      (st.2.2.1 == st.2.2.2) = (na0 == nb0))
    (fun _ => Eq m) emp
    (fun _L hL => hL (a0, b0, na0, nb0) m ⟨ha0, hb0, rfl⟩ (by rw [sep_emp]))
    fun _L st m1 ⟨ha, hb, heq_inv⟩ hm1 ih => ?_
  rcases st with ⟨a, b, na, nb⟩
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at ha hb heq_inv ⊢
  by_cases hab : a = b
  · have hneq : na = nb := hDet na nb a ha (hab ▸ hb)
    subst hneq; simp only [beq_self_eq_true] at heq_inv
    rw [← heq_inv] at hQ0; clear ih; subst hab; sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
        refine lkNameMemAt_hash ha ?_
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
        refine lkNameMemAt_hash hb ?_
        by_cases hh : na.hash = nb.hash
        · rw [hh]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
              refine lkNameMemAt_tag ha ?_
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
              refine lkNameMemAt_tag hb ?_
              cases na with
              | anonymous =>
                cases nb with
                | anonymous =>
                  simp only [beq_self_eq_true] at heq_inv
                  rw [← heq_inv] at hQ0; clear ih; sym => fsteps
                | str pb sb =>
                  have hf : (LkName.anonymous == LkName.str pb sb) = false :=
                    beq_false_of_ne (by intro h; cases h)
                  rw [hf] at heq_inv; rw [← heq_inv] at hQ0; clear ih; sym => fsteps
                | num pb kb =>
                  have hf : (LkName.anonymous == LkName.num pb kb) = false :=
                    beq_false_of_ne (by intro h; cases h)
                  rw [hf] at heq_inv; rw [← heq_inv] at hQ0; clear ih; sym => fsteps
              | str pa sa =>
                cases nb with
                | anonymous =>
                  have hf : (LkName.str pa sa == LkName.anonymous) = false :=
                    beq_false_of_ne (by intro h; cases h)
                  rw [hf] at heq_inv; rw [← heq_inv] at hQ0; clear ih; sym => fsteps
                | num pb kb =>
                  have hf : (LkName.str pa sa == LkName.num pb kb) = false :=
                    beq_false_of_ne (by intro h; cases h)
                  rw [hf] at heq_inv; rw [← heq_inv] at hQ0; clear ih; sym => fsteps
                | str pb sb =>
                  rcases ha with ⟨_, hdrA, ppa, spa, Ra, _, hma, hpa, hsa⟩
                  rcases hb with ⟨_, hdrB, ppb, spb, Rb, _, hmb, hpb, hsb⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state0 (α := Unit) (fun _ m2 => m = m2 ∧ sa = sb) ?_ ?_
                      · rintro _J _ _ ⟨rfl, rfl⟩
                        have hinv' : (pa == pb) = (na0 == nb0) := by
                          have h1 : (LkName.str pa sa == LkName.str pb sa) = (pa == pb) := by
                            by_cases hp : pa = pb
                            · subst hp; simp
                            · rw [beq_false_of_ne hp,
                                beq_false_of_ne (fun h => hp (by injection h))]
                          rwa [← h1]
                        apply wp_call_of_spec; apply hGet
                        dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨ppa, LeanObjHdr.bytesRep.atPtr a hdrA ⋆
                          cell64 (a + 16#64) spa ⋆
                          cell64 (a + 24#64) (LkName.str pa sa).hash ⋆ Ra,
                          by rw [bv64_add_off0_n]; sep_ac hma, ?_⟩
                        apply wp_call_of_spec; apply hGet
                        dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨ppb, LeanObjHdr.bytesRep.atPtr b hdrB ⋆
                          cell64 (b + 16#64) spb ⋆
                          cell64 (b + 24#64) (LkName.str pb sa).hash ⋆ Rb,
                          by rw [bv64_add_off0_n]; sep_ac hmb, ?_⟩
                        exact ih (ppa, ppb, pa, pb) m (by dsimp only; simp [lkNameDepth]; omega)
                          ⟨hpa, hpb, hinv'⟩ (by rw [sep_emp])
                      · intro J hJ
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hGet
                            dsimp only [vals, Arg.val, lkCtorGetSpec]
                            refine ⟨spa, LeanObjHdr.bytesRep.atPtr a hdrA ⋆
                              cell64 (a + 8#64) ppa ⋆
                              cell64 (a + 24#64) (LkName.str pa sa).hash ⋆ Ra,
                              by rw [bv64_add_off1_n]; sep_ac hma, ?_⟩
                            apply wp_call_of_spec; apply hGet
                            dsimp only [vals, Arg.val, lkCtorGetSpec]
                            refine ⟨spb, LeanObjHdr.bytesRep.atPtr b hdrB ⋆
                              cell64 (b + 8#64) ppb ⋆
                              cell64 (b + 24#64) (LkName.str pb sb).hash ⋆ Rb,
                              by rw [bv64_add_off1_n]; sep_ac hmb, ?_⟩
                            apply wp_call_of_spec; apply hStrEq
                            dsimp only [vals, Arg.val, lkStringEqSpec]
                            by_cases hsptr : spa = spb
                            · rw [ite_eq_left hsptr]
                              have hseq : sa = sb :=
                                lkStringMemAt_eq_of_ptr_eq hsa (hsptr ▸ hsb)
                              have hJ' : J () m := hJ () m ⟨rfl, hseq⟩
                              clear ih; sym => fsteps; tactic => exact hJ'
                            · rw [ite_eq_right hsptr]
                              refine ⟨sa, sb, hsa, hsb, ?_⟩
                              by_cases hseq : sa = sb
                              · subst hseq; simp only [beq_self_eq_true, ↓reduceIte]
                                have hJ' : J () m := hJ () m ⟨rfl, rfl⟩
                                clear ih; sym => fsteps; tactic => exact hJ'
                              · rw [show (sa == sb) = false from beq_false_of_ne hseq,
                                  ite_eq_right (by decide)]
                                have hne : (LkName.str pa sa == LkName.str pb sb) = false :=
                                  beq_false_of_ne fun h => hseq (by injection h)
                                rw [hne] at heq_inv; rw [← heq_inv] at hQ0; clear ih; sym => fsteps
              | num pa ka =>
                cases nb with
                | anonymous =>
                  have hf : (LkName.num pa ka == LkName.anonymous) = false :=
                    beq_false_of_ne (by intro h; cases h)
                  rw [hf] at heq_inv; rw [← heq_inv] at hQ0; clear ih; sym => fsteps
                | str pb sb =>
                  have hf : (LkName.num pa ka == LkName.str pb sb) = false :=
                    beq_false_of_ne (by intro h; cases h)
                  rw [hf] at heq_inv; rw [← heq_inv] at hQ0; clear ih; sym => fsteps
                | num pb kb =>
                  rcases ha with ⟨_, hdrA, ppa, npa, Ra, _, hma, hpa, hna⟩
                  rcases hb with ⟨_, hdrB, ppb, npb, Rb, _, hmb, hpb, hnb⟩
                  obtain ⟨Rnat, hnatm⟩ := hCompat.1 npa npb ka kb hna hnb
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state0 (α := Unit) (fun _ m2 => m = m2 ∧ ka = kb) ?_ ?_
                      · rintro _J _ _ ⟨rfl, rfl⟩
                        have hinv' : (pa == pb) = (na0 == nb0) := by
                          have h1 : (LkName.num pa ka == LkName.num pb ka) = (pa == pb) := by
                            by_cases hp : pa = pb
                            · subst hp; simp
                            · rw [beq_false_of_ne hp,
                                beq_false_of_ne (fun h => hp (by injection h))]
                          rwa [← h1]
                        apply wp_call_of_spec; apply hGet
                        dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨ppa, LeanObjHdr.bytesRep.atPtr a hdrA ⋆
                          cell64 (a + 16#64) npa ⋆
                          cell64 (a + 24#64) (LkName.num pa ka).hash ⋆ Ra,
                          by rw [bv64_add_off0_n]; sep_ac hma, ?_⟩
                        apply wp_call_of_spec; apply hGet
                        dsimp only [vals, Arg.val, lkCtorGetSpec]
                        refine ⟨ppb, LeanObjHdr.bytesRep.atPtr b hdrB ⋆
                          cell64 (b + 16#64) npb ⋆
                          cell64 (b + 24#64) (LkName.num pb ka).hash ⋆ Rb,
                          by rw [bv64_add_off0_n]; sep_ac hmb, ?_⟩
                        exact ih (ppa, ppb, pa, pb) m (by dsimp only; simp [lkNameDepth]; omega)
                          ⟨hpa, hpb, hinv'⟩ (by rw [sep_emp])
                      · intro J hJ
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hGet
                            dsimp only [vals, Arg.val, lkCtorGetSpec]
                            refine ⟨npa, LeanObjHdr.bytesRep.atPtr a hdrA ⋆
                              cell64 (a + 8#64) ppa ⋆
                              cell64 (a + 24#64) (LkName.num pa ka).hash ⋆ Ra,
                              by rw [bv64_add_off1_n]; sep_ac hma, ?_⟩
                            apply wp_call_of_spec; apply hGet
                            dsimp only [vals, Arg.val, lkCtorGetSpec]
                            refine ⟨npb, LeanObjHdr.bytesRep.atPtr b hdrB ⋆
                              cell64 (b + 8#64) ppb ⋆
                              cell64 (b + 24#64) (LkName.num pb kb).hash ⋆ Rb,
                              by rw [bv64_add_off1_n]; sep_ac hmb, ?_⟩
                            apply wp_call_of_spec; apply hNatBeq
                            dsimp only [vals, Arg.val, lkNatBeqSpec]
                            refine ⟨ka, kb, Rnat, hnatm, ?_⟩
                            by_cases hkeq : ka = kb
                            · subst hkeq; rw [ite_eq_left rfl]
                              have hJ' : J () m := hJ () m ⟨rfl, rfl⟩
                              clear ih; sym => fsteps; tactic => exact hJ'
                            · rw [ite_eq_right hkeq]
                              have hne : (LkName.num pa ka == LkName.num pb kb) = false :=
                                beq_false_of_ne fun h => hkeq (by injection h)
                              rw [hne] at heq_inv; rw [← heq_inv] at hQ0; clear ih; sym => fsteps
        · have hne : (na == nb) = false := beq_false_of_ne fun h => hh (congrArg LkName.hash h)
          rw [hne] at heq_inv; rw [← heq_inv] at hQ0; clear ih; sym => fsteps

@[expose] def lkNameGetRootSpec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (nm : LkName),
      lkNameMemAt NatAt m nm n ∧
      ∀ p, lkNameMemAt NatAt m nm.getRoot p → Q (p, ()) m

theorem lk_name_get_root_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkNameGetRootSpec xs m Q X → Func.wp Γ lk_name_get_root.body xs m Q X := by
  dsimp [lk_name_get_root]; rintro ⟨n0, ⟨⟩⟩ m Q X ⟨NatAt, nm0, hm0, hQ⟩
  unfold Func.wp lk_name_get_root_body
  by_cases hanon : nm0 = .anonymous
  · subst hanon; subst hm0
    have h1 : ((1 : BitVec 64) &&& 1) ≠ 0 := by decide
    have hQ' : Q (1#64, ()) m := hQ 1#64 rfl
    sym => fsteps; tactic => exact hQ'
  · have hns0 : isTaggedScalar n0 = false := by
      cases nm0 with
      | anonymous => exact absurd rfl hanon
      | str _ _ => exact hm0.1
      | num _ _ => exact hm0.1
    have hand0 := (isTaggedScalar_false_iff_and1_eq n0).mp hns0
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkName)
          (fun st => (st.1, ())) (fun st => lkNameDepth st.2)
          (fun st => st.2 ≠ .anonymous ∧ lkNameMemAt NatAt m st.2 st.1 ∧
            st.2.getRoot = nm0.getRoot)
          (fun _ => Eq m) emp
          (fun _L hL => hL (n0, nm0) m ⟨hanon, hm0, rfl⟩ (by rw [sep_emp]))
          fun _L st m1 ⟨hne, hmem, hroot⟩ hm1 ih => ?_
        rcases st with ⟨cur, nm⟩
        rw [sep_emp] at hm1; subst hm1
        dsimp only [Blocks.get] at hne hmem hroot ⊢
        cases nm with
        | anonymous => exact absurd rfl hne
        | str pre s =>
          rcases hmem with ⟨hns, hdr, pp, sp, R, ht, hmc, hpre, hs⟩
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          refine ⟨pp, LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 16#64) sp ⋆
            cell64 (cur + 24#64) (LkName.str pre s).hash ⋆ R,
            by rw [bv64_add_off0_n]; sep_ac hmc, ?_⟩
          cases pre with
          | anonymous =>
            subst hpre
            have h1 : ((1 : BitVec 64) &&& 1) ≠ 0 := by decide
            have hQ' : Q (cur, ()) m := hQ cur (by
              rw [← hroot]; exact ⟨hns, hdr, 1#64, sp, R, ht, hmc, rfl, hs⟩)
            clear ih hmc; sym => fsteps; tactic => exact hQ'
          | str p2 s2 =>
            have handp := (isTaggedScalar_false_iff_and1_eq pp).mp hpre.1
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨pp, LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 16#64) sp ⋆
                  cell64 (cur + 24#64) (LkName.str (.str p2 s2) s).hash ⋆ R,
                  by rw [bv64_add_off0_n]; sep_ac hmc, ?_⟩
                exact ih (pp, .str p2 s2) m (by dsimp only; simp [lkNameDepth])
                  ⟨(fun h => by cases h), hpre, hroot⟩ (by rw [sep_emp])
          | num p2 k2 =>
            have handp := (isTaggedScalar_false_iff_and1_eq pp).mp hpre.1
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨pp, LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 16#64) sp ⋆
                  cell64 (cur + 24#64) (LkName.str (.num p2 k2) s).hash ⋆ R,
                  by rw [bv64_add_off0_n]; sep_ac hmc, ?_⟩
                exact ih (pp, .num p2 k2) m (by dsimp only; simp [lkNameDepth])
                  ⟨(fun h => by cases h), hpre, hroot⟩ (by rw [sep_emp])
        | num pre k =>
          rcases hmem with ⟨hns, hdr, pp, np, R, ht, hmc, hpre, hn⟩
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          refine ⟨pp, LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 16#64) np ⋆
            cell64 (cur + 24#64) (LkName.num pre k).hash ⋆ R,
            by rw [bv64_add_off0_n]; sep_ac hmc, ?_⟩
          cases pre with
          | anonymous =>
            subst hpre
            have h1 : ((1 : BitVec 64) &&& 1) ≠ 0 := by decide
            have hQ' : Q (cur, ()) m := hQ cur (by
              rw [← hroot]; exact ⟨hns, hdr, 1#64, np, R, ht, hmc, rfl, hn⟩)
            clear ih hmc; sym => fsteps; tactic => exact hQ'
          | str p2 s2 =>
            have handp := (isTaggedScalar_false_iff_and1_eq pp).mp hpre.1
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨pp, LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 16#64) np ⋆
                  cell64 (cur + 24#64) (LkName.num (.str p2 s2) k).hash ⋆ R,
                  by rw [bv64_add_off0_n]; sep_ac hmc, ?_⟩
                exact ih (pp, .str p2 s2) m (by dsimp only; simp [lkNameDepth])
                  ⟨(fun h => by cases h), hpre, hroot⟩ (by rw [sep_emp])
          | num p2 k2 =>
            have handp := (isTaggedScalar_false_iff_and1_eq pp).mp hpre.1
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨pp, LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 16#64) np ⋆
                  cell64 (cur + 24#64) (LkName.num (.num p2 k2) k).hash ⋆ R,
                  by rw [bv64_add_off0_n]; sep_ac hmc, ?_⟩
                exact ih (pp, .num p2 k2) m (by dsimp only; simp [lkNameDepth])
                  ⟨(fun h => by cases h), hpre, hroot⟩ (by rw [sep_emp])

@[expose] def lkNameIsPrefixOfSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, p, n, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (np nn : LkName),
      LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
      lkNameMemAt NatAt m np p ∧ lkNameMemAt NatAt m nn n ∧
      Q (if np.isPrefixOf nn then 1#32 else 0#32, ()) m

theorem lk_name_is_prefix_of_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkNameIsPrefixOfSpec xs m Q X →
      Func.wp Γ lk_name_is_prefix_of.body xs m Q X := by
  dsimp [lk_name_is_prefix_of]
  rintro ⟨pool, p, n0, ⟨⟩⟩ m Q X ⟨NatAt, np, nn0, hCompat, hDet, hp, hn0, hQ⟩
  unfold Func.wp lk_name_is_prefix_of_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkName)
    (fun st => (st.1, ())) (fun st => lkNameDepth st.2)
    (fun st => lkNameMemAt NatAt m st.2 st.1 ∧ np.isPrefixOf st.2 = np.isPrefixOf nn0)
    (fun _ => Eq m) emp
    (fun _L hL => hL (n0, nn0) m ⟨hn0, rfl⟩ (by rw [sep_emp]))
    fun _L st m1 ⟨hcur, hinv⟩ hm1 ih => ?_
  rcases st with ⟨cur, nn⟩
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hcur hinv ⊢
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqSpec]
      refine ⟨NatAt, np, nn, hCompat, hDet, hp, hcur, ?_⟩
      by_cases heq : np = nn
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        have hpreT : np.isPrefixOf np = true := by
          cases np <;> simp [LkName.isPrefixOf]
        rw [hpreT] at hinv; rw [← hinv] at hQ; clear ih; sym => fsteps
      · rw [show (np == nn) = false from beq_false_of_ne heq, ite_eq_right (by decide)]
        cases nn with
        | anonymous =>
          subst hcur
          have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
          have hpreF : np.isPrefixOf .anonymous = false := by
            simp [LkName.isPrefixOf, beq_false_of_ne heq]
          rw [hpreF] at hinv; rw [← hinv] at hQ; clear ih; sym => fsteps
        | str pre s =>
          rcases hcur with ⟨hns, hdr, pp, sp, R, _, hmc, hpre, _⟩
          have hand0 := (isTaggedScalar_false_iff_and1_eq cur).mp hns
          have hinv' : np.isPrefixOf pre = np.isPrefixOf nn0 := by
            simpa [LkName.isPrefixOf, beq_false_of_ne heq] using hinv
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨pp, LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 16#64) sp ⋆
                cell64 (cur + 24#64) (LkName.str pre s).hash ⋆ R,
                by rw [bv64_add_off0_n]; sep_ac hmc, ?_⟩
              exact ih (pp, pre) m (by dsimp only; simp [lkNameDepth]) ⟨hpre, hinv'⟩
                (by rw [sep_emp])
        | num pre k =>
          rcases hcur with ⟨hns, hdr, pp, np', R, _, hmc, hpre, _⟩
          have hand0 := (isTaggedScalar_false_iff_and1_eq cur).mp hns
          have hinv' : np.isPrefixOf pre = np.isPrefixOf nn0 := by
            simpa [LkName.isPrefixOf, beq_false_of_ne heq] using hinv
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨pp, LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 16#64) np' ⋆
                cell64 (cur + 24#64) (LkName.num pre k).hash ⋆ R,
                by rw [bv64_add_off0_n]; sep_ac hmc, ?_⟩
              exact ih (pp, pre) m (by dsimp only; simp [lkNameDepth]) ⟨hpre, hinv'⟩
                (by rw [sep_emp])

@[expose] def lkNameQuickCmpSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (na nb : LkName),
      LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
      lkNameMemAt NatAt m na a ∧ lkNameMemAt NatAt m nb b ∧
      Q (lkOrdToU32 (na.quickCmp nb), ()) m

private theorem lkName_quickCmp_refl (n : LkName) : n.quickCmp n = .eq := by
  have haux : ∀ x : LkName, x.quickCmpAux x = .eq := by
    intro x; induction x with
    | anonymous => rfl
    | str p s ih => simp [LkName.quickCmpAux, lkBytesCmp_refl, ih]
    | num p k ih => simp [LkName.quickCmpAux, compare, compareOfLessAndEq, ih]
  simp [LkName.quickCmp, compare, compareOfLessAndEq, haux]

theorem lk_name_quick_cmp_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hStrCmp : Γ.Has "lk_string_cmp" lkStringCmpSpec)
    (hNatCmp : Γ.Has "lk_nat_cmp" lkNatCmpSpec) :
    ∀ xs m Q X, lkNameQuickCmpSpec xs m Q X →
      Func.wp Γ lk_name_quick_cmp.body xs m Q X := by
  dsimp [lk_name_quick_cmp]
  rintro ⟨pool, a0, b0, ⟨⟩⟩ m Q X ⟨NatAt, na0, nb0, hCompat, hDet, ha0, hb0, hQ0⟩
  unfold Func.wp lk_name_quick_cmp_body
  by_cases hab0 : a0 = b0
  · have hneq : na0 = nb0 := hDet na0 nb0 a0 ha0 (hab0 ▸ hb0)
    subst hneq; rw [lkName_quickCmp_refl] at hQ0; dsimp only [lkOrdToU32] at hQ0
    subst hab0; sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
        refine lkNameMemAt_hash ha0 ?_
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
        refine lkNameMemAt_hash hb0 ?_
        by_cases hlt : na0.hash.toNat < nb0.hash.toNat
        · have hult : na0.hash.ult nb0.hash = true := by unfold BitVec.ult; simp [hlt]
          have hq : na0.quickCmp nb0 = .lt := by
            simp [LkName.quickCmp, compare, compareOfLessAndEq, hlt]
          rw [hq] at hQ0; dsimp only [lkOrdToU32] at hQ0; sym => fsteps
        · have hult : na0.hash.ult nb0.hash = false := by unfold BitVec.ult; simp [hlt]
          by_cases hgt : nb0.hash.toNat < na0.hash.toNat
          · have hult2 : nb0.hash.ult na0.hash = true := by unfold BitVec.ult; simp [hgt]
            have hne : na0.hash.toNat ≠ nb0.hash.toNat := by omega
            have hq : na0.quickCmp nb0 = .gt := by
              simp [LkName.quickCmp, compare, compareOfLessAndEq, hlt, hne]
            rw [hq] at hQ0; dsimp only [lkOrdToU32] at hQ0; sym => fsteps
          · have hult2 : nb0.hash.ult na0.hash = false := by unfold BitVec.ult; simp [hgt]
            have hheq : na0.hash.toNat = nb0.hash.toNat := by omega
            have hq0 : na0.quickCmp nb0 = na0.quickCmpAux nb0 := by
              simp [LkName.quickCmp, compare, compareOfLessAndEq, hheq]
            rw [hq0] at hQ0
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_while_record (ts := [i64, i64])
                  (α := BitVec 64 × BitVec 64 × LkName × LkName)
                  (fun st => (st.1, st.2.1, ()))
                  (fun st => lkNameDepth st.2.2.1 + lkNameDepth st.2.2.2)
                  (fun st => lkNameMemAt NatAt m st.2.2.1 st.1 ∧
                    lkNameMemAt NatAt m st.2.2.2 st.2.1 ∧
                    st.2.2.1.quickCmpAux st.2.2.2 = na0.quickCmpAux nb0)
                  (fun _ => Eq m) emp
                  (fun _L hL => hL (a0, b0, na0, nb0) m ⟨ha0, hb0, rfl⟩ (by rw [sep_emp]))
                  fun _L st m1 ⟨ha, hb, hinv⟩ hm1 ih => ?_
                rcases st with ⟨a, b, na, nb⟩
                rw [sep_emp] at hm1; subst hm1
                dsimp only [Blocks.get] at ha hb hinv ⊢
                by_cases hab : a = b
                · have hneq : na = nb := hDet na nb a ha (hab ▸ hb)
                  subst hneq
                  have haux : ∀ x : LkName, x.quickCmpAux x = .eq := by
                    intro x; induction x with
                    | anonymous => rfl
                    | str p s ihs => simp [LkName.quickCmpAux, lkBytesCmp_refl, ihs]
                    | num p k ihk => simp [LkName.quickCmpAux, compare, compareOfLessAndEq, ihk]
                  rw [haux na] at hinv; rw [← hinv] at hQ0; dsimp only [lkOrdToU32] at hQ0
                  clear ih; subst hab; sym => fsteps
                · cases na with
                  | anonymous =>
                    subst ha
                    cases nb with
                    | anonymous =>
                      subst hb; exact absurd rfl hab
                    | str pb sb =>
                      have handb := (isTaggedScalar_false_iff_and1_eq b).mp hb.1
                      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
                      have hlt' : LkName.anonymous.quickCmpAux (LkName.str pb sb) = .lt := rfl
                      rw [hlt'] at hinv; rw [← hinv] at hQ0; dsimp only [lkOrdToU32] at hQ0
                      clear ih; sym => fsteps
                    | num pb kb =>
                      have handb := (isTaggedScalar_false_iff_and1_eq b).mp hb.1
                      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
                      have hlt' : LkName.anonymous.quickCmpAux (LkName.num pb kb) = .lt := rfl
                      rw [hlt'] at hinv; rw [← hinv] at hQ0; dsimp only [lkOrdToU32] at hQ0
                      clear ih; sym => fsteps
                  | str pa sa =>
                    have handa := (isTaggedScalar_false_iff_and1_eq a).mp ha.1
                    cases nb with
                    | anonymous =>
                      subst hb
                      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
                      have hgt' : (LkName.str pa sa).quickCmpAux .anonymous = .gt := rfl
                      rw [hgt'] at hinv; rw [← hinv] at hQ0; dsimp only [lkOrdToU32] at hQ0
                      clear ih; sym => fsteps
                    | num pb kb =>
                      have handb := (isTaggedScalar_false_iff_and1_eq b).mp hb.1
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                          refine lkNameMemAt_tag ha ?_
                          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                          refine lkNameMemAt_tag hb ?_
                          have hgt' : (LkName.str pa sa).quickCmpAux (.num pb kb) = .gt := rfl
                          rw [hgt'] at hinv; rw [← hinv] at hQ0; dsimp only [lkOrdToU32] at hQ0
                          clear ih; sym => fsteps
                    | str pb sb =>
                      have handb := (isTaggedScalar_false_iff_and1_eq b).mp hb.1
                      have ha_str : lkNameMemAt NatAt m (.str pa sa) a := ha
                      have hb_str : lkNameMemAt NatAt m (.str pb sb) b := hb
                      rcases ha with ⟨hnsa, hdrA, ppa, spa, Ra, hta, hma, hpa, hsa⟩
                      rcases hb with ⟨hnsb, hdrB, ppb, spb, Rb, htb, hmb, hpb, hsb⟩
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                          refine lkNameMemAt_tag ha_str ?_
                          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                          refine lkNameMemAt_tag hb_str ?_
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                                (fun v m2 => m = m2 ∧ v = lkOrdToU32 (lkBytesCmp sa sb)) ?_ ?_
                              · rintro _J ord _ ⟨rfl, rfl⟩
                                cases hord : lkBytesCmp sa sb with
                                | eq =>
                                  have hinv' : pa.quickCmpAux pb = na0.quickCmpAux nb0 := by
                                    simpa [LkName.quickCmpAux, hord] using hinv
                                  dsimp only [lkOrdToU32]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hGet
                                      dsimp only [vals, Arg.val, lkCtorGetSpec]
                                      refine ⟨ppa, LeanObjHdr.bytesRep.atPtr a hdrA ⋆
                                        cell64 (a + 16#64) spa ⋆
                                        cell64 (a + 24#64) (LkName.str pa sa).hash ⋆ Ra,
                                        by rw [bv64_add_off0_n]; sep_ac hma, ?_⟩
                                      apply wp_call_of_spec; apply hGet
                                      dsimp only [vals, Arg.val, lkCtorGetSpec]
                                      refine ⟨ppb, LeanObjHdr.bytesRep.atPtr b hdrB ⋆
                                        cell64 (b + 16#64) spb ⋆
                                        cell64 (b + 24#64) (LkName.str pb sb).hash ⋆ Rb,
                                        by rw [bv64_add_off0_n]; sep_ac hmb, ?_⟩
                                      exact ih (ppa, ppb, pa, pb) m
                                        (by dsimp only; simp [lkNameDepth]; omega)
                                        ⟨hpa, hpb, hinv'⟩ (by rw [sep_emp])
                                | lt =>
                                  have hq : (LkName.str pa sa).quickCmpAux (.str pb sb) = .lt := by
                                    simp [LkName.quickCmpAux, hord]
                                  rw [hq] at hinv; rw [← hinv] at hQ0
                                  dsimp only [lkOrdToU32] at hQ0 ⊢; clear ih; sym => fsteps
                                | gt =>
                                  have hq : (LkName.str pa sa).quickCmpAux (.str pb sb) = .gt := by
                                    simp [LkName.quickCmpAux, hord]
                                  rw [hq] at hinv; rw [← hinv] at hQ0
                                  dsimp only [lkOrdToU32] at hQ0 ⊢; clear ih; sym => fsteps
                              · intro J hJ
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_of_spec; apply hGet
                                    dsimp only [vals, Arg.val, lkCtorGetSpec]
                                    refine ⟨spa, LeanObjHdr.bytesRep.atPtr a hdrA ⋆
                                      cell64 (a + 8#64) ppa ⋆
                                      cell64 (a + 24#64) (LkName.str pa sa).hash ⋆ Ra,
                                      by rw [bv64_add_off1_n]; sep_ac hma, ?_⟩
                                    apply wp_call_of_spec; apply hGet
                                    dsimp only [vals, Arg.val, lkCtorGetSpec]
                                    refine ⟨spb, LeanObjHdr.bytesRep.atPtr b hdrB ⋆
                                      cell64 (b + 8#64) ppb ⋆
                                      cell64 (b + 24#64) (LkName.str pb sb).hash ⋆ Rb,
                                      by rw [bv64_add_off1_n]; sep_ac hmb, ?_⟩
                                    apply wp_call_of_spec; apply hStrCmp
                                    dsimp only [vals, Arg.val, lkStringCmpSpec]
                                    by_cases hsptr : spa = spb
                                    · rw [ite_eq_left hsptr]
                                      have hseq : sa = sb :=
                                        lkStringMemAt_eq_of_ptr_eq hsa (hsptr ▸ hsb)
                                      subst hseq
                                      exact hJ 1#32 m ⟨rfl, by rw [lkBytesCmp_refl]; rfl⟩
                                    · rw [ite_eq_right hsptr]
                                      refine ⟨sa, sb, hsa, hsb, hJ _ m ⟨rfl, rfl⟩⟩
                  | num pa ka =>
                    have handa := (isTaggedScalar_false_iff_and1_eq a).mp ha.1
                    cases nb with
                    | anonymous =>
                      subst hb
                      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
                      have hgt' : (LkName.num pa ka).quickCmpAux .anonymous = .gt := rfl
                      rw [hgt'] at hinv; rw [← hinv] at hQ0; dsimp only [lkOrdToU32] at hQ0
                      clear ih; sym => fsteps
                    | str pb sb =>
                      have handb := (isTaggedScalar_false_iff_and1_eq b).mp hb.1
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                          refine lkNameMemAt_tag ha ?_
                          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                          refine lkNameMemAt_tag hb ?_
                          have hlt' : (LkName.num pa ka).quickCmpAux (.str pb sb) = .lt := rfl
                          rw [hlt'] at hinv; rw [← hinv] at hQ0; dsimp only [lkOrdToU32] at hQ0
                          clear ih; sym => fsteps
                    | num pb kb =>
                      have handb := (isTaggedScalar_false_iff_and1_eq b).mp hb.1
                      have ha_num : lkNameMemAt NatAt m (.num pa ka) a := ha
                      have hb_num : lkNameMemAt NatAt m (.num pb kb) b := hb
                      rcases ha with ⟨hnsa, hdrA, ppa, npa, Ra, hta, hma, hpa, hna⟩
                      rcases hb with ⟨hnsb, hdrB, ppb, npb, Rb, htb, hmb, hpb, hnb⟩
                      obtain ⟨Rnat, hnatm⟩ := hCompat.1 npa npb ka kb hna hnb
                      sym =>
                        fsteps
                        ftactic =>
                          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                          refine lkNameMemAt_tag ha_num ?_
                          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                          refine lkNameMemAt_tag hb_num ?_
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                                (fun v m2 => m = m2 ∧ v = lkOrdToU32 (compare ka kb)) ?_ ?_
                              · rintro _J ord _ ⟨rfl, rfl⟩
                                cases hord : compare ka kb with
                                | eq =>
                                  have hinv' : pa.quickCmpAux pb = na0.quickCmpAux nb0 := by
                                    simpa [LkName.quickCmpAux, hord] using hinv
                                  dsimp only [lkOrdToU32]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hGet
                                      dsimp only [vals, Arg.val, lkCtorGetSpec]
                                      refine ⟨ppa, LeanObjHdr.bytesRep.atPtr a hdrA ⋆
                                        cell64 (a + 16#64) npa ⋆
                                        cell64 (a + 24#64) (LkName.num pa ka).hash ⋆ Ra,
                                        by rw [bv64_add_off0_n]; sep_ac hma, ?_⟩
                                      apply wp_call_of_spec; apply hGet
                                      dsimp only [vals, Arg.val, lkCtorGetSpec]
                                      refine ⟨ppb, LeanObjHdr.bytesRep.atPtr b hdrB ⋆
                                        cell64 (b + 16#64) npb ⋆
                                        cell64 (b + 24#64) (LkName.num pb kb).hash ⋆ Rb,
                                        by rw [bv64_add_off0_n]; sep_ac hmb, ?_⟩
                                      exact ih (ppa, ppb, pa, pb) m
                                        (by dsimp only; simp [lkNameDepth]; omega)
                                        ⟨hpa, hpb, hinv'⟩ (by rw [sep_emp])
                                | lt =>
                                  have hq : (LkName.num pa ka).quickCmpAux (.num pb kb) = .lt := by
                                    simp [LkName.quickCmpAux, hord]
                                  rw [hq] at hinv; rw [← hinv] at hQ0
                                  dsimp only [lkOrdToU32] at hQ0 ⊢; clear ih; sym => fsteps
                                | gt =>
                                  have hq : (LkName.num pa ka).quickCmpAux (.num pb kb) = .gt := by
                                    simp [LkName.quickCmpAux, hord]
                                  rw [hq] at hinv; rw [← hinv] at hQ0
                                  dsimp only [lkOrdToU32] at hQ0 ⊢; clear ih; sym => fsteps
                              · intro J hJ
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_of_spec; apply hGet
                                    dsimp only [vals, Arg.val, lkCtorGetSpec]
                                    refine ⟨npa, LeanObjHdr.bytesRep.atPtr a hdrA ⋆
                                      cell64 (a + 8#64) ppa ⋆
                                      cell64 (a + 24#64) (LkName.num pa ka).hash ⋆ Ra,
                                      by rw [bv64_add_off1_n]; sep_ac hma, ?_⟩
                                    apply wp_call_of_spec; apply hGet
                                    dsimp only [vals, Arg.val, lkCtorGetSpec]
                                    refine ⟨npb, LeanObjHdr.bytesRep.atPtr b hdrB ⋆
                                      cell64 (b + 8#64) ppb ⋆
                                      cell64 (b + 24#64) (LkName.num pb kb).hash ⋆ Rb,
                                      by rw [bv64_add_off1_n]; sep_ac hmb, ?_⟩
                                    apply wp_call_of_spec; apply hNatCmp
                                    dsimp only [vals, Arg.val, lkNatCmpSpec]
                                    by_cases hnptr : npa = npb
                                    · rw [ite_eq_left hnptr]
                                      have hkeq : ka = kb := hCompat.2 npa ka kb hna (hnptr ▸ hnb)
                                      subst hkeq
                                      exact hJ 1#32 m
                                        ⟨rfl, by simp [compare, compareOfLessAndEq, lkOrdToU32]⟩
                                    · rw [ite_eq_right hnptr]
                                      refine ⟨ka, kb, Rnat, hnatm, hJ _ m ⟨rfl, rfl⟩⟩

@[expose] def lkNameQuickLtSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (na nb : LkName),
      LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
      lkNameMemAt NatAt m na a ∧ lkNameMemAt NatAt m nb b ∧
      Q (if na.quickLt nb then 1#32 else 0#32, ()) m

theorem lk_name_quick_lt_wp (Γ : Env)
    (hQCmp : Γ.Has "lk_name_quick_cmp" lkNameQuickCmpSpec) :
    ∀ xs m Q X, lkNameQuickLtSpec xs m Q X → Func.wp Γ lk_name_quick_lt.body xs m Q X := by
  dsimp [lk_name_quick_lt]
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨NatAt, na, nb, hCompat, hDet, ha, hb, hQ⟩
  unfold Func.wp lk_name_quick_lt_body
  refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
    (fun v m' => Q (v, ()) m') (fun _J v m' hv => hv) (fun J hJ => ?_)
  apply wp_call_of_spec; apply hQCmp; dsimp only [vals, Arg.val, lkNameQuickCmpSpec]
  refine ⟨NatAt, na, nb, hCompat, hDet, ha, hb, ?_⟩
  unfold LkName.quickLt at hQ
  cases hord : na.quickCmp nb with
  | lt =>
    rw [hord] at hQ; dsimp only [lkOrdToU32]
    have hJ1 : J (1#32, ()) m := hJ 1#32 m (by simpa using hQ)
    sym => fsteps; tactic => exact hJ1
  | eq =>
    rw [hord] at hQ; dsimp only [lkOrdToU32]
    have hJ0 : J (0#32, ()) m := hJ 0#32 m (by simpa using hQ)
    sym => fsteps; tactic => exact hJ0
  | gt =>
    rw [hord] at hQ; dsimp only [lkOrdToU32]
    have hJ0 : J (0#32, ()) m := hJ 0#32 m (by simpa using hQ)
    sym => fsteps; tactic => exact hJ0

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
