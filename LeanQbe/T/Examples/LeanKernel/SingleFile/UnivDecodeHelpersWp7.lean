/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp6
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Universal `∀ bs : List UInt8` Mode-V `ConstantInfo` & Cleanup WPs
(`SingleFile/UnivDecodeHelpersWp7`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`) universal `∀ bs : List UInt8` WPs for
Mode-V `ConstantInfo` pin decoding & cleanup in `SingleFile/Decode.lean`:
1. Spatial & root-bag helpers for `LkSfPinEntry` (`32` B) arrays (`univPinEntryMem`,
   `univPinArrayMem`, split/update, `region` round-trip).
2. `lk_sf_free_mode_v_spec_univ_wp`: full cleanup of `LkSfModeVSpec` (null guards, all 6 optional
   heads, `pins[0..num_pins-1]` loop, `c0_mheap_free(pins)`, and zeroing all 9 fields).
3. `univDecPinOneSpec` + `PinOneCtx` + `dec_pin_one_{eof,bad_cval,0_5_inv,1}_wp`: pin kinds
   `0` (thmInfo), `1` (defnInfo), `5` (quotInfo), invalid kinds, and cursor/bounds/OOM rollback
   paths (`2` inductInfo, `3` ctorInfo, `lk_sf_dec_pin_one_univ_wp`, and
   `lk_sf_dec_mode_v_spec_univ_wp` follow in `UnivDecodeHelpersWp8`; `lk_sf_decode_mode_v_blob`
   in `UnivDecodeHelpersWp9`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp4
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp6
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeHelpersWp7 leaked arch imports: {arch.toList}"

public section

/-! ## 1. Spatial Layout & Root-Bag Lemmas for `LkSfPinEntry` (`32` B) -/

/-- Exact 32-byte spatial layout of one `LkSfPinEntry`. -/
@[expose] def univPinEntryMem (p nm ci : BitVec 64) (pk pad : BitVec 32) (resv : BitVec 64) :
    Mem 64 → Prop :=
  cell64 p nm ⋆ cell64 (p + 8#64) ci ⋆ cell (t := i32) (p + 16#64) pk ⋆
  cell (t := i32) (p + 20#64) pad ⋆ cell64 (p + 24#64) resv

/-- Tuple representation of one `LkSfPinEntry`. -/
abbrev PinEntryTuple := BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 × BitVec 64

/-- Root bag of one optional pointer (`0#64` contributes `bagEmpty`). -/
@[expose] def bagOfOpt (p : BitVec 64) : Bag :=
  if p = 0#64 then bagEmpty else bagSingle p

/-- Root bag of a list of `(name_obj, expected_cinfo)` pairs from `LkSfPinEntry`s. -/
@[expose] def bagOfPins : List (BitVec 64 × BitVec 64) → Bag
  | [] => bagEmpty
  | (nm, ci) :: rest => bagAdd (bagOfOpt nm) (bagAdd (bagOfOpt ci) (bagOfPins rest))

/-- Spatial layout of a contiguous array of `LkSfPinEntry` structs (`32` B stride). -/
@[expose] def univPinArrayMem (base : BitVec 64) : List PinEntryTuple → Mem 64 → Prop
  | [] => emp
  | (nm, ci, pk, pad, resv) :: rest =>
    univPinEntryMem base nm ci pk pad resv ⋆ univPinArrayMem (base + 32#64) rest

theorem bagOfOpt_zero : bagOfOpt 0#64 = bagEmpty := rfl

theorem bagOfOpt_ne_zero {p : BitVec 64} (h : p ≠ 0#64) : bagOfOpt p = bagSingle p := by
  unfold bagOfOpt; rw [ite_eq_right h]

theorem bagOfPins_replicate_zero :
    ∀ n : Nat, bagOfPins (List.replicate n (0#64, 0#64)) = bagEmpty
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, bagOfPins, bagOfOpt_zero, bagOfPins_replicate_zero n,
      bagAdd_empty_left]

theorem bagOfPins_set_zero :
    ∀ {xs : List PinEntryTuple} {i : Nat} {v : PinEntryTuple} (hi : i < xs.length),
      xs[i].1 = 0#64 → xs[i].2.1 = 0#64 →
      bagOfPins ((xs.set i v).map fun e => (e.1, e.2.1)) =
        bagAdd (bagOfOpt v.1) (bagAdd (bagOfOpt v.2.1)
          (bagOfPins (xs.map fun e => (e.1, e.2.1))))
  | [], _, _, hi, _, _ => by cases hi
  | x :: xs, 0, v, _, h1, h2 => by
    dsimp only [List.getElem_cons_zero] at h1 h2
    simp only [List.set_cons_zero, List.map_cons, bagOfPins, h1, h2, bagOfOpt_zero,
      bagAdd_empty_left]
  | x :: xs, i + 1, v, hi, h1, h2 => by
    dsimp only [List.getElem_cons_succ] at h1 h2
    have ih := bagOfPins_set_zero (xs := xs) (i := i) (v := v) (by simp at hi; omega) h1 h2
    simp only [List.set_cons_succ, List.map_cons, bagOfPins, ih]
    funext q; dsimp only [bagAdd]; omega

theorem univPinArrayMem_split_idx {base : BitVec 64} {xs : List PinEntryTuple} {i : Nat}
    (hi : i < xs.length) (hfit : xs.length * 32 < 2 ^ 64) :
    univPinArrayMem base xs =
      (univPinArrayMem base (xs.take i) ⋆
        univPinEntryMem (base + BitVec.ofNat 64 (i * 32)) xs[i].1 xs[i].2.1 xs[i].2.2.1
          xs[i].2.2.2.1 xs[i].2.2.2.2 ⋆
        univPinArrayMem (base + BitVec.ofNat 64 ((i + 1) * 32)) (xs.drop (i + 1))) := by
  induction xs generalizing base i with
  | nil => cases hi
  | cons x tl ih =>
    rcases x with ⟨nm, ci, pk, pad, resv⟩
    cases i with
    | zero =>
      simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero,
        univPinArrayMem, Nat.zero_mul, Nat.zero_add, Nat.one_mul, BitVec.add_zero, emp_sep]
    | succ j =>
      have hj : j < tl.length := by simp at hi; omega
      have hfit' : tl.length * 32 < 2 ^ 64 := by simp at hfit; omega
      have hrec := ih (base := base + 32#64) (i := j) hj hfit'
      have ha1 : base + 32#64 + BitVec.ofNat 64 (j * 32) =
          base + BitVec.ofNat 64 ((j + 1) * 32) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          show (32#64 : BitVec 64).toNat = 32 from rfl,
          Nat.mod_eq_of_lt (by omega : j * 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 32 + j * 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (j + 1) * 32 < 2 ^ 64)]
        omega
      have ha2 : base + 32#64 + BitVec.ofNat 64 ((j + 1) * 32) =
          base + BitVec.ofNat 64 ((j + 2) * 32) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          show (32#64 : BitVec 64).toNat = 32 from rfl,
          Nat.mod_eq_of_lt (by omega : (j + 1) * 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 32 + (j + 1) * 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (j + 2) * 32 < 2 ^ 64)]
        omega
      simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ, univPinArrayMem]
      rw [hrec, ha1, ha2]; funext m; apply propext
      constructor <;> (intro h; framecalc using h)

theorem univPinArrayMem_entry_at {base : BitVec 64} {xs : List PinEntryTuple} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (hfit : xs.length * 32 < 2 ^ 64)
    (hm : (univPinArrayMem base xs ⋆ R) m) :
    (univPinEntryMem (base + BitVec.ofNat 64 (i * 32)) xs[i].1 xs[i].2.1 xs[i].2.2.1
        xs[i].2.2.2.1 xs[i].2.2.2.2 ⋆
      (univPinArrayMem base (xs.take i) ⋆
        univPinArrayMem (base + BitVec.ofNat 64 ((i + 1) * 32)) (xs.drop (i + 1)) ⋆ R)) m := by
  rw [univPinArrayMem_split_idx hi hfit] at hm; framecalc using hm

theorem univPinArrayMem_set_at {base : BitVec 64} {xs : List PinEntryTuple} {i : Nat}
    {v : PinEntryTuple} {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hfit : xs.length * 32 < 2 ^ 64)
    (hm : (univPinEntryMem (base + BitVec.ofNat 64 (i * 32)) v.1 v.2.1 v.2.2.1
        v.2.2.2.1 v.2.2.2.2 ⋆
      (univPinArrayMem base (xs.take i) ⋆
        univPinArrayMem (base + BitVec.ofNat 64 ((i + 1) * 32)) (xs.drop (i + 1)) ⋆ R)) m) :
    (univPinArrayMem base (xs.set i v) ⋆ R) m := by
  have hlen : (xs.set i v).length = xs.length := List.length_set
  rw [univPinArrayMem_split_idx (i := i) (by omega) (by omega)]
  have htake : (xs.set i v).take i = xs.take i := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_take, List.getElem_set_ne (by simp at hj1; omega : i ≠ j)]
  have hdrop : (xs.set i v).drop (i + 1) = xs.drop (i + 1) := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_drop, List.getElem_set_ne (by omega : i ≠ i + 1 + j)]
  have hget : (xs.set i v)[i]'(by omega) = v := List.getElem_set_self (by omega)
  rw [htake, hdrop, hget]; framecalc using hm

private theorem cell32_to_region4' {a : BitVec 64} {v : BitVec 32} {m : Mem 64}
    (h : cell (t := i32) a v m) : region a 4 m :=
  ⟨Int.toBytes 4 v.toInt, Int.toBytes_length 4 v.toInt, h.symm⟩

private theorem cell64_to_region8' {a v : BitVec 64} {m : Mem 64}
    (h : cell64 a v m) : region a 8 m := by
  have h1 : (array64 a [v] ⋆ emp) m := by simp only [array64, sep_emp]; exact h
  have h2 := univ_array64_to_region (base := a) (xs := [v]) (by simp) h1
  simpa [sep_emp] using h2

theorem univPinEntryMem_to_region32 {p nm ci : BitVec 64} {pk pad : BitVec 32} {resv : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (univPinEntryMem p nm ci pk pad resv ⋆ R) m) : (region p 32 ⋆ R) m := by
  unfold univPinEntryMem at hm
  have hR0 : (region p 8 ⋆ (cell64 (p + 8#64) ci ⋆ cell (t := i32) (p + 16#64) pk ⋆
      cell (t := i32) (p + 20#64) pad ⋆ cell64 (p + 24#64) resv ⋆ R)) m :=
    sep_mono (P := cell64 p nm) (fun _ h => cell64_to_region8' h) (by framecalc using hm)
  have hR1 : (region (p + 8#64) 8 ⋆ (region p 8 ⋆ cell (t := i32) (p + 16#64) pk ⋆
      cell (t := i32) (p + 20#64) pad ⋆ cell64 (p + 24#64) resv ⋆ R)) m :=
    sep_mono (P := cell64 (p + 8#64) ci) (fun _ h => cell64_to_region8' h) (by framecalc using hR0)
  have hR2 : (region (p + 16#64) 4 ⋆ (region p 8 ⋆ region (p + 8#64) 8 ⋆
      cell (t := i32) (p + 20#64) pad ⋆ cell64 (p + 24#64) resv ⋆ R)) m :=
    sep_mono (P := cell (t := i32) (p + 16#64) pk) (fun _ h => cell32_to_region4' h)
      (by framecalc using hR1)
  have hR3 : (region (p + 20#64) 4 ⋆ (region p 8 ⋆ region (p + 8#64) 8 ⋆
      region (p + 16#64) 4 ⋆ cell64 (p + 24#64) resv ⋆ R)) m :=
    sep_mono (P := cell (t := i32) (p + 20#64) pad) (fun _ h => cell32_to_region4' h)
      (by framecalc using hR2)
  have hR4 : (region (p + 24#64) 8 ⋆ (region p 8 ⋆ region (p + 8#64) 8 ⋆
      region (p + 16#64) 4 ⋆ region (p + 20#64) 4 ⋆ R)) m :=
    sep_mono (P := cell64 (p + 24#64) resv) (fun _ h => cell64_to_region8' h)
      (by framecalc using hR3)
  have hm1 := region_merge_eq (a := p) (n1 := 8) (n2 := 24) (n := 32) (by decide) (by decide)
  have hm2 := region_merge_eq (a := p + 8#64) (n1 := 8) (n2 := 16) (n := 24) (by decide) (by decide)
  have hm3 := region_merge_eq (a := p + 16#64) (n1 := 4) (n2 := 12) (n := 16)
    (by decide) (by decide)
  have hm4 := region_merge_eq (a := p + 20#64) (n1 := 4) (n2 := 8) (n := 12) (by decide) (by decide)
  have ha1 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : p + 16#64 + 4#64 = p + 20#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : p + 20#64 + 4#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [← hm1, ← hm2, ha1, ← hm3, ha2, ← hm4, ha3]; framecalc using hR4

theorem region32_to_univPinEntryMem {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 32 ⋆ R) m) :
    ∃ e : PinEntryTuple, (univPinEntryMem p e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 ⋆ R) m := by
  have hm1 := region_merge_eq (a := p) (n1 := 8) (n2 := 24) (n := 32) (by decide) (by decide)
  have hm2 := region_merge_eq (a := p + 8#64) (n1 := 8) (n2 := 16) (n := 24) (by decide) (by decide)
  have hm3 := region_merge_eq (a := p + 16#64) (n1 := 4) (n2 := 12) (n := 16)
    (by decide) (by decide)
  have hm4 := region_merge_eq (a := p + 20#64) (n1 := 4) (n2 := 8) (n := 12) (by decide) (by decide)
  have ha1 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : p + 16#64 + 4#64 = p + 20#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : p + 20#64 + 4#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [← hm1, ← hm2, ha1, ← hm3, ha2, ← hm4, ha3] at hm
  obtain ⟨nm, h0⟩ := sep_ex_l.mp (sep_mono (P := region p 8)
    (fun _ h => region_to_cell_bits (b := 8) h)
    (show (region p 8 ⋆ (region (p + 8#64) 8 ⋆ region (p + 16#64) 4 ⋆
      region (p + 20#64) 4 ⋆ region (p + 24#64) 8 ⋆ R)) m by framecalc using hm))
  obtain ⟨ci, h1⟩ := sep_ex_l.mp (sep_mono (P := region (p + 8#64) 8)
    (fun _ h => region_to_cell_bits (b := 8) h)
    (show (region (p + 8#64) 8 ⋆ (cell64 p nm ⋆ region (p + 16#64) 4 ⋆
      region (p + 20#64) 4 ⋆ region (p + 24#64) 8 ⋆ R)) m by framecalc using h0))
  obtain ⟨pk, h2⟩ := sep_ex_l.mp (sep_mono (P := region (p + 16#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h)
    (show (region (p + 16#64) 4 ⋆ (cell64 (p + 8#64) ci ⋆ cell64 p nm ⋆
      region (p + 20#64) 4 ⋆ region (p + 24#64) 8 ⋆ R)) m by framecalc using h1))
  obtain ⟨pad, h3⟩ := sep_ex_l.mp (sep_mono (P := region (p + 20#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h)
    (show (region (p + 20#64) 4 ⋆ (cell (t := i32) (p + 16#64) pk ⋆ cell64 (p + 8#64) ci ⋆
      cell64 p nm ⋆ region (p + 24#64) 8 ⋆ R)) m by framecalc using h2))
  obtain ⟨resv, h4⟩ := sep_ex_l.mp (sep_mono (P := region (p + 24#64) 8)
    (fun _ h => region_to_cell_bits (b := 8) h)
    (show (region (p + 24#64) 8 ⋆ (cell (t := i32) (p + 20#64) pad ⋆
      cell (t := i32) (p + 16#64) pk ⋆ cell64 (p + 8#64) ci ⋆ cell64 p nm ⋆ R)) m by
      framecalc using h3))
  exact ⟨(nm, ci, pk, pad, resv), by unfold univPinEntryMem; framecalc using h4⟩

theorem univPinArrayMem_to_region {base : BitVec 64} {xs : List PinEntryTuple}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : xs.length * 32 < 2 ^ 64)
    (hm : (univPinArrayMem base xs ⋆ R) m) : (region base (xs.length * 32) ⋆ R) m := by
  induction xs generalizing base R with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, region_zero, univPinArrayMem] at hm ⊢; exact hm
  | cons x tl ih =>
    rcases x with ⟨nm, ci, pk, pad, resv⟩
    simp only [univPinArrayMem] at hm
    have h1 := univPinEntryMem_to_region32 (p := base)
      (R := univPinArrayMem (base + 32#64) tl ⋆ R) (m := m) (by framecalc using hm)
    have h2 := ih (base := base + 32#64) (R := region base 32 ⋆ R)
      (by simp at hfit; omega) (by framecalc using h1)
    have hmg := region_merge_eq (a := base) (n1 := 32) (n2 := tl.length * 32)
      (n := (tl.length + 1) * 32) (by omega) (by simp at hfit; omega)
    simp only [List.length_cons]
    rw [← hmg]; framecalc using h2

theorem univ_region_to_pinArrayMem {base : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : n * 32 < 2 ^ 64) (hm : (region base (n * 32) ⋆ R) m) :
    ∃ xs : List PinEntryTuple, xs.length = n ∧ (univPinArrayMem base xs ⋆ R) m := by
  induction n generalizing base R with
  | zero =>
    simp only [Nat.zero_mul, region_zero] at hm
    exact ⟨[], rfl, by simpa [univPinArrayMem] using hm⟩
  | succ k ih =>
    have hmg := region_merge_eq (a := base) (n1 := 32) (n2 := k * 32)
      (n := (k + 1) * 32) (by omega) (by omega)
    rw [← hmg] at hm
    obtain ⟨e, he⟩ := region32_to_univPinEntryMem (p := base)
      (R := region (base + 32#64) (k * 32) ⋆ R) (m := m) (by framecalc using hm)
    obtain ⟨tl, htlLen, htlM⟩ := ih (base := base + 32#64)
      (R := univPinEntryMem base e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 ⋆ R)
      (by omega) (by framecalc using he)
    exact ⟨e :: tl, by simp [htlLen], by simp only [univPinArrayMem]; framecalc using htlM⟩

/-! ## 2. Universal Cleanup WP: `lk_sf_free_mode_v_spec_univ_wp` -/

/-- Universal `DecodeModel`-based soundness contract for `lk_sf_free_mode_v_spec(rt, mv)`:
handles null `rt`/`mv`, all 6 optional heads, arbitrary `pins[0..num_pins-1]` array,
`c0_mheap_free(&rt->mh, pins)`, and zeroing all 9 fields of `mv`! -/
@[expose] def univFreeModeVSpecSpec (M : DecodeModel) : Spec [i64, i64] [] :=
  fun (rt, mv, ()) m Q _ =>
    if rt = 0#64 ∨ mv = 0#64 then Q () m
    else
      ∃ (st : M.St) (rsl ev ro pm cw cs pins np : BitVec 64) (en pad : BitVec 32)
        (pinEntries : List PinEntryTuple) (tokP : Option M.RawTok) (rest : Bag)
        (R : Mem 64 → Prop),
        (if pins = 0#64 then pinEntries = [] ∧ tokP = none
         else pinEntries.length = np.toNat ∧ np.toNat * 32 < 2 ^ 64 ∧
           ∃ t, tokP = some t ∧ M.rawLive st pins (np.toNat * 32) t) ∧
        (M.inv rt st (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
            (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
              (bagAdd (bagOfPins (pinEntries.map fun e => (e.1, e.2.1))) rest))))))) ⋆
          sfModeVSpecMem mv rsl ev ro pm cw cs pins np en pad ⋆
          univPinArrayMem pins pinEntries ⋆
          tokP.elim emp (fun t => M.rawSlack pins (np.toNat * 32) t) ⋆ R) m ∧
        ∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
          (if pins = 0#64 then M.PreservesRoots st st' rest
           else M.PreservesRootsExcept st st' rest pins) →
          (M.inv rt st' (bagAdd extra rest) ⋆
            sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 pad ⋆ R) m' →
          Q () m'

theorem univFreeModeVSpecSpec_mono (M : DecodeModel) : SfSpecMono (univFreeModeVSpecSpec M) := by
  rintro ⟨rt, mv, ⟨⟩⟩ m Q1 Q2 _ _ h imp
  dsimp only [univFreeModeVSpecSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ mv = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact imp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨st, rsl, ev, ro, pm, cw, cs, pins, np, en, pad, pes, tokP, rest, R,
      hpin, hm, hk⟩
    exact ⟨st, rsl, ev, ro, pm, cw, cs, pins, np, en, pad, pes, tokP, rest, R, hpin, hm,
      fun st' ex m' hp hm' => imp _ _ (hk st' ex m' hp hm')⟩

end

private def freeModeVPinsLoopInv (M : DecodeModel) (rt mv rsl ev ro pm cw cs pins np : BitVec 64)
    (en pad : BitVec 32) (pes : List PinEntryTuple) (t : M.RawTok) (st6 : M.St)
    (rest : Bag) (R : Mem 64 → Prop) (i : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (stL : M.St) (exL : Bag),
    i.toNat ≤ np.toNat ∧
    M.PreservesRoots st6 stL rest ∧
    (M.inv rt stL (bagAdd exL (bagAdd (bagOfPins ((pes.drop i.toNat).map fun e => (e.1, e.2.1)))
        rest)) ⋆
      sfModeVSpecMem mv rsl ev ro pm cw cs pins np en pad ⋆
      univPinArrayMem pins pes ⋆ M.rawSlack pins (np.toNat * 32) t ⋆ R) ml

private theorem bag_opt_dec_reassoc (ex v rem rest : Bag) :
    bagAdd ex (bagAdd v (bagAdd rem rest)) = bagAdd v (bagAdd ex (bagAdd rem rest)) := by
  funext q; dsimp only [bagAdd]; omega

private theorem bag_opt_dec_merge (ex2 ex1 rem rest : Bag) :
    bagAdd ex2 (bagAdd ex1 (bagAdd rem rest)) = bagAdd (bagAdd ex2 ex1) (bagAdd rem rest) := by
  funext q; dsimp only [bagAdd]; omega

public section

/-- Universal FrameCalc WP for `lk_sf_free_mode_v_spec(rt, mv)`. -/
theorem lk_sf_free_mode_v_spec_univ_wp (M : DecodeModel) (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec M))
    (hFree : Γ.Has "c0_mheap_free" (mheapFreeObjSpec M)) :
    ∀ xs m Q X, univFreeModeVSpecSpec M xs m Q X →
      Func.wp Γ lk_sf_free_mode_v_spec.body xs m Q X := by
  dsimp [lk_sf_free_mode_v_spec]
  rintro ⟨rt, mv, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_free_mode_v_spec_body
  dsimp only [univFreeModeVSpecSpec] at h
  by_cases h0 : rt = 0#64 ∨ mv = 0#64
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
      sym => fsteps
  · rw [ite_eq_right h0] at h; have ⟨hrt, hmv⟩ := not_or.mp h0
    rcases h with ⟨st, rsl, ev, ro, pm, cw, cs, pins, np, en, pad, pes, tokP, rest, R,
      hpin, hm, hk⟩
    let Fmv := sfModeVSpecMem mv rsl ev ro pm cw cs pins np en pad
    let Fpin := univPinArrayMem pins pes ⋆
      tokP.elim emp (fun t => M.rawSlack pins (np.toNat * 32) t) ⋆ R
    let bPins := bagOfPins (pes.map fun e => (e.1, e.2.1))
    let b5 := bagAdd (bagOfOpt cs) (bagAdd bPins rest)
    let b4 := bagAdd (bagOfOpt cw) b5
    let b3 := bagAdd (bagOfOpt pm) b4
    let b2 := bagAdd (bagOfOpt ro) b3
    let b1 := bagAdd (bagOfOpt ev) b2
    have hmvU : (M.inv rt st (bagAdd (bagOfOpt rsl) b1) ⋆ Fmv ⋆ Fpin) m := by
      dsimp only [Fmv, Fpin, b1, b2, b3, b4, b5, bPins]; framecalc using hm
    clear hm
    -- Step 1: rsl_wp_name
    unfold Fmv sfModeVSpecMem at hmvU
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; dsimp only [Blocks.get] at hJ1
      have hGo1 (st1 : M.St) (ex1 : Bag) (m1 : Mem 64)
          (hp1 : M.PreservesRoots st st1 rest)
          (hm1 : (M.inv rt st1 (bagAdd ex1 b1) ⋆ Fmv ⋆ Fpin) m1) : _J1 () m1 := by
        apply hJ1; clear hJ1
        unfold Fmv sfModeVSpecMem at hm1
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; dsimp only [Blocks.get] at hJ2
          have hGo2 (st2 : M.St) (ex2 : Bag) (m2 : Mem 64)
              (hp2 : M.PreservesRoots st st2 rest)
              (hm2 : (M.inv rt st2 (bagAdd ex2 b2) ⋆ Fmv ⋆ Fpin) m2) : _J2 () m2 := by
            apply hJ2; clear hJ2
            unfold Fmv sfModeVSpecMem at hm2
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J3, ⟨⟩⟩ ⟨hJ3, _⟩; dsimp only [Blocks.get] at hJ3
              have hGo3 (st3 : M.St) (ex3 : Bag) (m3 : Mem 64)
                  (hp3 : M.PreservesRoots st st3 rest)
                  (hm3 : (M.inv rt st3 (bagAdd ex3 b3) ⋆ Fmv ⋆ Fpin) m3) : _J3 () m3 := by
                apply hJ3; clear hJ3
                unfold Fmv sfModeVSpecMem at hm3
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_J4, ⟨⟩⟩ ⟨hJ4, _⟩; dsimp only [Blocks.get] at hJ4
                  have hGo4 (st4 : M.St) (ex4 : Bag) (m4 : Mem 64)
                      (hp4 : M.PreservesRoots st st4 rest)
                      (hm4 : (M.inv rt st4 (bagAdd ex4 b4) ⋆ Fmv ⋆ Fpin) m4) : _J4 () m4 := by
                    apply hJ4; clear hJ4
                    unfold Fmv sfModeVSpecMem at hm4
                    sym => fsteps_nogrp; ftactic =>
                      rintro ⟨_J5, ⟨⟩⟩ ⟨hJ5, _⟩; dsimp only [Blocks.get] at hJ5
                      have hGo5 (st5 : M.St) (ex5 : Bag) (m5 : Mem 64)
                          (hp5 : M.PreservesRoots st st5 rest)
                          (hm5 : (M.inv rt st5 (bagAdd ex5 b5) ⋆ Fmv ⋆ Fpin) m5) : _J5 () m5 := by
                        apply hJ5; clear hJ5
                        unfold Fmv sfModeVSpecMem at hm5
                        sym => fsteps_nogrp; ftactic =>
                          rintro ⟨_J6, ⟨⟩⟩ ⟨hJ6, _⟩; dsimp only [Blocks.get] at hJ6
                          have hGo6 (st6 : M.St) (ex6 : Bag) (m6 : Mem 64)
                              (hp6 : M.PreservesRoots st st6 rest)
                              (hm6 : (M.inv rt st6 (bagAdd ex6 (bagAdd bPins rest)) ⋆
                                Fmv ⋆ Fpin) m6) : _J6 () m6 := by
                            apply hJ6; clear hJ6
                            unfold Fmv sfModeVSpecMem at hm6
                            sym => fsteps_nogrp; ftactic =>
                              rintro ⟨_Jp, ⟨⟩⟩ ⟨hJp, _⟩; dsimp only [Blocks.get] at hJp
                              have hZero (stZ : M.St) (exZ : Bag) (mZ : Mem 64)
                                  (hpZ : if pins = 0#64 then M.PreservesRoots st stZ rest
                                    else M.PreservesRootsExcept st stZ rest pins)
                                  (hmZ : (M.inv rt stZ (bagAdd exZ rest) ⋆ Fmv ⋆ R) mZ) :
                                  _Jp () mZ := by
                                apply hJp; clear hJp
                                unfold Fmv sfModeVSpecMem at hmZ
                                sym => fsteps; ftactic =>
                                  exact hk stZ exZ _ hpZ
                                    (by unfold sfModeVSpecMem; framecalc)
                              clear hJp
                              by_cases hp0 : pins = 0#64
                              · rw [ite_eq_left hp0] at hpin
                                rcases hpin with ⟨hpesNil, htokNone⟩
                                subst hpesNil; subst htokNone
                                have hbE : bPins = bagEmpty := rfl
                                dsimp only [Fpin, univPinArrayMem] at hm6
                                rw [hbE, bagAdd_empty_left] at hm6
                                have hgo := hZero st6 ex6 m6 (by rw [ite_eq_left hp0]; exact hp6)
                                  (by unfold Fmv sfModeVSpecMem
                                      simp only [Option.elim, emp_sep] at hm6
                                      framecalc using hm6)
                                clear hZero; subst hp0; sym => fsteps
                              · rw [ite_eq_right hp0] at hpin
                                rcases hpin with ⟨hlenP, hfitP, t, htokEq, hliveP⟩
                                subst htokEq
                                dsimp only [Fpin] at hm6
                                sym => fsteps_nogrp; ftactic =>
                                  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
                                    (fun i => (i, ())) (fun i => np.toNat - i.toNat)
                                    (freeModeVPinsLoopInv M rt mv rsl ev ro pm cw cs pins np en
                                      pad pes t st6 rest R)
                                    (fun _L hL => by
                                      dsimp only [wp, vals, Arg.val]
                                      exact hL 0#64 m6 ⟨st6, ex6, Nat.zero_le _,
                                        DecodeModel.PreservesRoots.refl _ _,
                                        by simp only [BitVec.toNat_ofNat, Nat.zero_mod,
                                            List.drop_zero]
                                           simp only [Option.elim] at hm6
                                           unfold sfModeVSpecMem; framecalc using hm6⟩)
                                    fun _L i ml ⟨stL, exL, hile, hpL, hml⟩ ih => ?_
                                  dsimp only [Blocks.get] at hile hpL hml ⊢
                                  unfold sfModeVSpecMem at hml
                                  by_cases hilt : i.toNat < np.toNat
                                  · have hult : i.ult np = true := by simp [BitVec.ult, hilt]
                                    have hiLt : i.toNat < pes.length := by omega
                                    have hdrop : pes.drop i.toNat =
                                        pes[i.toNat] :: pes.drop (i.toNat + 1) :=
                                      List.drop_eq_getElem_cons hiLt
                                    rw [hdrop] at hml
                                    simp only [List.map_cons, bagOfPins] at hml
                                    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                                      rw [BitVec.toNat_add,
                                        show (1#64 : BitVec 64).toNat = 1 from rfl,
                                        Nat.mod_eq_of_lt (by omega)]
                                    have hm32 : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) :=
                                      sfBv64MulEq i 32 (by decide) (by omega)
                                    let e := pes[i.toNat]'hiLt
                                    let bTail := bagOfPins ((pes.drop (i.toNat + 1)).map
                                      fun x => (x.1, x.2.1))
                                    have hbagSplit : bagAdd exL (bagAdd (bagAdd
                                        (bagOfOpt (pes[i.toNat]'hiLt).1)
                                        (bagAdd (bagOfOpt (pes[i.toNat]'hiLt).2.1)
                                          (bagOfPins ((pes.drop (i.toNat + 1)).map
                                            fun e => (e.1, e.2.1))))) rest) =
                                        bagAdd exL (bagAdd (bagOfOpt e.1)
                                          (bagAdd (bagOfOpt e.2.1) (bagAdd bTail rest))) := by
                                      funext q; dsimp only [bagAdd, e, bTail]; omega
                                    rw [hbagSplit] at hml
                                    have hEnt := univPinArrayMem_entry_at hiLt (by omega)
                                      (R := M.inv rt stL (bagAdd exL (bagAdd (bagOfOpt e.1)
                                          (bagAdd (bagOfOpt e.2.1) (bagAdd bTail rest)))) ⋆
                                        sfModeVSpecMem mv rsl ev ro pm cw cs pins np en pad ⋆
                                        M.rawSlack pins (np.toNat * 32) t ⋆ R)
                                      (m := ml) (by unfold sfModeVSpecMem; framecalc using hml)
                                    rw [← hm32] at hEnt
                                    unfold univPinEntryMem sfModeVSpecMem at hEnt
                                    have hKeepL : ∃ _ : Unit, _ := ⟨(), hml⟩; clear hml
                                    sym => fsteps_nogrp; ftactic =>
                                      rintro ⟨_Ji1, ⟨⟩⟩ ⟨hJi1, _⟩; dsimp only [Blocks.get] at hJi1
                                      have hAfterNm (stA : M.St) (exA : Bag) (mA : Mem 64)
                                          (hpA : M.PreservesRoots st6 stA rest)
                                          (hmA : (M.inv rt stA (bagAdd exA (bagAdd (bagOfOpt e.2.1)
                                              (bagAdd bTail rest))) ⋆ Fmv ⋆
                                            univPinArrayMem pins pes ⋆
                                            M.rawSlack pins (np.toNat * 32) t ⋆ R) mA) :
                                          _Ji1 () mA := by
                                        apply hJi1; clear hJi1
                                        have hEntA := univPinArrayMem_entry_at hiLt (by omega)
                                          (R := M.inv rt stA (bagAdd exA (bagAdd (bagOfOpt e.2.1)
                                              (bagAdd bTail rest))) ⋆ Fmv ⋆
                                            M.rawSlack pins (np.toNat * 32) t ⋆ R)
                                          (m := mA) (by framecalc using hmA)
                                        rw [← hm32] at hEntA
                                        unfold univPinEntryMem Fmv sfModeVSpecMem at hEntA
                                        have hKeepA : ∃ _ : Unit, _ := ⟨(), hmA⟩; clear hmA
                                        sym => fsteps_nogrp; ftactic =>
                                          rintro ⟨_Ji2, ⟨⟩⟩ ⟨hJi2, _⟩
                                          dsimp only [Blocks.get] at hJi2
                                          have hAfterCi (stB : M.St) (exB : Bag) (mB : Mem 64)
                                              (hpB : M.PreservesRoots st6 stB rest)
                                              (hmB : (M.inv rt stB (bagAdd exB (bagAdd bTail rest))
                                                ⋆ Fmv ⋆ univPinArrayMem pins pes ⋆
                                                M.rawSlack pins (np.toNat * 32) t ⋆ R) mB) :
                                              _Ji2 () mB := by
                                            apply hJi2; clear hJi2
                                            have hnext := ih (i + 1#64) mB (by rw [hi1]; omega)
                                              ⟨stB, exB, by rw [hi1]; omega, hpB,
                                                by rw [hi1]; exact hmB⟩
                                            clear ih; sym => fsteps
                                          clear hJi2
                                          by_cases hci0 : e.2.1 = 0#64
                                          · rcases hKeepA with ⟨_, hmA⟩
                                            have hgo := hAfterCi stA exA mA hpA
                                              (by rw [hci0, bagOfOpt_zero, bagAdd_empty_left] at hmA
                                                  exact hmA)
                                            clear hAfterCi; rw [hci0] at hEntA; sym => fsteps
                                          · sym => fsteps; ftactic =>
                                              rcases hKeepA with ⟨_, hmA⟩; clear hEntA
                                              rw [bagOfOpt_ne_zero hci0,
                                                bag_opt_dec_reassoc] at hmA
                                              refine sf_wp_call_m hDec (lkDecObjSpec_mono M) ?_
                                                (fun _ _ h => h)
                                              refine ⟨stA, bagAdd exA (bagAdd bTail rest),
                                                Fmv ⋆ univPinArrayMem pins pes ⋆
                                                M.rawSlack pins (np.toNat * 32) t ⋆ R,
                                                by framecalc using hmA,
                                                fun _ stB exB mB hpB hmB => ?_⟩
                                              rw [bag_opt_dec_merge] at hmB
                                              have hgo := hAfterCi stB (bagAdd exB exA) mB
                                                (hpA.trans (DecodeModel.PreservesRoots.of_add_right
                                                  (DecodeModel.PreservesRoots.of_add_right hpB)))
                                                (by framecalc using hmB)
                                              clear hAfterCi; sym => fsteps
                                      clear hJi1
                                      by_cases hnm0 : e.1 = 0#64
                                      · rcases hKeepL with ⟨_, hml⟩
                                        have hgo := hAfterNm stL exL ml hpL
                                          (by rw [hnm0, bagOfOpt_zero, bagAdd_empty_left] at hml
                                              unfold Fmv sfModeVSpecMem; framecalc using hml)
                                        clear hAfterNm hml; rw [hnm0] at hEnt; sym => fsteps
                                      · sym => fsteps; ftactic =>
                                          rcases hKeepL with ⟨_, hml⟩; clear hEnt
                                          rw [bagOfOpt_ne_zero hnm0, bag_opt_dec_reassoc] at hml
                                          refine sf_wp_call_m hDec (lkDecObjSpec_mono M) ?_
                                            (fun _ _ h => h)
                                          refine ⟨stL, bagAdd exL (bagAdd (bagOfOpt e.2.1)
                                              (bagAdd bTail rest)),
                                            Fmv ⋆ univPinArrayMem pins pes ⋆
                                            M.rawSlack pins (np.toNat * 32) t ⋆ R,
                                            by unfold Fmv sfModeVSpecMem; framecalc using hml,
                                            fun _ stA exA mA hpA hmA => ?_⟩
                                          rw [bag_opt_dec_merge] at hmA
                                          have hgo := hAfterNm stA (bagAdd exA exL) mA
                                            (hpL.trans (DecodeModel.PreservesRoots.of_add_right
                                              (DecodeModel.PreservesRoots.of_add_right
                                                (DecodeModel.PreservesRoots.of_add_right hpA))))
                                            (by framecalc using hmA)
                                          clear hAfterNm; sym => fsteps
                                  · have hult : i.ult np = false := by simp [BitVec.ult, hilt]
                                    have hnil : pes.drop i.toNat = [] :=
                                      List.drop_eq_nil_of_le (by omega)
                                    rw [hnil] at hml
                                    simp only [List.map_nil, bagOfPins, bagAdd_empty_left] at hml
                                    clear ih
                                    have hreg := univPinArrayMem_to_region (base := pins)
                                      (xs := pes) (by omega)
                                      (R := M.inv rt stL (bagAdd exL rest) ⋆
                                        sfModeVSpecMem mv rsl ev ro pm cw cs pins np en pad ⋆
                                        M.rawSlack pins (np.toNat * 32) t ⋆ R)
                                      (m := ml) (by unfold sfModeVSpecMem; framecalc using hml)
                                    rw [hlenP] at hreg
                                    sym => fsteps; ftactic =>
                                      refine sf_wp_call_m hFree (mheapFreeObjSpec_mono M) ?_
                                        (fun _ _ h => h)
                                      refine ⟨stL, bagAdd exL rest, np.toNat * 32, t, Fmv ⋆ R,
                                        hpL.2 pins _ t (hp6.2 pins _ t hliveP),
                                        by unfold Fmv; framecalc using hreg,
                                        fun stF mF hpF hmF => ?_⟩
                                      have hpAll : M.PreservesRootsExcept st stF rest pins :=
                                        ⟨fun q v hq hd => hpF.1 q v (bagAdd_pos_right hq)
                                          (hpL.1 q v hq (hp6.1 q v hq hd)),
                                         fun p sz tk hne hl =>
                                           hpF.2 p sz tk hne (hpL.2 p sz tk (hp6.2 p sz tk hl))⟩
                                      have hgo := hZero stF exL mF
                                        (by rw [ite_eq_right hp0]; exact hpAll)
                                        (by framecalc using hmF)
                                      clear hZero; sym => fsteps
                          clear hJ6
                          by_cases hcs0 : cs = 0#64
                          · have hgo := hGo6 st5 ex5 m5 hp5
                              (by dsimp only [b5] at hm5
                                  rw [hcs0, bagOfOpt_zero, bagAdd_empty_left] at hm5
                                  unfold Fmv sfModeVSpecMem; framecalc using hm5)
                            clear hGo6; subst hcs0; sym => fsteps
                          · sym => fsteps; ftactic =>
                              dsimp only [b5] at hm5
                              rw [bagOfOpt_ne_zero hcs0, bag_opt_dec_reassoc] at hm5
                              refine sf_wp_call_m hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                              refine ⟨st5, bagAdd ex5 (bagAdd bPins rest), Fmv ⋆ Fpin,
                                by unfold Fmv sfModeVSpecMem; framecalc using hm5,
                                fun _ st6 ex6 m6 hp6 hm6 => ?_⟩
                              rw [bag_opt_dec_merge] at hm6
                              have hgo := hGo6 st6 (bagAdd ex6 ex5) m6
                                (hp5.trans (DecodeModel.PreservesRoots.of_add_right
                                  (DecodeModel.PreservesRoots.of_add_right hp6)))
                                (by framecalc using hm6)
                              clear hGo6; sym => fsteps
                      clear hJ5
                      by_cases hcw0 : cw = 0#64
                      · have hgo := hGo5 st4 ex4 m4 hp4
                          (by dsimp only [b4] at hm4
                              rw [hcw0, bagOfOpt_zero, bagAdd_empty_left] at hm4
                              unfold Fmv sfModeVSpecMem; framecalc using hm4)
                        clear hGo5; subst hcw0; sym => fsteps
                      · sym => fsteps; ftactic =>
                          dsimp only [b4] at hm4
                          rw [bagOfOpt_ne_zero hcw0] at hm4
                          have hsw : bagAdd ex4 (bagAdd (bagSingle cw) b5) =
                              bagAdd (bagSingle cw) (bagAdd ex4 b5) := by
                            funext q; dsimp only [bagAdd]; omega
                          rw [hsw] at hm4
                          refine sf_wp_call_m hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                          refine ⟨st4, bagAdd ex4 b5, Fmv ⋆ Fpin,
                            by unfold Fmv sfModeVSpecMem; framecalc using hm4,
                            fun _ st5 ex5 m5 hp5 hm5 => ?_⟩
                          have hmg : bagAdd ex5 (bagAdd ex4 b5) = bagAdd (bagAdd ex5 ex4) b5 :=
                            (bagAdd_assoc ex5 ex4 b5).symm
                          rw [hmg] at hm5
                          have hgo := hGo5 st5 (bagAdd ex5 ex4) m5
                            (hp4.trans (DecodeModel.PreservesRoots.of_add_right
                              (DecodeModel.PreservesRoots.of_add_right
                                (DecodeModel.PreservesRoots.of_add_right hp5))))
                            (by framecalc using hm5)
                          clear hGo5; sym => fsteps
                  clear hJ4
                  by_cases hpm0 : pm = 0#64
                  · have hgo := hGo4 st3 ex3 m3 hp3
                      (by dsimp only [b3] at hm3
                          rw [hpm0, bagOfOpt_zero, bagAdd_empty_left] at hm3
                          unfold Fmv sfModeVSpecMem; framecalc using hm3)
                    clear hGo4; subst hpm0; sym => fsteps
                  · sym => fsteps; ftactic =>
                      dsimp only [b3] at hm3
                      rw [bagOfOpt_ne_zero hpm0] at hm3
                      have hsw : bagAdd ex3 (bagAdd (bagSingle pm) b4) =
                          bagAdd (bagSingle pm) (bagAdd ex3 b4) := by
                        funext q; dsimp only [bagAdd]; omega
                      rw [hsw] at hm3
                      refine sf_wp_call_m hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                      refine ⟨st3, bagAdd ex3 b4, Fmv ⋆ Fpin,
                        by unfold Fmv sfModeVSpecMem; framecalc using hm3,
                        fun _ st4 ex4 m4 hp4 hm4 => ?_⟩
                      have hmg : bagAdd ex4 (bagAdd ex3 b4) = bagAdd (bagAdd ex4 ex3) b4 :=
                        (bagAdd_assoc ex4 ex3 b4).symm
                      rw [hmg] at hm4
                      have hgo := hGo4 st4 (bagAdd ex4 ex3) m4
                        (hp3.trans (DecodeModel.PreservesRoots.of_add_right
                          (DecodeModel.PreservesRoots.of_add_right
                            (DecodeModel.PreservesRoots.of_add_right
                              (DecodeModel.PreservesRoots.of_add_right hp4)))))
                        (by framecalc using hm4)
                      clear hGo4; sym => fsteps
              clear hJ3
              by_cases hro0 : ro = 0#64
              · have hgo := hGo3 st2 ex2 m2 hp2
                  (by dsimp only [b2] at hm2
                      rw [hro0, bagOfOpt_zero, bagAdd_empty_left] at hm2
                      unfold Fmv sfModeVSpecMem; framecalc using hm2)
                clear hGo3; subst hro0; sym => fsteps
              · sym => fsteps; ftactic =>
                  dsimp only [b2] at hm2
                  rw [bagOfOpt_ne_zero hro0] at hm2
                  have hsw : bagAdd ex2 (bagAdd (bagSingle ro) b3) =
                      bagAdd (bagSingle ro) (bagAdd ex2 b3) := by
                    funext q; dsimp only [bagAdd]; omega
                  rw [hsw] at hm2
                  refine sf_wp_call_m hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                  refine ⟨st2, bagAdd ex2 b3, Fmv ⋆ Fpin,
                    by unfold Fmv sfModeVSpecMem; framecalc using hm2,
                    fun _ st3 ex3 m3 hp3 hm3 => ?_⟩
                  have hmg : bagAdd ex3 (bagAdd ex2 b3) = bagAdd (bagAdd ex3 ex2) b3 :=
                    (bagAdd_assoc ex3 ex2 b3).symm
                  rw [hmg] at hm3
                  have hgo := hGo3 st3 (bagAdd ex3 ex2) m3
                    (hp2.trans (DecodeModel.PreservesRoots.of_add_right
                      (DecodeModel.PreservesRoots.of_add_right
                        (DecodeModel.PreservesRoots.of_add_right
                          (DecodeModel.PreservesRoots.of_add_right
                            (DecodeModel.PreservesRoots.of_add_right hp3))))))
                    (by framecalc using hm3)
                  clear hGo3; sym => fsteps
          clear hJ2
          by_cases hev0 : ev = 0#64
          · have hgo := hGo2 st1 ex1 m1 hp1
              (by dsimp only [b1] at hm1
                  rw [hev0, bagOfOpt_zero, bagAdd_empty_left] at hm1
                  unfold Fmv sfModeVSpecMem; framecalc using hm1)
            clear hGo2; subst hev0; sym => fsteps
          · sym => fsteps; ftactic =>
              dsimp only [b1] at hm1
              rw [bagOfOpt_ne_zero hev0] at hm1
              have hsw : bagAdd ex1 (bagAdd (bagSingle ev) b2) =
                  bagAdd (bagSingle ev) (bagAdd ex1 b2) := by
                funext q; dsimp only [bagAdd]; omega
              rw [hsw] at hm1
              refine sf_wp_call_m hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
              refine ⟨st1, bagAdd ex1 b2, Fmv ⋆ Fpin,
                by unfold Fmv sfModeVSpecMem; framecalc using hm1,
                fun _ st2 ex2 m2 hp2 hm2 => ?_⟩
              have hmg : bagAdd ex2 (bagAdd ex1 b2) = bagAdd (bagAdd ex2 ex1) b2 :=
                (bagAdd_assoc ex2 ex1 b2).symm
              rw [hmg] at hm2
              have hgo := hGo2 st2 (bagAdd ex2 ex1) m2
                (hp1.trans (DecodeModel.PreservesRoots.of_add_right
                  (DecodeModel.PreservesRoots.of_add_right
                    (DecodeModel.PreservesRoots.of_add_right
                      (DecodeModel.PreservesRoots.of_add_right
                        (DecodeModel.PreservesRoots.of_add_right
                          (DecodeModel.PreservesRoots.of_add_right hp2)))))))
                (by framecalc using hm2)
              clear hGo2; sym => fsteps
      clear hJ1
      by_cases hrsl0 : rsl = 0#64
      · have hgo := hGo1 st bagEmpty m (DecodeModel.PreservesRoots.refl _ _)
          (by rw [hrsl0, bagOfOpt_zero, bagAdd_empty_left] at hmvU
              rw [bagAdd_empty_left]; unfold Fmv sfModeVSpecMem; framecalc using hmvU)
        clear hGo1; subst hrsl0; sym => fsteps
      · sym => fsteps; ftactic =>
          rw [bagOfOpt_ne_zero hrsl0] at hmvU
          refine sf_wp_call_m hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
          refine ⟨st, b1, Fmv ⋆ Fpin, by unfold Fmv sfModeVSpecMem; framecalc using hmvU,
            fun _ st1 ex1 m1 hp1 hm1 => ?_⟩
          have hgo := hGo1 st1 ex1 m1
            (DecodeModel.PreservesRoots.of_add_right
              (DecodeModel.PreservesRoots.of_add_right
                (DecodeModel.PreservesRoots.of_add_right
                  (DecodeModel.PreservesRoots.of_add_right
                    (DecodeModel.PreservesRoots.of_add_right
                      (DecodeModel.PreservesRoots.of_add_right hp1))))))
            (by framecalc using hm1)
          clear hGo1; sym => fsteps

/-! ## 3. Universal `∀ bs` Mode-V `ConstantInfo` Pin Decoder (`lk_sf_dec_pin_one`) -/

/-- Universal `∀ bs : List UInt8` soundness contract for `lk_sf_dec_pin_one(rt, c, tbl, out)`:
decodes ALL 5 `ConstantInfo` pin kinds (`0` thmInfo, `1` defnInfo, `2` inductInfo, `3` ctorInfo,
`5` quotInfo) + invalid kinds + all cursor/bounds/OOM rollback paths; leaves `out` untouched on
failure (`ok = 0#32`)! -/
@[expose] def univDecPinOneSpec (M : DecodeModel) : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, c, tbl, out, ()) m Q _ =>
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (pad : BitVec 32)
      (st : M.St) (np nn lp nl ep ne : BitVec 64)
      (nps eps : List (BitVec 64)) (nvs : Array LkName) (evs : Array LkExpr)
      (oNm oCi oResv : BitVec 64) (oPk oPad : BitVec 32)
      (roots : Bag) (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      nn.toNat * 8 < 2 ^ 64 ∧ ne.toNat * 8 < 2 ^ 64 ∧
      nps.length = nn.toNat ∧ nvs.size = nn.toNat ∧
      eps.length = ne.toNat ∧ evs.size = ne.toNat ∧
      TableDen M st nps nvs LkDecVal.name ∧ TableDen M st eps evs LkDecVal.expr ∧
      (∀ q, 0 < bagOfNzList nps q → 0 < roots q) ∧
      (∀ q, 0 < bagOfNzList eps q → 0 < roots q) ∧
      (M.inv rt st roots ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 ep eps ⋆ univPinEntryMem out oNm oCi oPk oPad oResv ⋆ R) m ∧
      ∀ (ok : BitVec 32) (pos' : Nat) (err' : BitVec 32) (st' : M.St)
        (nm' ci' resv' : BitVec 64) (pk' pad' : BitVec 32) (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
          array64 np nps ⋆ array64 ep eps ⋆ univPinEntryMem out nm' ci' pk' pad' resv' ⋆ R) m' →
        (ok = 0#32 → nm' = oNm ∧ ci' = oCi ∧ pk' = oPk ∧ pad' = oPad ∧ resv' = oResv) →
        (ok ≠ 0#32 → err' = 0#32 ∧ extra = bagAdd (bagSingle nm') (bagSingle ci') ∧
          nm' ≠ 0#64 ∧ ci' ≠ 0#64 ∧ pad' = 0#32 ∧ resv' = 0#64 ∧
          ∃ pM : UnivPinSpec, univDecPinOne nvs evs (bs.drop pos) = some (pM, bs.drop pos') ∧
            M.denName st' nm' pM.name ∧ M.denCinfo st' ci' pM.expected ∧
            pk'.toNat = pM.pinKind) →
        Q (ok, ()) m'

theorem univDecPinOneSpec_mono (M : DecodeModel) : SfSpecMono (univDecPinOneSpec M) := by
  rintro ⟨rt, c, tbl, out, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, oNm, oCi, oResv, oPk, oPad,
     roots, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hk⟩ imp
  exact ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, oNm, oCi, oResv, oPk,
    oPad, roots, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm,
    fun ok pos' err' st' nm' ci' rv' pk' pd' ex m' a b c d e =>
      imp _ _ (hk ok pos' err' st' nm' ci' rv' pk' pd' ex m' a b c d e)⟩


structure PinOneCtx (M : DecodeModel) (rt c tbl out : BitVec 64)
    (m : Mem 64) (Q : Post [i32]) where
  buf : BitVec 64
  bs : List UInt8
  pos : Nat
  pad : BitVec 32
  st : M.St
  np : BitVec 64
  nn : BitVec 64
  lp : BitVec 64
  nl : BitVec 64
  ep : BitVec 64
  ne : BitVec 64
  nps : List (BitVec 64)
  eps : List (BitVec 64)
  nvs : Array LkName
  evs : Array LkExpr
  oNm : BitVec 64
  oCi : BitVec 64
  oResv : BitVec 64
  oPk : BitVec 32
  oPad : BitVec 32
  roots : Bag
  R : Mem 64 → Prop
  hpos : pos ≤ bs.length
  hfit : bs.length < 2 ^ 64
  hfitN : nn.toNat * 8 < 2 ^ 64
  hfitE : ne.toNat * 8 < 2 ^ 64
  hlenN : nps.length = nn.toNat
  hszN : nvs.size = nn.toNat
  hlenE : eps.length = ne.toNat
  hszE : evs.size = ne.toNat
  htdN : TableDen M st nps nvs LkDecVal.name
  htdE : TableDen M st eps evs LkDecVal.expr
  hsubN : ∀ q, 0 < bagOfNzList nps q → 0 < roots q
  hsubE : ∀ q, 0 < bagOfNzList eps q → 0 < roots q
  hm : (M.inv rt st roots ⋆
    sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
    bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
    array64 np nps ⋆ array64 ep eps ⋆ univPinEntryMem out oNm oCi oPk oPad oResv ⋆ R) m
  hk : ∀ (ok : BitVec 32) (pos' : Nat) (err' : BitVec 32) (st' : M.St)
    (nm' ci' resv' : BitVec 64) (pk' pad' : BitVec 32) (extra : Bag) (m' : Mem 64),
    pos' ≤ bs.length → M.PreservesRoots st st' roots →
    (M.inv rt st' (bagAdd extra roots) ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
      bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
      array64 np nps ⋆ array64 ep eps ⋆ univPinEntryMem out nm' ci' pk' pad' resv' ⋆ R) m' →
    (ok = 0#32 → nm' = oNm ∧ ci' = oCi ∧ pk' = oPk ∧ pad' = oPad ∧ resv' = oResv) →
    (ok ≠ 0#32 → err' = 0#32 ∧ extra = bagAdd (bagSingle nm') (bagSingle ci') ∧
      nm' ≠ 0#64 ∧ ci' ≠ 0#64 ∧ pad' = 0#32 ∧ resv' = 0#64 ∧
      ∃ pM : UnivPinSpec, univDecPinOne nvs evs (bs.drop pos) = some (pM, bs.drop pos') ∧
        M.denName st' nm' pM.name ∧ M.denCinfo st' ci' pM.expected ∧ pk'.toNat = pM.pinKind) →
    Q (ok, ()) m'

@[expose] def PinOneCtx.Ftbl {M : DecodeModel} {rt c tbl out m Q}
    (E : PinOneCtx M rt c tbl out m Q) : Mem 64 → Prop :=
  lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆ array64 E.np E.nps ⋆
    array64 E.ep E.eps ⋆ univPinEntryMem out E.oNm E.oCi E.oPk E.oPad E.oResv ⋆ E.R

@[expose] def PinOneCtx.sfCur {M : DecodeModel} {rt c tbl out m Q}
    (E : PinOneCtx M rt c tbl out m Q) (p : Nat) (e : BitVec 32) : Mem 64 → Prop :=
  sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 p) e E.pad ⋆
    bytes E.buf E.bs ⋆ E.Ftbl

theorem PinOneCtx.hfitNp {M : DecodeModel} {rt c tbl out m Q}
    (E : PinOneCtx M rt c tbl out m Q) : E.nps.length * 8 < 2 ^ 64 := by
  rw [E.hlenN]; exact E.hfitN

theorem PinOneCtx.hfitEp {M : DecodeModel} {rt c tbl out m Q}
    (E : PinOneCtx M rt c tbl out m Q) : E.eps.length * 8 < 2 ^ 64 := by
  rw [E.hlenE]; exact E.hfitE

theorem PinOneCtx.fail {M : DecodeModel} {rt c tbl out m Q}
    (E : PinOneCtx M rt c tbl out m Q) {pos' : Nat} {err' : BitVec 32} {st' : M.St}
    {extra : Bag} {m' : Mem 64} (hpos' : pos' ≤ E.bs.length)
    (hp' : M.PreservesRoots E.st st' E.roots)
    (hm' : (M.inv rt st' (bagAdd extra E.roots) ⋆ E.sfCur pos' err') m') : Q (0#32, ()) m' :=
  E.hk 0#32 pos' err' st' E.oNm E.oCi E.oResv E.oPk E.oPad extra m' hpos' hp'
    (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm'; framecalc using hm')
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun h => absurd rfl h)

theorem pin_u32_len_ge {bs : List UInt8} {n : Nat} {rem : List UInt8}
    (h : univDecU32 bs = some (n, rem)) : 4 ≤ bs.length := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp [univDecU32] at h ⊢

@[expose] def pinHasValidCval (nvs : Array LkName) (ne : Nat) (bs : List UInt8) : Prop :=
  ∃ ni lps ti r1 r2 r3,
    univDecU32 bs = some (ni, r1) ∧ ni < nvs.size ∧
    univDecIdxList nvs r1 = some (lps, r2) ∧
    univDecU32 r2 = some (ti, r3) ∧ ti < ne

theorem dec_pin_one_eof_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    {rt c tbl out : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : PinOneCtx M rt c tbl out m Q) (heof : E.bs.length ≤ E.pos) :
    Func.wp Γ lk_sf_dec_pin_one.body (rt, c, tbl, out, ()) m Q X := by
  dsimp [lk_sf_dec_pin_one]; unfold Func.wp lk_sf_dec_pin_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [PinOneCtx.Ftbl]; framecalc using hm0,
    fun _ pos1 err1 m1 hpos1 hm1 herr1 _ => ?_⟩
  have he1 : err1 ≠ 0#32 := fun h0 => by have := (herr1.mp h0).2; omega
  unfold sfCursorMem at hm1; sym => fsteps; ftactic =>
    exact E.fail hpos1 (DecodeModel.PreservesRoots.refl _ _)
      (by rw [bagAdd_empty_left]; dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
          framecalc using hm1)

theorem dec_pin_one_bad_cval_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec M))
    (hB : DecodeBaseSpecs M Γ)
    {rt c tbl out : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : PinOneCtx M rt c tbl out m Q) (hlt : E.pos < E.bs.length)
    (hnot : ¬ pinHasValidCval E.nvs E.ne.toNat (E.bs.drop (E.pos + 1))) :
    Func.wp Γ lk_sf_dec_pin_one.body (rt, c, tbl, out, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN; have hlenE := E.hlenE; have hszE := E.hszE
  dsimp [lk_sf_dec_pin_one]; unfold Func.wp lk_sf_dec_pin_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [PinOneCtx.Ftbl]; framecalc using hm0,
    fun pk pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩; subst he1
  obtain ⟨hpos1Eq, _⟩ := hu8 rfl
  unfold sfCursorMem at hm1; sym => fsteps; ftactic =>
    refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
    refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
      by unfold sfCursorMem; framecalc using hm1, fun ni32 pos2 err2 m2 hpos2 hm2 herr2 hu1 => ?_⟩
    clear hm1; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
    let ni : BitVec 64 := ni32.setWidth 64
    have hniNat : ni.toNat = ni32.toNat := bv64_setWidth32_toNat ni32
    unfold sfCursorMem at hm2
    obtain ⟨R2, hm2Chk⟩ : ∃ R2, (cell (t := i32) (c + 24#64) err2 ⋆
        cell64 (tbl + 8#64) E.nn ⋆ R2) m2 := by
      dsimp only [PinOneCtx.Ftbl] at hm2; unfold lkSfDecTablesMem at hm2
      exact ⟨_, by framecalc using hm2⟩
    have hKeep2 : ∃ _ : Unit, _ := ⟨(), hm2⟩; clear hm2
    by_cases hbad1 : err2 ≠ 0#32 ∨ E.nn.ule ni = true
    · have hKeepChk : ∃ _ : Unit, _ := ⟨(), hm2Chk⟩; clear hm2Chk
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
        have hFail : _J () m2 := by
          rcases hKeep2 with ⟨_, hm2⟩; clear hKeepChk; apply hJ; sym => fsteps; ftactic =>
            exact E.fail hpos2 (DecodeModel.PreservesRoots.refl _ _)
              (by rw [bagAdd_empty_left]; dsimp only [PinOneCtx.sfCur]
                  unfold sfCursorMem; framecalc)
        clear hJ hKeep2; rcases hKeepChk with ⟨_, hm2Chk⟩
        by_cases he2 : err2 ≠ 0#32; · sym => fsteps
        have he20 : err2 = 0#32 := Classical.not_not.mp he2; subst he20
        have h1 : E.nn.ule ni = true := by rcases hbad1 with h | h; exact absurd rfl h; exact h
        sym => fsteps
    · have ⟨he2n, h1n⟩ := not_or.mp hbad1
      have he20 : err2 = 0#32 := Classical.not_not.mp he2n; subst he20
      have h1f := Bool.eq_false_iff.mpr h1n
      have ⟨_, hu1Eq⟩ := hu1 rfl
      have hniLt : ni.toNat < E.nps.length := by have := bv64_lt_of_ule_false h1f; omega
      rcases hKeep2 with ⟨_, hm2⟩; clear hm2Chk
      obtain ⟨Rnp, hm2Np⟩ : ∃ Rnp, (cell (t := i32) (c + 24#64) 0#32 ⋆
          cell64 tbl E.np ⋆ cell64 (tbl + 8#64) E.nn ⋆ Rnp) m2 := by
        dsimp only [PinOneCtx.Ftbl] at hm2; unfold lkSfDecTablesMem at hm2
        exact ⟨_, by framecalc using hm2⟩
      have hKeep2b : ∃ _ : Unit, _ := ⟨(), hm2⟩
      have hKeepNp : ∃ _ : Unit, _ := ⟨(), hm2Np⟩; clear hm2 hm2Np
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩; rcases hKeepNp with ⟨_, hm2Np⟩
        sym => fsteps; ftactic =>
          rcases hKeep2b with ⟨_, hm2⟩; clear hm2Np
          refine sf_wp_call_m hIdx (univDecIdxListSpec_mono M) ?_ (fun _ _ h => h)
          refine ⟨LkName, LkDecVal.name, LkDecVal.nameList, E.buf, E.bs, pos2, 0#32, E.pad,
            E.st, E.nps, E.nvs, E.roots,
            lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆ array64 E.ep E.eps ⋆
              univPinEntryMem out E.oNm E.oCi E.oPk E.oPad E.oResv ⋆ E.R,
            LkDecScalarVal.nameListNil, LkDecListConsStep.name, hpos2, E.hfit, E.hlenN, by omega,
            E.hfitN, E.htdN, E.hsubN,
            by dsimp only [PinOneCtx.Ftbl] at hm2; unfold sfCursorMem; framecalc using hm2,
            fun lps pos3 err3 st3 ex3 m3 hpos3 hp3 hm3 hlpsOk => ?_⟩
          clear hm2
          by_cases hlps0 : lps = 0#64
          · subst hlps0; sym => fsteps; ftactic =>
              exact E.fail hpos3 hp3
                (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl]; framecalc using hm3)
          · obtain ⟨_, he30, hex3, lpsM, hlpsDec, _⟩ := hlpsOk hlps0
            subst he30; subst hex3; sym => fsteps; ftactic =>
              refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
              refine ⟨E.buf, E.bs, pos3, 0#32, E.pad,
                M.inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆ E.Ftbl, hpos3, E.hfit,
                by dsimp only [PinOneCtx.Ftbl]; framecalc using hm3,
                fun ti32 pos4 err4 m4 hpos4 hm4 herr4 hu2 => ?_⟩
              clear hm3; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
              let ti : BitVec 64 := ti32.setWidth 64
              have htiNat : ti.toNat = ti32.toNat := bv64_setWidth32_toNat ti32
              have hbad2 : err4 ≠ 0#32 ∨ E.ne.ule ti = true :=
                Classical.byContradiction fun hok => by
                  have ⟨he4n, h2n⟩ := not_or.mp hok
                  have he40 : err4 = 0#32 := Classical.not_not.mp he4n
                  have ⟨_, hu2Eq⟩ := hu2 he40
                  have h2f := Bool.eq_false_iff.mpr h2n
                  have htiLt : ti.toNat < E.ne.toNat := bv64_lt_of_ule_false h2f
                  rw [hpos1Eq] at hu1Eq
                  exact hnot ⟨ni32.toNat, lpsM, ti32.toNat, _, _, _, hu1Eq, by omega,
                    hlpsDec, hu2Eq, by omega⟩
              unfold sfCursorMem at hm4
              obtain ⟨R4, hm4Chk⟩ : ∃ R4, (cell (t := i32) (c + 24#64) err4 ⋆
                  cell64 (tbl + 40#64) E.ne ⋆ R4) m4 := by
                dsimp only [PinOneCtx.Ftbl] at hm4; unfold lkSfDecTablesMem at hm4
                exact ⟨_, by framecalc using hm4⟩
              have hKeep4 : ∃ _ : Unit, _ := ⟨(), hm4⟩
              have hKeep4C : ∃ _ : Unit, _ := ⟨(), hm4Chk⟩; clear hm4 hm4Chk
              sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; dsimp only [Blocks.get] at hJ2
                have hFail2 : _J2 () m4 := by
                  rcases hKeep4 with ⟨_, hm4⟩; clear hKeep4C; apply hJ2; sym => fsteps; ftactic =>
                    refine sf_wp_call_m hB.hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                    refine ⟨st3, E.roots, E.sfCur pos4 err4,
                      by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc using hm4,
                      fun _ stD exD mD hpD hmD => ?_⟩
                    dsimp only [PinOneCtx.sfCur] at hmD; unfold sfCursorMem at hmD
                    sym => fsteps; ftactic =>
                      exact E.fail hpos4 (hp3.trans hpD)
                        (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc)
                clear hJ2 hKeep4; rcases hKeep4C with ⟨_, hm4Chk⟩
                by_cases he4 : err4 ≠ 0#32; · sym => fsteps
                have he40 : err4 = 0#32 := Classical.not_not.mp he4; subst he40
                have h2 : E.ne.ule ti = true := by
                  rcases hbad2 with h | h; exact absurd rfl h; exact h
                sym => fsteps

theorem nat_u64_opt_cps {M : DecodeModel} {Γ : Env}
    (hNat : Γ.Has "lk_nat_from_u64" (lkNatFromU64ObjSpec M))
    {rt v : BitVec 64} {st : M.St} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {hint : InlineHint} {k : Tup Val [i64] → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} (hm : (M.inv rt st rest ⋆ F) m)
    (hK : ∀ (r : BitVec 64) (st' : M.St) (ex : Bag) (m' : Mem 64),
      M.PreservesRoots st st' rest → (r ≠ 0#64 → ex = bagEmpty ∧ M.denNat st' r v.toNat) →
      (M.inv rt st' (bagAdd (bagOfOpt r) (bagAdd ex rest)) ⋆ F) m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) (hint := hint) "lk_nat_from_u64"
      (Arg.var rt, Arg.var v, ()) k) m := by
  refine sf_wp_call_m hNat (lkNatFromU64ObjSpec_mono M) ?_ (fun _ _ h => h)
  refine ⟨st, rest, F, hm,
    fun stO exO mO hpO hmO => hK 0#64 stO exO mO hpO (fun h => absurd rfl h)
      (by rw [bagOfOpt_zero, bagAdd_empty_left]; exact hmO),
    fun r st1 m1 hrNe hp1 hden hm1 => hK r st1 bagEmpty m1 hp1 (fun _ => ⟨rfl, hden⟩)
      (by rw [bagOfOpt_ne_zero hrNe, bagAdd_empty_left]; exact hm1)⟩

theorem dec_pin_finish_cval_prefix {nvs : Array LkName} {evs : Array LkExpr}
    {bs : List UInt8} {pos pos1 pos2 pos3 pos4 : Nat} {pk ni32 ti32 : BitVec 32}
    {lpsM : List LkName} {ni ti : BitVec 64}
    (hniNat : ni.toNat = ni32.toNat) (htiNat : ti.toNat = ti32.toNat)
    (hniSz : ni.toNat < nvs.size) (htiSz : ti.toNat < evs.size)
    (hu8 : univDecU8 (bs.drop pos) = some (pk.toNat, bs.drop pos1))
    (hu1 : univDecU32 (bs.drop pos1) = some (ni32.toNat, bs.drop pos2))
    (hlps : univDecIdxList nvs (bs.drop pos2) = some (lpsM, bs.drop pos3))
    (hu2 : univDecU32 (bs.drop pos3) = some (ti32.toNat, bs.drop pos4)) :
    univDecPinOne nvs evs (bs.drop pos) =
      (let cv : LkConstantVal :=
         { name := nvs[ni.toNat]'hniSz, levelParams := lpsM, type := evs[ti.toNat]'htiSz }
       let nm := nvs[ni.toNat]'hniSz
       if pk.toNat == 0 then
         (univDecU32 (bs.drop pos4)).bind fun (vi, bs5) =>
           (evs[vi]?).bind fun val =>
             some ({ name := nm, expected := .thmInfo ⟨cv, val, []⟩, pinKind := pk.toNat }, bs5)
       else if pk.toNat == 1 then
         (univDecU32 (bs.drop pos4)).bind fun (vi, bs5) =>
           (evs[vi]?).bind fun val =>
             (univDecHints bs5).bind fun (hints, bs6) =>
               (univDecU8 bs6).bind fun (saf, bs7) =>
                 let dv : LkDefinitionVal := ⟨cv, val, hints, univDecSafetyClamp saf, []⟩
                 some ({ name := nm, expected := .defnInfo dv, pinKind := pk.toNat }, bs7)
       else if pk.toNat == 2 then
         (univDecU64 (bs.drop pos4)).bind fun (np, bs5) =>
           (univDecU64 bs5).bind fun (nidx, bs6) =>
             (univDecIdxList nvs bs6).bind fun (all, bs7) =>
               (univDecIdxList nvs bs7).bind fun (cts, bs8) =>
                 (univDecU64 bs8).bind fun (nn, bs9) =>
                   (univDecU8 bs9).bind fun (fl, bs10) =>
                     let iv : LkInductiveVal :=
                       { toConstantVal := cv, numParams := np, numIndices := nidx
                       , all := all, ctors := cts, numNested := nn
                       , isRec := (fl &&& 1) != 0, isUnsafe := (fl &&& 2) != 0
                       , isImpredicative := (fl &&& 4) != 0, isK := (fl &&& 8) != 0
                       , hasProjections := (fl &&& 16) != 0, hasEta := (fl &&& 32) != 0
                       , hasLargeElim := (fl &&& 64) != 0, isReflexive := false }
                     some ({ name := nm, expected := .inductInfo iv, pinKind := pk.toNat }, bs10)
       else if pk.toNat == 3 then
         (univDecU32 (bs.drop pos4)).bind fun (indI, bs5) =>
           (univDecU64 bs5).bind fun (cidx, bs6) =>
             (univDecU64 bs6).bind fun (np, bs7) =>
               (univDecU64 bs7).bind fun (nf, bs8) =>
                 (univDecU8 bs8).bind fun (iu, bs9) =>
                   (nvs[indI]?).bind fun indNm =>
                     let cv' : LkConstructorVal := ⟨cv, indNm, cidx, np, nf, iu != 0⟩
                     some ({ name := nm, expected := .ctorInfo cv', pinKind := pk.toNat }, bs9)
       else if pk.toNat == 5 then
         (univDecU8 (bs.drop pos4)).bind fun (qk, bs5) =>
           some ({ name := nm, expected := .quotInfo ⟨cv, univDecQuotKindClamp qk⟩
                 , pinKind := pk.toNat }, bs5)
       else none) := by
  dsimp only [univDecPinOne, bind, Option.bind]
  rw [hu8]; dsimp only; rw [hu1]; dsimp only
  rw [← hniNat, Array.getElem?_eq_getElem hniSz]; dsimp only
  rw [hlps]; dsimp only; rw [hu2]; dsimp only
  rw [← htiNat, Array.getElem?_eq_getElem htiSz]

theorem dec_pin_one_0_5_inv_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec M))
    (hMV : DecodeModeVSpecs M Γ)
    {rt c tbl out : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : PinOneCtx M rt c tbl out m Q) (hlt : E.pos < E.bs.length)
    (hcvOk : pinHasValidCval E.nvs E.ne.toNat (E.bs.drop (E.pos + 1)))
    (hpk : let t := (E.bs[E.pos]'hlt).toBitVec.setWidth 32
      t ≠ 1#32 ∧ t ≠ 2#32 ∧ t ≠ 3#32) :
    Func.wp Γ lk_sf_dec_pin_one.body (rt, c, tbl, out, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN; have hlenE := E.hlenE; have hszE := E.hszE
  rcases hcvOk with ⟨niM, lpsM0, tiM, r1, r2, r3, hd1, hniM, hdlps, hd2, htiM⟩
  have hlen1 := pin_u32_len_ge hd1; have hlen2 := pin_u32_len_ge hd2
  dsimp [lk_sf_dec_pin_one]; unfold Func.wp lk_sf_dec_pin_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [PinOneCtx.Ftbl]; framecalc using hm0,
    fun pk pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩; subst he1
  obtain ⟨hpos1Eq, hu8Eq⟩ := hu8 rfl
  have hpkEq : pk = (E.bs[E.pos]'hlt).toBitVec.setWidth 32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  rw [← hpkEq] at hpk; rcases hpk with ⟨hne1, hne2, hne3⟩
  have hpos1Ge : pos1 + 4 ≤ E.bs.length := by rw [hpos1Eq]; simp at hlen1; omega
  unfold sfCursorMem at hm1; sym => fsteps; ftactic =>
    refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
    refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
      by unfold sfCursorMem; framecalc using hm1, fun ni32 pos2 err2 m2 hpos2 hm2 herr2 hu1 => ?_⟩
    clear hm1; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
    have he2 : err2 = 0#32 := herr2.mpr ⟨rfl, hpos1Ge⟩; subst he2
    obtain ⟨_, hu1Eq⟩ := hu1 rfl
    rw [hpos1Eq] at hu1Eq; rw [hu1Eq] at hd1
    rcases Prod.mk.inj (Option.some.inj hd1) with ⟨hniEq, hr1Eq⟩
    rw [← hpos1Eq] at hu1Eq
    let ni : BitVec 64 := ni32.setWidth 64
    have hniNat : ni.toNat = ni32.toNat := bv64_setWidth32_toNat ni32
    have hniLt : ni.toNat < E.nps.length := by omega
    have hniSz : ni.toNat < E.nvs.size := by omega
    have h1f : E.nn.ule ni = false := by unfold BitVec.ule; exact decide_eq_false (by omega)
    unfold sfCursorMem at hm2
    obtain ⟨Rnp, hm2Np⟩ : ∃ Rnp, (cell (t := i32) (c + 24#64) 0#32 ⋆
        cell64 tbl E.np ⋆ cell64 (tbl + 8#64) E.nn ⋆ Rnp) m2 := by
      dsimp only [PinOneCtx.Ftbl] at hm2; unfold lkSfDecTablesMem at hm2
      exact ⟨_, by framecalc using hm2⟩
    have hKeep2 : ∃ _ : Unit, _ := ⟨(), hm2⟩; have hKeepNp : ∃ _ : Unit, _ := ⟨(), hm2Np⟩
    clear hm2 hm2Np; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩; rcases hKeepNp with ⟨_, hm2Np⟩; sym => fsteps; ftactic =>
        rcases hKeep2 with ⟨_, hm2⟩; clear hm2Np
        refine sf_wp_call_m hIdx (univDecIdxListSpec_mono M) ?_ (fun _ _ h => h)
        refine ⟨LkName, LkDecVal.name, LkDecVal.nameList, E.buf, E.bs, pos2, 0#32, E.pad,
          E.st, E.nps, E.nvs, E.roots,
          lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆ array64 E.ep E.eps ⋆
            univPinEntryMem out E.oNm E.oCi E.oPk E.oPad E.oResv ⋆ E.R,
          LkDecScalarVal.nameListNil, LkDecListConsStep.name, hpos2, E.hfit, E.hlenN, by omega,
          E.hfitN, E.htdN, E.hsubN,
          by dsimp only [PinOneCtx.Ftbl] at hm2; unfold sfCursorMem; framecalc using hm2,
          fun lps pos3 err3 st3 ex3 m3 hpos3 hp3 hm3 hlpsOk => ?_⟩
        clear hm2
        by_cases hlps0 : lps = 0#64
        · subst hlps0; sym => fsteps; ftactic =>
            exact E.fail hpos3 hp3
              (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl]; framecalc using hm3)
        · obtain ⟨_, he30, hex3, lpsM, hlpsDec, hdenLps⟩ := hlpsOk hlps0
          subst he30; subst hex3
          rw [← hr1Eq, hlpsDec] at hdlps
          rcases Prod.mk.inj (Option.some.inj hdlps) with ⟨_, hr2Eq⟩
          have hpos3Ge : pos3 + 4 ≤ E.bs.length := by rw [← hr2Eq] at hlen2; simp at hlen2; omega
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
            refine ⟨E.buf, E.bs, pos3, 0#32, E.pad,
              M.inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆ E.Ftbl, hpos3, E.hfit,
              by dsimp only [PinOneCtx.Ftbl]; framecalc using hm3,
              fun ti32 pos4 err4 m4 hpos4 hm4 herr4 hu2 => ?_⟩
            clear hm3; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
            have he4 : err4 = 0#32 := herr4.mpr ⟨rfl, hpos3Ge⟩; subst he4
            obtain ⟨_, hu2Eq⟩ := hu2 rfl
            rw [← hr2Eq, hu2Eq] at hd2
            rcases Prod.mk.inj (Option.some.inj hd2) with ⟨htiEq, _⟩
            let ti : BitVec 64 := ti32.setWidth 64
            have htiNat : ti.toNat = ti32.toNat := bv64_setWidth32_toNat ti32
            have htiLt : ti.toNat < E.eps.length := by omega
            have htiSz : ti.toNat < E.evs.size := by omega
            have h2f : E.ne.ule ti = false := by unfold BitVec.ule; exact decide_eq_false (by omega)
            have hdenN0 := E.htdN.2.1 ni.toNat hniSz hniLt
            have hdenE0 := E.htdE.2.1 ti.toNat htiSz htiLt
            have hnmPosR : 0 < E.roots (E.nps[ni.toNat]'hniLt) :=
              E.hsubN _ (bagOfNzList_pos_of_getElem hniLt (M.den_ne_zero E.st _ _ hdenN0))
            have htyPosR : 0 < E.roots (E.eps[ti.toNat]'htiLt) :=
              E.hsubE _ (bagOfNzList_pos_of_getElem htiLt (M.den_ne_zero E.st _ _ hdenE0))
            unfold sfCursorMem at hm4
            obtain ⟨Rchk4, hm4Chk⟩ : ∃ Rchk4, (cell (t := i32) (c + 24#64) 0#32 ⋆
                cell64 (tbl + 40#64) E.ne ⋆ cell64 tbl E.np ⋆
                cell64 (E.np + ni * 8#64) (E.nps[ni.toNat]'hniLt) ⋆ Rchk4) m4 := by
              have h1 := univ_array64_cell_at hniLt (Nat.le_of_lt E.hfitNp)
                (R := M.inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆ cell64 c E.buf ⋆
                  cell64 (c + 8#64) (BitVec.ofNat 64 E.bs.length) ⋆
                  cell64 (c + 16#64) (BitVec.ofNat 64 pos4) ⋆ cell (t := i32) (c + 24#64) 0#32 ⋆
                  cell (t := i32) (c + 28#64) E.pad ⋆ bytes E.buf E.bs ⋆
                  lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆ array64 E.ep E.eps ⋆
                  univPinEntryMem out E.oNm E.oCi E.oPk E.oPad E.oResv ⋆ E.R)
                (m := m4) (by dsimp only [PinOneCtx.Ftbl] at hm4; framecalc using hm4)
              rw [← sfBv64MulEq ni 8 (by decide) (by have := E.hfitN; omega)] at h1
              unfold lkSfDecTablesMem at h1; exact ⟨_, by framecalc using h1⟩
            have hKeep4 : ∃ _ : Unit, (M.inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆
                E.sfCur pos4 0#32) m4 :=
              ⟨(), by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc using hm4⟩
            have hKeep4C : ∃ _ : Unit, _ := ⟨(), hm4Chk⟩; clear hm4 hm4Chk
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J1, ⟨⟩⟩ ⟨_, _⟩; rcases hKeep4C with ⟨_, hm4Chk⟩; sym => fsteps; ftactic =>
                rcases hKeep4 with ⟨_, hm4⟩; clear hm4Chk
                refine sf_wp_call_m hMV.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                refine ⟨rt, st3, bagAdd (bagSingle lps) E.roots, E.sfCur pos4 0#32,
                  bagAdd_pos_right hnmPosR, hm4, fun st5 m5 hp5 hm5 => ?_⟩
                clear hm4
                obtain ⟨Rt5, hm5Ty⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m5)
                  (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm5; framecalc using hm5)
                have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5; sym => fsteps; ftactic =>
                  rcases hKeep5 with ⟨_, hm5⟩; clear hm5Ty
                  refine sf_wp_call_m hMV.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                  refine ⟨rt, st5, bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                      (bagAdd (bagSingle lps) E.roots), E.sfCur pos4 0#32,
                    bagAdd_pos_right (bagAdd_pos_right htyPosR), hm5, fun st6 m6 hp6 hm6 => ?_⟩
                  clear hm5
                  have hp36 : M.PreservesRoots E.st st6 E.roots :=
                    (hp3.trans (DecodeModel.PreservesRoots.of_add_right hp5)).trans
                      (DecodeModel.PreservesRoots.of_add_right
                        (DecodeModel.PreservesRoots.of_add_right hp6))
                  dsimp only [Arg.val] at hm6
                  have hbagCv : bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                      (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                        (bagAdd (bagSingle lps) E.roots)) =
                      bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                        (bagAdd (bagSingle lps) (bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                          E.roots)) := by funext q; dsimp only [bagAdd]; omega
                  rw [hbagCv] at hm6
                  obtain ⟨Rn6, hm6Nm⟩ := tbl_name_cell_at hniLt E.hfitNp (m := m6)
                    (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm6; framecalc using hm6)
                  obtain ⟨Rt6, hm6Ty⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m6)
                    (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm6; framecalc using hm6)
                  have hKeepT6 : ∃ _ : Unit, _ := ⟨(), hm6Ty⟩
                  have hKeep6 : ∃ _ : Unit, _ := ⟨(), hm6⟩; clear hm6 hm6Ty
                  sym => fsteps; ftactic =>
                    clear hm6Nm; rcases hKeepT6 with ⟨_, hm6Ty⟩; sym => fsteps; ftactic =>
                      rcases hKeep6 with ⟨_, hm6⟩; clear hm6Ty
                      let cvM : LkConstantVal :=
                        { name := E.nvs[ni.toNat]'hniSz, levelParams := lpsM
                        , type := E.evs[ti.toNat]'htiSz }
                      refine sf_wp_call_m hMV.hCvalMk (lkCtor3ObjSpec_mono M _) ?_ (fun _ _ h => h)
                      refine ⟨st6, E.roots, .name (E.nvs[ni.toNat]'hniSz), .nameList lpsM,
                        .expr (E.evs[ti.toNat]'htiSz), .cval cvM, E.sfCur pos4 0#32,
                        ⟨_, _, _, rfl, rfl, rfl, rfl⟩,
                        hp6.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                          (hp5.1 _ _ (bagAdd_pos_right hnmPosR) (hp3.1 _ _ hnmPosR hdenN0)),
                        hp6.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
                          (hp5.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenLps),
                        hp6.1 _ _ (bagAdd_pos_right (bagAdd_pos_right htyPosR))
                          (hp5.1 _ _ (bagAdd_pos_right htyPosR) (hp3.1 _ _ htyPosR hdenE0)),
                        hm6,
                        fun stO exO mO hpO hmO => by
                          dsimp only [PinOneCtx.sfCur] at hmO; unfold sfCursorMem at hmO
                          sym => fsteps; ftactic =>
                            exact E.fail hpos4 (hp36.trans hpO)
                              (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc),
                        fun cv st7 m7 hcvNe hp7 hdenCv hm7 => ?_⟩
                      have hp07 : M.PreservesRoots E.st st7 E.roots := hp36.trans hp7
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_Jci, ⟨⟩⟩ ⟨hJci, _⟩; dsimp only [Blocks.get] at hJci
                        have hAfterCi (ci : BitVec 64) (posF : Nat) (stF : M.St) (exF : Bag)
                            (mF : Mem 64) (hposF : posF ≤ E.bs.length)
                            (hpF : M.PreservesRoots E.st stF E.roots)
                            (hmF : (M.inv rt stF (bagAdd exF E.roots) ⋆ E.sfCur posF 0#32) mF)
                            (hOk : ci ≠ 0#64 → exF = bagSingle ci ∧
                              ∃ pM : UnivPinSpec, univDecPinOne E.nvs E.evs (E.bs.drop E.pos) =
                                some (pM, E.bs.drop posF) ∧ pM.name = cvM.name ∧
                                M.denCinfo stF ci pM.expected ∧ pk.toNat = pM.pinKind) :
                            _Jci (ci, ()) mF := by
                          apply hJci; clear hJci
                          by_cases hci0 : ci = 0#64
                          · subst hci0; dsimp only [PinOneCtx.sfCur] at hmF
                            unfold sfCursorMem at hmF
                            sym => fsteps; ftactic =>
                              exact E.fail hposF hpF
                                (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc)
                          · obtain ⟨hexF, pM, hdecP, hnmEq, hdenCi, hpkP⟩ := hOk hci0
                            subst hexF
                            obtain ⟨RnF, hmFNm⟩ := tbl_name_cell_at hniLt E.hfitNp (m := mF)
                              (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hmF
                                  framecalc using hmF)
                            have hKeepF : ∃ _ : Unit, _ := ⟨(), hmF⟩; clear hmF
                            sym => fsteps; ftactic =>
                              rcases hKeepF with ⟨_, hmF⟩; clear hmFNm
                              refine sf_wp_call_m hMV.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                              refine ⟨rt, stF, bagAdd (bagSingle ci) E.roots, E.sfCur posF 0#32,
                                bagAdd_pos_right hnmPosR, hmF, fun st8 m8 hp8 hm8 => ?_⟩
                              clear hmF
                              obtain ⟨Rn8, hm8Nm⟩ := tbl_name_cell_at hniLt E.hfitNp (m := m8)
                                (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm8
                                    framecalc using hm8)
                              have hKeep8 : ∃ _ : Unit, _ := ⟨(), hm8⟩; clear hm8
                              sym => fsteps; ftactic =>
                                rcases hKeep8 with ⟨_, hm8⟩; clear hm8Nm
                                dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm8
                                unfold univPinEntryMem at hm8
                                sym => fsteps; ftactic =>
                                  refine E.hk 1#32 posF 0#32 st8 (E.nps[ni.toNat]'hniLt) ci 0#64
                                    pk 0#32 (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                                      (bagSingle ci)) _ hposF
                                    (hpF.trans (DecodeModel.PreservesRoots.of_add_right hp8))
                                    (by unfold univPinEntryMem
                                        rw [bagAdd_assoc]; framecalc)
                                    (fun h => absurd h (by decide)) fun _ =>
                                    ⟨rfl, rfl, M.den_ne_zero E.st _ _ hdenN0, hci0, rfl, rfl, pM,
                                      hdecP, by rw [hnmEq]
                                                exact hp8.1 _ _ (bagAdd_pos_right hnmPosR)
                                                  (hpF.1 _ _ hnmPosR hdenN0),
                                      hp8.1 _ _ (bagAdd_pos_left (bagSingle_pos ci)) hdenCi, hpkP⟩
                        clear hJci
                        by_cases hpk0 : pk = 0#32
                        · subst hpk0
                          sym => fsteps; ftactic =>
                            refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
                            refine ⟨E.buf, E.bs, pos4, 0#32, E.pad,
                              M.inv rt st7 (bagAdd (bagSingle cv) E.roots) ⋆ E.Ftbl, hpos4, E.hfit,
                              by dsimp only [PinOneCtx.sfCur] at hm7; framecalc using hm7,
                              fun vi32 pos5 err5 m5 hpos5 hm5 herr5 hu3 => ?_⟩
                            clear hm7; apply FC.Head.head_wp_zext rfl (by decide)
                            dsimp only [Arg.val]
                            let vi : BitVec 64 := vi32.setWidth 64
                            have hviNat : vi.toNat = vi32.toNat := bv64_setWidth32_toNat vi32
                            unfold sfCursorMem at hm5
                            obtain ⟨R5, hm5Chk⟩ : ∃ R5, (cell (t := i32) (c + 24#64) err5 ⋆
                                cell64 (tbl + 40#64) E.ne ⋆ R5) m5 := by
                              dsimp only [PinOneCtx.Ftbl] at hm5; unfold lkSfDecTablesMem at hm5
                              exact ⟨_, by framecalc using hm5⟩
                            have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5
                            by_cases hbadV : err5 ≠ 0#32 ∨ E.ne.ule vi = true
                            · clear hAfterCi
                              have hKeep5C : ∃ _ : Unit, _ := ⟨(), hm5Chk⟩; clear hm5Chk
                              sym => fsteps_nogrp; ftactic =>
                                rintro ⟨_Jv, ⟨⟩⟩ ⟨hJv, _⟩; dsimp only [Blocks.get] at hJv
                                have hFailV : _Jv () m5 := by
                                  rcases hKeep5 with ⟨_, hm5⟩; clear hKeep5C; apply hJv
                                  sym => fsteps; ftactic =>
                                    refine sf_wp_call_m hMV.hDec (lkDecObjSpec_mono M) ?_
                                      (fun _ _ h => h)
                                    refine ⟨st7, E.roots, E.sfCur pos5 err5,
                                      by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                         framecalc using hm5,
                                      fun _ stD exD mD hpD hmD => ?_⟩
                                    dsimp only [PinOneCtx.sfCur] at hmD; unfold sfCursorMem at hmD
                                    sym => fsteps; ftactic =>
                                      exact E.fail hpos5 (hp07.trans hpD)
                                        (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                            framecalc)
                                clear hJv hKeep5; rcases hKeep5C with ⟨_, hm5Chk⟩
                                by_cases he5 : err5 ≠ 0#32; · sym => fsteps
                                have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50
                                have h2 : E.ne.ule vi = true := by
                                  rcases hbadV with h | h; exact absurd rfl h; exact h
                                sym => fsteps
                            · have ⟨he5n, h2n⟩ := not_or.mp hbadV
                              have he50 : err5 = 0#32 := Classical.not_not.mp he5n; subst he50
                              have h2f := Bool.eq_false_iff.mpr h2n
                              have ⟨_, hu3Eq⟩ := hu3 rfl
                              have hviLt : vi.toNat < E.eps.length := by
                                have := bv64_lt_of_ule_false h2f; omega
                              have hviSz : vi.toNat < E.evs.size := by omega
                              have hdenV0 := E.htdE.2.1 vi.toNat hviSz hviLt
                              have hvPosR : 0 < E.roots (E.eps[vi.toNat]'hviLt) :=
                                E.hsubE _ (bagOfNzList_pos_of_getElem hviLt
                                  (M.den_ne_zero E.st _ _ hdenV0))
                              rcases hKeep5 with ⟨_, hm5⟩; clear hm5Chk
                              obtain ⟨Rv5, hm5V⟩ : ∃ Rv5, (cell (t := i32) (c + 24#64) 0#32 ⋆
                                  cell64 (tbl + 40#64) E.ne ⋆ cell64 (tbl + 32#64) E.ep ⋆
                                  cell64 (E.ep + vi * 8#64) (E.eps[vi.toNat]'hviLt) ⋆ Rv5) m5 := by
                                have h1 := univ_array64_cell_at hviLt (Nat.le_of_lt E.hfitEp)
                                  (R := M.inv rt st7 (bagAdd (bagSingle cv) E.roots) ⋆
                                    cell64 c E.buf
                                    ⋆ cell64 (c + 8#64) (BitVec.ofNat 64 E.bs.length) ⋆
                                    cell64 (c + 16#64) (BitVec.ofNat 64 pos5) ⋆
                                    cell (t := i32) (c + 24#64) 0#32 ⋆
                                    cell (t := i32) (c + 28#64) E.pad ⋆ bytes E.buf E.bs ⋆
                                    lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆
                                    array64 E.np E.nps ⋆
                                    univPinEntryMem out E.oNm E.oCi E.oPk E.oPad E.oResv ⋆ E.R)
                                  (m := m5)
                                  (by dsimp only [PinOneCtx.Ftbl] at hm5; framecalc using hm5)
                                rw [← sfBv64MulEq vi 8 (by decide)
                                  (by have := E.hfitE; omega)] at h1
                                unfold lkSfDecTablesMem at h1; exact ⟨_, by framecalc using h1⟩
                              have hKeep5b : ∃ _ : Unit, (M.inv rt st7 (bagAdd (bagSingle cv)
                                  E.roots) ⋆ E.sfCur pos5 0#32) m5 :=
                                ⟨(), by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                        framecalc using hm5⟩
                              have hKeepV : ∃ _ : Unit, _ := ⟨(), hm5V⟩; clear hm5 hm5V
                              sym => fsteps_nogrp; ftactic =>
                                rintro ⟨_Jv, ⟨⟩⟩ ⟨_, _⟩; rcases hKeepV with ⟨_, hm5V⟩
                                sym => fsteps; ftactic =>
                                  rcases hKeep5b with ⟨_, hm5⟩; clear hm5V
                                  refine sf_wp_call_m hMV.hInc (lkIncObjSpec_mono M) ?_
                                    (fun _ _ h => h)
                                  refine ⟨rt, st7, bagAdd (bagSingle cv) E.roots, E.sfCur pos5 0#32,
                                    bagAdd_pos_right hvPosR, hm5, fun st8 m8 hp8 hm8 => ?_⟩
                                  clear hm5
                                  obtain ⟨Rv8, hm8V⟩ := tbl_expr_cell_at hviLt E.hfitEp (m := m8)
                                    (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm8
                                        framecalc using hm8)
                                  have hKeep8 : ∃ _ : Unit, _ := ⟨(), hm8⟩; clear hm8
                                  sym => fsteps; ftactic =>
                                    rcases hKeep8 with ⟨_, hm8⟩; clear hm8V
                                    refine sf_wp_call_scalar hMV.hListNil ?_
                                    obtain ⟨st9, hp9, hdenAll, hm9⟩ := M.scalar_intro rt st8
                                      (bagAdd (bagSingle (E.eps[vi.toNat]'hviLt))
                                        (bagAdd (bagSingle cv) E.roots)) 1#64 (.nameList [])
                                      (E.sfCur pos5 0#32) m8 LkDecScalarVal.nameListNil hm8
                                    clear hm8
                                    have hp09 : M.PreservesRoots E.st st9 E.roots :=
                                      (hp07.trans
                                        (DecodeModel.PreservesRoots.of_add_right hp8)).trans
                                        (DecodeModel.PreservesRoots.of_add_right
                                          (DecodeModel.PreservesRoots.of_add_right hp9))
                                    have hbag3 : bagAdd (bagSingle 1#64) (bagAdd (bagSingle
                                        (E.eps[vi.toNat]'hviLt)) (bagAdd (bagSingle cv) E.roots)) =
                                        bagAdd (bagSingle cv) (bagAdd (bagSingle
                                          (E.eps[vi.toNat]'hviLt)) (bagAdd (bagSingle 1#64)
                                            E.roots)) := by
                                      funext q; dsimp only [bagAdd]; omega
                                    rw [hbag3] at hm9
                                    refine sf_wp_call_m hMV.hThmValMk (lkCtor3ObjSpec_mono M _) ?_
                                      (fun _ _ h => h)
                                    refine ⟨st9, E.roots, .cval cvM,
                                      .expr (E.evs[vi.toNat]'hviSz), .nameList [],
                                      .thmVal ⟨cvM, E.evs[vi.toNat]'hviSz, []⟩, E.sfCur pos5 0#32,
                                      ⟨_, _, _, rfl, rfl, rfl, rfl⟩,
                                      hp9.1 _ _ (bagAdd_pos_right (bagAdd_pos_left
                                        (bagSingle_pos _))) (hp8.1 _ _ (bagAdd_pos_left
                                          (bagSingle_pos _)) hdenCv),
                                      hp9.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                                        (hp8.1 _ _ (bagAdd_pos_right hvPosR)
                                          (hp07.1 _ _ hvPosR hdenV0)), hdenAll, hm9,
                                      fun stO exO mO hpO hmO => by
                                        clear hAfterCi; dsimp only [PinOneCtx.sfCur] at hmO
                                        unfold sfCursorMem at hmO; sym => fsteps; ftactic =>
                                          exact E.fail hpos5 (hp09.trans hpO)
                                            (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                                framecalc),
                                      fun tv st10 m10 htvNe hp10 hdenTv hm10 => ?_⟩
                                    sym => fsteps; ftactic =>
                                      refine sf_wp_call_m hMV.hCinfoThm (lkCtor1ObjSpec_mono M _) ?_
                                        (fun _ _ h => h)
                                      refine ⟨st10, E.roots, _,
                                        .cinfo (.thmInfo ⟨cvM, E.evs[vi.toNat]'hviSz, []⟩),
                                        E.sfCur pos5 0#32, ⟨_, rfl, rfl⟩, hdenTv, hm10,
                                        fun stO exO mO hpO hmO => by
                                          have hgo := hAfterCi 0#64 pos5 stO exO mO hpos5
                                            ((hp09.trans hp10).trans hpO) hmO
                                            (fun h => absurd rfl h)
                                          clear hAfterCi; sym => fsteps,
                                        fun ci st11 m11 hciNe hp11 hdenCi hm11 => by
                                          have hgo := hAfterCi ci pos5 st11 (bagSingle ci) m11 hpos5
                                            ((hp09.trans hp10).trans hp11) hm11 fun _ =>
                                            ⟨rfl, ⟨cvM.name, .thmInfo ⟨cvM, E.evs[vi.toNat]'hviSz,
                                              []⟩, 0⟩, ?_, rfl, hdenCi, rfl⟩
                                          · clear hAfterCi; sym => fsteps
                                          · rw [dec_pin_finish_cval_prefix hniNat htiNat hniSz htiSz
                                              hu8Eq hu1Eq hlpsDec hu2Eq]
                                            dsimp only [Option.bind]; rw [hu3Eq]
                                            dsimp only [Option.bind]
                                            rw [← hviNat, Array.getElem?_eq_getElem hviSz]; rfl⟩
                        · by_cases hpk5 : pk = 5#32
                          · subst hpk5
                            sym => fsteps; ftactic =>
                              refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
                              refine ⟨E.buf, E.bs, pos4, 0#32, E.pad,
                                M.inv rt st7 (bagAdd (bagSingle cv) E.roots) ⋆ E.Ftbl,
                                hpos4, E.hfit,
                                by dsimp only [PinOneCtx.sfCur] at hm7; framecalc using hm7,
                                fun qk pos5 err5 m5 hpos5 hm5 herr5 huq => ?_⟩
                              clear hm7; unfold sfCursorMem at hm5
                              by_cases he5 : err5 ≠ 0#32
                              · clear hAfterCi; sym => fsteps; ftactic =>
                                  refine sf_wp_call_m hMV.hDec (lkDecObjSpec_mono M) ?_
                                    (fun _ _ h => h)
                                  refine ⟨st7, E.roots, E.sfCur pos5 err5,
                                    by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                       framecalc using hm5,
                                    fun _ stD exD mD hpD hmD => ?_⟩
                                  sym => fsteps; ftactic => exact E.fail hpos5 (hp07.trans hpD) hmD
                              · have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50
                                obtain ⟨_, huqEq⟩ := huq rfl
                                sym => fsteps; ftactic =>
                                  refine sf_wp_call_m hMV.hQuotValMk (lkCtor1U32ObjSpec_mono M _) ?_
                                    (fun _ _ h => h)
                                  refine ⟨st7, E.roots, .cval cvM,
                                    .quotVal ⟨cvM, univDecQuotKindClamp qk.toNat⟩,
                                    E.sfCur pos5 0#32, ⟨_, rfl, rfl⟩, hdenCv,
                                    by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                       framecalc using hm5,
                                    fun stO exO mO hpO hmO => by
                                      clear hAfterCi; dsimp only [PinOneCtx.sfCur] at hmO
                                      unfold sfCursorMem at hmO; sym => fsteps; ftactic =>
                                        exact E.fail hpos5 (hp07.trans hpO)
                                          (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                              framecalc),
                                    fun qv st8 m8 hqvNe hp8 hdenQv hm8 => ?_⟩
                                  sym => fsteps; ftactic =>
                                    refine sf_wp_call_m hMV.hCinfoQuot (lkCtor1ObjSpec_mono M _) ?_
                                      (fun _ _ h => h)
                                    refine ⟨st8, E.roots, _,
                                      .cinfo (.quotInfo ⟨cvM, univDecQuotKindClamp qk.toNat⟩),
                                      E.sfCur pos5 0#32, ⟨_, rfl, rfl⟩, hdenQv, hm8,
                                      fun stO exO mO hpO hmO => by
                                        have hgo := hAfterCi 0#64 pos5 stO exO mO hpos5
                                          ((hp07.trans hp8).trans hpO) hmO (fun h => absurd rfl h)
                                        clear hAfterCi; sym => fsteps,
                                      fun ci st9 m9 hciNe hp9 hdenCi hm9 => by
                                        have hgo := hAfterCi ci pos5 st9 (bagSingle ci) m9 hpos5
                                          ((hp07.trans hp8).trans hp9) hm9 fun _ =>
                                          ⟨rfl, ⟨cvM.name, .quotInfo ⟨cvM, univDecQuotKindClamp
                                            qk.toNat⟩, 5⟩, ?_, rfl, hdenCi, rfl⟩
                                        · clear hAfterCi; sym => fsteps
                                        · rw [dec_pin_finish_cval_prefix hniNat htiNat hniSz htiSz
                                            hu8Eq hu1Eq hlpsDec hu2Eq]
                                          dsimp only [Option.bind]; rw [huqEq]; rfl⟩
                          · clear hAfterCi; sym => fsteps; ftactic =>
                              refine sf_wp_call_m hMV.hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                              refine ⟨st7, E.roots, E.sfCur pos4 0#32, hm7,
                                fun _ stD exD mD hpD hmD => ?_⟩
                              dsimp only [PinOneCtx.sfCur] at hmD; unfold sfCursorMem at hmD
                              sym => fsteps; ftactic =>
                                exact E.fail hpos4 (hp07.trans hpD)
                                  (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc)


theorem PinOneCtx.chk_ne_name_cell {M : DecodeModel} {rt c tbl out m Q}
    (E : PinOneCtx M rt c tbl out m Q) {stX : M.St} {bX : Bag} {posX : Nat} {u : BitVec 64}
    {mX : Mem 64} (hu : u.toNat < E.nps.length)
    (hmX : (M.inv rt stX bX ⋆ cell64 c E.buf ⋆
      cell64 (c + 8#64) (BitVec.ofNat 64 E.bs.length) ⋆
      cell64 (c + 16#64) (BitVec.ofNat 64 posX) ⋆ cell (t := i32) (c + 24#64) 0#32 ⋆
      cell (t := i32) (c + 28#64) E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl) mX) :
    ∃ R', (cell (t := i32) (c + 24#64) 0#32 ⋆ cell64 (tbl + 40#64) E.ne ⋆
      cell64 tbl E.np ⋆ cell64 (E.np + u * 8#64) (E.nps[u.toNat]'hu) ⋆ R') mX := by
  have h1 := univ_array64_cell_at hu (Nat.le_of_lt E.hfitNp)
    (R := M.inv rt stX bX ⋆ cell64 c E.buf ⋆ cell64 (c + 8#64) (BitVec.ofNat 64 E.bs.length) ⋆
      cell64 (c + 16#64) (BitVec.ofNat 64 posX) ⋆ cell (t := i32) (c + 24#64) 0#32 ⋆
      cell (t := i32) (c + 28#64) E.pad ⋆ bytes E.buf E.bs ⋆
      lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆ array64 E.ep E.eps ⋆
      univPinEntryMem out E.oNm E.oCi E.oPk E.oPad E.oResv ⋆ E.R)
    (m := mX) (by dsimp only [PinOneCtx.Ftbl] at hmX; framecalc using hmX)
  rw [← sfBv64MulEq u 8 (by decide) (by have := E.hfitN; have := E.hlenN; omega)] at h1
  unfold lkSfDecTablesMem at h1; exact ⟨_, by framecalc using h1⟩

theorem dec_pin_one_1_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec M))
    (hHints : Γ.Has "lk_sf_dec_hints" (univDecHintsSpec M))
    (hMV : DecodeModeVSpecs M Γ)
    {rt c tbl out : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : PinOneCtx M rt c tbl out m Q) (hlt : E.pos < E.bs.length)
    (hcvOk : pinHasValidCval E.nvs E.ne.toNat (E.bs.drop (E.pos + 1)))
    (hpk : (E.bs[E.pos]'hlt).toBitVec.setWidth 32 = 1#32) :
    Func.wp Γ lk_sf_dec_pin_one.body (rt, c, tbl, out, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN; have hlenE := E.hlenE; have hszE := E.hszE
  rcases hcvOk with ⟨niM, lpsM0, tiM, r1, r2, r3, hd1, hniM, hdlps, hd2, htiM⟩
  have hlen1 := pin_u32_len_ge hd1; have hlen2 := pin_u32_len_ge hd2
  dsimp [lk_sf_dec_pin_one]; unfold Func.wp lk_sf_dec_pin_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [PinOneCtx.Ftbl]; framecalc using hm0,
    fun pk pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩; subst he1
  obtain ⟨hpos1Eq, hu8Eq⟩ := hu8 rfl
  have hpkEq : pk = 1#32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    rw [← hpk]; exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  subst hpkEq
  have hpos1Ge : pos1 + 4 ≤ E.bs.length := by rw [hpos1Eq]; simp at hlen1; omega
  unfold sfCursorMem at hm1; sym => fsteps; ftactic =>
    refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
    refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
      by unfold sfCursorMem; framecalc using hm1, fun ni32 pos2 err2 m2 hpos2 hm2 herr2 hu1 => ?_⟩
    clear hm1; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
    have he2 : err2 = 0#32 := herr2.mpr ⟨rfl, hpos1Ge⟩; subst he2
    obtain ⟨_, hu1Eq⟩ := hu1 rfl; rw [hpos1Eq] at hu1Eq; rw [hu1Eq] at hd1
    rcases Prod.mk.inj (Option.some.inj hd1) with ⟨hniEq, hr1Eq⟩; rw [← hpos1Eq] at hu1Eq
    let ni : BitVec 64 := ni32.setWidth 64
    have hniNat : ni.toNat = ni32.toNat := bv64_setWidth32_toNat ni32
    have hniLt : ni.toNat < E.nps.length := by omega
    have hniSz : ni.toNat < E.nvs.size := by omega
    have h1f : E.nn.ule ni = false := by unfold BitVec.ule; exact decide_eq_false (by omega)
    unfold sfCursorMem at hm2
    obtain ⟨Rnp, hm2Np⟩ : ∃ Rnp, (cell (t := i32) (c + 24#64) 0#32 ⋆
        cell64 tbl E.np ⋆ cell64 (tbl + 8#64) E.nn ⋆ Rnp) m2 := by
      dsimp only [PinOneCtx.Ftbl] at hm2; unfold lkSfDecTablesMem at hm2
      exact ⟨_, by framecalc using hm2⟩
    have hKeep2 : ∃ _ : Unit, _ := ⟨(), hm2⟩; have hKeepNp : ∃ _ : Unit, _ := ⟨(), hm2Np⟩
    clear hm2 hm2Np; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩; rcases hKeepNp with ⟨_, hm2Np⟩; sym => fsteps; ftactic =>
        rcases hKeep2 with ⟨_, hm2⟩; clear hm2Np
        refine sf_wp_call_m hIdx (univDecIdxListSpec_mono M) ?_ (fun _ _ h => h)
        refine ⟨LkName, LkDecVal.name, LkDecVal.nameList, E.buf, E.bs, pos2, 0#32, E.pad,
          E.st, E.nps, E.nvs, E.roots,
          lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆ array64 E.ep E.eps ⋆
            univPinEntryMem out E.oNm E.oCi E.oPk E.oPad E.oResv ⋆ E.R,
          LkDecScalarVal.nameListNil, LkDecListConsStep.name, hpos2, E.hfit, E.hlenN, by omega,
          E.hfitN, E.htdN, E.hsubN,
          by dsimp only [PinOneCtx.Ftbl] at hm2; unfold sfCursorMem; framecalc using hm2,
          fun lps pos3 err3 st3 ex3 m3 hpos3 hp3 hm3 hlpsOk => ?_⟩
        clear hm2
        by_cases hlps0 : lps = 0#64
        · subst hlps0; sym => fsteps; ftactic =>
            exact E.fail hpos3 hp3
              (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl]; framecalc using hm3)
        · obtain ⟨_, he30, hex3, lpsM, hlpsDec, hdenLps⟩ := hlpsOk hlps0
          subst he30; subst hex3; rw [← hr1Eq, hlpsDec] at hdlps
          rcases Prod.mk.inj (Option.some.inj hdlps) with ⟨_, hr2Eq⟩
          have hpos3Ge : pos3 + 4 ≤ E.bs.length := by rw [← hr2Eq] at hlen2; simp at hlen2; omega
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
            refine ⟨E.buf, E.bs, pos3, 0#32, E.pad,
              M.inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆ E.Ftbl, hpos3, E.hfit,
              by dsimp only [PinOneCtx.Ftbl]; framecalc using hm3,
              fun ti32 pos4 err4 m4 hpos4 hm4 herr4 hu2 => ?_⟩
            clear hm3; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
            have he4 : err4 = 0#32 := herr4.mpr ⟨rfl, hpos3Ge⟩; subst he4
            obtain ⟨_, hu2Eq⟩ := hu2 rfl; rw [← hr2Eq, hu2Eq] at hd2
            rcases Prod.mk.inj (Option.some.inj hd2) with ⟨htiEq, _⟩
            let ti : BitVec 64 := ti32.setWidth 64
            have htiNat : ti.toNat = ti32.toNat := bv64_setWidth32_toNat ti32
            have htiLt : ti.toNat < E.eps.length := by omega
            have htiSz : ti.toNat < E.evs.size := by omega
            have h2f : E.ne.ule ti = false := by unfold BitVec.ule; exact decide_eq_false (by omega)
            have hdenN0 := E.htdN.2.1 ni.toNat hniSz hniLt
            have hdenE0 := E.htdE.2.1 ti.toNat htiSz htiLt
            have hnmPosR : 0 < E.roots (E.nps[ni.toNat]'hniLt) :=
              E.hsubN _ (bagOfNzList_pos_of_getElem hniLt (M.den_ne_zero E.st _ _ hdenN0))
            have htyPosR : 0 < E.roots (E.eps[ti.toNat]'htiLt) :=
              E.hsubE _ (bagOfNzList_pos_of_getElem htiLt (M.den_ne_zero E.st _ _ hdenE0))
            unfold sfCursorMem at hm4
            obtain ⟨Rchk4, hm4Chk⟩ := E.chk_ne_name_cell (stX := st3)
              (bX := bagAdd (bagSingle lps) E.roots) (posX := pos4) (mX := m4)
              hniLt (by framecalc using hm4)
            have hKeep4 : ∃ _ : Unit, (M.inv rt st3 (bagAdd (bagSingle lps) E.roots) ⋆
                E.sfCur pos4 0#32) m4 :=
              ⟨(), by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc using hm4⟩
            have hKeep4C : ∃ _ : Unit, _ := ⟨(), hm4Chk⟩; clear hm4 hm4Chk
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J1, ⟨⟩⟩ ⟨_, _⟩; rcases hKeep4C with ⟨_, hm4Chk⟩; sym => fsteps; ftactic =>
                rcases hKeep4 with ⟨_, hm4⟩; clear hm4Chk
                refine sf_wp_call_m hMV.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                refine ⟨rt, st3, bagAdd (bagSingle lps) E.roots, E.sfCur pos4 0#32,
                  bagAdd_pos_right hnmPosR, hm4, fun st5 m5 hp5 hm5 => ?_⟩
                clear hm4
                obtain ⟨Rt5, hm5Ty⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m5)
                  (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm5; framecalc using hm5)
                have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5; sym => fsteps; ftactic =>
                  rcases hKeep5 with ⟨_, hm5⟩; clear hm5Ty
                  refine sf_wp_call_m hMV.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                  refine ⟨rt, st5, bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                      (bagAdd (bagSingle lps) E.roots), E.sfCur pos4 0#32,
                    bagAdd_pos_right (bagAdd_pos_right htyPosR), hm5, fun st6 m6 hp6 hm6 => ?_⟩
                  clear hm5
                  have hp36 : M.PreservesRoots E.st st6 E.roots :=
                    (hp3.trans (DecodeModel.PreservesRoots.of_add_right hp5)).trans
                      (DecodeModel.PreservesRoots.of_add_right
                        (DecodeModel.PreservesRoots.of_add_right hp6))
                  dsimp only [Arg.val] at hm6
                  have hbagCv : bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                      (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                        (bagAdd (bagSingle lps) E.roots)) =
                      bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                        (bagAdd (bagSingle lps) (bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                          E.roots)) := by funext q; dsimp only [bagAdd]; omega
                  rw [hbagCv] at hm6
                  obtain ⟨Rn6, hm6Nm⟩ := tbl_name_cell_at hniLt E.hfitNp (m := m6)
                    (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm6; framecalc using hm6)
                  obtain ⟨Rt6, hm6Ty⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m6)
                    (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm6; framecalc using hm6)
                  have hKeepT6 : ∃ _ : Unit, _ := ⟨(), hm6Ty⟩
                  have hKeep6 : ∃ _ : Unit, _ := ⟨(), hm6⟩; clear hm6 hm6Ty
                  sym => fsteps; ftactic =>
                    clear hm6Nm; rcases hKeepT6 with ⟨_, hm6Ty⟩; sym => fsteps; ftactic =>
                      rcases hKeep6 with ⟨_, hm6⟩; clear hm6Ty
                      let cvM : LkConstantVal :=
                        { name := E.nvs[ni.toNat]'hniSz, levelParams := lpsM
                        , type := E.evs[ti.toNat]'htiSz }
                      refine sf_wp_call_m hMV.hCvalMk (lkCtor3ObjSpec_mono M _) ?_ (fun _ _ h => h)
                      refine ⟨st6, E.roots, .name (E.nvs[ni.toNat]'hniSz), .nameList lpsM,
                        .expr (E.evs[ti.toNat]'htiSz), .cval cvM, E.sfCur pos4 0#32,
                        ⟨_, _, _, rfl, rfl, rfl, rfl⟩,
                        hp6.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                          (hp5.1 _ _ (bagAdd_pos_right hnmPosR) (hp3.1 _ _ hnmPosR hdenN0)),
                        hp6.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
                          (hp5.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenLps),
                        hp6.1 _ _ (bagAdd_pos_right (bagAdd_pos_right htyPosR))
                          (hp5.1 _ _ (bagAdd_pos_right htyPosR) (hp3.1 _ _ htyPosR hdenE0)),
                        hm6,
                        fun stO exO mO hpO hmO => by
                          dsimp only [PinOneCtx.sfCur] at hmO; unfold sfCursorMem at hmO
                          sym => fsteps; ftactic =>
                            exact E.fail hpos4 (hp36.trans hpO)
                              (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc),
                        fun cv st7 m7 hcvNe hp7 hdenCv hm7 => ?_⟩
                      have hp07 : M.PreservesRoots E.st st7 E.roots := hp36.trans hp7
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_Jci, ⟨⟩⟩ ⟨hJci, _⟩; dsimp only [Blocks.get] at hJci
                        have hAfterCi (ci : BitVec 64) (posF : Nat) (stF : M.St) (exF : Bag)
                            (mF : Mem 64) (hposF : posF ≤ E.bs.length)
                            (hpF : M.PreservesRoots E.st stF E.roots)
                            (hmF : (M.inv rt stF (bagAdd exF E.roots) ⋆ E.sfCur posF 0#32) mF)
                            (hOk : ci ≠ 0#64 → exF = bagSingle ci ∧
                              ∃ pM : UnivPinSpec, univDecPinOne E.nvs E.evs (E.bs.drop E.pos) =
                                some (pM, E.bs.drop posF) ∧ pM.name = cvM.name ∧
                                M.denCinfo stF ci pM.expected ∧ 1 = pM.pinKind) :
                            _Jci (ci, ()) mF := by
                          apply hJci; clear hJci
                          by_cases hci0 : ci = 0#64
                          · subst hci0; dsimp only [PinOneCtx.sfCur] at hmF
                            unfold sfCursorMem at hmF
                            sym => fsteps; ftactic =>
                              exact E.fail hposF hpF
                                (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem; framecalc)
                          · obtain ⟨hexF, pM, hdecP, hnmEq, hdenCi, hpkP⟩ := hOk hci0
                            subst hexF
                            obtain ⟨RnF, hmFNm⟩ := tbl_name_cell_at hniLt E.hfitNp (m := mF)
                              (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hmF
                                  framecalc using hmF)
                            have hKeepF : ∃ _ : Unit, _ := ⟨(), hmF⟩; clear hmF
                            sym => fsteps; ftactic =>
                              rcases hKeepF with ⟨_, hmF⟩; clear hmFNm
                              refine sf_wp_call_m hMV.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                              refine ⟨rt, stF, bagAdd (bagSingle ci) E.roots, E.sfCur posF 0#32,
                                bagAdd_pos_right hnmPosR, hmF, fun st8 m8 hp8 hm8 => ?_⟩
                              clear hmF
                              obtain ⟨Rn8, hm8Nm⟩ := tbl_name_cell_at hniLt E.hfitNp (m := m8)
                                (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm8
                                    framecalc using hm8)
                              have hKeep8 : ∃ _ : Unit, _ := ⟨(), hm8⟩; clear hm8
                              sym => fsteps; ftactic =>
                                rcases hKeep8 with ⟨_, hm8⟩; clear hm8Nm
                                dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl] at hm8
                                unfold univPinEntryMem at hm8
                                sym => fsteps; ftactic =>
                                  refine E.hk 1#32 posF 0#32 st8 (E.nps[ni.toNat]'hniLt) ci 0#64
                                    1#32 0#32 (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                                      (bagSingle ci)) _ hposF
                                    (hpF.trans (DecodeModel.PreservesRoots.of_add_right hp8))
                                    (by unfold univPinEntryMem; rw [bagAdd_assoc]; framecalc)
                                    (fun h => absurd h (by decide)) fun _ =>
                                    ⟨rfl, rfl, M.den_ne_zero E.st _ _ hdenN0, hci0, rfl, rfl, pM,
                                      hdecP, by rw [hnmEq]
                                                exact hp8.1 _ _ (bagAdd_pos_right hnmPosR)
                                                  (hpF.1 _ _ hnmPosR hdenN0),
                                      hp8.1 _ _ (bagAdd_pos_left (bagSingle_pos ci)) hdenCi, hpkP⟩
                        clear hJci
                        sym => fsteps; ftactic =>
                          refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
                          refine ⟨E.buf, E.bs, pos4, 0#32, E.pad,
                            M.inv rt st7 (bagAdd (bagSingle cv) E.roots) ⋆ E.Ftbl, hpos4, E.hfit,
                            by dsimp only [PinOneCtx.sfCur] at hm7; framecalc using hm7,
                            fun vi32 pos5 err5 m5 hpos5 hm5 herr5 hu3 => ?_⟩
                          clear hm7; apply FC.Head.head_wp_zext rfl (by decide)
                          dsimp only [Arg.val]
                          let vi : BitVec 64 := vi32.setWidth 64
                          have hviNat : vi.toNat = vi32.toNat := bv64_setWidth32_toNat vi32
                          unfold sfCursorMem at hm5
                          obtain ⟨R5, hm5Chk⟩ : ∃ R5, (cell (t := i32) (c + 24#64) err5 ⋆
                              cell64 (tbl + 40#64) E.ne ⋆ R5) m5 := by
                            dsimp only [PinOneCtx.Ftbl] at hm5; unfold lkSfDecTablesMem at hm5
                            exact ⟨_, by framecalc using hm5⟩
                          have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5
                          by_cases hbadV : err5 ≠ 0#32 ∨ E.ne.ule vi = true
                          · clear hAfterCi
                            have hKeep5C : ∃ _ : Unit, _ := ⟨(), hm5Chk⟩; clear hm5Chk
                            sym => fsteps_nogrp; ftactic =>
                              rintro ⟨_Jv, ⟨⟩⟩ ⟨hJv, _⟩; dsimp only [Blocks.get] at hJv
                              have hFailV : _Jv () m5 := by
                                rcases hKeep5 with ⟨_, hm5⟩; clear hKeep5C; apply hJv
                                sym => fsteps; ftactic =>
                                  refine sf_wp_call_m hMV.hDec (lkDecObjSpec_mono M) ?_
                                    (fun _ _ h => h)
                                  refine ⟨st7, E.roots, E.sfCur pos5 err5,
                                    by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                       framecalc using hm5,
                                    fun _ stD exD mD hpD hmD => ?_⟩
                                  dsimp only [PinOneCtx.sfCur] at hmD; unfold sfCursorMem at hmD
                                  sym => fsteps; ftactic =>
                                    exact E.fail hpos5 (hp07.trans hpD)
                                      (by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                          framecalc)
                              clear hJv hKeep5; rcases hKeep5C with ⟨_, hm5Chk⟩
                              by_cases he5 : err5 ≠ 0#32; · sym => fsteps
                              have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50
                              have h2 : E.ne.ule vi = true := by
                                rcases hbadV with h | h; exact absurd rfl h; exact h
                              sym => fsteps
                          · have ⟨he5n, h2n⟩ := not_or.mp hbadV
                            have he50 : err5 = 0#32 := Classical.not_not.mp he5n; subst he50
                            have h2f := Bool.eq_false_iff.mpr h2n
                            have ⟨_, hu3Eq⟩ := hu3 rfl
                            have hviLt : vi.toNat < E.eps.length := by
                              have := bv64_lt_of_ule_false h2f; omega
                            have hviSz : vi.toNat < E.evs.size := by omega
                            have hdenV0 := E.htdE.2.1 vi.toNat hviSz hviLt
                            have hvPosR : 0 < E.roots (E.eps[vi.toNat]'hviLt) :=
                              E.hsubE _ (bagOfNzList_pos_of_getElem hviLt
                                (M.den_ne_zero E.st _ _ hdenV0))
                            have hKeep5C : ∃ _ : Unit, _ := ⟨(), hm5Chk⟩; clear hm5Chk
                            sym => fsteps_nogrp; ftactic =>
                              rintro ⟨_Jv, ⟨⟩⟩ ⟨_, _⟩; rcases hKeep5C with ⟨_, hm5Chk⟩
                              sym => fsteps; ftactic =>
                                rcases hKeep5 with ⟨_, hm5⟩; clear hm5Chk
                                refine sf_wp_call_m hHints (univDecHintsSpec_mono M) ?_
                                  (fun _ _ h => h)
                                refine ⟨E.buf, E.bs, pos5, E.pad, st7,
                                  bagAdd (bagSingle cv) E.roots, E.Ftbl, hpos5, E.hfit,
                                  by unfold sfCursorMem; framecalc using hm5,
                                  fun hints pos6 err6 st8 ex8 m6 hpos6 hp8 hm6 hhOk => ?_⟩
                                clear hm5
                                by_cases hh0 : hints = 0#64
                                · subst hh0; clear hAfterCi; sym => fsteps; ftactic =>
                                    rw [bagAdd_swap2] at hm6
                                    refine sf_wp_call_m hMV.hDec (lkDecObjSpec_mono M) ?_
                                      (fun _ _ h => h)
                                    refine ⟨st8, bagAdd ex8 E.roots, E.sfCur pos6 err6,
                                      by dsimp only [PinOneCtx.sfCur]; framecalc using hm6,
                                      fun _ stD exD mD hpD hmD => ?_⟩
                                    rw [← bagAdd_assoc] at hmD
                                    sym => fsteps; ftactic =>
                                      exact E.fail hpos6 ((hp07.trans
                                        (DecodeModel.PreservesRoots.of_add_right hp8)).trans
                                        (DecodeModel.PreservesRoots.of_add_right hpD)) hmD
                                · obtain ⟨he60, hex8, hM, hhDec, hdenH⟩ := hhOk hh0
                                  subst he60; subst hex8; sym => fsteps; ftactic =>
                                    refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
                                    refine ⟨E.buf, E.bs, pos6, 0#32, E.pad,
                                      M.inv rt st8 (bagAdd (bagSingle hints)
                                        (bagAdd (bagSingle cv) E.roots)) ⋆ E.Ftbl, hpos6, E.hfit,
                                      by framecalc using hm6,
                                      fun saf pos7 err7 m7 hpos7 hm7 herr7 hu8s => ?_⟩
                                    clear hm6; unfold sfCursorMem at hm7
                                    by_cases he7 : err7 ≠ 0#32
                                    · clear hAfterCi; sym => fsteps; ftactic =>
                                        rw [bagAdd_swap2] at hm7
                                        refine sf_wp_call_m hMV.hDec (lkDecObjSpec_mono M) ?_
                                          (fun _ _ h => h)
                                        refine ⟨st8, bagAdd (bagSingle hints) E.roots,
                                          E.sfCur pos7 err7,
                                          by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                             framecalc using hm7,
                                          fun _ stD1 exD1 mD1 hpD1 hmD1 => ?_⟩
                                        rw [bagAdd_swap2] at hmD1; sym => fsteps; ftactic =>
                                          refine sf_wp_call_m hMV.hDec (lkDecObjSpec_mono M) ?_
                                            (fun _ _ h => h)
                                          refine ⟨stD1, bagAdd exD1 E.roots, E.sfCur pos7 err7,
                                            hmD1, fun _ stD2 exD2 mD2 hpD2 hmD2 => ?_⟩
                                          rw [← bagAdd_assoc] at hmD2; sym => fsteps; ftactic =>
                                            exact E.fail hpos7 (((hp07.trans
                                              (DecodeModel.PreservesRoots.of_add_right hp8)).trans
                                              (DecodeModel.PreservesRoots.of_add_right hpD1)).trans
                                              (DecodeModel.PreservesRoots.of_add_right hpD2)) hmD2
                                    · have he70 : err7 = 0#32 := Classical.not_not.mp he7
                                      subst he70
                                      obtain ⟨_, hu8sEq⟩ := hu8s rfl
                                      obtain ⟨Rv7, hm7V⟩ : ∃ Rv7,
                                          (cell (t := i32) (c + 24#64) 0#32 ⋆
                                          cell64 (tbl + 32#64) E.ep ⋆
                                          cell64 (E.ep + vi * 8#64) (E.eps[vi.toNat]'hviLt) ⋆
                                          Rv7) m7 := by
                                        have h1 := univ_array64_cell_at hviLt
                                          (Nat.le_of_lt E.hfitEp)
                                          (R := M.inv rt st8 (bagAdd (bagSingle hints)
                                              (bagAdd (bagSingle cv) E.roots)) ⋆ cell64 c E.buf ⋆
                                            cell64 (c + 8#64) (BitVec.ofNat 64 E.bs.length) ⋆
                                            cell64 (c + 16#64) (BitVec.ofNat 64 pos7) ⋆
                                            cell (t := i32) (c + 24#64) 0#32 ⋆
                                            cell (t := i32) (c + 28#64) E.pad ⋆ bytes E.buf E.bs ⋆
                                            lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆
                                            array64 E.np E.nps ⋆
                                            univPinEntryMem out E.oNm E.oCi E.oPk E.oPad E.oResv ⋆
                                            E.R) (m := m7)
                                          (by dsimp only [PinOneCtx.Ftbl] at hm7
                                              framecalc using hm7)
                                        rw [← sfBv64MulEq vi 8 (by decide)
                                          (by have := E.hfitE; omega)] at h1
                                        unfold lkSfDecTablesMem at h1
                                        exact ⟨_, by framecalc using h1⟩
                                      have hKeep7 : ∃ _ : Unit, (M.inv rt st8 (bagAdd
                                          (bagSingle hints) (bagAdd (bagSingle cv) E.roots)) ⋆
                                          E.sfCur pos7 0#32) m7 :=
                                        ⟨(), by dsimp only [PinOneCtx.sfCur]; unfold sfCursorMem
                                                framecalc using hm7⟩
                                      clear hm7; sym => fsteps; ftactic =>
                                        rcases hKeep7 with ⟨_, hm7⟩; clear hm7V
                                        refine sf_wp_call_m hMV.hInc (lkIncObjSpec_mono M) ?_
                                          (fun _ _ h => h)
                                        refine ⟨rt, st8, bagAdd (bagSingle hints)
                                            (bagAdd (bagSingle cv) E.roots), E.sfCur pos7 0#32,
                                          bagAdd_pos_right (bagAdd_pos_right hvPosR), hm7,
                                          fun st9 m9 hp9 hm9 => ?_⟩
                                        clear hm7
                                        obtain ⟨Rv9, hm9V⟩ := tbl_expr_cell_at hviLt E.hfitEp
                                          (m := m9) (by dsimp only [PinOneCtx.sfCur, PinOneCtx.Ftbl]
                                                        at hm9; framecalc using hm9)
                                        have hKeep9 : ∃ _ : Unit, _ := ⟨(), hm9⟩; clear hm9
                                        sym => fsteps; ftactic =>
                                          rcases hKeep9 with ⟨_, hm9⟩; clear hm9V
                                          refine sf_wp_call_scalar hMV.hListNil ?_
                                          obtain ⟨st10, hp10, hdenAll, hm10⟩ :=
                                            M.scalar_intro rt st9
                                            (bagAdd (bagSingle (E.eps[vi.toNat]'hviLt))
                                              (bagAdd (bagSingle hints)
                                                (bagAdd (bagSingle cv) E.roots)))
                                            1#64 (.nameList []) (E.sfCur pos7 0#32) m9
                                            LkDecScalarVal.nameListNil hm9
                                          clear hm9
                                          have hp010 : M.PreservesRoots E.st st10 E.roots :=
                                            ((hp07.trans (DecodeModel.PreservesRoots.of_add_right
                                              hp8)).trans (DecodeModel.PreservesRoots.of_add_right
                                                (DecodeModel.PreservesRoots.of_add_right
                                                  hp9))).trans
                                              (DecodeModel.PreservesRoots.of_add_right
                                                (DecodeModel.PreservesRoots.of_add_right
                                                  (DecodeModel.PreservesRoots.of_add_right hp10)))
                                          have hbag4 : bagAdd (bagSingle 1#64) (bagAdd (bagSingle
                                              (E.eps[vi.toNat]'hviLt)) (bagAdd (bagSingle hints)
                                                (bagAdd (bagSingle cv) E.roots))) =
                                              bagAdd (bagSingle cv) (bagAdd (bagSingle
                                                (E.eps[vi.toNat]'hviLt)) (bagAdd (bagSingle hints)
                                                  (bagAdd (bagSingle 1#64) E.roots))) := by
                                            funext q; dsimp only [bagAdd]; omega
                                          rw [hbag4] at hm10
                                          refine sf_wp_call_m hMV.hDefnValMk
                                            (lkDefnValMkObjSpec_mono M) ?_ (fun _ _ h => h)
                                          refine ⟨st10, E.roots, cvM, E.evs[vi.toNat]'hviSz, hM, [],
                                            E.sfCur pos7 0#32,
                                            hp10.1 _ _ (bagAdd_pos_right (bagAdd_pos_right
                                              (bagAdd_pos_left (bagSingle_pos _))))
                                              (hp9.1 _ _ (bagAdd_pos_right (bagAdd_pos_left
                                                (bagSingle_pos _)))
                                                (hp8.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                                                  hdenCv)),
                                            hp10.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                                              (hp9.1 _ _
                                                (bagAdd_pos_right (bagAdd_pos_right hvPosR))
                                                (hp8.1 _ _ (bagAdd_pos_right hvPosR)
                                                  (hp07.1 _ _ hvPosR hdenV0))),
                                            hp10.1 _ _ (bagAdd_pos_right (bagAdd_pos_left
                                              (bagSingle_pos _)))
                                              (hp9.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenH),
                                            hdenAll, hm10,
                                            fun stO exO mO hpO hmO => by
                                              clear hAfterCi; dsimp only [PinOneCtx.sfCur] at hmO
                                              unfold sfCursorMem at hmO; sym => fsteps; ftactic =>
                                                exact E.fail hpos7 (hp010.trans hpO)
                                                  (by dsimp only [PinOneCtx.sfCur]
                                                      unfold sfCursorMem; framecalc),
                                            fun dv st11 m11 hdvNe hp11 hdenDv hm11 => ?_⟩
                                          sym => fsteps; ftactic =>
                                            refine sf_wp_call_m hMV.hCinfoDefn
                                              (lkCtor1ObjSpec_mono M _) ?_ (fun _ _ h => h)
                                            refine ⟨st11, E.roots, _,
                                              .cinfo (.defnInfo ⟨cvM, E.evs[vi.toNat]'hviSz, hM,
                                                univDecSafetyClamp saf.toNat, []⟩),
                                              E.sfCur pos7 0#32, ⟨_, rfl, rfl⟩, hdenDv, hm11,
                                              fun stO exO mO hpO hmO => by
                                                have hgo := hAfterCi 0#64 pos7 stO exO mO hpos7
                                                  ((hp010.trans hp11).trans hpO) hmO
                                                  (fun h => absurd rfl h)
                                                clear hAfterCi; sym => fsteps,
                                              fun ci st12 m12 hciNe hp12 hdenCi hm12 => by
                                                have hgo := hAfterCi ci pos7 st12 (bagSingle ci) m12
                                                  hpos7 ((hp010.trans hp11).trans hp12) hm12
                                                  fun _ =>
                                                  ⟨rfl, ⟨cvM.name, .defnInfo ⟨cvM,
                                                    E.evs[vi.toNat]'hviSz, hM,
                                                    univDecSafetyClamp saf.toNat, []⟩, 1⟩,
                                                    ?_, rfl, hdenCi, rfl⟩
                                                · clear hAfterCi; sym => fsteps
                                                · rw [dec_pin_finish_cval_prefix hniNat htiNat hniSz
                                                    htiSz hu8Eq hu1Eq hlpsDec hu2Eq]
                                                  dsimp only [Option.bind]; rw [hu3Eq]
                                                  dsimp only [Option.bind]
                                                  rw [← hviNat, Array.getElem?_eq_getElem hviSz]
                                                  dsimp only [Option.bind]; rw [hhDec]
                                                  dsimp only [Option.bind]; rw [hu8sEq]; rfl⟩


end

#assert_std3 univPinEntryMem
#assert_std3 PinEntryTuple
#assert_std3 bagOfOpt
#assert_std3 bagOfPins
#assert_std3 univPinArrayMem
#assert_std3 bagOfOpt_zero
#assert_std3 bagOfOpt_ne_zero
#assert_std3 bagOfPins_replicate_zero
#assert_std3 bagOfPins_set_zero
#assert_std3 univPinArrayMem_split_idx
#assert_std3 univPinArrayMem_entry_at
#assert_std3 univPinArrayMem_set_at
#assert_std3 univPinEntryMem_to_region32
#assert_std3 region32_to_univPinEntryMem
#assert_std3 univPinArrayMem_to_region
#assert_std3 univ_region_to_pinArrayMem
#assert_std3 univFreeModeVSpecSpec
#assert_std3 univFreeModeVSpecSpec_mono
#assert_std3 lk_sf_free_mode_v_spec_univ_wp
#assert_std3 univDecPinOneSpec
#assert_std3 univDecPinOneSpec_mono

#assert_std3 PinOneCtx
#assert_std3 PinOneCtx.Ftbl
#assert_std3 PinOneCtx.sfCur
#assert_std3 PinOneCtx.hfitNp
#assert_std3 PinOneCtx.hfitEp
#assert_std3 PinOneCtx.fail
#assert_std3 pin_u32_len_ge
#assert_std3 pinHasValidCval
#assert_std3 dec_pin_one_eof_wp
#assert_std3 dec_pin_one_bad_cval_wp
#assert_std3 nat_u64_opt_cps
#assert_std3 dec_pin_finish_cval_prefix
#assert_std3 dec_pin_one_0_5_inv_wp
#assert_std3 PinOneCtx.chk_ne_name_cell
#assert_std3 dec_pin_one_1_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
