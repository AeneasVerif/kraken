/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.Hare.Lemmas
import LeanQbe.T.Frontend.Hare.Notation
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard

/-!
# Hare Core PHOAS Semantics & Metatheory Test Suite (`HarePhoasSemTest`)

Verifies upstream Hare specification fidelity (`harelang.org/specification.html`) and
foundational metatheorems directly in `Hare.Wp` and `Hare.Wf`, auditing all headline
theorems with `#assert_std3` (`<= std3`, `0` sorry, `0` unsafe):

1. **LP64 Type Layout, FNV-1a-Style Type IDs (§6.6.2), & `rune` `u32` Codepoints (§6.6.9.1):**
   `@packed` vs default struct offsets, tagged-union layout, nominal Type ID distinction
   (`int ≠ i32`, `void ≠ done`, `!i32 ≠ i32`, distinct error aliases, order-independent
   tagged union IDs), and `rune ↔ u32` cast/load/store without surrogate UB (`0xD800: rune`).
2. **Program 1 — Wrapping Two's-Complement Math, §6.7.39 Negative-Shift Flip, & §6.7.37 Div UB:**
   `INT_MAX + 1 == INT_MIN` without UB; signed negative RHS flipping `<<` ↔ `>>`
   (arithmetic for signed LHS, logical for unsigned LHS); `/0` and `INT_MIN / -1` as UB.
3. **Program 2 — Bounds-Checked Slice Sum (`for` + `loop_measure` + `Wp.frame`) & OOB Abort:**
   Exact list sum over `Mem 64` `array64`, lifted over arbitrary disjoint frame `F` via
   `Func.wp_frame`; OOB `s[len(s)]` and `s[2..1]` deterministically trigger `A .indexOob` /
   `A .sliceOob`.
4. **Program 3 — Tagged Unions, Distinct `!T` Errors, `match`, `?` Propagation, & `!` Assertion:**
   `checkedDiv` returning `(i32 | err_zero | err_overflow)`, widened `?` propagation into
   `(i32 | err_zero | err_overflow | err_neg)`, `!` aborting with `.errorAssertFail`, and
   exhaustive `match_`.
5. **Program 4 — Labeled `yield`, `switch` (No Fallthrough), & `for ... else` (`done` Iterator):**
   Non-fallthrough `switch` and `forIter` entering `else` on `done` vs skipping `else` on `break`.
6. **Program 5 — Lexical Block-Scoped LIFO `defer` Across All Exit Paths:**
   Normal fallthrough (LIFO), early `return` (return expr evaluated before defer!), `?` error
   propagation (defer runs), labeled `yield` (only inner block defers unwind!), and `abort` /
   failed `assert` (ALL defers skipped!).
7. **Program 6 — Non-Null `*T`, `nullable *T`, `matchNull`, & `as *T` Null-Cast Abort:**
   `matchNull` dispatch, `null as *u64` deterministic `A .nullCastFail`, and struct load/store.
8. **Program 7 — Multi-Function Acyclic `ClosedModule`:**
   3-function Hare module (`safeRead` → `readAndLog` with `?` + `defer` → `entry` with `match`)
   verified with both `ClosedModule.Wf` (`hare_wf`) and `ClosedModule.Wp`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HarePhoasSemTest

open LeanQbe.T (Member Tup cell cell64 array64 i32)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation
open Std.ExtHashMap

/-! ## 1. LP64 Type Layout, Type IDs (§6.6.2), & `rune` `u32` Codepoints (§6.6.9.1) -/

private def errZero : HareTy := .alias "err_zero" (.err .void)
private def errOvf : HareTy := .alias "err_overflow" (.err .void)
private def errNeg : HareTy := .alias "err_neg" (.err .void)
private def errOob : HareTy := .alias "err_oob" (.err .void)

private def alignedPairTy : HareTy := .struct "AlignedPair" false [("a", .u8), ("b", .u64)]
private def packedPairTy : HareTy := .struct "PackedPair" true [("a", .u8), ("b", .u64)]

-- LP64 sizes, alignments, and field offsets (`@packed` vs default)
example : HareTy.u8.byteSize = 1 ∧ HareTy.u64.byteSize = 8 := ⟨rfl, rfl⟩
example : (HareTy.slice .u64).byteSize = 24 ∧ (HareTy.slice .u64).align = 8 := ⟨rfl, rfl⟩
example : alignedPairTy.byteSize = 16 ∧ alignedPairTy.align = 8 := ⟨rfl, rfl⟩
example : packedPairTy.byteSize = 9 ∧ packedPairTy.align = 1 := ⟨rfl, rfl⟩
example : HareTy.fieldOffset false (fs := [("a", .u8), ("b", .u64)]) (.there .here) = 8 := rfl
example : HareTy.fieldOffset true (fs := [("a", .u8), ("b", .u64)]) (.there .here) = 1 := rfl
example : (HareTy.tagged [.u8, .u64]).byteSize = 16 ∧ (HareTy.tagged [.u8, .u64]).align = 8 :=
  ⟨rfl, rfl⟩
example : HareTy.taggedPayloadOffset .u8 = 4 ∧ HareTy.taggedPayloadOffset .u64 = 8 := ⟨rfl, rfl⟩

-- Nominal FNV-1a 32-bit Type IDs preserve Hare's distinct type identities
example : HareTy.int_.typeId ≠ HareTy.i32.typeId := by decide
example : HareTy.uint.typeId ≠ HareTy.u32.typeId := by decide
example : HareTy.size.typeId ≠ HareTy.u64.typeId := by decide
example : HareTy.uintptr.typeId ≠ HareTy.u64.typeId := by decide
example : HareTy.void.typeId ≠ HareTy.done.typeId := by decide
example : (HareTy.err .i32).typeId ≠ HareTy.i32.typeId := by decide
example : errZero.typeId ≠ errOvf.typeId := by decide
example : HareTy.typeIdsDistinct [.i32, errZero, errOvf, errNeg] = true := rfl
-- Order-independence of tagged union Type IDs: `(i32 | bool) == (bool | i32)`
example : (HareTy.tagged [.i32, .bool]).typeId = (HareTy.tagged [.bool, .i32]).typeId := rfl

-- §6.6.9.1 & §6.7.36.3 (`HF-04`): `rune` is a Unicode codepoint encoded as `u32`; casting and
-- loading/storing arbitrary 32-bit values (including surrogates `0xD800`) never fails or UBs.
private def runeRoundTripStoreFn : Func [.ptr .rune, .u32] .u32 :=
  fun _ _ _ (p, x, ()) =>
    letₕ r := .cast .u32ToRune (.var x);
    .store (.var p) (.var r) ;ₕ
    .cast .runeToU32 (.deref (.var p))

theorem runeRoundTripStoreFn_wf : runeRoundTripStoreFn.Wf := by hare_wf

theorem runeRoundTripStoreFn_any_u32_ok {p : NonNullPtr} {r0 : BitVec 32} (x : BitVec 32)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell (t := i32) p.addr r0 ⋆ R) m) :
    runeRoundTripStoreFn.wp (p, x, ()) m
      (fun v m' => v = x ∧ (cell (t := i32) p.addr x ⋆ R) m') (fun _ _ => False) := by
  unfold Func.wp Func.wpBody runeRoundTripStoreFn
  dsimp only [Expr.Wp, Expr.seq, CastOp.wp]
  obtain ⟨hok, hm1⟩ := store_cell_rune x hm
  exact ⟨hok, x, loadHare_cell_rune hm1, rfl, hm1⟩

theorem runeRoundTripStoreFn_surrogate_ok {p : NonNullPtr} {r0 : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell (t := i32) p.addr r0 ⋆ R) m) :
    runeRoundTripStoreFn.wp (p, 0xD800#32, ()) m
      (fun v m' => v = 0xD800#32 ∧ (cell (t := i32) p.addr 0xD800#32 ⋆ R) m')
      (fun _ _ => False) :=
  runeRoundTripStoreFn_any_u32_ok 0xD800#32 hm

/-! ## 2. Program 1: Wrapping Two's-Complement Math, §6.7.39 Shift Flip, & §6.7.37 Div UB -/

/-- `fn wrap_add_one(x: i32) i32 = x + 1i32;` -/
private def wrapAddOneFn : Func [.i32] .i32 :=
  fun _ _ _ (x, ()) => .var x +ₕ i32 1#32

theorem wrapAddOneFn_wf : wrapAddOneFn.Wf := by hare_wf

theorem wrapAddOneFn_intMax_wraps (m : Mem 64) :
    wrapAddOneFn.wp (0x7fffffff#32, ()) m
      (fun v m' => v = 0x80000000#32 ∧ m' = m) (fun _ _ => False) :=
  ⟨rfl, rfl⟩

/-- `fn shl_i32(x: i32, n: i32) i32 = x << n;` (§6.7.39 signed negative shift flip!). -/
private def shlSignedFn : Func [.i32, .i32] .i32 :=
  fun _ _ _ (x, n, ()) => .var x <<ₕ .var n

theorem shlSignedFn_wf : shlSignedFn.Wf := by hare_wf

/-- Signed negative shift `(-16i32) << (-2i32)` flips to arithmetic right shift `-4`. -/
theorem shlSignedFn_neg_flips_arith (m : Mem 64) :
    shlSignedFn.wp (BitVec.ofInt 32 (-16), BitVec.ofInt 32 (-2), ()) m
      (fun v m' => v = BitVec.ofInt 32 (-4) ∧ m' = m) (fun _ _ => False) := by
  intro r hr
  have hlt : (-BitVec.toInt (BitVec.ofInt 32 (-2))).toNat < IntTy.i32.width := by decide
  refine ⟨?_, rfl⟩
  rw [hr hlt]
  decide

/-- Positive shift `3i32 << 2i32 = 12i32`. -/
theorem shlSignedFn_pos (m : Mem 64) :
    shlSignedFn.wp (3#32, 2#32, ()) m (fun v m' => v = 12#32 ∧ m' = m) (fun _ _ => False) := by
  intro r hr
  have hlt : (BitVec.toInt (2#32 : BitVec 32)).toNat < IntTy.i32.width := by decide
  refine ⟨?_, rfl⟩
  rw [hr hlt]
  decide

/-- `fn shl_u32_by_i32(x: u32, n: i32) u32 = x << n;` (negative RHS → logical `>>>`). -/
private def shlUnsignedBySignedFn : Func [.u32, .i32] .u32 :=
  fun _ _ _ (x, n, ()) => .var x <<ₕ .var n

theorem shlUnsignedBySignedFn_neg_flips_logical (m : Mem 64) :
    shlUnsignedBySignedFn.wp (0x80000000#32, BitVec.ofInt 32 (-2), ()) m
      (fun v m' => v = 0x20000000#32 ∧ m' = m) (fun _ _ => False) := by
  intro r hr
  have hlt : (-BitVec.toInt (BitVec.ofInt 32 (-2))).toNat < IntTy.u32.width := by decide
  refine ⟨?_, rfl⟩
  rw [hr hlt]
  decide

/-- `fn raw_sdiv(a: i32, b: i32) i32 = a / b;` (§6.7.37: `/0` and `INT_MIN / -1` are UB!). -/
private def rawSdivFn : Func [.i32, .i32] .i32 :=
  fun _ _ _ (a, b, ()) => .var a /ₕ .var b

theorem rawSdivFn_divZero_ub (a : BitVec 32) (m : Mem 64) (Q : Post .i32) (A : AbortPost) :
    ¬ rawSdivFn.wp (a, 0#32, ()) m Q A := by
  intro ⟨hdef, _⟩
  simp [LeanQbe.T.sdivDefined] at hdef

theorem rawSdivFn_intMin_neg1_ub (m : Mem 64) (Q : Post .i32) (A : AbortPost) :
    ¬ rawSdivFn.wp (BitVec.intMin 32, BitVec.allOnes 32, ()) m Q A := by
  intro ⟨hdef, _⟩
  simp [LeanQbe.T.sdivDefined, IntTy.width] at hdef

/-! ## 3. Program 2: Bounds-Checked Slice Sum (`for` Loop + `Wp.frame`) & OOB Aborts -/

/-- `fn slice_sum(s: []u64) u64`: sums all elements of `s` using `forSlice` (`for (let x .. s)`). -/
private def sliceSumFn : Func [.slice .u64] .u64 :=
  fun _ _ _ (s, ()) =>
    Expr.forSlice (.var s) (u64 0#64)
      (fun _ _ _ elem acc => .var acc +ₕ .var elem)
      (fun acc => .var acc)

theorem sliceSumFn_wf : sliceSumFn.Wf := by hare_wf

private def listSum64 (xs : List (BitVec 64)) : BitVec 64 :=
  xs.foldl (· + ·) 0#64

private theorem listSum64_take_succ {xs : List (BitVec 64)} {k : Nat} (hk : k < xs.length) :
    listSum64 (xs.take (k + 1)) = listSum64 (xs.take k) + xs[k] := by
  unfold listSum64
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
  rfl

private theorem sliceSumFn_wp_core {p : NonNullPtr} {xs : List (BitVec 64)}
    {cap : BitVec 64} {m : Mem 64}
    (hlen : xs.length < 2 ^ 64) (hm : array64 p.addr xs m) :
    sliceSumFn.wp (SliceVal.ofPtr p (BitVec.ofNat 64 xs.length) cap, ()) m
      (fun r m' => r = listSum64 xs ∧ m' = m) (fun _ _ => False) := by
  unfold Func.wp Func.wpBody sliceSumFn Expr.forSlice
  let s : SliceVal := SliceVal.ofPtr p (BitVec.ofNat 64 xs.length) cap
  let lenBV : BitVec 64 := BitVec.ofNat 64 xs.length
  have hlenToNat : lenBV.toNat = xs.length := by
    simp only [lenBV, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlen
  let I : Nat → Post (.tuple [.size, .u64]) := fun rem st m' =>
    ∃ k : Nat, k ≤ xs.length ∧ rem = xs.length - k ∧
      st = (BitVec.ofNat 64 k, listSum64 (xs.take k), ()) ∧ m' = m
  have hbodySim : ∀ c₁ c₂ k₁ k₂ (st : Val (.tuple [.size, .u64])),
      LabelMono (.tuple [.size, .u64]) c₁ c₂ → LabelMono .u64 k₁ k₂ →
      Expr.Sim ValEq LabelMono FnMono
        ((Expr.let_ (.projTuple .here (.var st)) fun idx =>
          Expr.let_ (.projTuple (.there .here) (.var st)) fun acc =>
          Expr.if_ (.binop (.intCmp .lt .size) (.var idx) (.var lenBV))
            (.let_ (.sliceIndex (.var s) (.var idx)) fun elem =>
             .let_ (.binop (.add .u64) (.var acc) (.var elem)) fun acc' =>
             .let_ (.binop (.add .size) (.var idx) (.const (t := .size) 1#64)) fun idx' =>
             .mkTuple (.cons (.var idx') (.cons (.var acc') .nil)))
            (.jump k₁ (.var acc))) :
          Expr Val Label FnSpec .u64 (.tuple [.size, .u64]))
        ((Expr.let_ (.projTuple .here (.var st)) fun idx =>
          Expr.let_ (.projTuple (.there .here) (.var st)) fun acc =>
          Expr.if_ (.binop (.intCmp .lt .size) (.var idx) (.var lenBV))
            (.let_ (.sliceIndex (.var s) (.var idx)) fun elem =>
             .let_ (.binop (.add .u64) (.var acc) (.var elem)) fun acc' =>
             .let_ (.binop (.add .size) (.var idx) (.const (t := .size) 1#64)) fun idx' =>
             .mkTuple (.cons (.var idx') (.cons (.var acc') .nil)))
            (.jump k₂ (.var acc))) :
          Expr Val Label FnSpec .u64 (.tuple [.size, .u64])) := by
    intro c₁ c₂ k₁ k₂ st _ hk
    refine .let_ (.projTuple .here (.var rfl)) fun _ _ hx =>
      .let_ (.projTuple (.there .here) (.var rfl)) fun _ _ ha =>
      .if_ (.binop _ (.var hx) (.var rfl))
        (.let_ (.sliceIndex (.var rfl) (.var hx)) fun _ _ he =>
         .let_ (.binop _ (.var ha) (.var he)) fun _ _ ha' =>
         .let_ (.binop _ (.var hx) (.const _)) fun _ _ hx' =>
         .mkTuple (.cons (.var hx') (.cons (.var ha') .nil)))
        (.jump hk (.var ha))
  refine Expr.Wp.loop_measure
    (init := .mkTuple (.cons (.const (t := .size) 0#64) (.cons (u64 0#64) .nil)))
    (hinit_sim := .mkTuple (.cons (.const _) (.cons (.const _) .nil)))
    hbodySim .nil I (hinit := ⟨xs.length, 0, Nat.zero_le _, by omega, rfl, rfl⟩)
    (fun n st m' hI => ?_)
  obtain ⟨k, hkLe, rfl, rfl, rfl⟩ := hI
  dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, HareCmp.evalBits, ValTuple.ofTup, unwind]
  have hg1 : ValTuple.get (ts := [.size, .u64])
      (BitVec.ofNat 64 k, listSum64 (xs.take k), ()) .here = BitVec.ofNat 64 k := rfl
  have hg2 : ValTuple.get (ts := [.size, .u64])
      (BitVec.ofNat 64 k, listSum64 (xs.take k), ()) (.there .here) = listSum64 (xs.take k) := rfl
  simp only [hg1, hg2]
  have hkLt64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hkLe hlen
  have hkToNat : (BitVec.ofNat 64 k).toNat = k := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hkLt64
  constructor
  · intro hcmp
    have hkLt : k < xs.length := by
      have : (BitVec.ofNat 64 k).toNat < lenBV.toNat := by
        simpa [BitVec.ult, IntTy.width] using hcmp
      omega
    have hltS : (BitVec.ofNat 64 k).toNat < s.len.toNat := by
      rw [hkToNat]
      change k < lenBV.toNat
      rw [hlenToNat]
      exact hkLt
    simp only [hltS, ↓reduceIte]
    have hmEmp : (array64 p.addr xs ⋆ emp) m' := by rwa [Std.ExtHashMap.sep_emp]
    refine ⟨p, xs[k], rfl, ?_, ?_⟩
    · simpa [hkToNat] using loadHare_array64 hkLt hmEmp
    · refine ⟨xs.length - (k + 1), by omega, k + 1, by omega, rfl, ?_, rfl⟩
      rw [listSum64_take_succ hkLt]
      have hinc : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt64,
          Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega)]
      rw [hinc]
  · intro hcmp
    have hkEq : k = xs.length := by
      have : ¬ (BitVec.ofNat 64 k).toNat < lenBV.toNat := by
        simpa [BitVec.ult, IntTy.width] using hcmp
      omega
    subst hkEq
    exact ⟨by rw [List.take_length], rfl⟩

/-- Framed slice sum using `Func.wp_frame`: preserves arbitrary disjoint frame `F`! -/
theorem sliceSumFn_wp_framed {p : NonNullPtr} {xs : List (BitVec 64)}
    {cap : BitVec 64} {F : Mem 64 → Prop} {M : Mem 64}
    (hlen : xs.length < 2 ^ 64) (hM : (array64 p.addr xs ⋆ F) M) :
    sliceSumFn.wp (SliceVal.ofPtr p (BitVec.ofNat 64 xs.length) cap, ()) M
      (fun r M' => r = listSum64 xs ∧ (array64 p.addr xs ⋆ F) M') (fun _ _ => False) := by
  rw [LeanQbe.T.sep_iff] at hM
  obtain ⟨m, f, hu, hd, hm, hf⟩ := hM
  have hEqF : (Eq m ⋆ F) M := LeanQbe.T.sep_iff.mpr ⟨m, f, hu, hd, rfl, hf⟩
  have hframed := Func.wp_frame sliceSumFn_wf (sliceSumFn_wp_core (cap := cap) hlen hm) hEqF
  refine Func.wp_mono sliceSumFn_wf (fun r M' h => ?_) (fun a M' h => ?_) hframed
  · rw [LeanQbe.T.sep_iff] at h
    obtain ⟨m1, b, hu', hd', ⟨hr, rfl⟩, hb⟩ := h
    exact ⟨hr, LeanQbe.T.sep_iff.mpr ⟨m1, b, hu', hd', hm, hb⟩⟩
  · rw [LeanQbe.T.sep_iff] at h
    obtain ⟨_, _, _, _, hF, _⟩ := h
    exact hF

/-- `fn slice_get_at_len(s: []u64) u64 = s[len(s)];` (guaranteed OOB abort, NOT UB!). -/
private def sliceGetAtLenFn : Func [.slice .u64] .u64 :=
  fun _ _ _ (s, ()) => .sliceIndex (.var s) (.sliceLen (.var s))

theorem sliceGetAtLenFn_aborts_indexOob (s : SliceVal) (m : Mem 64) :
    sliceGetAtLenFn.wp (s, ()) m (fun _ _ => False) (fun a m' => a = .indexOob ∧ m' = m) := by
  unfold Func.wp Func.wpBody sliceGetAtLenFn
  dsimp only [Expr.Wp]
  simp only [Nat.lt_irrefl, ↓reduceIte, and_self]

/-- `fn subslice_bad(s: []u64) []u64 = s[2..1];` (guaranteed `.sliceOob` abort!). -/
private def subsliceBadFn : Func [.slice .u64] (.slice .u64) :=
  fun _ _ _ (s, ()) => .subslice (.var s) (size 2#64) (size 1#64)

theorem subsliceBadFn_aborts_sliceOob (s : SliceVal) (m : Mem 64) :
    subsliceBadFn.wp (s, ()) m (fun _ _ => False) (fun a m' => a = .sliceOob ∧ m' = m) := by
  unfold Func.wp Func.wpBody subsliceBadFn
  dsimp only [Expr.Wp]
  have hnot : ¬ ((2#64 : BitVec 64).toNat ≤ (1#64 : BitVec 64).toNat ∧
      (1#64 : BitVec 64).toNat ≤ s.len.toNat) := by
    intro ⟨h, _⟩
    exact absurd h (by decide)
  simp only [hnot, ↓reduceIte, and_self]

/-- `HF-06`: `s[2..3]` on `{len = 3, cap = 5}` sets capacity to `cap - lo = 3` (matching `harec`
`5285ed2` / `tests/08-slices.ha:154-159`). -/
private def subsliceCapFn : Func [.slice .u64] (.slice .u64) :=
  fun _ _ _ (s, ()) => .subslice (.var s) (size 2#64) (size 3#64)

theorem subsliceCapFn_harec_cap (p : NonNullPtr) (m : Mem 64) :
    subsliceCapFn.wp (SliceVal.ofPtr p 3#64 5#64, ()) m
      (fun r m' => r.len = 1#64 ∧ r.cap = 3#64 ∧ m' = m) (fun _ _ => False) := by
  unfold Func.wp Func.wpBody subsliceCapFn
  dsimp only [Expr.Wp, SliceVal.ofPtr]
  rw [ite_eq_left]
  · exact ⟨by decide, by decide, rfl⟩
  · exact ⟨by decide, by decide⟩

/-- `HF-02` (§6.7.26.6, §6.7.47.12): `fn f(s: []u64, r: (u64 | err_zero)) (void | err_zero) =
{ s[len(s)] = r?; void };` — OOB target `s[len(s)]` aborts with `.indexOob` **before** `r?`
is evaluated, even when `r` holds an error! -/
private abbrev VoidOrZeroErrTy : HareTy := .tagged [.void, errZero]

private def storeOobRhsPart : ErrPartition [.u64, errZero] [.u64] VoidOrZeroErrTy :=
  .ok rfl (.err rfl (.union (.there .here)) .nil)

private def sliceStoreOobBeforeRhsFn :
    Func [.slice .u64, .tagged [.u64, errZero]] VoidOrZeroErrTy :=
  fun _ _ _ (s, r, ()) =>
    .sliceStore (.var s) (.sliceLen (.var s)) (Expr.tryProp storeOobRhsPart (.var r)) ;ₕ
    .mkTagged .here Expr.voidLit

theorem sliceStoreOobBeforeRhsFn_wf : sliceStoreOobBeforeRhsFn.Wf := by hare_wf

theorem sliceStoreOobBeforeRhsFn_aborts_before_tryProp (s : SliceVal) (m : Mem 64) :
    sliceStoreOobBeforeRhsFn.wp
      (s, ValTagged.inj (ts := [.u64, errZero]) (.there .here) (), ()) m
      (fun _ _ => False) (fun a m' => a = .indexOob ∧ m' = m) := by
  unfold Func.wp Func.wpBody sliceStoreOobBeforeRhsFn
  dsimp only [Expr.Wp, Expr.seq]
  simp only [Nat.lt_irrefl, ↓reduceIte, and_self]

/-! ## 4. Program 3: Tagged Unions, `!T` Errors, `match`, `?` Propagation, & `!` Assertion -/

private abbrev DivResTy : HareTy := .tagged [.i32, errZero, errOvf]
private abbrev WideResTy : HareTy := .tagged [.i32, errZero, errOvf, errNeg]

/-- `fn checked_div(a: i32, b: i32) (i32 | err_zero | err_overflow)`:
returns `err_zero` if `b == 0`, `err_overflow` if `a == INT_MIN && b == -1`, else `a / b`. -/
private def checkedDivFn : Func [.i32, .i32] DivResTy :=
  fun _ _ _ (a, b, ()) =>
    ifₕ (.var b ==ₕ i32 0#32) thenₕ
      .mkTagged (.there .here) (.const (t := errZero) ())
    elseₕ
      ifₕ ((.var a ==ₕ i32 (BitVec.intMin 32)) &&ₕ (.var b ==ₕ i32 (BitVec.allOnes 32))) thenₕ
        .mkTagged (.there (.there .here)) (.const (t := errOvf) ())
      elseₕ
        .mkTagged .here (.var a /ₕ .var b)

theorem checkedDivFn_wf : checkedDivFn.Wf := by hare_wf

private def divToWidePart : ErrPartition [.i32, errZero, errOvf] [.i32] WideResTy :=
  .ok rfl (.err rfl (.union (.there .here)) (.err rfl (.union (.there (.there .here))) .nil))

private def divAssertPart : AssertPartition [.i32, errZero, errOvf] [.i32] :=
  .ok rfl (.err rfl (.err rfl .nil))

/-- `fn classify_div_res(r: (i32 | err_zero | err_overflow)) i32 = match (r) { ... };` -/
private def classifyDivResFn : Func [DivResTy] .i32 :=
  fun _ _ _ (r, ()) =>
    .match_ (.var r)
      (.cons (fun v => .var v)
        (.cons (fun _ => i32 (BitVec.ofInt 32 (-1)))
          (.cons (fun _ => i32 (BitVec.ofInt 32 (-2))) .nil)))

theorem classifyDivResFn_wf : classifyDivResFn.Wf := by hare_wf

theorem checkedDivFn_zero_err (a : BitVec 32) (m : Mem 64) :
    checkedDivFn.wp (a, 0#32, ()) m
      (fun r m' => r = ValTagged.inj (ts := [.i32, errZero, errOvf]) (.there .here) () ∧ m' = m)
      (fun _ _ => False) := by
  unfold Func.wp Func.wpBody checkedDivFn
  dsimp only [Expr.Wp, BinOp.wp, CastOp.wp, HareCmp.evalBits]
  exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide)⟩

theorem checkedDivFn_ovf_err (m : Mem 64) :
    checkedDivFn.wp (BitVec.intMin 32, BitVec.allOnes 32, ()) m
      (fun r m' => r = ValTagged.inj (ts := [.i32, errZero, errOvf]) (.there (.there .here)) () ∧
        m' = m)
      (fun _ _ => False) := by
  unfold Func.wp Func.wpBody checkedDivFn
  dsimp only [Expr.Wp, Expr.and_, BinOp.wp, CastOp.wp, HareCmp.evalBits]
  refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
  exact ⟨fun _ => ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide)⟩,
    fun h => absurd h (by decide)⟩

theorem checkedDivFn_ok (m : Mem 64) :
    checkedDivFn.wp (20#32, 4#32, ()) m
      (fun r m' => r = ValTagged.inj (ts := [.i32, errZero, errOvf]) .here 5#32 ∧ m' = m)
      (fun _ _ => False) := by
  unfold Func.wp Func.wpBody checkedDivFn
  dsimp only [Expr.Wp, Expr.and_, BinOp.wp, CastOp.wp, HareCmp.evalBits, divWp,
    LeanQbe.T.sdivDefined]
  refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
  refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
  exact ⟨fun h => absurd h (by decide), fun _ => ⟨by decide, ⟨by decide, rfl⟩⟩⟩

/-- `fn propagate_div(r: DivResTy) WideResTy`:
uses Hare `?` (`tryProp`) to propagate errors into the wider tagged union, then checks `< 0`. -/
private def propagateDivFn : Func [DivResTy] WideResTy :=
  fun _ _ _ (r, ()) =>
    letₕ q := Expr.tryProp divToWidePart (.var r);
    ifₕ (.var q <ₕ i32 0#32) thenₕ
      .mkTagged (.there (.there (.there .here))) (.const (t := errNeg) ())
    elseₕ
      .mkTagged .here (.var q +ₕ i32 1#32)

theorem propagateDivFn_wf : propagateDivFn.Wf := by hare_wf

theorem propagateDivFn_propagates_errZero (m : Mem 64) :
    propagateDivFn.wp
      (ValTagged.inj (ts := [.i32, errZero, errOvf]) (.there .here) (), ()) m
      (fun r m' => r = ValTagged.inj (ts := [.i32, errZero, errOvf, errNeg]) (.there .here) () ∧
        m' = m)
      (fun _ _ => False) := by
  unfold Func.wp Func.wpBody propagateDivFn
  dsimp only [Expr.Wp]
  rw [wp_tryProp]
  exact ⟨rfl, rfl⟩

theorem propagateDivFn_unwraps_ok (m : Mem 64) :
    propagateDivFn.wp
      (ValTagged.inj (ts := [.i32, errZero, errOvf]) .here 5#32, ()) m
      (fun r m' => r = ValTagged.inj (ts := [.i32, errZero, errOvf, errNeg]) .here 6#32 ∧ m' = m)
      (fun _ _ => False) := by
  unfold Func.wp Func.wpBody propagateDivFn
  dsimp only [Expr.Wp]
  rw [wp_tryProp]
  dsimp only [Expr.Wp, ErrPartition.split, ValTagged.unwrap, BinOp.wp, CastOp.wp, HareCmp.evalBits]
  exact ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩⟩

/-- `fn assert_div(r: (i32 | err_zero | err_overflow)) i32 = r!;` -/
private def assertDivFn : Func [DivResTy] .i32 :=
  fun _ _ _ (r, ()) => Expr.tryAssert divAssertPart (.var r)

theorem assertDivFn_wf : assertDivFn.Wf := by hare_wf

theorem assertDivFn_aborts_on_err (m : Mem 64) :
    assertDivFn.wp
      (ValTagged.inj (ts := [.i32, errZero, errOvf]) (.there .here) (), ()) m
      (fun _ _ => False) (fun a m' => a = .errorAssertFail ∧ m' = m) := by
  unfold Func.wp Func.wpBody assertDivFn
  dsimp only [Expr.tryAssert, Expr.tryAssertArms, Expr.Wp, MatchArms.Wp]
  exact ⟨rfl, rfl⟩

theorem assertDivFn_unwraps_ok (m : Mem 64) :
    assertDivFn.wp
      (ValTagged.inj (ts := [.i32, errZero, errOvf]) .here 42#32, ()) m
      (fun v m' => v = 42#32 ∧ m' = m) (fun _ _ => False) := by
  unfold Func.wp Func.wpBody assertDivFn
  dsimp only [Expr.tryAssert, Expr.tryAssertArms, Expr.injectUnwrap, Expr.Wp, MatchArms.Wp]
  exact ⟨rfl, rfl⟩

/-! ## 5. Program 4: Labeled Block `yield`, `switch`, & `for ... else` (`done` Iterator) -/

/-- `fn switch_classify(x: u32) u32`: exhaustive `switch` with NO fallthrough (§6.7.45). -/
private def switchClassifyFn : Func [.u32] .u32 :=
  fun _ _ _ (x, ()) =>
    .switch_ (.var x)
      (.case 0#32 (u32 10#32)
        (.case 1#32 (u32 20#32)
          (.default (u32 99#32))))

theorem switchClassifyFn_wf : switchClassifyFn.Wf := by hare_wf

theorem switchClassifyFn_cases (m : Mem 64) :
    switchClassifyFn.wp (0#32, ()) m (fun v m' => v = 10#32 ∧ m' = m) (fun _ _ => False) ∧
    switchClassifyFn.wp (1#32, ()) m (fun v m' => v = 20#32 ∧ m' = m) (fun _ _ => False) ∧
    switchClassifyFn.wp (7#32, ()) m (fun v m' => v = 99#32 ∧ m' = m) (fun _ _ => False) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · unfold Func.wp Func.wpBody switchClassifyFn
    dsimp only [Expr.Wp, SwitchCases.Wp]
    simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte, and_self]
  · unfold Func.wp Func.wpBody switchClassifyFn
    dsimp only [Expr.Wp, SwitchCases.Wp]
    simp only [show (7#32 : BitVec 32) ≠ 0#32 by decide,
      show (7#32 : BitVec 32) ≠ 1#32 by decide, ↓reduceIte, and_self]

/-- `fn iter_countdown(n: u32, stopAt: u32) u32`:
Uses `forIter` (`for (let x => iter) ... else ...`) yielding `(u32 | done)` each step:
- If `x == stopAt`, executes `break` with `acc` (**skipping `else`**!),
- Otherwise adds `x` to `acc` and decrements `n`,
- When iterator produces `done`, executes `else` returning `acc + 1000`! -/
private def iterCountdownFn : Func [.u32, .u32] .u32 :=
  fun _ _ _ (n, stopAt, ()) =>
    Expr.forIter
      (.mkTuple (.cons (.var n) (.cons (u32 0#32) .nil)))
      (fun st =>
        letₕ cur := .projTuple .here (.var st);
        ifₕ (.var cur ==ₕ u32 0#32) thenₕ
          .mkTagged (.there .here) Expr.doneLit
        elseₕ
          .mkTagged .here (.var cur))
      (fun _ lBrk st x =>
        letₕ acc := .projTuple (.there .here) (.var st);
        ifₕ (.var x ==ₕ .var stopAt) thenₕ
          Expr.break_ lBrk (.var acc)
        elseₕ
          .mkTuple (.cons (.var x -ₕ u32 1#32) (.cons (.var acc +ₕ .var x) .nil)))
      (fun st =>
        letₕ acc := .projTuple (.there .here) (.var st);
        .var acc +ₕ u32 1000#32)

theorem iterCountdownFn_wf : iterCountdownFn.Wf := by hare_wf

/-- Normal `done` termination (`n = 3, stopAt = 99`): runs `3 + 2 + 1 = 6`, then enters `else`
returning `1006`! -/
theorem iterCountdownFn_done_runs_else (m : Mem 64) :
    iterCountdownFn.wp (3#32, 99#32, ()) m
      (fun v m' => v = 1006#32 ∧ m' = m) (fun _ _ => False) := by
  unfold Func.wp Func.wpBody iterCountdownFn Expr.forIter
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup]
  intro Inv hclosed
  have step0 : Inv (0#32, 6#32, ()) m := by
    apply hclosed
    dsimp only [Expr.Wp, ValTuple.get, BinOp.wp, CastOp.wp, HareCmp.evalBits, MatchArms.Wp, unwind]
    exact ⟨fun _ => ⟨by decide, rfl⟩, fun h => absurd h (by decide)⟩
  have step1 : Inv (1#32, 5#32, ()) m := by
    apply hclosed
    dsimp only [Expr.Wp, ExprList.Wp, ValTuple.get, ValTuple.ofTup, BinOp.wp, CastOp.wp,
      HareCmp.evalBits, MatchArms.Wp]
    exact ⟨fun h => absurd h (by decide), fun _ =>
      ⟨fun h => absurd h (by decide), fun _ => step0⟩⟩
  have step2 : Inv (2#32, 3#32, ()) m := by
    apply hclosed
    dsimp only [Expr.Wp, ExprList.Wp, ValTuple.get, ValTuple.ofTup, BinOp.wp, CastOp.wp,
      HareCmp.evalBits, MatchArms.Wp]
    exact ⟨fun h => absurd h (by decide), fun _ =>
      ⟨fun h => absurd h (by decide), fun _ => step1⟩⟩
  apply hclosed
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.get, ValTuple.ofTup, BinOp.wp, CastOp.wp,
    HareCmp.evalBits, MatchArms.Wp]
  exact ⟨fun h => absurd h (by decide), fun _ =>
    ⟨fun h => absurd h (by decide), fun _ => step2⟩⟩

/-- Early `break` (`n = 3, stopAt = 2`): adds `3`, then breaks at `2` returning `3` (**skipping
`else`'s `+ 1000`**!). -/
theorem iterCountdownFn_break_skips_else (m : Mem 64) :
    iterCountdownFn.wp (3#32, 2#32, ()) m
      (fun v m' => v = 3#32 ∧ m' = m) (fun _ _ => False) := by
  unfold Func.wp Func.wpBody iterCountdownFn Expr.forIter
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup]
  intro Inv hclosed
  have step2 : Inv (2#32, 3#32, ()) m := by
    apply hclosed
    dsimp only [Expr.Wp, ValTuple.get, BinOp.wp, CastOp.wp, HareCmp.evalBits, MatchArms.Wp, unwind]
    exact ⟨fun h => absurd h (by decide), fun _ =>
      ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide)⟩⟩
  apply hclosed
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.get, ValTuple.ofTup, BinOp.wp, CastOp.wp,
    HareCmp.evalBits, MatchArms.Wp]
  exact ⟨fun h => absurd h (by decide), fun _ =>
    ⟨fun h => absurd h (by decide), fun _ => step2⟩⟩

/-! ## 6. Program 5: Lexical Block-Scoped LIFO `defer` Across ALL Exit Paths (§6.7.49) -/

/-- Helper cleanup expression: `*p = *p * 10 + tag` (records exact execution order in base 10!). -/
private def logDigit {V L F} {retTy : HareTy} (p : V (.ptr .u64)) (tag : BitVec 64) :
    Expr V L F retTy .void :=
  .store (.var p) ((.deref (.var p) *ₕ u64 10#64) +ₕ u64 tag)

/-- 5a. Normal fallthrough LIFO: `defer log(1); defer log(2); 7` → returns `7`, `*p = 21`! -/
private def deferLifoNormalFn : Func [.ptr .u64] .u64 :=
  fun _ _ _ (p, ()) =>
    deferₕ logDigit p 1#64;
    deferₕ logDigit p 2#64;
    u64 7#64

theorem deferLifoNormalFn_wf : deferLifoNormalFn.Wf := by hare_wf

theorem deferLifoNormalFn_wp {p : NonNullPtr} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p.addr 0#64 ⋆ R) m) :
    deferLifoNormalFn.wp (p, ()) m
      (fun v m' => v = 7#64 ∧ (cell64 p.addr 21#64 ⋆ R) m') (fun _ _ => False) := by
  unfold Func.wp Func.wpBody deferLifoNormalFn logDigit
  dsimp only [Expr.Wp, BinOp.wp]
  refine ⟨0#64, loadHare_cell64 hm, ?_⟩
  obtain ⟨hok1, hm1⟩ := store_cell64 (0#64 * 10#64 + 2#64) hm
  refine ⟨hok1, 2#64, loadHare_cell64 (by simpa using hm1), ?_⟩
  obtain ⟨hok2, hm2⟩ := store_cell64 (2#64 * 10#64 + 1#64) hm1
  exact ⟨hok2, rfl, by simpa using hm2⟩

/-- 5b. Return-value evaluation order: `defer *p = 99; return *p` evaluates `*p` BEFORE defer! -/
private def deferReturnOrderFn : Func [.ptr .u64] .u64 :=
  fun _ _ _ (p, ()) =>
    deferₕ (.store (.var p) (u64 99#64));
    .ret (.deref (.var p))

theorem deferReturnOrderFn_wf : deferReturnOrderFn.Wf := by hare_wf

theorem deferReturnOrderFn_wp {p : NonNullPtr} {v0 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p.addr v0 ⋆ R) m) :
    deferReturnOrderFn.wp (p, ()) m
      (fun v m' => v = v0 ∧ (cell64 p.addr 99#64 ⋆ R) m') (fun _ _ => False) := by
  unfold Func.wp Func.wpBody deferReturnOrderFn
  dsimp only [Expr.Wp, unwind]
  refine ⟨v0, loadHare_cell64 hm, ?_⟩
  obtain ⟨hok, hm1⟩ := store_cell64 99#64 hm
  exact ⟨hok, rfl, hm1⟩

/-- 5c. Lexical block scoping with `yield`:
outer `defer log(9)`; inner `:blk { defer log(2); yield :blk, 10; }`; `log(5); return x`.
Exact trace: `0 → (inner defer on yield: 2) → (log(5): 25) → (outer defer on return: 259)`! -/
private def deferScopedYieldFn : Func [.ptr .u64] .u64 :=
  fun _ _ _ (p, ()) =>
    deferₕ logDigit p 9#64;
    letₕ x :=
      blockₕ blk =>
        deferₕ logDigit p 2#64;
        Expr.yield_ blk (u64 10#64);
    logDigit p 5#64 ;ₕ
    .ret (.var x)

theorem deferScopedYieldFn_wf : deferScopedYieldFn.Wf := by hare_wf

theorem deferScopedYieldFn_wp {p : NonNullPtr} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p.addr 0#64 ⋆ R) m) :
    deferScopedYieldFn.wp (p, ()) m
      (fun v m' => v = 10#64 ∧ (cell64 p.addr 259#64 ⋆ R) m') (fun _ _ => False) := by
  unfold Func.wp Func.wpBody deferScopedYieldFn logDigit
  dsimp only [Expr.Wp, Expr.seq, BinOp.wp, unwind]
  -- 1. Inner `yield :blk, 10` unwinds ONLY `log(2)`: 0 → 2
  refine ⟨0#64, loadHare_cell64 hm, ?_⟩
  obtain ⟨hok1, hm1⟩ := store_cell64 (0#64 * 10#64 + 2#64) hm
  refine ⟨hok1, ?_⟩
  -- 2. Outer body runs `log(5)`: 2 → 25
  refine ⟨2#64, loadHare_cell64 (by simpa using hm1), ?_⟩
  obtain ⟨hok2, hm2⟩ := store_cell64 (2#64 * 10#64 + 5#64) hm1
  refine ⟨hok2, ?_⟩
  -- 3. `return x` unwinds outer `log(9)`: 25 → 259
  refine ⟨25#64, loadHare_cell64 (by simpa using hm2), ?_⟩
  obtain ⟨hok3, hm3⟩ := store_cell64 (25#64 * 10#64 + 9#64) hm2
  exact ⟨hok3, rfl, by simpa using hm3⟩

/-- 5d. `defer` is SKIPPED on `abort` / failed `assert` (§6.7.22)! -/
private def deferAbortFn : Func [.ptr .u64, .bool] .u64 :=
  fun _ _ _ (p, ok, ()) =>
    deferₕ (.store (.var p) (u64 999#64));
    Expr.assert_ (.var ok) ;ₕ
    u64 1#64

theorem deferAbortFn_wf : deferAbortFn.Wf := by hare_wf

theorem deferAbortFn_skips_defer_on_assertFail {p : NonNullPtr} {v0 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell64 p.addr v0 ⋆ R) m) :
    deferAbortFn.wp (p, false, ()) m
      (fun _ _ => False) (fun a m' => a = .assertFail ∧ (cell64 p.addr v0 ⋆ R) m') := by
  unfold Func.wp Func.wpBody deferAbortFn
  dsimp only [Expr.Wp, Expr.seq, Expr.assert_]
  exact ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hm⟩⟩

/-- 5e. `defer` DOES run on `?` error propagation! -/
private abbrev TryDeferTy : HareTy := .tagged [.u64, errZero]

private def tryDeferPart : ErrPartition [.u64, errZero] [.u64] TryDeferTy :=
  .ok rfl (.err rfl (.union (.there .here)) .nil)

private def deferTryPropFn : Func [.ptr .u64, TryDeferTy] TryDeferTy :=
  fun _ _ _ (p, r, ()) =>
    deferₕ (.store (.var p) (u64 77#64));
    letₕ v := Expr.tryProp tryDeferPart (.var r);
    .mkTagged .here (.var v +ₕ u64 1#64)

theorem deferTryPropFn_wf : deferTryPropFn.Wf := by hare_wf

theorem deferTryPropFn_runs_defer_on_err {p : NonNullPtr} {v0 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell64 p.addr v0 ⋆ R) m) :
    deferTryPropFn.wp (p, ValTagged.inj (ts := [.u64, errZero]) (.there .here) (), ()) m
      (fun r m' => r = ValTagged.inj (ts := [.u64, errZero]) (.there .here) () ∧
        (cell64 p.addr 77#64 ⋆ R) m')
      (fun _ _ => False) := by
  unfold Func.wp Func.wpBody deferTryPropFn
  dsimp only [Expr.Wp]
  rw [wp_tryProp]
  dsimp only [Expr.Wp, ErrPartition.split, ErrInject.apply, unwind]
  obtain ⟨hok, hm1⟩ := store_cell64 77#64 hm
  exact ⟨hok, rfl, hm1⟩

/-- 5f. `HF-01` (§6.7.49.9): calling a `never`-returning function evaluates all call arguments
first (`0 → 2`), then unwinds active function-scope `defer`s (`2 → 21`) **before** entering
the `never` callee (`die` aborts with `.abortCall` at `*p = 21`)! -/
private def deferNeverCallMod : ClosedModule [([.ptr .u64], .void)] :=
  fun _ _ _ =>
    .letFn (as := [.u64]) (r := .never) "die"
      (fun (_, ()) => .abort .abortCall)
      fun fDie =>
    .letFn (as := [.ptr .u64]) (r := .void) "caller"
      (fun (p, ()) =>
        deferₕ logDigit p 1#64;
        .absurd (call1 fDie (logDigit p 2#64 ;ₕ u64 0#64)))
      fun fCaller =>
    .export_ (fCaller, ())

theorem deferNeverCallMod_wf : deferNeverCallMod.Wf := by
  hare_wf <;> (dsimp only; first | exact .nil | simp)

private def neverCallerSpec : FnSpec [.ptr .u64] .void :=
  fun (p, ()) m _ A =>
    ∃ (R : Mem 64 → Prop),
      (cell64 p.addr 0#64 ⋆ R) m ∧
      (∀ m', (cell64 p.addr 21#64 ⋆ R) m' → A .abortCall m')

private def dieSpec : FnSpec [.u64] .never :=
  fun (_, ()) m _ A => A .abortCall m

theorem deferNeverCallMod_wp : deferNeverCallMod.Wp (neverCallerSpec, ()) := by
  unfold ClosedModule.Wp deferNeverCallMod Module.Wp
  refine ⟨dieSpec, ?_, neverCallerSpec, ?_, ?_⟩
  · rintro ⟨_, ⟨⟩⟩ m _ A hA
    exact hA
  · rintro ⟨p, ⟨⟩⟩ m Q A ⟨R, hm, hA⟩
    unfold Func.wpBody logDigit
    dsimp only [Expr.Wp, ExprList.Wp, Expr.seq, BinOp.wp, unwindIfNever, unwind]
    -- 1. Call argument `{ logDigit p 2; 0 }` runs first (`0 → 2`)
    refine ⟨0#64, loadHare_cell64 hm, ?_⟩
    obtain ⟨hok1, hm1⟩ := store_cell64 (0#64 * 10#64 + 2#64) hm
    refine ⟨hok1, ?_⟩
    -- 2. Active `defer logDigit p 1` unwinds before entering `never` callee (`2 → 21`)
    refine ⟨2#64, loadHare_cell64 (by simpa using hm1), ?_⟩
    obtain ⟨hok2, hm2⟩ := store_cell64 (2#64 * 10#64 + 1#64) hm1
    refine ⟨hok2, ?_⟩
    -- 3. `die` executes `.abort .abortCall` at memory `*p = 21`
    dsimp only [unwind, dieSpec]
    exact ⟨neverPost, fun a m'' => a = .abortCall ∧ (cell64 p.addr 21#64 ⋆ R) m'',
      ⟨rfl, by simpa using hm2⟩, fun v _ _ => Empty.elim v,
      fun _ m'' ⟨ha, hm''⟩ => ha ▸ hA m'' hm''⟩
  · exact LeanQbe.T.TRel.cons
      (f := fun sig : FnSig => FnSpec sig.1 sig.2)
      (g := fun sig : FnSig => FnSpec sig.1 sig.2)
      (a := ([.ptr .u64], .void)) (as := [])
      (fun _ _ _ _ h => h) .nil

/-- 5g. `HF-07` (§6.7.51.7): `return` inside a `defer` cleanup is rejected by `Func.Wf`
(plain `defer return;` is already ill-typed via `retTy = .never`, and even `defer return abort();`
is rejected by `Expr.NoRet` in `Expr.Wf.defer_`). -/
private def deferRetAbortFn : Func [] .void :=
  fun _ _ _ () =>
    deferₕ (.ret (.abort .abortCall));
    Expr.voidLit

theorem deferRetAbortFn_not_wf : ¬ deferRetAbortFn.Wf := by
  intro hwf
  have h := hwf Val Val Label Label FnSpec FnSpec () ()
  cases h with
  | defer_ hnr _ _ _ => cases hnr

/-! ## 7. Program 6: Non-Null `*T`, `nullable *T`, `matchNull`, & `as *T` Abort -/

/-- `fn nullable_deref_or(p: nullable *u64, d: u64) u64`:
`match (p) { case null => d; case let q: *u64 => *q; }`. -/
private def nullableDerefOrFn : Func [.nullablePtr .u64, .u64] .u64 :=
  fun _ _ _ (p, d, ()) =>
    .matchNull (.var p) (.var d) (fun q => .deref (.var q))

theorem nullableDerefOrFn_wf : nullableDerefOrFn.Wf := by hare_wf

private theorem wp_matchNull_eq {retTy u t : HareTy} {ds : List DeferWp}
    {Q : Post t} {R : Post retTy} {A : AbortPost}
    (s : Expr Val Label FnSpec retTy (.nullablePtr u))
    (n : Expr Val Label FnSpec retTy t)
    (p : Val (.ptr u) → Expr Val Label FnSpec retTy t) (m : Mem 64) :
    Expr.Wp ds Q R A (.matchNull s n p) m =
      Expr.Wp ds (fun (x : Option NonNullPtr) m' =>
        match x with
        | none => Expr.Wp ds Q R A n m'
        | some nn => Expr.Wp ds Q R A (p nn) m') R A s m := by
  delta Expr.Wp; congr 4

theorem nullableDerefOrFn_null (d : BitVec 64) (m : Mem 64) :
    nullableDerefOrFn.wp (none, d, ()) m (fun v m' => v = d ∧ m' = m) (fun _ _ => False) := by
  unfold Func.wp Func.wpBody nullableDerefOrFn
  dsimp only [Expr.Wp]; rw [wp_matchNull_eq]; dsimp only [Expr.Wp]
  exact ⟨rfl, rfl⟩

theorem nullableDerefOrFn_some {p : NonNullPtr} {v d : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p.addr v ⋆ R) m) :
    nullableDerefOrFn.wp (some p, d, ()) m (fun r m' => r = v ∧ m' = m) (fun _ _ => False) := by
  unfold Func.wp Func.wpBody nullableDerefOrFn
  dsimp only [Expr.Wp]; rw [wp_matchNull_eq]; dsimp only [Expr.Wp]
  exact ⟨v, loadHare_cell64 hm, rfl, rfl⟩

/-- `fn cast_nonnull_deref(p: nullable *u64) u64 = *(p as *u64);` -/
private def castNonNullDerefFn : Func [.nullablePtr .u64] .u64 :=
  fun _ _ _ (p, ()) => .deref (.cast (.nullableToPtr .u64) (.var p))

theorem castNonNullDerefFn_aborts_on_null (m : Mem 64) :
    castNonNullDerefFn.wp (none, ()) m
      (fun _ _ => False) (fun a m' => a = .nullCastFail ∧ m' = m) :=
  ⟨rfl, rfl⟩

/-- `HF-03` (§6.7.36.3, §6.6.12.2): `fn uintptr_to_ptr(a: uintptr) *u64 = a: *u64;`
Type casts never abort at runtime: `a = 0` violates the `*T` non-null invariant and is UB
(`¬ wp`), whereas `a ≠ 0` succeeds with `⟨a, h⟩`. -/
private def uintptrToPtrFn : Func [.uintptr] (.ptr .u64) :=
  fun _ _ _ (a, ()) => .cast (.uintptrToPtr .u64) (.var a)

theorem uintptrToPtrFn_wf : uintptrToPtrFn.Wf := by hare_wf

theorem uintptrToPtrFn_zero_ub (m : Mem 64) (Q : Post (.ptr .u64)) (A : AbortPost) :
    ¬ uintptrToPtrFn.wp (0#64, ()) m Q A := by
  rintro ⟨hne, _⟩
  exact hne rfl

theorem uintptrToPtrFn_nonzero_ok {a : BitVec 64} (hne : a ≠ 0#64) (m : Mem 64) :
    uintptrToPtrFn.wp (a, ()) m (fun p m' => p = ⟨a, hne⟩ ∧ m' = m) (fun _ _ => False) :=
  ⟨hne, rfl, rfl⟩

/-! ## 8. Program 7: Multi-Function Acyclic `ClosedModule` -/

private abbrev ReadResTy : HareTy := .tagged [.u64, errOob]

private def readPart : ErrPartition [.u64, errOob] [.u64] ReadResTy :=
  .ok rfl (.err rfl (.union (.there .here)) .nil)

/-- 3-function acyclic Hare `ClosedModule`:
1. `safe_read(s: []u64, i: size) (u64 | err_oob)`: explicit bounds check returning `err_oob`.
2. `read_and_log(s: []u64, i: size, log: *u64) (u64 | err_oob)`: registers `defer *log = 1`,
   propagates `safe_read(s, i)?`, returns `val + 10`.
3. `entry(s: []u64, i: size, log: *u64) u64`: matches `read_and_log`, returning `0` on `err_oob`. -/
private def harePipelineMod :
    ClosedModule [([.slice .u64, .size, .ptr .u64], .u64)] :=
  fun _ _ _ =>
    .letFn (as := [.slice .u64, .size]) (r := ReadResTy) "safe_read"
      (fun (s, i, ()) =>
        ifₕ (.var i <ₕ .sliceLen (.var s)) thenₕ
          .mkTagged .here (.sliceIndex (.var s) (.var i))
        elseₕ
          .mkTagged (.there .here) (.const (t := errOob) ()))
      fun fSafeRead =>
    .letFn (as := [.slice .u64, .size, .ptr .u64]) (r := ReadResTy) "read_and_log"
      (fun (s, i, log, ()) =>
        deferₕ (.store (.var log) (u64 1#64));
        letₕ v := Expr.tryProp readPart (call2 fSafeRead (.var s) (.var i));
        .mkTagged .here (.var v +ₕ u64 10#64))
      fun fReadAndLog =>
    .letFn (as := [.slice .u64, .size, .ptr .u64]) (r := .u64) "entry"
      (fun (s, i, log, ()) =>
        .match_ (call3 fReadAndLog (.var s) (.var i) (.var log))
          (.cons (fun v => .var v)
            (.cons (fun _ => u64 0#64) .nil)))
      fun fEntry =>
    .export_ (fEntry, ())

theorem harePipelineMod_wf : harePipelineMod.Wf := by
  hare_wf <;> (dsimp only; first | exact .nil | simp)

private def entrySpec : FnSpec [.slice .u64, .size, .ptr .u64] .u64 :=
  fun (s, i, log, ()) m Q _ =>
    ∃ (p : NonNullPtr) (xs : List (BitVec 64)) (vLog : BitVec 64) (R : Mem 64 → Prop),
      s.data = some p ∧ s.len.toNat = xs.length ∧
      (array64 p.addr xs ⋆ cell64 log.addr vLog ⋆ R) m ∧
      (∀ m', (array64 p.addr xs ⋆ cell64 log.addr 1#64 ⋆ R) m' →
        if h : i.toNat < xs.length then Q (xs[i.toNat] + 10#64) m' else Q 0#64 m')

private def safeReadSpec : FnSpec [.slice .u64, .size] ReadResTy :=
  fun (s, i, ()) m Q _ =>
    ∃ (p : NonNullPtr) (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      s.data = some p ∧ s.len.toNat = xs.length ∧
      (array64 p.addr xs ⋆ R) m ∧
      if h : i.toNat < xs.length then
        Q (ValTagged.inj (ts := [.u64, errOob]) .here xs[i.toNat]) m
      else
        Q (ValTagged.inj (ts := [.u64, errOob]) (.there .here) ()) m

private def readAndLogSpec : FnSpec [.slice .u64, .size, .ptr .u64] ReadResTy :=
  fun (s, i, log, ()) m Q _ =>
    ∃ (p : NonNullPtr) (xs : List (BitVec 64)) (vLog : BitVec 64) (R : Mem 64 → Prop),
      s.data = some p ∧ s.len.toNat = xs.length ∧
      (array64 p.addr xs ⋆ cell64 log.addr vLog ⋆ R) m ∧
      (∀ m', (array64 p.addr xs ⋆ cell64 log.addr 1#64 ⋆ R) m' →
        if h : i.toNat < xs.length then
          Q (ValTagged.inj (ts := [.u64, errOob]) .here (xs[i.toNat] + 10#64)) m'
        else
          Q (ValTagged.inj (ts := [.u64, errOob]) (.there .here) ()) m')

theorem harePipelineMod_wp : harePipelineMod.Wp (entrySpec, ()) := by
  unfold ClosedModule.Wp harePipelineMod Module.Wp
  refine ⟨safeReadSpec, ?_, readAndLogSpec, ?_, entrySpec, ?_, ?_⟩
  · -- Proof of `safe_read`
    rintro ⟨s, i, ⟨⟩⟩ m Q A ⟨p, xs, R, hdata, hlen, hm, hpost⟩
    unfold Func.wpBody
    dsimp only [Expr.Wp, Expr.mkTagged, BinOp.wp, CastOp.wp, HareCmp.evalBits]
    constructor
    · intro hcmp
      have hi : i.toNat < s.len.toNat := by simpa [BitVec.ult] using hcmp
      have hix : i.toNat < xs.length := by omega
      simp only [hi, ↓reduceIte]
      refine ⟨p, xs[i.toNat], hdata, loadHare_array64 hix hm, ?_⟩
      simpa [hix] using hpost
    · intro hcmp
      have hnot : ¬ i.toNat < xs.length := by
        have : ¬ i.toNat < s.len.toNat := by simpa [BitVec.ult] using hcmp
        omega
      simpa [hnot] using hpost
  · -- Proof of `read_and_log` (composing `safe_read` + `?` + `defer`)
    rintro ⟨s, i, log, ⟨⟩⟩ m Q A ⟨p, xs, vLog, R, hdata, hlen, hm, hpost⟩
    unfold Func.wpBody
    dsimp only [Expr.Wp, ExprList.Wp, Expr.mkTagged]
    rw [wp_tryProp]
    dsimp only [Expr.Wp, ExprList.Wp]
    refine ⟨fun r m' => m' = m ∧
        (if h : i.toNat < xs.length then
          r = ValTagged.inj (ts := [.u64, errOob]) .here xs[i.toNat]
        else
          r = ValTagged.inj (ts := [.u64, errOob]) (.there .here) ()),
      fun _ _ => False, ?_, ?_, fun _ _ h => h.elim⟩
    · refine ⟨p, xs, cell64 log.addr vLog ⋆ R, hdata, hlen, ?_, ?_⟩
      · exact LeanQbe.T.sep_cast hm (by ac_rfl)
      · by_cases hix : i.toNat < xs.length
        · simp [hix]
        · simp [hix]
    · intro r m' ⟨hmEq, hr⟩
      subst hmEq
      have hmLog : (cell64 log.addr vLog ⋆ (array64 p.addr xs ⋆ R)) m' :=
        LeanQbe.T.sep_cast hm (by ac_rfl)
      obtain ⟨hok, hm1⟩ := store_cell64 1#64 hmLog
      have hm1' : (array64 p.addr xs ⋆ cell64 log.addr 1#64 ⋆ R)
          (storeMemHare m' .u64 log.addr 1#64) :=
        LeanQbe.T.sep_cast hm1 (by ac_rfl)
      by_cases hix : i.toNat < xs.length
      · simp only [hix, ↓reduceDIte] at hr
        subst hr
        dsimp only [ErrPartition.split, ValTagged.unwrap, Expr.Wp, BinOp.wp, CastOp.wp]
        refine ⟨hok, ?_⟩
        simpa [hix] using hpost _ hm1'
      · simp only [hix, ↓reduceDIte] at hr
        subst hr
        refine ⟨hok, ?_⟩
        change Q (ValTagged.inj (ts := [.u64, errOob]) (.there .here) ()) _
        simpa [hix] using hpost _ hm1'
  · -- Proof of `entry` (composing `read_and_log` + `match`)
    rintro ⟨s, i, log, ⟨⟩⟩ m Q A ⟨p, xs, vLog, R, hdata, hlen, hm, hpost⟩
    unfold Func.wpBody
    dsimp only [Expr.Wp, ExprList.Wp]
    refine ⟨fun r m' => (array64 p.addr xs ⋆ cell64 log.addr 1#64 ⋆ R) m' ∧
        (if h : i.toNat < xs.length then
          r = ValTagged.inj (ts := [.u64, errOob]) .here (xs[i.toNat] + 10#64)
        else
          r = ValTagged.inj (ts := [.u64, errOob]) (.there .here) ()),
      fun _ _ => False, ?_, ?_, fun _ _ h => h.elim⟩
    · refine ⟨p, xs, vLog, R, hdata, hlen, hm, fun m' hm' => ?_⟩
      by_cases hix : i.toNat < xs.length <;> simp [hix, hm']
    · intro r m' ⟨hm', hr⟩
      by_cases hix : i.toNat < xs.length
      · simp only [hix, ↓reduceDIte] at hr
        subst hr
        change Q (xs[i.toNat] + 10#64) m'
        simpa [hix] using hpost m' hm'
      · simp only [hix, ↓reduceDIte] at hr
        subst hr
        change Q 0#64 m'
        simpa [hix] using hpost m' hm'
  · exact LeanQbe.T.TRel.cons
      (f := fun sig : FnSig => FnSpec sig.1 sig.2)
      (g := fun sig : FnSig => FnSpec sig.1 sig.2)
      (a := ([.slice .u64, .size, .ptr .u64], .u64)) (as := [])
      (fun _ _ _ _ h => h) .nil

/-! ## 9. Kernel `#assert_std3` Axiom Audit (`<= std3`, `0` sorry, `0` unsafe) -/

-- Headline metatheorems (`Hare.Wf` & `Hare.Lemmas`)
#assert_std3 LeanQbe.T.Frontend.Hare.Expr.Wf.mono
#assert_std3 LeanQbe.T.Frontend.Hare.Expr.Wf.toSim
#assert_std3 LeanQbe.T.Frontend.Hare.Func.Wf.toSim
#assert_std3 LeanQbe.T.Frontend.Hare.ClosedModule.Wf.toSim
#assert_std3 LeanQbe.T.Frontend.Hare.loadHare_frame
#assert_std3 LeanQbe.T.Frontend.Hare.storeOkHare_frame
#assert_std3 LeanQbe.T.Frontend.Hare.storeMemHare_frame
#assert_std3 LeanQbe.T.Frontend.Hare.Expr.Sim.wp_mono
#assert_std3 LeanQbe.T.Frontend.Hare.Expr.Wp.mono
#assert_std3 LeanQbe.T.Frontend.Hare.Func.wp_mono
#assert_std3 LeanQbe.T.Frontend.Hare.Expr.Sim.wp_frame
#assert_std3 LeanQbe.T.Frontend.Hare.Expr.Wp.frame
#assert_std3 LeanQbe.T.Frontend.Hare.Func.wp_frame
#assert_std3 LeanQbe.T.Frontend.Hare.Expr.Wp.loop_elim
#assert_std3 LeanQbe.T.Frontend.Hare.Expr.Wp.loop_measure
#assert_std3 LeanQbe.T.Frontend.Hare.Expr.Wp.not_diverge
#assert_std3 LeanQbe.T.Frontend.Hare.wp_tryProp
#assert_std3 LeanQbe.T.Frontend.Hare.wp_tryAssert

-- Verified Hare example programs
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.runeRoundTripStoreFn_surrogate_ok
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.wrapAddOneFn_intMax_wraps
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.shlSignedFn_neg_flips_arith
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.shlUnsignedBySignedFn_neg_flips_logical
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.rawSdivFn_divZero_ub
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.rawSdivFn_intMin_neg1_ub
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.sliceSumFn_wp_framed
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.sliceGetAtLenFn_aborts_indexOob
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.subsliceBadFn_aborts_sliceOob
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.subsliceCapFn_harec_cap
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.sliceStoreOobBeforeRhsFn_aborts_before_tryProp
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.checkedDivFn_zero_err
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.checkedDivFn_ovf_err
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.checkedDivFn_ok
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.propagateDivFn_propagates_errZero
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.propagateDivFn_unwraps_ok
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.assertDivFn_aborts_on_err
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.switchClassifyFn_cases
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.iterCountdownFn_done_runs_else
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.iterCountdownFn_break_skips_else
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.deferLifoNormalFn_wp
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.deferReturnOrderFn_wp
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.deferScopedYieldFn_wp
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.deferAbortFn_skips_defer_on_assertFail
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.deferTryPropFn_runs_defer_on_err
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.deferNeverCallMod_wf
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.deferNeverCallMod_wp
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.deferRetAbortFn_not_wf
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.nullableDerefOrFn_some
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.castNonNullDerefFn_aborts_on_null
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.uintptrToPtrFn_zero_ub
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.uintptrToPtrFn_nonzero_ok
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.harePipelineMod_wf
#assert_std3 LeanQbeTest.T.HarePhoasSemTest.harePipelineMod_wp

end LeanQbeTest.T.HarePhoasSemTest
