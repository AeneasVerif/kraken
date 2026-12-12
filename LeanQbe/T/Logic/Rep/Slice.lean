/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Rep.Core
public import LeanQbe.T.Logic.Rep.Array
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Representation-Polymorphic Prefix-Slack Slices & `fixed_buffer` Contracts (`Logic.Rep.Slice`)

Zero-meta spatial slice/slack algebra and unified multi-ABI `fixed_buffer<T, N>` contracts:
* `arrayBySlack R N base xs`: initialized prefix `arrayBy R base xs` paired with `(N - xs.length)`
  uninitialized `R.size`-byte element slots (`peel_slot`, `open_slot_frame`, `snoc`, `to_region`,
  `c0Arr_to_arrayBySlack`).
* `Rep.outSlot` and `Rep.outPtrOf`: cast-free out-parameter slot helpers matching `Rep.retPost`
  across `.regHandle`, `.sroa`, and `.memOnly`.
* `fixedBufLenOff`, `FixedBufFits`, `FixedBufAt`, and representation-polymorphic `Spec`s
  (`fixedBufInitSpec`, `fixedBufSizeSpec`, `fixedBufPushSpec`, `fixedBufPopSpec`,
  `fixedBufClearSpec`, `fixedBufGetSpec`, `fixedBufAsSpanSpec`) covering all three C++0 ABI
  classes without case-splitting specifications.
-/

set_option autoImplicit false

namespace LeanQbe.T.Rep

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

/-! ## 1. Core Exposed Spatial Definitions & Multi-ABI `fixed_buffer<T, N>` Contracts -/

@[expose] public section

/-- Contiguous `xs : List α` followed by `(N - xs.length)` uninitialized `R.size`-byte slots. -/
def arrayBySlack {α : Type} (R : Rep α) (N : Nat) (base : BitVec 64) (xs : List α) :
    Mem 64 → Prop :=
  arrayBy R base xs ⋆
    region (base + BitVec.ofNat 64 (R.size * xs.length)) (R.size * (N - xs.length))

/-- Byte offset of `size_t len` inside `struct fixed_buffer<T, N> { T data[N]; size_t len; }`. -/
def fixedBufLenOff (elemBytes N : Nat) : Nat :=
  alignUp (elemBytes * N) 8

/-- Total byte footprint of `struct fixed_buffer<T, N>`, including trailing alignment padding
when `elemAlign` requires stricter alignment than `8`. Computes `Nat.lcm 8 a` via elementary
arithmetic so ground `simp` tactics (`Nat.reduceMul`/`Add`/`Sub`/`Div`) reduce it directly. -/
def fixedBufBytes (elemBytes N : Nat) (elemAlign : Nat := 8) : Nat :=
  let a := if elemAlign ≤ 8 then 8 else elemAlign
  let e1 := 1 - (a - (a / 2) * 2)
  let e2 := 1 - (a - (a / 4) * 4 + 3) / 4
  let e3 := 1 - (a - (a / 8) * 8 + 7) / 8
  alignUp (fixedBufLenOff elemBytes N + 8) ((8 * a) / (1 + e1 + 2 * e2 + 4 * e3))

/-- Address-space fit invariant for `fixed_buffer<T, N>` at `pBuf` (sealed `Prop` structure so
E-graph/And-splitting never unpacks bounds until requested). -/
structure FixedBufFits {α : Type} (R : BytesRep α) (N : Nat) (pBuf : BitVec 64) : Prop where
  elemFits  : R.Fits pBuf N
  lenOffFit : fixedBufBytes R.size N R.align < 2 ^ 64
  bufFit    : pBuf.toNat + fixedBufBytes R.size N R.align ≤ 2 ^ 64

/-- Representation-polymorphic spatial predicate for `fixed_buffer<T, N>` at `pBuf`. -/
def FixedBufAt {α : Type} (R : BytesRep α) (N : Nat)
    (pBuf : BitVec 64) (xs : List α) : Mem 64 → Prop :=
  let dataBytes := R.size * N
  let lenOff := fixedBufLenOff R.size N
  let totBytes := fixedBufBytes R.size N R.align
  arrayBySlack R.toRep N pBuf xs ⋆
    region (pBuf + BitVec.ofNat 64 dataBytes) (lenOff - dataBytes) ⋆
    cell64 (pBuf + BitVec.ofNat 64 lenOff) (BitVec.ofNat 64 xs.length) ⋆
    region (pBuf + BitVec.ofNat 64 (lenOff + 8)) (totBytes - (lenOff + 8))

/-- Pre-allocated destination slot for `.memOnly` out-pointer returns (`emp` for reg returns). -/
def Rep.outSlot {α : Type} (R : Rep α) : Tup Val R.abi.outParamTys → Mem 64 → Prop :=
  match R with
  | { abi := .regHandle _, .. } => fun _ => emp
  | { abi := .sroa _,      .. } => fun _ => emp
  | { abi := .memOnly, size := sz, .. } => fun outs => region outs.1 sz

/-- Extract `outPtr` from `Tup Val R.abi.outParamTys` (`0#64` for direct register returns). -/
def Rep.outPtrOf {α : Type} (R : Rep α) : Tup Val R.abi.outParamTys → BitVec 64 :=
  match R with
  | { abi := .regHandle _, .. } => fun _ => 0#64
  | { abi := .sroa _,      .. } => fun _ => 0#64
  | { abi := .memOnly,     .. } => fun outs => outs.1

/-- Function body `f` satisfies contract `spec` under environment `Γ` (matches `ModuleOk`). -/
abbrev FuncSatisfies {as rs : List Ty} (Γ : Env) (f : Func as rs) (spec : Spec as rs) : Prop :=
  ∀ xs m Q X, spec xs m Q X → Func.wp Γ f xs m Q X

/-- Environment `Γ` assigns contract `spec` to symbol `f` (auto-resolved by `fcall_rep`). -/
abbrev EnvHas {as bs : List Ty} (Γ : Env) (f : Sym) (spec : Spec as bs) : Prop :=
  ∀ xs m Q X, spec xs m Q X → Γ f as bs xs m Q X

/-- Polymorphic contract for `fixed_buffer<T, N>::init(fixed_buffer<T, N> * b)`. -/
def fixedBufInitSpec {α : Type} (R : BytesRep α) (N : Nat) : Spec [i64] [] :=
  fun (pBuf, ()) m Q _ =>
    ∃ (R_fr : Mem 64 → Prop),
      FixedBufFits R N pBuf ∧
      (region pBuf (fixedBufBytes R.size N R.align) ⋆ R_fr) m ∧
      ∀ m', (FixedBufAt R N pBuf [] ⋆ R_fr) m' → Q () m'

/-- Polymorphic contract for `fixed_buffer<T, N>::size() const`. -/
def fixedBufSizeSpec {α : Type} (R : BytesRep α) (N : Nat) : Spec [i64] [i64] :=
  fun (pBuf, ()) m Q _ =>
    ∃ (xs : List α) (R_fr : Mem 64 → Prop),
      FixedBufFits R N pBuf ∧
      xs.length ≤ N ∧
      (FixedBufAt R N pBuf xs ⋆ R_fr) m ∧
      ∀ r m',
        r = (BitVec.ofNat 64 xs.length, ()) →
        (FixedBufAt R N pBuf xs ⋆ R_fr) m' →
        Q r m'

/-- Unified polymorphic contract for `fixed_buffer<T, N>::push` (both full and non-full branches,
across `.regHandle`, `.sroa`, and `.memOnly`). -/
def fixedBufPushSpec {α : Type} (R : BytesRep α) (N : Nat) :
    Spec (i64 :: R.abi.valTys) [.bool] :=
  fun args m Q _ =>
    let pBuf := args.1
    let vArgs := args.2
    ∃ (xs : List α) (v : α) (R_fr : Mem 64 → Prop),
      FixedBufFits R N pBuf ∧
      xs.length ≤ N ∧
      (FixedBufAt R N pBuf xs ⋆ R.argPred vArgs v ⋆ R_fr) m ∧
      ∀ ok m',
        (ok = decide (xs.length < N) ∧
          (FixedBufAt R N pBuf (if xs.length < N then xs ++ [v] else xs) ⋆
            R.argPred vArgs v ⋆ R_fr) m') →
        Q (ok, ()) m'

/-- Unified polymorphic contract for `fixed_buffer<T, N>::get` (`.regHandle`/`.sroa` direct return
and `.memOnly` `get_out(i, outPtr)` via `Rep.outSlot` and `Rep.retPost`). -/
def fixedBufGetSpec {α : Type} (R : BytesRep α) (N : Nat) :
    Spec (i64 :: i64 :: R.abi.outParamTys) R.abi.retTys :=
  fun args m Q _ =>
    let pBuf := args.1
    let idx := args.2.1
    let outs := args.2.2
    ∃ (xs : List α) (R_fr : Mem 64 → Prop),
      FixedBufFits R N pBuf ∧
      xs.length ≤ N ∧
      idx.toNat < xs.length ∧
      (FixedBufAt R N pBuf xs ⋆ R.toRep.outSlot outs ⋆ R_fr) m ∧
      ∀ r m',
        R.toRep.retPost (R.toRep.outPtrOf outs)
          (fun a => pureSep (xs[idx.toNat]? = some a) ⋆ FixedBufAt R N pBuf xs ⋆ R_fr) r m' →
        Q r m'

/-- Polymorphic contract for `fixed_buffer<T, N>::pop()` (`bool`, returns `false` if empty). -/
def fixedBufPopSpec {α : Type} (R : BytesRep α) (N : Nat) : Spec [i64] [.bool] :=
  fun (pBuf, ()) m Q _ =>
    ∃ (xs : List α) (R_fr : Mem 64 → Prop),
      FixedBufFits R N pBuf ∧
      xs.length ≤ N ∧
      (FixedBufAt R N pBuf xs ⋆ R_fr) m ∧
      ∀ ok m',
        (ok = decide (0 < xs.length) ∧
          (FixedBufAt R N pBuf (if 0 < xs.length then xs.dropLast else xs) ⋆ R_fr) m') →
        Q (ok, ()) m'

/-- Polymorphic contract for `fixed_buffer<T, N>::clear()` (resets buffer length to `0`). -/
def fixedBufClearSpec {α : Type} (R : BytesRep α) (N : Nat) : Spec [i64] [] :=
  fun (pBuf, ()) m Q _ =>
    ∃ (xs : List α) (R_fr : Mem 64 → Prop),
      FixedBufFits R N pBuf ∧
      xs.length ≤ N ∧
      (FixedBufAt R N pBuf xs ⋆ R_fr) m ∧
      ∀ m', (FixedBufAt R N pBuf [] ⋆ R_fr) m' → Q () m'

/-- Polymorphic contract for `fixed_buffer<T, N>::as_span()` returning `(pBuf, len)` (`span<T>`).
-/
def fixedBufAsSpanSpec {α : Type} (R : BytesRep α) (N : Nat) : Spec [i64] [i64, i64] :=
  fun (pBuf, ()) m Q _ =>
    ∃ (xs : List α) (R_fr : Mem 64 → Prop),
      FixedBufFits R N pBuf ∧
      xs.length ≤ N ∧
      (FixedBufAt R N pBuf xs ⋆ R_fr) m ∧
      ∀ r m',
        r = (pBuf, BitVec.ofNat 64 xs.length, ()) →
        (FixedBufAt R N pBuf xs ⋆ R_fr) m' →
        Q r m'

end

/-! ## 2. Zero-Meta Region, `arrayBySlack`, and `FixedBufAt` Kernel Theorems -/

public section

theorem le_fixedBufLenOff (elemBytes N : Nat) :
    elemBytes * N ≤ fixedBufLenOff elemBytes N :=
  le_alignUp (elemBytes * N) (by decide)

theorem fixedBufLenOff_lt_add8 (elemBytes N : Nat) :
    fixedBufLenOff elemBytes N < elemBytes * N + 8 := by
  dsimp only [fixedBufLenOff, alignUp]
  omega

theorem fixedBufLenOff_dvd8 (elemBytes N : Nat) :
    8 ∣ fixedBufLenOff elemBytes N :=
  alignUp_dvd (elemBytes * N) 8

theorem le_fixedBufBytes (elemBytes N elemAlign : Nat) :
    fixedBufLenOff elemBytes N + 8 ≤ fixedBufBytes elemBytes N elemAlign := by
  dsimp only [fixedBufBytes]
  refine le_alignUp _ ?_
  have ha : 8 ≤ (if elemAlign ≤ 8 then 8 else elemAlign) := by split <;> omega
  generalize (if elemAlign ≤ 8 then 8 else elemAlign) = a at ha ⊢
  exact Nat.div_pos (by omega) (by omega)

theorem FixedBufFits.cap_lt {α : Type} {R : BytesRep α} {N : Nat} {pBuf : BitVec 64}
    (hf : FixedBufFits R N pBuf) : N < 2 ^ 64 := by
  have hpos := R.size_pos
  have h1 : 1 * N ≤ R.size * N := Nat.mul_le_mul_right N hpos
  have h2 := hf.elemFits.1
  omega

theorem FixedBufFits.data_le {α : Type} {R : BytesRep α} {N : Nat} {pBuf : BitVec 64}
    (hf : FixedBufFits R N pBuf) : R.size * N ≤ 2 ^ 64 :=
  Nat.le_of_lt hf.elemFits.1

theorem FixedBufFits.len_toNat {α : Type} {R : BytesRep α} {N k : Nat} {pBuf : BitVec 64}
    (hf : FixedBufFits R N pBuf) (hk : k ≤ N) :
    (BitVec.ofNat 64 k).toNat = k := by
  have hlt : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk hf.cap_lt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem FixedBufFits.slot_ptr_eq {α : Type} {R : BytesRep α} {N k : Nat} {pBuf : BitVec 64}
    (hf : FixedBufFits R N pBuf) (hk : k < N) :
    pBuf + BitVec.ofNat 64 k * BitVec.ofNat 64 R.size =
      pBuf + BitVec.ofNat 64 (R.size * k) := by
  have htn : (BitVec.ofNat 64 k).toNat = k := hf.len_toNat (Nat.le_of_lt hk)
  have hptr := hf.elemFits.ptr_index_eq (i := BitVec.ofNat 64 k) (by rw [htn]; exact hk)
  rwa [htn] at hptr

@[simp] theorem arrayBySlack_nil {α : Type} (R : Rep α) (N : Nat) (base : BitVec 64) :
    arrayBySlack R N base [] = region base (R.size * N) := by
  dsimp only [arrayBySlack]
  simp only [arrayBy_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sep]

theorem arrayBySlack_full {α : Type} (R : Rep α) (N : Nat) (base : BitVec 64) (xs : List α)
    (hfull : xs.length = N) :
    arrayBySlack R N base xs = arrayBy R base xs := by
  dsimp only [arrayBySlack]
  rw [hfull, Nat.sub_self, Nat.mul_zero, region_zero_eq, sep_emp]

theorem arrayBySlack_peel_slot {α : Type} (R : Rep α) {N : Nat} (base : BitVec 64) (xs : List α)
    (hlt : xs.length < N) (hfit : R.size * N ≤ 2 ^ 64) :
    arrayBySlack R N base xs =
      (region (base + BitVec.ofNat 64 (R.size * xs.length)) R.size ⋆
        arrayBy R base xs ⋆
        region (base + BitVec.ofNat 64 (R.size * (xs.length + 1)))
          (R.size * (N - (xs.length + 1)))) := by
  dsimp only [arrayBySlack]
  have hrem : R.size * (N - xs.length) = R.size + R.size * (N - (xs.length + 1)) := by
    have hsub : N - xs.length = 1 + (N - (xs.length + 1)) := by omega
    rw [hsub, Nat.mul_add, Nat.mul_one]
  have hremFit : R.size + R.size * (N - (xs.length + 1)) ≤ 2 ^ 64 := by
    have hle : N - xs.length ≤ N := Nat.sub_le N xs.length
    have hmul : R.size * (N - xs.length) ≤ R.size * N := Nat.mul_le_mul_left R.size hle
    omega
  rw [hrem, region_split_add _ R.size _ hremFit, BitVec.add_assoc, ← BitVec.ofNat_add,
    show R.size * xs.length + R.size = R.size * (xs.length + 1) by
      rw [Nat.mul_add, Nat.mul_one],
    ← sep_assoc, sep_comm (arrayBy R base xs)]

theorem arrayBySlack_open_slot_frame {α : Type} (R : BytesRep α) {N : Nat} {base : BitVec 64}
    {xs : List α} {F : Mem 64 → Prop} {m : Mem 64}
    (hlt : xs.length < N) (hfit : R.size * N ≤ 2 ^ 64)
    (hm : (arrayBySlack R.toRep N base xs ⋆ F) m)
    (hSurj : R.surjective = true := by decide) :
    ∃ slot : α,
      (R.atPtr (base + BitVec.ofNat 64 (R.size * xs.length)) slot ⋆
        (arrayBy R.toRep base xs ⋆
          region (base + BitVec.ofNat 64 (R.size * (xs.length + 1)))
            (R.size * (N - (xs.length + 1))) ⋆ F)) m := by
  have hm' : (region (base + BitVec.ofNat 64 (R.size * xs.length)) R.size ⋆
      (arrayBy R.toRep base xs ⋆
        region (base + BitVec.ofNat 64 (R.size * (xs.length + 1)))
          (R.size * (N - (xs.length + 1))) ⋆ F)) m := by
    rw [arrayBySlack_peel_slot R.toRep base xs hlt hfit] at hm
    exact sep_cast hm (by ac_rfl)
  exact R.of_region_frame hm' hSurj

theorem arrayBySlack_snoc {α : Type} (R : Rep α) (N : Nat) (base : BitVec 64)
    (xs : List α) (v : α) :
    (R.atPtr (base + BitVec.ofNat 64 (R.size * xs.length)) v ⋆
      arrayBy R base xs ⋆
      region (base + BitVec.ofNat 64 (R.size * (xs.length + 1)))
        (R.size * (N - (xs.length + 1)))) =
      arrayBySlack R N base (xs ++ [v]) := by
  dsimp only [arrayBySlack]
  rw [arrayBy_append_singleton, List.length_append, List.length_singleton]
  ac_rfl

theorem arrayBySlack_to_region {α : Type} (R : BytesRep α) {N : Nat} {base : BitVec 64}
    {xs : List α} {m : Mem 64} (hle : xs.length ≤ N) (hfit : R.size * N ≤ 2 ^ 64)
    (hm : arrayBySlack R.toRep N base xs m) :
    region base (R.size * N) m := by
  have hxFit : R.size * xs.length ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul_left R.size hle) hfit
  have hsum : R.size * xs.length + R.size * (N - xs.length) = R.size * N := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hle]
  have hm' : (region base (R.size * xs.length) ⋆
      region (base + BitVec.ofNat 64 (R.size * xs.length)) (R.size * (N - xs.length))) m :=
    sep_mono (fun _ => arrayBy_to_region R hxFit) hm
  rwa [← region_split_add base (R.size * xs.length) (R.size * (N - xs.length)) (by omega),
    hsum] at hm'

theorem c0Arr_to_arrayBySlack {α : Type} (R : BytesRep α) {N : Nat} (base : BitVec 64)
    (arr : C0Arr α N) (k : Nat) (hk : k ≤ N) (hfit : R.size * N ≤ 2 ^ 64)
    {m : Mem 64} (hm : bytes base (c0ArrToBytes R.toBytes arr) m) :
    arrayBySlack R.toRep N base (arr.toList.take k) m := by
  rw [bytes_c0Arr_eq_arrayBy R base arr hfit] at hm
  have hlen : arr.toList.length = N := arr.length_toList
  have htkLen : (arr.toList.take k).length = k := List.length_take_of_le (by omega)
  have hdpLen : (arr.toList.drop k).length = N - k := by rw [List.length_drop, hlen]
  conv at hm => arg 3; rw [← List.take_append_drop k arr.toList]
  rw [arrayBy_append, htkLen] at hm
  have hdpFit : R.size * (arr.toList.drop k).length ≤ 2 ^ 64 := by
    rw [hdpLen]
    exact Nat.le_trans (Nat.mul_le_mul_left R.size (Nat.sub_le N k)) hfit
  dsimp only [arrayBySlack]
  rw [htkLen]
  exact sep_mono_r (fun _ h => hdpLen ▸ arrayBy_to_region R hdpFit h) hm

theorem FixedBufAt.open_init_frame {α : Type} (R : BytesRep α) (N : Nat)
    {pBuf : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hf : FixedBufFits R N pBuf)
    (hm : (region pBuf (fixedBufBytes R.size N R.align) ⋆ F) m) :
    ∃ oldLen : BitVec 64,
      (cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) oldLen ⋆
        (region pBuf (fixedBufLenOff R.size N) ⋆
          region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
            (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆ F)) m := by
  have hfb : fixedBufBytes R.size N R.align ≤ 2 ^ 64 := Nat.le_of_lt hf.lenOffFit
  have hle : fixedBufLenOff R.size N + 8 ≤ fixedBufBytes R.size N R.align :=
    le_fixedBufBytes R.size N R.align
  have hreg : region pBuf (fixedBufBytes R.size N R.align) =
      (region pBuf (fixedBufLenOff R.size N) ⋆
        region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) 8 ⋆
        region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
          (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8))) := by
    have h1 := region_split_add pBuf (fixedBufLenOff R.size N + 8)
      (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) (by omega)
    rw [Nat.add_sub_of_le hle] at h1
    rw [h1, region_split_add pBuf (fixedBufLenOff R.size N) 8 (by omega), sep_assoc]
  rw [hreg] at hm
  have hm' : (region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) 8 ⋆
      (region pBuf (fixedBufLenOff R.size N) ⋆
        region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
          (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  exact BytesRep.u64.of_region_frame hm'

theorem FixedBufAt.close_init_frame {α : Type} (R : BytesRep α) (N : Nat)
    {pBuf : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hf : FixedBufFits R N pBuf)
    (hm : (cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) 0#64 ⋆
      (region pBuf (fixedBufLenOff R.size N) ⋆
        region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
          (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆ F)) m) :
    (FixedBufAt R N pBuf [] ⋆ F) m := by
  have hle : R.size * N ≤ fixedBufLenOff R.size N := le_fixedBufLenOff R.size N
  have hsplit : fixedBufLenOff R.size N =
      R.size * N + (fixedBufLenOff R.size N - R.size * N) := (Nat.add_sub_of_le hle).symm
  have hfb : fixedBufBytes R.size N R.align ≤ 2 ^ 64 := Nat.le_of_lt hf.lenOffFit
  have htot := le_fixedBufBytes R.size N R.align
  have hloFit : fixedBufLenOff R.size N ≤ 2 ^ 64 := by omega
  have hregEq : region pBuf (fixedBufLenOff R.size N) =
      (region pBuf (R.size * N) ⋆
        region (pBuf + BitVec.ofNat 64 (R.size * N)) (fixedBufLenOff R.size N - R.size * N)) := by
    have h1 := region_split_add pBuf (R.size * N) (fixedBufLenOff R.size N - R.size * N) (by omega)
    rwa [← hsplit] at h1
  dsimp only [FixedBufAt]
  rw [arrayBySlack_nil, List.length_nil]
  rw [hregEq] at hm
  exact sep_cast hm (by ac_rfl)

theorem FixedBufAt.open_push_slot_frame {α : Type} (R : BytesRep α) {N : Nat}
    {pBuf : BitVec 64} {xs : List α} {F : Mem 64 → Prop} {m : Mem 64}
    (hf : FixedBufFits R N pBuf) (hlt : xs.length < N)
    (hm : (FixedBufAt R N pBuf xs ⋆ F) m)
    (hSurj : R.surjective = true := by decide) :
    ∃ slot : α,
      (R.atPtr (pBuf + BitVec.ofNat 64 (R.size * xs.length)) slot ⋆
        cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N))
          (BitVec.ofNat 64 xs.length) ⋆
        (arrayBy R.toRep pBuf xs ⋆
          region (pBuf + BitVec.ofNat 64 (R.size * (xs.length + 1)))
            (R.size * (N - (xs.length + 1))) ⋆
          region (pBuf + BitVec.ofNat 64 (R.size * N))
            (fixedBufLenOff R.size N - R.size * N) ⋆
          region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
            (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆ F)) m := by
  dsimp only [FixedBufAt] at hm
  have hm1 : (arrayBySlack R.toRep N pBuf xs ⋆
      (region (pBuf + BitVec.ofNat 64 (R.size * N)) (fixedBufLenOff R.size N - R.size * N) ⋆
        cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) (BitVec.ofNat 64 xs.length) ⋆
        region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
          (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨slot, hslot⟩ := arrayBySlack_open_slot_frame R hlt hf.data_le hm1 hSurj
  exact ⟨slot, sep_cast hslot (by ac_rfl)⟩

theorem FixedBufAt.close_push_slot_frame {α : Type} (R : BytesRep α) {N : Nat}
    {pBuf : BitVec 64} {xs : List α} {v : α} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (R.atPtr (pBuf + BitVec.ofNat 64 (R.size * xs.length)) v ⋆
      cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N))
        (BitVec.ofNat 64 (xs.length + 1)) ⋆
      (arrayBy R.toRep pBuf xs ⋆
        region (pBuf + BitVec.ofNat 64 (R.size * (xs.length + 1)))
          (R.size * (N - (xs.length + 1))) ⋆
        region (pBuf + BitVec.ofNat 64 (R.size * N))
          (fixedBufLenOff R.size N - R.size * N) ⋆
        region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
          (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆ F)) m) :
    (FixedBufAt R N pBuf (xs ++ [v]) ⋆ F) m := by
  dsimp only [FixedBufAt]
  rw [← arrayBySlack_snoc R.toRep N pBuf xs v, List.length_append, List.length_singleton]
  exact sep_cast hm (by ac_rfl)

theorem pureSep_mid_prop {φ : Prop} {P Q : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ pureSep φ ⋆ Q) m) : φ := by
  rw [sep_comm P (pureSep φ), sep_assoc] at h
  exact (pureSep_sep_l.mp h).1

theorem FixedBufAt.open_push_arg_frame {α : Type} (R : BytesRep α) {N : Nat}
    {pBuf : BitVec 64} {xs : List α} {A F : Mem 64 → Prop} {m : Mem 64}
    (hf : FixedBufFits R N pBuf) (hlt : xs.length < N)
    (hm : (FixedBufAt R N pBuf xs ⋆ A ⋆ F) m)
    (hSurj : R.surjective = true := by decide) :
    ∃ slot : α,
      (R.atPtr (pBuf + BitVec.ofNat 64 (R.size * xs.length)) slot ⋆
        cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N))
          (BitVec.ofNat 64 xs.length) ⋆
        (arrayBy R.toRep pBuf xs ⋆
          region (pBuf + BitVec.ofNat 64 (R.size * (xs.length + 1)))
            (R.size * (N - (xs.length + 1))) ⋆
          region (pBuf + BitVec.ofNat 64 (R.size * N))
            (fixedBufLenOff R.size N - R.size * N) ⋆
          region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
            (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆
          (A ⋆ F))) m := by
  rw [sep_assoc] at hm
  exact FixedBufAt.open_push_slot_frame R hf hlt hm hSurj

theorem FixedBufAt.close_push_arg_frame {α : Type} (R : BytesRep α) {N : Nat}
    {pBuf : BitVec 64} {xs : List α} {v : α} {A F : Mem 64 → Prop} {m : Mem 64}
    (hm : (R.atPtr (pBuf + BitVec.ofNat 64 (R.size * xs.length)) v ⋆
      cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N))
        (BitVec.ofNat 64 (xs.length + 1)) ⋆
      (arrayBy R.toRep pBuf xs ⋆
        region (pBuf + BitVec.ofNat 64 (R.size * (xs.length + 1)))
          (R.size * (N - (xs.length + 1))) ⋆
        region (pBuf + BitVec.ofNat 64 (R.size * N))
          (fixedBufLenOff R.size N - R.size * N) ⋆
        region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
          (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆
        (A ⋆ F))) m) :
    (FixedBufAt R N pBuf (xs ++ [v]) ⋆ A ⋆ F) m := by
  rw [sep_assoc]
  exact FixedBufAt.close_push_slot_frame R hm

theorem FixedBufAt.to_region {α : Type} (R : BytesRep α) {N : Nat} {pBuf : BitVec 64}
    {xs : List α} {m : Mem 64} (hf : FixedBufFits R N pBuf) (hle : xs.length ≤ N)
    (hm : FixedBufAt R N pBuf xs m) :
    region pBuf (fixedBufBytes R.size N R.align) m := by
  dsimp only [FixedBufAt] at hm
  have hm0 : (region pBuf (R.size * N) ⋆
      region (pBuf + BitVec.ofNat 64 (R.size * N)) (fixedBufLenOff R.size N - R.size * N) ⋆
      region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) 8 ⋆
      region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
        (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8))) m := by
    refine sep_mono2 (sep_mono2 (sep_mono2 ?_ (fun _ h => h)) ?_) (fun _ h => h) m hm
    · exact fun _ h => arrayBySlack_to_region R hle hf.data_le h
    · exact fun _ h => ⟨_, Int.toBytes_length 8 _, h.symm⟩
  have hleOff : R.size * N ≤ fixedBufLenOff R.size N := le_fixedBufLenOff R.size N
  have hleTot : fixedBufLenOff R.size N + 8 ≤ fixedBufBytes R.size N R.align :=
    le_fixedBufBytes R.size N R.align
  have hfb : fixedBufBytes R.size N R.align ≤ 2 ^ 64 := Nat.le_of_lt hf.lenOffFit
  have hm1 : ((region pBuf (R.size * N) ⋆
      region (pBuf + BitVec.ofNat 64 (R.size * N)) (fixedBufLenOff R.size N - R.size * N)) ⋆
      region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) 8 ⋆
      region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
        (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8))) m :=
    sep_cast hm0 (by ac_rfl)
  rw [← region_split_add pBuf (R.size * N) _ (by omega), Nat.add_sub_of_le hleOff] at hm1
  have hm2 : ((region pBuf (fixedBufLenOff R.size N) ⋆
      region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) 8) ⋆
      region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
        (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8))) m :=
    sep_cast hm1 (by ac_rfl)
  rw [← region_split_add pBuf (fixedBufLenOff R.size N) 8 (by omega),
    ← region_split_add pBuf (fixedBufLenOff R.size N + 8) _ (by omega),
    Nat.add_sub_of_le hleTot] at hm2
  exact hm2

theorem FixedBufAt.of_record_padded_tail {α : Type} (R : BytesRep α) {N : Nat}
    (pBuf : BitVec 64) (data : C0Arr α N) (padBytes tailBytes : List UInt8) (len : BitVec 64)
    (hf : FixedBufFits R N pBuf) (hlen : len.toNat ≤ N)
    (hpad : padBytes.length = fixedBufLenOff R.size N - R.size * N)
    (htail : tailBytes.length = fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8))
    {m : Mem 64}
    (hm : bytes pBuf
      (c0ArrToBytes R.toBytes data ++ (padBytes ++ (Int.toBytes 8 len.toInt ++ tailBytes))) m) :
    FixedBufAt R N pBuf (data.toList.take len.toNat) m := by
  rw [← List.append_assoc, ← List.append_assoc] at hm
  have harrLen : (c0ArrToBytes R.toBytes data).length = R.size * N :=
    c0ArrToBytes_length R.size N R.toBytes R.toBytes_length data
  have hleOff : R.size * N ≤ fixedBufLenOff R.size N := le_fixedBufLenOff R.size N
  have hleTot : fixedBufLenOff R.size N + 8 ≤ fixedBufBytes R.size N R.align :=
    le_fixedBufBytes R.size N R.align
  have hfb : fixedBufBytes R.size N R.align ≤ 2 ^ 64 := Nat.le_of_lt hf.lenOffFit
  have hpreLen : (c0ArrToBytes R.toBytes data ++ padBytes).length = fixedBufLenOff R.size N := by
    rw [List.length_append, harrLen, hpad, Nat.add_sub_of_le hleOff]
  have hpre8Len :
      ((c0ArrToBytes R.toBytes data ++ padBytes) ++ Int.toBytes 8 len.toInt).length =
        fixedBufLenOff R.size N + 8 := by
    rw [List.length_append, hpreLen, Int.toBytes_length]
  have h0 : (bytes pBuf ((c0ArrToBytes R.toBytes data ++ padBytes) ++ Int.toBytes 8 len.toInt) ⋆
      bytes (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8)) tailBytes) m := by
    unfold bytes at hm
    rw [Mem.At_append_sep _ _ pBuf (by rw [hpre8Len, htail]; omega), hpre8Len] at hm
    exact hm
  have h1 : ((bytes pBuf (c0ArrToBytes R.toBytes data ++ padBytes) ⋆
      cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) len) ⋆
      bytes (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8)) tailBytes) m := by
    refine sep_mono (fun _ h => ?_) h0
    unfold bytes at h
    rw [Mem.At_append_sep _ _ pBuf (by rw [hpreLen, Int.toBytes_length]; omega), hpreLen] at h
    exact h
  have h2 : (((bytes pBuf (c0ArrToBytes R.toBytes data) ⋆
      bytes (pBuf + BitVec.ofNat 64 (R.size * N)) padBytes) ⋆
      cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) len) ⋆
      bytes (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8)) tailBytes) m := by
    refine sep_mono (fun _ => sep_mono (fun _ h => ?_)) h1
    unfold bytes at h
    rw [Mem.At_append_sep _ _ pBuf (by rw [harrLen, hpad]; omega), harrLen] at h
    exact h
  have htkLen : (data.toList.take len.toNat).length = len.toNat :=
    List.length_take_of_le (by rw [data.length_toList]; exact hlen)
  have hlenEq : BitVec.ofNat 64 (data.toList.take len.toNat).length = len := by
    rw [htkLen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  dsimp only [FixedBufAt]
  rw [hlenEq]
  have h3 : (((arrayBySlack R.toRep N pBuf (data.toList.take len.toNat) ⋆
      region (pBuf + BitVec.ofNat 64 (R.size * N)) (fixedBufLenOff R.size N - R.size * N)) ⋆
      cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) len) ⋆
      region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
        (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8))) m :=
    sep_mono2
      (fun _ => sep_mono (sep_mono2
        (fun _ => c0Arr_to_arrayBySlack R pBuf data len.toNat hlen hf.data_le)
        (fun _ hp => ⟨padBytes, hpad, hp.symm⟩)))
      (fun _ ht => ⟨tailBytes, htail, ht.symm⟩) m h2
  exact sep_cast h3 (by ac_rfl)

theorem FixedBufAt.of_record_padded {α : Type} (R : BytesRep α) {N : Nat}
    (pBuf : BitVec 64) (data : C0Arr α N) (padBytes : List UInt8) (len : BitVec 64)
    (hf : FixedBufFits R N pBuf) (hlen : len.toNat ≤ N)
    (hpad : padBytes.length = fixedBufLenOff R.size N - R.size * N)
    (htail : fixedBufBytes R.size N R.align = fixedBufLenOff R.size N + 8)
    {m : Mem 64}
    (hm : bytes pBuf (c0ArrToBytes R.toBytes data ++ (padBytes ++ Int.toBytes 8 len.toInt)) m) :
    FixedBufAt R N pBuf (data.toList.take len.toNat) m :=
  FixedBufAt.of_record_padded_tail R pBuf data padBytes [] len hf hlen hpad (by simp [htail])
    (by simpa only [List.append_nil] using hm)

theorem FixedBufAt.of_record_unpadded {α : Type} (R : BytesRep α) {N : Nat}
    (pBuf : BitVec 64) (data : C0Arr α N) (len : BitVec 64)
    (hf : FixedBufFits R N pBuf) (hlen : len.toNat ≤ N)
    (halign : fixedBufLenOff R.size N = R.size * N)
    (htail : fixedBufBytes R.size N R.align = fixedBufLenOff R.size N + 8)
    {m : Mem 64}
    (hm : bytes pBuf (c0ArrToBytes R.toBytes data ++ Int.toBytes 8 len.toInt) m) :
    FixedBufAt R N pBuf (data.toList.take len.toNat) m :=
  FixedBufAt.of_record_padded R pBuf data [] len hf hlen (by simp [halign]) htail hm

theorem FixedBufAt.snoc_eq {α : Type} (R : BytesRep α) (N : Nat)
    (pBuf : BitVec 64) (xs : List α) (v : α) :
    FixedBufAt R N pBuf (xs ++ [v]) =
      (R.atPtr (pBuf + BitVec.ofNat 64 (R.size * xs.length)) v ⋆
        cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N))
          (BitVec.ofNat 64 (xs.length + 1)) ⋆
        (arrayBy R.toRep pBuf xs ⋆
          region (pBuf + BitVec.ofNat 64 (R.size * (xs.length + 1)))
            (R.size * (N - (xs.length + 1))) ⋆
          region (pBuf + BitVec.ofNat 64 (R.size * N))
            (fixedBufLenOff R.size N - R.size * N) ⋆
          region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
            (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)))) := by
  dsimp only [FixedBufAt]
  rw [← arrayBySlack_snoc R.toRep N pBuf xs v, List.length_append, List.length_singleton]
  ac_rfl

theorem FixedBufAt.pop_frame {α : Type} (R : BytesRep α) {N : Nat}
    {pBuf : BitVec 64} {xs : List α} {v : α} {F : Mem 64 → Prop} {m : Mem 64}
    (hf : FixedBufFits R N pBuf) (hlt : xs.length < N)
    (hm : (R.atPtr (pBuf + BitVec.ofNat 64 (R.size * xs.length)) v ⋆
      cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) (BitVec.ofNat 64 xs.length) ⋆
      (arrayBy R.toRep pBuf xs ⋆
        region (pBuf + BitVec.ofNat 64 (R.size * (xs.length + 1)))
          (R.size * (N - (xs.length + 1))) ⋆
        region (pBuf + BitVec.ofNat 64 (R.size * N))
          (fixedBufLenOff R.size N - R.size * N) ⋆
        region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
          (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆ F)) m) :
    (FixedBufAt R N pBuf xs ⋆ F) m := by
  have hm1 : (R.atPtr (pBuf + BitVec.ofNat 64 (R.size * xs.length)) v ⋆
      (cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) (BitVec.ofNat 64 xs.length) ⋆
        (arrayBy R.toRep pBuf xs ⋆
          region (pBuf + BitVec.ofNat 64 (R.size * (xs.length + 1)))
            (R.size * (N - (xs.length + 1))) ⋆
          region (pBuf + BitVec.ofNat 64 (R.size * N))
            (fixedBufLenOff R.size N - R.size * N) ⋆
          region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
            (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆ F))) m :=
    sep_cast hm (by ac_rfl)
  have hmReg : (region (pBuf + BitVec.ofNat 64 (R.size * xs.length)) R.size ⋆
      cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) (BitVec.ofNat 64 xs.length) ⋆
      (arrayBy R.toRep pBuf xs ⋆
        region (pBuf + BitVec.ofNat 64 (R.size * (xs.length + 1)))
          (R.size * (N - (xs.length + 1))) ⋆
        region (pBuf + BitVec.ofNat 64 (R.size * N))
          (fixedBufLenOff R.size N - R.size * N) ⋆
        region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
          (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆ F)) m :=
    sep_cast (R.atPtr_to_region_frame hm1) (by ac_rfl)
  have hClosed : (arrayBySlack R.toRep N pBuf xs ⋆
      cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) (BitVec.ofNat 64 xs.length) ⋆
      region (pBuf + BitVec.ofNat 64 (R.size * N))
        (fixedBufLenOff R.size N - R.size * N) ⋆
      region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
        (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆ F) m := by
    rw [arrayBySlack_peel_slot R.toRep pBuf xs hlt hf.data_le]
    exact sep_cast hmReg (by ac_rfl)
  dsimp only [FixedBufAt]
  exact sep_cast hClosed (by ac_rfl)

theorem FixedBufAt.clear_frame {α : Type} (R : BytesRep α) {N : Nat}
    {pBuf : BitVec 64} {xs : List α} {F : Mem 64 → Prop} {m : Mem 64}
    (hf : FixedBufFits R N pBuf) (hle : xs.length ≤ N)
    (hm : (cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) 0#64 ⋆
      (arrayBy R.toRep pBuf xs ⋆
        region (pBuf + BitVec.ofNat 64 (R.size * xs.length)) (R.size * (N - xs.length)) ⋆
        region (pBuf + BitVec.ofNat 64 (R.size * N))
          (fixedBufLenOff R.size N - R.size * N) ⋆
        region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
          (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆ F)) m) :
    (FixedBufAt R N pBuf [] ⋆ F) m := by
  have hmSlack : (arrayBySlack R.toRep N pBuf xs ⋆
      (cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) 0#64 ⋆
        region (pBuf + BitVec.ofNat 64 (R.size * N))
          (fixedBufLenOff R.size N - R.size * N) ⋆
        region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
          (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆ F)) m := by
    dsimp only [arrayBySlack]
    exact sep_cast hm (by ac_rfl)
  have hmReg : (region pBuf (R.size * N) ⋆
      (cell64 (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N)) 0#64 ⋆
        region (pBuf + BitVec.ofNat 64 (R.size * N))
          (fixedBufLenOff R.size N - R.size * N) ⋆
        region (pBuf + BitVec.ofNat 64 (fixedBufLenOff R.size N + 8))
          (fixedBufBytes R.size N R.align - (fixedBufLenOff R.size N + 8)) ⋆ F)) m :=
    sep_mono (fun _ => arrayBySlack_to_region R hle hf.data_le) hmSlack
  dsimp only [FixedBufAt]
  rw [arrayBySlack_nil, List.length_nil]
  exact sep_cast hmReg (by ac_rfl)

end

end LeanQbe.T.Rep
