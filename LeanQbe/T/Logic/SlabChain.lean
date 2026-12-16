module

public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.SepTree
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# `SlabChain`: Contiguous Arena Slab Collapse (`regions_to_avail`)

Generic inductive collapse of any contiguous slab of headers, typed arrays (exact or `align8`-
padded), concrete byte slices, cells, and trailing slack into a single `region base totalBytes`:

* `align8` and its 64-bit bitmask helpers are defined in `LeanQbe.T.Logic.Bytes` and re-exported
  via `public import LeanQbe.T.Logic.Bytes`.
* `SlabSeg` describes one contiguous segment of width `stride` collapsing to `region a stride`
  whenever `stride ≤ 2 ^ 64` (checked once at the top level by `SlabChain.to_region`, eliminating
  per-segment overflow boilerplate).
* Smart constructors: `SlabSeg.ofArray64`, `SlabSeg.ofArray`, `SlabSeg.ofArrayExact`,
  `SlabSeg.ofArrayAlign8`, `SlabSeg.ofRegion`, `SlabSeg.ofBytes`, `SlabSeg.ofCell`,
  `SlabSeg.ofCell64`.
* `SlabChain.to_region` / `SlabChain.to_region_eq` / `SlabChain.to_region_frame` collapse linear
  chains in `O(K)`.
* `SlabChain.balancedTree` / `SlabChain.balancedTree_to_region` bridge directly from a balanced
  `SepTree` layout to `region base totalBytes` in `O(K)` with **zero `ecancel`**.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T

open Std Std.ExtHashMap

/-! ## 1. `SlabSeg` Descriptors & Smart Constructors (`align8` lives in `Bytes`) -/

@[expose] public section

section
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

/-- One contiguous slab segment of `stride` bytes collapsing to `region a stride`. -/
structure SlabSeg where
  stride : Nat
  pred : BitVec 64 → Mem 64 → Prop
  toReg : ∀ a m, stride ≤ 2 ^ 64 → pred a m → region a stride m
end

end

private theorem array_bytes_to_region {ty : Ty} {a : BitVec 64} {xs : List (Val ty)}
    {active : Nat} (hact : ty.bytes * xs.length = active) (hfit : active ≤ 2 ^ 64) {m : Mem 64}
    (h : array (t := ty) a xs m) : region a active m := by
  have hbytes := array_eq_bytesOf (t := ty) a xs (hact.symm ▸ hfit) h
  have hreg := bytes_to_region (a := a) (bs := bytesOf (t := ty) xs) hbytes.symm
  rwa [bytesOf_length, hact] at hreg

@[expose] public section

/-- Segment from an `array64` header block of `k` 64-bit words (`8 * k` bytes). -/
def SlabSeg.ofArray64 (xs : List (BitVec 64)) (k : Nat) (hk : xs.length = k) : SlabSeg where
  stride := 8 * k
  pred a := array64 a xs
  toReg a _ hfit h := by
    rw [array64_eq_array] at h
    exact array_bytes_to_region (ty := i64) (show i64.bytes * xs.length = 8 * k from
      congrArg (8 * ·) hk) hfit h

/-- Segment from a typed `array (t := ty)` plus explicit trailing padding to `stride` bytes. -/
def SlabSeg.ofArray (ty : Ty) (xs : List (Val ty)) (active stride : Nat)
    (hact : ty.bytes * xs.length = active) (hle : active ≤ stride) : SlabSeg where
  stride := stride
  pred a := array (t := ty) a xs ⋆ region (a + BitVec.ofNat 64 active) (stride - active)
  toReg a _ hfit hm := by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    have hr1 := array_bytes_to_region hact (Nat.le_trans hle hfit) h1
    rw [← region_merge_eq (a := a) (n1 := active) (n2 := stride - active) (n := stride)
      (Nat.add_sub_of_le hle) hfit]
    exact sep_iff.mpr ⟨m1, m2, hu, hd, hr1, h2⟩

/-- Segment from a typed `array (t := ty)` with exact width `active` (zero padding leaf). -/
def SlabSeg.ofArrayExact (ty : Ty) (xs : List (Val ty)) (active : Nat)
    (hact : ty.bytes * xs.length = active) : SlabSeg where
  stride := active
  pred a := array (t := ty) a xs
  toReg _ _ hfit h := by exact array_bytes_to_region hact hfit h

/-- Segment from a typed `array (t := ty)` padded up to `align8 active` bytes. -/
def SlabSeg.ofArrayAlign8 (ty : Ty) (xs : List (Val ty)) (active : Nat)
    (hact : ty.bytes * xs.length = active) : SlabSeg :=
  SlabSeg.ofArray ty xs active (align8 active) hact (align8_ge active)

/-- Segment from a raw `region a n` (e.g., trailing slack or scratch space). -/
def SlabSeg.ofRegion (n : Nat) : SlabSeg := ⟨n, fun a => region a n, fun _ _ _ h => h⟩

/-- Segment from a concrete byte slice `bytes a bs` of length `n`. -/
def SlabSeg.ofBytes (bs : List UInt8) (n : Nat) (hn : bs.length = n) : SlabSeg :=
  ⟨n, fun a => bytes a bs, fun _ _ _ h => hn ▸ bytes_to_region h⟩

/-- Segment from a single typed `cell (t := ty) a v`. -/
def SlabSeg.ofCell (ty : Ty) (v : Val ty) : SlabSeg :=
  ⟨ty.bytes, fun a => cell (t := ty) a v, fun _ _ _ h =>
    ⟨Int.toBytes ty.bytes ((toBits ty v).setWidth (8 * ty.bytes)).toInt,
      Int.toBytes_length _ _, h.symm⟩⟩

/-- Segment from a single 64-bit word `cell64 a v`. -/
def SlabSeg.ofCell64 (v : BitVec 64) : SlabSeg :=
  ⟨8, fun a => cell64 a v, fun _ _ _ h => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length _ _, h.symm⟩⟩

/-! ## 3. `SlabChain`: Contiguous Chain Evaluation & Collapse -/

/-- Contiguous `⋆`-layout of a list of `SlabSeg` starting at `base`. -/
def SlabChain.eval (base : BitVec 64) : List SlabSeg → Mem 64 → Prop
  | [] => emp
  | seg :: rest => seg.pred base ⋆ SlabChain.eval (base + BitVec.ofNat 64 seg.stride) rest

/-- Total byte width of a `SlabChain`. -/
def SlabChain.totalBytes : List SlabSeg → Nat
  | [] => 0
  | seg :: rest => seg.stride + SlabChain.totalBytes rest

/-- Running end address of a `SlabChain` (chained `+` matching pointer definitions). -/
def SlabChain.endAddr (base : BitVec 64) : List SlabSeg → BitVec 64
  | [] => base
  | seg :: rest => SlabChain.endAddr (base + BitVec.ofNat 64 seg.stride) rest

/-- Pair each segment with its chained start address
(`base`, `base + s₀`, `(base + s₀) + s₁`, …). -/
def SlabChain.addrList (base : BitVec 64) : List SlabSeg → List (BitVec 64 × SlabSeg)
  | [] => []
  | seg :: rest => (base, seg) :: SlabChain.addrList (base + BitVec.ofNat 64 seg.stride) rest

/-- Structurally recursive balanced `SepTree` from address-paired segments (`rfl`-reducible). -/
def SlabChain.balancedTreeAux : Nat → List (BitVec 64 × SlabSeg) → SepTree
  | 0, _ => .leaf emp
  | fuel + 1, xs =>
    List.casesOn xs (.leaf emp) fun p rest =>
      List.casesOn rest (.leaf (p.2.pred p.1)) fun _ _ =>
        let mid := xs.length / 2
        .node (SlabChain.balancedTreeAux fuel (xs.take mid))
              (SlabChain.balancedTreeAux fuel (xs.drop mid))

/-- Balanced `SepTree` over `SlabChain.addrList base segs`, matching `c0_slab_layout!` tree shape
definitionally (`rfl`). -/
def SlabChain.balancedTree (xs : List (BitVec 64 × SlabSeg)) : SepTree :=
  SlabChain.balancedTreeAux xs.length xs

end

public section

theorem SlabChain.totalBytes_append (l r : List SlabSeg) :
    SlabChain.totalBytes (l ++ r) = SlabChain.totalBytes l + SlabChain.totalBytes r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons seg rest ih =>
    change seg.stride + SlabChain.totalBytes (rest ++ r) =
      seg.stride + SlabChain.totalBytes rest + SlabChain.totalBytes r
    rw [ih, Nat.add_assoc]

theorem SlabChain.endAddr_eq (segs : List SlabSeg) (base : BitVec 64) :
    SlabChain.endAddr base segs = base + BitVec.ofNat 64 (SlabChain.totalBytes segs) := by
  induction segs generalizing base with
  | nil => exact (BitVec.add_zero base).symm
  | cons seg rest ih =>
    change SlabChain.endAddr (base + BitVec.ofNat 64 seg.stride) rest =
      base + BitVec.ofNat 64 (seg.stride + SlabChain.totalBytes rest)
    rw [ih, ptr_add_ofNat]

theorem SlabChain.endAddr_append (base : BitVec 64) (l r : List SlabSeg) :
    SlabChain.endAddr base (l ++ r) = SlabChain.endAddr (SlabChain.endAddr base l) r := by
  induction l generalizing base with
  | nil => rfl
  | cons seg rest ih => exact ih (base + BitVec.ofNat 64 seg.stride)

theorem SlabChain.eval_append (base : BitVec 64) (l r : List SlabSeg) :
    SlabChain.eval base (l ++ r) =
      (SlabChain.eval base l ⋆ SlabChain.eval (SlabChain.endAddr base l) r) := by
  induction l generalizing base with
  | nil => exact (emp_sep _).symm
  | cons seg rest ih =>
    change (seg.pred base ⋆ SlabChain.eval (base + BitVec.ofNat 64 seg.stride) (rest ++ r)) =
      ((seg.pred base ⋆ SlabChain.eval (base + BitVec.ofNat 64 seg.stride) rest) ⋆
        SlabChain.eval (SlabChain.endAddr (base + BitVec.ofNat 64 seg.stride) rest) r)
    rw [ih, sep_assoc]

/-- Universal `regions_to_avail` theorem: collapses any contiguous chain of headers, typed arrays,
alignment pads, and trailing slack into `region base (SlabChain.totalBytes segs)`. -/
theorem SlabChain.to_region (segs : List SlabSeg) (base : BitVec 64) {m : Mem 64}
    (hfit : SlabChain.totalBytes segs ≤ 2 ^ 64)
    (hm : SlabChain.eval base segs m) : region base (SlabChain.totalBytes segs) m := by
  induction segs generalizing base m with
  | nil => exact (region_zero (a := base)).symm ▸ hm
  | cons seg rest ih =>
    change seg.stride + SlabChain.totalBytes rest ≤ 2 ^ 64 at hfit
    change (seg.pred base ⋆ SlabChain.eval (base + BitVec.ofNat 64 seg.stride) rest) m at hm
    change region base (seg.stride + SlabChain.totalBytes rest) m
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    have hr1 := seg.toReg base m1 (Nat.le_trans (Nat.le_add_right _ _) hfit) h1
    have hr2 := ih (base + BitVec.ofNat 64 seg.stride)
      (Nat.le_trans (Nat.le_add_left _ _) hfit) h2
    rw [← region_merge_eq (a := base) (n1 := seg.stride) (n2 := SlabChain.totalBytes rest)
      (n := seg.stride + SlabChain.totalBytes rest) rfl hfit]
    exact sep_iff.mpr ⟨m1, m2, hu, hd, hr1, hr2⟩

/-- Collapse a `SlabChain` to `region base total` given `SlabChain.totalBytes segs = total`. -/
theorem SlabChain.to_region_eq {segs : List SlabSeg} {base : BitVec 64} {total : Nat}
    {m : Mem 64} (htot : SlabChain.totalBytes segs = total) (hfit : total ≤ 2 ^ 64)
    (hm : SlabChain.eval base segs m) : region base total m :=
  htot ▸ SlabChain.to_region segs base (htot ▸ hfit) hm

/-- Framed `SlabChain.to_region_eq`: collapses the slab inside
`(SlabChain.eval base segs ⋆ R) m`. -/
theorem SlabChain.to_region_frame {segs : List SlabSeg} {base : BitVec 64} {total : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (htot : SlabChain.totalBytes segs = total)
    (hfit : total ≤ 2 ^ 64) (hm : (SlabChain.eval base segs ⋆ R) m) :
    (region base total ⋆ R) m :=
  sep_mono (fun _ h => SlabChain.to_region_eq htot hfit h) hm

/-! ## 4. Zero-`ecancel` Balanced `SepTree` ↔ `SlabChain` Bridge -/

theorem SlabChain.addrList_length (base : BitVec 64) (segs : List SlabSeg) :
    (SlabChain.addrList base segs).length = segs.length := by
  induction segs generalizing base with
  | nil => rfl
  | cons seg rest ih => exact congrArg Nat.succ (ih _)

theorem SlabChain.addrList_append (base : BitVec 64) (l r : List SlabSeg) :
    SlabChain.addrList base (l ++ r) =
      SlabChain.addrList base l ++ SlabChain.addrList (SlabChain.endAddr base l) r := by
  induction l generalizing base with
  | nil => rfl
  | cons seg rest ih => exact congrArg ((base, seg) :: ·) (ih _)

theorem SlabChain.addrList_take (base : BitVec 64) (segs : List SlabSeg) (k : Nat) :
    (SlabChain.addrList base segs).take k = SlabChain.addrList base (segs.take k) := by
  induction segs generalizing base k with
  | nil => cases k <;> rfl
  | cons seg rest ih =>
    cases k with | zero => rfl | succ k => exact congrArg ((base, seg) :: ·) (ih _ k)

theorem SlabChain.addrList_drop (base : BitVec 64) (segs : List SlabSeg) (k : Nat) :
    (SlabChain.addrList base segs).drop k =
      SlabChain.addrList (SlabChain.endAddr base (segs.take k)) (segs.drop k) := by
  induction segs generalizing base k with
  | nil => cases k <;> rfl
  | cons seg rest ih => cases k with | zero => rfl | succ k => exact ih _ k

private theorem div2_le_pred {n fuel : Nat} (hn : 2 ≤ n) (hle : n ≤ fuel + 1) :
    n / 2 ≤ fuel ∧ n - n / 2 ≤ fuel := by
  have hpos : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn
  have hlt : n / 2 < n := Nat.div_lt_self hpos (Nat.lt_succ_self 1)
  have h1 : 1 ≤ n / 2 := Nat.div_pos hn (Nat.zero_lt_succ 1)
  exact ⟨Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle),
    Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.sub_lt hpos h1) hle)⟩

/-- A balanced `SepTree` built from `SlabChain.addrList base segs` evaluates identically to
`SlabChain.eval base segs` without any AC-matching at call sites. -/
theorem SlabChain.balancedTreeAux_eval (fuel : Nat) (base : BitVec 64) (segs : List SlabSeg)
    (hle : segs.length ≤ fuel) :
    (SlabChain.balancedTreeAux fuel (SlabChain.addrList base segs)).eval =
      SlabChain.eval base segs := by
  induction fuel generalizing base segs with
  | zero => cases segs with | nil => rfl | cons _ _ => exact absurd hle (Nat.not_succ_le_zero _)
  | succ fuel ih =>
    cases segs with
    | nil => rfl
    | cons s1 rest1 =>
      cases rest1 with
      | nil => exact (sep_emp (s1.pred base)).symm
      | cons s2 rest =>
        let segs' := s1 :: s2 :: rest
        let mid := (SlabChain.addrList base segs').length / 2
        have hlen := SlabChain.addrList_length base segs'
        have ⟨hml, hmr⟩ := div2_le_pred (n := segs'.length)
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) hle
        have hmid_l : (segs'.take mid).length ≤ fuel := by
          rw [List.length_take]
          exact Nat.le_trans (Nat.min_le_left _ _) (by dsimp only [mid]; rw [hlen]; exact hml)
        have hmid_r : (segs'.drop mid).length ≤ fuel := by
          rw [List.length_drop]; dsimp only [mid]; rw [hlen]; exact hmr
        change ((SlabChain.balancedTreeAux fuel ((SlabChain.addrList base segs').take mid)).eval ⋆
          (SlabChain.balancedTreeAux fuel ((SlabChain.addrList base segs').drop mid)).eval) =
          SlabChain.eval base segs'
        rw [SlabChain.addrList_take, SlabChain.addrList_drop,
          ih base (segs'.take mid) hmid_l,
          ih (SlabChain.endAddr base (segs'.take mid)) (segs'.drop mid) hmid_r,
          ← SlabChain.eval_append, List.take_append_drop]

theorem SlabChain.balancedTree_eval (base : BitVec 64) (segs : List SlabSeg) :
    (SlabChain.balancedTree (SlabChain.addrList base segs)).eval = SlabChain.eval base segs := by
  unfold SlabChain.balancedTree
  rw [SlabChain.addrList_length]
  exact SlabChain.balancedTreeAux_eval segs.length base segs (Nat.le_refl _)

/-- Zero-`ecancel` `O(K)` collapse of any balanced `SepTree`-backed slab to
`region base (SlabChain.totalBytes segs)`. -/
theorem SlabChain.balancedTree_to_region (base : BitVec 64) (segs : List SlabSeg) {m : Mem 64}
    (hfit : SlabChain.totalBytes segs ≤ 2 ^ 64)
    (hm : (SlabChain.balancedTree (SlabChain.addrList base segs)).eval m) :
    region base (SlabChain.totalBytes segs) m := by
  rw [SlabChain.balancedTree_eval] at hm
  exact SlabChain.to_region segs base hfit hm

/-- Zero-`ecancel` `O(K)` collapse of any balanced `SepTree`-backed slab to `region base total`. -/
theorem SlabChain.balancedTree_to_region_eq {base : BitVec 64} {segs : List SlabSeg} {total : Nat}
    {m : Mem 64} (htot : SlabChain.totalBytes segs = total) (hfit : total ≤ 2 ^ 64)
    (hm : (SlabChain.balancedTree (SlabChain.addrList base segs)).eval m) :
    region base total m :=
  htot ▸ SlabChain.balancedTree_to_region base segs (htot ▸ hfit) hm

end

end LeanQbe.T

/-! ## 5. Variable-Stride Contiguous `regionSeq`, Array-Region Views & `sepL` Casts -/

namespace LeanQbe.T

open Std Std.ExtHashMap

namespace SlabChain

/-- Sep-star of a variable-stride list of `(addr, byteLen)` regions. -/
@[expose] public def regionSeq : List (BitVec 64 × Nat) → Mem 64 → Prop
  | [] => emp
  | p :: rs => region p.1 p.2 ⋆ regionSeq rs

/-- Contiguity predicate stating that `rs` partitions `[a, a + sum)` without gaps. -/
@[expose] public def Contig (a : BitVec 64) : List (BitVec 64 × Nat) → Prop
  | [] => True
  | p :: rs => p.1 = a ∧ Contig (p.1 + BitVec.ofNat 64 p.2) rs

/-- Split a contiguous `region a (rs.map Prod.snd).sum` into `SlabChain.regionSeq rs`. -/
public theorem region_to_regionSeq (a : BitVec 64) (rs : List (BitVec 64 × Nat))
    (hcon : Contig a rs) (hfit : (rs.map Prod.snd).sum ≤ 2 ^ 64)
    (m : Mem 64) (hm : region a (rs.map Prod.snd).sum m) : regionSeq rs m := by
  induction rs generalizing a m with
  | nil => change emp m; rw [← region_zero (a := a)]; exact hm
  | cons p rs ih =>
    rcases hcon with ⟨rfl, hcon'⟩
    change p.2 + (rs.map Prod.snd).sum ≤ 2 ^ 64 at hfit
    change region p.1 (p.2 + (rs.map Prod.snd).sum) m at hm
    rw [← region_merge_eq rfl hfit] at hm
    exact sep_mono2 (fun _ h => h)
      (fun m2 h2 => ih (p.1 + BitVec.ofNat 64 p.2) hcon'
        (Nat.le_trans (Nat.le_add_left _ _) hfit) m2 h2) m hm

/-- Peel an `align8`-padded typed array segment from `region a (align8 (ty.bytes * n))`. -/
public theorem region_to_arrayPad {ty : Ty} {a : BitVec 64} (n : Nat)
    (hfit : align8 (ty.bytes * n) ≤ 2 ^ 64)
    (hconv : ∀ {a m}, region a (ty.bytes * n) m →
      ∃ xs : List (Val ty), xs.length = n ∧ array (t := ty) a xs m)
    {m : Mem 64} (hm : region a (align8 (ty.bytes * n)) m) :
    ∃ xs : List (Val ty), xs.length = n ∧
      (SlabSeg.ofArrayAlign8 ty xs (ty.bytes * xs.length) rfl).pred a m := by
  rw [← region_merge_eq (n1 := ty.bytes * n)
    (n2 := align8 (ty.bytes * n) - ty.bytes * n)
    (Nat.add_sub_of_le (align8_ge (ty.bytes * n))) hfit] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨xs, hlen, harr⟩ := hconv h1
  refine ⟨xs, hlen, ?_⟩
  change (array (t := ty) a xs ⋆
    region (a + BitVec.ofNat 64 (ty.bytes * xs.length))
      (align8 (ty.bytes * xs.length) - ty.bytes * xs.length)) m
  rw [hlen]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, harr, h2⟩

/-- Convert a typed `array a xs` of `k` elements of `n = t.bytes` bytes into `region a (n * k)`. -/
public theorem array_to_region {t : Ty} {a : BitVec 64} {xs : List (Val t)} {n k : Nat}
    (hb : t.bytes = n) (hlen : xs.length = k) (hfit : n * k ≤ 2 ^ 64) {m : Mem 64}
    (h : array (t := t) a xs m) : region a (n * k) m := by
  subst hb; subst hlen
  exact LeanQbe.T.array_to_region (t := t) hfit h

/-- Left-associative separation-logic fold starting from `acc`. -/
@[expose] public def sepFoldL (acc : Mem 64 → Prop) : List (Mem 64 → Prop) → Mem 64 → Prop
  | [] => acc
  | p :: ps => sepFoldL (acc ⋆ p) ps

/-- Left-associative separation-logic fold over a list of heap predicates. -/
@[expose] public def sepL : List (Mem 64 → Prop) → Mem 64 → Prop
  | [] => emp
  | p :: ps => sepFoldL p ps

public theorem sepFoldL_eq (acc : Mem 64 → Prop) (ps : List (Mem 64 → Prop)) :
    sepFoldL acc ps = (acc ⋆ sepL ps) := by
  induction ps generalizing acc with
  | nil => exact (sep_emp acc).symm
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q rest =>
      change sepFoldL (acc ⋆ p) (q :: rest) = _
      rw [ih (acc ⋆ p), sep_assoc]
      exact congrArg (acc ⋆ ·) (ih p).symm

public theorem sepL_cons (p q : Mem 64 → Prop) (rest : List (Mem 64 → Prop)) :
    sepL (p :: q :: rest) = (p ⋆ sepL (q :: rest)) :=
  sepFoldL_eq p (q :: rest)

public theorem sepFoldL_append (acc : Mem 64 → Prop) (xs ys : List (Mem 64 → Prop)) :
    sepFoldL acc (xs ++ ys) = sepFoldL (sepFoldL acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (acc ⋆ x)

public theorem sepL_append (xs ys : List (Mem 64 → Prop)) :
    sepL (xs ++ ys) = (sepL xs ⋆ sepL ys) := by
  cases xs with
  | nil => exact (emp_sep _).symm
  | cons x xs =>
    change sepFoldL x (xs ++ ys) = _
    rw [sepFoldL_append, sepFoldL_eq]; rfl

/-- Pair of heap predicates `(P, Q)` bundled with a point-wise entailment `∀ m, P m → Q m`. -/
public abbrev RegCast :=
  { p : (Mem 64 → Prop) × (Mem 64 → Prop) // ∀ m, p.1 m → p.2 m }

public theorem sepFoldL_cast {acc acc' : Mem 64 → Prop} (hacc : ∀ m, acc m → acc' m)
    (cs : List RegCast) : ∀ m, sepFoldL acc (cs.map (fun c => c.1.1)) m →
      sepFoldL acc' (cs.map (fun c => c.1.2)) m := by
  induction cs generalizing acc acc' with
  | nil => exact fun _ hm => hacc _ hm
  | cons c cs ih => exact fun _ hm => ih (fun _ h => sep_mono2 hacc c.2 _ h) _ hm

/-- Monotonicity of `SlabChain.sepL` across a list of `SlabChain.RegCast` entailments. -/
public theorem regCasts_mono (cs : List RegCast) {m : Mem 64}
    (hm : sepL (cs.map (fun c => c.1.1)) m) : sepL (cs.map (fun c => c.1.2)) m := by
  cases cs with
  | nil => exact hm
  | cons c cs => exact sepFoldL_cast c.2 cs _ hm

/-- Existential unaligned `n`-element `i32` array predicate. -/
public def reg32 (a : BitVec 64) (n : Nat) (m : Mem 64) : Prop :=
  ∃ xs : List (BitVec 32), xs.length = n ∧ array (t := i32) a xs m

/-- Existential unaligned `n`-element `i64` array predicate. -/
public def reg64 (a : BitVec 64) (n : Nat) (m : Mem 64) : Prop :=
  ∃ xs : List (BitVec 64), xs.length = n ∧ array64 a xs m

/-- Existential `align8`-padded `n`-element `i32` array predicate. -/
public def regPad32 (a : BitVec 64) (n : Nat) (m : Mem 64) : Prop :=
  ∃ xs : List (BitVec 32), xs.length = n ∧
    (SlabSeg.ofArrayAlign8 i32 xs (i32.bytes * xs.length) rfl).pred a m

/-- Existential `align8`-padded `n`-element `i8` array predicate. -/
public def regPad8 (a : BitVec 64) (n : Nat) (m : Mem 64) : Prop :=
  ∃ xs : List (BitVec 8), xs.length = n ∧
    (SlabSeg.ofArrayAlign8 i8 xs (i8.bytes * xs.length) rfl).pred a m

public theorem reg32_elim {a : BitVec 64} {n : Nat} {m : Mem 64} (h : reg32 a n m) :
    ∃ xs : List (BitVec 32), xs.length = n ∧ array (t := i32) a xs m := h
public theorem reg64_elim {a : BitVec 64} {n : Nat} {m : Mem 64} (h : reg64 a n m) :
    ∃ xs : List (BitVec 64), xs.length = n ∧ array64 a xs m := h
public theorem regPad32_elim {a : BitVec 64} {n : Nat} {m : Mem 64} (h : regPad32 a n m) :
    ∃ xs : List (BitVec 32), xs.length = n ∧
      (SlabSeg.ofArrayAlign8 i32 xs (i32.bytes * xs.length) rfl).pred a m := h
public theorem regPad8_elim {a : BitVec 64} {n : Nat} {m : Mem 64} (h : regPad8 a n m) :
    ∃ xs : List (BitVec 8), xs.length = n ∧
      (SlabSeg.ofArrayAlign8 i8 xs (i8.bytes * xs.length) rfl).pred a m := h

public theorem reg32_of_region {a : BitVec 64} {n : Nat} (hfit : 4 * n ≤ 2 ^ 64)
    {m : Mem 64} (h : region a (4 * n) m) : reg32 a n m := region_to_array_bits (b := 4) a n hfit h
public theorem reg64_of_region {a : BitVec 64} {n : Nat} (hfit : 8 * n ≤ 2 ^ 64)
    {m : Mem 64} (h : region a (8 * n) m) : reg64 a n m := region_to_array64 n hfit h
public theorem regPad32_of_region {a : BitVec 64} {n : Nat} (hfit : align8 (4 * n) ≤ 2 ^ 64)
    {m : Mem 64} (h : region a (align8 (4 * n)) m) : regPad32 a n m :=
  region_to_arrayPad (ty := i32) n hfit
    (fun h => region_to_array_bits (b := 4) _ n (Nat.le_trans (align8_ge _) hfit) h) h
public theorem regPad8_of_region {a : BitVec 64} {n : Nat} (hfit : align8 n ≤ 2 ^ 64)
    {m : Mem 64} (h : region a (align8 n) m) : regPad8 a n m := by
  have hfit' : align8 (i8.bytes * n) ≤ 2 ^ 64 := by change align8 (1 * n) ≤ _; rwa [Nat.one_mul]
  have h' : region a (align8 (i8.bytes * n)) m := by
    change region a (align8 (1 * n)) m; rwa [Nat.one_mul]
  exact region_to_arrayPad (ty := i8) n hfit'
    (fun h => region_to_array_bits (b := 1) _ n (Nat.le_trans (align8_ge _) hfit') h) h'

end SlabChain

end LeanQbe.T
