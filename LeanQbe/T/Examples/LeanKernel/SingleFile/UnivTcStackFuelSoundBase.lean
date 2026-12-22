/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Mem
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Stack-Depth / Fuel Decoupling Foundation (`SingleFile/UnivTcStackFuelSoundBase`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
`0` new open hypothesis structures) foundation decoupling physical call-stack depth
(`rdRem := maxRd.toNat - rd.toNat`, `ndRem := lim - (nd & 0xFFFFF)`) from arbitrary dynamic fuel
(`fl : Nat`, e.g. `65536` or `2^64 - 1`) over `SfL2BudgetApi` (`8 MiB` = `8_388_608` B).

1. **Exact Stack-Only Budget (`kStackBudget`):**
   `kStackBudget M rdRem ndRem rk md =`
   `rdRem * (13 * (M + 2)) + ndRem * (4 * (M + 2)) + rk * (M + 2) + md + 1`.
   - When `ndRem = 0`, `kStackBudget M rdRem 0 rk md` equals
     `rdRem * (13 * (M + 2)) + rk * (M + 2) + md + 1`.
   - At `M = 0, rdRem = 64, ndRem = 0`: `5 + kStackBudget 0 64 0 6 0 = 1682 <= 1690` frames
     (`<= 3.3 MiB` even at `stepCost = 2048 B`, strictly inside `8 MiB` for ANY `fl : Nat`!).
   - At `M = 0, rdRem = 64, ndRem = 64`: `5 + kStackBudget 0 64 64 6 0 = 2194` frames
     (`<= 4.3 MiB` at `stepCost = 2048 B`, strictly inside `8 MiB` for ANY `fl : Nat`!).
2. **Guard-Cell Framing & Refined Extern Environment (`sfTcGuardMem`, `sfTcStackExt`):**
   plain `def` / `Prop` (ZERO open structures) tracking `(tc + 48, tc + 56, tc + 76)` plus
   `.mdata` depth `mdOf`, disjointness of allocated vector buffers, and `noEta` (`has_eta = 0`).
3. **Separation-Logic Disjoint-Update & CPS Combinator Guard-Lifting Lemmas** covering all
   common `EngineWp*` combinators (`cCall*`, `mRd*`, `mWr*`, `mUpd*`, `mAdopt*`, `mTcFail*`,
   `mTcErrCode`, `mTcEnsureErr`, `collectAppArgsSpec`, `mScopedLctx*`, `mObjVecPushExpr`,
   `cWrap*`, `scopedRecDepth*`, `scopedNatDepth*`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open TypeChecker.EngineWpCore TypeChecker.EngineWpWhnf TypeChecker.EngineWpDefEq
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open scoped LeanQbe.T.FC

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStackFuelSoundBase leaked arch imports: {arch.toList}"

private theorem at_getElem?_some_mem {bs : List UInt8} {p k : BitVec 64} {v : UInt8}
    (hw : bs.length ≤ 2 ^ 64) (h : (bs.At p)[k]? = some v) :
    ∃ i : Nat, i < bs.length ∧ k = p + BitVec.ofNat 64 i := by
  rw [get?_At bs p k hw] at h
  have hlt : (k - p).toNat < bs.length :=
    match Nat.lt_or_ge (k - p).toNat bs.length with
    | .inl hlt => hlt
    | .inr hge => by rw [List.getElem?_eq_none hge] at h; cases h
  refine ⟨(k - p).toNat, hlt, ?_⟩
  have hself : BitVec.ofNat 64 (k - p).toNat = k - p :=
    BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
  rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem mem_inter_empty_of_disj {m1 m2 : Mem 64}
    (h : ∀ (k : BitVec 64) (v1 v2 : UInt8), m1[k]? = some v1 → m2[k]? = some v2 → False) :
    m1.inter m2 = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
  obtain ⟨h1, h2⟩ := hk
  obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp ((Std.ExtHashMap.mem_iff_isSome_getElem?).mp h1)
  obtain ⟨v2, hv2⟩ := Option.isSome_iff_exists.mp ((Std.ExtHashMap.mem_iff_isSome_getElem?).mp h2)
  exact h k v1 v2 hv1 hv2

private theorem at_inter_empty {bs1 bs2 : List UInt8} {p1 p2 : BitVec 64}
    (hw1 : bs1.length ≤ 2 ^ 64) (hw2 : bs2.length ≤ 2 ^ 64)
    (h : ∀ i j, i < bs1.length → j < bs2.length →
      p1 + BitVec.ofNat 64 i ≠ p2 + BitVec.ofNat 64 j) :
    (bs1.At p1).inter (bs2.At p2) = ∅ :=
  mem_inter_empty_of_disj fun _ _ _ h1 h2 => by
    obtain ⟨i, hi, rfl⟩ := at_getElem?_some_mem hw1 h1
    obtain ⟨j, hj, heq⟩ := at_getElem?_some_mem hw2 h2
    exact h i j hi hj heq

private theorem sep_disj_mem_transfer {a b c d m : Mem 64}
    (hu1 : a.union b = m)
    (hu2 : c.union d = m) (hi2 : c.inter d = ∅)
    (hac : a.inter c = ∅) :
    ∃ r : Mem 64, c.union r = b ∧ c.inter r = ∅ := by
  refine ⟨b.filter (fun k _ => !c.contains k), ?_, ?_⟩
  · apply Std.ExtHashMap.ext_getElem?; intro k
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
    cases hc : c[k]? with
    | some v =>
      have hkc : k ∈ c := (Std.ExtHashMap.mem_iff_isSome_getElem?).mpr (by simp [hc])
      have hnd : k ∉ d := fun hkd => by
        have hmem : k ∈ c.inter d := by
          rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hkc, hkd⟩
        rw [hi2] at hmem; exact Std.ExtHashMap.not_mem_empty hmem
      have hd : d[k]? = none := Std.ExtHashMap.getElem?_eq_none hnd
      have hm : m[k]? = some v := by
        rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, hd, hc]; rfl
      have hna : k ∉ a := fun hka => by
        have hmem : k ∈ a.inter c := by
          rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hka, hkc⟩
        rw [hac] at hmem; exact Std.ExtHashMap.not_mem_empty hmem
      have ha : a[k]? = none := Std.ExtHashMap.getElem?_eq_none hna
      have hb : b[k]? = some v := by
        rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, ha] at hm
        simpa using hm
      have hct : c.contains k = true := Std.ExtHashMap.contains_iff_mem.mpr hkc
      have hbf : (b.filter fun k _ => !c.contains k)[k]? = none := by
        rw [Std.ExtHashMap.getElem?_filter]
        simp only [Std.ExtHashMap.getKey_eq, hct, Bool.not_true]
        cases b[k]? <;> rfl
      rw [hbf]; simp [hb]
    | none =>
      have hnc : c.contains k = false := by
        cases hct : c.contains k
        · rfl
        · exfalso
          have hmem := Std.ExtHashMap.contains_iff_mem.mp hct
          have hs := (Std.ExtHashMap.mem_iff_isSome_getElem?).mp hmem
          simp [hc] at hs
      have hbf : (b.filter fun k _ => !c.contains k)[k]? = b[k]? := by
        rw [Std.ExtHashMap.getElem?_filter]
        simp only [Std.ExtHashMap.getKey_eq, hnc, Bool.not_false]
        cases b[k]? <;> rfl
      rw [hbf]; simp
  · rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
    intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff,
        Std.ExtHashMap.mem_filter] at hk
    obtain ⟨hkc, _, hfilt⟩ := hk
    have hct : c.contains k = true := Std.ExtHashMap.contains_iff_mem.mpr hkc
    simp [hct] at hfilt

private theorem sep_mem_inter_union_left {m1 m2 m3 : Mem 64}
    (h1 : m1.inter m3 = ∅) (h2 : m2.inter m3 = ∅) :
    (m1.union m2).inter m3 = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff,
      Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
  rcases hk with ⟨hk1 | hk2, hk3⟩
  · have hm : k ∈ m1.inter m3 := by
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk1, hk3⟩
    rw [h1] at hm; exact Std.ExtHashMap.not_mem_empty hm
  · have hm : k ∈ m2.inter m3 := by
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk2, hk3⟩
    rw [h2] at hm; exact Std.ExtHashMap.not_mem_empty hm

private theorem sep_mem_inter_union_right {m1 m2 m3 : Mem 64}
    (h1 : m1.inter m2 = ∅) (h2 : m1.inter m3 = ∅) :
    m1.inter (m2.union m3) = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff,
      Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
  rcases hk with ⟨hk1, hk2 | hk3⟩
  · have hm : k ∈ m1.inter m2 := by
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk1, hk2⟩
    rw [h1] at hm; exact Std.ExtHashMap.not_mem_empty hm
  · have hm : k ∈ m1.inter m3 := by
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk1, hk3⟩
    rw [h2] at hm; exact Std.ExtHashMap.not_mem_empty hm

private theorem bv64_add_cancel_left {tc a b : BitVec 64} (h : tc + a = tc + b) : a = b := by
  have h1 := congrArg (fun x => x - tc) h
  have hsub : ∀ x : BitVec 64, (tc + x) - tc = x := fun x => by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub, hsub] at h1; exact h1

private theorem bv_add_one_sub_one {w : Nat} (x : BitVec w) :
    (x + BitVec.ofNat w 1) - BitVec.ofNat w 1 = x :=
  BitVec.add_sub_cancel x (BitVec.ofNat w 1)

private theorem cell_inter_empty {t1 t2 : Ty} {a1 a2 : BitVec 64} {v1 : Val t1} {v2 : Val t2}
    (hb1 : t1.bytes ≤ 2 ^ 64) (hb2 : t2.bytes ≤ 2 ^ 64)
    (h : ∀ i j, i < t1.bytes → j < t2.bytes →
      a1 + BitVec.ofNat 64 i ≠ a2 + BitVec.ofNat 64 j)
    {m1 m2 : Mem 64} (h1 : cell (t := t1) a1 v1 m1) (h2 : cell (t := t2) a2 v2 m2) :
    m1.inter m2 = ∅ := by
  subst h1; subst h2
  refine at_inter_empty (by rw [Int.toBytes_length]; exact hb1)
    (by rw [Int.toBytes_length]; exact hb2) fun i j hi hj => ?_
  rw [Int.toBytes_length] at hi hj
  exact h i j hi hj

private theorem cell64_inter_cell_empty {t2 : Ty} {a1 a2 : BitVec 64} {v1 : BitVec 64}
    {v2 : Val t2} (hb2 : t2.bytes ≤ 2 ^ 64)
    (h : ∀ i j, i < 8 → j < t2.bytes →
      a1 + BitVec.ofNat 64 i ≠ a2 + BitVec.ofNat 64 j)
    {m1 m2 : Mem 64} (h1 : cell64 a1 v1 m1) (h2 : cell (t := t2) a2 v2 m2) :
    m1.inter m2 = ∅ :=
  cell_inter_empty (t1 := i64) (by decide) hb2 h h1 h2

private theorem cell_inter_cell64_empty {t1 : Ty} {a1 a2 : BitVec 64} {v1 : Val t1}
    {v2 : BitVec 64} (hb1 : t1.bytes ≤ 2 ^ 64)
    (h : ∀ i j, i < t1.bytes → j < 8 →
      a1 + BitVec.ofNat 64 i ≠ a2 + BitVec.ofNat 64 j)
    {m1 m2 : Mem 64} (h1 : cell (t := t1) a1 v1 m1) (h2 : cell64 a2 v2 m2) :
    m1.inter m2 = ∅ :=
  cell_inter_empty (t2 := i64) hb1 (by decide) h h1 h2

private theorem cell64_inter_cell64_empty {a1 a2 v1 v2 : BitVec 64}
    (h : ∀ i j, i < 8 → j < 8 → a1 + BitVec.ofNat 64 i ≠ a2 + BitVec.ofNat 64 j)
    {m1 m2 : Mem 64} (h1 : cell64 a1 v1 m1) (h2 : cell64 a2 v2 m2) :
    m1.inter m2 = ∅ :=
  cell_inter_empty (t1 := i64) (t2 := i64) (by decide) (by decide) h h1 h2

public section

/-! ## 1. Stack-Only Budget Formula (`kStackBudget`) & `8 MiB` Arithmetic -/

/-- Exact stack-only call-depth budget `kStackBudget M rdRem ndRem rk md` (COMPLETELY INDEPENDENT
of dynamic fuel `fl : Nat`!):
- `M`: maximum leading `.mdata` wrapper depth (`0` for v2 / Bitblast / Kissat),
- `rdRem`: remaining `ScopedRecDepth` depth `maxRd.toNat - rd.toNat` (e.g. `64`),
- `ndRem`: remaining `ScopedNatDepth` depth `lim - (nd & 0xFFFFF)` (`0` when at cap),
- `rk`: topological DAG rank (`0..11`) after cutting the `3` `ScopedRecDepth` entries and
  `lean__tc_reduce_nat`,
- `md`: leading `.mdata` depth (`md ≤ M`). -/
@[expose] def kStackBudget (M rdRem ndRem rk md : Nat) : Nat :=
  rdRem * (13 * (M + 2)) + ndRem * (4 * (M + 2)) + rk * (M + 2) + md + 1

/-- When `ndRem = 0`, `kStackBudget` simplifies to `rdRem * (13 * (M + 2)) + rk * (M + 2) + md + 1`.
-/
theorem kStackBudget_ndZero (M rdRem rk md : Nat) :
    kStackBudget M rdRem 0 rk md = rdRem * (13 * (M + 2)) + rk * (M + 2) + md + 1 := by
  unfold kStackBudget; omega

theorem kStackBudget_pos (M rdRem ndRem rk md : Nat) :
    0 < kStackBudget M rdRem ndRem rk md := by
  unfold kStackBudget; omega

theorem kStackBudget_mono {M rd1 rd2 nd1 nd2 rk1 rk2 md1 md2 : Nat}
    (hrd : rd1 ≤ rd2) (hnd : nd1 ≤ nd2) (hrk : rk1 ≤ rk2) (hmd : md1 ≤ md2) :
    kStackBudget M rd1 nd1 rk1 md1 ≤ kStackBudget M rd2 nd2 rk2 md2 := by
  unfold kStackBudget
  have h1 := Nat.mul_le_mul_right (13 * (M + 2)) hrd
  have h2 := Nat.mul_le_mul_right (4 * (M + 2)) hnd
  have h3 := Nat.mul_le_mul_right (M + 2) hrk
  omega

theorem kStackBudget_rec_lt {M rd' rd ndRem rk' rk md' md : Nat}
    (hrd : rd' < rd) (hrk : rk' ≤ 11) (hmd : md' ≤ M) :
    kStackBudget M rd' ndRem rk' md' < kStackBudget M rd ndRem rk md := by
  unfold kStackBudget
  have h1 : (rd' + 1) * (13 * (M + 2)) ≤ rd * (13 * (M + 2)) :=
    Nat.mul_le_mul_right _ hrd
  have h2 : (rd' + 1) * (13 * (M + 2)) = rd' * (13 * (M + 2)) + 13 * (M + 2) :=
    Nat.succ_mul _ _
  have h3 : rk' * (M + 2) ≤ 11 * (M + 2) := Nat.mul_le_mul_right _ hrk
  omega

theorem kStackBudget_nat_lt {M rdRem nd' nd rk' rk md' md : Nat}
    (hnd : nd' < nd) (hrk : rk' ≤ 3) (hmd : md' ≤ M) :
    kStackBudget M rdRem nd' rk' md' < kStackBudget M rdRem nd rk md := by
  unfold kStackBudget
  have h1 : (nd' + 1) * (4 * (M + 2)) ≤ nd * (4 * (M + 2)) :=
    Nat.mul_le_mul_right _ hnd
  have h2 : (nd' + 1) * (4 * (M + 2)) = nd' * (4 * (M + 2)) + 4 * (M + 2) :=
    Nat.succ_mul _ _
  have h3 : rk' * (M + 2) ≤ 3 * (M + 2) := Nat.mul_le_mul_right _ hrk
  omega

theorem kStackBudget_rank_lt {M rdRem ndRem rk' rk md' md : Nat}
    (hrk : rk' < rk) (hmd : md' ≤ M) :
    kStackBudget M rdRem ndRem rk' md' < kStackBudget M rdRem ndRem rk md := by
  unfold kStackBudget
  have h1 : (rk' + 1) * (M + 2) ≤ rk * (M + 2) := Nat.mul_le_mul_right _ hrk
  have h2 : (rk' + 1) * (M + 2) = rk' * (M + 2) + (M + 2) := Nat.succ_mul _ _
  omega

theorem kStackBudget_md_lt {M rdRem ndRem rk md' md : Nat} (hmd : md' < md) :
    kStackBudget M rdRem ndRem rk md' < kStackBudget M rdRem ndRem rk md := by
  unfold kStackBudget; omega

/-- Concrete `8 MiB` (`8_388_608` B) verification at `M = 0`, `maxRd = 64`, `stepCost = 2048` B:
- `ndCap = 0`: `5 + 1677 = 1682 <= 1690` frames (`3,444,736 B <= 8,388,608 B`, `<= 3.3 MiB`),
- `ndCap = 64`: `5 + 2189 = 2194` frames (`4,493,312 B <= 8,388,608 B`, `<= 4.3 MiB`),
- `ndCap = 256`: `5 + 3725 = 3730` frames (`7,639,040 B <= 8,388,608 B`, `<= 7.3 MiB`). -/
theorem kStackBudget_fits_8MiB_64 :
    (5 + kStackBudget 0 64 0 6 0) * 2048 ≤ 8388608 ∧
    (5 + kStackBudget 0 64 64 6 0) * 2048 ≤ 8388608 ∧
    (5 + kStackBudget 0 64 256 6 0) * 2048 ≤ 8388608 ∧
    5 + kStackBudget 0 64 0 6 0 ≤ 26 * 65 := by
  decide

/-! ## 2. Guard-Cell State (`sfTcGuardMem`), `ScopedNatDepth` Arithmetic, & `sfTcStackExt` -/

/-- Remaining `ScopedNatDepth` budget encoded in `tc->diag.pad` (`tc + 76#64`). -/
@[expose] def sfTcNatDepthRem (nd : BitVec 32) : Nat :=
  (scopedNatDepthLim nd).toNat - (nd &&& 0xFFFFF#32).toNat

/-- Exact `ScopedNatDepth` increment arithmetic: when `(nd & 0xFFFFF) < lim`, adding `1#32` to `nd`
does not carry into bit 20 (`lim <= 1047552 < 0x100000`), preserving `scopedNatDepthLim` and
strictly decrementing `sfTcNatDepthRem` by `1`. -/
theorem sfTcNatDepthRem_succ {nd : BitVec 32}
    (hlt : (nd &&& 0xFFFFF#32).ult (scopedNatDepthLim nd) = true) :
    0 < sfTcNatDepthRem nd ∧ sfTcNatDepthRem (nd + 1#32) = sfTcNatDepthRem nd - 1 := by
  have hlimLt : (scopedNatDepthLim nd).toNat < 1048576 := by
    unfold scopedNatDepthLim
    by_cases hcap : ((nd >>> (20#32 : BitVec 32)) &&& 0x3FF#32) = 0#32
    · rw [ite_eq_left hcap]; decide
    · rw [ite_eq_right hcap]
      have hle : (((nd >>> (20#32 : BitVec 32)) &&& 0x3FF#32)).toNat ≤ 1023 := by
        have h1 : (((nd >>> (20#32 : BitVec 32)) &&& 0x3FF#32)).toNat < 1024 := by
          rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
        omega
      have hsh : ((((nd >>> (20#32 : BitVec 32)) &&& 0x3FF#32)) <<< (10#32 : BitVec 32)).toNat =
          ((((nd >>> (20#32 : BitVec 32)) &&& 0x3FF#32)).toNat * 1024) % 2 ^ 32 := by
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [hsh]; omega
  have hltNat : (nd &&& 0xFFFFF#32).toNat < (scopedNatDepthLim nd).toNat := by
    simpa [BitVec.ult] using hlt
  have hlowLt : nd.toNat % 1048576 < 1048575 := by
    have hand : (nd &&& 0xFFFFF#32).toNat = nd.toNat % 1048576 := by
      have hpow : (0xFFFFF#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 20 - 1) := by decide
      rw [hpow, BitVec.toNat_and, BitVec.toNat_ofNat]
      simpa using Nat.and_two_pow_sub_one_eq_mod nd.toNat 20
    omega
  have hndLt : nd.toNat + 1 < 2 ^ 32 := by
    have h1 := nd.isLt
    have h2 : 1048576 * (nd.toNat / 1048576) + nd.toNat % 1048576 = nd.toNat :=
      Nat.div_add_mod nd.toNat 1048576
    omega
  have haddToNat : (nd + 1#32).toNat = nd.toNat + 1 := by
    rw [BitVec.toNat_add]; simp; omega
  have hdivEq : (nd + 1#32).toNat / 1048576 = nd.toNat / 1048576 := by
    rw [haddToNat]
    have hq := Nat.div_add_mod nd.toNat 1048576
    omega
  have hmodEq : (nd + 1#32).toNat % 1048576 = nd.toNat % 1048576 + 1 := by
    rw [haddToNat]
    have hq := Nat.div_add_mod nd.toNat 1048576
    omega
  have hshrEq : (nd + 1#32) >>> (20#32 : BitVec 32) = nd >>> (20#32 : BitVec 32) := by
    apply BitVec.eq_of_toNat_eq
    have hsh : ∀ x : BitVec 32, (x >>> (20#32 : BitVec 32)).toNat = x.toNat / 1048576 := fun x => by
      change (x >>> (20 : Nat)).toNat = x.toNat / 1048576
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hsh, hsh, hdivEq]
  have hlimEq : scopedNatDepthLim (nd + 1#32) = scopedNatDepthLim nd := by
    unfold scopedNatDepthLim; rw [hshrEq]
  have handEq : ∀ x : BitVec 32, (x &&& 0xFFFFF#32).toNat = x.toNat % 1048576 := fun x => by
    have hpow : (0xFFFFF#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 20 - 1) := by decide
    rw [hpow, BitVec.toNat_and, BitVec.toNat_ofNat]
    simpa using Nat.and_two_pow_sub_one_eq_mod x.toNat 20
  unfold sfTcNatDepthRem
  rw [hlimEq, handEq (nd + 1#32), handEq nd, hmodEq]
  rw [handEq nd] at hltNat
  omega

/-- Guard-cell separation predicate pinning `tc->rec_depth` (`+48`), `tc->max_rec_depth` (`+56`),
and `tc->diag.pad` (`+76`, `ScopedNatDepth`) in memory `m`. -/
@[expose] def sfTcGuardMem (tc rd maxRd : BitVec 64) (nd : BitVec 32) (m : Mem 64) : Prop :=
  ∃ R, (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆
    cell (t := i32) (tc + 76#64) nd ⋆ R) m

/-- Disjointness of a 64-bit address `a` (`[a, a+8)`) from the `tc` guard cells
(`tc + 48..63` and `tc + 76..79`). -/
@[expose] def sfDisjGuard64 (tc a : BitVec 64) : Prop :=
  (∀ i j, i < 8 → j < 8 → a + BitVec.ofNat 64 i ≠ (tc + 48#64) + BitVec.ofNat 64 j) ∧
  (∀ i j, i < 8 → j < 8 → a + BitVec.ofNat 64 i ≠ (tc + 56#64) + BitVec.ofNat 64 j) ∧
  (∀ i j, i < 8 → j < 4 → a + BitVec.ofNat 64 i ≠ (tc + 76#64) + BitVec.ofNat 64 j)

/-- Disjointness of a 32-bit address `a` (`[a, a+4)`) from the `tc` guard cells. -/
@[expose] def sfDisjGuard32 (tc a : BitVec 64) : Prop :=
  (∀ i j, i < 4 → j < 8 → a + BitVec.ofNat 64 i ≠ (tc + 48#64) + BitVec.ofNat 64 j) ∧
  (∀ i j, i < 4 → j < 8 → a + BitVec.ofNat 64 i ≠ (tc + 56#64) + BitVec.ofNat 64 j) ∧
  (∀ i j, i < 4 → j < 4 → a + BitVec.ofNat 64 i ≠ (tc + 76#64) + BitVec.ofNat 64 j)

/-- Fixed `tc + off` offset disjointness helper for 64-bit TC fields (`+8, +16, +40, +64`). -/
theorem sfDisjGuard64_tcOff (tc : BitVec 64) (off : Nat)
    (h1 : ∀ i j, i < 8 → j < 8 → (off + i) % 2 ^ 64 ≠ (48 + j) % 2 ^ 64)
    (h2 : ∀ i j, i < 8 → j < 8 → (off + i) % 2 ^ 64 ≠ (56 + j) % 2 ^ 64)
    (h3 : ∀ i j, i < 8 → j < 4 → (off + i) % 2 ^ 64 ≠ (76 + j) % 2 ^ 64) :
    sfDisjGuard64 tc (tc + BitVec.ofNat 64 off) := by
  have hne : ∀ {k n1 n2 : Nat},
      (∀ i j, i < n1 → j < n2 → (off + i) % 2 ^ 64 ≠ (k + j) % 2 ^ 64) →
      ∀ i j, i < n1 → j < n2 →
        (tc + BitVec.ofNat 64 off) + BitVec.ofNat 64 i ≠
          (tc + BitVec.ofNat 64 k) + BitVec.ofNat 64 j := by
    intro k n1 n2 hk i j hi hj heq
    rw [BitVec.add_assoc, BitVec.add_assoc] at heq
    have hsub := bv64_add_cancel_left heq
    have hnat := congrArg BitVec.toNat hsub
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    have : (off + i) % 2 ^ 64 = (k + j) % 2 ^ 64 := by
      have ha : (off % 2 ^ 64 + i % 2 ^ 64) % 2 ^ 64 = (off + i) % 2 ^ 64 := by
        rw [← Nat.add_mod]
      have hb : (k % 2 ^ 64 + j % 2 ^ 64) % 2 ^ 64 = (k + j) % 2 ^ 64 := by
        rw [← Nat.add_mod]
      omega
    exact hk i j hi hj this
  exact ⟨hne h1, hne h2, hne h3⟩

/-- Fixed `tc + off` offset disjointness helper for 32-bit TC fields (`+36`). -/
theorem sfDisjGuard32_tcOff (tc : BitVec 64) (off : Nat)
    (h1 : ∀ i j, i < 4 → j < 8 → (off + i) % 2 ^ 64 ≠ (48 + j) % 2 ^ 64)
    (h2 : ∀ i j, i < 4 → j < 8 → (off + i) % 2 ^ 64 ≠ (56 + j) % 2 ^ 64)
    (h3 : ∀ i j, i < 4 → j < 4 → (off + i) % 2 ^ 64 ≠ (76 + j) % 2 ^ 64) :
    sfDisjGuard32 tc (tc + BitVec.ofNat 64 off) := by
  have hne : ∀ {k n1 n2 : Nat},
      (∀ i j, i < n1 → j < n2 → (off + i) % 2 ^ 64 ≠ (k + j) % 2 ^ 64) →
      ∀ i j, i < n1 → j < n2 →
        (tc + BitVec.ofNat 64 off) + BitVec.ofNat 64 i ≠
          (tc + BitVec.ofNat 64 k) + BitVec.ofNat 64 j := by
    intro k n1 n2 hk i j hi hj heq
    rw [BitVec.add_assoc, BitVec.add_assoc] at heq
    have hsub := bv64_add_cancel_left heq
    have hnat := congrArg BitVec.toNat hsub
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    have : (off + i) % 2 ^ 64 = (k + j) % 2 ^ 64 := by
      have ha : (off % 2 ^ 64 + i % 2 ^ 64) % 2 ^ 64 = (off + i) % 2 ^ 64 := by
        rw [← Nat.add_mod]
      have hb : (k % 2 ^ 64 + j % 2 ^ 64) % 2 ^ 64 = (k + j) % 2 ^ 64 := by
        rw [← Nat.add_mod]
      omega
    exact hk i j hi hj this
  exact ⟨hne h1, hne h2, hne h3⟩

theorem sfDisjGuard64_tc8 (tc : BitVec 64) : sfDisjGuard64 tc (tc + 8#64) :=
  sfDisjGuard64_tcOff tc 8 (by omega) (by omega) (by omega)
theorem sfDisjGuard64_tc16 (tc : BitVec 64) : sfDisjGuard64 tc (tc + 16#64) :=
  sfDisjGuard64_tcOff tc 16 (by omega) (by omega) (by omega)
theorem sfDisjGuard64_tc40 (tc : BitVec 64) : sfDisjGuard64 tc (tc + 40#64) :=
  sfDisjGuard64_tcOff tc 40 (by omega) (by omega) (by omega)
theorem sfDisjGuard64_tc64 (tc : BitVec 64) : sfDisjGuard64 tc (tc + 64#64) :=
  sfDisjGuard64_tcOff tc 64 (by omega) (by omega) (by omega)
theorem sfDisjGuard32_tc36 (tc : BitVec 64) : sfDisjGuard32 tc (tc + 36#64) :=
  sfDisjGuard32_tcOff tc 36 (by omega) (by omega) (by omega)

/-- Plain `Prop` (ZERO open structures!) tracking `ScopedObjVec` buffer disjointness from `tc`
guard cells. -/
@[expose] def sfVecDisjGuard (tc data sz cap : BitVec 64) : Prop :=
  sz.toNat ≤ cap.toNat ∧ cap ≠ 0xFFFFFFFFFFFFFFFF#64 ∧
    ∀ i : BitVec 64, i.ult cap = true → sfDisjGuard64 tc (data + i * 8#64)

theorem sfVecDisjGuard_empty (tc : BitVec 64) : sfVecDisjGuard tc 0#64 0#64 0#64 :=
  ⟨Nat.le_refl 0, by decide, fun i hi => by simp [BitVec.ult] at hi⟩

/-- Plain `@[expose] def` (ZERO new open hypothesis `structure`/`class`/`inductive`!) refining any
lower-layer extern environment `Γext` with:
1. Guard-cell preservation (`sfTcGuardMem tc rd maxRd nd`) across ALL `115` externs;
2. `.mdata` depth oracle `mdOf` (`∀ e, mdOf e ≤ M`) on `lk_obj_tag` and `lk_ctor_get`;
3. `ScopedObjVec` buffer disjointness from `tc` guard cells on `lk_tc_vec_next_cap` &
   `lk_tc_u64_vec_alloc`;
4. `noEta` (`lk_induct_val_has_eta` returns `0#32`, matching `mkTcLowerDefEqInvH_noEta_wf`). -/
@[expose] def sfTcStackExt (tc : BitVec 64) (M : Nat) (mdOf : BitVec 64 → Nat) (Γext : Env) :
    Env := fun f as bs xs m Q X =>
  (∀ e, mdOf e ≤ M) ∧
  ∀ rd maxRd nd, sfTcGuardMem tc rd maxRd nd m →
    Γext f as bs xs m (fun r m' =>
      sfTcGuardMem tc rd maxRd nd m' ∧
      (match f, as, bs, xs, r with
       | "lk_obj_tag", [.bits 64], [.bits 32], (e, ()), (tag, ()) =>
           tag = 10#32 → 0 < mdOf e
       | "lk_ctor_get", [.bits 64, .bits 32], [.bits 64], (e, idx, ()), (ch, ()) =>
           idx = 1#32 → 0 < mdOf e → mdOf ch < mdOf e
       | "lk_tc_vec_next_cap", [.bits 64, .bits 64], [.bits 64], (_, want, ()), (ncap, ()) =>
           ncap ≠ 0#64 → want.toNat ≤ ncap.toNat ∧ ncap ≠ 0xFFFFFFFFFFFFFFFF#64
       | "lk_tc_u64_vec_alloc", [.bits 64, .bits 64, .bits 64], [.bits 64],
           (_, _, ncap, ()), (raw, ()) =>
           raw ≠ 0#64 → ∀ i : BitVec 64, i.ult ncap = true → sfDisjGuard64 tc (raw + i * 8#64)
       | "lk_induct_val_has_eta", [.bits 64], [.bits 32], _, (he, ()) =>
           he = 0#32
       | _, _, _, _, _ => True) ∧
      Q r m') X

/-! ## 3. Separation-Logic Guard-Transfer Lemmas -/

theorem sfTcGuardMem_rd_eq {tc rd rd' maxRd : BitVec 64} {nd : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} (hg : sfTcGuardMem tc rd maxRd nd m) (h : (cell64 (tc + 48#64) rd' ⋆ R) m) :
    rd' = rd := by
  obtain ⟨Rg, hmg⟩ := hg
  have h1 := loadVal_cell64 h
  have h2 := loadVal_cell64 (show (cell64 (tc + 48#64) rd ⋆
    (cell64 (tc + 56#64) maxRd ⋆ cell (t := i32) (tc + 76#64) nd ⋆ Rg)) m by fperm hmg)
  rw [h1] at h2; exact Option.some.inj h2

theorem sfTcGuardMem_maxRd_eq {tc rd maxRd maxRd' : BitVec 64} {nd : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} (hg : sfTcGuardMem tc rd maxRd nd m) (h : (cell64 (tc + 56#64) maxRd' ⋆ R) m) :
    maxRd' = maxRd := by
  obtain ⟨Rg, hmg⟩ := hg
  have h1 := loadVal_cell64 h
  have h2 := loadVal_cell64 (show (cell64 (tc + 56#64) maxRd ⋆
    (cell64 (tc + 48#64) rd ⋆ cell (t := i32) (tc + 76#64) nd ⋆ Rg)) m by fperm hmg)
  rw [h1] at h2; exact Option.some.inj h2

theorem sfTcGuardMem_nd_eq {tc rd maxRd : BitVec 64} {nd nd' : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : (cell (t := i32) (tc + 76#64) nd' ⋆ R) m) :
    nd' = nd := by
  obtain ⟨Rg, hmg⟩ := hg
  have h1 := loadVal_cell (t := i32) (by decide) h
  have h2 := loadVal_cell (t := i32) (by decide) (show (cell (t := i32) (tc + 76#64) nd ⋆
    (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆ Rg)) m by fperm hmg)
  rw [h1] at h2; exact Option.some.inj h2

/-- Transfer a single disjoint 64-bit cell write (`a`) while preserving `sfTcGuardMem`. -/
theorem sfTcGuardMem_upd64_disj {tc rd maxRd a old v : BitVec 64} {nd : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hdisj : sfDisjGuard64 tc a)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : (cell64 a old ⋆ R) m) :
    ∃ R' : Mem 64 → Prop, (cell64 a old ⋆ R') m ∧
      ∀ m', (cell64 a v ⋆ R') m' → (cell64 a v ⋆ R) m' ∧ sfTcGuardMem tc rd maxRd nd m' := by
  obtain ⟨Rg, hmg⟩ := hg
  have hgAssoc : ((cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆
      cell (t := i32) (tc + 76#64) nd) ⋆ Rg) m := by fperm hmg
  obtain ⟨ma, mb, hu1, hi1, ha, hb⟩ := sep_iff.mp h
  obtain ⟨mc, md, hu2, hi2, hc, _⟩ := sep_iff.mp hgAssoc
  obtain ⟨mc12, mc3, huc, _, hc12, hc3⟩ := sep_iff.mp hc
  obtain ⟨mc1, mc2, huc12, _, hc1, hc2⟩ := sep_iff.mp hc12
  have hac1 : ma.inter mc1 = ∅ := cell64_inter_cell64_empty hdisj.1 ha hc1
  have hac2 : ma.inter mc2 = ∅ := cell64_inter_cell64_empty hdisj.2.1 ha hc2
  have hac3 : ma.inter mc3 = ∅ := cell64_inter_cell_empty (t2 := i32) (by decide) hdisj.2.2 ha hc3
  have hac : ma.inter mc = ∅ := by
    rw [← huc, ← huc12]
    exact sep_mem_inter_union_right (sep_mem_inter_union_right hac1 hac2) hac3
  obtain ⟨r, hur, hir⟩ := sep_disj_mem_transfer hu1 hu2 hi2 hac
  let R' : Mem 64 → Prop := fun mx => R mx ∧ sfTcGuardMem tc rd maxRd nd mx
  refine ⟨R', ?_, fun m' hm' => ?_⟩
  · refine sep_iff.mpr ⟨ma, mb, hu1, hi1, ha, hb, ?_⟩
    have hc' : ((cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆
        cell (t := i32) (tc + 76#64) nd) ⋆ Eq r) mb := sep_iff.mpr ⟨mc, r, hur, hir, hc, rfl⟩
    exact ⟨Eq r, by fperm hc'⟩
  · obtain ⟨mv, mx, hum, him, hv, hR, ⟨Rx, hgx⟩⟩ := sep_iff.mp hm'
    refine ⟨sep_iff.mpr ⟨mv, mx, hum, him, hv, hR⟩, Eq mv ⋆ Rx, ?_⟩
    have hcomb : (Eq mv ⋆ (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆
        cell (t := i32) (tc + 76#64) nd ⋆ Rx)) m' := sep_iff.mpr ⟨mv, mx, hum, him, rfl, hgx⟩
    fperm hcomb

/-- Transfer a single disjoint 32-bit cell write (`a`) while preserving `sfTcGuardMem`. -/
theorem sfTcGuardMem_upd32_disj {tc rd maxRd a : BitVec 64} {old v nd : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hdisj : sfDisjGuard32 tc a)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : (cell (t := i32) a old ⋆ R) m) :
    ∃ R' : Mem 64 → Prop, (cell (t := i32) a old ⋆ R') m ∧
      ∀ m', (cell (t := i32) a v ⋆ R') m' →
        (cell (t := i32) a v ⋆ R) m' ∧ sfTcGuardMem tc rd maxRd nd m' := by
  obtain ⟨Rg, hmg⟩ := hg
  have hgAssoc : ((cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆
      cell (t := i32) (tc + 76#64) nd) ⋆ Rg) m := by fperm hmg
  obtain ⟨ma, mb, hu1, hi1, ha, hb⟩ := sep_iff.mp h
  obtain ⟨mc, md, hu2, hi2, hc, _⟩ := sep_iff.mp hgAssoc
  obtain ⟨mc12, mc3, huc, _, hc12, hc3⟩ := sep_iff.mp hc
  obtain ⟨mc1, mc2, huc12, _, hc1, hc2⟩ := sep_iff.mp hc12
  have hac1 : ma.inter mc1 = ∅ := cell_inter_cell64_empty (t1 := i32) (by decide) hdisj.1 ha hc1
  have hac2 : ma.inter mc2 = ∅ := cell_inter_cell64_empty (t1 := i32) (by decide) hdisj.2.1 ha hc2
  have hac3 : ma.inter mc3 = ∅ :=
    cell_inter_empty (t1 := i32) (t2 := i32) (by decide) (by decide) hdisj.2.2 ha hc3
  have hac : ma.inter mc = ∅ := by
    rw [← huc, ← huc12]
    exact sep_mem_inter_union_right (sep_mem_inter_union_right hac1 hac2) hac3
  obtain ⟨r, hur, hir⟩ := sep_disj_mem_transfer hu1 hu2 hi2 hac
  let R' : Mem 64 → Prop := fun mx => R mx ∧ sfTcGuardMem tc rd maxRd nd mx
  refine ⟨R', ?_, fun m' hm' => ?_⟩
  · refine sep_iff.mpr ⟨ma, mb, hu1, hi1, ha, hb, ?_⟩
    have hc' : ((cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆
        cell (t := i32) (tc + 76#64) nd) ⋆ Eq r) mb := sep_iff.mpr ⟨mc, r, hur, hir, hc, rfl⟩
    exact ⟨Eq r, by fperm hc'⟩
  · obtain ⟨mv, mx, hum, him, hv, hR, ⟨Rx, hgx⟩⟩ := sep_iff.mp hm'
    refine ⟨sep_iff.mpr ⟨mv, mx, hum, him, hv, hR⟩, Eq mv ⋆ Rx, ?_⟩
    have hcomb : (Eq mv ⋆ (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆
        cell (t := i32) (tc + 76#64) nd ⋆ Rx)) m' := sep_iff.mpr ⟨mv, mx, hum, him, rfl, hgx⟩
    fperm hcomb

/-- Transfer a disjoint 2-cell 64-bit write (`a1, a2`, e.g. `tc + 8#64, tc + 16#64` in
`mScopedLctxExit`) while preserving `sfTcGuardMem`. -/
theorem sfTcGuardMem_upd2_64_disj {tc rd maxRd a1 a2 old1 old2 v1 v2 : BitVec 64} {nd : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hd1 : sfDisjGuard64 tc a1) (hd2 : sfDisjGuard64 tc a2)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : (cell64 a1 old1 ⋆ cell64 a2 old2 ⋆ R) m) :
    ∃ R' : Mem 64 → Prop, (cell64 a1 old1 ⋆ cell64 a2 old2 ⋆ R') m ∧
      ∀ m', (cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R') m' →
        (cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m' ∧ sfTcGuardMem tc rd maxRd nd m' := by
  obtain ⟨Rg, hmg⟩ := hg
  have hgAssoc : ((cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆
      cell (t := i32) (tc + 76#64) nd) ⋆ Rg) m := by fperm hmg
  have hAssoc : ((cell64 a1 old1 ⋆ cell64 a2 old2) ⋆ R) m := by fperm h
  obtain ⟨ma, mb, hu1, hi1, ha, hb⟩ := sep_iff.mp hAssoc
  obtain ⟨ma1, ma2, hua, _, ha1, ha2⟩ := sep_iff.mp ha
  obtain ⟨mc, md, hu2, hi2, hc, _⟩ := sep_iff.mp hgAssoc
  obtain ⟨mc12, mc3, huc, _, hc12, hc3⟩ := sep_iff.mp hc
  obtain ⟨mc1, mc2, huc12, _, hc1, hc2⟩ := sep_iff.mp hc12
  have hPair : ∀ {mx : Mem 64} {a : BitVec 64} {v : BitVec 64},
      sfDisjGuard64 tc a → cell64 a v mx → mx.inter mc = ∅ := fun hda hmx => by
    rw [← huc, ← huc12]
    exact sep_mem_inter_union_right
      (sep_mem_inter_union_right (cell64_inter_cell64_empty hda.1 hmx hc1)
        (cell64_inter_cell64_empty hda.2.1 hmx hc2))
      (cell64_inter_cell_empty (t2 := i32) (by decide) hda.2.2 hmx hc3)
  have hac : ma.inter mc = ∅ := by
    rw [← hua]; exact sep_mem_inter_union_left (hPair hd1 ha1) (hPair hd2 ha2)
  obtain ⟨r, hur, hir⟩ := sep_disj_mem_transfer hu1 hu2 hi2 hac
  let R' : Mem 64 → Prop := fun mx => R mx ∧ sfTcGuardMem tc rd maxRd nd mx
  refine ⟨R', ?_, fun m' hm' => ?_⟩
  · have hA' : ((cell64 a1 old1 ⋆ cell64 a2 old2) ⋆ R') m := by
      refine sep_iff.mpr ⟨ma, mb, hu1, hi1, ha, hb, ?_⟩
      have hc' : ((cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆
          cell (t := i32) (tc + 76#64) nd) ⋆ Eq r) mb := sep_iff.mpr ⟨mc, r, hur, hir, hc, rfl⟩
      exact ⟨Eq r, by fperm hc'⟩
    fperm hA'
  · have hA' : ((cell64 a1 v1 ⋆ cell64 a2 v2) ⋆ R') m' := by fperm hm'
    obtain ⟨mv, mx, hum, him, hv, hR, ⟨Rx, hgx⟩⟩ := sep_iff.mp hA'
    have hOut : ((cell64 a1 v1 ⋆ cell64 a2 v2) ⋆ R) m' := sep_iff.mpr ⟨mv, mx, hum, him, hv, hR⟩
    refine ⟨by fperm hOut, Eq mv ⋆ Rx, ?_⟩
    have hcomb : (Eq mv ⋆ (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆
        cell (t := i32) (tc + 76#64) nd ⋆ Rx)) m' := sep_iff.mpr ⟨mv, mx, hum, him, rfl, hgx⟩
    fperm hcomb

/-- Transfer `ScopedRecDepth` entry `(rd, maxRd, fl) ↦ (rd + 1, maxRd, fl - 1)` while preserving
`cell32 (tc + 76#64) nd` into `sfTcGuardMem tc (rd + 1#64) maxRd nd`. -/
theorem sfTcGuardMem_recEnter {tc rd maxRd fl : BitVec 64} {nd : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆ cell64 (tc + 64#64) fl ⋆ R) m) :
    ∃ R' : Mem 64 → Prop,
      (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆ cell64 (tc + 64#64) fl ⋆ R') m ∧
      ∀ m1, (cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆
             cell64 (tc + 64#64) (fl - 1#64) ⋆ R') m1 →
        (cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆
         cell64 (tc + 64#64) (fl - 1#64) ⋆ R) m1 ∧
        sfTcGuardMem tc (rd + 1#64) maxRd nd m1 := by
  obtain ⟨Rg, hmg⟩ := hg
  have hndM : (cell (t := i32) (tc + 76#64) nd ⋆
      (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆ Rg)) m := by fperm hmg
  have hAssoc : ((cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆
      cell64 (tc + 64#64) fl) ⋆ R) m := by fperm h
  obtain ⟨ma, mb, hu1, hi1, ha, hb⟩ := sep_iff.mp hAssoc
  obtain ⟨ma12, ma3, hua, _, ha12, ha3⟩ := sep_iff.mp ha
  obtain ⟨ma1, ma2, hua12, _, ha1, ha2⟩ := sep_iff.mp ha12
  obtain ⟨mc, md, hu2, hi2, hc, _⟩ := sep_iff.mp hndM
  have hDisj76 : ∀ {off : Nat}, off = 48 ∨ off = 56 ∨ off = 64 →
      ∀ i j, i < 8 → j < 4 →
        (tc + BitVec.ofNat 64 off) + BitVec.ofNat 64 i ≠ (tc + 76#64) + BitVec.ofNat 64 j := by
    intro off hoff i j hi hj heq
    rw [BitVec.add_assoc, BitVec.add_assoc] at heq
    have hsub := bv64_add_cancel_left heq
    have hnat := congrArg BitVec.toNat hsub
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    rcases hoff with rfl | rfl | rfl <;> omega
  have hac : ma.inter mc = ∅ := by
    rw [← hua, ← hua12]
    exact sep_mem_inter_union_left
      (sep_mem_inter_union_left
        (cell64_inter_cell_empty (t2 := i32) (by decide) (hDisj76 (Or.inl rfl)) ha1 hc)
        (cell64_inter_cell_empty (t2 := i32) (by decide) (hDisj76 (Or.inr (Or.inl rfl))) ha2 hc))
      (cell64_inter_cell_empty (t2 := i32) (by decide) (hDisj76 (Or.inr (Or.inr rfl))) ha3 hc)
  obtain ⟨r, hur, hir⟩ := sep_disj_mem_transfer hu1 hu2 hi2 hac
  let R' : Mem 64 → Prop := fun mx => R mx ∧ ∃ Rx, (cell (t := i32) (tc + 76#64) nd ⋆ Rx) mx
  refine ⟨R', ?_, fun m1 hm1 => ?_⟩
  · have hA' : ((cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆
        cell64 (tc + 64#64) fl) ⋆ R') m :=
      sep_iff.mpr ⟨ma, mb, hu1, hi1, ha, hb, Eq r, sep_iff.mpr ⟨mc, r, hur, hir, hc, rfl⟩⟩
    fperm hA'
  · have hA1 : ((cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆
        cell64 (tc + 64#64) (fl - 1#64)) ⋆ R') m1 := by fperm hm1
    obtain ⟨mv, mx, hum, him, hv, hR, ⟨Rx, hnd1⟩⟩ := sep_iff.mp hA1
    have hOut : ((cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆
        cell64 (tc + 64#64) (fl - 1#64)) ⋆ R) m1 := sep_iff.mpr ⟨mv, mx, hum, him, hv, hR⟩
    have hComb : ((cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆
        cell64 (tc + 64#64) (fl - 1#64)) ⋆ (cell (t := i32) (tc + 76#64) nd ⋆ Rx)) m1 :=
      sep_iff.mpr ⟨mv, mx, hum, him, hv, hnd1⟩
    exact ⟨by fperm hOut, cell64 (tc + 64#64) (fl - 1#64) ⋆ Rx, by fperm hComb⟩

/-- Transfer `ScopedRecDepth` exit `(rd + 1) ↦ rd` while preserving `maxRd` and `nd`. -/
theorem sfTcGuardMem_recExit {tc rd maxRd : BitVec 64} {nd : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} (hg : sfTcGuardMem tc (rd + 1#64) maxRd nd m)
    (h : (cell64 (tc + 48#64) (rd + 1#64) ⋆ R) m) :
    ∃ R' : Mem 64 → Prop, (cell64 (tc + 48#64) (rd + 1#64) ⋆ R') m ∧
      ∀ m', (cell64 (tc + 48#64) rd ⋆ R') m' →
        (cell64 (tc + 48#64) rd ⋆ R) m' ∧ sfTcGuardMem tc rd maxRd nd m' := by
  obtain ⟨Rg, hmg⟩ := hg
  have hRestM : ((cell64 (tc + 56#64) maxRd ⋆ cell (t := i32) (tc + 76#64) nd) ⋆
      (cell64 (tc + 48#64) (rd + 1#64) ⋆ Rg)) m := by fperm hmg
  obtain ⟨ma, mb, hu1, hi1, ha, hb⟩ := sep_iff.mp h
  obtain ⟨mc, md, hu2, hi2, hc, _⟩ := sep_iff.mp hRestM
  obtain ⟨mc1, mc2, huc, _, hc1, hc2⟩ := sep_iff.mp hc
  have h48_56 : ∀ i j, i < 8 → j < 8 →
      (tc + 48#64) + BitVec.ofNat 64 i ≠ (tc + 56#64) + BitVec.ofNat 64 j := by
    intro i j hi hj heq; rw [BitVec.add_assoc, BitVec.add_assoc] at heq
    have hsub := bv64_add_cancel_left heq
    have hnat := congrArg BitVec.toNat hsub
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; omega
  have h48_76 : ∀ i j, i < 8 → j < 4 →
      (tc + 48#64) + BitVec.ofNat 64 i ≠ (tc + 76#64) + BitVec.ofNat 64 j := by
    intro i j hi hj heq; rw [BitVec.add_assoc, BitVec.add_assoc] at heq
    have hsub := bv64_add_cancel_left heq
    have hnat := congrArg BitVec.toNat hsub
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; omega
  have hac : ma.inter mc = ∅ := by
    rw [← huc]
    exact sep_mem_inter_union_right
      (cell64_inter_cell64_empty h48_56 ha hc1)
      (cell64_inter_cell_empty (t2 := i32) (by decide) h48_76 ha hc2)
  obtain ⟨r, hur, hir⟩ := sep_disj_mem_transfer hu1 hu2 hi2 hac
  let R' : Mem 64 → Prop := fun mx =>
    R mx ∧ ∃ Rx, (cell64 (tc + 56#64) maxRd ⋆ cell (t := i32) (tc + 76#64) nd ⋆ Rx) mx
  refine ⟨R', ?_, fun m' hm' => ?_⟩
  · refine sep_iff.mpr ⟨ma, mb, hu1, hi1, ha, hb, Eq r, ?_⟩
    have hc' : ((cell64 (tc + 56#64) maxRd ⋆ cell (t := i32) (tc + 76#64) nd) ⋆ Eq r) mb :=
      sep_iff.mpr ⟨mc, r, hur, hir, hc, rfl⟩
    fperm hc'
  · obtain ⟨mv, mx, hum, him, hv, hR, ⟨Rx, hrest1⟩⟩ := sep_iff.mp hm'
    have hComb : (cell64 (tc + 48#64) rd ⋆
        (cell64 (tc + 56#64) maxRd ⋆ cell (t := i32) (tc + 76#64) nd ⋆ Rx)) m' :=
      sep_iff.mpr ⟨mv, mx, hum, him, hv, hrest1⟩
    exact ⟨sep_iff.mpr ⟨mv, mx, hum, him, hv, hR⟩, Rx, by fperm hComb⟩

/-- Transfer `ScopedNatDepth` entry/exit `nd ↦ ndNew` while preserving `(rd, maxRd)`. -/
theorem sfTcGuardMem_natUpd {tc rd maxRd : BitVec 64} {nd ndNew : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : (cell (t := i32) (tc + 76#64) nd ⋆ R) m) :
    ∃ R' : Mem 64 → Prop, (cell (t := i32) (tc + 76#64) nd ⋆ R') m ∧
      ∀ m', (cell (t := i32) (tc + 76#64) ndNew ⋆ R') m' →
        (cell (t := i32) (tc + 76#64) ndNew ⋆ R) m' ∧ sfTcGuardMem tc rd maxRd ndNew m' := by
  obtain ⟨Rg, hmg⟩ := hg
  have hRestM : ((cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd) ⋆
      (cell (t := i32) (tc + 76#64) nd ⋆ Rg)) m := by fperm hmg
  obtain ⟨ma, mb, hu1, hi1, ha, hb⟩ := sep_iff.mp h
  obtain ⟨mc, md, hu2, hi2, hc, _⟩ := sep_iff.mp hRestM
  obtain ⟨mc1, mc2, huc, _, hc1, hc2⟩ := sep_iff.mp hc
  have h76 : ∀ {off : Nat}, off = 48 ∨ off = 56 →
      ∀ i j, i < 4 → j < 8 →
        (tc + 76#64) + BitVec.ofNat 64 i ≠ (tc + BitVec.ofNat 64 off) + BitVec.ofNat 64 j := by
    intro off hoff i j hi hj heq; rw [BitVec.add_assoc, BitVec.add_assoc] at heq
    have hsub := bv64_add_cancel_left heq
    have hnat := congrArg BitVec.toNat hsub
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    rcases hoff with rfl | rfl <;> omega
  have hac : ma.inter mc = ∅ := by
    rw [← huc]
    exact sep_mem_inter_union_right
      (cell_inter_cell64_empty (t1 := i32) (by decide) (h76 (Or.inl rfl)) ha hc1)
      (cell_inter_cell64_empty (t1 := i32) (by decide) (h76 (Or.inr rfl)) ha hc2)
  obtain ⟨r, hur, hir⟩ := sep_disj_mem_transfer hu1 hu2 hi2 hac
  let R' : Mem 64 → Prop := fun mx =>
    R mx ∧ ∃ Rx, (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆ Rx) mx
  refine ⟨R', ?_, fun m' hm' => ?_⟩
  · refine sep_iff.mpr ⟨ma, mb, hu1, hi1, ha, hb, Eq r, ?_⟩
    have hc' : ((cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd) ⋆ Eq r) mb :=
      sep_iff.mpr ⟨mc, r, hur, hir, hc, rfl⟩
    fperm hc'
  · obtain ⟨mv, mx, hum, him, hv, hR, ⟨Rx, hrest1⟩⟩ := sep_iff.mp hm'
    have hComb : (cell (t := i32) (tc + 76#64) ndNew ⋆
        (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆ Rx)) m' :=
      sep_iff.mpr ⟨mv, mx, hum, him, hv, hrest1⟩
    exact ⟨sep_iff.mpr ⟨mv, mx, hum, him, hv, hR⟩, Rx, by fperm hComb⟩

/-! ## 4. Guard-Preserving Relation & Core CPS Combinator Lemmas -/

/-- True iff `f` is one of the `51` reachable internal `lean__tc_*` functions
(where `tc` is arg 1). -/
@[expose] def sfTcIsLeanFn : Sym → Bool
  | "lean__tc_check" | "lean__tc_ensure_pi_core" | "lean__tc_ensure_sort"
  | "lean__tc_ensure_sort_core" | "lean__tc_eta_expand_iota_reduce_recursor"
  | "lean__tc_expand_eta_struct" | "lean__tc_inductive_reduce_rec" | "lean__tc_infer"
  | "lean__tc_infer_app" | "lean__tc_infer_constant" | "lean__tc_infer_fvar"
  | "lean__tc_infer_lambda" | "lean__tc_infer_let" | "lean__tc_infer_lit" | "lean__tc_infer_pi"
  | "lean__tc_infer_proj" | "lean__tc_infer_type_core" | "lean__tc_is_def_eq"
  | "lean__tc_is_def_eq_app" | "lean__tc_is_def_eq_args" | "lean__tc_is_def_eq_binding"
  | "lean__tc_is_def_eq_core" | "lean__tc_is_def_eq_offset" | "lean__tc_is_def_eq_proof_irrel"
  | "lean__tc_is_def_eq_unit_like" | "lean__tc_is_prop" | "lean__tc_is_unit_like"
  | "lean__tc_lazy_delta_proj_reduction" | "lean__tc_lazy_delta_reduction"
  | "lean__tc_lazy_delta_reduction_step" | "lean__tc_mk_nullary_cnstr"
  | "lean__tc_quick_is_def_eq" | "lean__tc_quot_reduce_rec" | "lean__tc_reduce_bin_nat_op"
  | "lean__tc_reduce_bin_nat_pred" | "lean__tc_reduce_nat" | "lean__tc_reduce_pow"
  | "lean__tc_reduce_proj" | "lean__tc_reduce_proj_core" | "lean__tc_reduce_recursor"
  | "lean__tc_reduce_shiftLeft" | "lean__tc_to_cnstr_when_K"
  | "lean__tc_to_cnstr_when_structure" | "lean__tc_try_eta_expansion_core"
  | "lean__tc_try_eta_struct_core" | "lean__tc_try_string_lit_expansion_core"
  | "lean__tc_try_unfold_proj_app" | "lean__tc_whnf" | "lean__tc_whnf_core"
  | "lean__tc_whnf_core_cached" | "lean__tc_whnf_fvar" => true
  | _ => false

/-- True iff `f` is one of the `13` reachable `lk_tc_*` C-ABI wrappers (where `tc` is arg 0). -/
@[expose] def sfTcIsLkFn : Sym → Bool
  | "lk_tc_check" | "lk_tc_ensure_pi_core" | "lk_tc_ensure_sort" | "lk_tc_ensure_sort_core"
  | "lk_tc_inductive_reduce_rec" | "lk_tc_infer" | "lk_tc_is_def_eq" | "lk_tc_is_prop"
  | "lk_tc_reduce_nat" | "lk_tc_reduce_proj_core" | "lk_tc_reduce_recursor" | "lk_tc_whnf"
  | "lk_tc_whnf_core" => true
  | _ => false

/-- `tc`-argument matching predicate for internal `lean__tc_*` and reachable `lk_tc_*` callees. -/
@[expose] def sfTcArgOk (tc : BitVec 64) (f : Sym) : (as : List Ty) → Tup Val as → Prop
  | .bits 64 :: .bits 64 :: _, (a, b, _) =>
      if sfTcIsLeanFn f then b = tc else if sfTcIsLkFn f then a = tc else True
  | _, _ => True

/-- Guard-preserving call relation `sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ f as bs`: every `Γ₁` call to
`f` matching `sfTcArgOk tc f as xs` from `sfTcGuardMem tc rd maxRd nd m` lifts to `Γ₂` preserving
`sfTcGuardMem` (zero `SpecMono` required!). -/
@[expose] def sfGuardCallOk (tc rd maxRd : BitVec 64) (nd : BitVec 32) (Γ₁ Γ₂ : Env)
    (f : Sym) (as bs : List Ty) : Prop :=
  ∀ xs m P, sfTcArgOk tc f as xs → sfTcGuardMem tc rd maxRd nd m →
    Γ₁ f as bs xs m P (fun _ _ _ _ => False) →
    ∃ P', Γ₂ f as bs xs m P' (fun _ _ _ _ => False) ∧
      ∀ r m', P' r m' → sfTcGuardMem tc rd maxRd nd m' ∧ P r m'

/-- All `115` lower-layer externs in `lkTcFullRecMod.externs` preserve `sfTcGuardMem` from `Γ₁`
into `Γ₂` (plus `mdOf`, `vec_alloc`/`vec_next_cap`, and `noEta` postconditions). -/
@[expose] def sfGuardExtOk (tc rd maxRd : BitVec 64) (nd : BitVec 32) (M : Nat)
    (mdOf : BitVec 64 → Nat) (Γ₁ Γ₂ : Env) : Prop :=
  (∀ ex ∈ lkTcFullRecMod.externs, sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ ex.name ex.as ex.rs) ∧
  (∀ e m P, sfTcGuardMem tc rd maxRd nd m →
    Γ₁ "lk_obj_tag" t1 [i32] (e, ()) m P (fun _ _ _ _ => False) →
    Γ₂ "lk_obj_tag" t1 [i32] (e, ()) m
      (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ (r.1 = 10#32 → 0 < mdOf e) ∧ P r m')
      (fun _ _ _ _ => False)) ∧
  (∀ e idx m P, sfTcGuardMem tc rd maxRd nd m →
    Γ₁ "lk_ctor_get" [i64, i32] t1 (e, idx, ()) m P (fun _ _ _ _ => False) →
    Γ₂ "lk_ctor_get" [i64, i32] t1 (e, idx, ()) m
      (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧
        (idx = 1#32 → 0 < mdOf e → mdOf r.1 < mdOf e) ∧ P r m')
      (fun _ _ _ _ => False)) ∧
  (∀ cap want m P, sfTcGuardMem tc rd maxRd nd m →
    Γ₁ "lk_tc_vec_next_cap" t2 t1 (cap, want, ()) m P (fun _ _ _ _ => False) →
    Γ₂ "lk_tc_vec_next_cap" t2 t1 (cap, want, ()) m
      (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧
        (r.1 ≠ 0#64 → want.toNat ≤ r.1.toNat ∧ r.1 ≠ 0xFFFFFFFFFFFFFFFF#64) ∧ P r m')
      (fun _ _ _ _ => False)) ∧
  (∀ mh old ncap m P, sfTcGuardMem tc rd maxRd nd m →
    Γ₁ "lk_tc_u64_vec_alloc" t3 t1 (mh, old, ncap, ()) m P (fun _ _ _ _ => False) →
    Γ₂ "lk_tc_u64_vec_alloc" t3 t1 (mh, old, ncap, ()) m
      (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧
        (r.1 ≠ 0#64 → ∀ i : BitVec 64, i.ult ncap = true → sfDisjGuard64 tc (r.1 + i * 8#64)) ∧
        P r m')
      (fun _ _ _ _ => False)) ∧
  (∀ iv m P, sfTcGuardMem tc rd maxRd nd m →
    Γ₁ "lk_induct_val_has_eta" t1 [i32] (iv, ()) m P (fun _ _ _ _ => False) →
    Γ₂ "lk_induct_val_has_eta" t1 [i32] (iv, ()) m
      (fun r m' => sfTcGuardMem tc rd maxRd nd m' ∧ r.1 = 0#32 ∧ P r m')
      (fun _ _ _ _ => False)) ∧
  (∀ e, mdOf e ≤ M)

/-- Lift a single `cCall` across any guard-preserving callee relation. -/
theorem cCall_g {tc rd maxRd : BitVec 64} {nd : BitVec 32} {Γ₁ Γ₂ : Env}
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {k1 k2 : Post bs} {m : Mem 64}
    (hcal : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ f as bs)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : cCall Γ₁ f as bs xs k1 m)
    (hk : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → k1 r m' → k2 r m')
    (harg : sfTcArgOk tc f as xs := by first | rfl | trivial) :
    cCall Γ₂ f as bs xs k2 m :=
  let ⟨P, hP, hcont⟩ := h
  let ⟨P', hP', himp⟩ := hcal xs m P harg hg hP
  ⟨P', hP', fun r m' hp' => let ⟨hg', hp⟩ := himp r m' hp'; hk r m' hg' (hcont r m' hp)⟩

/-- Lift any extern `cCall` using `sfGuardExtOk`. -/
theorem cCall_ext_g {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat} {mdOf : BitVec 64 → Nat}
    {Γ₁ Γ₂ : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as} {k1 k2 : Post bs} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hmem : (lkTcFullRecExterns.any fun e =>
      e.name == f && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : cCall Γ₁ f as bs xs k1 m)
    (hk : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → k1 r m' → k2 r m') :
    cCall Γ₂ f as bs xs k2 m := by
  have hex : Extern.mk f as bs ∈ lkTcFullRecMod.externs := by
    obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hmem
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
    rcases e with ⟨nm, eas, ers⟩; rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he
  have harg : sfTcArgOk tc f as xs := by
    have hall : (lkTcFullRecExterns.all fun e =>
      !sfTcIsLeanFn e.name && !sfTcIsLkFn e.name) = true :=
      by decide
    have h1 := List.all_eq_true.mp hall (Extern.mk f as bs) hex
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    unfold sfTcArgOk; split
    · simp [h1.1, h1.2]
    · trivial
  exact cCall_g (hext.1 (Extern.mk f as bs) hex) hg h hk harg

theorem mRd32_g {tc rd maxRd a : BitVec 64} {nd : BitVec 32} {k1 k2 : BitVec 32 → Mem 64 → Prop}
    {m : Mem 64} (hg : sfTcGuardMem tc rd maxRd nd m) (h : mRd32 a k1 m)
    (hk : ∀ v m', sfTcGuardMem tc rd maxRd nd m' → k1 v m' → k2 v m') :
    mRd32 a k2 m :=
  let ⟨v, R, hm, h1⟩ := h; ⟨v, R, hm, hk v m hg h1⟩

theorem mRd64_g {tc rd maxRd a : BitVec 64} {nd : BitVec 32} {k1 k2 : BitVec 64 → Mem 64 → Prop}
    {m : Mem 64} (hg : sfTcGuardMem tc rd maxRd nd m) (h : mRd64 a k1 m)
    (hk : ∀ v m', sfTcGuardMem tc rd maxRd nd m' → k1 v m' → k2 v m') :
    mRd64 a k2 m :=
  let ⟨v, R, hm, h1⟩ := h; ⟨v, R, hm, hk v m hg h1⟩

theorem mTcRt_g {tc rd maxRd : BitVec 64} {nd : BitVec 32} {k1 k2 : BitVec 64 → Mem 64 → Prop}
    {m : Mem 64} (hg : sfTcGuardMem tc rd maxRd nd m) (h : mTcRt tc k1 m)
    (hk : ∀ rt m', sfTcGuardMem tc rd maxRd nd m' → k1 rt m' → k2 rt m') :
    mTcRt tc k2 m :=
  mRd64_g hg h fun _ _ hg1 h1 => mRd64_g hg1 h1 hk

theorem mTcStPool_g {tc rd maxRd : BitVec 64} {nd : BitVec 32}
    {k1 k2 : BitVec 64 → BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : mTcStPool tc k1 m)
    (hk : ∀ st pool m', sfTcGuardMem tc rd maxRd nd m' → k1 st pool m' → k2 st pool m') :
    mTcStPool tc k2 m :=
  mRd64_g hg h fun st _ hg1 h1 => mRd64_g hg1 h1 fun pool m' hg2 h2 => hk st pool m' hg2 h2

theorem mTcStRtPoolEnv_g {tc rd maxRd : BitVec 64} {nd : BitVec 32}
    {k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : mTcStRtPoolEnv tc k1 m)
    (hk : ∀ st rt pool env m', sfTcGuardMem tc rd maxRd nd m' →
      k1 st rt pool env m' → k2 st rt pool env m') :
    mTcStRtPoolEnv tc k2 m :=
  mRd64_g hg h fun st _ hg1 h1 => mRd64_g hg1 h1 fun rt _ hg2 h2 =>
    mRd64_g hg2 h2 fun pool _ hg3 h3 => mRd64_g hg3 h3 fun env m' hg4 h4 =>
      hk st rt pool env m' hg4 h4

theorem mWr64_disj_g {tc rd maxRd a v : BitVec 64} {nd : BitVec 32} {k1 k2 : Mem 64 → Prop}
    {m : Mem 64} (hdisj : sfDisjGuard64 tc a) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mWr64 a v k1 m) (hk : ∀ m', sfTcGuardMem tc rd maxRd nd m' → k1 m' → k2 m') :
    mWr64 a v k2 m := by
  obtain ⟨old, R, hm, hupd⟩ := h
  obtain ⟨R', hm', hpost⟩ := sfTcGuardMem_upd64_disj (v := v) hdisj hg hm
  exact ⟨old, R', hm', fun m' h' => let ⟨hR, hg'⟩ := hpost m' h'; hk m' hg' (hupd m' hR)⟩

theorem mUpd64_disj_g {tc rd maxRd a : BitVec 64} {nd : BitVec 32} {f : BitVec 64 → BitVec 64}
    {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64} (hdisj : sfDisjGuard64 tc a)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : mUpd64 a f k1 m)
    (hk : ∀ old m', sfTcGuardMem tc rd maxRd nd m' → k1 old m' → k2 old m') :
    mUpd64 a f k2 m := by
  obtain ⟨old, R, hm, hupd⟩ := h
  obtain ⟨R', hm', hpost⟩ := sfTcGuardMem_upd64_disj (v := f old) hdisj hg hm
  exact ⟨old, R', hm', fun m' h' => let ⟨hR, hg'⟩ := hpost m' h'; hk old m' hg' (hupd m' hR)⟩

theorem mTcFail_g {tc rd maxRd e1 e2 nm : BitVec 64} {nd code : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mTcFail Γ₁ tc code e1 e2 nm k1 m)
    (hk : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → k1 ec m' → k2 ec m') :
    mTcFail Γ₂ tc code e1 e2 nm k2 m :=
  cCall_ext_g hext (by decide) hg h fun _ _ hg1 h1 =>
    mRd32_g hg1 h1 fun _ m' hg2 h2 => hk _ m' hg2 h2

theorem mTcErrCode_g {tc rd maxRd : BitVec 64} {nd fb : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mTcErrCode Γ₁ tc fb k1 m)
    (hk : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → k1 ec m' → k2 ec m') :
    mTcErrCode Γ₂ tc fb k2 m :=
  mRd32_g hg h fun err m1 hg1 h1 => by
    by_cases he : err ≠ 0#32
    · rw [ite_eq_left he] at h1 ⊢; exact hk err m1 hg1 h1
    · rw [ite_eq_right he] at h1 ⊢; exact mTcFail_g hext hg1 h1 hk

theorem mTcEnsureErr_g {tc rd maxRd : BitVec 64} {nd code : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mTcEnsureErr Γ₁ tc code k1 m)
    (hk : ∀ m', sfTcGuardMem tc rd maxRd nd m' → k1 m' → k2 m') :
    mTcEnsureErr Γ₂ tc code k2 m :=
  mRd32_g hg h fun err m1 hg1 h1 => by
    by_cases hc : err = 0#32 ∧ code ≠ 0#32
    · rw [ite_eq_left hc] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun _ m' hg2 h2 => hk m' hg2 h2
    · rw [ite_eq_right hc] at h1 ⊢; exact hk m1 hg1 h1

theorem mAdoptExpr_g {tc rd maxRd raw : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onErr1 onErr2 : BitVec 32 → Mem 64 → Prop}
    {onOk1 onOk2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mAdoptExpr Γ₁ tc raw onErr1 onOk1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onErr1 ec m' → onErr2 ec m')
    (hO : ∀ v m', sfTcGuardMem tc rd maxRd nd m' → onOk1 v m' → onOk2 v m') :
    mAdoptExpr Γ₂ tc raw onErr2 onOk2 m := by
  dsimp only [mAdoptExpr] at h ⊢
  by_cases hr : raw = 0#64
  · rw [ite_eq_left hr] at h ⊢; exact mTcFail_g hext hg h hE
  · rw [ite_eq_right hr] at h ⊢; exact hO raw m hg h

theorem mAdoptTcRes_g {tc rd maxRd rt raw : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onErr1 onErr2 : BitVec 32 → Mem 64 → Prop}
    {onOk1 onOk2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mAdoptTcRes Γ₁ rt tc raw onErr1 onOk1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onErr1 ec m' → onErr2 ec m')
    (hO : ∀ v m', sfTcGuardMem tc rd maxRd nd m' → onOk1 v m' → onOk2 v m') :
    mAdoptTcRes Γ₂ rt tc raw onErr2 onOk2 m :=
  mRd32_g hg h fun err m1 hg1 h1 => by
    by_cases he : err ≠ 0#32
    · rw [ite_eq_left he] at h1 ⊢
      by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at h1 ⊢
        exact cCall_ext_g hext (by decide) hg1 h1 fun _ _ hg2 h2 => mRd32_g hg2 h2 hE
      · rw [ite_eq_right hr] at h1 ⊢; exact hE err m1 hg1 h1
    · rw [ite_eq_right he] at h1 ⊢
      by_cases hr : raw = 0#64
      · rw [ite_eq_left hr] at h1 ⊢; exact mTcFail_g hext hg1 h1 hE
      · rw [ite_eq_right hr] at h1 ⊢; exact hO raw m1 hg1 h1

theorem mAdoptTcOptRes_g {tc rd maxRd rt raw : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onErr1 onErr2 : BitVec 32 → Mem 64 → Prop}
    {onN1 onN2 : Mem 64 → Prop} {onS1 onS2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mAdoptTcOptRes Γ₁ rt tc raw onErr1 onN1 onS1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onErr1 ec m' → onErr2 ec m')
    (hN : ∀ m', sfTcGuardMem tc rd maxRd nd m' → onN1 m' → onN2 m')
    (hS : ∀ v m', sfTcGuardMem tc rd maxRd nd m' → onS1 v m' → onS2 v m') :
    mAdoptTcOptRes Γ₂ rt tc raw onErr2 onN2 onS2 m :=
  mRd32_g hg h fun err m1 hg1 h1 => by
    by_cases he : err ≠ 0#32
    · rw [ite_eq_left he] at h1 ⊢
      by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at h1 ⊢
        exact cCall_ext_g hext (by decide) hg1 h1 fun _ _ hg2 h2 => mRd32_g hg2 h2 hE
      · rw [ite_eq_right hr] at h1 ⊢; exact hE err m1 hg1 h1
    · rw [ite_eq_right he] at h1 ⊢
      by_cases hr : raw = 0#64
      · rw [ite_eq_left hr] at h1 ⊢; exact hN m1 hg1 h1
      · rw [ite_eq_right hr] at h1 ⊢; exact hS raw m1 hg1 h1

theorem collectAppArgsSpec_g {tc rd maxRd mh e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env}
    {k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : collectAppArgsSpec Γ₁ mh e k1 m)
    (hk : ∀ raw n hd m', sfTcGuardMem tc rd maxRd nd m' → k1 raw n hd m' → k2 raw n hd m') :
    collectAppArgsSpec Γ₂ mh e k2 m :=
  cCall_ext_g hext (by decide) hg h fun ⟨n, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hn : n = 0#64
    · rw [ite_eq_left hn] at h1 ⊢; exact hk 0#64 0#64 e m1 hg1 h1
    · rw [ite_eq_right hn] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨raw, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢
        by_cases hr : raw = 0#64
        · rw [ite_eq_left hr] at h2 ⊢; exact hk 0#64 0#64 0#64 m2 hg2 h2
        · rw [ite_eq_right hr] at h2 ⊢
          exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨hd, ⟨⟩⟩ m3 hg3 h3 => hk raw n hd m3 hg3 h3

theorem cDec1N_g {tc rd maxRd rt : BitVec 64} {nd : BitVec 32} {M : Nat} {mdOf : BitVec 64 → Nat}
    {Γ₁ Γ₂ : Env} (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) :
    ∀ n {k1 k2 : Mem 64 → Prop} {m : Mem 64},
      sfTcGuardMem tc rd maxRd nd m → cDec1N Γ₁ rt n k1 m →
      (∀ m', sfTcGuardMem tc rd maxRd nd m' → k1 m' → k2 m') →
      cDec1N Γ₂ rt n k2 m
  | 0, _, _, _, hg, h, hk => hk _ hg h
  | n + 1, _, _, _, hg, h, hk =>
      cCall_ext_g hext (by decide) hg h fun _ _ hg1 h1 => cDec1N_g hext n hg1 h1 hk

theorem mScopedLctxEnter_g {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {m : Mem 64} (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : mScopedLctxEnter Γ₁ tc k1 m)
    (hk : ∀ sh sn m', sfTcGuardMem tc rd maxRd nd m' → k1 sh sn m' → k2 sh sn m') :
    mScopedLctxEnter Γ₂ tc k2 m :=
  let ⟨sh, sn, R, hm, hinc⟩ := h
  ⟨sh, sn, R, hm, cCall_ext_g hext (by decide) hg hinc fun _ m' hg' h' => hk sh sn m' hg' h'⟩

theorem mScopedLctxExit_g {tc rd maxRd rt sh sn : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mScopedLctxExit Γ₁ rt tc sh sn k1 m)
    (hk : ∀ m', sfTcGuardMem tc rd maxRd nd m' → k1 m' → k2 m') :
    mScopedLctxExit Γ₂ rt tc sh sn k2 m := by
  obtain ⟨cur, oldN, R, hm, hupd⟩ := h
  obtain ⟨R', hm', hpost⟩ := sfTcGuardMem_upd2_64_disj (v1 := sh) (v2 := sn)
    (sfDisjGuard64_tc8 tc) (sfDisjGuard64_tc16 tc) hg hm
  exact ⟨cur, oldN, R', hm', fun m' h' =>
    let ⟨hR, hg'⟩ := hpost m' h'
    cCall_ext_g hext (by decide) hg' (hupd m' hR) fun _ m'' hg'' h'' => hk m'' hg'' h''⟩

theorem mObjVecPushExpr_g {tc rd maxRd rt data sz cap o : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env}
    {k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (hvec : sfVecDisjGuard tc data sz cap) (h : mObjVecPushExpr Γ₁ rt data sz cap o k1 m)
    (hk : ∀ d s c ok m', sfTcGuardMem tc rd maxRd nd m' → sfVecDisjGuard tc d s c →
      k1 d s c ok m' → k2 d s c ok m') :
    mObjVecPushExpr Γ₂ rt data sz cap o k2 m := by
  dsimp only [mObjVecPushExpr] at h ⊢
  have hFail : ∀ d s c m1, sfTcGuardMem tc rd maxRd nd m1 → sfVecDisjGuard tc d s c →
      cDec Γ₁ rt o (cDec Γ₁ rt 1#64 (k1 d s c 0#32)) m1 →
      cDec Γ₂ rt o (cDec Γ₂ rt 1#64 (k2 d s c 0#32)) m1 := fun d s c m1 hg1 hv1 hf =>
    cCall_ext_g hext (by decide) hg1 hf fun _ _ hg2 hf2 =>
      cCall_ext_g hext (by decide) hg2 hf2 fun _ m3 hg3 hf3 => hk d s c 0#32 m3 hg3 hv1 hf3
  have hStore : ∀ d s c m1, sfTcGuardMem tc rd maxRd nd m1 → sfVecDisjGuard tc d s c →
      s.ult c = true →
      mWr64 (d + s * 8#64) o (cDec Γ₁ rt 1#64 (k1 d (s + 1#64) c 1#32)) m1 →
      mWr64 (d + s * 8#64) o (cDec Γ₂ rt 1#64 (k2 d (s + 1#64) c 1#32)) m1 :=
    fun d s c m1 hg1 hv1 hlt hs => by
      have hltNat : s.toNat < c.toNat := by simpa [BitVec.ult] using hlt
      have hs1 : (s + 1#64).toNat = s.toNat + 1 := by
        have := c.isLt; rw [BitVec.toNat_add]; simp; omega
      have hv' : sfVecDisjGuard tc d (s + 1#64) c := ⟨by omega, hv1.2.1, hv1.2.2⟩
      exact mWr64_disj_g (hv1.2.2 s hlt) hg1 hs fun _ hg2 hd2 =>
        cCall_ext_g hext (by decide) hg2 hd2 fun _ m3 hg3 hd3 =>
          hk d (s + 1#64) c 1#32 m3 hg3 hv' hd3
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc] at h ⊢
    have hcapMax : cap.toNat < 2 ^ 64 - 1 := by
      have hne := hvec.2.1; have hlt := cap.isLt
      have : cap.toNat ≠ 2 ^ 64 - 1 := fun heq => hne (BitVec.eq_of_toNat_eq heq)
      omega
    have hwant : (sz + 1#64).toNat = cap.toNat + 1 := by
      rw [hsc, BitVec.toNat_add]; simp; omega
    have hult : cap.ult (sz + 1#64) = true := by
      simp only [BitVec.ult, decide_eq_true_eq]; omega
    rw [ite_eq_right (by simp [hult])] at h ⊢
    obtain ⟨P, hP, hcont⟩ := h
    refine ⟨fun r m1 => sfTcGuardMem tc rd maxRd nd m1 ∧
      (r.1 ≠ 0#64 → (sz + 1#64).toNat ≤ r.1.toNat ∧ r.1 ≠ 0xFFFFFFFFFFFFFFFF#64) ∧ P r m1,
      hext.2.2.2.1 cap (sz + 1#64) m P hg hP, fun ⟨ncap, ⟨⟩⟩ m1 ⟨hg1, hnc, hp1⟩ => ?_⟩
    have h1 := hcont (ncap, ()) m1 hp1; dsimp only at h1 ⊢
    by_cases hnc0 : ncap = 0#64
    · rw [ite_eq_left hnc0] at h1 ⊢; exact hFail data sz cap m1 hg1 hvec h1
    · rw [ite_eq_right hnc0] at h1 ⊢
      obtain ⟨P2, hP2, hcont2⟩ := h1
      refine ⟨fun r m2 => sfTcGuardMem tc rd maxRd nd m2 ∧
        (r.1 ≠ 0#64 → ∀ i : BitVec 64, i.ult ncap = true → sfDisjGuard64 tc (r.1 + i * 8#64)) ∧
        P2 r m2, hext.2.2.2.2.1 rt data ncap m1 P2 hg1 hP2,
        fun ⟨raw, ⟨⟩⟩ m2 ⟨hg2, hraw, hp2⟩ => ?_⟩
      have h2 := hcont2 (raw, ()) m2 hp2; dsimp only at h2 ⊢
      by_cases hr0 : raw = 0#64
      · rw [ite_eq_left hr0] at h2 ⊢; exact hFail data sz cap m2 hg2 hvec h2
      · rw [ite_eq_right hr0] at h2 ⊢
        obtain ⟨hle, hneMax⟩ := hnc hnc0
        dsimp only at hle hneMax
        have hszEq : sz.toNat = cap.toNat := congrArg BitVec.toNat hsc
        have hszLt : sz.toNat < ncap.toNat := by omega
        exact hStore raw sz ncap m2 hg2 ⟨by omega, hneMax, hraw hr0⟩
          (by simp [BitVec.ult, hszLt]) h2
  · rw [ite_eq_right hsc] at h ⊢
    have hszLt : sz.toNat < cap.toNat := by
      have hle := hvec.1
      have hne : sz.toNat ≠ cap.toNat := fun heq => hsc (BitVec.eq_of_toNat_eq heq)
      omega
    exact hStore data sz cap m hg hvec (by simp [BitVec.ult, hszLt]) h

theorem cWrapExpE_g {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat} {mdOf : BitVec 64 → Nat}
    {Γ₁ Γ₂ : Env} {fn : Sym} {as : List Ty} {mkArgs : BitVec 64 → Tup Val as}
    {m : Mem 64} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hcal : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ fn as tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : cWrapExpE Γ₁ fn as tc mkArgs m Q1 X1)
    (harg : ∀ rt, sfTcArgOk tc fn as (mkArgs rt) := by intro _; first | rfl | trivial)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    cWrapExpE Γ₂ fn as tc mkArgs m Q2 X2 :=
  mTcRt_g hg h fun rt _ hg1 h1 =>
    cCall_g hcal hg1 h1 (fun ⟨ok, v, err, ⟨⟩⟩ m2 hg2 h2 => by
      dsimp only at h2 ⊢; cases ok
      · simp only [↓reduceIte] at h2 ⊢
        exact mTcEnsureErr_g hext hg2 h2 fun m' hg' h' => hQ _ m' hg' h'
      · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
        exact cCall_ext_g hext (by decide) hg2 h2 fun _ m' hg' h' => hQ _ m' hg' h') (harg rt)

theorem cWrapExpOE_g {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat} {mdOf : BitVec 64 → Nat}
    {Γ₁ Γ₂ : Env} {fn : Sym} {as : List Ty} {mkArgs : BitVec 64 → Tup Val as}
    {m : Mem 64} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hcal : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ fn as tExpOE)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : cWrapExpOE Γ₁ fn as tc mkArgs m Q1 X1)
    (harg : ∀ rt, sfTcArgOk tc fn as (mkArgs rt) := by intro _; first | rfl | trivial)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    cWrapExpOE Γ₂ fn as tc mkArgs m Q2 X2 :=
  mTcRt_g hg h fun rt _ hg1 h1 =>
    cCall_g hcal hg1 h1 (fun ⟨ok, hv, v, err, ⟨⟩⟩ m2 hg2 h2 => by
      dsimp only at h2 ⊢; cases ok
      · simp only [↓reduceIte] at h2 ⊢
        exact mTcEnsureErr_g hext hg2 h2 fun m' hg' h' => hQ _ m' hg' h'
      · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢; cases hv
        · simp only [↓reduceIte] at h2 ⊢; exact hQ _ m2 hg2 h2
        · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
          exact cCall_ext_g hext (by decide) hg2 h2 fun _ m' hg' h' => hQ _ m' hg' h') (harg rt)

theorem cWrapExpB_g {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat} {mdOf : BitVec 64 → Nat}
    {Γ₁ Γ₂ : Env} {fn : Sym} {as : List Ty} {mkArgs : BitVec 64 → Tup Val as}
    {m : Mem 64} {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hcal : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ fn as tExpB)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : cWrapExpB Γ₁ fn as tc mkArgs m Q1 X1)
    (harg : ∀ rt, sfTcArgOk tc fn as (mkArgs rt) := by intro _; first | rfl | trivial)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    cWrapExpB Γ₂ fn as tc mkArgs m Q2 X2 :=
  mTcRt_g hg h fun rt _ hg1 h1 =>
    cCall_g hcal hg1 h1 (fun ⟨ok, v, err, ⟨⟩⟩ m2 hg2 h2 => by
      dsimp only at h2 ⊢; cases ok
      · simp only [↓reduceIte] at h2 ⊢
        exact mTcEnsureErr_g hext hg2 h2 fun m' hg' h' => hQ _ m' hg' h'
      · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢; exact hQ _ m2 hg2 h2) (harg rt)

theorem cWrapExpU_g {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat} {mdOf : BitVec 64 → Nat}
    {Γ₁ Γ₂ : Env} {fn : Sym} {as : List Ty} {mkArgs : BitVec 64 → Tup Val as}
    {m : Mem 64} {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hcal : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ fn as tExpU)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : cWrapExpU Γ₁ fn as tc mkArgs m Q1 X1)
    (harg : ∀ rt, sfTcArgOk tc fn as (mkArgs rt) := by intro _; first | rfl | trivial)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    cWrapExpU Γ₂ fn as tc mkArgs m Q2 X2 :=
  mTcRt_g hg h fun rt _ hg1 h1 =>
    cCall_g hcal hg1 h1 (fun ⟨ok, v, err, ⟨⟩⟩ m2 hg2 h2 => by
      dsimp only at h2 ⊢; cases ok
      · simp only [↓reduceIte] at h2 ⊢
        exact mTcEnsureErr_g hext hg2 h2 fun m' hg' h' => hQ _ m' hg' h'
      · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢; exact hQ _ m2 hg2 h2) (harg rt)

/-- Lift `scopedRecDepthEnter`: on entry, `rd' = rd` and `maxRd' = maxRd` by `cell64` determinism;
the success branch receives `rd.ult maxRd = true` (`rd.toNat < maxRd.toNat`) and
`sfTcGuardMem tc (rd + 1#64) maxRd nd m1`. -/
theorem scopedRecDepthEnter_g {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onF1 onF2 onO1 onO2 : Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : scopedRecDepthEnter Γ₁ tc onF1 onO1 m)
    (hFail : ∀ m', sfTcGuardMem tc rd maxRd nd m' → onF1 m' → onF2 m')
    (hOk : rd.toNat < maxRd.toNat → ∀ m1, sfTcGuardMem tc (rd + 1#64) maxRd nd m1 →
      onO1 m1 → onO2 m1) :
    scopedRecDepthEnter Γ₂ tc onF2 onO2 m :=
  mRd32_g hg h fun err m0 hg0 h0 => by
    by_cases he : err ≠ 0#32
    · rw [ite_eq_left he] at h0 ⊢; exact hFail m0 hg0 h0
    · rw [ite_eq_right he] at h0 ⊢
      obtain ⟨rd', maxRd', flV, R, hmr, hbr⟩ := h0
      have hrdEq : rd' = rd := sfTcGuardMem_rd_eq hg0 (by fperm hmr)
      have hmaxEq : maxRd' = maxRd := sfTcGuardMem_maxRd_eq hg0 (by fperm hmr)
      rcases hrdEq.symm with rfl; rcases hmaxEq.symm with rfl
      obtain ⟨R', hmr', hpost⟩ := sfTcGuardMem_recEnter hg0 hmr
      refine ⟨rd, maxRd, flV, R', hmr', ?_⟩
      by_cases hult : rd.ult maxRd = false
      · rw [ite_eq_left hult] at hbr ⊢
        exact cCall_ext_g hext (by decide) hg0 hbr fun _ m' hg' hf => hFail m' hg' hf
      · rw [ite_eq_right hult] at hbr ⊢
        by_cases hfl : flV = 0#64
        · rw [ite_eq_left hfl] at hbr ⊢
          exact cCall_ext_g hext (by decide) hg0 hbr fun _ m' hg' hf => hFail m' hg' hf
        · rw [ite_eq_right hfl] at hbr ⊢
          have hlt : rd.toNat < maxRd.toNat := by
            have ht : rd.ult maxRd = true := by cases h : rd.ult maxRd <;> simp_all
            simpa [BitVec.ult] using ht
          intro m1 hm1
          obtain ⟨hR1, hg1⟩ := hpost m1 hm1
          exact hOk hlt m1 hg1 (hbr m1 hR1)

/-- Lift `scopedRecDepthExit`: restores `rd + 1#64 ↦ rd` cleanly into `sfTcGuardMem tc rd maxRd nd`.
-/
theorem scopedRecDepthExit_g {tc rd maxRd : BitVec 64} {nd : BitVec 32} {k1 k2 : Mem 64 → Prop}
    {m : Mem 64} (hg : sfTcGuardMem tc (rd + 1#64) maxRd nd m)
    (h : scopedRecDepthExit tc k1 m)
    (hk : ∀ m', sfTcGuardMem tc rd maxRd nd m' → k1 m' → k2 m') :
    scopedRecDepthExit tc k2 m := by
  obtain ⟨rd', R, hmr, hupd⟩ := h
  have hrdEq : rd' = rd + 1#64 := sfTcGuardMem_rd_eq hg hmr
  rcases hrdEq.symm with rfl
  obtain ⟨R', hmr', hpost⟩ := sfTcGuardMem_recExit hg hmr
  refine ⟨rd + 1#64, R', hmr', fun m' hm' => ?_⟩
  have hsub : (rd + 1#64) - 1#64 = rd := bv_add_one_sub_one rd
  dsimp only at hm'
  rw [hsub] at hm'
  obtain ⟨hR', hg'⟩ := hpost m' hm'
  exact hk m' hg' (hupd m' (by dsimp only; rw [hsub]; exact hR'))

/-- Lift `scopedNatDepthEnter`: on entry, `nd' = nd` by `cell` determinism; the success branch
receives `0 < sfTcNatDepthRem nd`, `sfTcNatDepthRem (nd + 1#32) = sfTcNatDepthRem nd - 1`, and
`sfTcGuardMem tc rd maxRd (nd + 1#32) m1`. -/
theorem scopedNatDepthEnter_g {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onF1 onF2 onO1 onO2 : Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : scopedNatDepthEnter Γ₁ tc onF1 onO1 m)
    (hFail : ∀ m', sfTcGuardMem tc rd maxRd nd m' → onF1 m' → onF2 m')
    (hOk : 0 < sfTcNatDepthRem nd → sfTcNatDepthRem (nd + 1#32) = sfTcNatDepthRem nd - 1 →
      ∀ m1, sfTcGuardMem tc rd maxRd (nd + 1#32) m1 → onO1 m1 → onO2 m1) :
    scopedNatDepthEnter Γ₂ tc onF2 onO2 m :=
  mRd32_g hg h fun err m0 hg0 h0 => by
    by_cases he : err ≠ 0#32
    · rw [ite_eq_left he] at h0 ⊢; exact hFail m0 hg0 h0
    · rw [ite_eq_right he] at h0 ⊢
      obtain ⟨nd', R, hmn, hbr⟩ := h0
      have hndEq : nd' = nd := sfTcGuardMem_nd_eq hg0 hmn
      rcases hndEq.symm with rfl
      obtain ⟨R', hmn', hpost⟩ := sfTcGuardMem_natUpd (ndNew := nd + 1#32) hg0 hmn
      refine ⟨nd, R', hmn', ?_⟩
      by_cases hult : (nd &&& 0xFFFFF#32).ult (scopedNatDepthLim nd) = false
      · rw [ite_eq_left hult] at hbr ⊢
        exact cCall_ext_g hext (by decide) hg0 hbr fun _ m' hg' hf => hFail m' hg' hf
      · rw [ite_eq_right hult] at hbr ⊢
        have hultT : (nd &&& 0xFFFFF#32).ult (scopedNatDepthLim nd) = true := by
          cases h : (nd &&& 0xFFFFF#32).ult (scopedNatDepthLim nd) <;> simp_all
        obtain ⟨hpos, hdec⟩ := sfTcNatDepthRem_succ hultT
        intro m1 hm1
        obtain ⟨hR1, hg1⟩ := hpost m1 hm1
        exact hOk hpos hdec m1 hg1 (hbr m1 hR1)

/-- Lift `scopedNatDepthExit`: restores `nd + 1#32 ↦ nd` cleanly into `sfTcGuardMem tc rd maxRd nd`.
-/
theorem scopedNatDepthExit_g {tc rd maxRd : BitVec 64} {nd : BitVec 32} {k1 k2 : Mem 64 → Prop}
    {m : Mem 64} (hg : sfTcGuardMem tc rd maxRd (nd + 1#32) m)
    (h : scopedNatDepthExit tc k1 m)
    (hk : ∀ m', sfTcGuardMem tc rd maxRd nd m' → k1 m' → k2 m') :
    scopedNatDepthExit tc k2 m := by
  obtain ⟨nd', R, hmn, hupd⟩ := h
  have hndEq : nd' = nd + 1#32 := sfTcGuardMem_nd_eq hg hmn
  rcases hndEq.symm with rfl
  obtain ⟨R', hmn', hpost⟩ := sfTcGuardMem_natUpd (ndNew := nd) hg hmn
  refine ⟨nd + 1#32, R', hmn', fun m' hm' => ?_⟩
  have hsub : (nd + 1#32) - 1#32 = nd := bv_add_one_sub_one nd
  rw [hsub] at hm'
  obtain ⟨hR', hg'⟩ := hpost m' hm'
  exact hk m' hg' (hupd m' (by rw [hsub]; exact hR'))

/-- Exact verified DAG rank (`0..11`) of every reachable function in `lkTcFullRecMod` after cutting
the `3` `ScopedRecDepth` entries and `lean__tc_reduce_nat` (all at rank `0`). -/
@[expose] def sfTcStackRank : Sym → Nat
  | "lean__tc_infer_type_core" | "lean__tc_whnf_core_cached" | "lean__tc_is_def_eq_core"
  | "lean__tc_reduce_nat" | "lean__tc_infer_fvar" | "lean__tc_infer_lit"
  | "lean__tc_infer_constant" | "lean__tc_mk_nullary_cnstr" | "lean__tc_expand_eta_struct" => 0
  | "lean__tc_check" | "lean__tc_infer" | "lean__tc_is_def_eq" | "lean__tc_is_def_eq_offset"
  | "lean__tc_whnf_core" | "lk_tc_reduce_nat" => 1
  | "lean__tc_is_def_eq_app" | "lean__tc_is_def_eq_args" | "lean__tc_is_def_eq_binding"
  | "lean__tc_whnf" | "lean__tc_whnf_fvar" | "lk_tc_check" | "lk_tc_infer"
  | "lk_tc_is_def_eq" | "lk_tc_whnf_core" => 2
  | "lean__tc_ensure_pi_core" | "lean__tc_ensure_sort_core" | "lean__tc_quick_is_def_eq"
  | "lean__tc_reduce_bin_nat_op" | "lean__tc_reduce_bin_nat_pred" | "lean__tc_reduce_pow"
  | "lean__tc_reduce_proj_core" | "lean__tc_reduce_shiftLeft" | "lean__tc_try_eta_struct_core"
  | "lean__tc_try_unfold_proj_app" | "lk_tc_whnf" => 3
  | "lean__tc_ensure_sort" | "lean__tc_infer_proj" | "lean__tc_lazy_delta_reduction_step"
  | "lean__tc_quot_reduce_rec" | "lean__tc_reduce_proj" | "lean__tc_to_cnstr_when_K"
  | "lean__tc_to_cnstr_when_structure" | "lean__tc_try_string_lit_expansion_core"
  | "lk_tc_ensure_pi_core" | "lk_tc_ensure_sort_core" | "lk_tc_reduce_proj_core" => 4
  | "lean__tc_infer_app" | "lean__tc_infer_lambda" | "lean__tc_infer_let" | "lean__tc_infer_pi"
  | "lean__tc_is_prop" | "lean__tc_lazy_delta_proj_reduction" | "lean__tc_lazy_delta_reduction"
  | "lk_tc_ensure_sort" => 5
  | "lk_tc_is_prop" => 6
  | "lean__tc_inductive_reduce_rec" | "lean__tc_is_def_eq_proof_irrel"
  | "lean__tc_is_unit_like" => 7
  | "lean__tc_is_def_eq_unit_like" | "lean__tc_reduce_recursor"
  | "lk_tc_inductive_reduce_rec" => 8
  | "lean__tc_eta_expand_iota_reduce_recursor" | "lk_tc_reduce_recursor" => 9
  | "lean__tc_try_eta_expansion_core" => 10
  | _ => 11

/-- Discharge `sfGuardExtOk` from `lkTcFullStepPrev (sfTcStackExt tc M mdOf Γext) j` into ANY
target `Γ₂` refining `Γext` on `lkTcFullRecMod.externs` (ZERO `SpecMono` required!). -/
theorem sfGuardExtOk_of_stackExt {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M j : Nat}
    {mdOf : BitVec 64 → Nat} {Γext Γ₂ : Env} (hmd : ∀ e, mdOf e ≤ M)
    (hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m P,
      Γext ex.name ex.as ex.rs xs m P (fun _ _ _ _ => False) →
      Γ₂ ex.name ex.as ex.rs xs m P (fun _ _ _ _ => False)) :
    sfGuardExtOk tc rd maxRd nd M mdOf (lkTcFullStepPrev (sfTcStackExt tc M mdOf Γext) j) Γ₂ := by
  have hExOnly : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m P,
      lkTcFullStepPrev (sfTcStackExt tc M mdOf Γext) j ex.name ex.as ex.rs xs m P
        (fun _ _ _ _ => False) →
      sfTcStackExt tc M mdOf Γext ex.name ex.as ex.rs xs m P (fun _ _ _ _ => False) := by
    intro ex hex xs m P hprev
    rcases hprev with ⟨hsig, _⟩ | ⟨_, he⟩
    · obtain ⟨f, hf, hEq⟩ := List.mem_map.mp hsig
      have hnm : f.name = ex.name := congrArg Prod.fst hEq
      exact (lkTcFullRecExterns_no_internal ex hex (hnm ▸ List.mem_map_of_mem hf)).elim
    · exact he
  have hMemBy : ∀ ex : Extern, (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true →
      ex ∈ lkTcFullRecMod.externs := fun ex hb => by
    obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hb
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
    rcases e with ⟨nm, eas, ers⟩; rcases ex with ⟨nm', as', rs'⟩
    rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he
  refine ⟨fun ex hex xs m P _ hg hp => ⟨_, hExt ex hex xs m _
      ((hExOnly ex hex xs m P hp).2 rd maxRd nd hg), fun _ _ ⟨hg', _, hp'⟩ => ⟨hg', hp'⟩⟩,
    fun e m P hg hp => ?_, fun e idx m P hg hp => ?_,
    fun cap want m P hg hp => ?_, fun mh old ncap m P hg hp => ?_,
    fun iv m P hg hp => ?_, hmd⟩
  · have hm : Extern.mk "lk_obj_tag" t1 [i32] ∈ lkTcFullRecMod.externs := hMemBy _ (by decide)
    exact hExt _ hm _ m _ ((hExOnly _ hm _ m P hp).2 rd maxRd nd hg)
  · have hm : Extern.mk "lk_ctor_get" [i64, i32] t1 ∈ lkTcFullRecMod.externs :=
      hMemBy _ (by decide)
    exact hExt _ hm _ m _ ((hExOnly _ hm _ m P hp).2 rd maxRd nd hg)
  · have hm : Extern.mk "lk_tc_vec_next_cap" t2 t1 ∈ lkTcFullRecMod.externs :=
      hMemBy _ (by decide)
    exact hExt _ hm _ m _ ((hExOnly _ hm _ m P hp).2 rd maxRd nd hg)
  · have hm : Extern.mk "lk_tc_u64_vec_alloc" t3 t1 ∈ lkTcFullRecMod.externs :=
      hMemBy _ (by decide)
    exact hExt _ hm _ m _ ((hExOnly _ hm _ m P hp).2 rd maxRd nd hg)
  · have hm : Extern.mk "lk_induct_val_has_eta" t1 [i32] ∈ lkTcFullRecMod.externs :=
      hMemBy _ (by decide)
    exact hExt _ hm _ m _ ((hExOnly _ hm _ m P hp).2 rd maxRd nd hg)

end

#assert_std3 sfTcIsLeanFn
#assert_std3 sfTcIsLkFn
#assert_std3 sfTcArgOk
#assert_std3 sfTcStackRank
#assert_std3 sfGuardExtOk_of_stackExt
#assert_std3 kStackBudget
#assert_std3 kStackBudget_ndZero
#assert_std3 kStackBudget_pos
#assert_std3 kStackBudget_mono
#assert_std3 kStackBudget_rec_lt
#assert_std3 kStackBudget_nat_lt
#assert_std3 kStackBudget_rank_lt
#assert_std3 kStackBudget_md_lt
#assert_std3 kStackBudget_fits_8MiB_64
#assert_std3 sfTcNatDepthRem
#assert_std3 sfTcNatDepthRem_succ
#assert_std3 sfTcGuardMem
#assert_std3 sfDisjGuard64
#assert_std3 sfDisjGuard32
#assert_std3 sfDisjGuard64_tcOff
#assert_std3 sfDisjGuard32_tcOff
#assert_std3 sfDisjGuard64_tc8
#assert_std3 sfDisjGuard64_tc16
#assert_std3 sfDisjGuard64_tc40
#assert_std3 sfDisjGuard64_tc64
#assert_std3 sfDisjGuard32_tc36
#assert_std3 sfVecDisjGuard
#assert_std3 sfVecDisjGuard_empty
#assert_std3 sfTcStackExt
#assert_std3 sfTcGuardMem_rd_eq
#assert_std3 sfTcGuardMem_maxRd_eq
#assert_std3 sfTcGuardMem_nd_eq
#assert_std3 sfTcGuardMem_upd64_disj
#assert_std3 sfTcGuardMem_upd32_disj
#assert_std3 sfTcGuardMem_upd2_64_disj
#assert_std3 sfTcGuardMem_recEnter
#assert_std3 sfTcGuardMem_recExit
#assert_std3 sfTcGuardMem_natUpd
#assert_std3 sfGuardCallOk
#assert_std3 sfGuardExtOk
#assert_std3 cCall_g
#assert_std3 cCall_ext_g
#assert_std3 mRd32_g
#assert_std3 mRd64_g
#assert_std3 mTcRt_g
#assert_std3 mTcStPool_g
#assert_std3 mTcStRtPoolEnv_g
#assert_std3 mWr64_disj_g
#assert_std3 mUpd64_disj_g
#assert_std3 mTcFail_g
#assert_std3 mTcErrCode_g
#assert_std3 mTcEnsureErr_g
#assert_std3 mAdoptExpr_g
#assert_std3 mAdoptTcRes_g
#assert_std3 mAdoptTcOptRes_g
#assert_std3 collectAppArgsSpec_g
#assert_std3 cDec1N_g
#assert_std3 mScopedLctxEnter_g
#assert_std3 mScopedLctxExit_g
#assert_std3 mObjVecPushExpr_g
#assert_std3 cWrapExpE_g
#assert_std3 cWrapExpOE_g
#assert_std3 cWrapExpB_g
#assert_std3 cWrapExpU_g
#assert_std3 scopedRecDepthEnter_g
#assert_std3 scopedRecDepthExit_g
#assert_std3 scopedNatDepthEnter_g
#assert_std3 scopedNatDepthExit_g

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundBase
