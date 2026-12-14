/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.IndirectScanKernelPath
import LeanQbe.T.FastInterp.KernelMatchKit

/-!
# Extended Pure-Lean Indirect Loop Kernels (`LeanQbe.T.FastInterp.IndirectScanKernelExt`)

Standalone M1-clean (zero proof imports, zero `@[extern]`, zero `unsafe`, zero `partial`)
general loop kernels extending `IndirectScanKernel` (`subop = 6`) via `IndExtDesc`:
- **`u32ByteScatter`**: `for (i = start; i < lim; i++) dst[src[off? + i]] = imm8` (two-pass
  non-aliasing guard, linear in-place `ByteArray` writes).
- **`u32Chase` / `u32PathCompress` / `u32PathCompress2`**: union-find root chase and
  32-bit path compression (from `IndirectScanKernelPath`).
- **`u32MaxSkip` / `u32MaxGuard`**: indirect `u32` table max-with-skip and byte-guarded
  argmax loops (single-pass read-only).
-/

namespace LeanQbe.T.FastInterp
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
public section

/-! ## 1. Descriptors (`IndU32ByteScatterDesc`, `IndU32Max*Desc`, `IndExtDesc`) -/

/-- `u32` indirect byte-scatter: `for (i = start; i < lim; i++) dst[src[off? + i]] = imm8`. -/
structure IndU32ByteScatterDesc where
  sIdx : Slot
  sLim : Slot
  sSrc : Slot
  sDst : Slot
  sTmp : Slot
  sVal : Slot
  sOff? : Option Slot
  imm : UInt64
  idx32 : Bool
  headerOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Indirect `u32` table max with skip value:
`for (i = start; i < lim; i++) { l = arr[off? + i]; if (l != skip) max = max(max, tbl[l >> sh]); }`.
-/
structure IndU32MaxSkipDesc where
  sIdx : Slot
  sLim : Slot
  sArr : Slot
  sSkip : Slot
  sTbl : Slot
  sMax : Slot
  sTmp : Slot
  sCmp : Slot
  sOff? : Option Slot
  sh : UInt8
  idx32 : Bool
  headerOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Byte-guarded indirect `u32` table argmax:
`for (i = start; i < lim; i++) { l = arr[i]; if ((i8)vals[l] >= 0) best = i;
else { v = tbl[l >> sh]; if (v > max) { best = i; max = v; } } }`. -/
structure IndU32MaxGuardDesc where
  sIdx : Slot
  sLim : Slot
  sArr : Slot
  sVals : Slot
  sTbl : Slot
  sBest : Slot
  sMax : Slot
  sTmp : Slot
  sCmp : Slot
  sh : UInt8
  idx32 : Bool
  headerOff : Nat
  exitOff : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Unified descriptor for extended general `IndirectScanKernel` loops. -/
inductive IndExtDesc where
  | u32ByteScatter (d : IndU32ByteScatterDesc)
  | u32Chase (d : IndU32ChaseDesc)
  | u32PathCompress (d : IndU32PathCompressDesc)
  | u32PathCompress2 (d : IndU32PathCompress2Desc)
  | u32MaxSkip (d : IndU32MaxSkipDesc)
  | u32MaxGuard (d : IndU32MaxGuardDesc)
  deriving DecidableEq, Repr, BEq, Inhabited

@[expose, inline] def IndExtDesc.headerOff : IndExtDesc → Nat
  | .u32ByteScatter d => d.headerOff
  | .u32Chase d => d.headerOff
  | .u32PathCompress d => d.headerOff
  | .u32PathCompress2 d => d.headerOff
  | .u32MaxSkip d => d.headerOff
  | .u32MaxGuard d => d.headerOff

@[expose, inline] def IndExtDesc.exitOff : IndExtDesc → Nat
  | .u32ByteScatter d => d.exitOff
  | .u32Chase d => d.exitOff
  | .u32PathCompress d => d.exitOff
  | .u32PathCompress2 d => d.exitOff
  | .u32MaxSkip d => d.exitOff
  | .u32MaxGuard d => d.exitOff

/-! ## 2. `u32ByteScatter` Executor -/

/-- Bounds precondition guaranteeing `src[(off? + i) * 4 .. +4) ⊆ [srcLo, srcHi) ⊆ [0, mem.size)`
for all `i ∈ [idx, lim)` without 64-bit wraparound. -/
@[expose, inline] def indScatterRangeOk (hasOff idx32 : Bool) (src off idx lim sz : UInt64) :
    Bool :=
  let maxLim : UInt64 := if idx32 then 0xffffffff else 0xffffffffffffffff
  let endIdx := if hasOff then off + lim else lim
  let srcHi := src + (endIdx <<< 2)
  idx < lim && lim < maxLim &&
    (!hasOff || off ≤ (0xffffffffffffffff : UInt64) - lim) &&
    endIdx ≤ 0x3fffffffffffffff &&
    src ≤ (0xffffffffffffffff : UInt64) - (endIdx <<< 2) &&
    srcHi ≤ sz

end

private theorem ind_u64_sub_max (x : UInt64) :
    ((0xffffffffffffffff : UInt64) - x).toNat = 2 ^ 64 - 1 - x.toNat := by
  have hx := x.toNat_lt
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_sub_one_of_lt hx))]; rfl

private theorem ind_u64_add_toNat {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

private theorem ind_u64_shl2_toNat {x : UInt64} (h : x.toNat ≤ 2 ^ 62 - 1) :
    (x <<< 2).toNat = x.toNat * 4 := by
  rw [UInt64.toNat_shiftLeft]
  change (x.toNat <<< (2 % 64)) % 2 ^ 64 = x.toNat * 4
  rw [show 2 % 64 = 2 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

private theorem ind_u64_le_add1 {idx0 i lim : UInt64} (hlo : idx0 ≤ i) (hlt : i < lim) :
    idx0 ≤ i + 1 :=
  UInt64.le_iff_toNat_le.mpr (by
    have h1 : idx0.toNat ≤ i.toNat := hlo
    rw [ind_u64_add1_toNat hlt]; exact Nat.le_succ_of_le h1)

private theorem ind_u64_add1_dec_lt {i lim : UInt64} (hlt : i < lim) :
    lim.toNat - (i + 1).toNat < lim.toNat - i.toNat := by
  have h1 : i.toNat < lim.toNat := hlt
  rw [ind_u64_add1_toNat hlt]; exact Nat.sub_succ_lt_self lim.toNat i.toNat h1

private theorem ind_bool_ite_true {c t : Bool} (h : (if c then t else false) = true) :
    c = true ∧ t = true := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩

public theorem indScatterAddr4_lt {hasOff idx32 : Bool} {src off idx0 lim i : UInt64}
    {memSize : Nat} (hsz : memSize < USize.size)
    (hrng : indScatterRangeOk hasOff idx32 src off idx0 lim memSize.toUInt64 = true)
    (hlo : idx0 ≤ i) (hhi : i < lim) :
    let a4 := indU32Addr src (if hasOff then off + i else i)
    let srcLo := src + ((if hasOff then off + idx0 else idx0) <<< 2)
    let srcHi := src + ((if hasOff then off + lim else lim) <<< 2)
    a4.toUSize.toNat + 3 < memSize ∧
      srcLo.toNat ≤ a4.toUSize.toNat ∧ a4.toUSize.toNat + 4 ≤ srcHi.toNat := by
  unfold indScatterRangeOk at hrng
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hrng
  rcases hrng with ⟨⟨⟨⟨⟨h0l, _⟩, hoff⟩, hend⟩, hsrcNoWrap⟩, hhiSz⟩
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszN := ind_memSize_toUInt64_toNat hsz
  have hhiSzN : (src + ((if hasOff then off + lim else lim) <<< 2)).toNat ≤ memSize :=
    hszN ▸ hhiSz
  have hloN : idx0.toNat ≤ i.toNat := hlo
  have hhiN : i.toNat < lim.toNat := hhi
  have hidxEq : ∀ k : UInt64, k.toNat ≤ lim.toNat →
      (if hasOff then off + k else k).toNat =
        (if hasOff then off.toNat + k.toNat else k.toNat) := by
    intro k hk
    cases hasOff with
    | false => rfl
    | true =>
      have hoff' : off ≤ (0xffffffffffffffff : UInt64) - lim :=
        hoff.resolve_left (by decide)
      have hleN : off.toNat ≤ 2 ^ 64 - 1 - lim.toNat :=
        ind_u64_sub_max lim ▸ (UInt64.le_iff_toNat_le.mp hoff')
      have hlimLt := lim.toNat_lt
      exact ind_u64_add_toNat (by omega)
  have hendN : (if hasOff then off + lim else lim).toNat ≤ 2 ^ 62 - 1 := hend
  have hstLe : (if hasOff then off + idx0 else idx0).toNat ≤
      (if hasOff then off + i else i).toNat := by
    rw [hidxEq idx0 (Nat.le_of_lt (Nat.lt_of_le_of_lt hloN hhiN)), hidxEq i (Nat.le_of_lt hhiN)]
    cases hasOff; exact hloN; exact Nat.add_le_add_left hloN _
  have hiLt : (if hasOff then off + i else i).toNat <
      (if hasOff then off + lim else lim).toNat := by
    rw [hidxEq i (Nat.le_of_lt hhiN), hidxEq lim (Nat.le_refl _)]
    cases hasOff; exact hhiN; exact Nat.add_lt_add_left hhiN _
  have hsh0 := ind_u64_shl2_toNat (Nat.le_trans hstLe (Nat.le_trans (Nat.le_of_lt hiLt) hendN))
  have hshi := ind_u64_shl2_toNat (Nat.le_trans (Nat.le_of_lt hiLt) hendN)
  have hshl := ind_u64_shl2_toNat hendN
  have hnoWrap : src.toNat + ((if hasOff then off + lim else lim) <<< 2).toNat < 2 ^ 64 := by
    let e4 := (if hasOff then off + lim else lim) <<< 2
    have hleN : src.toNat ≤ 2 ^ 64 - 1 - e4.toNat :=
      ind_u64_sub_max e4 ▸ (UInt64.le_iff_toNat_le.mp hsrcNoWrap)
    have he4Lt := e4.toNat_lt
    change src.toNat + e4.toNat < 2 ^ 64; omega
  have hadd0 := ind_u64_add_toNat (a := src) (b := (if hasOff then off + idx0 else idx0) <<< 2)
    (by omega)
  have haddi : (indU32Addr src (if hasOff then off + i else i)).toNat =
      src.toNat + ((if hasOff then off + i else i) <<< 2).toNat :=
    ind_u64_add_toNat (by omega)
  have haddl := ind_u64_add_toNat (a := src) (b := (if hasOff then off + lim else lim) <<< 2)
    hnoWrap
  have haUsz : (indU32Addr src (if hasOff then off + i else i)).toUSize.toNat =
      (indU32Addr src (if hasOff then off + i else i)).toNat := by
    have hltU : (indU32Addr src (if hasOff then off + i else i)).toNat < USize.size := by omega
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltU]
  dsimp only; rw [haUsz]; omega

public section

/-- `u32ByteScatter` Pass 1: verify all destination byte addresses `dst + src[off? + i]` are
in-bounds and disjoint from `[srcLo, srcHi)`. -/
def indU32ScatterCheck (hasOff idx32 : Bool) (src dst off idx0 lim : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size)
    (hrng : indScatterRangeOk hasOff idx32 src off idx0 lim mem.size.toUInt64 = true)
    (i : UInt64) (hlo : idx0 ≤ i) : Bool :=
  if hlt : i < lim then
    let a4 := indU32Addr src (if hasOff then off + i else i)
    let ha4 := (indScatterAddr4_lt hsz hrng hlo hlt).1
    let cand := ld4 mem a4.toUSize ha4 hsz
    let a1 := dst + cand
    let srcLo := src + ((if hasOff then off + idx0 else idx0) <<< 2)
    let srcHi := src + ((if hasOff then off + lim else lim) <<< 2)
    if indAddr1Ok mem.size.toUInt64 a1 && (a1 < srcLo || srcHi ≤ a1) then
      indU32ScatterCheck hasOff idx32 src dst off idx0 lim mem hsz hrng (i + 1)
        (ind_u64_le_add1 hlo hlt)
    else false
  else true
termination_by lim.toNat - i.toNat
decreasing_by exact ind_u64_add1_dec_lt hlt

/-- Proof witness connecting Pass 1 (`indU32ScatterCheck`) to Pass 2 (`indU32ScatterExec`). -/
def indU32ScatterSafe (hasOff idx32 : Bool) (src dst off idx0 lim i : UInt64)
    (mem : ByteArray) : Prop :=
  ∃ (mem0 : ByteArray) (hsz0 : mem0.size < USize.size)
    (hrng0 : indScatterRangeOk hasOff idx32 src off idx0 lim mem0.size.toUInt64 = true)
    (hlo : idx0 ≤ i),
    mem.size = mem0.size ∧
    indU32ScatterCheck hasOff idx32 src dst off idx0 lim mem0 hsz0 hrng0 i hlo = true ∧
    ∀ k (hk : k < mem.size) (hk0 : k < mem0.size),
      (src + ((if hasOff then off + idx0 else idx0) <<< 2)).toNat ≤ k →
      k < (src + ((if hasOff then off + lim else lim) <<< 2)).toNat →
      mem[k]'hk = mem0[k]'hk0

end

public theorem indU32ScatterSafe_init {hasOff idx32 : Bool} {src dst off idx0 lim : UInt64}
    {mem : ByteArray} (hsz : mem.size < USize.size)
    (hrng : indScatterRangeOk hasOff idx32 src off idx0 lim mem.size.toUInt64 = true)
    (hchk : indU32ScatterCheck hasOff idx32 src dst off idx0 lim mem hsz hrng idx0
      (UInt64.le_refl _) = true) :
    indU32ScatterSafe hasOff idx32 src dst off idx0 lim idx0 mem :=
  ⟨mem, hsz, hrng, UInt64.le_refl _, rfl, hchk, fun _ _ _ _ _ => rfl⟩

private theorem indU32ScatterLd4Eq {hasOff idx32 : Bool} {src off idx0 lim i : UInt64}
    {mem mem0 : ByteArray} (hsz : mem.size < USize.size) (hsz0 : mem0.size < USize.size)
    (hrng0 : indScatterRangeOk hasOff idx32 src off idx0 lim mem0.size.toUInt64 = true)
    (hszEq : mem.size = mem0.size) (hlo : idx0 ≤ i) (hlt : i < lim)
    (ha4 : (indU32Addr src (if hasOff then off + i else i)).toUSize.toNat + 3 < mem.size)
    (hagree : ∀ k (hk : k < mem.size) (hk0 : k < mem0.size),
      (src + ((if hasOff then off + idx0 else idx0) <<< 2)).toNat ≤ k →
      k < (src + ((if hasOff then off + lim else lim) <<< 2)).toNat →
      mem[k]'hk = mem0[k]'hk0) :
    ld4 mem (indU32Addr src (if hasOff then off + i else i)).toUSize ha4 hsz =
    ld4 mem0 (indU32Addr src (if hasOff then off + i else i)).toUSize (hszEq ▸ ha4) hsz0 := by
  have ⟨_, hloB, hhiB⟩ := indScatterAddr4_lt hsz0 hrng0 hlo hlt
  let a := (indU32Addr src (if hasOff then off + i else i)).toUSize.toNat
  have hbyte (j : Nat) (hj : j ≤ 3) :
      mem[a + j]'(Nat.lt_of_le_of_lt (Nat.add_le_add_left hj a) ha4) =
      mem0[a + j]'(hszEq ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left hj a) ha4) :=
    hagree (a + j) _ _ (Nat.le_trans hloB (Nat.le_add_right a j))
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hj) a) hhiB)
  unfold ld4
  rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes]
  have h0 := hbyte 0 (by decide); simp only [Nat.add_zero] at h0
  rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide)]

public theorem indU32ScatterSafe_ok {hasOff idx32 : Bool} {src dst off idx0 lim i : UInt64}
    {mem : ByteArray} (hsz : mem.size < USize.size) (hlt : i < lim)
    (ha4 : (indU32Addr src (if hasOff then off + i else i)).toUSize.toNat + 3 < mem.size)
    (hsafe : indU32ScatterSafe hasOff idx32 src dst off idx0 lim i mem) :
    indAddr1Ok mem.size.toUInt64
      (dst + ld4 mem (indU32Addr src (if hasOff then off + i else i)).toUSize ha4 hsz) = true := by
  rcases hsafe with ⟨mem0, hsz0, hrng0, hlo, hszEq, hchk, hagree⟩
  have hld := indU32ScatterLd4Eq hsz hsz0 hrng0 hszEq hlo hlt ha4 hagree
  unfold indU32ScatterCheck at hchk; rw [dite_eq_left hlt] at hchk
  obtain ⟨hc, _⟩ := ind_bool_ite_true hchk
  rw [hszEq, hld]; exact km_and_eq_true_left hc

public theorem indU32ScatterSafe_step {hasOff idx32 : Bool} {src dst off idx0 lim i imm : UInt64}
    {mem : ByteArray} (hsz : mem.size < USize.size) (hlt : i < lim)
    (ha4 : (indU32Addr src (if hasOff then off + i else i)).toUSize.toNat + 3 < mem.size)
    (hsafe : indU32ScatterSafe hasOff idx32 src dst off idx0 lim i mem)
    (h1 : indAddr1Ok mem.size.toUInt64
      (dst + ld4 mem (indU32Addr src (if hasOff then off + i else i)).toUSize ha4 hsz) = true) :
    let a1 := dst + ld4 mem (indU32Addr src (if hasOff then off + i else i)).toUSize ha4 hsz
    indU32ScatterSafe hasOff idx32 src dst off idx0 lim (i + 1)
      (st1 mem a1.toUSize imm (indAddr1Ok_lt hsz h1)) := by
  rcases hsafe with ⟨mem0, hsz0, hrng0, hlo, hszEq, hchk, hagree⟩
  have hld := indU32ScatterLd4Eq hsz hsz0 hrng0 hszEq hlo hlt ha4 hagree
  unfold indU32ScatterCheck at hchk; rw [dite_eq_left hlt] at hchk
  obtain ⟨hc, hchk'⟩ := ind_bool_ite_true hchk
  let a1 := dst + ld4 mem (indU32Addr src (if hasOff then off + i else i)).toUSize ha4 hsz
  let mem1 := st1 mem a1.toUSize imm (indAddr1Ok_lt hsz h1)
  have hsz1 : mem1.size = mem.size := Array.size_uset (indAddr1Ok_lt hsz h1)
  have ha1Lt : a1.toUSize.toNat < mem.size := indAddr1Ok_lt hsz h1
  have ha1Usz : a1.toUSize.toNat = a1.toNat := by
    have hlt1 : a1.toNat < mem.size :=
      ind_memSize_toUInt64_toNat hsz ▸ (of_decide_eq_true (show decide (a1 < _) = true from h1))
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (Nat.lt_trans hlt1 hsz)]
  have hdisj : a1.toNat < (src + ((if hasOff then off + idx0 else idx0) <<< 2)).toNat ∨
      (src + ((if hasOff then off + lim else lim) <<< 2)).toNat ≤ a1.toNat := by
    have hdj := km_and_eq_true_right hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hdj
    dsimp only [a1]; rw [hld]; exact hdj
  refine ⟨mem0, hsz0, hrng0, ind_u64_le_add1 hlo hlt, hsz1.trans hszEq, hchk',
    fun k hk hk0 hklo hkhi => ?_⟩
  have hkm : k < mem.size := hsz1 ▸ hk
  have hne : a1.toUSize.toNat ≠ k := fun heq => by
    rw [ha1Usz] at heq; subst heq
    rcases hdisj with h | h
    · exact Nat.not_lt_of_ge hklo h
    · exact Nat.not_lt_of_ge h hkhi
  have hget : mem1[k]'hk = mem[k]'hkm := by
    dsimp only [mem1, st1]
    change (mem.data.set a1.toUSize.toNat imm.toUInt8 ha1Lt)[k]'(by
      rw [Array.size_set]; exact hkm) = mem.data[k]'hkm
    exact Array.getElem_set_ne ha1Lt hkm hne
  exact hget.trans (hagree k hkm hk0 hklo hkhi)

public section

/-- `u32ByteScatter` Pass 2: linear in-place `st1 mem (dst + src[off? + i]) imm` returning
`(mem', lastA1)`. -/
@[expose] def indU32ScatterExec (hasOff idx32 : Bool) (src dst off idx0 lim imm : UInt64)
    (i lastA1 : UInt64) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hrng : indScatterRangeOk hasOff idx32 src off idx0 lim mem.size.toUInt64 = true)
    (hlo : idx0 ≤ i) (hsafe : indU32ScatterSafe hasOff idx32 src dst off idx0 lim i mem) :
    ByteArray × UInt64 :=
  if hlt : i < lim then
    let a4 := indU32Addr src (if hasOff then off + i else i)
    have ha4 : a4.toUSize.toNat + 3 < mem.size := (indScatterAddr4_lt hsz hrng hlo hlt).1
    let cand := ld4 mem a4.toUSize ha4 hsz
    let a1 := dst + cand
    have h1 : indAddr1Ok mem.size.toUInt64 a1 = true :=
      indU32ScatterSafe_ok hsz hlt ha4 hsafe
    let mem1 := st1 mem a1.toUSize imm (indAddr1Ok_lt hsz h1)
    have hsz1 : mem1.size = mem.size := Array.size_uset (indAddr1Ok_lt hsz h1)
    have hlo1 : idx0 ≤ i + 1 := UInt64.le_iff_toNat_le.mpr (by
      rw [ind_u64_add1_toNat hlt]; exact Nat.le_succ_of_le (UInt64.le_iff_toNat_le.mp hlo))
    indU32ScatterExec hasOff idx32 src dst off idx0 lim imm (i + 1) a1 mem1
      (hsz1 ▸ hsz) (hsz1 ▸ hrng) hlo1
      (indU32ScatterSafe_step hsz hlt ha4 hsafe h1)
  else (mem, lastA1)
termination_by lim.toNat - i.toNat
decreasing_by exact ind_u64_add1_dec_lt hlt

/-- Execute `IndU32ByteScatterDesc` on flat frame `hi` and memory `mem`. -/
@[expose, inline] def execIndU32ByteScatterHi (d : @& IndU32ByteScatterDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsIdx : d.sIdx.toNat * 8 + 7 < sz then
      if hsLim : d.sLim.toNat * 8 + 7 < sz then
        if hsSrc : d.sSrc.toNat * 8 + 7 < sz then
          if hsDst : d.sDst.toNat * 8 + 7 < sz then
            if hsTmp : d.sTmp.toNat * 8 + 7 < sz then
              if hsVal : d.sVal.toNat * 8 + 7 < sz then
                let off? : Option UInt64 := match d.sOff? with
                  | none => some 0
                  | some sOff =>
                    if hsO : sOff.toNat * 8 + 7 < sz then some (Frame.get hi sOff hsO hhi)
                    else none
                match off? with
                | none => .fallback hi mem
                | some off =>
                  let idx := Frame.get hi d.sIdx hsIdx hhi
                  let lim := Frame.get hi d.sLim hsLim hhi
                  let src := Frame.get hi d.sSrc hsSrc hhi
                  let dst := Frame.get hi d.sDst hsDst hhi
                  let hasOff := d.sOff?.isSome
                  if hrng : indScatterRangeOk hasOff d.idx32 src off idx lim mem.size.toUInt64 then
                    if hchk : indU32ScatterCheck hasOff d.idx32 src dst off idx lim mem hsz hrng
                        idx (UInt64.le_refl _) then
                      let (mem', lastA1) := indU32ScatterExec hasOff d.idx32 src dst off idx lim
                        d.imm idx 0 mem hsz hrng (UInt64.le_refl _)
                        (indU32ScatterSafe_init hsz hrng hchk)
                      let r1 := indSetSz sz hhi hi rfl d.sIdx lim hsIdx
                      let r2 := indSetSz sz hhi r1.1 r1.2 d.sTmp lastA1 hsTmp
                      let r3 := indSetSz sz hhi r2.1 r2.2 d.sVal d.imm hsVal
                      .ok d.exitOff r3.1 mem'
                    else .fallback hi mem
                  else .fallback hi mem
              else .fallback hi mem else .fallback hi mem else .fallback hi mem
            else .fallback hi mem else .fallback hi mem else .fallback hi mem
  else .fallback hi mem

/-! ## 3. `u32MaxSkip` & `u32MaxGuard` Executors -/

/-- Single-pass zero-allocation `u32MaxSkip` loop returning final `maxV < 0xffffffffffffffff`,
or `0xffffffffffffffff` on OOB. -/
@[expose] def indU32MaxSkipLoop (hasOff : Bool) (sh : UInt8) (arr off tbl skip lim sz : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (i maxV : UInt64) : UInt64 :=
  let idxEff := if hasOff then off + i else i
  let a4 := indU32Addr arr idxEff
  if h4 : indAddr4Ok sz a4 then
    let l := ld4 mem a4.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
    if l == skip then
      if hnw : i < lim then
        let i1 := i + 1
        if i1 < lim then
          indU32MaxSkipLoop hasOff sh arr off tbl skip lim sz mem hsz hszEq i1 maxV
        else maxV
      else 0xffffffffffffffff
    else
      let v := l >>> sh.toUInt64
      let aT := indU32Addr tbl v
      if hT : indAddr4Ok sz aT then
        let lvl := ld4 mem aT.toUSize (indAddr4Ok_lt hsz (hszEq ▸ hT)) hsz
        let max1 := if maxV < lvl then lvl else maxV
        if hnw : i < lim then
          let i1 := i + 1
          if i1 < lim then
            indU32MaxSkipLoop hasOff sh arr off tbl skip lim sz mem hsz hszEq i1 max1
          else max1
        else 0xffffffffffffffff
      else 0xffffffffffffffff
  else 0xffffffffffffffff
termination_by lim.toNat - i.toNat
decreasing_by all_goals exact ind_u64_add1_dec_lt hnw

/-- Execute `IndU32MaxSkipDesc` on flat frame `hi` and memory `mem`. -/
@[expose, inline] def execIndU32MaxSkipHi (d : @& IndU32MaxSkipDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsIdx : d.sIdx.toNat * 8 + 7 < sz then
      if hsLim : d.sLim.toNat * 8 + 7 < sz then
        if hsArr : d.sArr.toNat * 8 + 7 < sz then
          if hsSkip : d.sSkip.toNat * 8 + 7 < sz then
            if hsTbl : d.sTbl.toNat * 8 + 7 < sz then
              if hsMax : d.sMax.toNat * 8 + 7 < sz then
                let off? : Option UInt64 := match d.sOff? with
                  | none => some 0
                  | some sOff =>
                    if hsO : sOff.toNat * 8 + 7 < sz then some (Frame.get hi sOff hsO hhi)
                    else none
                match off? with
                | none => .fallback hi mem
                | some off =>
                  let idx := Frame.get hi d.sIdx hsIdx hhi
                  let lim := Frame.get hi d.sLim hsLim hhi
                  let arr := Frame.get hi d.sArr hsArr hhi
                  let skip := Frame.get hi d.sSkip hsSkip hhi
                  let tbl := Frame.get hi d.sTbl hsTbl hhi
                  let max0 := Frame.get hi d.sMax hsMax hhi
                  let maxLim : UInt64 := if d.idx32 then 0xffffffff else 0xffffffffffffffff
                  if idx < lim && lim < maxLim && max0 < 0xffffffffffffffff then
                    let maxF := indU32MaxSkipLoop d.sOff?.isSome d.sh arr off tbl skip lim
                      mem.size.toUInt64 mem hsz rfl idx max0
                    if maxF != 0xffffffffffffffff then
                      let r1 := indSetSz sz hhi hi rfl d.sIdx lim hsIdx
                      let r2 := indSetSz sz hhi r1.1 r1.2 d.sMax maxF hsMax
                      .ok d.exitOff r2.1 mem
                    else .fallback hi mem
                  else .fallback hi mem
              else .fallback hi mem else .fallback hi mem else .fallback hi mem
            else .fallback hi mem else .fallback hi mem else .fallback hi mem
  else .fallback hi mem

/-- Single-pass read-only `u32MaxGuard` loop returning `some (bestFinal, maxFinal)` or `none`. -/
@[expose] def indU32MaxGuardLoop (sh : UInt8) (arr vals tbl lim sz : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (i best maxV : UInt64) : Option (UInt64 × UInt64) :=
  let a4 := indU32Addr arr i
  if h4 : indAddr4Ok sz a4 then
    let l := ld4 mem a4.toUSize (indAddr4Ok_lt hsz (hszEq ▸ h4)) hsz
    let a1 := vals + l
    if h1 : indAddr1Ok sz a1 then
      let b := ld1 mem a1.toUSize (indAddr1Ok_lt hsz (hszEq ▸ h1))
      if (b &&& 0x80) != 0 then
        let v := l >>> sh.toUInt64
        let aT := indU32Addr tbl v
        if hT : indAddr4Ok sz aT then
          let lvl := ld4 mem aT.toUSize (indAddr4Ok_lt hsz (hszEq ▸ hT)) hsz
          let gt := maxV < lvl
          let best1 := if gt then i else best
          let max1 := if gt then lvl else maxV
          if hnw : i < lim then
            let i1 := i + 1
            if i1 < lim then
              indU32MaxGuardLoop sh arr vals tbl lim sz mem hsz hszEq i1 best1 max1
            else some (best1, max1)
          else none
        else none
      else
        if hnw : i < lim then
          let i1 := i + 1
          if i1 < lim then
            indU32MaxGuardLoop sh arr vals tbl lim sz mem hsz hszEq i1 i maxV
          else some (i, maxV)
        else none
    else none
  else none
termination_by lim.toNat - i.toNat
decreasing_by all_goals exact ind_u64_add1_dec_lt hnw

/-- Execute `IndU32MaxGuardDesc` on flat frame `hi` and memory `mem`. -/
@[expose, inline] def execIndU32MaxGuardHi (d : @& IndU32MaxGuardDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  if hsz : mem.size < USize.size then
    let sz := hi.size
    if hsIdx : d.sIdx.toNat * 8 + 7 < sz then
      if hsLim : d.sLim.toNat * 8 + 7 < sz then
        if hsArr : d.sArr.toNat * 8 + 7 < sz then
          if hsVals : d.sVals.toNat * 8 + 7 < sz then
            if hsTbl : d.sTbl.toNat * 8 + 7 < sz then
              if hsBest : d.sBest.toNat * 8 + 7 < sz then
                if hsMax : d.sMax.toNat * 8 + 7 < sz then
                  let idx := Frame.get hi d.sIdx hsIdx hhi
                  let lim := Frame.get hi d.sLim hsLim hhi
                  let arr := Frame.get hi d.sArr hsArr hhi
                  let vals := Frame.get hi d.sVals hsVals hhi
                  let tbl := Frame.get hi d.sTbl hsTbl hhi
                  let best0 := Frame.get hi d.sBest hsBest hhi
                  let max0 := Frame.get hi d.sMax hsMax hhi
                  let maxLim : UInt64 := if d.idx32 then 0xffffffff else 0xffffffffffffffff
                  if idx < lim && lim < maxLim then
                    match indU32MaxGuardLoop d.sh arr vals tbl lim mem.size.toUInt64 mem hsz rfl
                        idx best0 max0 with
                    | some (bestF, maxF) =>
                      let r1 := indSetSz sz hhi hi rfl d.sIdx lim hsIdx
                      let r2 := indSetSz sz hhi r1.1 r1.2 d.sBest bestF hsBest
                      let r3 := indSetSz sz hhi r2.1 r2.2 d.sMax maxF hsMax
                      .ok d.exitOff r3.1 mem
                    | none => .fallback hi mem
                  else .fallback hi mem
                else .fallback hi mem else .fallback hi mem else .fallback hi mem
              else .fallback hi mem else .fallback hi mem else .fallback hi mem
            else .fallback hi mem
  else .fallback hi mem

/-- Unified flat-frame executor for `IndExtDesc`. -/
@[expose, inline] def execIndExtHi (e : @& IndExtDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  match e with
  | .u32ByteScatter d => execIndU32ByteScatterHi d hi mem hhi
  | .u32Chase d => execIndU32ChaseHi d hi mem hhi
  | .u32PathCompress d => execIndU32PathCompressHi d hi mem hhi
  | .u32PathCompress2 d => execIndU32PathCompress2Hi d hi mem hhi
  | .u32MaxSkip d => execIndU32MaxSkipHi d hi mem hhi
  | .u32MaxGuard d => execIndU32MaxGuardHi d hi mem hhi

end

private theorem extIte_fb {p : Prop} [Decidable p] {α : Type}
    {hi mem hi' mem' : ByteArray} {t : KernelLinOut α}
    (h : (if p then t else KernelLinOut.fallback hi mem) = .fallback hi' mem')
    (ht : p → t = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact ht hp h
  · rw [ite_eq_right hp] at h; cases h; exact ⟨rfl, rfl⟩

private theorem ext_fb2 {p1 p2 : Prop} [Decidable p1] [Decidable p2] {α : Type}
    {hi mem hi' mem' : ByteArray} {t : p1 → p2 → KernelLinOut α}
    (h : (if h1 : p1 then if h2 : p2 then t h1 h2 else KernelLinOut.fallback hi mem
          else .fallback hi mem) = .fallback hi' mem')
    (ht : ∀ h1 h2, t h1 h2 = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem :=
  execInd_fallback_ite h fun h1 h => execInd_fallback_ite h fun h2 h => ht h1 h2 h

private theorem ext_fb4 {p1 p2 p3 p4 : Prop} [Decidable p1] [Decidable p2]
    [Decidable p3] [Decidable p4] {α : Type} {hi mem hi' mem' : ByteArray}
    {t : p1 → p2 → p3 → p4 → KernelLinOut α}
    (h : (if h1 : p1 then if h2 : p2 then if h3 : p3 then if h4 : p4 then t h1 h2 h3 h4
          else KernelLinOut.fallback hi mem else .fallback hi mem else .fallback hi mem
          else .fallback hi mem) = .fallback hi' mem')
    (ht : ∀ h1 h2 h3 h4, t h1 h2 h3 h4 = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem :=
  ext_fb2 h fun h1 h2 h => ext_fb2 h fun h3 h4 h => ht h1 h2 h3 h4 h

private theorem ext_fb6 {p1 p2 p3 p4 p5 p6 : Prop} [Decidable p1] [Decidable p2]
    [Decidable p3] [Decidable p4] [Decidable p5] [Decidable p6] {α : Type}
    {hi mem hi' mem' : ByteArray} {t : p1 → p2 → p3 → p4 → p5 → p6 → KernelLinOut α}
    (h : (if h1 : p1 then if h2 : p2 then if h3 : p3 then if h4 : p4 then if h5 : p5 then
          if h6 : p6 then t h1 h2 h3 h4 h5 h6 else KernelLinOut.fallback hi mem
          else .fallback hi mem else .fallback hi mem else .fallback hi mem
          else .fallback hi mem else .fallback hi mem) = .fallback hi' mem')
    (ht : ∀ h1 h2 h3 h4 h5 h6, t h1 h2 h3 h4 h5 h6 = .fallback hi' mem' →
      hi' = hi ∧ mem' = mem) : hi' = hi ∧ mem' = mem :=
  ext_fb4 h fun h1 h2 h3 h4 h => ext_fb2 h fun h5 h6 h => ht h1 h2 h3 h4 h5 h6 h

private theorem extDite_ok_elim {p : Prop} [Decidable p] {α : Type} {ex : α} {R : Prop}
    {hi mem hi' mem' : ByteArray} {t : p → KernelLinOut α}
    (h : (if hp : p then t hp else KernelLinOut.fallback hi mem) = .ok ex hi' mem')
    (k : ∀ hp : p, t hp = .ok ex hi' mem' → R) : R := by
  by_cases hp : p
  · rw [dite_eq_left hp] at h; exact k hp h
  · rw [dite_eq_right hp] at h; cases h

private theorem ext_ok2 {p1 p2 : Prop} [Decidable p1] [Decidable p2] {α : Type} {ex : α}
    {R : Prop} {hi mem hi' mem' : ByteArray} {t : p1 → p2 → KernelLinOut α}
    (h : (if h1 : p1 then if h2 : p2 then t h1 h2 else KernelLinOut.fallback hi mem
          else .fallback hi mem) = .ok ex hi' mem')
    (k : ∀ h1 h2, t h1 h2 = .ok ex hi' mem' → R) : R :=
  extDite_ok_elim h fun h1 h => extDite_ok_elim h fun h2 h => k h1 h2 h

private theorem ext_ok4 {p1 p2 p3 p4 : Prop} [Decidable p1] [Decidable p2]
    [Decidable p3] [Decidable p4] {α : Type} {ex : α} {R : Prop}
    {hi mem hi' mem' : ByteArray} {t : p1 → p2 → p3 → p4 → KernelLinOut α}
    (h : (if h1 : p1 then if h2 : p2 then if h3 : p3 then if h4 : p4 then t h1 h2 h3 h4
          else KernelLinOut.fallback hi mem else .fallback hi mem else .fallback hi mem
          else .fallback hi mem) = .ok ex hi' mem')
    (k : ∀ h1 h2 h3 h4, t h1 h2 h3 h4 = .ok ex hi' mem' → R) : R :=
  ext_ok2 h fun h1 h2 h => ext_ok2 h fun h3 h4 h => k h1 h2 h3 h4 h

private theorem ext_ok6 {p1 p2 p3 p4 p5 p6 : Prop} [Decidable p1] [Decidable p2]
    [Decidable p3] [Decidable p4] [Decidable p5] [Decidable p6] {α : Type} {ex : α}
    {R : Prop} {hi mem hi' mem' : ByteArray} {t : p1 → p2 → p3 → p4 → p5 → p6 → KernelLinOut α}
    (h : (if h1 : p1 then if h2 : p2 then if h3 : p3 then if h4 : p4 then if h5 : p5 then
          if h6 : p6 then t h1 h2 h3 h4 h5 h6 else KernelLinOut.fallback hi mem
          else .fallback hi mem else .fallback hi mem else .fallback hi mem
          else .fallback hi mem else .fallback hi mem) = .ok ex hi' mem')
    (k : ∀ h1 h2 h3 h4 h5 h6, t h1 h2 h3 h4 h5 h6 = .ok ex hi' mem' → R) : R :=
  ext_ok4 h fun h1 h2 h3 h4 h => ext_ok2 h fun h5 h6 h => k h1 h2 h3 h4 h5 h6 h

private theorem extIte_ok_elim {p : Prop} [Decidable p] {α : Type} {ex : α} {R : Prop}
    {hi mem hi' mem' : ByteArray} {t : KernelLinOut α}
    (h : (if p then t else KernelLinOut.fallback hi mem) = .ok ex hi' mem')
    (k : p → t = .ok ex hi' mem' → R) : R := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact k hp h
  · rw [ite_eq_right hp] at h; cases h

private theorem ok_exit_eq {α : Type} {a b : α} {h1 h2 m1 m2 : ByteArray}
    (h : KernelLinOut.ok a h1 m1 = .ok b h2 m2) : b = a :=
  (KernelLinOut.ok.inj h).1.symm

private theorem ite_both_ok_exit {p : Prop} [Decidable p] {ex ex0 : Nat}
    {hi1 m1 hi' mem' : ByteArray} {e : KernelLinOut Nat}
    (h : (if p then KernelLinOut.ok ex0 hi1 m1 else e) = .ok ex hi' mem')
    (he : ¬ p → e = .ok ex hi' mem' → ex = ex0) : ex = ex0 := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact ok_exit_eq h
  · rw [ite_eq_right hp] at h; exact he hp h

private theorem ite_left_ok_fb {p : Prop} [Decidable p] {α : Type} {ex0 : α}
    {hi1 m1 hi' mem' : ByteArray} {e : KernelLinOut α} {hi mem : ByteArray}
    (h : (if p then KernelLinOut.ok ex0 hi1 m1 else e) = .fallback hi' mem')
    (he : ¬ p → e = .fallback hi' mem' → hi' = hi ∧ mem' = mem) :
    hi' = hi ∧ mem' = mem := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h; exact he hp h

public theorem execIndExtHi_fallback_eq {e : IndExtDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size}
    (h : execIndExtHi e hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  cases e with
  | u32ByteScatter d =>
    unfold execIndExtHi execIndU32ByteScatterHi at h
    refine execInd_fallback_ite h fun _ h => ext_fb6 h fun _ _ _ _ _ _ h => ?_
    revert h
    generalize (match d.sOff? with
      | none => some 0
      | some sOff =>
        if hsO : sOff.toNat * 8 + 7 < hi.size then some (Frame.get hi sOff hsO hhi) else none) = o
    cases o with
    | none => intro h; cases h; exact ⟨rfl, rfl⟩
    | some _ =>
      intro h; exact execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => by cases h
  | u32Chase d =>
    unfold execIndExtHi execIndU32ChaseHi at h
    exact ext_fb4 h fun _ _ _ _ h => extIte_fb h fun _ h => by cases h
  | u32PathCompress d =>
    unfold execIndExtHi execIndU32PathCompressHi at h
    exact execInd_fallback_ite h fun _ h => ext_fb4 h fun _ _ _ _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      ext_fb2 h fun _ _ h => ite_left_ok_fb h fun _ h =>
      execInd_fallback_ite h fun _ h => by cases h
  | u32PathCompress2 d =>
    unfold execIndExtHi execIndU32PathCompress2Hi at h
    exact execInd_fallback_ite h fun _ h => ext_fb4 h fun _ _ _ _ h =>
      execInd_fallback_ite h fun _ h => ite_left_ok_fb h fun _ h =>
      execInd_fallback_ite h fun _ h => by cases h
  | u32MaxSkip d =>
    unfold execIndExtHi execIndU32MaxSkipHi at h
    refine execInd_fallback_ite h fun _ h => ext_fb6 h fun _ _ _ _ _ _ h => ?_
    revert h
    generalize (match d.sOff? with
      | none => some 0
      | some sOff =>
        if hsO : sOff.toNat * 8 + 7 < hi.size then some (Frame.get hi sOff hsO hhi) else none) = o
    cases o with
    | none => intro h; cases h; exact ⟨rfl, rfl⟩
    | some _ => intro h; exact extIte_fb h fun _ h => extIte_fb h fun _ h => by cases h
  | u32MaxGuard d =>
    unfold execIndExtHi execIndU32MaxGuardHi at h
    refine execInd_fallback_ite h fun hsM h => ext_fb6 h fun hsI hsL hsA hsV hsT hsB h =>
      execInd_fallback_ite h fun hsMx h => extIte_fb h fun _ h => ?_
    revert h
    generalize indU32MaxGuardLoop d.sh (Frame.get hi d.sArr hsA hhi)
        (Frame.get hi d.sVals hsV hhi) (Frame.get hi d.sTbl hsT hhi)
        (Frame.get hi d.sLim hsL hhi) mem.size.toUInt64 mem hsM rfl
        (Frame.get hi d.sIdx hsI hhi) (Frame.get hi d.sBest hsB hhi)
        (Frame.get hi d.sMax hsMx hhi) = res
    cases res with
    | none => intro h; cases h; exact ⟨rfl, rfl⟩
    | some p => cases p; intro h; cases h

public theorem execIndExtHi_exit_eq {e : IndExtDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {nextOff : Nat}
    (h : execIndExtHi e hi mem hhi = .ok nextOff hi' mem') :
    nextOff = e.exitOff := by
  cases e with
  | u32ByteScatter d =>
    unfold execIndExtHi execIndU32ByteScatterHi at h
    refine extDite_ok_elim h fun _ h => ext_ok6 h fun _ _ _ _ _ _ h => ?_
    revert h
    generalize (match d.sOff? with
      | none => some 0
      | some sOff =>
        if hsO : sOff.toNat * 8 + 7 < hi.size then some (Frame.get hi sOff hsO hhi) else none) = o
    cases o with
    | none => intro h; cases h
    | some _ =>
      intro h; exact extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h => ok_exit_eq h
  | u32Chase d =>
    unfold execIndExtHi execIndU32ChaseHi at h
    exact ext_ok4 h fun _ _ _ _ h => extIte_ok_elim h fun _ h => ok_exit_eq h
  | u32PathCompress d =>
    unfold execIndExtHi execIndU32PathCompressHi at h
    exact extDite_ok_elim h fun _ h => ext_ok4 h fun _ _ _ _ h =>
      extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h =>
      ext_ok2 h fun _ _ h => ite_both_ok_exit h fun _ h =>
      extDite_ok_elim h fun _ h => ok_exit_eq h
  | u32PathCompress2 d =>
    unfold execIndExtHi execIndU32PathCompress2Hi at h
    exact extDite_ok_elim h fun _ h => ext_ok4 h fun _ _ _ _ h =>
      extDite_ok_elim h fun _ h => ite_both_ok_exit h fun _ h =>
      extDite_ok_elim h fun _ h => ok_exit_eq h
  | u32MaxSkip d =>
    unfold execIndExtHi execIndU32MaxSkipHi at h
    refine extDite_ok_elim h fun _ h => ext_ok6 h fun _ _ _ _ _ _ h => ?_
    revert h
    generalize (match d.sOff? with
      | none => some 0
      | some sOff =>
        if hsO : sOff.toNat * 8 + 7 < hi.size then some (Frame.get hi sOff hsO hhi) else none) = o
    cases o with
    | none => intro h; cases h
    | some _ => intro h; exact extIte_ok_elim h fun _ h => extIte_ok_elim h fun _ h => ok_exit_eq h
  | u32MaxGuard d =>
    unfold execIndExtHi execIndU32MaxGuardHi at h
    refine extDite_ok_elim h fun hsM h => ext_ok6 h fun hsI hsL hsA hsV hsT hsB h =>
      extDite_ok_elim h fun hsMx h => extIte_ok_elim h fun _ h => ?_
    revert h
    generalize indU32MaxGuardLoop d.sh (Frame.get hi d.sArr hsA hhi)
        (Frame.get hi d.sVals hsV hhi) (Frame.get hi d.sTbl hsT hhi)
        (Frame.get hi d.sLim hsL hhi) mem.size.toUInt64 mem hsM rfl
        (Frame.get hi d.sIdx hsI hhi) (Frame.get hi d.sBest hsB hhi)
        (Frame.get hi d.sMax hsMx hhi) = res
    cases res with
    | none => intro h; cases h
    | some p => cases p; intro h; exact ok_exit_eq h

/-! ## 4. Decidable Structural Pattern Recognizers (`checkIndExtAt`) -/

private structure ExtDec where
  tag : UInt8 := 0
  s0 : Slot := 0
  s1 : Slot := 0
  s2 : Slot := 0
  u0 : UInt64 := 0
  b0 : UInt8 := 0
  pc : UInt32 := 0

private def extDecNone : ExtDec := {}

private def extDecRel (t : Nat) (d : ExtDec) (o : Option Instr) : Prop :=
  match t with
  | 1 => o = some (.ld4x d.s0 d.s1 d.s2 0 0xffffffff)
  | 2 => o = some (.st4x d.s0 d.s1 d.s2 0)
  | 3 => o = some (.st4 d.s0 d.s1)
  | 4 => o = some (.ld1x d.s0 d.s1 d.s2 0 255)
  | 5 => o = some (.addM d.s0 d.s1 d.s2 0xffffffffffffffff)
  | 6 => o = some (.shlI d.s0 d.s1 2 0xffffffffffffffff)
  | 7 => o = some (.lshrI d.s0 d.s1 d.b0)
  | 8 => o = some (.mov d.s0 d.s1)
  | 9 => o = some (.movI d.s0 d.u0)
  | 10 => o = some (.cmp 4 d.s0 d.s1 d.s2 d.b0) ∨ o = some (.cmp 2 d.s0 d.s2 d.s1 d.b0)
  | 11 => o = some (.jeq d.s0 d.s1 d.pc)
  | 12 => o = some (.incjlt d.s0 d.s1 d.pc)
  | 13 => o = some (.addI d.s0 d.s1 1 0xffffffff)
  | 14 => o = some (.jult d.s0 d.s1 d.pc)
  | _ => True

@[inline] private def extDecIf {o : Option Instr} (c : Bool) (d : ExtDec)
    (ht : c = true → extDecRel d.tag.toNat d o) :
    { r : ExtDec // extDecRel r.tag.toNat r o } :=
  if h : c = true then ⟨d, ht h⟩ else ⟨extDecNone, True.intro⟩

private def extDecIns (ins : Instr) : { d : ExtDec // extDecRel d.tag.toNat d (some ins) } :=
  match ins with
  | .ld4x d b i disp m => extDecIf (disp == 0 && m == 0xffffffff)
      { tag := 1, s0 := d, s1 := b, s2 := i }
      fun h => by rw [beq_iff_eq.mp (km_and_eq_true_left h), km_beq_right h]; rfl
  | .st4x v b i disp => extDecIf (disp == 0) { tag := 2, s0 := v, s1 := b, s2 := i }
      fun h => by rw [beq_iff_eq.mp h]; rfl
  | .st4 v a => ⟨{ tag := 3, s0 := v, s1 := a }, rfl⟩
  | .ld1x d b i disp m => extDecIf (disp == 0 && m == 255)
      { tag := 4, s0 := d, s1 := b, s2 := i }
      fun h => by rw [beq_iff_eq.mp (km_and_eq_true_left h), km_beq_right h]; rfl
  | .addM d a b m => extDecIf (m == 0xffffffffffffffff)
      { tag := 5, s0 := d, s1 := a, s2 := b }
      fun h => by rw [beq_iff_eq.mp h]; rfl
  | .shlI d a k m => extDecIf (k == 2 && m == 0xffffffffffffffff)
      { tag := 6, s0 := d, s1 := a }
      fun h => by rw [beq_iff_eq.mp (km_and_eq_true_left h), km_beq_right h]; rfl
  | .lshrI d a sh => ⟨{ tag := 7, s0 := d, s1 := a, b0 := sh }, rfl⟩
  | .mov d a => ⟨{ tag := 8, s0 := d, s1 := a }, rfl⟩
  | .movI d imm => ⟨{ tag := 9, s0 := d, u0 := imm }, rfl⟩
  | .cmp o d a b sh =>
    if h4 : (o == 4) = true then
      ⟨{ tag := 10, s0 := d, s1 := a, s2 := b, b0 := sh }, Or.inl (by rw [beq_iff_eq.mp h4])⟩
    else extDecIf (o == 2) { tag := 10, s0 := d, s1 := b, s2 := a, b0 := sh }
      fun h2 => Or.inr (by rw [beq_iff_eq.mp h2])
  | .jeq a b t => ⟨{ tag := 11, s0 := a, s1 := b, pc := t }, rfl⟩
  | .incjlt i lim t => ⟨{ tag := 12, s0 := i, s1 := lim, pc := t }, rfl⟩
  | .addI d s imm m => extDecIf (imm == 1 && m == 0xffffffff)
      { tag := 13, s0 := d, s1 := s }
      fun h => by rw [beq_iff_eq.mp (km_and_eq_true_left h), km_beq_right h]; rfl
  | .jult a b t => ⟨{ tag := 14, s0 := a, s1 := b, pc := t }, rfl⟩
  | _ => ⟨extDecNone, True.intro⟩

private def extDec : Option Instr → ExtDec
  | none => extDecNone
  | some ins => (extDecIns ins).1

private theorem extDec_sound : ∀ o : Option Instr, extDecRel (extDec o).tag.toNat (extDec o) o
  | none => True.intro
  | some ins => (extDecIns ins).2

private theorem extDec_tag {o : Option Instr} {t : UInt8} (h : (extDec o).tag == t) :
    extDecRel t.toNat (extDec o) o :=
  congrArg UInt8.toNat (beq_iff_eq.mp h) ▸ extDec_sound o

private theorem extRel_tag {o : Option Instr} {d : ExtDec} {t : UInt8}
    (hr : extDecRel d.tag.toNat d o) (h : d.tag == t) : extDecRel t.toNat d o :=
  congrArg UInt8.toNat (beq_iff_eq.mp h) ▸ hr

@[inline] private def withDec2 {β : Type} (o0 o1 : Option Instr)
    (f : ExtDec → ExtDec → Option β) : Option β :=
  f (extDec o0) (extDec o1)
private theorem withDec2_elim {β : Type} {o0 o1 : Option Instr}
    {f : ExtDec → ExtDec → Option β} {y : β} {R : Prop} (h : withDec2 o0 o1 f = some y)
    (k : ∀ d0 d1, extDecRel d0.tag.toNat d0 o0 → extDecRel d1.tag.toNat d1 o1 →
      f d0 d1 = some y → R) : R :=
  k _ _ (extDec_sound o0) (extDec_sound o1) h

@[inline] private def withDec3 {β : Type} (o0 o1 o2 : Option Instr)
    (f : ExtDec → ExtDec → ExtDec → Option β) : Option β :=
  f (extDec o0) (extDec o1) (extDec o2)
private theorem withDec3_elim {β : Type} {o0 o1 o2 : Option Instr}
    {f : ExtDec → ExtDec → ExtDec → Option β} {y : β} {R : Prop}
    (h : withDec3 o0 o1 o2 f = some y)
    (k : ∀ d0 d1 d2, extDecRel d0.tag.toNat d0 o0 → extDecRel d1.tag.toNat d1 o1 →
      extDecRel d2.tag.toNat d2 o2 → f d0 d1 d2 = some y → R) : R :=
  k _ _ _ (extDec_sound o0) (extDec_sound o1) (extDec_sound o2) h

@[inline] private def withDec4 {β : Type} (o0 o1 o2 o3 : Option Instr)
    (f : ExtDec → ExtDec → ExtDec → ExtDec → Option β) : Option β :=
  f (extDec o0) (extDec o1) (extDec o2) (extDec o3)
private theorem withDec4_elim {β : Type} {o0 o1 o2 o3 : Option Instr}
    {f : ExtDec → ExtDec → ExtDec → ExtDec → Option β} {y : β} {R : Prop}
    (h : withDec4 o0 o1 o2 o3 f = some y)
    (k : ∀ d0 d1 d2 d3, extDecRel d0.tag.toNat d0 o0 → extDecRel d1.tag.toNat d1 o1 →
      extDecRel d2.tag.toNat d2 o2 → extDecRel d3.tag.toNat d3 o3 →
      f d0 d1 d2 d3 = some y → R) : R :=
  k _ _ _ _ (extDec_sound o0) (extDec_sound o1) (extDec_sound o2) (extDec_sound o3) h

@[inline] private def withDec5 {β : Type} (o0 o1 o2 o3 o4 : Option Instr)
    (f : ExtDec → ExtDec → ExtDec → ExtDec → ExtDec → Option β) : Option β :=
  f (extDec o0) (extDec o1) (extDec o2) (extDec o3) (extDec o4)
private theorem withDec5_elim {β : Type} {o0 o1 o2 o3 o4 : Option Instr}
    {f : ExtDec → ExtDec → ExtDec → ExtDec → ExtDec → Option β} {y : β} {R : Prop}
    (h : withDec5 o0 o1 o2 o3 o4 f = some y)
    (k : ∀ d0 d1 d2 d3 d4, extDecRel d0.tag.toNat d0 o0 → extDecRel d1.tag.toNat d1 o1 →
      extDecRel d2.tag.toNat d2 o2 → extDecRel d3.tag.toNat d3 o3 →
      extDecRel d4.tag.toNat d4 o4 → f d0 d1 d2 d3 d4 = some y → R) : R :=
  k _ _ _ _ _ (extDec_sound o0) (extDec_sound o1) (extDec_sound o2) (extDec_sound o3)
    (extDec_sound o4) h

@[inline] private def withDec6 {β : Type} (o0 o1 o2 o3 o4 o5 : Option Instr)
    (f : ExtDec → ExtDec → ExtDec → ExtDec → ExtDec → ExtDec → Option β) : Option β :=
  f (extDec o0) (extDec o1) (extDec o2) (extDec o3) (extDec o4) (extDec o5)
private theorem withDec6_elim {β : Type} {o0 o1 o2 o3 o4 o5 : Option Instr}
    {f : ExtDec → ExtDec → ExtDec → ExtDec → ExtDec → ExtDec → Option β} {y : β} {R : Prop}
    (h : withDec6 o0 o1 o2 o3 o4 o5 f = some y)
    (k : ∀ d0 d1 d2 d3 d4 d5, extDecRel d0.tag.toNat d0 o0 → extDecRel d1.tag.toNat d1 o1 →
      extDecRel d2.tag.toNat d2 o2 → extDecRel d3.tag.toNat d3 o3 →
      extDecRel d4.tag.toNat d4 o4 → extDecRel d5.tag.toNat d5 o5 →
      f d0 d1 d2 d3 d4 d5 = some y → R) : R :=
  k _ _ _ _ _ _ (extDec_sound o0) (extDec_sound o1) (extDec_sound o2) (extDec_sound o3)
    (extDec_sound o4) (extDec_sound o5) h

/-- Match either `incjlt i lim backPc` (`idx32 = false`, 1 instr) or
`addI i i 1 0xffffffff; jult i lim backPc` (`idx32 = true`, 2 instrs). -/
public def extM_tail (slice : Array Instr) (tailOff : Nat) :
    Option (Slot × Slot × UInt32 × Bool × Nat) :=
  let d0 := extDec slice[tailOff]?
  if d0.tag == 12 then some (d0.s0, d0.s1, d0.pc, false, tailOff + 1)
  else if d0.tag == 13 && d0.s0 == d0.s1 then
    let d1 := extDec slice[tailOff + 1]?
    if d1.tag == 14 && d1.s0 == d0.s0 then some (d0.s0, d1.s1, d1.pc, true, tailOff + 2)
    else none
  else none

private def extOffCheck (sTmpPre? : Option (Slot × Slot × Slot)) (sTmp sIdxOrTmp sIdx : Slot) :
    Option (Option Slot) :=
  match sTmpPre? with
  | none => if sIdxOrTmp == sIdx then some none else none
  | some (sTmp0, a0, b0) =>
    if sTmp0 == sTmp && sIdxOrTmp == sTmp then
      match indCommArg? a0 b0 sIdx with
      | some sOff => some (some sOff)
      | none => none
    else none

private def checkIndU32ByteScatterCore (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (st offStart : Nat)
    (sTmpPre? : Option (Slot × Slot × Slot)) : Option IndU32ByteScatterDesc :=
  withDec3 slice[offStart]? slice[offStart + 1]? slice[offStart + 2]? fun d0 d1 d2 =>
  if d0.tag == 1 then
    let sTmp := d0.s0; let sSrc := d0.s1; let sIdxOrTmp := d0.s2
    let sVal := d2.s0; let imm := d2.u0
    indCommArg? d1.s1 d1.s2 sTmp >>= fun sDst =>
    extM_tail slice (offStart + 4) >>= fun (sIdx, sLim, backPc, idx32, exitOff) =>
    extOffCheck sTmpPre? sTmp sIdxOrTmp sIdx >>= fun sOffFinal? =>
    let ns := fn.numSlots.toNat; let e := fn.entry.toNat
    let slots := match sOffFinal? with
      | none => [sIdx, sLim, sSrc, sDst, sTmp, sVal]
      | some sOff => [sIdx, sLim, sSrc, sDst, sTmp, sVal, sOff]
    let g1 := d1.tag == 5 && d1.s0 == sTmp && d2.tag == 9 &&
      (slice[offStart + 3]? == some (.st1 sVal sTmp))
    let g2 := exitOff < slice.size && backPc.toNat == e + st &&
      (liveIn.getD exitOff #[]).size == ns &&
      slots.all (·.toNat < ns) && indSlotsAllDistinct slots
    if g1 && g2 then
      some ⟨sIdx, sLim, sSrc, sDst, sTmp, sVal, sOffFinal?, imm, idx32, st, exitOff⟩
    else none
  else none

private def checkIndU32MaxSkipCore (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (st offStart : Nat)
    (sTmpPre? : Option (Slot × Slot × Slot)) : Option IndU32MaxSkipDesc :=
  withDec5 slice[offStart]? slice[offStart + 1]? slice[offStart + 2]? slice[offStart + 3]?
      slice[offStart + 4]? fun d0 d1 d2 d3 d4 =>
  if d0.tag == 1 then
    let sTmp := d0.s0; let sArr := d0.s1; let sIdxOrTmp := d0.s2
    let sh := d2.b0; let sTbl := d3.s1; let sCmp := d4.s0; let sMax := d4.s2
    indCommArg? d1.s0 d1.s1 sTmp >>= fun sSkip =>
    extM_tail slice (offStart + 6) >>= fun (sIdx, sLim, backPc, idx32, exitOff) =>
    extOffCheck sTmpPre? sTmp sIdxOrTmp sIdx >>= fun sOffFinal? =>
    let ns := fn.numSlots.toNat; let e := fn.entry.toNat
    let eLive := liveIn.getD exitOff #[]
    let slots := match sOffFinal? with
      | none => [sIdx, sLim, sArr, sSkip, sTbl, sMax, sTmp, sCmp]
      | some sOff => [sIdx, sLim, sArr, sSkip, sTbl, sMax, sTmp, sCmp, sOff]
    let g1 := d1.tag == 11 && d1.pc.toNat == e + (offStart + 6) &&
      d2.tag == 7 && d2.s0 == sTmp && d2.s1 == sTmp
    let g2 := d3.tag == 1 && d3.s0 == sTmp && d3.s2 == sTmp &&
      d4.tag == 10 && d4.s1 == sTmp &&
      (slice[offStart + 5]? == some (.select sMax sCmp sTmp sMax))
    let g3 := exitOff < slice.size && backPc.toNat == e + st && eLive.size == ns &&
      !(eLive.getD sTmp.toNat false) && !(eLive.getD sCmp.toNat false) &&
      slots.all (·.toNat < ns) && indSlotsAllDistinct slots
    if g1 && g2 && g3 then
      some ⟨sIdx, sLim, sArr, sSkip, sTbl, sMax, sTmp, sCmp, sOffFinal?, sh, idx32, st, exitOff⟩
    else none
  else none

public section

/-- Recognize `IndU32ByteScatterDesc` at `st` (with or without `sOff?`, `incjlt` or `addI32+jult`).
-/
def checkIndU32ByteScatterAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32ByteScatterDesc :=
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    let dp := extDec slice[st]?
    if dp.tag == 5 then
      match checkIndU32ByteScatterCore fn slice liveIn st (st + 1)
          (some (dp.s0, dp.s1, dp.s2)) with
      | some d => some d
      | none => checkIndU32ByteScatterCore fn slice liveIn st st none
    else checkIndU32ByteScatterCore fn slice liveIn st st none

/-- Recognize `IndU32ChaseDesc` at `st`. -/
def checkIndU32ChaseAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32ChaseDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 3 ≥ slice.size then none
  else
    withDec2 slice[st]? slice[st + 1]? fun d0 d1 =>
    if d0.tag == 1 then
      let sP := d0.s0; let sBase := d0.s1; let sX := d0.s2
      let exitPc := d1.pc; let backPc := UInt32.ofNat (e + st)
      if e ≤ exitPc.toNat then
        let exitOff := exitPc.toNat - e
        let jeqOk := (d1.s0 == sP && d1.s1 == sX) || (d1.s0 == sX && d1.s1 == sP)
        let slots := [sBase, sX, sP]
        let g1 := d1.tag == 11 && jeqOk && (slice[st + 2]? == some (.mov sX sP)) &&
          (slice[st + 3]? == some (.jmp backPc)) && backPc.toNat == e + st
        let g2 := exitOff < slice.size && (liveIn.getD exitOff #[]).size == ns &&
          slots.all (·.toNat < ns) && indSlotsAllDistinct slots
        if g1 && g2 then some ⟨sBase, sX, sP, st, exitOff⟩ else none
      else none
    else none

/-- Recognize `IndU32PathCompressDesc` (form 1) at `st`. -/
def checkIndU32PathCompressAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32PathCompressDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 5 ≥ slice.size then none
  else
    withDec3 slice[st]? slice[st + 1]? slice[st + 2]? fun d0 d1 d2 =>
    if d0.tag == 2 then
      let sRoot := d0.s0; let sBase := d0.s1; let sX := d0.s2
      let sNext := d1.s0; let sP := d1.s2; let exitPc := d2.pc
      let backPc := UInt32.ofNat (e + st)
      if e ≤ exitPc.toNat then
        let exitOff := exitPc.toNat - e
        let jeqOk := (d2.s0 == sNext && d2.s1 == sRoot) || (d2.s0 == sRoot && d2.s1 == sNext)
        let slots := [sBase, sRoot, sX, sP, sNext]
        let g1 := d1.tag == 1 && d1.s1 == sBase && d2.tag == 11 && jeqOk &&
          (slice[st + 3]? == some (.mov sX sP)) && (slice[st + 4]? == some (.mov sP sNext)) &&
          (slice[st + 5]? == some (.jmp backPc)) && backPc.toNat == e + st
        let g2 := exitOff < slice.size && (liveIn.getD exitOff #[]).size == ns &&
          slots.all (·.toNat < ns) && indSlotsAllDistinct slots
        if g1 && g2 then some ⟨sBase, sRoot, sX, sP, sNext, st, exitOff⟩ else none
      else none
    else none

/-- Recognize `IndU32PathCompress2Desc` (form 2) at `st`. -/
def checkIndU32PathCompress2At (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32PathCompress2Desc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 5 ≥ slice.size then none
  else
    withDec4 slice[st]? slice[st + 1]? slice[st + 3]? slice[st + 4]? fun d0 d1 d3 d4 =>
    if d0.tag == 6 then
      let sAddr := d0.s0; let sX := d0.s1; let sRoot := d4.s0
      let exitPc := d3.pc; let backPc := UInt32.ofNat (e + st)
      indCommArg? d1.s1 d1.s2 sAddr >>= fun sBase =>
      if e ≤ exitPc.toNat then
        let exitOff := exitPc.toNat - e
        let jeqOk := (d3.s0 == sX && d3.s1 == sRoot) || (d3.s0 == sRoot && d3.s1 == sX)
        let slots := [sBase, sRoot, sX, sAddr]
        let g1 := d1.tag == 5 && d1.s0 == sAddr &&
          (slice[st + 2]? == some (.ld4 sX sAddr 0xffffffff)) &&
          d3.tag == 11 && jeqOk && d4.tag == 3 && d4.s1 == sAddr &&
          (slice[st + 5]? == some (.jmp backPc)) && backPc.toNat == e + st
        let g2 := exitOff < slice.size && (liveIn.getD exitOff #[]).size == ns &&
          slots.all (·.toNat < ns) && indSlotsAllDistinct slots
        if g1 && g2 then some ⟨sBase, sRoot, sX, sAddr, st, exitOff⟩ else none
      else none
    else none

/-- Recognize `IndU32MaxSkipDesc` at `st`. -/
def checkIndU32MaxSkipAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32MaxSkipDesc :=
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    let dp := extDec slice[st]?
    if dp.tag == 5 then
      match checkIndU32MaxSkipCore fn slice liveIn st (st + 1) (some (dp.s0, dp.s1, dp.s2)) with
      | some d => some d
      | none => checkIndU32MaxSkipCore fn slice liveIn st st none
    else checkIndU32MaxSkipCore fn slice liveIn st st none

/-- Recognize `IndU32MaxGuardDesc` at `st`. -/
def checkIndU32MaxGuardAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32MaxGuardDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    withDec6 slice[st]? slice[st + 1]? slice[st + 3]? slice[st + 5]? slice[st + 6]?
        slice[st + 7]? fun d0 d1 d3 d5 d6 d7 =>
    if d0.tag == 1 then
      let sTmp := d0.s0; let sArr := d0.s1; let sIdx := d0.s2
      let sCmp := d1.s0; let sVals := d1.s1; let sBest := d3.s0
      let sh := d5.b0; let sTbl := d6.s1; let sMax := d7.s2
      let negPc := UInt32.ofNat (e + (st + 5))
      let skipPc := UInt32.ofNat (e + (st + 10))
      extM_tail slice (st + 10) >>= fun (sIdxT, sLim, backPc, idx32, exitOff) =>
      let eLive := liveIn.getD exitOff #[]
      let slots := [sIdx, sLim, sArr, sVals, sTbl, sBest, sMax, sTmp, sCmp]
      let g1 := d1.tag == 4 && d1.s2 == sTmp &&
        (slice[st + 2]? == some (.jslt8 sCmp negPc)) && negPc.toNat == e + (st + 5) &&
        d3.tag == 8 && d3.s1 == sIdx &&
        (slice[st + 4]? == some (.jmp skipPc)) && skipPc.toNat == e + (st + 10)
      let g2 := d5.tag == 7 && d5.s0 == sTmp && d5.s1 == sTmp &&
        d6.tag == 1 && d6.s0 == sTmp && d6.s2 == sTmp &&
        d7.tag == 10 && d7.s0 == sCmp && d7.s1 == sTmp &&
        (slice[st + 8]? == some (.select sBest sCmp sIdx sBest)) &&
        (slice[st + 9]? == some (.select sMax sCmp sTmp sMax)) && sIdxT == sIdx
      let g3 := exitOff < slice.size && backPc.toNat == e + st && eLive.size == ns &&
        !(eLive.getD sTmp.toNat false) && !(eLive.getD sCmp.toNat false) &&
        slots.all (·.toNat < ns) && indSlotsAllDistinct slots
      if g1 && g2 && g3 then
        some ⟨sIdx, sLim, sArr, sVals, sTbl, sBest, sMax, sTmp, sCmp, sh, idx32, st, exitOff⟩
      else none
    else none

/-- Unified decidable recognizer for all `IndExtDesc` loops at offset `st`. -/
@[expose] def checkIndExtAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndExtDesc :=
  match checkIndU32ByteScatterAt fn slice liveIn st with
  | some d => some (.u32ByteScatter d)
  | none =>
    match checkIndU32ChaseAt fn slice liveIn st with
    | some d => some (.u32Chase d)
    | none =>
      match checkIndU32PathCompressAt fn slice liveIn st with
      | some d => some (.u32PathCompress d)
      | none =>
        match checkIndU32PathCompress2At fn slice liveIn st with
        | some d => some (.u32PathCompress2 d)
        | none =>
          match checkIndU32MaxSkipAt fn slice liveIn st with
          | some d => some (.u32MaxSkip d)
          | none =>
            match checkIndU32MaxGuardAt fn slice liveIn st with
            | some d => some (.u32MaxGuard d)
            | none => none

end

/-! ## 5. Structural Extraction Lemmas for Recognizers -/

private theorem dec_0 {p : Prop} [Decidable p] (h : decide p = true) : p :=
  of_decide_eq_true h

private theorem ba2k {a b : Bool} {R : Prop} (h : (a && b) = true)
    (k : a = true → b = true → R) : R :=
  let ⟨ha, hb⟩ := (Bool.and_eq_true a b).mp h; k ha hb

private theorem ba3k {a b c : Bool} {R : Prop} (h : (a && b && c) = true)
    (k : a = true → b = true → c = true → R) : R :=
  ba2k h fun h1 hc => ba2k h1 fun ha hb => k ha hb hc

private theorem ba4k {a b c d : Bool} {R : Prop} (h : (a && b && c && d) = true)
    (k : a = true → b = true → c = true → d = true → R) : R :=
  ba2k h fun h1 hd => ba3k h1 fun ha hb hc => k ha hb hc hd

private theorem ba5k {a b c d e : Bool} {R : Prop} (h : (a && b && c && d && e) = true)
    (k : a = true → b = true → c = true → d = true → e = true → R) : R :=
  ba2k h fun h1 he => ba4k h1 fun ha hb hc hd => k ha hb hc hd he

private theorem ba6k {a b c d e f : Bool} {R : Prop} (h : (a && b && c && d && e && f) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → R) : R :=
  ba2k h fun h1 hf => ba5k h1 fun ha hb hc hd he => k ha hb hc hd he hf

private theorem ba7k {a b c d e f g : Bool} {R : Prop}
    (h : (a && b && c && d && e && f && g) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → g = true → R) : R :=
  ba2k h fun h1 hg => ba6k h1 fun ha hb hc hd he hf => k ha hb hc hd he hf hg

private theorem ba8k {a b c d e f g j : Bool} {R : Prop}
    (h : (a && b && c && d && e && f && g && j) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → g = true →
      j = true → R) : R :=
  ba2k h fun h1 hj => ba7k h1 fun ha hb hc hd he hf hg => k ha hb hc hd he hf hg hj

private theorem ba9k {a b c d e f g j m : Bool} {R : Prop}
    (h : (a && b && c && d && e && f && g && j && m) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → g = true →
      j = true → m = true → R) : R :=
  ba2k h fun h1 hm => ba8k h1 fun ha hb hc hd he hf hg hj => k ha hb hc hd he hf hg hj hm

private theorem ba12k {a b c d e f g j m n p q : Bool} {R : Prop}
    (h : (a && b && c && d && e && f && g && j && m && n && p && q) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → g = true →
      j = true → m = true → n = true → p = true → q = true → R) : R :=
  ba3k h fun h1 hp hq => ba2k h1 fun h2 hn =>
    ba9k h2 fun ha hb hc hd he hf hg hj hm => k ha hb hc hd he hf hg hj hm hn hp hq

private theorem pre_bound_lt {a b c : Bool} {st k sz : Nat}
    (h : ((a || b || c) || decide (st + k ≥ sz)) = false) : st + k < sz :=
  Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp h).2)

private theorem jeq_or_eq {ja jb x y : Slot}
    (h : ((ja == x && jb == y) || (ja == y && jb == x)) = true) :
    (ja = x ∧ jb = y) ∨ (ja = y ∧ jb = x) := by
  rcases (Bool.or_eq_true _ _).mp h with h1 | h2
  · exact Or.inl ⟨beq_iff_eq.mp (km_and_eq_true_left h1), km_beq_right h1⟩
  · exact Or.inr ⟨beq_iff_eq.mp (km_and_eq_true_left h2), km_beq_right h2⟩

public theorem extM_tail_spec {slice : Array Instr} {tailOff : Nat}
    {sIdx sLim : Slot} {backPc : UInt32} {idx32 : Bool} {exitOff : Nat}
    (h : extM_tail slice tailOff = some (sIdx, sLim, backPc, idx32, exitOff)) :
    (idx32 = false ∧ exitOff = tailOff + 1 ∧
      slice[tailOff]? = some (.incjlt sIdx sLim backPc)) ∨
    (idx32 = true ∧ exitOff = tailOff + 2 ∧
      slice[tailOff]? = some (.addI sIdx sIdx 1 0xffffffff) ∧
      slice[tailOff + 1]? = some (.jult sIdx sLim backPc)) := by
  unfold extM_tail at h; dsimp (config := { zetaHave := true }) only at h
  cases h12 : ((extDec slice[tailOff]?).tag == 12) with
  | true =>
    rw [h12] at h; cases h
    exact Or.inl ⟨rfl, rfl, extDec_tag h12⟩
  | false =>
    rw [h12] at h
    obtain ⟨h13, h⟩ := km_ite_bind h
    refine ba2k h13 fun ht13 hs01 => ?_
    obtain ⟨h14, hq⟩ := km_ite_some h
    refine ba2k h14 fun ht14 hs10 => ?_
    rcases hq with ⟨⟩
    have ha0 : slice[tailOff]? = some (.addI (extDec slice[tailOff]?).s0
        (extDec slice[tailOff]?).s0 1 0xffffffff) := by
      have h' : slice[tailOff]? = _ := extDec_tag ht13
      rw [← beq_iff_eq.mp hs01] at h'; exact h'
    have hj1 : slice[tailOff + 1]? = some (.jult (extDec slice[tailOff]?).s0
        (extDec slice[tailOff + 1]?).s1 (extDec slice[tailOff + 1]?).pc) := by
      have h' : slice[tailOff + 1]? = _ := extDec_tag ht14
      rw [beq_iff_eq.mp hs10] at h'; exact h'
    exact Or.inr ⟨rfl, rfl, ha0, hj1⟩

private theorem checkIndU32ByteScatterCore_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st offStart : Nat}
    {sTmpPre? : Option (Slot × Slot × Slot)} {d : IndU32ByteScatterDesc}
    (hc : checkIndU32ByteScatterCore fn slice liveIn st offStart sTmpPre? = some d)
    (hcase : (sTmpPre? = none ∧ offStart = st) ∨
      (∃ sTmp0 a0 b0, sTmpPre? = some (sTmp0, a0, b0) ∧ offStart = st + 1 ∧
        slice[st]? = some (.addM sTmp0 a0 b0 0xffffffffffffffff))) :
    ∃ (offStart' : Nat) (a1 b1 : Slot) (backPc : UInt32),
      d.headerOff = st ∧ d.exitOff < slice.size ∧ backPc.toNat = fn.entry.toNat + st ∧
      (liveIn.getD d.exitOff #[]).size = fn.numSlots.toNat ∧
      slice[offStart' + 1]? = some (.addM d.sTmp a1 b1 0xffffffffffffffff) ∧
      indCommArg? a1 b1 d.sTmp = some d.sDst ∧
      slice[offStart' + 2]? = some (.movI d.sVal d.imm) ∧
      slice[offStart' + 3]? = some (.st1 d.sVal d.sTmp) ∧
      extM_tail slice (offStart' + 4) = some (d.sIdx, d.sLim, backPc, d.idx32, d.exitOff) ∧
      ((d.sOff? = none ∧ offStart' = st ∧
          slice[st]? = some (.ld4x d.sTmp d.sSrc d.sIdx 0 0xffffffff) ∧
          ([d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal].all
            (·.toNat < fn.numSlots.toNat)) = true ∧
          indSlotsAllDistinct [d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal] = true) ∨
       (∃ sOff a0 b0, d.sOff? = some sOff ∧ offStart' = st + 1 ∧
          slice[st]? = some (.addM d.sTmp a0 b0 0xffffffffffffffff) ∧
          indCommArg? a0 b0 d.sIdx = some sOff ∧
          slice[st + 1]? = some (.ld4x d.sTmp d.sSrc d.sTmp 0 0xffffffff) ∧
          ([d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal, sOff].all
            (·.toNat < fn.numSlots.toNat)) = true ∧
          indSlotsAllDistinct [d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal, sOff] = true)) := by
  unfold checkIndU32ByteScatterCore at hc
  refine withDec3_elim hc fun d0 d1 d2 hr0 hr1 hr2 hc => ?_
  obtain ⟨ht0, hc⟩ := km_ite_bind hc
  refine km_bind1 hc fun sDst hcomm1 hc =>
    km_bind5 hc fun sIdx sLim backPc idx32 exitOff htail hc =>
    km_bind1 hc fun sOffFinal? hoff hc => ?_
  obtain ⟨hok, hd⟩ := km_ite_some hc
  refine ba2k hok fun hg1 hg2 =>
    ba4k hg1 fun ht1 h1s0 ht2 hst1 =>
    ba5k hg2 fun hex hbk hlv hall hdist => ?_
  have h1' : slice[offStart + 1]? = some (.addM d0.s0 d1.s1 d1.s2 0xffffffffffffffff) := by
    have h : slice[offStart + 1]? = _ := extRel_tag hr1 ht1; rw [beq_iff_eq.mp h1s0] at h; exact h
  rw [← hd]
  refine ⟨offStart, d1.s1, d1.s2, backPc, rfl, dec_0 hex, beq_iff_eq.mp hbk, beq_iff_eq.mp hlv,
    h1', hcomm1, extRel_tag hr2 ht2, beq_iff_eq.mp hst1, htail, ?_⟩
  have hld0 : slice[offStart]? = _ := extRel_tag hr0 ht0
  rcases hcase with ⟨rfl, rfl⟩ | ⟨sTmp0, a0, b0, rfl, rfl, hst0⟩
  · unfold extOffCheck at hoff; obtain ⟨hiEq, hfn⟩ := km_ite_some hoff; subst hfn
    rw [beq_iff_eq.mp hiEq] at hld0
    exact Or.inl ⟨rfl, rfl, hld0, hall, hdist⟩
  · unfold extOffCheck at hoff; obtain ⟨hteq, hoff⟩ := km_ite_bind hoff
    refine ba2k hteq fun h0a h0b => ?_
    cases hcm : indCommArg? a0 b0 sIdx with
    | none => rw [hcm] at hoff; cases hoff
    | some sOff =>
      rw [hcm] at hoff; cases hoff
      rw [beq_iff_eq.mp h0a] at hst0; rw [beq_iff_eq.mp h0b] at hld0
      exact Or.inr ⟨sOff, a0, b0, rfl, rfl, hst0, hcm, hld0, hall, hdist⟩

public theorem checkIndU32ByteScatterAt_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32ByteScatterDesc}
    (h : checkIndU32ByteScatterAt fn slice liveIn st = some d) :
    ∃ (offStart : Nat) (a1 b1 : Slot) (backPc : UInt32),
      d.headerOff = st ∧ d.exitOff < slice.size ∧ backPc.toNat = fn.entry.toNat + st ∧
      (liveIn.getD d.exitOff #[]).size = fn.numSlots.toNat ∧
      slice[offStart + 1]? = some (.addM d.sTmp a1 b1 0xffffffffffffffff) ∧
      indCommArg? a1 b1 d.sTmp = some d.sDst ∧
      slice[offStart + 2]? = some (.movI d.sVal d.imm) ∧
      slice[offStart + 3]? = some (.st1 d.sVal d.sTmp) ∧
      extM_tail slice (offStart + 4) = some (d.sIdx, d.sLim, backPc, d.idx32, d.exitOff) ∧
      ((d.sOff? = none ∧ offStart = st ∧
          slice[st]? = some (.ld4x d.sTmp d.sSrc d.sIdx 0 0xffffffff) ∧
          ([d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal].all
            (·.toNat < fn.numSlots.toNat)) = true ∧
          indSlotsAllDistinct [d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal] = true) ∨
       (∃ sOff a0 b0, d.sOff? = some sOff ∧ offStart = st + 1 ∧
          slice[st]? = some (.addM d.sTmp a0 b0 0xffffffffffffffff) ∧
          indCommArg? a0 b0 d.sIdx = some sOff ∧
          slice[st + 1]? = some (.ld4x d.sTmp d.sSrc d.sTmp 0 0xffffffff) ∧
          ([d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal, sOff].all
            (·.toNat < fn.numSlots.toNat)) = true ∧
          indSlotsAllDistinct [d.sIdx, d.sLim, d.sSrc, d.sDst, d.sTmp, d.sVal, sOff] = true)) := by
  unfold checkIndU32ByteScatterAt at h
  obtain ⟨_, h⟩ := km_ite_none h
  change (if ((extDec slice[st]?).tag == 5) = true then _ else _) = _ at h
  cases hp : ((extDec slice[st]?).tag == 5) with
  | false => rw [hp] at h; exact checkIndU32ByteScatterCore_spec h (Or.inl ⟨rfl, rfl⟩)
  | true =>
    rw [hp] at h
    cases hd' : checkIndU32ByteScatterCore fn slice liveIn st (st + 1)
        (some ((extDec slice[st]?).s0, (extDec slice[st]?).s1, (extDec slice[st]?).s2)) with
    | some d' =>
      rw [hd'] at h; cases h
      exact checkIndU32ByteScatterCore_spec hd' (Or.inr ⟨_, _, _, rfl, rfl, extDec_tag hp⟩)
    | none => rw [hd'] at h; exact checkIndU32ByteScatterCore_spec h (Or.inl ⟨rfl, rfl⟩)

public theorem checkIndU32ChaseAt_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32ChaseDesc}
    (h : checkIndU32ChaseAt fn slice liveIn st = some d) :
    ∃ (ja jb : Slot) (exitPc backPc : UInt32),
      d.headerOff = st ∧ st + 3 < slice.size ∧ d.exitOff < slice.size ∧
      exitPc.toNat = fn.entry.toNat + d.exitOff ∧ backPc.toNat = fn.entry.toNat + st ∧
      (liveIn.getD d.exitOff #[]).size = fn.numSlots.toNat ∧
      ((ja = d.sP ∧ jb = d.sX) ∨ (ja = d.sX ∧ jb = d.sP)) ∧
      slice[st]? = some (.ld4x d.sP d.sBase d.sX 0 0xffffffff) ∧
      slice[st + 1]? = some (.jeq ja jb exitPc) ∧
      slice[st + 2]? = some (.mov d.sX d.sP) ∧
      slice[st + 3]? = some (.jmp backPc) ∧
      ([d.sBase, d.sX, d.sP].all (·.toNat < fn.numSlots.toNat)) = true ∧
      indSlotsAllDistinct [d.sBase, d.sX, d.sP] = true := by
  unfold checkIndU32ChaseAt at h
  obtain ⟨hpre, h⟩ := km_ite_none h
  refine withDec2_elim h fun d0 d1 hr0 hr1 h => ?_
  obtain ⟨ht0, h⟩ := km_ite_bind h
  obtain ⟨hge, h⟩ := km_prop_ite h
  obtain ⟨hok, hd⟩ := km_ite_some h
  refine ba2k hok fun hg1 hg2 =>
    ba5k hg1 fun ht1 hjeq hmov hjmp hbk =>
    ba4k hg2 fun hex hlv hall hdist => ?_
  rw [← hd]
  exact ⟨d1.s0, d1.s1, d1.pc, _, rfl, pre_bound_lt hpre, dec_0 hex, (Nat.add_sub_of_le hge).symm,
    beq_iff_eq.mp hbk, beq_iff_eq.mp hlv, jeq_or_eq hjeq, extRel_tag hr0 ht0, extRel_tag hr1 ht1,
    beq_iff_eq.mp hmov, beq_iff_eq.mp hjmp, hall, hdist⟩

public theorem checkIndU32PathCompressAt_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32PathCompressDesc}
    (h : checkIndU32PathCompressAt fn slice liveIn st = some d) :
    ∃ (ja jb : Slot) (exitPc backPc : UInt32),
      d.headerOff = st ∧ st + 5 < slice.size ∧ d.exitOff < slice.size ∧
      exitPc.toNat = fn.entry.toNat + d.exitOff ∧ backPc.toNat = fn.entry.toNat + st ∧
      (liveIn.getD d.exitOff #[]).size = fn.numSlots.toNat ∧
      ((ja = d.sNext ∧ jb = d.sRoot) ∨ (ja = d.sRoot ∧ jb = d.sNext)) ∧
      slice[st]? = some (.st4x d.sRoot d.sBase d.sX 0) ∧
      slice[st + 1]? = some (.ld4x d.sNext d.sBase d.sP 0 0xffffffff) ∧
      slice[st + 2]? = some (.jeq ja jb exitPc) ∧
      slice[st + 3]? = some (.mov d.sX d.sP) ∧
      slice[st + 4]? = some (.mov d.sP d.sNext) ∧
      slice[st + 5]? = some (.jmp backPc) ∧
      ([d.sBase, d.sRoot, d.sX, d.sP, d.sNext].all (·.toNat < fn.numSlots.toNat)) = true ∧
      indSlotsAllDistinct [d.sBase, d.sRoot, d.sX, d.sP, d.sNext] = true := by
  unfold checkIndU32PathCompressAt at h
  obtain ⟨hpre, h⟩ := km_ite_none h
  refine withDec3_elim h fun d0 d1 d2 hr0 hr1 hr2 h => ?_
  obtain ⟨ht0, h⟩ := km_ite_bind h
  obtain ⟨hge, h⟩ := km_prop_ite h
  obtain ⟨hok, hd⟩ := km_ite_some h
  refine ba2k hok fun hg1 hg2 =>
    ba8k hg1 fun ht1 h1b ht2 hjeq hm1 hm2 hjmp hbk =>
    ba4k hg2 fun hex hlv hall hdist => ?_
  have hld1 : slice[st + 1]? = some (.ld4x d1.s0 d0.s1 d1.s2 0 0xffffffff) := by
    have h' : slice[st + 1]? = _ := extRel_tag hr1 ht1; rw [beq_iff_eq.mp h1b] at h'; exact h'
  rw [← hd]
  exact ⟨d2.s0, d2.s1, d2.pc, _, rfl, pre_bound_lt hpre, dec_0 hex, (Nat.add_sub_of_le hge).symm,
    beq_iff_eq.mp hbk, beq_iff_eq.mp hlv, jeq_or_eq hjeq, extRel_tag hr0 ht0, hld1,
    extRel_tag hr2 ht2, beq_iff_eq.mp hm1, beq_iff_eq.mp hm2, beq_iff_eq.mp hjmp, hall, hdist⟩

public theorem checkIndU32PathCompress2At_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32PathCompress2Desc}
    (h : checkIndU32PathCompress2At fn slice liveIn st = some d) :
    ∃ (a1 b1 ja jb : Slot) (exitPc backPc : UInt32),
      d.headerOff = st ∧ st + 5 < slice.size ∧ d.exitOff < slice.size ∧
      exitPc.toNat = fn.entry.toNat + d.exitOff ∧ backPc.toNat = fn.entry.toNat + st ∧
      (liveIn.getD d.exitOff #[]).size = fn.numSlots.toNat ∧
      indCommArg? a1 b1 d.sAddr = some d.sBase ∧
      ((ja = d.sX ∧ jb = d.sRoot) ∨ (ja = d.sRoot ∧ jb = d.sX)) ∧
      slice[st]? = some (.shlI d.sAddr d.sX 2 0xffffffffffffffff) ∧
      slice[st + 1]? = some (.addM d.sAddr a1 b1 0xffffffffffffffff) ∧
      slice[st + 2]? = some (.ld4 d.sX d.sAddr 0xffffffff) ∧
      slice[st + 3]? = some (.jeq ja jb exitPc) ∧
      slice[st + 4]? = some (.st4 d.sRoot d.sAddr) ∧
      slice[st + 5]? = some (.jmp backPc) ∧
      ([d.sBase, d.sRoot, d.sX, d.sAddr].all (·.toNat < fn.numSlots.toNat)) = true ∧
      indSlotsAllDistinct [d.sBase, d.sRoot, d.sX, d.sAddr] = true := by
  unfold checkIndU32PathCompress2At at h
  obtain ⟨hpre, h⟩ := km_ite_none h
  refine withDec4_elim h fun d0 d1 d3 d4 hr0 hr1 hr3 hr4 h => ?_
  obtain ⟨ht0, h⟩ := km_ite_bind h
  refine km_bind1 h fun sBase hcm h => ?_
  obtain ⟨hge, h⟩ := km_prop_ite h
  obtain ⟨hok, hd⟩ := km_ite_some h
  refine ba2k hok fun hg1 hg2 =>
    ba9k hg1 fun ht1 h1a hld2 ht3 hjeq ht4 h4a hjmp hbk =>
    ba4k hg2 fun hex hlv hall hdist => ?_
  have h1' : slice[st + 1]? = some (.addM d0.s0 d1.s1 d1.s2 0xffffffffffffffff) := by
    have h' : slice[st + 1]? = _ := extRel_tag hr1 ht1; rw [beq_iff_eq.mp h1a] at h'; exact h'
  have h4' : slice[st + 4]? = some (.st4 d4.s0 d0.s0) := by
    have h' : slice[st + 4]? = _ := extRel_tag hr4 ht4; rw [beq_iff_eq.mp h4a] at h'; exact h'
  rw [← hd]
  exact ⟨d1.s1, d1.s2, d3.s0, d3.s1, d3.pc, _, rfl, pre_bound_lt hpre, dec_0 hex,
    (Nat.add_sub_of_le hge).symm, beq_iff_eq.mp hbk, beq_iff_eq.mp hlv, hcm, jeq_or_eq hjeq,
    extRel_tag hr0 ht0, h1', beq_iff_eq.mp hld2, extRel_tag hr3 ht3, h4', beq_iff_eq.mp hjmp,
    hall, hdist⟩

private theorem checkIndU32MaxSkipCore_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st offStart : Nat}
    {sTmpPre? : Option (Slot × Slot × Slot)} {d : IndU32MaxSkipDesc}
    (hc : checkIndU32MaxSkipCore fn slice liveIn st offStart sTmpPre? = some d)
    (hcase : (sTmpPre? = none ∧ offStart = st) ∨
      (∃ sTmp0 a0 b0, sTmpPre? = some (sTmp0, a0, b0) ∧ offStart = st + 1 ∧
        slice[st]? = some (.addM sTmp0 a0 b0 0xffffffffffffffff))) :
    ∃ (offStart' : Nat) (ja jb : Slot) (shCmp : UInt8) (skipPc backPc : UInt32),
      d.headerOff = st ∧ d.exitOff < slice.size ∧ backPc.toNat = fn.entry.toNat + st ∧
      skipPc.toNat = fn.entry.toNat + (offStart' + 6) ∧
      indCommArg? ja jb d.sTmp = some d.sSkip ∧
      slice[offStart' + 1]? = some (.jeq ja jb skipPc) ∧
      slice[offStart' + 2]? = some (.lshrI d.sTmp d.sTmp d.sh) ∧
      slice[offStart' + 3]? = some (.ld4x d.sTmp d.sTbl d.sTmp 0 0xffffffff) ∧
      (slice[offStart' + 4]? = some (.cmp 4 d.sCmp d.sTmp d.sMax shCmp) ∨
       slice[offStart' + 4]? = some (.cmp 2 d.sCmp d.sMax d.sTmp shCmp)) ∧
      slice[offStart' + 5]? = some (.select d.sMax d.sCmp d.sTmp d.sMax) ∧
      extM_tail slice (offStart' + 6) = some (d.sIdx, d.sLim, backPc, d.idx32, d.exitOff) ∧
      (liveIn.getD d.exitOff #[]).size = fn.numSlots.toNat ∧
      (!(liveIn.getD d.exitOff #[]).getD d.sTmp.toNat false &&
       !(liveIn.getD d.exitOff #[]).getD d.sCmp.toNat false) = true ∧
      ((d.sOff? = none ∧ offStart' = st ∧
          slice[st]? = some (.ld4x d.sTmp d.sArr d.sIdx 0 0xffffffff) ∧
          ([d.sIdx, d.sLim, d.sArr, d.sSkip, d.sTbl, d.sMax, d.sTmp, d.sCmp].all
            (·.toNat < fn.numSlots.toNat)) = true ∧
          indSlotsAllDistinct [d.sIdx, d.sLim, d.sArr, d.sSkip, d.sTbl, d.sMax, d.sTmp, d.sCmp] =
            true) ∨
       (∃ sOff a0 b0, d.sOff? = some sOff ∧ offStart' = st + 1 ∧
          slice[st]? = some (.addM d.sTmp a0 b0 0xffffffffffffffff) ∧
          indCommArg? a0 b0 d.sIdx = some sOff ∧
          slice[st + 1]? = some (.ld4x d.sTmp d.sArr d.sTmp 0 0xffffffff) ∧
          ([d.sIdx, d.sLim, d.sArr, d.sSkip, d.sTbl, d.sMax, d.sTmp, d.sCmp, sOff].all
            (·.toNat < fn.numSlots.toNat)) = true ∧
          indSlotsAllDistinct
            [d.sIdx, d.sLim, d.sArr, d.sSkip, d.sTbl, d.sMax, d.sTmp, d.sCmp, sOff] = true)) := by
  unfold checkIndU32MaxSkipCore at hc
  refine withDec5_elim hc fun d0 d1 d2 d3 d4 hr0 hr1 hr2 hr3 hr4 hc => ?_
  obtain ⟨ht0, hc⟩ := km_ite_bind hc
  refine km_bind1 hc fun sSkip hcm1 hc =>
    km_bind5 hc fun sIdx sLim backPc idx32 exitOff htail hc =>
    km_bind1 hc fun sOffFinal? hoff hc => ?_
  obtain ⟨hok, hd⟩ := km_ite_some hc
  refine ba3k hok fun hg1 hg2 hg3 =>
    ba5k hg1 fun ht1 hskip ht2 h2a h2b =>
    ba6k hg2 fun ht3 h3a h3b ht4 h4a hsel =>
    ba7k hg3 fun hex hbk hlv hd1 hd2 hall hdist => ?_
  have h2' : slice[offStart + 2]? = some (.lshrI d0.s0 d0.s0 d2.b0) := by
    have h' : slice[offStart + 2]? = _ := extRel_tag hr2 ht2
    rw [beq_iff_eq.mp h2a, beq_iff_eq.mp h2b] at h'; exact h'
  have h3' : slice[offStart + 3]? = some (.ld4x d0.s0 d3.s1 d0.s0 0 0xffffffff) := by
    have h' : slice[offStart + 3]? = _ := extRel_tag hr3 ht3
    rw [beq_iff_eq.mp h3a, beq_iff_eq.mp h3b] at h'; exact h'
  have h4' : slice[offStart + 4]? = some (.cmp 4 d4.s0 d0.s0 d4.s2 d4.b0) ∨
      slice[offStart + 4]? = some (.cmp 2 d4.s0 d4.s2 d0.s0 d4.b0) := by
    have h' : _ ∨ _ := extRel_tag hr4 ht4; rw [beq_iff_eq.mp h4a] at h'; exact h'
  rw [← hd]
  refine ⟨offStart, d1.s0, d1.s1, d4.b0, d1.pc, backPc, rfl, dec_0 hex, beq_iff_eq.mp hbk,
    beq_iff_eq.mp hskip, hcm1, extRel_tag hr1 ht1, h2', h3', h4', beq_iff_eq.mp hsel, htail,
    beq_iff_eq.mp hlv, (Bool.and_eq_true _ _).mpr ⟨hd1, hd2⟩, ?_⟩
  have hld0 : slice[offStart]? = _ := extRel_tag hr0 ht0
  rcases hcase with ⟨rfl, rfl⟩ | ⟨sTmp0, a0, b0, rfl, rfl, hst0⟩
  · unfold extOffCheck at hoff; obtain ⟨hiEq, hfn⟩ := km_ite_some hoff; subst hfn
    rw [beq_iff_eq.mp hiEq] at hld0
    exact Or.inl ⟨rfl, rfl, hld0, hall, hdist⟩
  · unfold extOffCheck at hoff; obtain ⟨hteq, hoff⟩ := km_ite_bind hoff
    refine ba2k hteq fun h0a h0b => ?_
    cases hcm : indCommArg? a0 b0 sIdx with
    | none => rw [hcm] at hoff; cases hoff
    | some sOff =>
      rw [hcm] at hoff; cases hoff
      rw [beq_iff_eq.mp h0a] at hst0; rw [beq_iff_eq.mp h0b] at hld0
      exact Or.inr ⟨sOff, a0, b0, rfl, rfl, hst0, hcm, hld0, hall, hdist⟩

public theorem checkIndU32MaxSkipAt_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32MaxSkipDesc}
    (h : checkIndU32MaxSkipAt fn slice liveIn st = some d) :
    ∃ (offStart : Nat) (ja jb : Slot) (shCmp : UInt8) (skipPc backPc : UInt32),
      d.headerOff = st ∧ d.exitOff < slice.size ∧ backPc.toNat = fn.entry.toNat + st ∧
      skipPc.toNat = fn.entry.toNat + (offStart + 6) ∧
      indCommArg? ja jb d.sTmp = some d.sSkip ∧
      slice[offStart + 1]? = some (.jeq ja jb skipPc) ∧
      slice[offStart + 2]? = some (.lshrI d.sTmp d.sTmp d.sh) ∧
      slice[offStart + 3]? = some (.ld4x d.sTmp d.sTbl d.sTmp 0 0xffffffff) ∧
      (slice[offStart + 4]? = some (.cmp 4 d.sCmp d.sTmp d.sMax shCmp) ∨
       slice[offStart + 4]? = some (.cmp 2 d.sCmp d.sMax d.sTmp shCmp)) ∧
      slice[offStart + 5]? = some (.select d.sMax d.sCmp d.sTmp d.sMax) ∧
      extM_tail slice (offStart + 6) = some (d.sIdx, d.sLim, backPc, d.idx32, d.exitOff) ∧
      (liveIn.getD d.exitOff #[]).size = fn.numSlots.toNat ∧
      (!(liveIn.getD d.exitOff #[]).getD d.sTmp.toNat false &&
       !(liveIn.getD d.exitOff #[]).getD d.sCmp.toNat false) = true ∧
      ((d.sOff? = none ∧ offStart = st ∧
          slice[st]? = some (.ld4x d.sTmp d.sArr d.sIdx 0 0xffffffff) ∧
          ([d.sIdx, d.sLim, d.sArr, d.sSkip, d.sTbl, d.sMax, d.sTmp, d.sCmp].all
            (·.toNat < fn.numSlots.toNat)) = true ∧
          indSlotsAllDistinct [d.sIdx, d.sLim, d.sArr, d.sSkip, d.sTbl, d.sMax, d.sTmp, d.sCmp] =
            true) ∨
       (∃ sOff a0 b0, d.sOff? = some sOff ∧ offStart = st + 1 ∧
          slice[st]? = some (.addM d.sTmp a0 b0 0xffffffffffffffff) ∧
          indCommArg? a0 b0 d.sIdx = some sOff ∧
          slice[st + 1]? = some (.ld4x d.sTmp d.sArr d.sTmp 0 0xffffffff) ∧
          ([d.sIdx, d.sLim, d.sArr, d.sSkip, d.sTbl, d.sMax, d.sTmp, d.sCmp, sOff].all
            (·.toNat < fn.numSlots.toNat)) = true ∧
          indSlotsAllDistinct
            [d.sIdx, d.sLim, d.sArr, d.sSkip, d.sTbl, d.sMax, d.sTmp, d.sCmp, sOff] = true)) := by
  unfold checkIndU32MaxSkipAt at h
  obtain ⟨_, h⟩ := km_ite_none h
  change (if ((extDec slice[st]?).tag == 5) = true then _ else _) = _ at h
  cases hp : ((extDec slice[st]?).tag == 5) with
  | false => rw [hp] at h; exact checkIndU32MaxSkipCore_spec h (Or.inl ⟨rfl, rfl⟩)
  | true =>
    rw [hp] at h
    cases hd' : checkIndU32MaxSkipCore fn slice liveIn st (st + 1)
        (some ((extDec slice[st]?).s0, (extDec slice[st]?).s1, (extDec slice[st]?).s2)) with
    | some d' =>
      rw [hd'] at h; cases h
      exact checkIndU32MaxSkipCore_spec hd' (Or.inr ⟨_, _, _, rfl, rfl, extDec_tag hp⟩)
    | none => rw [hd'] at h; exact checkIndU32MaxSkipCore_spec h (Or.inl ⟨rfl, rfl⟩)

public theorem checkIndU32MaxGuardAt_spec {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndU32MaxGuardDesc}
    (h : checkIndU32MaxGuardAt fn slice liveIn st = some d) :
    ∃ (shCmp : UInt8) (negPc skipPc backPc : UInt32),
      d.headerOff = st ∧ d.exitOff < slice.size ∧ backPc.toNat = fn.entry.toNat + st ∧
      negPc.toNat = fn.entry.toNat + (st + 5) ∧ skipPc.toNat = fn.entry.toNat + (st + 10) ∧
      slice[st]? = some (.ld4x d.sTmp d.sArr d.sIdx 0 0xffffffff) ∧
      slice[st + 1]? = some (.ld1x d.sCmp d.sVals d.sTmp 0 255) ∧
      slice[st + 2]? = some (.jslt8 d.sCmp negPc) ∧
      slice[st + 3]? = some (.mov d.sBest d.sIdx) ∧
      slice[st + 4]? = some (.jmp skipPc) ∧
      slice[st + 5]? = some (.lshrI d.sTmp d.sTmp d.sh) ∧
      slice[st + 6]? = some (.ld4x d.sTmp d.sTbl d.sTmp 0 0xffffffff) ∧
      (slice[st + 7]? = some (.cmp 4 d.sCmp d.sTmp d.sMax shCmp) ∨
       slice[st + 7]? = some (.cmp 2 d.sCmp d.sMax d.sTmp shCmp)) ∧
      slice[st + 8]? = some (.select d.sBest d.sCmp d.sIdx d.sBest) ∧
      slice[st + 9]? = some (.select d.sMax d.sCmp d.sTmp d.sMax) ∧
      extM_tail slice (st + 10) = some (d.sIdx, d.sLim, backPc, d.idx32, d.exitOff) ∧
      (liveIn.getD d.exitOff #[]).size = fn.numSlots.toNat ∧
      (!(liveIn.getD d.exitOff #[]).getD d.sTmp.toNat false &&
       !(liveIn.getD d.exitOff #[]).getD d.sCmp.toNat false) = true ∧
      ([d.sIdx, d.sLim, d.sArr, d.sVals, d.sTbl, d.sBest, d.sMax, d.sTmp, d.sCmp].all
        (·.toNat < fn.numSlots.toNat)) = true ∧
      indSlotsAllDistinct
        [d.sIdx, d.sLim, d.sArr, d.sVals, d.sTbl, d.sBest, d.sMax, d.sTmp, d.sCmp] = true := by
  unfold checkIndU32MaxGuardAt at h
  obtain ⟨_, h⟩ := km_ite_none h
  refine withDec6_elim h fun d0 d1 d3 d5 d6 d7 hr0 hr1 hr3 hr5 hr6 hr7 h => ?_
  obtain ⟨ht0, h⟩ := km_ite_bind h
  refine km_bind5 h fun sIdxT sLim backPc idx32 exitOff htail h => ?_
  obtain ⟨hok, hd⟩ := km_ite_some h
  refine ba3k hok fun hg1 hg2 hg3 =>
    ba8k hg1 fun ht1 h1s hjslt hneg ht3 h3s hjmp hskip =>
    ba12k hg2 fun ht5 h5a h5b ht6 h6a h6b ht7 h7a h7b hsel1 hsel2 hidxT =>
    ba7k hg3 fun hex hbk hlv hd1 hd2 hall hdist => ?_
  have h1' : slice[st + 1]? = some (.ld1x d1.s0 d1.s1 d0.s0 0 255) := by
    have h' : slice[st + 1]? = _ := extRel_tag hr1 ht1; rw [beq_iff_eq.mp h1s] at h'; exact h'
  have h3' : slice[st + 3]? = some (.mov d3.s0 d0.s2) := by
    have h' : slice[st + 3]? = _ := extRel_tag hr3 ht3; rw [beq_iff_eq.mp h3s] at h'; exact h'
  have h5' : slice[st + 5]? = some (.lshrI d0.s0 d0.s0 d5.b0) := by
    have h' : slice[st + 5]? = _ := extRel_tag hr5 ht5
    rw [beq_iff_eq.mp h5a, beq_iff_eq.mp h5b] at h'; exact h'
  have h6' : slice[st + 6]? = some (.ld4x d0.s0 d6.s1 d0.s0 0 0xffffffff) := by
    have h' : slice[st + 6]? = _ := extRel_tag hr6 ht6
    rw [beq_iff_eq.mp h6a, beq_iff_eq.mp h6b] at h'; exact h'
  have h7' : slice[st + 7]? = some (.cmp 4 d1.s0 d0.s0 d7.s2 d7.b0) ∨
      slice[st + 7]? = some (.cmp 2 d1.s0 d7.s2 d0.s0 d7.b0) := by
    have h' : _ ∨ _ := extRel_tag hr7 ht7; rw [beq_iff_eq.mp h7a, beq_iff_eq.mp h7b] at h'; exact h'
  rw [beq_iff_eq.mp hidxT] at htail
  rw [← hd]
  exact ⟨d7.b0, _, _, backPc, rfl, dec_0 hex, beq_iff_eq.mp hbk, beq_iff_eq.mp hneg,
    beq_iff_eq.mp hskip, extRel_tag hr0 ht0, h1', beq_iff_eq.mp hjslt, h3', beq_iff_eq.mp hjmp,
    h5', h6', h7', beq_iff_eq.mp hsel1, beq_iff_eq.mp hsel2, htail, beq_iff_eq.mp hlv,
    (Bool.and_eq_true _ _).mpr ⟨hd1, hd2⟩, hall, hdist⟩

end LeanQbe.T.FastInterp
