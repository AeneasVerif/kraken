/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.IndirectScanKernelPath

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
  have hlimLt := lim.toNat_lt; have hoffLt := off.toNat_lt; have hsrcLt := src.toNat_lt
  have hidx0Lt := idx0.toNat_lt; have hiLtU := i.toNat_lt
  have hhiSzN : (src + ((if hasOff then off + lim else lim) <<< 2)).toNat ≤ memSize := by
    have : (src + ((if hasOff then off + lim else lim) <<< 2)).toNat ≤ memSize.toUInt64.toNat :=
      hhiSz
    omega
  have hloN : idx0.toNat ≤ i.toNat := hlo
  have hhiN : i.toNat < lim.toNat := hhi
  have hidxEq : ∀ k : UInt64, k.toNat ≤ lim.toNat →
      (if hasOff then off + k else k).toNat =
        (if hasOff then off.toNat + k.toNat else k.toNat) := by
    intro k hk
    cases hasOff with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      have hoff' : off ≤ (0xffffffffffffffff : UInt64) - lim := by
        cases hoff with | inl h => cases h | inr h => exact h
      have hsub : ((0xffffffffffffffff : UInt64) - lim).toNat = 2 ^ 64 - 1 - lim.toNat := by
        have hle : lim ≤ 0xffffffffffffffff := UInt64.le_iff_toNat_le.mpr (by
          change lim.toNat ≤ 2 ^ 64 - 1; omega)
        rw [UInt64.toNat_sub_of_le _ _ hle]; rfl
      have hleN : off.toNat ≤ 2 ^ 64 - 1 - lim.toNat := by
        have : off.toNat ≤ ((0xffffffffffffffff : UInt64) - lim).toNat := hoff'; omega
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hendN : (if hasOff then off + lim else lim).toNat ≤ 2 ^ 62 - 1 := hend
  have hsh : ∀ x : UInt64, x.toNat ≤ 2 ^ 62 - 1 → (x <<< 2).toNat = x.toNat * 4 := fun x hx => by
    rw [UInt64.toNat_shiftLeft]
    change (x.toNat <<< (2 % 64)) % 2 ^ 64 = x.toNat * 4
    rw [show 2 % 64 = 2 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hstLe : (if hasOff then off + idx0 else idx0).toNat ≤
      (if hasOff then off + i else i).toNat := by
    rw [hidxEq idx0 (by omega), hidxEq i (by omega)]
    cases hasOff <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hiLt : (if hasOff then off + i else i).toNat <
      (if hasOff then off + lim else lim).toNat := by
    rw [hidxEq i (by omega), hidxEq lim (by omega)]
    cases hasOff <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hsh0 := hsh (if hasOff then off + idx0 else idx0) (by omega)
  have hshi := hsh (if hasOff then off + i else i) (by omega)
  have hshl := hsh (if hasOff then off + lim else lim) hendN
  have hnoWrap : src.toNat + ((if hasOff then off + lim else lim) <<< 2).toNat < 2 ^ 64 := by
    let e4 := (if hasOff then off + lim else lim) <<< 2
    have he4Lt : e4.toNat < 2 ^ 64 := e4.toNat_lt
    have hle : e4 ≤ 0xffffffffffffffff := UInt64.le_iff_toNat_le.mpr (by
      change e4.toNat ≤ 2 ^ 64 - 1; omega)
    have hsub : ((0xffffffffffffffff : UInt64) - e4).toNat = 2 ^ 64 - 1 - e4.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hle]; rfl
    have hleN : src.toNat ≤ 2 ^ 64 - 1 - e4.toNat := by
      have : src.toNat ≤ ((0xffffffffffffffff : UInt64) - e4).toNat := hsrcNoWrap; omega
    change src.toNat + e4.toNat < 2 ^ 64
    omega
  have hadd0 : (src + ((if hasOff then off + idx0 else idx0) <<< 2)).toNat =
      src.toNat + ((if hasOff then off + idx0 else idx0) <<< 2).toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have haddi : (indU32Addr src (if hasOff then off + i else i)).toNat =
      src.toNat + ((if hasOff then off + i else i) <<< 2).toNat := by
    unfold indU32Addr; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have haddl : (src + ((if hasOff then off + lim else lim) <<< 2)).toNat =
      src.toNat + ((if hasOff then off + lim else lim) <<< 2).toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hnoWrap
  have haUsz : (indU32Addr src (if hasOff then off + i else i)).toUSize.toNat =
      (indU32Addr src (if hasOff then off + i else i)).toNat := by
    have hltU : (indU32Addr src (if hasOff then off + i else i)).toNat < USize.size := by omega
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltU]
  dsimp only; rw [haUsz]; refine ⟨by omega, by omega, by omega⟩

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
      have hlo1 : idx0 ≤ i + 1 := UInt64.le_iff_toNat_le.mpr (by
        have h1 : idx0.toNat ≤ i.toNat := hlo
        rw [ind_u64_add1_toNat hlt]; omega)
      indU32ScatterCheck hasOff idx32 src dst off idx0 lim mem hsz hrng (i + 1) hlo1
    else false
  else true
termination_by lim.toNat - i.toNat
decreasing_by
  have h1 : i.toNat < lim.toNat := hlt
  rw [ind_u64_add1_toNat hlt]; omega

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
  have hb := indScatterAddr4_lt hsz0 hrng0 hlo hlt
  unfold ld4
  rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes]
  have h0 : mem[(indU32Addr src (if hasOff then off + i else i)).toUSize.toNat]'(by omega) =
      mem0[(indU32Addr src (if hasOff then off + i else i)).toUSize.toNat]'(by omega) :=
    hagree _ (by omega) (by omega) hb.2.1 (by omega)
  have h1 : mem[(indU32Addr src (if hasOff then off + i else i)).toUSize.toNat + 1]'(by omega) =
      mem0[(indU32Addr src (if hasOff then off + i else i)).toUSize.toNat + 1]'(by omega) :=
    hagree _ (by omega) (by omega) (by omega) (by omega)
  have h2 : mem[(indU32Addr src (if hasOff then off + i else i)).toUSize.toNat + 2]'(by omega) =
      mem0[(indU32Addr src (if hasOff then off + i else i)).toUSize.toNat + 2]'(by omega) :=
    hagree _ (by omega) (by omega) (by omega) (by omega)
  have h3 : mem[(indU32Addr src (if hasOff then off + i else i)).toUSize.toNat + 3]'(by omega) =
      mem0[(indU32Addr src (if hasOff then off + i else i)).toUSize.toNat + 3]'(by omega) :=
    hagree _ (by omega) (by omega) (by omega) (by omega)
  simp only [h0, h1, h2, h3]

public theorem indU32ScatterSafe_ok {hasOff idx32 : Bool} {src dst off idx0 lim i : UInt64}
    {mem : ByteArray} (hsz : mem.size < USize.size) (hlt : i < lim)
    (ha4 : (indU32Addr src (if hasOff then off + i else i)).toUSize.toNat + 3 < mem.size)
    (hsafe : indU32ScatterSafe hasOff idx32 src dst off idx0 lim i mem) :
    indAddr1Ok mem.size.toUInt64
      (dst + ld4 mem (indU32Addr src (if hasOff then off + i else i)).toUSize ha4 hsz) = true := by
  rcases hsafe with ⟨mem0, hsz0, hrng0, hlo, hszEq, hchk, hagree⟩
  have hld := indU32ScatterLd4Eq hsz hsz0 hrng0 hszEq hlo hlt ha4 hagree
  unfold indU32ScatterCheck at hchk; simp only [hlt, ↓reduceDIte] at hchk
  by_cases hc : (indAddr1Ok mem0.size.toUInt64 (dst + ld4 mem0
      (indU32Addr src (if hasOff then off + i else i)).toUSize
      (indScatterAddr4_lt hsz0 hrng0 hlo hlt).1 hsz0) &&
      (dst + ld4 mem0 (indU32Addr src (if hasOff then off + i else i)).toUSize
        (indScatterAddr4_lt hsz0 hrng0 hlo hlt).1 hsz0 <
        src + ((if hasOff then off + idx0 else idx0) <<< 2) ||
       src + ((if hasOff then off + lim else lim) <<< 2) ≤
        dst + ld4 mem0 (indU32Addr src (if hasOff then off + i else i)).toUSize
        (indScatterAddr4_lt hsz0 hrng0 hlo hlt).1 hsz0)) = true
  · rw [Bool.and_eq_true] at hc; rw [hszEq, hld]; exact hc.1
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hchk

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
  have hchk' := hchk; unfold indU32ScatterCheck at hchk'; simp only [hlt, ↓reduceDIte] at hchk'
  by_cases hc : (indAddr1Ok mem0.size.toUInt64 (dst + ld4 mem0
      (indU32Addr src (if hasOff then off + i else i)).toUSize
      (indScatterAddr4_lt hsz0 hrng0 hlo hlt).1 hsz0) &&
      (dst + ld4 mem0 (indU32Addr src (if hasOff then off + i else i)).toUSize
        (indScatterAddr4_lt hsz0 hrng0 hlo hlt).1 hsz0 <
        src + ((if hasOff then off + idx0 else idx0) <<< 2) ||
       src + ((if hasOff then off + lim else lim) <<< 2) ≤
        dst + ld4 mem0 (indU32Addr src (if hasOff then off + i else i)).toUSize
        (indScatterAddr4_lt hsz0 hrng0 hlo hlt).1 hsz0)) = true
  · simp only [hc, ↓reduceIte] at hchk'
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    let a1 := dst + ld4 mem (indU32Addr src (if hasOff then off + i else i)).toUSize ha4 hsz
    let mem1 := st1 mem a1.toUSize imm (indAddr1Ok_lt hsz h1)
    have hsz1 : mem1.size = mem.size := Array.size_uset (indAddr1Ok_lt hsz h1)
    have ha1Lt : a1.toUSize.toNat < mem.size := indAddr1Ok_lt hsz h1
    have ha1Usz : a1.toUSize.toNat = a1.toNat := by
      have hszN := ind_memSize_toUInt64_toNat hsz
      have hltU : a1.toNat < mem.size := by
        have hlt1 : a1 < mem.size.toUInt64 := by simpa [indAddr1Ok, decide_eq_true_eq] using h1
        have : a1.toNat < mem.size.toUInt64.toNat := hlt1
        omega
      have hltUsz : a1.toNat < USize.size := by omega
      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hltUsz]
    have hdisj : a1.toNat < (src + ((if hasOff then off + idx0 else idx0) <<< 2)).toNat ∨
        (src + ((if hasOff then off + lim else lim) <<< 2)).toNat ≤ a1.toNat := by
      dsimp only [a1]; rw [hld]; exact hc.2
    have hlo1 : idx0 ≤ i + 1 := UInt64.le_iff_toNat_le.mpr (by
      have h1' : idx0.toNat ≤ i.toNat := hlo; rw [ind_u64_add1_toNat hlt]; omega)
    refine ⟨mem0, hsz0, hrng0, hlo1, hsz1.trans hszEq, hchk', fun k hk hk0 hklo hkhi => ?_⟩
    have hkm : k < mem.size := hsz1 ▸ hk
    have hget : mem1[k]'hk = mem[k]'hkm := by
      dsimp only [mem1, st1]
      change (mem.data.set a1.toUSize.toNat imm.toUInt8 ha1Lt)[k]'(by
        simp only [Array.size_set]; exact hkm) = mem.data[k]'hkm
      exact Array.getElem_set_ne ha1Lt hkm (by omega)
    exact hget.trans (hagree k hkm hk0 hklo hkhi)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hchk'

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
      have h1' : idx0.toNat ≤ i.toNat := hlo; rw [ind_u64_add1_toNat hlt]; omega)
    indU32ScatterExec hasOff idx32 src dst off idx0 lim imm (i + 1) a1 mem1
      (hsz1 ▸ hsz) (hsz1 ▸ hrng) hlo1 (indU32ScatterSafe_step hsz hlt ha4 hsafe h1)
  else (mem, lastA1)
termination_by lim.toNat - i.toNat
decreasing_by
  have h1 : i.toNat < lim.toNat := hlt
  rw [ind_u64_add1_toNat hlt]; omega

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
decreasing_by
  all_goals
    have h1 : i.toNat < lim.toNat := hnw
    rw [ind_u64_add1_toNat hnw]; omega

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
decreasing_by
  all_goals
    have h1 : i.toNat < lim.toNat := hnw
    rw [ind_u64_add1_toNat hnw]; omega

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
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h
  · exact ht hp h
  · cases h; exact ⟨rfl, rfl⟩

private theorem extDite_ok_elim {p : Prop} [Decidable p] {α : Type} {ex : α} {R : Prop}
    {hi mem hi' mem' : ByteArray} {t : p → KernelLinOut α}
    (h : (if hp : p then t hp else KernelLinOut.fallback hi mem) = .ok ex hi' mem')
    (k : ∀ hp : p, t hp = .ok ex hi' mem' → R) : R := by
  by_cases hp : p
  · rw [dite_eq_left hp] at h; exact k hp h
  · rw [dite_eq_right hp] at h; cases h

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
    refine execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => ?_
    revert h
    generalize (match d.sOff? with
      | none => some 0
      | some sOff =>
        if hsO : sOff.toNat * 8 + 7 < hi.size then some (Frame.get hi sOff hsO hhi) else none) = o
    cases o with
    | none => intro h; cases h; exact ⟨rfl, rfl⟩
    | some _ =>
      intro h
      exact execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => by cases h
  | u32Chase d =>
    unfold execIndExtHi execIndU32ChaseHi at h
    refine execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => ?_
    exact extIte_fb h fun _ h => by cases h
  | u32PathCompress d =>
    unfold execIndExtHi execIndU32PathCompressHi at h
    refine execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => ?_
    refine ite_left_ok_fb h fun _ h => execInd_fallback_ite h fun _ h => by cases h
  | u32PathCompress2 d =>
    unfold execIndExtHi execIndU32PathCompress2Hi at h
    refine execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h => ?_
    exact ite_left_ok_fb h fun _ h => execInd_fallback_ite h fun _ h => by cases h
  | u32MaxSkip d =>
    unfold execIndExtHi execIndU32MaxSkipHi at h
    refine execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => execInd_fallback_ite h fun _ h =>
      execInd_fallback_ite h fun _ h => ?_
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
    refine execInd_fallback_ite h fun hsM h => execInd_fallback_ite h fun hsI h =>
      execInd_fallback_ite h fun hsL h => execInd_fallback_ite h fun hsA h =>
      execInd_fallback_ite h fun hsV h => execInd_fallback_ite h fun hsT h =>
      execInd_fallback_ite h fun hsB h => execInd_fallback_ite h fun hsMx h => ?_
    refine extIte_fb h fun _ h => ?_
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
    refine extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h =>
      extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h =>
      extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h =>
      extDite_ok_elim h fun _ h => ?_
    revert h
    generalize (match d.sOff? with
      | none => some 0
      | some sOff =>
        if hsO : sOff.toNat * 8 + 7 < hi.size then some (Frame.get hi sOff hsO hhi) else none) = o
    cases o with
    | none => intro h; cases h
    | some _ =>
      intro h
      exact extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h => ok_exit_eq h
  | u32Chase d =>
    unfold execIndExtHi execIndU32ChaseHi at h
    refine extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h =>
      extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h => ?_
    exact extIte_ok_elim h fun _ h => ok_exit_eq h
  | u32PathCompress d =>
    unfold execIndExtHi execIndU32PathCompressHi at h
    refine extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h =>
      extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h =>
      extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h =>
      extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h =>
      extDite_ok_elim h fun _ h => ?_
    exact ite_both_ok_exit h fun _ h => extDite_ok_elim h fun _ h => ok_exit_eq h
  | u32PathCompress2 d =>
    unfold execIndExtHi execIndU32PathCompress2Hi at h
    refine extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h =>
      extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h =>
      extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h => ?_
    exact ite_both_ok_exit h fun _ h => extDite_ok_elim h fun _ h => ok_exit_eq h
  | u32MaxSkip d =>
    unfold execIndExtHi execIndU32MaxSkipHi at h
    refine extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h =>
      extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h =>
      extDite_ok_elim h fun _ h => extDite_ok_elim h fun _ h =>
      extDite_ok_elim h fun _ h => ?_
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
    refine extDite_ok_elim h fun hsM h => extDite_ok_elim h fun hsI h =>
      extDite_ok_elim h fun hsL h => extDite_ok_elim h fun hsA h =>
      extDite_ok_elim h fun hsV h => extDite_ok_elim h fun hsT h =>
      extDite_ok_elim h fun hsB h => extDite_ok_elim h fun hsMx h => ?_
    refine extIte_ok_elim h fun _ h => ?_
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

private def extM_ld4x : Option Instr → Option (Slot × Slot × Slot)
  | some (.ld4x d b i disp m) => if disp == 0 && m == 0xffffffff then some (d, b, i) else none
  | _ => none
private def extM_st4x : Option Instr → Option (Slot × Slot × Slot)
  | some (.st4x v b i disp) => if disp == 0 then some (v, b, i) else none | _ => none
private def extM_ld4 : Option Instr → Option (Slot × Slot)
  | some (.ld4 d a m) => if m == 0xffffffff then some (d, a) else none | _ => none
private def extM_st4 : Option Instr → Option (Slot × Slot)
  | some (.st4 v a) => some (v, a) | _ => none
private def extM_ld1x : Option Instr → Option (Slot × Slot × Slot)
  | some (.ld1x d b i disp m) => if disp == 0 && m == 255 then some (d, b, i) else none
  | _ => none
private def extM_st1 : Option Instr → Option (Slot × Slot)
  | some (.st1 v a) => some (v, a) | _ => none
private def extM_addM64 : Option Instr → Option (Slot × Slot × Slot)
  | some (.addM d a b m) => if m == 0xffffffffffffffff then some (d, a, b) else none | _ => none
private def extM_shlI64 (amt : UInt8) : Option Instr → Option (Slot × Slot)
  | some (.shlI d a k m) => if k == amt && m == 0xffffffffffffffff then some (d, a) else none
  | _ => none
private def extM_lshrI : Option Instr → Option (Slot × Slot × UInt8)
  | some (.lshrI d a sh) => some (d, a, sh) | _ => none
private def extM_mov : Option Instr → Option (Slot × Slot)
  | some (.mov d a) => some (d, a) | _ => none
private def extM_movI : Option Instr → Option (Slot × UInt64)
  | some (.movI d imm) => some (d, imm) | _ => none
private def extM_cmpUgt : Option Instr → Option (Slot × Slot × Slot × UInt8)
  | some (.cmp o d a b sh) =>
    if o == 4 then some (d, a, b, sh)
    else if o == 2 then some (d, b, a, sh)
    else none
  | _ => none
private def extM_select : Option Instr → Option (Slot × Slot × Slot × Slot)
  | some (.select d c a b) => some (d, c, a, b) | _ => none
private def extM_jeq : Option Instr → Option (Slot × Slot × UInt32)
  | some (.jeq a b t) => some (a, b, t) | _ => none
private def extM_jslt8 : Option Instr → Option (Slot × UInt32)
  | some (.jslt8 a t) => some (a, t) | _ => none
private def extM_jmp : Option Instr → Option UInt32
  | some (.jmp t) => some t | _ => none

/-- Match either `incjlt i lim backPc` (`idx32 = false`, 1 instr) or
`addI i i 1 0xffffffff; jult i lim backPc` (`idx32 = true`, 2 instrs). -/
public def extM_tail (slice : Array Instr) (tailOff : Nat) :
    Option (Slot × Slot × UInt32 × Bool × Nat) :=
  match slice[tailOff]? with
  | some (.incjlt sIdx sLim backPc) => some (sIdx, sLim, backPc, false, tailOff + 1)
  | some (.addI sIdxD sIdxS imm m) =>
    if imm == 1 && m == 0xffffffff then
      match slice[tailOff + 1]? with
      | some (.jult sIdxJ sLim backPc) =>
        if sIdxD == sIdxS && sIdxJ == sIdxD then some (sIdxD, sLim, backPc, true, tailOff + 2)
        else none
      | _ => none
    else none
  | _ => none

private def checkIndU32ByteScatterCore (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (st offStart : Nat)
    (sTmpPre? : Option (Slot × Slot × Slot)) : Option IndU32ByteScatterDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  extM_ld4x slice[offStart]? >>= fun (sTmp, sSrc, sIdxOrTmp) =>
  extM_addM64 slice[offStart + 1]? >>= fun (sTmp2, a1, b1) =>
  indCommArg? a1 b1 sTmp >>= fun sDst =>
  extM_movI slice[offStart + 2]? >>= fun (sVal, imm) =>
  extM_st1 slice[offStart + 3]? >>= fun (sVal3, sTmp3) =>
  extM_tail slice (offStart + 4) >>= fun (sIdx, sLim, backPc, idx32, exitOff) =>
  let offOk : Option (Option Slot) := match sTmpPre? with
    | none => if sIdxOrTmp == sIdx then some none else none
    | some (sTmp0, a0, b0) =>
      if sTmp0 == sTmp && sIdxOrTmp == sTmp then
        match indCommArg? a0 b0 sIdx with
        | some sOff => some (some sOff)
        | none => none
      else none
  offOk >>= fun sOffFinal? =>
  let slots := match sOffFinal? with
    | none => [sIdx, sLim, sSrc, sDst, sTmp, sVal]
    | some sOff => [sIdx, sLim, sSrc, sDst, sTmp, sVal, sOff]
  let ok := exitOff < slice.size && backPc.toNat == e + st &&
    (liveIn.getD exitOff #[]).size == ns &&
    sTmp2 == sTmp && sVal3 == sVal && sTmp3 == sTmp &&
    slots.all (·.toNat < ns) && indSlotsAllDistinct slots
  if ok then
    some ⟨sIdx, sLim, sSrc, sDst, sTmp, sVal, sOffFinal?, imm, idx32, st, exitOff⟩
  else none

private def checkIndU32MaxSkipCore (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (st offStart : Nat)
    (sTmpPre? : Option (Slot × Slot × Slot)) : Option IndU32MaxSkipDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  extM_ld4x slice[offStart]? >>= fun (sTmp, sArr, sIdxOrTmp) =>
  extM_jeq slice[offStart + 1]? >>= fun (ja, jb, skipPc) =>
  indCommArg? ja jb sTmp >>= fun sSkip =>
  extM_lshrI slice[offStart + 2]? >>= fun (sTmp2, sTmp2s, sh) =>
  extM_ld4x slice[offStart + 3]? >>= fun (sTmp3, sTbl, sTmp3i) =>
  extM_cmpUgt slice[offStart + 4]? >>= fun (sCmp, sTmp4, sMax, _) =>
  extM_select slice[offStart + 5]? >>= fun (sMax5, sCmp5, sTmp5, sMax5b) =>
  extM_tail slice (offStart + 6) >>= fun (sIdx, sLim, backPc, idx32, exitOff) =>
  let offOk : Option (Option Slot) := match sTmpPre? with
    | none => if sIdxOrTmp == sIdx then some none else none
    | some (sTmp0, a0, b0) =>
      if sTmp0 == sTmp && sIdxOrTmp == sTmp then
        match indCommArg? a0 b0 sIdx with
        | some sOff => some (some sOff)
        | none => none
      else none
  offOk >>= fun sOffFinal? =>
  let eLive := liveIn.getD exitOff #[]
  let slots := match sOffFinal? with
    | none => [sIdx, sLim, sArr, sSkip, sTbl, sMax, sTmp, sCmp]
    | some sOff => [sIdx, sLim, sArr, sSkip, sTbl, sMax, sTmp, sCmp, sOff]
  let ok := exitOff < slice.size && backPc.toNat == e + st &&
    skipPc.toNat == e + (offStart + 6) &&
    sTmp2 == sTmp && sTmp2s == sTmp && sTmp3 == sTmp && sTmp3i == sTmp &&
    sTmp4 == sTmp && sMax5 == sMax && sCmp5 == sCmp && sTmp5 == sTmp && sMax5b == sMax &&
    eLive.size == ns && !(eLive.getD sTmp.toNat false) && !(eLive.getD sCmp.toNat false) &&
    slots.all (·.toNat < ns) && indSlotsAllDistinct slots
  if ok then
    some ⟨sIdx, sLim, sArr, sSkip, sTbl, sMax, sTmp, sCmp, sOffFinal?, sh, idx32, st, exitOff⟩
  else none

public section

/-- Recognize `IndU32ByteScatterDesc` at `st` (with or without `sOff?`, `incjlt` or `addI32+jult`).
-/
def checkIndU32ByteScatterAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32ByteScatterDesc :=
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    match extM_addM64 slice[st]? with
    | some (sTmp0, a0, b0) =>
      match checkIndU32ByteScatterCore fn slice liveIn st (st + 1) (some (sTmp0, a0, b0)) with
      | some d => some d
      | none => checkIndU32ByteScatterCore fn slice liveIn st st none
    | none => checkIndU32ByteScatterCore fn slice liveIn st st none

/-- Recognize `IndU32ChaseDesc` at `st`. -/
def checkIndU32ChaseAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32ChaseDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 3 ≥ slice.size then none
  else
    extM_ld4x slice[st]? >>= fun (sP, sBase, sX) =>
    extM_jeq slice[st + 1]? >>= fun (ja, jb, exitPc) =>
    extM_mov slice[st + 2]? >>= fun (mD, mS) =>
    extM_jmp slice[st + 3]? >>= fun backPc =>
    if e ≤ exitPc.toNat then
      let exitOff := exitPc.toNat - e
      let jeqOk := (ja == sP && jb == sX) || (ja == sX && jb == sP)
      let slots := [sBase, sX, sP]
      if exitOff < slice.size && backPc.toNat == e + st &&
          (liveIn.getD exitOff #[]).size == ns && jeqOk && mD == sX && mS == sP &&
          slots.all (·.toNat < ns) && indSlotsAllDistinct slots then
        some ⟨sBase, sX, sP, st, exitOff⟩
      else none
    else none

/-- Recognize `IndU32PathCompressDesc` (form 1) at `st`. -/
def checkIndU32PathCompressAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32PathCompressDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 5 ≥ slice.size then none
  else
    extM_st4x slice[st]? >>= fun (sRoot, sBase, sX) =>
    extM_ld4x slice[st + 1]? >>= fun (sNext, sBase1, sP) =>
    extM_jeq slice[st + 2]? >>= fun (ja, jb, exitPc) =>
    extM_mov slice[st + 3]? >>= fun (m1D, m1S) =>
    extM_mov slice[st + 4]? >>= fun (m2D, m2S) =>
    extM_jmp slice[st + 5]? >>= fun backPc =>
    if e ≤ exitPc.toNat then
      let exitOff := exitPc.toNat - e
      let jeqOk := (ja == sNext && jb == sRoot) || (ja == sRoot && jb == sNext)
      let slots := [sBase, sRoot, sX, sP, sNext]
      if exitOff < slice.size && backPc.toNat == e + st &&
          (liveIn.getD exitOff #[]).size == ns && sBase1 == sBase && jeqOk &&
          m1D == sX && m1S == sP && m2D == sP && m2S == sNext &&
          slots.all (·.toNat < ns) && indSlotsAllDistinct slots then
        some ⟨sBase, sRoot, sX, sP, sNext, st, exitOff⟩
      else none
    else none

/-- Recognize `IndU32PathCompress2Desc` (form 2) at `st`. -/
def checkIndU32PathCompress2At (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32PathCompress2Desc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size || st + 5 ≥ slice.size then none
  else
    extM_shlI64 2 slice[st]? >>= fun (sAddr, sX) =>
    extM_addM64 slice[st + 1]? >>= fun (sAddr1, a1, b1) =>
    indCommArg? a1 b1 sAddr >>= fun sBase =>
    extM_ld4 slice[st + 2]? >>= fun (sX2, sAddr2) =>
    extM_jeq slice[st + 3]? >>= fun (ja, jb, exitPc) =>
    extM_st4 slice[st + 4]? >>= fun (sRoot, sAddr4) =>
    extM_jmp slice[st + 5]? >>= fun backPc =>
    if e ≤ exitPc.toNat then
      let exitOff := exitPc.toNat - e
      let jeqOk := (ja == sX && jb == sRoot) || (ja == sRoot && jb == sX)
      let slots := [sBase, sRoot, sX, sAddr]
      if exitOff < slice.size && backPc.toNat == e + st &&
          (liveIn.getD exitOff #[]).size == ns && sAddr1 == sAddr && sX2 == sX &&
          sAddr2 == sAddr && sAddr4 == sAddr && jeqOk &&
          slots.all (·.toNat < ns) && indSlotsAllDistinct slots then
        some ⟨sBase, sRoot, sX, sAddr, st, exitOff⟩
      else none
    else none

/-- Recognize `IndU32MaxSkipDesc` at `st`. -/
def checkIndU32MaxSkipAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32MaxSkipDesc :=
  let ns := fn.numSlots.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    match extM_addM64 slice[st]? with
    | some (sTmp0, a0, b0) =>
      match checkIndU32MaxSkipCore fn slice liveIn st (st + 1) (some (sTmp0, a0, b0)) with
      | some d => some d
      | none => checkIndU32MaxSkipCore fn slice liveIn st st none
    | none => checkIndU32MaxSkipCore fn slice liveIn st st none

/-- Recognize `IndU32MaxGuardDesc` at `st`. -/
def checkIndU32MaxGuardAt (fn : FnInfo) (slice : Array Instr) (liveIn : Array (Array Bool))
    (st : Nat) : Option IndU32MaxGuardDesc :=
  let ns := fn.numSlots.toNat; let e := fn.entry.toNat
  if ns == 0 || 65536 < ns || liveIn.size != slice.size then none
  else
    extM_ld4x slice[st]? >>= fun (sTmp, sArr, sIdx) =>
    extM_ld1x slice[st + 1]? >>= fun (sCmp, sVals, sTmp1) =>
    extM_jslt8 slice[st + 2]? >>= fun (sCmp2, negPc) =>
    extM_mov slice[st + 3]? >>= fun (sBest, sIdx3) =>
    extM_jmp slice[st + 4]? >>= fun skipPc =>
    extM_lshrI slice[st + 5]? >>= fun (sTmp5, sTmp5s, sh) =>
    extM_ld4x slice[st + 6]? >>= fun (sTmp6, sTbl, sTmp6i) =>
    extM_cmpUgt slice[st + 7]? >>= fun (sCmp7, sTmp7, sMax, _) =>
    extM_select slice[st + 8]? >>= fun (sBest8, sCmp8, sIdx8, sBest8b) =>
    extM_select slice[st + 9]? >>= fun (sMax9, sCmp9, sTmp9, sMax9b) =>
    extM_tail slice (st + 10) >>= fun (sIdxT, sLim, backPc, idx32, exitOff) =>
    let eLive := liveIn.getD exitOff #[]
    let slots := [sIdx, sLim, sArr, sVals, sTbl, sBest, sMax, sTmp, sCmp]
    let ok := exitOff < slice.size && backPc.toNat == e + st &&
      negPc.toNat == e + (st + 5) && skipPc.toNat == e + (st + 10) &&
      sTmp1 == sTmp && sCmp2 == sCmp && sIdx3 == sIdx &&
      sTmp5 == sTmp && sTmp5s == sTmp && sTmp6 == sTmp && sTmp6i == sTmp &&
      sCmp7 == sCmp && sTmp7 == sTmp && sBest8 == sBest && sCmp8 == sCmp &&
      sIdx8 == sIdx && sBest8b == sBest && sMax9 == sMax && sCmp9 == sCmp &&
      sTmp9 == sTmp && sMax9b == sMax && sIdxT == sIdx &&
      eLive.size == ns && !(eLive.getD sTmp.toNat false) && !(eLive.getD sCmp.toNat false) &&
      slots.all (·.toNat < ns) && indSlotsAllDistinct slots
    if ok then
      some ⟨sIdx, sLim, sArr, sVals, sTbl, sBest, sMax, sTmp, sCmp, sh, idx32, st, exitOff⟩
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

private theorem extBind1_elim {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    {R : Prop} (h : (x >>= f) = some y) (k : ∀ a, x = some a → f a = some y → R) : R := by
  cases x with
  | none => cases h
  | some a => exact k a rfl h

private theorem extBind2_elim {α₁ α₂ β : Type} {x : Option (α₁ × α₂)}
    {f : α₁ × α₂ → Option β} {y : β} {R : Prop} (h : (x >>= f) = some y)
    (k : ∀ a₁ a₂, x = some (a₁, a₂) → f (a₁, a₂) = some y → R) : R := by
  cases x with
  | none => cases h
  | some p => cases p with | mk a₁ a₂ => exact k a₁ a₂ rfl h

private theorem extBind3_elim {α₁ α₂ α₃ β : Type} {x : Option (α₁ × α₂ × α₃)}
    {f : α₁ × α₂ × α₃ → Option β} {y : β} {R : Prop} (h : (x >>= f) = some y)
    (k : ∀ a₁ a₂ a₃, x = some (a₁, a₂, a₃) → f (a₁, a₂, a₃) = some y → R) : R := by
  cases x with
  | none => cases h
  | some p => rcases p with ⟨a₁, a₂, a₃⟩; exact k a₁ a₂ a₃ rfl h

private theorem extBind4_elim {α₁ α₂ α₃ α₄ β : Type} {x : Option (α₁ × α₂ × α₃ × α₄)}
    {f : α₁ × α₂ × α₃ × α₄ → Option β} {y : β} {R : Prop} (h : (x >>= f) = some y)
    (k : ∀ a₁ a₂ a₃ a₄, x = some (a₁, a₂, a₃, a₄) → f (a₁, a₂, a₃, a₄) = some y → R) : R := by
  cases x with
  | none => cases h
  | some p => rcases p with ⟨a₁, a₂, a₃, a₄⟩; exact k a₁ a₂ a₃ a₄ rfl h

private theorem extBind5_elim {α₁ α₂ α₃ α₄ α₅ β : Type}
    {x : Option (α₁ × α₂ × α₃ × α₄ × α₅)}
    {f : α₁ × α₂ × α₃ × α₄ × α₅ → Option β} {y : β} {R : Prop} (h : (x >>= f) = some y)
    (k : ∀ a₁ a₂ a₃ a₄ a₅,
      x = some (a₁, a₂, a₃, a₄, a₅) → f (a₁, a₂, a₃, a₄, a₅) = some y → R) : R := by
  cases x with
  | none => cases h
  | some p => rcases p with ⟨a₁, a₂, a₃, a₄, a₅⟩; exact k a₁ a₂ a₃ a₄ a₅ rfl h

private theorem extIte_false_elim {α : Type} {c : Bool} {t : Option α} {y : α}
    (h : (if c then none else t) = some y) : c = false ∧ t = some y := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

private theorem extIte_true_elim {p : Prop} [Decidable p] {α : Type} {t : Option α} {y : α}
    (h : (if p then t else none) = some y) : p ∧ t = some y := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [ite_eq_right hp] at h; cases h

private theorem extIte_some {c : Bool} {α : Type} {x y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with
  | false => cases h
  | true => exact ⟨rfl, Option.some.inj h⟩

private theorem band_l {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true a b).mp h |>.1

private theorem band_r {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true a b).mp h |>.2

private theorem beq_r {α : Type} [BEq α] [LawfulBEq α] {x : Bool} {a b : α}
    (h : (x && (a == b)) = true) : a = b :=
  beq_iff_eq.mp (band_r h)

private theorem beq_0 {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

private theorem dec_0 {p : Prop} [Decidable p] (h : decide p = true) : p :=
  of_decide_eq_true h

private theorem none_elim {α : Type} {P : Prop} {x : α} (h : (none : Option α) = some x) : P :=
  nomatch h

private theorem extM_ld4x_eq {o : Option Instr} {d b i : Slot}
    (h : extM_ld4x o = some (d, b, i)) : o = some (.ld4x d b i 0 0xffffffff) := by
  cases o with
  | none => cases h
  | some ins =>
    cases ins <;> try exact none_elim h
    obtain ⟨hc, hq⟩ := extIte_some h
    rcases hq with ⟨⟩
    rw [beq_0 (band_l hc), beq_r hc]

private theorem extM_st4x_eq {o : Option Instr} {v b i : Slot}
    (h : extM_st4x o = some (v, b, i)) : o = some (.st4x v b i 0) := by
  cases o with
  | none => cases h
  | some ins =>
    cases ins <;> try exact none_elim h
    obtain ⟨hc, hq⟩ := extIte_some h
    rcases hq with ⟨⟩; rw [beq_0 hc]

private theorem extM_ld4_eq {o : Option Instr} {d a : Slot}
    (h : extM_ld4 o = some (d, a)) : o = some (.ld4 d a 0xffffffff) := by
  cases o with
  | none => cases h
  | some ins =>
    cases ins <;> try exact none_elim h
    obtain ⟨hc, hq⟩ := extIte_some h
    rcases hq with ⟨⟩; rw [beq_0 hc]

private theorem extM_st4_eq {o : Option Instr} {v a : Slot}
    (h : extM_st4 o = some (v, a)) : o = some (.st4 v a) := by
  cases o with
  | none => cases h
  | some ins => cases ins <;> first | (cases h; rfl) | exact none_elim h

private theorem extM_ld1x_eq {o : Option Instr} {d b i : Slot}
    (h : extM_ld1x o = some (d, b, i)) : o = some (.ld1x d b i 0 255) := by
  cases o with
  | none => cases h
  | some ins =>
    cases ins <;> try exact none_elim h
    obtain ⟨hc, hq⟩ := extIte_some h
    rcases hq with ⟨⟩; rw [beq_0 (band_l hc), beq_r hc]

private theorem extM_st1_eq {o : Option Instr} {v a : Slot}
    (h : extM_st1 o = some (v, a)) : o = some (.st1 v a) := by
  cases o with
  | none => cases h
  | some ins => cases ins <;> first | (cases h; rfl) | exact none_elim h

private theorem extM_addM64_eq {o : Option Instr} {d a b : Slot}
    (h : extM_addM64 o = some (d, a, b)) : o = some (.addM d a b 0xffffffffffffffff) := by
  cases o with
  | none => cases h
  | some ins =>
    cases ins <;> try exact none_elim h
    obtain ⟨hc, hq⟩ := extIte_some h
    rcases hq with ⟨⟩; rw [beq_0 hc]

private theorem extM_shlI64_eq {amt : UInt8} {o : Option Instr} {d a : Slot}
    (h : extM_shlI64 amt o = some (d, a)) : o = some (.shlI d a amt 0xffffffffffffffff) := by
  cases o with
  | none => cases h
  | some ins =>
    cases ins <;> try exact none_elim h
    obtain ⟨hc, hq⟩ := extIte_some h
    rcases hq with ⟨⟩; rw [beq_0 (band_l hc), beq_r hc]

private theorem extM_lshrI_eq {o : Option Instr} {d a : Slot} {sh : UInt8}
    (h : extM_lshrI o = some (d, a, sh)) : o = some (.lshrI d a sh) := by
  cases o with
  | none => cases h
  | some ins => cases ins <;> first | (cases h; rfl) | exact none_elim h

private theorem extM_mov_eq {o : Option Instr} {d a : Slot}
    (h : extM_mov o = some (d, a)) : o = some (.mov d a) := by
  cases o with
  | none => cases h
  | some ins => cases ins <;> first | (cases h; rfl) | exact none_elim h

private theorem extM_movI_eq {o : Option Instr} {d : Slot} {imm : UInt64}
    (h : extM_movI o = some (d, imm)) : o = some (.movI d imm) := by
  cases o with
  | none => cases h
  | some ins => cases ins <;> first | (cases h; rfl) | exact none_elim h

private theorem extM_cmpUgt_eq {o : Option Instr} {d a b : Slot} {sh : UInt8}
    (h : extM_cmpUgt o = some (d, a, b, sh)) :
    o = some (.cmp 4 d a b sh) ∨ o = some (.cmp 2 d b a sh) := by
  cases o with
  | none => cases h
  | some ins =>
    cases ins <;> try exact none_elim h
    rename_i op _ _ _ _
    dsimp only [extM_cmpUgt] at h
    cases h4 : (op == 4) with
    | true => rw [h4] at h; cases h; exact Or.inl (by rw [beq_0 h4])
    | false =>
      rw [h4] at h
      cases h2 : (op == 2) with
      | true => rw [h2] at h; cases h; exact Or.inr (by rw [beq_0 h2])
      | false => rw [h2] at h; cases h

private theorem extM_select_eq {o : Option Instr} {d c a b : Slot}
    (h : extM_select o = some (d, c, a, b)) : o = some (.select d c a b) := by
  cases o with
  | none => cases h
  | some ins => cases ins <;> first | (cases h; rfl) | exact none_elim h

private theorem extM_jeq_eq {o : Option Instr} {a b : Slot} {t : UInt32}
    (h : extM_jeq o = some (a, b, t)) : o = some (.jeq a b t) := by
  cases o with
  | none => cases h
  | some ins => cases ins <;> first | (cases h; rfl) | exact none_elim h

private theorem extM_jslt8_eq {o : Option Instr} {a : Slot} {t : UInt32}
    (h : extM_jslt8 o = some (a, t)) : o = some (.jslt8 a t) := by
  cases o with
  | none => cases h
  | some ins => cases ins <;> first | (cases h; rfl) | exact none_elim h

private theorem extM_jmp_eq {o : Option Instr} {t : UInt32}
    (h : extM_jmp o = some t) : o = some (.jmp t) := by
  cases o with
  | none => cases h
  | some ins => cases ins <;> first | (cases h; rfl) | exact none_elim h

public theorem extM_tail_spec {slice : Array Instr} {tailOff : Nat}
    {sIdx sLim : Slot} {backPc : UInt32} {idx32 : Bool} {exitOff : Nat}
    (h : extM_tail slice tailOff = some (sIdx, sLim, backPc, idx32, exitOff)) :
    (idx32 = false ∧ exitOff = tailOff + 1 ∧
      slice[tailOff]? = some (.incjlt sIdx sLim backPc)) ∨
    (idx32 = true ∧ exitOff = tailOff + 2 ∧
      slice[tailOff]? = some (.addI sIdx sIdx 1 0xffffffff) ∧
      slice[tailOff + 1]? = some (.jult sIdx sLim backPc)) := by
  unfold extM_tail at h
  cases h0 : slice[tailOff]? with
  | none => rw [h0] at h; cases h
  | some ins =>
    rw [h0] at h
    cases ins <;> try exact none_elim h
    · rename_i d s imm m
      dsimp only at h
      obtain ⟨himm, h⟩ := extIte_true_elim h
      cases h1 : slice[tailOff + 1]? with
      | none => rw [h1] at h; cases h
      | some ins2 =>
        rw [h1] at h
        cases ins2 <;> try exact none_elim h
        dsimp only at h
        obtain ⟨hregs, hq⟩ := extIte_some h
        rcases hq with ⟨⟩
        exact Or.inr ⟨rfl, rfl,
          by rw [beq_0 (band_l hregs), beq_0 (band_l himm), beq_r himm],
          by rw [beq_r hregs]⟩
    · cases h; exact Or.inl ⟨rfl, rfl, rfl⟩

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
  refine extBind3_elim hc fun sTmp sSrc sIdxOrTmp h0 hc =>
    extBind3_elim hc fun sTmp2 a1 b1 h1 hc =>
    extBind1_elim hc fun sDst hcomm1 hc =>
    extBind2_elim hc fun sVal imm h2 hc =>
    extBind2_elim hc fun sVal3 sTmp3 h3 hc =>
    extBind5_elim hc fun sIdx sLim backPc idx32 exitOff htail hc =>
    extBind1_elim hc fun sOffFinal? hoff hc => ?_
  dsimp only at hc
  obtain ⟨hok, hd⟩ := extIte_some hc; subst hd
  let c6 := band_l hok; let c5 := band_l c6; let c4 := band_l c5
  let c3 := band_l c4; let c2 := band_l c3; let c1 := band_l c2
  have h1' : slice[offStart + 1]? = some (.addM sTmp a1 b1 0xffffffffffffffff) := by
    rw [beq_r c3] at h1; exact extM_addM64_eq h1
  have h3' : slice[offStart + 3]? = some (.st1 sVal sTmp) := by
    rw [beq_r c4, beq_r c5] at h3; exact extM_st1_eq h3
  refine ⟨offStart, a1, b1, backPc, rfl, dec_0 (band_l c1), beq_r c1, beq_r c2, h1', hcomm1,
    extM_movI_eq h2, h3', htail, ?_⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨sTmp0, a0, b0, rfl, rfl, hst0⟩
  · dsimp only at hoff
    obtain ⟨hiEq, hfn⟩ := extIte_some hoff; subst hfn
    rw [beq_0 hiEq] at h0
    exact Or.inl ⟨rfl, rfl, extM_ld4x_eq h0, band_r c6, band_r hok⟩
  · dsimp only at hoff
    obtain ⟨hteq, hoff⟩ := extIte_true_elim hoff
    cases hcm : indCommArg? a0 b0 sIdx with
    | none => rw [hcm] at hoff; cases hoff
    | some sOff =>
      rw [hcm] at hoff; cases hoff
      rw [beq_0 (band_l hteq)] at hst0; rw [beq_r hteq] at h0
      exact Or.inr ⟨sOff, a0, b0, rfl, rfl, hst0, hcm, extM_ld4x_eq h0, band_r c6, band_r hok⟩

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
  obtain ⟨_, h⟩ := extIte_false_elim h
  cases h0 : extM_addM64 slice[st]? with
  | none => rw [h0] at h; exact checkIndU32ByteScatterCore_spec h (Or.inl ⟨rfl, rfl⟩)
  | some p =>
    rw [h0] at h; rcases p with ⟨sTmp0, a0, b0⟩; dsimp only at h
    cases hd' : checkIndU32ByteScatterCore fn slice liveIn st (st + 1) (some (sTmp0, a0, b0)) with
    | some d' =>
      rw [hd'] at h; cases h
      exact checkIndU32ByteScatterCore_spec hd'
        (Or.inr ⟨sTmp0, a0, b0, rfl, rfl, extM_addM64_eq h0⟩)
    | none => rw [hd'] at h; exact checkIndU32ByteScatterCore_spec h (Or.inl ⟨rfl, rfl⟩)

private theorem pre_bound_lt {a b c : Bool} {st k sz : Nat}
    (h : ((a || b || c) || decide (st + k ≥ sz)) = false) : st + k < sz := by
  have h1 := (Bool.or_eq_false_iff.mp h).2
  exact Nat.lt_of_not_ge (of_decide_eq_false h1)

private theorem jeq_or_eq {ja jb x y : Slot}
    (h : ((ja == x && jb == y) || (ja == y && jb == x)) = true) :
    (ja = x ∧ jb = y) ∨ (ja = y ∧ jb = x) := by
  rcases (Bool.or_eq_true _ _).mp h with h1 | h2
  · exact Or.inl ⟨beq_0 (band_l h1), beq_r h1⟩
  · exact Or.inr ⟨beq_0 (band_l h2), beq_r h2⟩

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
  unfold checkIndU32ChaseAt at h; dsimp (config := { zeta := false }) only at h
  obtain ⟨hpre, h⟩ := extIte_false_elim h
  have hst3 := pre_bound_lt hpre
  refine extBind3_elim h fun sP sBase sX h0 h =>
    extBind3_elim h fun ja jb exitPc h1 h =>
    extBind2_elim h fun mD mS h2 h =>
    extBind1_elim h fun backPc h3 h => ?_
  dsimp (config := { zeta := false }) only at h
  obtain ⟨hge, h⟩ := extIte_true_elim h
  dsimp only at h
  obtain ⟨hok, hd⟩ := extIte_some h; subst hd
  let c6 := band_l hok; let c5 := band_l c6; let c4 := band_l c5
  let c3 := band_l c4; let c2 := band_l c3; let c1 := band_l c2
  have h2' : slice[st + 2]? = some (.mov sX sP) := by
    rw [beq_r c4, beq_r c5] at h2; exact extM_mov_eq h2
  exact ⟨ja, jb, exitPc, backPc, rfl, hst3, dec_0 (band_l c1), (Nat.add_sub_of_le hge).symm,
    beq_r c1, beq_r c2, jeq_or_eq (band_r c3), extM_ld4x_eq h0, extM_jeq_eq h1, h2',
    extM_jmp_eq h3, band_r c6, band_r hok⟩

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
  unfold checkIndU32PathCompressAt at h; dsimp (config := { zeta := false }) only at h
  obtain ⟨hpre, h⟩ := extIte_false_elim h
  have hst5 := pre_bound_lt hpre
  refine extBind3_elim h fun sRoot sBase sX h0 h =>
    extBind3_elim h fun sNext sBase1 sP h1 h =>
    extBind3_elim h fun ja jb exitPc h2 h =>
    extBind2_elim h fun m1D m1S h3 h =>
    extBind2_elim h fun m2D m2S h4 h =>
    extBind1_elim h fun backPc h5 h => ?_
  dsimp (config := { zeta := false }) only at h
  obtain ⟨hge, h⟩ := extIte_true_elim h
  dsimp only at h
  obtain ⟨hok, hd⟩ := extIte_some h; subst hd
  let c9 := band_l hok; let c8 := band_l c9; let c7 := band_l c8
  let c6 := band_l c7; let c5 := band_l c6; let c4 := band_l c5
  let c3 := band_l c4; let c2 := band_l c3; let c1 := band_l c2
  have h1' : slice[st + 1]? = some (.ld4x sNext sBase sP 0 0xffffffff) := by
    rw [beq_r c3] at h1; exact extM_ld4x_eq h1
  have h3' : slice[st + 3]? = some (.mov sX sP) := by
    rw [beq_r c5, beq_r c6] at h3; exact extM_mov_eq h3
  have h4' : slice[st + 4]? = some (.mov sP sNext) := by
    rw [beq_r c7, beq_r c8] at h4; exact extM_mov_eq h4
  exact ⟨ja, jb, exitPc, backPc, rfl, hst5, dec_0 (band_l c1), (Nat.add_sub_of_le hge).symm,
    beq_r c1, beq_r c2, jeq_or_eq (band_r c4), extM_st4x_eq h0, h1', extM_jeq_eq h2, h3', h4',
    extM_jmp_eq h5, band_r c9, band_r hok⟩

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
  unfold checkIndU32PathCompress2At at h; dsimp (config := { zeta := false }) only at h
  obtain ⟨hpre, h⟩ := extIte_false_elim h
  have hst5 := pre_bound_lt hpre
  refine extBind2_elim h fun sAddr sX h0 h =>
    extBind3_elim h fun sAddr1 a1 b1 h1 h =>
    extBind1_elim h fun sBase hcm h =>
    extBind2_elim h fun sX2 sAddr2 h2 h =>
    extBind3_elim h fun ja jb exitPc h3 h =>
    extBind2_elim h fun sRoot sAddr4 h4 h =>
    extBind1_elim h fun backPc h5 h => ?_
  dsimp (config := { zeta := false }) only at h
  obtain ⟨hge, h⟩ := extIte_true_elim h
  dsimp only at h
  obtain ⟨hok, hd⟩ := extIte_some h; subst hd
  let c8 := band_l hok; let c7 := band_l c8; let c6 := band_l c7
  let c5 := band_l c6; let c4 := band_l c5; let c3 := band_l c4
  let c2 := band_l c3; let c1 := band_l c2
  have h1' : slice[st + 1]? = some (.addM sAddr a1 b1 0xffffffffffffffff) := by
    rw [beq_r c3] at h1; exact extM_addM64_eq h1
  have h2' : slice[st + 2]? = some (.ld4 sX sAddr 0xffffffff) := by
    rw [beq_r c4, beq_r c5] at h2; exact extM_ld4_eq h2
  have h4' : slice[st + 4]? = some (.st4 sRoot sAddr) := by
    rw [beq_r c6] at h4; exact extM_st4_eq h4
  exact ⟨a1, b1, ja, jb, exitPc, backPc, rfl, hst5, dec_0 (band_l c1),
    (Nat.add_sub_of_le hge).symm,
    beq_r c1, beq_r c2, hcm, jeq_or_eq (band_r c7), extM_shlI64_eq h0, h1', h2',
    extM_jeq_eq h3, h4', extM_jmp_eq h5, band_r c8, band_r hok⟩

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
  refine extBind3_elim hc fun sTmp sArr sIdxOrTmp h0 hc =>
    extBind3_elim hc fun ja jb skipPc h1 hc =>
    extBind1_elim hc fun sSkip hcm1 hc =>
    extBind3_elim hc fun sTmp2 sTmp2s sh h2 hc =>
    extBind3_elim hc fun sTmp3 sTbl sTmp3i h3 hc =>
    extBind4_elim hc fun sCmp sTmp4 sMax shCmp h4 hc =>
    extBind4_elim hc fun sMax5 sCmp5 sTmp5 sMax5b h5 hc =>
    extBind5_elim hc fun sIdx sLim backPc idx32 exitOff htail hc =>
    extBind1_elim hc fun sOffFinal? hoff hc => ?_
  dsimp only at hc
  obtain ⟨hok, hd⟩ := extIte_some hc; subst hd
  let c15 := band_l hok; let c14 := band_l c15; let c13 := band_l c14
  let c12 := band_l c13; let c11 := band_l c12; let c10 := band_l c11
  let c9 := band_l c10; let c8 := band_l c9; let c7 := band_l c8
  let c6 := band_l c7; let c5 := band_l c6; let c4 := band_l c5
  let c3 := band_l c4; let c2 := band_l c3; let c1 := band_l c2
  have h2' : slice[offStart + 2]? = some (.lshrI sTmp sTmp sh) := by
    rw [beq_r c3, beq_r c4] at h2; exact extM_lshrI_eq h2
  have h3' : slice[offStart + 3]? = some (.ld4x sTmp sTbl sTmp 0 0xffffffff) := by
    rw [beq_r c5, beq_r c6] at h3; exact extM_ld4x_eq h3
  have h4' := by rw [beq_r c7] at h4; exact extM_cmpUgt_eq h4
  have h5' : slice[offStart + 5]? = some (.select sMax sCmp sTmp sMax) := by
    rw [beq_r c8, beq_r c9, beq_r c10, beq_r c11] at h5; exact extM_select_eq h5
  refine ⟨offStart, ja, jb, shCmp, skipPc, backPc, rfl, dec_0 (band_l c1), beq_r c1, beq_r c2,
    hcm1, extM_jeq_eq h1, h2', h3', h4', h5', htail, beq_r c12,
    Bool.and_eq_true _ _ |>.mpr ⟨band_r c13, band_r c14⟩, ?_⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨sTmp0, a0, b0, rfl, rfl, hst0⟩
  · dsimp only at hoff
    obtain ⟨hiEq, hfn⟩ := extIte_some hoff; subst hfn
    rw [beq_0 hiEq] at h0
    exact Or.inl ⟨rfl, rfl, extM_ld4x_eq h0, band_r c15, band_r hok⟩
  · dsimp only at hoff
    obtain ⟨hteq, hoff⟩ := extIte_true_elim hoff
    cases hcm : indCommArg? a0 b0 sIdx with
    | none => rw [hcm] at hoff; cases hoff
    | some sOff =>
      rw [hcm] at hoff; cases hoff
      rw [beq_0 (band_l hteq)] at hst0; rw [beq_r hteq] at h0
      exact Or.inr ⟨sOff, a0, b0, rfl, rfl, hst0, hcm, extM_ld4x_eq h0, band_r c15, band_r hok⟩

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
  obtain ⟨_, h⟩ := extIte_false_elim h
  cases h0 : extM_addM64 slice[st]? with
  | none => rw [h0] at h; exact checkIndU32MaxSkipCore_spec h (Or.inl ⟨rfl, rfl⟩)
  | some p =>
    rw [h0] at h; rcases p with ⟨sTmp0, a0, b0⟩; dsimp only at h
    cases hd' : checkIndU32MaxSkipCore fn slice liveIn st (st + 1) (some (sTmp0, a0, b0)) with
    | some d' =>
      rw [hd'] at h; cases h
      exact checkIndU32MaxSkipCore_spec hd'
        (Or.inr ⟨sTmp0, a0, b0, rfl, rfl, extM_addM64_eq h0⟩)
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
  unfold checkIndU32MaxGuardAt at h; dsimp (config := { zeta := false }) only at h
  obtain ⟨_, h⟩ := extIte_false_elim h
  refine extBind3_elim h fun sTmp sArr sIdx h0 h =>
    extBind3_elim h fun sCmp sVals sTmp1 h1 h =>
    extBind2_elim h fun sCmp2 negPc h2 h =>
    extBind2_elim h fun sBest sIdx3 h3 h =>
    extBind1_elim h fun skipPc h4 h =>
    extBind3_elim h fun sTmp5 sTmp5s sh h5 h =>
    extBind3_elim h fun sTmp6 sTbl sTmp6i h6 h =>
    extBind4_elim h fun sCmp7 sTmp7 sMax shCmp h7 h =>
    extBind4_elim h fun sBest8 sCmp8 sIdx8 sBest8b h8 h =>
    extBind4_elim h fun sMax9 sCmp9 sTmp9 sMax9b h9 h =>
    extBind5_elim h fun sIdxT sLim backPc idx32 exitOff htail h => ?_
  dsimp only at h
  obtain ⟨hok, hd⟩ := extIte_some h; subst hd
  let c25 := band_l hok; let c24 := band_l c25; let c23 := band_l c24
  let c22 := band_l c23; let c21 := band_l c22; let c20 := band_l c21
  let c19 := band_l c20; let c18 := band_l c19; let c17 := band_l c18
  let c16 := band_l c17; let c15 := band_l c16; let c14 := band_l c15
  let c13 := band_l c14; let c12 := band_l c13; let c11 := band_l c12
  let c10 := band_l c11; let c9 := band_l c10; let c8 := band_l c9
  let c7 := band_l c8; let c6 := band_l c7; let c5 := band_l c6
  let c4 := band_l c5; let c3 := band_l c4; let c2 := band_l c3; let c1 := band_l c2
  have h1' : slice[st + 1]? = some (.ld1x sCmp sVals sTmp 0 255) := by
    rw [beq_r c4] at h1; exact extM_ld1x_eq h1
  have h2' : slice[st + 2]? = some (.jslt8 sCmp negPc) := by
    rw [beq_r c5] at h2; exact extM_jslt8_eq h2
  have h3' : slice[st + 3]? = some (.mov sBest sIdx) := by
    rw [beq_r c6] at h3; exact extM_mov_eq h3
  have h5' : slice[st + 5]? = some (.lshrI sTmp sTmp sh) := by
    rw [beq_r c7, beq_r c8] at h5; exact extM_lshrI_eq h5
  have h6' : slice[st + 6]? = some (.ld4x sTmp sTbl sTmp 0 0xffffffff) := by
    rw [beq_r c9, beq_r c10] at h6; exact extM_ld4x_eq h6
  have h7' := by rw [beq_r c11, beq_r c12] at h7; exact extM_cmpUgt_eq h7
  have h8' : slice[st + 8]? = some (.select sBest sCmp sIdx sBest) := by
    rw [beq_r c13, beq_r c14, beq_r c15, beq_r c16] at h8; exact extM_select_eq h8
  have h9' : slice[st + 9]? = some (.select sMax sCmp sTmp sMax) := by
    rw [beq_r c17, beq_r c18, beq_r c19, beq_r c20] at h9; exact extM_select_eq h9
  have htail' : extM_tail slice (st + 10) = some (sIdx, sLim, backPc, idx32, exitOff) := by
    rw [beq_r c21] at htail; exact htail
  exact ⟨shCmp, negPc, skipPc, backPc, rfl, dec_0 (band_l c1), beq_r c1, beq_r c2, beq_r c3,
    extM_ld4x_eq h0, h1', h2', h3', extM_jmp_eq h4, h5', h6', h7', h8', h9', htail', beq_r c22,
    Bool.and_eq_true _ _ |>.mpr ⟨band_r c23, band_r c24⟩, band_r c25, band_r hok⟩

end LeanQbe.T.FastInterp
