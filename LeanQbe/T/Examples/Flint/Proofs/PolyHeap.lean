/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.Poly
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
import Init.Omega

/-!
# Reusable FrameCalc Heap, Arena, & Monotonicity Lemmas (`Flint/Proofs/PolyHeap.lean`)

Provides pool-extension monotonicity (`PoolState.Extends`), arena-extension reflexivity/transitivity
(`ArenaState.Extends`), `BigIntListDenotes` indexing & monotonicity, and unpack/repack helpers for
`FlintArenaAt`, `FlintPolyCtxAt`, `FmpzPolyRawAt`, `FmpzPolyAt`, `FmpqPolyRawAt`, `FmpqPolyAt`,
`FmpqMatAt`, `FmpzMpolyAt`, and `FmpzMpolyQAt`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC

/-! ## 1. `ArenaState` & `BigIntListDenotes` Lemmas -/

public theorem ArenaState.Extends.refl (ar : ArenaState) : ar.Extends ar :=
  ⟨rfl, rfl, Nat.le_refl _⟩

public theorem ArenaState.Extends.trans {a b c : ArenaState}
    (h1 : a.Extends b) (h2 : b.Extends c) : a.Extends c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, Nat.le_trans h1.2.2 h2.2.2⟩

public theorem BigIntListDenotes.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {hs : List (BitVec 64)} {zs : List Int},
      BigIntListDenotes st hs zs → BigIntListDenotes st' hs zs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, rest⟩ => ⟨BigInt.Denotes.mono hExt h, BigIntListDenotes.mono hExt rest⟩

public theorem BigIntListDenotes.length_eq :
    ∀ {st : PoolState} {hs : List (BitVec 64)} {zs : List Int},
      BigIntListDenotes st hs zs → hs.length = zs.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, ⟨_, rest⟩ => by
    simp only [List.length_cons, BigIntListDenotes.length_eq rest]

public theorem BigIntListDenotes.getElem {st : PoolState} :
    ∀ {hs : List (BitVec 64)} {zs : List Int},
      BigIntListDenotes st hs zs →
      ∀ (i : Nat) (h1 : i < hs.length) (h2 : i < zs.length),
        BigInt.Denotes st (hs[i]'h1) (zs[i]'h2)
  | [], [], _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, ⟨h0, _rest⟩, 0, _, _ => h0
  | _ :: _, _ :: _, ⟨_, rest⟩, i + 1, h1, h2 =>
    BigIntListDenotes.getElem rest i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

public theorem BigIntListDenotes.take {st : PoolState} :
    ∀ {hs : List (BitVec 64)} {zs : List Int} (n : Nat),
      BigIntListDenotes st hs zs → BigIntListDenotes st (hs.take n) (zs.take n)
  | [], [], _, _ => by simp [BigIntListDenotes]
  | _ :: _, _ :: _, 0, _ => trivial
  | _ :: _, _ :: _, n + 1, ⟨h, rest⟩ => ⟨h, BigIntListDenotes.take n rest⟩

public theorem BigIntListDenotes.append {st : PoolState} :
    ∀ {h1 h2 : List (BitVec 64)} {z1 z2 : List Int},
      BigIntListDenotes st h1 z1 → BigIntListDenotes st h2 z2 →
      BigIntListDenotes st (h1 ++ h2) (z1 ++ z2)
  | [], _, [], _, _, h2 => h2
  | _ :: _, _, _ :: _, _, ⟨h, r⟩, h2 => ⟨h, BigIntListDenotes.append r h2⟩

public theorem BigIntListDenotes.of_getElem {st : PoolState} :
    ∀ {hs : List (BitVec 64)} {zs : List Int},
      hs.length = zs.length →
      (∀ (i : Nat) (h1 : i < hs.length) (h2 : i < zs.length),
        BigInt.Denotes st (hs[i]'h1) (zs[i]'h2)) →
      BigIntListDenotes st hs zs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hl, hall =>
    ⟨hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _),
     BigIntListDenotes.of_getElem (Nat.succ.inj hl) fun i h1 h2 =>
       hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩

/-! ## 2. Pool-Extension Monotonicity for All FLINT Heap Predicates -/

public theorem BigRatArrayAt.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {qs : List Rat} {m : Mem 64},
      BigRatArrayAt st p qs m → BigRatArrayAt st' p qs m
  | _, [], _, hm => hm
  | _, _ :: _, _, hm => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, BigRat.At.mono hExt h1,
      BigRatArrayAt.mono hExt h2⟩

public theorem FmpzPolyRawAt.mono {st st' : PoolState} {p : BitVec 64} {cs : FmpzPoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpzPolyRawAt st p cs m) :
    FmpzPolyRawAt st' p cs m := by
  rcases hm with ⟨cPtr, hs, tail, hlen, hlt, hden, hmem⟩
  exact ⟨cPtr, hs, tail, hlen, hlt, BigIntListDenotes.mono hExt hden, hmem⟩

public theorem FmpzPolyAt.mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpzPolyAt st p P m) :
    FmpzPolyAt st' p P m :=
  ⟨hm.1, FmpzPolyRawAt.mono hExt hm.2⟩

public theorem FmpzPolyAt.mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st') (hm : (FmpzPolyAt st p P ⋆ R) m) :
    (FmpzPolyAt st' p P ⋆ R) m :=
  sep_mono (P' := FmpzPolyAt st' p P) (fun _ h => FmpzPolyAt.mono hExt h) hm

public theorem FmpqPolyRawAt.mono {st st' : PoolState} {p : BitVec 64} {cs : FmpzPoly} {den : Int}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpqPolyRawAt st p cs den m) :
    FmpqPolyRawAt st' p cs den m := by
  rcases hm with ⟨cPtr, hd, hs, tail, hdnz, hlen, hlt, hden, hdd, hmem⟩
  exact ⟨cPtr, hd, hs, tail, hdnz, hlen, hlt,
    BigIntListDenotes.mono hExt hden, BigInt.Denotes.mono hExt hdd, hmem⟩

public theorem FmpqPolyAt.mono {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpqPolyAt st p P m) :
    FmpqPolyAt st' p P m := by
  rcases hm with ⟨cs, den, hdpos, hnorm, hz, hgcd, hP, hraw⟩
  exact ⟨cs, den, hdpos, hnorm, hz, hgcd, hP, FmpqPolyRawAt.mono hExt hraw⟩

public theorem FmpqPolyAt.mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st') (hm : (FmpqPolyAt st p P ⋆ R) m) :
    (FmpqPolyAt st' p P ⋆ R) m :=
  sep_mono (P' := FmpqPolyAt st' p P) (fun _ h => FmpqPolyAt.mono hExt h) hm

public theorem FmpqMatAt.mono {st st' : PoolState} {p : BitVec 64} {M : FmpqMat}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpqMatAt st p M m) :
    FmpqMatAt st' p M m := by
  rcases hm with ⟨ePtr, hwf, hlt, hmem⟩
  refine ⟨ePtr, hwf, hlt, ?_⟩
  have h1 : (BigRatArrayAt st ePtr M.entries ⋆
      (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 M.rows) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 M.cols))) m := by framecalc using hmem
  have h2 := sep_mono (P' := BigRatArrayAt st' ePtr M.entries)
    (fun _ h => BigRatArrayAt.mono hExt h) h1
  framecalc using h2

public theorem FmpzMpolyAt.mono {st st' : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpzMpolyAt st p P m) :
    FmpzMpolyAt st' p P m := by
  rcases hm with ⟨cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hlen, hlt, het, hden, hmem⟩
  exact ⟨cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hlen, hlt, het,
    BigIntListDenotes.mono hExt hden, hmem⟩

public theorem FmpzMpolyAt.mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st') (hm : (FmpzMpolyAt st p P ⋆ R) m) :
    (FmpzMpolyAt st' p P ⋆ R) m :=
  sep_mono (P' := FmpzMpolyAt st' p P) (fun _ h => FmpzMpolyAt.mono hExt h) hm

public theorem FmpzMpolyQAt.mono {st st' : PoolState} {p : BitVec 64} {Q : FmpzMpolyQ}
    {m : Mem 64} (hExt : st.Extends st') (hm : FmpzMpolyQAt st p Q m) :
    FmpzMpolyQAt st' p Q m := by
  rcases hm with ⟨hcan, hmem⟩
  refine ⟨hcan, ?_⟩
  have h1 := FmpzMpolyAt.mono_sep hExt hmem
  have h2 : (FmpzMpolyAt st (p + 40#64) Q.den ⋆ FmpzMpolyAt st' p Q.num) m := by
    framecalc using h1
  have h3 := FmpzMpolyAt.mono_sep hExt h2
  framecalc using h3

/-! ## 3. Slot Weakening & Context Unpack/Repack Helpers -/

public theorem fmpzPolyRawAt_to_slot {st : PoolState} {p : BitVec 64} {cs : FmpzPoly}
    {m : Mem 64} (hm : FmpzPolyRawAt st p cs m) : FmpzPolySlot p m := by
  rcases hm with ⟨cPtr, hs, tail, hlen, hlt, _, hmem⟩
  refine ⟨cPtr, BitVec.ofNat 64 cs.length, hs ++ tail, by simp [hlt], ?_⟩
  simpa [List.length_append] using hmem

public theorem fmpzPolyEmptySlot_to_slot {p : BitVec 64} {m : Mem 64}
    (hm : FmpzPolyEmptySlot p m) : FmpzPolySlot p m := by
  rcases hm with ⟨cPtr, hmem⟩
  refine ⟨cPtr, 0#64, [], by decide, ?_⟩
  have h1 : (cell64 p cPtr ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆ emp) m := by
    framecalc using hmem
  simpa [array64] using h1

public theorem flintPolyCtx_unpack {ctxPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ R) m) :
    ∃ poolPtr arenaPtr : BitVec 64,
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
       BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨poolPtr, arenaPtr, hm1⟩, hm2⟩
  refine ⟨poolPtr, arenaPtr, ?_⟩
  have h12 : ((cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  framecalc using h12

public theorem flintPolyCtx_repack {ctxPtr poolPtr arenaPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ R) m) :
    (FlintPolyCtxAt ctxPtr st ar ⋆ R) m := by
  have h1 : ((cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar) ⋆ R) m := by framecalc using hm
  rcases sep_iff.mp h1 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨poolPtr, arenaPtr, hm1⟩, hm2⟩

end LeanQbe.T.Examples.Flint.Proofs
