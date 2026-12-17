/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeMpolyBase
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.CaSoundness
import LeanQbe.T.Examples.Flint.Proofs.CaMath
import LeanQbe.T.Examples.Flint.Proofs.CaHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Calcium Dependency Bridges for `fmpz_mpoly` Arithmetic (`Proofs/CaDepsBridgeMpolyAddSub.lean`)

Discharges the binary `Reads`-mode `fmpz_mpoly_*` contracts (`<= std3`, `0` `sorry`,
`set_option framecalc.check true`):
* `fmpz_mpoly_addsub_reads_wp`, `fmpz_mpoly_add_ca_wp`, `fmpz_mpoly_sub_ca_wp`
* `fmpz_mpoly_mul_reads_wp`, `fmpz_mpoly_mul_ca_wp`
* `fmpz_mpoly_divexact_reads_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p v rv : BitVec 64} (h : storeOk m i64 p ∧ Q (rv, ()) (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) (.ret (Arg.imm rv, ()))) m :=
  ⟨h.1, by fsteps_straight; exact h.2⟩

private theorem cas_bv64_lt56 {n : Nat} (h : n < 2 ^ 56) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

private theorem cas_row_le {i m nv : Nat} (h : i < m) : i * nv + nv ≤ m * nv := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right nv h

private theorem cas_row_ptr {e idx : BitVec 64} {m nv : Nat}
    (hnv : (BitVec.ofNat 64 nv).toNat = nv) (hi : idx.toNat < m) (hb : 4 * (m * nv) < 2 ^ 64) :
    e + idx * BitVec.ofNat 64 nv * 4#64 = e + BitVec.ofNat 64 (4 * (idx.toNat * nv)) := by
  have h4 : 4 * (idx.toNat * nv) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right nv (Nat.le_of_lt hi))) hb
  have h1 : idx.toNat * nv < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) h4
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hnv, show (4#64 : BitVec 64).toNat = 4 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mul_comm _ 4, Nat.mod_eq_of_lt h4]

private theorem cas_out_lt {ia ib out la lb cap : Nat} (h1 : out ≤ ia + ib)
    (h2 : ia < la ∧ ib ≤ lb ∨ ia ≤ la ∧ ib < lb) (hcap : la + lb ≤ cap) : out < cap :=
  Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le
    (h2.elim (fun ⟨a, b⟩ => Nat.add_lt_add_of_lt_of_le a b)
      (fun ⟨a, b⟩ => Nat.add_lt_add_of_le_of_lt a b)) hcap)

private theorem cas_sub_dec {n i : Nat} (h : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self i)

private theorem cas_sub_eq_add_neg1_mul (x y : Int) : x - y = x + (-1) * y := by grind

private theorem cas_neg1_mul (y : Int) : (-1 : Int) * y = -y := by rw [Int.neg_mul, Int.one_mul]

private theorem cas_sgn_mul_ne_zero (isSub : BitVec 64) {c : Int} (hc : c ≠ 0) :
    (if isSub = 0#64 then (1 : Int) else -1) * c ≠ 0 := by
  by_cases h : isSub = 0#64 <;> simp only [h, ↓reduceIte] <;> grind

private theorem cas_cf_take_b {o a s c b rhs : Int} {p : Prop} [Decidable p]
    (h : o + a + (s * (if p then c else 0) + s * b) = rhs) :
    (o + if p then s * c else 0) + a + s * b = rhs := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h ⊢ <;> grind

private theorem cas_cf_eq_zero {o ca a s cb b rhs : Int} {p : Prop} [Decidable p]
    (h0 : ca + s * cb = 0)
    (h : o + ((if p then ca else 0) + a) + (s * (if p then cb else 0) + s * b) = rhs) :
    o + a + s * b = rhs := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h <;> grind

private theorem cas_cf_eq_nz {o ca a s cb b rhs : Int} {p : Prop} [Decidable p]
    (h : o + ((if p then ca else 0) + a) + (s * (if p then cb else 0) + s * b) = rhs) :
    (o + if p then ca + s * cb else 0) + a + s * b = rhs := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h ⊢ <;> grind

@[expose] public section

/-! ## 1. `Reads`-Mode Binary Arithmetic Contracts -/

/-- Exact `Reads`-mode contract for `fmpz_mpoly_addsub` (`A.nvars < 2 ^ 64`). -/
def fmpzMpolyAddsubReadsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, res, a, b, isSub, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars < 2 ^ 64 ∧ A.nvars = B.nvars ∧
      (CaPolyCtxPtrs ctx pool arena st ar ⋆
       WithDom (if res = a then FmpzMpolyAt st res A else FmpzMpolySlot res) dRes ⋆
       (fun mR => (res ≠ a → FmpzMpolyReads st mR a A) ∧ FmpzMpolyReads st mR b B ∧ R mR)) m ∧
      let Res := if isSub = 0#64 then mpolyAdd A B else mpolySub A B
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
          WithDom (FmpzMpolyAt st' res Res) dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
          WithDom (FmpzMpolySlot res) dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- `CaDeps.fmpzMpolyBinSpec` strengthened with `A.nvars < 2 ^ 64`. -/
def fmpzMpolyBinCaSpec (op : CComplex → CComplex → CComplex) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (ctx, res, a, b, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars < 2 ^ 64 ∧ A.nvars = B.nvars ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆
       WithDom (if res = a then FmpzMpolyAt st res A else FmpzMpolySlot res) dRes ⋆
       (fun mR => (res ≠ a → FmpzMpolyReads st mR a A) ∧ FmpzMpolyReads st mR b B ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (resP : FmpzMpoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 → resP.nvars = A.nvars →
          (∀ v, evalMpolyC resP v = op (evalMpolyC A v) (evalMpolyC B v)) →
          (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ WithDom (FmpzMpolyAt st' res resP) dRes' ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ WithDom (FmpzMpolySlot res) dRes' ⋆ R) m' →
          Q (0#64, ()) m')

def fmpzMpolyAddCaSpec := fmpzMpolyBinCaSpec CComplex.cAdd
def fmpzMpolySubCaSpec := fmpzMpolyBinCaSpec CComplex.cSub
def fmpzMpolyMulCaSpec := fmpzMpolyBinCaSpec CComplex.cMul

/-- Exact `Reads`-mode contract for `fmpz_mpoly_mul` (`A.nvars < 2 ^ 64`). -/
def fmpzMpolyMulReadsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctx, res, a, b, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars < 2 ^ 64 ∧ A.nvars = B.nvars ∧
      (CaPolyCtxPtrs ctx pool arena st ar ⋆
       WithDom (if res = a then FmpzMpolyAt st res A else FmpzMpolySlot res) dRes ⋆
       (fun mR => (res ≠ a → FmpzMpolyReads st mR a A) ∧ FmpzMpolyReads st mR b B ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
          WithDom (FmpzMpolyAt st' res (mpolyMul A B)) dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
          WithDom (FmpzMpolySlot res) dRes' ⋆ R) m' → Q (0#64, ()) m')

/-- Exact `Reads`-mode contract for `fmpz_mpoly_divexact` (`q` disjoint from read-only `a, b`). -/
def fmpzMpolyDivexactReadsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctx, qPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly)
      (dQ : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars < 2 ^ 64 ∧ A.nvars = B.nvars ∧
      (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot qPtr) dQ ⋆
       (fun mR => FmpzMpolyReads st mR aPtr A ∧ FmpzMpolyReads st mR bPtr B ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (Qp : FmpzMpoly)
        (dQ' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dQ dQ' →
        (rc = 1#64 → Qp.nvars = A.nvars → mpolyMul Qp B = A →
          (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
           WithDom (FmpzMpolyAt st' qPtr Qp) dQ' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
          WithDom (FmpzMpolySlot qPtr) dQ' ⋆ R) m' → Q (0#64, ()) m')

end

public section

/-! ## 2. Shared `Reads` Setup, Row-Copy, Temp-Fail & Writeback Combinators -/

theorem fmpzMpolyAt_to_atCap_a {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {m : Mem 64} (hnvLt : P.nvars < 2 ^ 64) (h : FmpzMpolyAt st p P m) :
    ∃ al, FmpzMpolyAtCap st p P al m := by
  rcases h with ⟨cPtr, ePtr, hs, cTail, eTail, hcan, hu32, hlen, hlt, het, hden, hm⟩
  exact ⟨hs.length + cTail.length, hcan, cPtr, ePtr, hs, cTail, eTail,
    fun t ht => (hcan.1 t ht).2, hu32, hnvLt, hlen, rfl, hlt, het, hden, hm⟩

theorem fmpzMpolyAt_withDom_to_cap_a {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} (hnvLt : P.nvars < 2 ^ 64)
    (hm : (WithDom (FmpzMpolyAt st p P) d ⋆ R) m) :
    ∃ al, (WithDom (FmpzMpolyAtCap st p P al) d ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAt, hdom⟩, hR⟩
  obtain ⟨al, hCap⟩ := fmpzMpolyAt_to_atCap_a hnvLt hAt
  exact ⟨al, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hCap, hdom⟩, hR⟩⟩

private theorem fmpzMpolySlot_to_slotCapNv_a {p : BitVec 64} {m : Mem 64}
    (h : FmpzMpolySlot p m) : ∃ nv al, FmpzMpolySlotCapNv p nv al m := by
  rcases h with ⟨al, hCap⟩
  obtain ⟨nv, hNv⟩ := fmpzMpolySlotCap_to_nv hCap
  exact ⟨nv, al, hNv⟩

private theorem fmpzMpolyAt_to_slotCapNv_a {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {m : Mem 64} (hnvLt : P.nvars < 2 ^ 64) (h : FmpzMpolyAt st p P m) :
    ∃ al, FmpzMpolySlotCapNv p P.nvars al m := by
  obtain ⟨al, hCap⟩ := fmpzMpolyAt_to_atCap_a hnvLt h
  exact ⟨al, fmpzMpolyAtCap_to_slotCapNv hCap⟩

theorem mpoly_bin_reads_setup {ctx pool arena resPtr aPtr bPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {A B : FmpzMpoly} {dRes : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hnvALt : A.nvars < 2 ^ 64)
    (hm : (CaPolyCtxPtrs ctx pool arena st ar ⋆
      WithDom (if resPtr = aPtr then FmpzMpolyAt st resPtr A else FmpzMpolySlot resPtr) dRes ⋆
      (fun mR => (resPtr ≠ aPtr → FmpzMpolyReads st mR aPtr A) ∧
        FmpzMpolyReads st mR bPtr B ∧ R mR)) m) :
    ∃ (mStatic mR0 : Mem 64) (nvRes alRes : Nat),
      FmpzMpolyReads st mStatic aPtr A ∧
      FmpzMpolyReads st mStatic bPtr B ∧
      R mR0 ∧
      (MpolyCtxPtrs ctx pool arena st ar ⋆ Eq mStatic) m ∧
      (∀ (P : Mem 64 → Prop) (m' : Mem 64), (P ⋆ Eq mStatic) m' →
        (P ⋆ WithDom (FmpzMpolySlotCapNv resPtr nvRes alRes) dRes ⋆ Eq mR0) m') ∧
      (∀ (P : Mem 64 → Prop) (m' : Mem 64), (P ⋆ Eq mStatic) m' →
        (P ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ R) m') ∧
      (∀ (st' : PoolState) (ar' : ArenaState) (Res : FmpzMpoly) (al' : Nat)
          (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (FlintArenaAt arena ar' ⋆ WithDom (FmpzMpolyAtCap st' resPtr Res al') dRes' ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st' ⋆ Eq mR0) m' →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
         WithDom (FmpzMpolyAt st' resPtr Res) dRes' ⋆ R) m') := by
  let PR : Mem 64 → Prop :=
    fun mR => (resPtr ≠ aPtr → FmpzMpolyReads st mR aPtr A) ∧ FmpzMpolyReads st mR bPtr B ∧ R mR
  have hm0 : (MpolyCtxPtrs ctx pool arena st ar ⋆
      (WithDom (if resPtr = aPtr then FmpzMpolyAt st resPtr A else FmpzMpolySlot resPtr) dRes ⋆
       PR)) m := by
    have h : (MpolyCtxPtrs ctx pool arena st ar ⋆
        WithDom (if resPtr = aPtr then FmpzMpolyAt st resPtr A else FmpzMpolySlot resPtr) dRes ⋆
        PR) m := hm
    fperm h
  rcases sep_iff.mp hm0 with ⟨mCtx, mStatic, huC, hdC, hCtx, hStat⟩
  rcases sep_iff.mp hStat with ⟨mRes, mR0, huS, hdS, ⟨hResP, hdRes⟩, hRaImp, hRb0, hR0⟩
  have hRbS : FmpzMpolyReads st mStatic bPtr B := by
    rcases hRb0 with ⟨mSub, hsub, hAt⟩
    exact ⟨mSub, memSub_trans hsub (huS ▸ memSub_union_right), hAt⟩
  have hRaS : FmpzMpolyReads st mStatic aPtr A := by
    by_cases heq : resPtr = aPtr
    · subst heq; simp only [↓reduceIte] at hResP
      exact ⟨mRes, huS ▸ memSub_union_left hdS, hResP⟩
    · rcases hRaImp heq with ⟨mSub, hsub, hAt⟩
      exact ⟨mSub, memSub_trans hsub (huS ▸ memSub_union_right), hAt⟩
  obtain ⟨nvRes, alRes, hNvRes⟩ : ∃ nvRes alRes, FmpzMpolySlotCapNv resPtr nvRes alRes mRes := by
    by_cases heq : resPtr = aPtr
    · subst heq; simp only [↓reduceIte] at hResP
      obtain ⟨al, hNv⟩ := fmpzMpolyAt_to_slotCapNv_a hnvALt hResP
      exact ⟨A.nvars, al, hNv⟩
    · simp only [heq, ↓reduceIte] at hResP
      exact fmpzMpolySlot_to_slotCapNv_a hResP
  refine ⟨mStatic, mR0, nvRes, alRes, hRaS, hRbS, hR0,
    sep_iff.mpr ⟨mCtx, mStatic, huC, hdC, hCtx, rfl⟩,
    fun P m' hm' => ?_, fun P m' hm' => ?_, fun st' ar' Res al' dRes' m' hm' => ?_⟩
  · rcases sep_iff.mp hm' with ⟨m1, m2, hu1, hd1, h1, rfl⟩
    have h2 : (P ⋆ (WithDom (FmpzMpolySlotCapNv resPtr nvRes alRes) dRes ⋆ Eq mR0)) m' :=
      sep_iff.mpr ⟨m1, mStatic, hu1, hd1, h1,
        sep_iff.mpr ⟨mRes, mR0, huS, hdS, ⟨hNvRes, hdRes⟩, rfl⟩⟩
    fperm h2
  · rcases sep_iff.mp hm' with ⟨m1, m2, hu1, hd1, h1, rfl⟩
    have hSl : FmpzMpolySlot resPtr mRes :=
      fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hNvRes)
    have h2 : (P ⋆ (WithDom (FmpzMpolySlot resPtr) dRes ⋆ R)) m' :=
      sep_iff.mpr ⟨m1, mStatic, hu1, hd1, h1,
        sep_iff.mpr ⟨mRes, mR0, huS, hdS, ⟨hSl, hdRes⟩, hR0⟩⟩
    fperm h2
  · have hCtx' := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m') (by fperm hm')
    have hAt' := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
      (by fperm hCtx' : (WithDom (FmpzMpolyAtCap st' resPtr Res al') dRes' ⋆ _) m')
    have hFin := sep_mono_r (fun _ heq => heq ▸ hR0)
      (by fperm hAt' :
        ((MpolyCtxPtrs ctx pool arena st' ar' ⋆
          WithDom (FmpzMpolyAt st' resPtr Res) dRes') ⋆ Eq mR0) m')
    change (MpolyCtxPtrs ctx pool arena st' ar' ⋆ WithDom (FmpzMpolyAt st' resPtr Res) dRes' ⋆ R) m'
    fperm hFin

theorem mpoly_reads_alloc_fail {ctx pool arena resPtr : BitVec 64}
    {st : PoolState} {ar arF : ArenaState} {dRes : BitVec 64 → Prop}
    {mStatic : Mem 64} {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hCons0 : ar.clearRetired.Conserves arF (fun _ => False) (fun _ => False))
    (hUnpackFail : ∀ (P : Mem 64 → Prop) (m' : Mem 64), (P ⋆ Eq mStatic) m' →
      (P ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ R) m')
    (hm1 : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ Eq mStatic) m1)
    (hQ0 : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ R)
        (storeMem m1 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
      Q (0#64, ()) (storeMem m1 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    storeOk m1 i64 (arena + 8#64) ∧
    Q (0#64, ()) (storeMem m1 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hm1E : (FlintArenaAt arena arF ⋆ MemDom (fun _ => False) ⋆ MemDom ar.retired ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ Eq mStatic)) m1 := by
    rw [memDom_empty]; fperm hm1
  have hcov0 : ∀ k, (False ∨ arF.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k := by
    intro k; have hc := hCons0 k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
    simp only [false_or] at hc ⊢; exact hc
  obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar) (arF := arF)
    (m := m1) hwfF hExtF.1 hExtF.2.1 hExtF.2.2.1 hcov0 hm1E
  have hCtx1 := mpolyCtxPtrs_pack (ctxPtr := ctx)
    (m := storeMem m1 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (by fperm hmRel)
  have hFail := hUnpackFail (MpolyCtxPtrs ctx pool arena st ar)
    (storeMem m1 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) hCtx1
  exact ⟨hstTop, hQ0 hFail⟩

theorem mpoly_reads_tmp_oom {ctx pool arena resPtr tmp cT eT : BitVec 64}
    {stl : PoolState} {ar arF : ArenaState} {nv cap : Nat}
    {dRes dTmp : BitVec 64 → Prop} {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    {mStatic : Mem 64} {R : Mem 64 → Prop} {ml : Mem 64} {Q : Post [i64]}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) dTmp)
    (hnvLt : nv < 2 ^ 64) (hcapLt : cap < 2 ^ 56)
    (hDT : ∀ k, dTmp k ↔ inRange tmp 40 k ∨ inRange cT (8 * cap) k ∨
      inRange eT (4 * (cap * nv)) k)
    (hcsLL : csL.length = cap) (hesLL : esL.length = cap * nv)
    (hUnpackFail : ∀ (P : Mem 64 → Prop) (m' : Mem 64), (P ⋆ Eq mStatic) m' →
      (P ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ R) m')
    (hml : (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
      cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (tmp + 32#64) (BitVec.ofNat 64 nv) ⋆ Eq mStatic) ml)
    (hQ0 : (CaPolyCtxPtrs ctx pool arena stl ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ R)
        (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
      Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    storeOk ml i64 (arena + 8#64) ∧
    Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hbuf : (WithDom (FmpzMpolyBufAt tmp nv 0 csL esL) dTmp ⋆
      (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ BiPool.At pool stl ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ Eq mStatic)) ml :=
    fmpzMpolyBufAt_withDom_pack (p := tmp) (cPtr := cT) (ePtr := eT)
      (nv := nv) (n := 0) (cs := csL) (es := esL) (D := dTmp)
      (Nat.zero_le _) (hcsLL ▸ hcapLt) hnvLt (by rw [hcsLL, hesLL])
      (by intro k; rw [hDT k, hcsLL, hesLL])
      (by rw [hcsLL]; exact fperm% hml)
  have hEmpty : (MemDom (fun _ => False) ⋆ WithDom (FmpzMpolyBufAt tmp nv 0 csL esL) dTmp ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ BiPool.At pool stl ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ Eq mStatic) ml := by
    rw [memDom_empty]; exact fperm% hbuf
  obtain ⟨hstTop, hmRel⟩ := arena_release_withDom_single (arena := arena) (ar := ar)
    (dTmp := dTmp) (dDead := fun _ => False) (m := ml) hwfF hExtF
    (by intro k; simpa using hConsF k) (fperm% hEmpty)
  have hCtx' := mpolyCtxPtrs_pack (ctxPtr := ctx)
    (m := storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (fperm% hmRel)
  exact ⟨hstTop, hQ0 (hUnpackFail (MpolyCtxPtrs ctx pool arena stl ar)
    (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) hCtx')⟩

private theorem mpoly_reads_expCopy_call {eT eSrc out idx : BitVec 64}
    {nv cap : Nat} {esL : List (BitVec 32)} {outTs : List MpolyTerm} {t : MpolyTerm}
    {mStatic m : Mem 64} {F : Mem 64 → Prop} {Q : Post []} {X : XPost}
    (hnvLt : nv < 2 ^ 64) (hout : out.toNat < cap) (hesLen : esL.length = cap * nv)
    (hesBytesLt : 4 * (cap * nv) < 2 ^ 64) (htLen : t.exp.length = nv)
    (hpref : esL.take (out.toNat * nv) = mpolyEncodeExps outTs)
    (hrowSrc : Array32Reads mStatic (eSrc + idx * BitVec.ofNat 64 nv * 4#64)
      (t.exp.map (BitVec.ofNat 32)))
    (hm : (array (t := i32) eT esL ⋆ Eq mStatic ⋆ F) m)
    (hCont : ∀ (esL' : List (BitVec 32)) (m' : Mem 64),
      esL'.length = cap * nv →
      esL'.take ((out.toNat + 1) * nv) = mpolyEncodeExps (outTs ++ [t]) →
      (array (t := i32) eT esL' ⋆ Eq mStatic ⋆ F) m' → Q () m') :
    mpolyExpCopyDisjSpec
      (eT + out * BitVec.ofNat 64 nv * 4#64, eSrc + idx * BitVec.ofNat 64 nv * 4#64,
       BitVec.ofNat 64 nv, ()) m Q X := by
  have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hsum : out.toNat * nv + nv = (out.toNat + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hleEnd : out.toNat * nv + nv ≤ cap * nv := cas_row_le hout
  have hle0 : out.toNat * nv ≤ esL.length := hesLen ▸ Nat.le_trans (Nat.le_add_right _ nv) hleEnd
  have hptrT := cas_row_ptr (e := eT) hnvNat hout hesBytesLt
  have hFoc := array32_slice_focus (a := eT) (xs := esL)
    (off := out.toNat * nv) (len := nv) (hesLen ▸ hleEnd)
  have hmF := hm; rw [hFoc] at hmF
  obtain ⟨mRest, hmFocAll, hUnfoc⟩ := sep_focus_reads_array32 (m := m) hrowSrc (fperm% hmF)
  let row := t.exp.map (BitVec.ofNat 32)
  have hrowLen : row.length = nv := by simp [row, htLen]
  rw [hptrT]
  refine ⟨(esL.drop (out.toNat * nv)).take nv, row, _,
    by rw [List.length_take_of_le
         (by rw [List.length_drop, hesLen]; exact Nat.le_sub_of_add_le' hleEnd),
         hnvNat],
    by rw [hrowLen, hnvNat], fperm% hmFocAll, fun m' hm' => ?_⟩
  have hm'R := hUnfoc _ m' (fperm% hm')
  have hRep := array32_slice_repack (a := eT) (xs := esL) (ys := row)
    (off := out.toNat * nv) (len := nv) (hesLen ▸ hleEnd) hrowLen
  let esL' := esL.take (out.toNat * nv) ++ row ++ esL.drop (out.toNat * nv + nv)
  have hesL'Len : esL'.length = cap * nv := by
    dsimp only [esL']; rw [List.length_append, List.length_append,
      List.length_take_of_le hle0, List.length_drop, hesLen, hrowLen, Nat.add_sub_of_le hleEnd]
  have hpref' : esL'.take ((out.toNat + 1) * nv) = mpolyEncodeExps (outTs ++ [t]) := by
    dsimp only [esL']
    rw [← hsum, List.take_left' (by rw [List.length_append, List.length_take_of_le hle0, hrowLen]),
      hpref, mpolyEncodeExps_append]; simp [row, mpolyEncodeExps]
  have hm'Pack : (array (t := i32) eT esL' ⋆ Eq mStatic ⋆ F) m' := by
    dsimp only [esL']; rw [← hRep]; exact fperm% hm'R
  exact hCont esL' m' hesL'Len hpref' hm'Pack

theorem mpoly_reads_writeback_prep {ctx pool arena resPtr tmp : BitVec 64}
    {st' : PoolState} {ar arF : ArenaState} {Res : FmpzMpoly}
    {nvRes alRes cap : Nat} {dRes dTmp dDead : BitVec 64 → Prop}
    {mStatic mR0 mEnd : Mem 64} {R : Mem 64 → Prop}
    (hwfSt' : st'.Wf) (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) (fun k => dTmp k ∨ dDead k))
    (hUnpackSlot : ∀ (P : Mem 64 → Prop) (m' : Mem 64), (P ⋆ Eq mStatic) m' →
      (P ⋆ WithDom (FmpzMpolySlotCapNv resPtr nvRes alRes) dRes ⋆ Eq mR0) m')
    (hFinishAt : ∀ (st1 : PoolState) (ar1 : ArenaState) (Res1 : FmpzMpoly) (al1 : Nat)
        (dRes1 : BitVec 64 → Prop) (m1 : Mem 64),
      (FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolyAtCap st1 resPtr Res1 al1) dRes1 ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆ Eq mR0) m1 →
      (CaPolyCtxPtrs ctx pool arena st1 ar1 ⋆
       WithDom (FmpzMpolyAt st1 resPtr Res1) dRes1 ⋆ R) m1)
    (hmEnd : (WithDom (FmpzMpolyAtCap st' tmp Res cap) dTmp ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st' ⋆ Eq mStatic) mEnd) :
    nvRes < 2 ^ 64 ∧ alRes < 2 ^ 56 ∧ Res.terms.length < 2 ^ 56 ∧
    loadVal mEnd i64 (resPtr + 32#64) = some (BitVec.ofNat 64 nvRes) ∧
    loadVal mEnd i64 (resPtr + 24#64) = some (BitVec.ofNat 64 alRes) ∧
    loadVal mEnd i64 (tmp + 16#64) = some (BitVec.ofNat 64 Res.terms.length) ∧
    (∃ (cT' eT' : BitVec 64) (ar' : ArenaState) (dRes' : BitVec 64 → Prop),
      let m1 := storeMem mEnd i64 resPtr cT'
      let m2 := storeMem m1 i64 (resPtr + 8#64) eT'
      let m3 := storeMem m2 i64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length)
      let m4 := storeMem m3 i64 (resPtr + 24#64) (BitVec.ofNat 64 cap)
      let m5 := storeMem m4 i64 (resPtr + 32#64) (BitVec.ofNat 64 Res.nvars)
      loadVal mEnd i64 tmp = some cT' ∧
      loadVal m1 i64 (tmp + 8#64) = some eT' ∧
      loadVal m2 i64 (tmp + 16#64) = some (BitVec.ofNat 64 Res.terms.length) ∧
      loadVal m3 i64 (tmp + 24#64) = some (BitVec.ofNat 64 cap) ∧
      loadVal m4 i64 (tmp + 32#64) = some (BitVec.ofNat 64 Res.nvars) ∧
      storeOk mEnd i64 resPtr ∧ storeOk m1 i64 (resPtr + 8#64) ∧
      storeOk m2 i64 (resPtr + 16#64) ∧ storeOk m3 i64 (resPtr + 24#64) ∧
      storeOk m4 i64 (resPtr + 32#64) ∧
      ar'.Wf ∧ ar.Extends ar' ∧ ar.Conserves ar' dRes dRes' ∧
      (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
       WithDom (FmpzMpolyAt st' resPtr Res) dRes' ⋆ R) m5) ∧
    (nvRes = Res.nvars → Res.terms.length ≤ alRes →
      ∀ (Q : Post [i64]) (X : XPost),
        (∀ mSet : Mem 64,
          storeOk mSet i64 (arena + 8#64) →
          (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpzMpolyAt st' resPtr Res) dRes ⋆ R)
            (storeMem mSet i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
          Q (1#64, ()) mSet) →
        fmpzMpolySetSpec (arena, resPtr, tmp, ()) mEnd Q X) := by
  have hmSlot := hUnpackSlot _ mEnd (fperm% hmEnd)
  have hBufR : ∃ nR csR esR, csR.length = alRes ∧
      (WithDom (FmpzMpolyBufAt resPtr nvRes nR csR esR) dRes ⋆
       (WithDom (FmpzMpolyAtCap st' tmp Res cap) dTmp ⋆
        FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st' ⋆ Eq mR0)) mEnd := by
    rcases sep_iff.mp (fperm% hmSlot : (WithDom (FmpzMpolySlotCapNv resPtr nvRes alRes) dRes ⋆
        (WithDom (FmpzMpolyAtCap st' tmp Res cap) dTmp ⋆
         FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st' ⋆ Eq mR0)) mEnd)
      with ⟨m1, m2, hu, hd, ⟨⟨nR, csR, esR, hlR, hbR⟩, hdR⟩, h2⟩
    exact ⟨nR, csR, esR, hlR, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbR, hdR⟩, h2⟩⟩
  obtain ⟨nR, csR, esR, hcsRLen, hmBufR⟩ := hBufR
  obtain ⟨_, _, _, hcsRLt, hnvRLt, _, _, _, hflatR⟩ := fmpzMpolyBufAt_withDom_unpack hmBufR
  obtain ⟨_, _, _, _, _, _, _, _, hlenT, halT, hltT, _, _, _, _, hflatT⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (fperm% hmSlot : (WithDom (FmpzMpolyAtCap st' tmp Res cap) dTmp ⋆ _) mEnd))
  have hldNvR : loadVal mEnd i64 (resPtr + 32#64) = some (BitVec.ofNat 64 nvRes) :=
    loadVal_cell64 (fperm% hflatR)
  have hldAlR : loadVal mEnd i64 (resPtr + 24#64) = some (BitVec.ofNat 64 alRes) := by
    rw [hcsRLen] at hflatR; exact loadVal_cell64 (fperm% hflatR)
  have hldLenT : loadVal mEnd i64 (tmp + 16#64) = some (BitVec.ofNat 64 Res.terms.length) :=
    loadVal_cell64 (fperm% hflatT)
  refine ⟨hnvRLt, hcsRLen ▸ hcsRLt,
    Nat.lt_of_le_of_lt (hlenT ▸ halT ▸ Nat.le_add_right _ _) hltT, hldNvR, hldAlR, hldLenT, ?_, ?_⟩
  · obtain ⟨cT', eT', ar', dRes', h0, h1, h2, h3, h4, hs0, hs1, hs2, hs3, hs4,
      hwf', hExt', hCons', hmPost⟩ :=
      fmpzMpolySlotCapNv_steal_tmp (m := mEnd) hwfF hExtF hConsF (fperm% hmSlot)
    exact ⟨cT', eT', ar', dRes', h0, h1, h2, h3, h4, hs0, hs1, hs2, hs3, hs4,
      hwf', hExt', hCons', hFinishAt st' ar' Res cap dRes' _ (fperm% hmPost)⟩
  · intro hnvEq halGe Q X hCont
    have hNeTmp : resPtr ≠ tmp := fmpzMpolySlotCapNv_atCap_ne (m := mEnd) (fperm% hmSlot)
    have hPre : (FlintArenaAt arena arF ⋆
        FmpzMpolyUnaryCapPre st' resPtr tmp Res nvRes alRes cap dRes dTmp ⋆
        (MemDom ar.retired ⋆ MemDom dDead ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         BiPool.At pool st' ⋆ Eq mR0)) mEnd := by
      unfold FmpzMpolyUnaryCapPre; simp only [hNeTmp, ↓reduceIte]; exact fperm% hmSlot
    refine ⟨st', arF, Res, nvRes, alRes, cap, dRes, dTmp, _, hwfSt', hwfF, hPre, ?_⟩
    intro rcSet arSet alSet dSet mSet _ _ _ _ hNoR
    have ⟨hrc1, harEq, hdEq, halEq⟩ := hNoR (Or.inr ⟨hnvEq, halGe⟩)
    refine ⟨fun _ hmSet => ?_, fun h0 _ => absurd (hrc1.symm.trans h0) (by decide)⟩
    subst arSet; subst dSet; subst alSet
    unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hmSet
    simp only [hNeTmp, ↓reduceIte] at hmSet
    obtain ⟨hstTop, hmRel⟩ := arena_release_withDom_single (arena := arena) (ar := ar)
      (dTmp := dTmp) (dDead := dDead) (m := mSet) hwfF hExtF hConsF (fperm% hmSet)
    exact hCont mSet hstTop (hFinishAt st' ar Res alRes dRes _ (fperm% hmRel))

/-! ## 3. `fmpz_mpoly_addsub` (`23`), `fmpz_mpoly_add` (`24`), `fmpz_mpoly_sub` (`25`) -/

private def addsubSgnA (isSub : BitVec 64) : Int := if isSub = 0#64 then 1 else -1

private theorem addsub_coeff_eq_a (A B : FmpzMpoly) (isSub : BitVec 64) (e : MpolyExp) :
    mpolyCoeffAt (if isSub = 0#64 then mpolyAdd A B else mpolySub A B) e =
      mpolyTermsCoeffAt A.terms e + addsubSgnA isSub * mpolyTermsCoeffAt B.terms e := by
  by_cases hs : isSub = 0#64
  · simp only [hs, ↓reduceIte, addsubSgnA, Int.one_mul]; exact mpolyCoeffAt_add A B e
  · simp only [hs, ↓reduceIte, addsubSgnA]
    rw [mpolyCoeffAt_sub A B e]; unfold mpolyCoeffAt; exact cas_sub_eq_add_neg1_mul _ _

theorem list_take_set_of_le_a {α : Type} {xs : List α} {n i : Nat} {v : α} (hle : n ≤ i) :
    (xs.set i v).take n = xs.take n := by
  apply List.ext_getElem (by simp)
  intro k hk1 _
  simp only [List.length_take, List.length_set] at hk1
  have hik : i ≠ k :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk1 (Nat.min_le_left _ _)) hle)
  simp [List.getElem_set_ne hik]

theorem mpolyTermsCoeffAt_append_singleton_a (ts : List MpolyTerm) (t : MpolyTerm)
    (e : MpolyExp) :
    mpolyTermsCoeffAt (ts ++ [t]) e =
      mpolyTermsCoeffAt ts e + if t.exp = e then t.coeff else 0 := by
  rw [mpolyTermsCoeffAt_append, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_nil, Int.add_zero]

private theorem mpolyTermsSorted_getElem_lt_a :
    ∀ {ts : List MpolyTerm}, mpolyTermsSorted ts →
      ∀ (i j : Nat), (hij : i < j) → (hj : j < ts.length) →
        mpolyExpCmp (ts[i]'(Nat.lt_trans hij hj)).exp (ts[j]'hj).exp = .gt
  | [], _, _, _, _, hj => by simp at hj
  | [_], _, _, _, hij, hj =>
    absurd (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)) (Nat.not_lt_zero _)
  | t1 :: t2 :: rest, hs, 0, j, hij, hj => by
    rcases hs with ⟨hgt, hrest⟩
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j' =>
      cases j' with
      | zero => exact hgt
      | succ k =>
        exact mpolyExpCmp_gt_trans hgt
          (mpolyTermsSorted_getElem_lt_a hrest 0 (k + 1) (Nat.zero_lt_succ k) (by simpa using hj))
  | _ :: t2 :: rest, hs, i + 1, j, hij, hj => by
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j' =>
      exact mpolyTermsSorted_getElem_lt_a hs.2 i j' (Nat.lt_of_succ_lt_succ hij)
        (by simpa using hj)

theorem mpolyIsCanonical_append_term_a {nv : Nat} {ts : List MpolyTerm} {t : MpolyTerm}
    (hcan : mpolyIsCanonical ⟨nv, ts⟩) (hnz : t.coeff ≠ 0) (hlen : t.exp.length = nv)
    (hgt : ∀ hne : ts ≠ [],
      mpolyExpCmp (ts[ts.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one)).exp
        t.exp = .gt) :
    mpolyIsCanonical ⟨nv, ts ++ [t]⟩ := by
  refine ⟨fun u hu => ?_, ?_⟩
  · rcases List.mem_append.mp hu with h1 | h2
    · exact hcan.1 u h1
    · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hnz, hlen⟩
  · have hAux : ∀ (xs : List MpolyTerm), mpolyTermsSorted xs →
        (∀ hne : xs ≠ [],
          mpolyExpCmp
            (xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one)).exp
            t.exp = .gt) →
        mpolyTermsSorted (xs ++ [t]) := by
      intro xs; induction xs with
      | nil => intro _ _; exact trivial
      | cons x rest ih =>
        intro hs hlast
        cases rest with
        | nil => exact ⟨by simpa using hlast (by simp), trivial⟩
        | cons y rest' => exact ⟨hs.1, ih hs.2 (fun _ => by simpa using hlast (by simp))⟩
    exact hAux ts hcan.2 hgt

private def AddSubReadsInv (st : PoolState) (A B : FmpzMpoly) (isSub : BitVec 64)
    (cap : Nat) (ia ib out : Nat) (outTs : List MpolyTerm)
    (cs : List (BitVec 64)) (es : List (BitVec 32)) : Prop :=
  ia ≤ A.terms.length ∧ ib ≤ B.terms.length ∧ out ≤ ia + ib ∧
  ∃ houtLen : outTs.length = out,
  cs.length = cap ∧ es.length = cap * A.nvars ∧
  mpolyIsCanonical ⟨A.nvars, outTs⟩ ∧ mpolyExpsU32 outTs ∧
  BigIntListDenotes st (cs.take out) (outTs.map (·.coeff)) ∧
  es.take (out * A.nvars) = mpolyEncodeExps outTs ∧
  (∀ ho : 0 < out,
    (∀ hia : ia < A.terms.length,
      mpolyExpCmp (outTs[out - 1]'(by rw [houtLen]; exact Nat.sub_lt ho Nat.zero_lt_one)).exp
        (A.terms[ia]'hia).exp = .gt) ∧
    (∀ hib : ib < B.terms.length,
      mpolyExpCmp (outTs[out - 1]'(by rw [houtLen]; exact Nat.sub_lt ho Nat.zero_lt_one)).exp
        (B.terms[ib]'hib).exp = .gt)) ∧
  (∀ e, mpolyTermsCoeffAt outTs e + mpolyTermsCoeffAt (A.terms.drop ia) e +
        addsubSgnA isSub * mpolyTermsCoeffAt (B.terms.drop ib) e =
        mpolyTermsCoeffAt A.terms e + addsubSgnA isSub * mpolyTermsCoeffAt B.terms e)

private theorem addSubReads_inv_init {st : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap : Nat} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    (hcs : cs.length = cap) (hes : es.length = cap * A.nvars) :
    AddSubReadsInv st A B isSub cap 0 0 0 [] cs es :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_refl 0, rfl, hcs, hes,
   ⟨(fun _ h => by cases h), trivial⟩, (fun _ h => by cases h),
   trivial, by simp [mpolyEncodeExps], fun ho => absurd ho (Nat.lt_irrefl 0),
   fun e => by simp [mpolyTermsCoeffAt_nil]⟩

private theorem addSubReads_inv_mono {st st' : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap ia ib out : Nat} {outTs : List MpolyTerm} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    (hExt : st.Extends st') (h : AddSubReadsInv st A B isSub cap ia ib out outTs cs es) :
    AddSubReadsInv st' A B isSub cap ia ib out outTs cs es := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, BigIntListDenotes.mono hExt h9, h10, h11, h12⟩

private theorem addSubReads_step_take_a {st : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap ia ib out : Nat} {ch : BitVec 64} {outTs : List MpolyTerm}
    {cs : List (BitVec 64)} {es es' : List (BitVec 32)}
    (hcanA : mpolyIsCanonical A) (hu32A : mpolyExpsU32 A.terms)
    (hcap : A.terms.length + B.terms.length ≤ cap)
    (hia : ia < A.terms.length) (hdch : BigInt.Denotes st ch (A.terms[ia]'hia).coeff)
    (hgtB : ∀ hib : ib < B.terms.length,
      mpolyExpCmp (A.terms[ia]'hia).exp (B.terms[ib]'hib).exp = .gt)
    (hes'Len : es'.length = cap * A.nvars)
    (hes'Pref : es'.take ((out + 1) * A.nvars) = mpolyEncodeExps (outTs ++ [A.terms[ia]'hia]))
    (hinv : AddSubReadsInv st A B isSub cap ia ib out outTs cs es) :
    AddSubReadsInv st A B isSub cap (ia + 1) ib (out + 1)
      (outTs ++ [A.terms[ia]'hia]) (cs.set out ch) es' := by
  rcases hinv with ⟨hiaLe, hibLe, houtLe, houtLen, hcsLen, _, hcanO, hu32O, hdenO, _, hgtO, hcf⟩
  let ta := A.terms[ia]'hia
  have htaMem : ta ∈ A.terms := List.getElem_mem hia
  have houtLt : out < cap := cas_out_lt houtLe (Or.inl ⟨hia, hibLe⟩) hcap
  have hdropA : A.terms.drop ia = ta :: A.terms.drop (ia + 1) := List.drop_eq_getElem_cons hia
  refine ⟨hia, hibLe, (Nat.succ_add ia ib).symm ▸ Nat.succ_le_succ houtLe, by simp [houtLen],
    by simp [hcsLen], hes'Len,
    mpolyIsCanonical_append_term_a hcanO (hcanA.1 ta htaMem).1 (hcanA.1 ta htaMem).2 (fun hne => by
      have ho : 0 < out := by rw [← houtLen]; exact List.length_pos_iff.mpr hne
      simpa [houtLen] using (hgtO ho).1 hia),
    ?_, ?_, hes'Pref, ?_, ?_⟩
  · intro u hu; rcases List.mem_append.mp hu with h1 | h2
    · exact hu32O u h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hu32A ta htaMem
  · rw [List.take_succ_eq_append_getElem (by simp [hcsLen, houtLt]), List.getElem_set_self,
      list_take_set_of_le_a (Nat.le_refl out), List.map_append, List.map_cons, List.map_nil]
    exact BigIntListDenotes.append hdenO ⟨hdch, trivial⟩
  · intro _; refine ⟨fun hia1 => ?_, fun hib1 => ?_⟩
    · have h1 : ((outTs ++ [ta])[out]'(by simp [houtLen])).exp = ta.exp := by
        rw [List.getElem_append_right (Nat.le_of_eq houtLen)]; simp [houtLen]
      simp only [Nat.add_sub_cancel]; rw [h1]
      exact mpolyTermsSorted_getElem_lt_a hcanA.2 ia (ia + 1) (Nat.lt_succ_self ia) hia1
    · have h1 : ((outTs ++ [ta])[out]'(by simp [houtLen])).exp = ta.exp := by
        rw [List.getElem_append_right (Nat.le_of_eq houtLen)]; simp [houtLen]
      simp only [Nat.add_sub_cancel]; rw [h1]; exact hgtB hib1
  · intro e; have hc := hcf e; rw [hdropA, mpolyTermsCoeffAt_cons] at hc
    rw [mpolyTermsCoeffAt_append_singleton_a, Int.add_assoc (mpolyTermsCoeffAt outTs e)]
    exact hc

private theorem addSubReads_step_take_b {st : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap ia ib out : Nat} {ch : BitVec 64} {outTs : List MpolyTerm}
    {cs : List (BitVec 64)} {es es' : List (BitVec 32)}
    (hnvEq : A.nvars = B.nvars) (hcanB : mpolyIsCanonical B) (hu32B : mpolyExpsU32 B.terms)
    (hcap : A.terms.length + B.terms.length ≤ cap)
    (hib : ib < B.terms.length)
    (hdch : BigInt.Denotes st ch (addsubSgnA isSub * (B.terms[ib]'hib).coeff))
    (hgtA : ∀ hia : ia < A.terms.length,
      mpolyExpCmp (B.terms[ib]'hib).exp (A.terms[ia]'hia).exp = .gt)
    (hes'Len : es'.length = cap * A.nvars)
    (hes'Pref : es'.take ((out + 1) * A.nvars) =
      mpolyEncodeExps (outTs ++ [⟨addsubSgnA isSub * (B.terms[ib]'hib).coeff,
        (B.terms[ib]'hib).exp⟩]))
    (hinv : AddSubReadsInv st A B isSub cap ia ib out outTs cs es) :
    AddSubReadsInv st A B isSub cap ia (ib + 1) (out + 1)
      (outTs ++ [⟨addsubSgnA isSub * (B.terms[ib]'hib).coeff, (B.terms[ib]'hib).exp⟩])
      (cs.set out ch) es' := by
  rcases hinv with ⟨hiaLe, hibLe, houtLe, houtLen, hcsLen, _, hcanO, hu32O, hdenO, _, hgtO, hcf⟩
  let tb := B.terms[ib]'hib
  let tb' : MpolyTerm := ⟨addsubSgnA isSub * tb.coeff, tb.exp⟩
  have htbMem : tb ∈ B.terms := List.getElem_mem hib
  have htb'Nz : tb'.coeff ≠ 0 := cas_sgn_mul_ne_zero isSub (hcanB.1 tb htbMem).1
  have houtLt : out < cap := cas_out_lt houtLe (Or.inr ⟨hiaLe, hib⟩) hcap
  have hdropB : B.terms.drop ib = tb :: B.terms.drop (ib + 1) := List.drop_eq_getElem_cons hib
  refine ⟨hiaLe, hib, Nat.succ_le_succ houtLe, by simp [houtLen], by simp [hcsLen], hes'Len,
    mpolyIsCanonical_append_term_a hcanO htb'Nz ((hcanB.1 tb htbMem).2.trans hnvEq.symm)
      (fun hne => by
        have ho : 0 < out := by rw [← houtLen]; exact List.length_pos_iff.mpr hne
        simpa [houtLen, tb'] using (hgtO ho).2 hib),
    ?_, ?_, hes'Pref, ?_, ?_⟩
  · intro u hu; rcases List.mem_append.mp hu with h1 | h2
    · exact hu32O u h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hu32B tb htbMem
  · rw [List.take_succ_eq_append_getElem (by simp [hcsLen, houtLt]), List.getElem_set_self,
      list_take_set_of_le_a (Nat.le_refl out), List.map_append, List.map_cons, List.map_nil]
    exact BigIntListDenotes.append hdenO ⟨hdch, trivial⟩
  · intro _; refine ⟨fun hia1 => ?_, fun hib1 => ?_⟩
    · have h1 : ((outTs ++ [tb'])[out]'(by simp [houtLen])).exp = tb.exp := by
        rw [List.getElem_append_right (Nat.le_of_eq houtLen)]; simp [houtLen, tb']
      simp only [Nat.add_sub_cancel]; rw [h1]; exact hgtA hia1
    · have h1 : ((outTs ++ [tb'])[out]'(by simp [houtLen])).exp = tb.exp := by
        rw [List.getElem_append_right (Nat.le_of_eq houtLen)]; simp [houtLen, tb']
      simp only [Nat.add_sub_cancel]; rw [h1]
      exact mpolyTermsSorted_getElem_lt_a hcanB.2 ib (ib + 1) (Nat.lt_succ_self ib) hib1
  · intro e; have hc := hcf e; rw [hdropB, mpolyTermsCoeffAt_cons, Int.mul_add] at hc
    rw [mpolyTermsCoeffAt_append_singleton_a]; dsimp only [tb', tb] at hc ⊢
    exact cas_cf_take_b hc

private theorem addSubReads_step_eq_zero {st : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap ia ib out : Nat} {outTs : List MpolyTerm} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    (hcanA : mpolyIsCanonical A) (hcanB : mpolyIsCanonical B)
    (hia : ia < A.terms.length) (hib : ib < B.terms.length)
    (hexp : (A.terms[ia]'hia).exp = (B.terms[ib]'hib).exp)
    (hsum0 : (A.terms[ia]'hia).coeff + addsubSgnA isSub * (B.terms[ib]'hib).coeff = 0)
    (hinv : AddSubReadsInv st A B isSub cap ia ib out outTs cs es) :
    AddSubReadsInv st A B isSub cap (ia + 1) (ib + 1) out outTs cs es := by
  rcases hinv with ⟨hiaLe, hibLe, houtLe, houtLen, hcsLen, hesLen, hcanO, hu32O, hdenO, hpE, hgtO,
    hcf⟩
  have hdropA : A.terms.drop ia = (A.terms[ia]'hia) :: A.terms.drop (ia + 1) :=
    List.drop_eq_getElem_cons hia
  have hdropB : B.terms.drop ib = (B.terms[ib]'hib) :: B.terms.drop (ib + 1) :=
    List.drop_eq_getElem_cons hib
  refine ⟨hia, hib, Nat.le_trans houtLe (Nat.add_le_add (Nat.le_succ ia) (Nat.le_succ ib)),
    houtLen, hcsLen, hesLen, hcanO, hu32O, hdenO, hpE, ?_, ?_⟩
  · intro ho; refine ⟨fun hia1 => ?_, fun hib1 => ?_⟩
    · exact mpolyExpCmp_gt_trans ((hgtO ho).1 hia)
        (mpolyTermsSorted_getElem_lt_a hcanA.2 ia (ia + 1) (Nat.lt_succ_self ia) hia1)
    · exact mpolyExpCmp_gt_trans ((hgtO ho).2 hib)
        (mpolyTermsSorted_getElem_lt_a hcanB.2 ib (ib + 1) (Nat.lt_succ_self ib) hib1)
  · intro e; have hc := hcf e
    rw [hdropA, hdropB, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_cons, Int.mul_add, hexp] at hc
    exact cas_cf_eq_zero hsum0 hc

private theorem addSubReads_step_eq_nz {st : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap ia ib out : Nat} {ch : BitVec 64} {outTs : List MpolyTerm}
    {cs : List (BitVec 64)} {es es' : List (BitVec 32)}
    (hcanA : mpolyIsCanonical A) (hcanB : mpolyIsCanonical B) (hu32A : mpolyExpsU32 A.terms)
    (hcap : A.terms.length + B.terms.length ≤ cap)
    (hia : ia < A.terms.length) (hib : ib < B.terms.length)
    (hexp : (A.terms[ia]'hia).exp = (B.terms[ib]'hib).exp)
    (hdch : BigInt.Denotes st ch ((A.terms[ia]'hia).coeff +
      addsubSgnA isSub * (B.terms[ib]'hib).coeff))
    (hsumNz : (A.terms[ia]'hia).coeff + addsubSgnA isSub * (B.terms[ib]'hib).coeff ≠ 0)
    (hes'Len : es'.length = cap * A.nvars)
    (hes'Pref : es'.take ((out + 1) * A.nvars) =
      mpolyEncodeExps (outTs ++
        [⟨(A.terms[ia]'hia).coeff + addsubSgnA isSub * (B.terms[ib]'hib).coeff,
          (A.terms[ia]'hia).exp⟩]))
    (hinv : AddSubReadsInv st A B isSub cap ia ib out outTs cs es) :
    AddSubReadsInv st A B isSub cap (ia + 1) (ib + 1) (out + 1)
      (outTs ++ [⟨(A.terms[ia]'hia).coeff + addsubSgnA isSub * (B.terms[ib]'hib).coeff,
        (A.terms[ia]'hia).exp⟩])
      (cs.set out ch) es' := by
  rcases hinv with ⟨hiaLe, hibLe, houtLe, houtLen, hcsLen, _, hcanO, hu32O, hdenO, _, hgtO, hcf⟩
  let ta := A.terms[ia]'hia; let tb := B.terms[ib]'hib
  let tNew : MpolyTerm := ⟨ta.coeff + addsubSgnA isSub * tb.coeff, ta.exp⟩
  have htaMem : ta ∈ A.terms := List.getElem_mem hia
  have houtLt : out < cap := cas_out_lt houtLe (Or.inl ⟨hia, hibLe⟩) hcap
  have hdropA : A.terms.drop ia = ta :: A.terms.drop (ia + 1) := List.drop_eq_getElem_cons hia
  have hdropB : B.terms.drop ib = tb :: B.terms.drop (ib + 1) := List.drop_eq_getElem_cons hib
  refine ⟨hia, hib,
    Nat.le_trans (Nat.succ_le_succ houtLe)
      (Nat.succ_le_succ (Nat.add_le_add_right (Nat.le_succ ia) ib)),
    by simp [houtLen], by simp [hcsLen], hes'Len,
    mpolyIsCanonical_append_term_a hcanO hsumNz (hcanA.1 ta htaMem).2 (fun hne => by
      have ho : 0 < out := by rw [← houtLen]; exact List.length_pos_iff.mpr hne
      simpa [houtLen, tNew] using (hgtO ho).1 hia),
    ?_, ?_, hes'Pref, ?_, ?_⟩
  · intro u hu; rcases List.mem_append.mp hu with h1 | h2
    · exact hu32O u h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hu32A ta htaMem
  · rw [List.take_succ_eq_append_getElem (by simp [hcsLen, houtLt]), List.getElem_set_self,
      list_take_set_of_le_a (Nat.le_refl out), List.map_append, List.map_cons, List.map_nil]
    exact BigIntListDenotes.append hdenO ⟨hdch, trivial⟩
  · intro _; refine ⟨fun hia1 => ?_, fun hib1 => ?_⟩
    · have h1 : ((outTs ++ [tNew])[out]'(by simp [houtLen])).exp = ta.exp := by
        rw [List.getElem_append_right (Nat.le_of_eq houtLen)]; simp [houtLen, tNew]
      simp only [Nat.add_sub_cancel]; rw [h1]
      exact mpolyTermsSorted_getElem_lt_a hcanA.2 ia (ia + 1) (Nat.lt_succ_self ia) hia1
    · have h1 : ((outTs ++ [tNew])[out]'(by simp [houtLen])).exp = tb.exp := by
        rw [List.getElem_append_right (Nat.le_of_eq houtLen)]; simp [houtLen, tNew]; exact hexp
      simp only [Nat.add_sub_cancel]; rw [h1]
      exact mpolyTermsSorted_getElem_lt_a hcanB.2 ib (ib + 1) (Nat.lt_succ_self ib) hib1
  · intro e; have hc := hcf e
    rw [hdropA, hdropB, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_cons, Int.mul_add, hexp] at hc
    rw [mpolyTermsCoeffAt_append_singleton_a]; dsimp only [tNew, ta, tb] at hc ⊢; rw [hexp]
    exact cas_cf_eq_nz hc

private theorem addSubReads_inv_done {st : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap out : Nat} {outTs : List MpolyTerm} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    (hnvEq : A.nvars = B.nvars) (hcanA : mpolyIsCanonical A) (hcanB : mpolyIsCanonical B)
    (hinv : AddSubReadsInv st A B isSub cap A.terms.length B.terms.length out outTs cs es) :
    ⟨A.nvars, outTs⟩ = (if isSub = 0#64 then mpolyAdd A B else mpolySub A B) := by
  have hcanRes : mpolyIsCanonical (if isSub = 0#64 then mpolyAdd A B else mpolySub A B) := by
    by_cases hs : isSub = 0#64
    · simp only [hs, ↓reduceIte]; exact mpolyAdd_isCanonical (fun t ht => (hcanA.1 t ht).2)
        (fun t ht => (hcanB.1 t ht).2) hnvEq
    · simp only [hs, ↓reduceIte]; exact mpolySub_isCanonical (fun t ht => (hcanA.1 t ht).2)
        (fun t ht => (hcanB.1 t ht).2) hnvEq
  have hnvRes : (if isSub = 0#64 then mpolyAdd A B else mpolySub A B).nvars = A.nvars := by
    by_cases hs : isSub = 0#64 <;> simp [hs, mpolyAdd, mpolySub, mpolyCanon]
  apply mpolyIsCanonical_ext hinv.2.2.2.2.2.2.1 hcanRes hnvRes.symm
  intro e; rw [addsub_coeff_eq_a]
  have hc := hinv.2.2.2.2.2.2.2.2.2.2.2 e
  simp only [List.drop_length, mpolyTermsCoeffAt_nil, Int.add_zero, Int.mul_zero] at hc
  exact hc

private theorem addsub_reads_exps_nv0_ok {outTs : List MpolyTerm} {t : MpolyTerm}
    {esL : List (BitVec 32)}
    (hO : ∀ u ∈ outTs, u.exp.length = 0) (ht : t.exp.length = 0) :
    esL.take ((outTs.length + 1) * 0) = mpolyEncodeExps (outTs ++ [t]) := by
  simp only [Nat.mul_zero, List.take_zero]
  symm; apply List.eq_nil_of_length_eq_zero
  rw [mpolyEncodeExps_length (nv := 0), Nat.mul_zero]
  intro u hu; rcases List.mem_append.mp hu with h1 | h2
  · exact hO u h1
  · simp only [List.mem_singleton] at h2; subst h2; exact ht

private noncomputable abbrev arELet0 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (0#64, ())
  | .let_ (ts := [Ty.bits 32]) _ k => k (0#32, ())
  | .let_ (ts := [Ty.bool]) _ k => k (false, ())
  | e => e
private noncomputable abbrev arELoad64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (Ty.bits 64) _ k => k v
  | e => e
private noncomputable abbrev arECall64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := [Ty.bits 64]) _ k => k (v, ())
  | e => e
private noncomputable abbrev arEThen : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t
  | e => e
private noncomputable abbrev arEElse : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e
  | e => e
private noncomputable abbrev arEGrp0Body (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) bodies _ => (bodies (J, ())).get .here ()
  | e => e
private noncomputable abbrev arEGrp0Entry (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) _ k => k (J, ())
  | e => e
private noncomputable abbrev arEGrp1Body (J : Cont [i64]) (a : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64]]) bodies _ => (bodies (J, ())).get .here (a, ())
  | e => e
private noncomputable abbrev arEGrp3Body (J : Cont [i64, i64, i64]) (a b c : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64]]) bodies _ =>
    (bodies (J, ())).get .here (a, b, c, ())
  | e => e
private noncomputable abbrev arEGrp3Entry (J : Cont [i64, i64, i64]) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64]]) _ k => k (J, ())
  | e => e

private noncomputable abbrev addsubReadsLoopBody
    (ctx resPtr aPtr bPtr isSub nv la lb arena pool savedTop tmp : Val i64)
    (Jmain : Cont [i64, i64, i64]) (ia ib out : Val i64) : Expr Val Cont [i64] :=
  fmpz_mpoly_addsub.body Val Cont (ctx, resPtr, aPtr, bPtr, isSub, ())
    |> arELet0 |> arELoad64 0#64 |> arELet0 |> arELoad64 0#64 |> arELet0 |> arEElse
    |> arELet0 |> arELoad64 nv |> arELet0 |> arELoad64 la |> arELet0 |> arELoad64 lb
    |> arELet0 |> arEElse |> arELet0 |> arEElse
    |> arELet0 |> arELet0 |> arELoad64 arena |> arELoad64 pool
    |> arELet0 |> arELoad64 savedTop
    |> arECall64 tmp |> arELet0 |> arEElse
    |> arEGrp3Body Jmain ia ib out

private noncomputable abbrev addsubReadsTailExpr
    (ctx resPtr aPtr bPtr isSub nv la lb arena pool savedTop tmp ia ib out : Val i64) :
    Expr Val Cont [i64] :=
  addsubReadsLoopBody ctx resPtr aPtr bPtr isSub nv la lb arena pool savedTop tmp
    (fun _ _ => True) ia ib out |> arEGrp0Body (fun _ _ => True)

private noncomputable abbrev addsubReadsCmpLeExpr
    (ctx resPtr aPtr bPtr isSub nv la lb arena pool savedTop tmp ia ib out cmp : Val i64)
    (Jstep1 : Cont [i64, i64, i64]) : Expr Val Cont [i64] :=
  addsubReadsLoopBody ctx resPtr aPtr bPtr isSub nv la lb arena pool savedTop tmp
    (fun _ _ => True) ia ib out
    |> arEGrp0Entry (fun _ _ => True) |> arELet0 |> arEThen |> arELet0 |> arEThen
    |> arEGrp1Body (fun _ _ => True) cmp
    |> arEGrp3Entry (fun _ _ => True) |> arELet0 |> arELet0 |> arEElse
    |> arEGrp3Entry Jstep1

private def addsubReadsLoopInv (ctx pool arena tmp cT eT isSub : BitVec 64)
    (st : PoolState) (ar arF : ArenaState) (A B : FmpzMpoly) (cap : Nat)
    (mStatic : Mem 64) (ia ib out : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (stl : PoolState) (outTs : List MpolyTerm) (csL : List (BitVec 64)) (esL : List (BitVec 32)),
    stl.Wf ∧ st.Extends stl ∧
    AddSubReadsInv stl A B isSub cap ia.toNat ib.toNat out.toNat outTs csL esL ∧
    (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
     FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
     cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
     cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
     cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml

private theorem addsub_reads_finish_tmp {ctx pool arena tmp cT eT isSub out : BitVec 64}
    {stl : PoolState} {ar arF : ArenaState} {A B : FmpzMpoly} {cap : Nat}
    {dTmp : BitVec 64 → Prop} {outTs : List MpolyTerm} {csL : List (BitVec 64)}
    {esL : List (BitVec 32)} {mStatic ml : Mem 64}
    (hnvEq : A.nvars = B.nvars) (hcanA : mpolyIsCanonical A) (hcanB : mpolyIsCanonical B)
    (hnvALt : A.nvars < 2 ^ 64) (hcapLt : cap < 2 ^ 56)
    (hcapLe : A.terms.length + B.terms.length ≤ cap)
    (hDT : ∀ k, dTmp k ↔ inRange tmp 40 k ∨ inRange cT (8 * cap) k ∨
      inRange eT (4 * (cap * A.nvars)) k)
    (hInv : AddSubReadsInv stl A B isSub cap A.terms.length B.terms.length out.toNat outTs csL esL)
    (hml : (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
      cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml) :
    let Res := if isSub = 0#64 then mpolyAdd A B else mpolySub A B
    storeOk ml i64 (tmp + 16#64) ∧
    (WithDom (FmpzMpolyAtCap stl tmp Res cap) dTmp ⋆
     FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom (fun _ => False) ⋆
     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆ Eq mStatic)
      (storeMem ml i64 (tmp + 16#64) out) := by
  let Res := if isSub = 0#64 then mpolyAdd A B else mpolySub A B
  have hEqRes : ⟨A.nvars, outTs⟩ = Res := addSubReads_inv_done hnvEq hcanA hcanB hInv
  rcases hInv with ⟨_, _, houtLe, houtLen, hcsLL, hesLL, hcanO, hu32O, hdenO, hpE, _, _⟩
  obtain ⟨hstL, hml1⟩ := store_cell64 (a := tmp + 16#64) (m := ml) out (fperm% hml)
  have houtLeCap : out.toNat ≤ cap := Nat.le_trans houtLe hcapLe
  have houtBv : out = BitVec.ofNat 64 outTs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [houtLen, cas_bv64_lt56 (Nat.lt_of_le_of_lt (houtLen ▸ houtLeCap) hcapLt)]
  have hcsSp : csL = csL.take out.toNat ++ csL.drop out.toNat := (List.take_append_drop _ _).symm
  have hesSp : esL = mpolyEncodeExps outTs ++ esL.drop (out.toNat * A.nvars) := by
    rw [← hpE, List.take_append_drop]
  have hpackT : (WithDom (FmpzMpolyAtCap stl tmp Res cap) dTmp ⋆
      (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆ Eq mStatic))
      (storeMem ml i64 (tmp + 16#64) out) := by
    rw [← hEqRes]
    refine fmpzMpolyAtCap_withDom_pack (p := tmp) (cPtr := cT) (ePtr := eT)
      (hs := csL.take out.toNat) (cTail := csL.drop out.toNat)
      (eTail := esL.drop (out.toNat * A.nvars)) hcanO hu32O hnvALt
      (by rw [List.length_take_of_le (hcsLL ▸ houtLeCap), houtLen])
      (by rw [List.length_take_of_le (hcsLL ▸ houtLeCap), List.length_drop, hcsLL,
        Nat.add_sub_of_le houtLeCap])
      hcapLt
      (by rw [List.length_drop, List.length_drop, hesLL, hcsLL, Nat.sub_mul])
      hdenO hDT ?_
    rw [← houtBv, ← hcsSp, ← hesSp]; exact fperm% hml1
  refine ⟨hstL, ?_⟩; rw [memDom_empty]; exact fperm% hpackT

private theorem ar_bv_add1 {i : BitVec 64} {n : Nat} (hlt : i.toNat < n) (hn : n < 2 ^ 56) :
    (i + 1#64).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ hlt) (Nat.lt_trans (Nat.succ_lt_succ hn)
      (by decide)))]

private theorem addsub_reads_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec)
    {ctx pool arena resPtr aPtr bPtr isSub tmp cT eT cA eA cB eB ia ib out : Val i64}
    {st stl : PoolState} {ar arF : ArenaState} {A B : FmpzMpoly}
    {nvRes alRes cap : Nat} {dRes dTmp : BitVec 64 → Prop}
    {hsA hsB : List (BitVec 64)} {outTs : List MpolyTerm}
    {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    {mStatic mR0 ml : Mem 64} {R : Mem 64 → Prop}
    (hwfAr : ar.Wf) (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) dTmp)
    (hnvEq : A.nvars = B.nvars) (hcanA : mpolyIsCanonical A) (hu32A : mpolyExpsU32 A.terms)
    (hcanB : mpolyIsCanonical B) (hu32B : mpolyExpsU32 B.terms)
    (hnvALt : A.nvars < 2 ^ 64) (hlaLt : A.terms.length < 2 ^ 56)
    (hlbLt : B.terms.length < 2 ^ 56)
    (hcapLt : cap < 2 ^ 56) (hcapLe : A.terms.length + B.terms.length ≤ cap)
    (hesT0BytesLt : 4 * (cap * A.nvars) < 2 ^ 64)
    (hDT : ∀ k, dTmp k ↔ inRange tmp 40 k ∨ inRange cT (8 * cap) k ∨
      inRange eT (4 * (cap * A.nvars)) k)
    (hlenA : hsA.length = A.terms.length) (hdenA : BigIntListDenotes st hsA (A.terms.map (·.coeff)))
    (hldCA0 : loadVal mStatic i64 aPtr = some cA)
    (hldEA0 : loadVal mStatic i64 (aPtr + 8#64) = some eA)
    (hldAi0 : ∀ i (hi : i.toNat < A.terms.length),
      loadVal mStatic i64 (cA + i * 8#64) = some (hsA[i.toNat]'(hlenA.symm ▸ hi)))
    (hrowA0 : ∀ i (hi : i.toNat < A.terms.length),
      Array32Reads mStatic (eA + i * BitVec.ofNat 64 A.nvars * 4#64)
        ((A.terms[i.toNat]'hi).exp.map (BitVec.ofNat 32)))
    (hlenB : hsB.length = B.terms.length) (hdenB : BigIntListDenotes st hsB (B.terms.map (·.coeff)))
    (hldCB0 : loadVal mStatic i64 bPtr = some cB)
    (hldEB0 : loadVal mStatic i64 (bPtr + 8#64) = some eB)
    (hldBi0 : ∀ i (hi : i.toNat < B.terms.length),
      loadVal mStatic i64 (cB + i * 8#64) = some (hsB[i.toNat]'(hlenB.symm ▸ hi)))
    (hrowB0 : ∀ i (hi : i.toNat < B.terms.length),
      Array32Reads mStatic (eB + i * BitVec.ofNat 64 A.nvars * 4#64)
        ((B.terms[i.toNat]'hi).exp.map (BitVec.ofNat 32)))
    (hUnpackSlot : ∀ (P : Mem 64 → Prop) (m' : Mem 64), (P ⋆ Eq mStatic) m' →
      (P ⋆ WithDom (FmpzMpolySlotCapNv resPtr nvRes alRes) dRes ⋆ Eq mR0) m')
    (hUnpackFail : ∀ (P : Mem 64 → Prop) (m' : Mem 64), (P ⋆ Eq mStatic) m' →
      (P ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ R) m')
    (hFinishAt : ∀ (st1 : PoolState) (ar1 : ArenaState) (Res1 : FmpzMpoly) (al1 : Nat)
        (dRes1 : BitVec 64 → Prop) (m1 : Mem 64),
      (FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolyAtCap st1 resPtr Res1 al1) dRes1 ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆ Eq mR0) m1 →
      (CaPolyCtxPtrs ctx pool arena st1 ar1 ⋆
       WithDom (FmpzMpolyAt st1 resPtr Res1) dRes1 ⋆ R) m1)
    (hDone : ia.toNat = A.terms.length ∨ ib.toNat = B.terms.length)
    (hwfL : stl.Wf) (hExtL : st.Extends stl)
    (hInv : AddSubReadsInv stl A B isSub cap ia.toNat ib.toNat out.toNat outTs csL esL)
    (hml : (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
      cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml)
    (hQ : let Res := if isSub = 0#64 then mpolyAdd A B else mpolySub A B
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
          WithDom (FmpzMpolyAt st' resPtr Res) dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
          WithDom (FmpzMpolySlot resPtr) dRes' ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (addsubReadsTailExpr ctx resPtr aPtr bPtr isSub (BitVec.ofNat 64 A.nvars)
      (BitVec.ofNat 64 A.terms.length) (BitVec.ofNat 64 B.terms.length)
      arena pool (BitVec.ofNat 64 ar.top) tmp ia ib out) ml := by
  let Res := if isSub = 0#64 then mpolyAdd A B else mpolySub A B
  let loopInv := addsubReadsLoopInv ctx pool arena tmp cT eT isSub st ar arF A B cap mStatic
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hlaNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := cas_bv64_lt56 hlaLt
  have hlbNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length := cas_bv64_lt56 hlbLt
  have hFailOom : ∀ (stl' : PoolState) (csL' : List (BitVec 64)) (esL' : List (BitVec 32))
      (ml' : Mem 64), stl'.Wf → st.Extends stl' → csL'.length = cap → esL'.length = cap * A.nvars →
      (BiPool.At pool stl' ⋆ array64 cT csL' ⋆ array (t := i32) eT esL' ⋆
       FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
       cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
       cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml' →
      storeOk ml' i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem ml' i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
    fun stl' csL' esL' ml' hwf' hExt' hcs' hes' hml' =>
      mpoly_reads_tmp_oom hwfF hExtF hConsF hnvALt hcapLt hDT hcs' hes' hUnpackFail hml'
        ((hQ 0#64 stl' ar dRes _ (Or.inl rfl)
          ⟨hwf', hExt', hwfAr, ArenaState.Extends.refl ar⟩
          (ArenaState.Conserves.refl ar dRes)).2 rfl)
  dsimp only [addsubReadsTailExpr, addsubReadsLoopBody, arEGrp0Body, arEGrp3Body, arECall64,
    arELoad64, arELet0, arEThen, arEElse, fmpz_mpoly_addsub, fmpz_mpoly_addsub_body, Blocks.get]
  fwhile_vars (μ := fun ia2 _ => A.terms.length - ia2.toNat)
    (inv := fun ia2 out2 ml2 =>
      (ia2.toNat = A.terms.length ∨ ib.toNat = B.terms.length) ∧ loopInv ia2 ib out2 ml2)
  · rintro ⟨hDone2, stl2, outTs2, csL2, esL2, hwf2, hExt2, hInv2, hml2⟩
    fbranch hia2Lt hia2Ge
    · rw [hlaNat] at hia2Lt
      have hibEq : ib.toNat = B.terms.length :=
        hDone2.elim (fun h => absurd h (Nat.ne_of_lt hia2Lt)) id
      have hia2' : (ia2 + 1#64).toNat = ia2.toNat + 1 := ar_bv_add1 hia2Lt hlaLt
      have hout2Lt : out2.toNat < cap :=
        Nat.lt_of_le_of_lt hInv2.2.2.1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hia2Lt _)
          (hibEq ▸ hcapLe))
      have hout2' : (out2 + 1#64).toNat = out2.toNat + 1 := ar_bv_add1 hout2Lt hcapLt
      have hiaHsA : ia2.toNat < hsA.length := hlenA.symm ▸ hia2Lt
      have hldCT : loadVal ml2 i64 tmp = some cT := loadVal_cell64 (by fperm hml2)
      have hldCA2 := loadVal_of_sep_eq_right (m := ml2) hldCA0 (by fperm hml2)
      have hldAi2 := loadVal_of_sep_eq_right (m := ml2) (hldAi0 ia2 hia2Lt)
        (by fperm hml2)
      have hdAi2 : BigInt.Denotes stl2 (hsA[ia2.toNat]'hiaHsA)
          (A.terms[ia2.toNat]'hia2Lt).coeff := by
        have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExt2 hdenA) ia2.toNat
          hiaHsA (by simp [hia2Lt])
        simpa [List.getElem_map] using h
      obtain ⟨hstC, hml2a⟩ := array64_store_idx_mp (i := out2) (v := hsA[ia2.toNat]'hiaHsA)
        (hInv2.2.2.2.2.1.symm ▸ hout2Lt)
        (by fperm hml2 : (array64 cT csL2 ⋆ _) ml2)
      refine ⟨cT, hldCT, cA, hldCA2, hsA[ia2.toNat]'hiaHsA, hldAi2, hstC, ?_⟩
      let m2a := storeMem ml2 i64 (cT + out2 * 8#64) (hsA[ia2.toNat]'hiaHsA)
      refine wp_join0 (fun ml2b =>
        ∃ esL2' : List (BitVec 32),
          esL2'.length = cap * A.nvars ∧
          esL2'.take ((out2.toNat + 1) * A.nvars) =
            mpolyEncodeExps (outTs2 ++ [A.terms[ia2.toNat]'hia2Lt]) ∧
          (BiPool.At pool stl2 ⋆ array64 cT (csL2.set out2.toNat (hsA[ia2.toNat]'hiaHsA)) ⋆
           array (t := i32) eT esL2' ⋆ FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
           cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
           cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
           cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml2b)
        (fun _ ml2b ⟨esL2', hesL2'L, hpref2', hml2b⟩ => by
          simp only [Blocks.get]; fsteps_straight
          have hStep := addSubReads_step_take_a hcanA hu32A hcapLe hia2Lt hdAi2
            (fun h => absurd (hibEq ▸ h) (Nat.lt_irrefl _)) hesL2'L hpref2' hInv2
          exact hBack (ia2 + 1#64) (out2 + 1#64) ml2b (by rw [hia2']; exact cas_sub_dec hia2Lt)
            ⟨Or.inr hibEq, stl2, _, _, esL2', hwf2, hExt2,
             by rw [hia2', hout2']; exact hStep, hml2b⟩)
        (fun J2 hJ2 => ?_)
      fbranch hnvPos hnvZero
      · have hldET : loadVal m2a i64 (tmp + 8#64) = some eT :=
          loadVal_cell64 (by dsimp only [m2a]; fperm hml2a)
        have hldEA2 := loadVal_of_sep_eq_right (m := m2a) hldEA0
          (by dsimp only [m2a]; fperm hml2a)
        fsteps_straight; refine wp_ld hldET ?_; fsteps_straight; refine wp_ld hldEA2 ?_
        fsteps_straight; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val, lift2]
        exact mpoly_reads_expCopy_call (m := m2a) hnvALt hout2Lt hInv2.2.2.2.2.2.1 hesT0BytesLt
          (hcanA.1 _ (List.getElem_mem hia2Lt)).2 hInv2.2.2.2.2.2.2.2.2.2.1
          (hrowA0 ia2 hia2Lt) (by dsimp only [m2a]; fperm hml2a)
          (fun esL2' ml2b hl' hp' hml2b => by
            fsteps_straight; exact hJ2 ml2b ⟨esL2', hl', hp', fperm% hml2b⟩)
      · have hnv0 : A.nvars = 0 := by
          have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
          rw [hnvANat] at this; exact this
        have hp0 : esL2.take ((out2.toNat + 1) * A.nvars) =
            mpolyEncodeExps (outTs2 ++ [A.terms[ia2.toNat]'hia2Lt]) := by
          rw [hnv0, ← hInv2.2.2.2.1]
          exact addsub_reads_exps_nv0_ok
            (fun u hu => (hInv2.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
            ((hcanA.1 _ (List.getElem_mem hia2Lt)).2.trans hnv0)
        exact hJ2 m2a ⟨esL2, hInv2.2.2.2.2.2.1, hp0, by dsimp only [m2a]; fperm hml2a⟩
    · rw [hlaNat] at hia2Ge
      have hia2Eq : ia2.toNat = A.terms.length := Nat.le_antisymm hInv2.1 hia2Ge
      fwhile_vars (μ := fun ib3 _ => B.terms.length - ib3.toNat)
        (inv := fun ib3 out3 ml3 => loopInv ia2 ib3 out3 ml3)
      · rintro ⟨stl3, outTs3, csL3, esL3, hwf3, hExt3, hInv3, hml3⟩
        fbranch hib3Lt hib3Ge
        · rw [hlbNat] at hib3Lt
          have hib3' : (ib3 + 1#64).toNat = ib3.toNat + 1 := ar_bv_add1 hib3Lt hlbLt
          have hout3Lt : out3.toNat < cap :=
            Nat.lt_of_le_of_lt hInv3.2.2.1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hib3Lt _)
              (hia2Eq ▸ hcapLe))
          have hout3' : (out3 + 1#64).toNat = out3.toNat + 1 := ar_bv_add1 hout3Lt hcapLt
          have hibHsB : ib3.toNat < hsB.length := hlenB.symm ▸ hib3Lt
          have hldCB3 := loadVal_of_sep_eq_right (m := ml3) hldCB0 (by fperm hml3)
          have hldBi3 := loadVal_of_sep_eq_right (m := ml3) (hldBi0 ib3 hib3Lt)
            (by fperm hml3)
          have hdBi3 : BigInt.Denotes stl3 (hsB[ib3.toNat]'hibHsB)
              (B.terms[ib3.toNat]'hib3Lt).coeff := by
            have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExt3 hdenB) ib3.toNat
              hibHsB (by simp [hib3Lt])
            simpa [List.getElem_map] using h
          fjoin_vars (inv := fun bc ml3a =>
            ∃ stl3a : PoolState, stl3a.Wf ∧ stl3.Extends stl3a ∧
              (bc = 0#64 ∨ BigInt.Denotes stl3a bc
                (addsubSgnA isSub * (B.terms[ib3.toNat]'hib3Lt).coeff)) ∧
              (BiPool.At pool stl3a ⋆ array64 cT csL3 ⋆ array (t := i32) eT esL3 ⋆
               FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
               cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
               cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml3a)
          · rintro ⟨stl3a, hwf3a, hExt3a, hbcRes, hml3a⟩
            have hExt03a := PoolState.Extends.trans hExt3 hExt3a
            fbranch hbc0 hbcNz
            · exact hFailOom stl3a csL3 esL3 ml3a hwf3a hExt03a
                hInv3.2.2.2.2.1 hInv3.2.2.2.2.2.1 hml3a
            · have hdbc : BigInt.Denotes stl3a bc
                  (addsubSgnA isSub * (B.terms[ib3.toNat]'hib3Lt).coeff) :=
                hbcRes.elim (fun h => absurd h hbcNz) id
              have hldCT : loadVal ml3a i64 tmp = some cT :=
                loadVal_cell64 (by fperm hml3a)
              obtain ⟨hstC, hml3b⟩ := array64_store_idx_mp (i := out3) (v := bc)
                (hInv3.2.2.2.2.1.symm ▸ hout3Lt) (fperm% hml3a)
              let tb3 : MpolyTerm :=
                ⟨addsubSgnA isSub * (B.terms[ib3.toNat]'hib3Lt).coeff,
                 (B.terms[ib3.toNat]'hib3Lt).exp⟩
              let m3b := storeMem ml3a i64 (cT + out3 * 8#64) bc
              refine ⟨cT, hldCT, hstC, ?_⟩
              refine wp_join0 (fun ml3c =>
                ∃ esL3' : List (BitVec 32),
                  esL3'.length = cap * A.nvars ∧
                  esL3'.take ((out3.toNat + 1) * A.nvars) = mpolyEncodeExps (outTs3 ++ [tb3]) ∧
                  (BiPool.At pool stl3a ⋆ array64 cT (csL3.set out3.toNat bc) ⋆
                   array (t := i32) eT esL3' ⋆ FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                   cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                   cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                   cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                   cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml3c)
                (fun _ ml3c ⟨esL3', hesL3'L, hpref3', hml3c⟩ => by
                  simp only [Blocks.get]; fsteps_straight
                  have hStep := addSubReads_step_take_b hnvEq hcanB hu32B hcapLe hib3Lt hdbc
                    (fun h => absurd (hia2Eq ▸ h) (Nat.lt_irrefl _)) hesL3'L hpref3'
                    (addSubReads_inv_mono hExt3a hInv3)
                  exact hBack (ib3 + 1#64) (out3 + 1#64) ml3c
                    (by rw [hib3']; exact cas_sub_dec hib3Lt)
                    ⟨stl3a, _, _, esL3', hwf3a, hExt03a,
                     by rw [hib3', hout3']; exact hStep, hml3c⟩)
                (fun J3 hJ3 => ?_)
              fbranch hnvPos hnvZero
              · have hldET : loadVal m3b i64 (tmp + 8#64) = some eT :=
                  loadVal_cell64 (by dsimp only [m3b]; fperm hml3b)
                have hldEB3 := loadVal_of_sep_eq_right (m := m3b) hldEB0
                  (by dsimp only [m3b]; fperm hml3b)
                fsteps_straight; refine wp_ld hldET ?_; fsteps_straight; refine wp_ld hldEB3 ?_
                fsteps_straight; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val, lift2]
                have hInvEs := hInv3.2.2.2.2.2.1
                exact mpoly_reads_expCopy_call (m := m3b) (t := tb3) hnvALt hout3Lt hInvEs
                  hesT0BytesLt ((hcanB.1 _ (List.getElem_mem hib3Lt)).2.trans hnvEq.symm)
                  hInv3.2.2.2.2.2.2.2.2.2.1 (hrowB0 ib3 hib3Lt)
                  (by dsimp only [m3b]; fperm hml3b)
                  (fun esL3' ml3c hl' hp' hml3c => by
                    fsteps_straight; exact hJ3 ml3c ⟨esL3', hl', hp', fperm% hml3c⟩)
              · have hnv0 : A.nvars = 0 := by
                  have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                  rw [hnvANat] at this; exact this
                have hp0 : esL3.take ((out3.toNat + 1) * A.nvars) =
                    mpolyEncodeExps (outTs3 ++ [tb3]) := by
                  rw [hnv0, ← hInv3.2.2.2.1]
                  exact addsub_reads_exps_nv0_ok
                    (fun u hu => (hInv3.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
                    (((hcanB.1 _ (List.getElem_mem hib3Lt)).2.trans hnvEq.symm).trans hnv0)
                exact hJ3 m3b ⟨esL3, hInv3.2.2.2.2.2.1, hp0,
                  by dsimp only [m3b]; fperm hml3b⟩
          · fbranch hsubNz hsubZ
            · refine ⟨cB, hldCB3, hsB[ib3.toNat]'hibHsB, hldBi3, ?_⟩
              refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
              refine ⟨stl3, (B.terms[ib3.toNat]'hib3Lt).coeff, _, hwf3, hdBi3, fperm% hml3, ?_⟩
              dsimp only; intro res stl3a ml3a hwf3a hExt3a hres hml3a
              have hsgn : -(B.terms[ib3.toNat]'hib3Lt).coeff =
                  addsubSgnA isSub * (B.terms[ib3.toNat]'hib3Lt).coeff := by
                have hsubNe : isSub ≠ 0#64 := hsubNz
                dsimp only [addsubSgnA]; simp only [hsubNe, ↓reduceIte, cas_neg1_mul]
              rw [hsgn] at hres
              exact hJ res ml3a ⟨stl3a, hwf3a, hExt3a, hres, fperm% hml3a⟩
            · refine ⟨cB, hldCB3, hsB[ib3.toNat]'hibHsB, hldBi3, ?_⟩
              have hsgn : (B.terms[ib3.toNat]'hib3Lt).coeff =
                  addsubSgnA isSub * (B.terms[ib3.toNat]'hib3Lt).coeff := by
                have hsubEq : isSub = 0#64 := hsubZ
                dsimp only [addsubSgnA]; simp only [hsubEq, ↓reduceIte, Int.one_mul]
              exact hJ (hsB[ib3.toNat]'hibHsB) ml3 ⟨stl3, hwf3, PoolState.Extends.refl stl3,
                Or.inr (hsgn ▸ hdBi3), hml3⟩
        · rw [hlbNat] at hib3Ge
          have hib3Eq : ib3.toNat = B.terms.length := Nat.le_antisymm hInv3.2.1 hib3Ge
          rw [hia2Eq, hib3Eq] at hInv3
          have hResLenEq : out3.toNat = Res.terms.length :=
            hInv3.2.2.2.1.symm.trans
              (congrArg (fun p => p.terms.length) (addSubReads_inv_done hnvEq hcanA hcanB hInv3))
          have hResNv : Res.nvars = A.nvars := by
            dsimp only [Res]
            by_cases hs : isSub = 0#64 <;> simp [hs, mpolyAdd, mpolySub, mpolyCanon]
          obtain ⟨hstL, hmEnd⟩ :=
            addsub_reads_finish_tmp hnvEq hcanA hcanB hnvALt hcapLt hcapLe hDT hInv3 hml3
          obtain ⟨hnvRLt, halRLt, _, hldNvR, hldAlR, _, hSteal, hFitSet⟩ :=
            mpoly_reads_writeback_prep hwf3 hwfF hExtF (by intro k; simpa using hConsF k)
              hUnpackSlot hFinishAt hmEnd
          have hnvRNat : (BitVec.ofNat 64 nvRes).toNat = nvRes := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
          have halRNat : (BitVec.ofNat 64 alRes).toNat = alRes := cas_bv64_lt56 halRLt
          refine ⟨hstL, ?_⟩
          refine wp_join0_same (nvRes ≠ A.nvars ∨ alRes < out3.toNat)
            (fun _ _ => ?_) (fun Jst hJst => ?_)
          · simp only [Blocks.get]; fsteps_straight
            rcases hSteal with ⟨cT', eT', ar', dRes', h0, h1, _, h3, _, hs0, hs1, hs2, hs3, hs4,
              hwf', hExt', hCons', hmPost⟩
            have houtBv : out3 = BitVec.ofNat 64 Res.terms.length := by
              apply BitVec.eq_of_toNat_eq
              rw [cas_bv64_lt56
                (Nat.lt_of_le_of_lt (hResLenEq ▸ Nat.le_trans hInv3.2.2.1 hcapLe) hcapLt),
                hResLenEq]
            dsimp only [Res] at houtBv hResNv
            rw [← houtBv] at hs3 hs4 h3 hmPost; rw [hResNv] at hmPost
            refine wp_ld h0 ?_; fsteps_straight; refine wp_st hs0 ?_; fsteps_straight
            refine wp_ld h1 ?_; fsteps_straight; refine wp_st hs1 ?_; fsteps_straight
            refine wp_st hs2 ?_; fsteps_straight; refine wp_ld h3 ?_; fsteps_straight
            refine wp_st hs3 ?_; fsteps_straight; refine wp_st hs4 ?_; fsteps_straight
            exact (hQ 1#64 stl3 ar' dRes' _ (Or.inr rfl) ⟨hwf3, hExt3, hwf', hExt'⟩ hCons').1
              rfl hmPost
          · fsteps_straight; refine wp_ld hldNvR ?_
            fbranch hnvR_eq hnvR_ne
            · have hnvREqNat : nvRes = A.nvars := by
                have := congrArg BitVec.toNat hnvR_eq; rw [hnvRNat, hnvANat] at this; exact this
              fsteps_straight; refine wp_ld hldAlR ?_
              fbranch halGe halLt
              · have halGeNat : Res.terms.length ≤ alRes := by
                  rw [halRNat] at halGe; rw [← hResLenEq]; exact halGe
                fsteps_straight; refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                exact hFitSet (hnvREqNat.trans hResNv.symm) halGeNat _ _
                  (fun mSet hstTop hmRel => by
                    fsteps_straight; refine wp_st hstTop ?_; fsteps_straight
                    exact (hQ 1#64 stl3 ar dRes _ (Or.inr rfl)
                      ⟨hwf3, hExt3, hwfAr, ArenaState.Extends.refl ar⟩
                      (ArenaState.Conserves.refl ar dRes)).1 rfl hmRel)
              · fsteps_straight; exact hJst (Or.inr (by rw [halRNat] at halLt; exact halLt))
            · fsteps_straight; exact hJst (Or.inl (fun h => hnvR_ne (by rw [h])))
      · fsteps_straight; exact hJ ib out2 ml2 ⟨stl2, outTs2, csL2, esL2, hwf2, hExt2, hInv2, hml2⟩
  · fsteps_straight; exact hJ ia out ml ⟨hDone, stl, outTs, csL, esL, hwfL, hExtL, hInv, hml⟩

private theorem addsub_reads_cmple_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec)
    {ctx pool arena resPtr aPtr bPtr isSub tmp cT eT cA eA cB eB ia ib out cmp : Val i64}
    {Jstep1 : Cont [i64, i64, i64]}
    {st stl : PoolState} {ar arF : ArenaState} {A B : FmpzMpoly} {cap : Nat}
    {dRes dTmp : BitVec 64 → Prop} {hsA hsB : List (BitVec 64)}
    {outTs : List MpolyTerm} {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    {mStatic ml : Mem 64} {R : Mem 64 → Prop}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) dTmp)
    (hnvEq : A.nvars = B.nvars) (hcanA : mpolyIsCanonical A) (hu32A : mpolyExpsU32 A.terms)
    (hcanB : mpolyIsCanonical B) (hu32B : mpolyExpsU32 B.terms)
    (hnvALt : A.nvars < 2 ^ 64) (hcapLt : cap < 2 ^ 56)
    (hcapLe : A.terms.length + B.terms.length ≤ cap)
    (hesT0BytesLt : 4 * (cap * A.nvars) < 2 ^ 64)
    (hDT : ∀ k, dTmp k ↔ inRange tmp 40 k ∨ inRange cT (8 * cap) k ∨
      inRange eT (4 * (cap * A.nvars)) k)
    (hiaLt : ia.toNat < A.terms.length) (hibLt : ib.toNat < B.terms.length)
    (hia' : (ia + 1#64).toNat = ia.toNat + 1) (hib' : (ib + 1#64).toNat = ib.toNat + 1)
    (hout' : (out + 1#64).toNat = out.toNat + 1)
    (hlenA : hsA.length = A.terms.length) (hlenB : hsB.length = B.terms.length)
    (hldCA0 : loadVal mStatic i64 aPtr = some cA)
    (hldEA0 : loadVal mStatic i64 (aPtr + 8#64) = some eA)
    (hldAi0 : ∀ i (hi : i.toNat < A.terms.length),
      loadVal mStatic i64 (cA + i * 8#64) = some (hsA[i.toNat]'(hlenA.symm ▸ hi)))
    (hrowA0 : ∀ i (hi : i.toNat < A.terms.length),
      Array32Reads mStatic (eA + i * BitVec.ofNat 64 A.nvars * 4#64)
        ((A.terms[i.toNat]'hi).exp.map (BitVec.ofNat 32)))
    (hldCB0 : loadVal mStatic i64 bPtr = some cB)
    (hldEB0 : loadVal mStatic i64 (bPtr + 8#64) = some eB)
    (hldBi0 : ∀ i (hi : i.toNat < B.terms.length),
      loadVal mStatic i64 (cB + i * 8#64) = some (hsB[i.toNat]'(hlenB.symm ▸ hi)))
    (hrowB0 : ∀ i (hi : i.toNat < B.terms.length),
      Array32Reads mStatic (eB + i * BitVec.ofNat 64 A.nvars * 4#64)
        ((B.terms[i.toNat]'hi).exp.map (BitVec.ofNat 32)))
    (hdAiL :
      BigInt.Denotes stl (hsA[ia.toNat]'(hlenA.symm ▸ hiaLt)) (A.terms[ia.toNat]'hiaLt).coeff)
    (hdBiL :
      BigInt.Denotes stl (hsB[ib.toNat]'(hlenB.symm ▸ hibLt)) (B.terms[ib.toNat]'hibLt).coeff)
    (hcmpEq : cmp = ordToBv64 (mpolyExpCmp (A.terms[ia.toNat]'hiaLt).exp
      (B.terms[ib.toNat]'hibLt).exp))
    (hle0 : cmp.toInt ≤ 0) (hwfL : stl.Wf) (hExtL : st.Extends stl)
    (hUnpackFail : ∀ (P : Mem 64 → Prop) (m' : Mem 64), (P ⋆ Eq mStatic) m' →
      (P ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ R) m')
    (hInv : AddSubReadsInv stl A B isSub cap ia.toNat ib.toNat out.toNat outTs csL esL)
    (hml : (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
      cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml)
    (hJStep1 : ∀ ia' ib' out' ml',
      (A.terms.length - ia'.toNat) + (B.terms.length - ib'.toNat) <
        (A.terms.length - ia.toNat) + (B.terms.length - ib.toNat) ∧
      addsubReadsLoopInv ctx pool arena tmp cT eT isSub st ar arF A B cap mStatic
        ia' ib' out' ml' →
      Jstep1 (ia', ib', out', ()) ml')
    (hQ0 : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ R) m' →
      Q (0#64, ()) m') :
    wp Γ Q X (addsubReadsCmpLeExpr ctx resPtr aPtr bPtr isSub (BitVec.ofNat 64 A.nvars)
      (BitVec.ofNat 64 A.terms.length) (BitVec.ofNat 64 B.terms.length)
      arena pool (BitVec.ofNat 64 ar.top) tmp ia ib out cmp Jstep1) ml := by
  let loopInv := addsubReadsLoopInv ctx pool arena tmp cT eT isSub st ar arF A B cap mStatic
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hFailOom : ∀ (stl' : PoolState) (csL' : List (BitVec 64)) (esL' : List (BitVec 32))
      (ml' : Mem 64), stl'.Wf → st.Extends stl' → csL'.length = cap → esL'.length = cap * A.nvars →
      (BiPool.At pool stl' ⋆ array64 cT csL' ⋆ array (t := i32) eT esL' ⋆
       FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
       cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
       cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml' →
      storeOk ml' i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem ml' i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
    fun stl' csL' esL' ml' hwf' hExt' hcs' hes' hml' =>
      mpoly_reads_tmp_oom hwfF hExtF hConsF hnvALt hcapLt hDT hcs' hes' hUnpackFail hml'
        (hQ0 stl' _ hwf' hExt')
  have hiaA : ia.toNat < hsA.length := hlenA.symm ▸ hiaLt
  have hibB : ib.toNat < hsB.length := hlenB.symm ▸ hibLt
  have houtLt : out.toNat < cap := cas_out_lt hInv.2.2.1 (Or.inl ⟨hiaLt, hInv.2.1⟩) hcapLe
  have hldCAL := loadVal_of_sep_eq_right (m := ml) hldCA0 (fperm% hml)
  have hldAiL := loadVal_of_sep_eq_right (m := ml) (hldAi0 ia hiaLt) (fperm% hml)
  have hldCBL := loadVal_of_sep_eq_right (m := ml) hldCB0 (fperm% hml)
  have hldBiL := loadVal_of_sep_eq_right (m := ml) (hldBi0 ib hibLt) (fperm% hml)
  dsimp only [addsubReadsCmpLeExpr, addsubReadsLoopBody, arEGrp0Entry, arEGrp1Body, arEGrp3Body,
    arEGrp3Entry, arECall64, arELoad64, arELet0, arEThen, arEElse, fmpz_mpoly_addsub,
    fmpz_mpoly_addsub_body, Blocks.get]
  fbranch hlt0 hge0
  · have hltOrd : mpolyExpCmp (A.terms[ia.toNat]'hiaLt).exp
        (B.terms[ib.toNat]'hibLt).exp = .lt := by
      rw [hcmpEq] at hlt0
      cases ho : mpolyExpCmp (A.terms[ia.toNat]'hiaLt).exp (B.terms[ib.toNat]'hibLt).exp with
      | lt => rfl
      | eq => rw [ho] at hlt0; simp [ordToBv64] at hlt0
      | gt => rw [ho] at hlt0; simp [ordToBv64] at hlt0
    have hgtBA : mpolyExpCmp (B.terms[ib.toNat]'hibLt).exp
        (A.terms[ia.toNat]'hiaLt).exp = .gt :=
      (mpolyExpCmp_gt_iff_lt _ _).mpr hltOrd
    fjoin_vars (inv := fun bc ml1 =>
      ∃ stl1 : PoolState, stl1.Wf ∧ stl.Extends stl1 ∧
        (bc = 0#64 ∨ BigInt.Denotes stl1 bc (addsubSgnA isSub * (B.terms[ib.toNat]'hibLt).coeff)) ∧
        (BiPool.At pool stl1 ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
         FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
         cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
         cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml1)
    · rintro ⟨stl1, hwf1, hExt1, hbcRes, hml1⟩
      have hExt01 := PoolState.Extends.trans hExtL hExt1
      fbranch hbc0 hbcNz
      · exact hFailOom stl1 csL esL ml1 hwf1 hExt01 hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 hml1
      · have hdbc : BigInt.Denotes stl1 bc
            (addsubSgnA isSub * (B.terms[ib.toNat]'hibLt).coeff) :=
          hbcRes.elim (fun h => absurd h hbcNz) id
        have hldCT : loadVal ml1 i64 tmp = some cT := loadVal_cell64 (fperm% hml1)
        obtain ⟨hstC, hml1a⟩ := array64_store_idx_mp (i := out) (v := bc)
          (hInv.2.2.2.2.1.symm ▸ houtLt) (fperm% hml1)
        let tb' : MpolyTerm :=
          ⟨addsubSgnA isSub * (B.terms[ib.toNat]'hibLt).coeff, (B.terms[ib.toNat]'hibLt).exp⟩
        let m1a := storeMem ml1 i64 (cT + out * 8#64) bc
        refine ⟨cT, hldCT, hstC, ?_⟩
        refine wp_join0 (fun ml1b =>
          ∃ esL' : List (BitVec 32),
            esL'.length = cap * A.nvars ∧
            esL'.take ((out.toNat + 1) * A.nvars) = mpolyEncodeExps (outTs ++ [tb']) ∧
            (BiPool.At pool stl1 ⋆ array64 cT (csL.set out.toNat bc) ⋆
             array (t := i32) eT esL' ⋆ FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
             cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
             cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
             cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml1b)
          (fun _ ml1b ⟨esL', hesL'L, hpref', hml1b⟩ => by
            simp only [Blocks.get]; fsteps_straight
            have hStep := addSubReads_step_take_b hnvEq hcanB hu32B hcapLe hibLt hdbc
              (fun _ => hgtBA) hesL'L hpref' (addSubReads_inv_mono hExt1 hInv)
            exact hJStep1 ia (ib + 1#64) (out + 1#64) ml1b
              ⟨by rw [hib']; exact Nat.add_lt_add_left (cas_sub_dec hibLt) _,
               stl1, _, _, esL', hwf1, hExt01, by rw [hib', hout']; exact hStep, hml1b⟩)
          (fun J1 hJ1 => ?_)
        fbranch hnvPos hnvZero
        · have hldET : loadVal m1a i64 (tmp + 8#64) = some eT :=
            loadVal_cell64 (by dsimp only [m1a]; exact fperm% hml1a)
          have hldEB1 := loadVal_of_sep_eq_right (m := m1a) hldEB0
            (by dsimp only [m1a]; exact fperm% hml1a)
          fsteps_straight; refine wp_ld hldET ?_; fsteps_straight; refine wp_ld hldEB1 ?_
          fsteps_straight; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val, lift2]
          have hInvEs := hInv.2.2.2.2.2.1
          exact mpoly_reads_expCopy_call (m := m1a) (t := tb') hnvALt houtLt hInvEs
            hesT0BytesLt ((hcanB.1 _ (List.getElem_mem hibLt)).2.trans hnvEq.symm)
            hInv.2.2.2.2.2.2.2.2.2.1 (hrowB0 ib hibLt)
            (by dsimp only [m1a]; exact fperm% hml1a)
            (fun esL' ml1b hl' hp' hml1b => by
              fsteps_straight; exact hJ1 ml1b ⟨esL', hl', hp', fperm% hml1b⟩)
        · have hnv0 : A.nvars = 0 := by
            have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
            rw [hnvANat] at this; exact this
          have hp0 : esL.take ((out.toNat + 1) * A.nvars) = mpolyEncodeExps (outTs ++ [tb']) := by
            rw [hnv0, ← hInv.2.2.2.1]
            exact addsub_reads_exps_nv0_ok
              (fun u hu => (hInv.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
              (((hcanB.1 _ (List.getElem_mem hibLt)).2.trans hnvEq.symm).trans hnv0)
          exact hJ1 m1a ⟨esL, hInv.2.2.2.2.2.1, hp0, by dsimp only [m1a]; fperm hml1a⟩
    · fbranch hsubNz hsubZ
      · refine ⟨cB, hldCBL, hsB[ib.toNat]'hibB, hldBiL, ?_⟩
        refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, (B.terms[ib.toNat]'hibLt).coeff, _, hwfL, hdBiL, fperm% hml, ?_⟩
        dsimp only; intro res stl1 ml1 hwf1 hExt1 hres hml1
        have hsgn : -(B.terms[ib.toNat]'hibLt).coeff =
            addsubSgnA isSub * (B.terms[ib.toNat]'hibLt).coeff := by
          have hsubNe : isSub ≠ 0#64 := hsubNz
          dsimp only [addsubSgnA]; simp only [hsubNe, ↓reduceIte, cas_neg1_mul]
        rw [hsgn] at hres
        exact hJ res ml1 ⟨stl1, hwf1, hExt1, hres, fperm% hml1⟩
      · refine ⟨cB, hldCBL, hsB[ib.toNat]'hibB, hldBiL, ?_⟩
        have hsgn : (B.terms[ib.toNat]'hibLt).coeff =
            addsubSgnA isSub * (B.terms[ib.toNat]'hibLt).coeff := by
          have hsubEq : isSub = 0#64 := hsubZ
          dsimp only [addsubSgnA]; simp only [hsubEq, ↓reduceIte, Int.one_mul]
        exact hJ (hsB[ib.toNat]'hibB) ml ⟨stl, hwfL, PoolState.Extends.refl stl,
          Or.inr (hsgn ▸ hdBiL), hml⟩
  · have heqOrd : (A.terms[ia.toNat]'hiaLt).exp = (B.terms[ib.toNat]'hibLt).exp := by
      apply (mpolyExpCmp_eq_iff _ _).mp
      cases ho : mpolyExpCmp (A.terms[ia.toNat]'hiaLt).exp (B.terms[ib.toNat]'hibLt).exp with
      | eq => rfl
      | gt => rw [hcmpEq, ho] at hle0; simp [ordToBv64] at hle0
      | lt => rw [hcmpEq, ho] at hge0; simp [ordToBv64] at hge0
    fjoin_vars (inv := fun ch ml1 =>
      ∃ stl1 : PoolState, stl1.Wf ∧ stl.Extends stl1 ∧
        (ch = 0#64 ∨ BigInt.Denotes stl1 ch
          ((A.terms[ia.toNat]'hiaLt).coeff + addsubSgnA isSub * (B.terms[ib.toNat]'hibLt).coeff)) ∧
        (BiPool.At pool stl1 ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
         FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
         cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
         cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml1)
    · rintro ⟨stl1, hwf1, hExt1, hchRes, hml1⟩
      have hExt01 := PoolState.Extends.trans hExtL hExt1
      fbranch hch0 hchNz
      · exact hFailOom stl1 csL esL ml1 hwf1 hExt01 hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 hml1
      · have hdch : BigInt.Denotes stl1 ch
            ((A.terms[ia.toNat]'hiaLt).coeff +
             addsubSgnA isSub * (B.terms[ib.toNat]'hibLt).coeff) :=
          hchRes.elim (fun h => absurd h hchNz) id
        fjoin_vars (inv := fun out' ml2 => loopInv (ia + 1#64) (ib + 1#64) out' ml2)
        · intro hInvOut'
          exact hJStep1 (ia + 1#64) (ib + 1#64) out' ml2
            ⟨by rw [hia', hib']; exact Nat.add_lt_add (cas_sub_dec hiaLt) (cas_sub_dec hibLt),
             hInvOut'⟩
        · fbranch hchNe1 hchEq1
          · have hsumNz : (A.terms[ia.toNat]'hiaLt).coeff +
                addsubSgnA isSub * (B.terms[ib.toNat]'hibLt).coeff ≠ 0 :=
              fun h => hchNe1 ((BigInt.Denotes.eq_one_iff hdch).mpr h)
            have hldCT : loadVal ml1 i64 tmp = some cT := loadVal_cell64 (fperm% hml1)
            obtain ⟨hstC, hml1a⟩ := array64_store_idx_mp (i := out) (v := ch)
              (hInv.2.2.2.2.1.symm ▸ houtLt) (fperm% hml1)
            let tNew : MpolyTerm :=
              ⟨(A.terms[ia.toNat]'hiaLt).coeff + addsubSgnA isSub * (B.terms[ib.toNat]'hibLt).coeff,
               (A.terms[ia.toNat]'hiaLt).exp⟩
            let m1a := storeMem ml1 i64 (cT + out * 8#64) ch
            refine ⟨cT, hldCT, hstC, ?_⟩
            refine wp_join0 (fun ml1b =>
              ∃ esL' : List (BitVec 32),
                esL'.length = cap * A.nvars ∧
                esL'.take ((out.toNat + 1) * A.nvars) = mpolyEncodeExps (outTs ++ [tNew]) ∧
                (BiPool.At pool stl1 ⋆ array64 cT (csL.set out.toNat ch) ⋆
                 array (t := i32) eT esL' ⋆ FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                 cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                 cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                 cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                 cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml1b)
              (fun _ ml1b ⟨esL', hesL'L, hpref', hml1b⟩ => by
                simp only [Blocks.get]; fsteps_straight
                have hStep := addSubReads_step_eq_nz hcanA hcanB hu32A hcapLe hiaLt hibLt heqOrd
                  hdch hsumNz hesL'L hpref' (addSubReads_inv_mono hExt1 hInv)
                exact hJ (out + 1#64) ml1b ⟨stl1, _, _, esL', hwf1, hExt01,
                  by rw [hia', hib', hout']; exact hStep, hml1b⟩)
              (fun J1 hJ1 => ?_)
            fbranch hnvPos hnvZero
            · have hldET : loadVal m1a i64 (tmp + 8#64) = some eT :=
                loadVal_cell64 (by dsimp only [m1a]; exact fperm% hml1a)
              have hldEA1 := loadVal_of_sep_eq_right (m := m1a) hldEA0
                (by dsimp only [m1a]; exact fperm% hml1a)
              fsteps_straight; refine wp_ld hldET ?_; fsteps_straight; refine wp_ld hldEA1 ?_
              fsteps_straight; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val, lift2]
              have hInvEs := hInv.2.2.2.2.2.1
              exact mpoly_reads_expCopy_call (m := m1a) (t := tNew) hnvALt houtLt hInvEs
                hesT0BytesLt (hcanA.1 _ (List.getElem_mem hiaLt)).2
                hInv.2.2.2.2.2.2.2.2.2.1 (hrowA0 ia hiaLt)
                (by dsimp only [m1a]; exact fperm% hml1a)
                (fun esL' ml1b hl' hp' hml1b => by
                  fsteps_straight; exact hJ1 ml1b ⟨esL', hl', hp', fperm% hml1b⟩)
            · have hnv0 : A.nvars = 0 := by
                have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                rw [hnvANat] at this; exact this
              have hp0 : esL.take ((out.toNat + 1) * A.nvars) =
                  mpolyEncodeExps (outTs ++ [tNew]) := by
                rw [hnv0, ← hInv.2.2.2.1]
                exact addsub_reads_exps_nv0_ok
                  (fun u hu => (hInv.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
                  ((hcanA.1 _ (List.getElem_mem hiaLt)).2.trans hnv0)
              exact hJ1 m1a ⟨esL, hInv.2.2.2.2.2.1, hp0, by dsimp only [m1a]; fperm hml1a⟩
          · have hsum0 : (A.terms[ia.toNat]'hiaLt).coeff +
                addsubSgnA isSub * (B.terms[ib.toNat]'hibLt).coeff = 0 :=
              (BigInt.Denotes.eq_one_iff hdch).mp hchEq1
            have hStep := addSubReads_step_eq_zero hcanA hcanB hiaLt hibLt heqOrd hsum0
              (addSubReads_inv_mono hExt1 hInv)
            exact hJ out ml1 ⟨stl1, outTs, csL, esL, hwf1, hExt01,
              by rw [hia', hib']; exact hStep, hml1⟩
    · fbranch hsubNz hsubZ
      · refine ⟨cA, hldCAL, hsA[ia.toNat]'hiaA, hldAiL,
          cB, hldCBL, hsB[ib.toNat]'hibB, hldBiL, ?_⟩
        refine wp_call_spec hSubOom ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, (A.terms[ia.toNat]'hiaLt).coeff, (B.terms[ib.toNat]'hibLt).coeff, _,
          hwfL, hdAiL, hdBiL, fperm% hml, ?_⟩
        dsimp only; intro res stl1 ml1 hwf1 hExt1 hres hml1
        have hsubEq : (A.terms[ia.toNat]'hiaLt).coeff - (B.terms[ib.toNat]'hibLt).coeff =
            (A.terms[ia.toNat]'hiaLt).coeff +
              addsubSgnA isSub * (B.terms[ib.toNat]'hibLt).coeff := by
          have hsubNe : isSub ≠ 0#64 := hsubNz
          dsimp only [addsubSgnA]; simp only [hsubNe, ↓reduceIte]; exact cas_sub_eq_add_neg1_mul _ _
        rw [hsubEq] at hres
        exact hJ res ml1 ⟨stl1, hwf1, hExt1, hres, fperm% hml1⟩
      · refine ⟨cA, hldCAL, hsA[ia.toNat]'hiaA, hldAiL,
          cB, hldCBL, hsB[ib.toNat]'hibB, hldBiL, ?_⟩
        refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, (A.terms[ia.toNat]'hiaLt).coeff, (B.terms[ib.toNat]'hibLt).coeff, _,
          hwfL, hdAiL, hdBiL, by fperm hml, ?_⟩
        dsimp only; intro res stl1 ml1 hwf1 hExt1 hres hml1
        have haddEq : (A.terms[ia.toNat]'hiaLt).coeff + (B.terms[ib.toNat]'hibLt).coeff =
            (A.terms[ia.toNat]'hiaLt).coeff +
              addsubSgnA isSub * (B.terms[ib.toNat]'hibLt).coeff := by
          have hsubEq : isSub = 0#64 := hsubZ
          dsimp only [addsubSgnA]; simp only [hsubEq, ↓reduceIte, Int.one_mul]
        rw [haddEq] at hres
        exact hJ res ml1 ⟨stl1, hwf1, hExt1, hres, by fperm hml1⟩

private theorem addsub_reads_la0_prep {ctx pool arena resPtr aPtr bPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {A B : FmpzMpoly} {dRes : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hnvALt : A.nvars < 2 ^ 64)
    (hm : (CaPolyCtxPtrs ctx pool arena st ar ⋆
      WithDom (if resPtr = aPtr then FmpzMpolyAt st resPtr A else FmpzMpolySlot resPtr) dRes ⋆
      (fun mR => (resPtr ≠ aPtr → FmpzMpolyReads st mR aPtr A) ∧
        FmpzMpolyReads st mR bPtr B ∧ R mR)) m) :
    (CaPolyCtxPtrs ctx pool arena st ar ⋆
      WithDom (if resPtr = bPtr then FmpzMpolyAt st resPtr B else FmpzMpolySlot resPtr) dRes ⋆
      (fun mR => (resPtr ≠ bPtr → FmpzMpolyReads st mR bPtr B) ∧ R mR)) m ∧
    (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆
      (fun mR => FmpzMpolyReads st mR bPtr B ∧
        ((cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st) ⋆ R) mR)) m := by
  rcases sep_iff.mp hm with ⟨mCR, mR, hu1, hd1, hCR, _, hRb, hR⟩
  rcases sep_iff.mp hCR with ⟨mCtx, mRes, hu2, hd2, hCtx, hRes, hdRes⟩
  have hSl : FmpzMpolySlot resPtr mRes := by
    by_cases hra : resPtr = aPtr
    · subst hra; simp only [↓reduceIte] at hRes
      obtain ⟨al, hNv⟩ := fmpzMpolyAt_to_slotCapNv_a hnvALt hRes
      exact fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hNv)
    · simp only [hra, ↓reduceIte] at hRes; exact hRes
  have hNeRB : resPtr ≠ bPtr := by
    rcases hRb with ⟨mSub, hsub, hAtB⟩
    obtain ⟨mRest, huSub, _⟩ := memSub_split hsub
    have hSlAt : (FmpzMpolySlot resPtr ⋆ FmpzMpolyAt st bPtr B) (mRes.union mSub) := by
      refine sep_iff.mpr ⟨mRes, mSub, rfl, ?_, hSl, hAtB⟩
      rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
      rw [inter_eq, mem_inter_iff] at hk
      have h1 : k ∈ mCR := by rw [← hu2, union_eq, mem_union_iff]; exact Or.inr hk.1
      have h2 : k ∈ mR := by rw [huSub, union_eq, mem_union_iff]; exact Or.inl hk.2
      have h3 : k ∈ mCR.inter mR := by rw [inter_eq, mem_inter_iff]; exact ⟨h1, h2⟩
      rw [hd1] at h3; exact Std.ExtHashMap.not_mem_empty h3
    exact fmpzMpolySlot_at_ne (R := emp) (m := mRes.union mSub) (by rw [sep_emp]; exact hSlAt)
  have hEqM : (MpolyCtxPtrs ctx pool arena st ar ⋆
      WithDom (FmpzMpolySlot resPtr) dRes ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mCR, mR, hu1, hd1,
      sep_iff.mpr ⟨mCtx, mRes, hu2, hd2, hCtx, ⟨hSl, hdRes⟩⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · simp only [hNeRB, ↓reduceIte]
    exact sep_mono_r (fun _ heq => heq ▸ ⟨fun _ => hRb, hR⟩) hEqM
  · have hEqR : (MpolyCtxPtrs ctx pool arena st ar ⋆
        (WithDom (FmpzMpolySlot resPtr) dRes ⋆ Eq mR)) m := by
      rw [← sep_assoc]; exact hEqM
    have hUnp := mpolyCtxPtrs_unpack (m := m) hEqR
    have hReassoc : ((FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes) ⋆
        ((cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st) ⋆ Eq mR)) m := by
      fperm hUnp
    have hmPreM : ((FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes) ⋆
        ((cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st) ⋆
          (fun mR' => FmpzMpolyReads st mR' bPtr B ∧ R mR'))) m :=
      sep_mono_r (fun _ h => sep_mono_r (fun _ heq => heq ▸ ⟨hRb, hR⟩) h) hReassoc
    exact sep_merge_reads_frame
      (fun hsub ⟨ms, hs, ha⟩ => ⟨ms, memSub_trans hs hsub, ha⟩) hmPreM

/-- `Reads`-mode WP proof for `fmpz_mpoly_addsub` (`A.nvars < 2 ^ 64`). -/
theorem fmpz_mpoly_addsub_reads_wp (Γ : Env)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hSetReads : Γ.Has "fmpz_mpoly_set" fmpzMpolySetReadsDomSpec)
    (hNegReads : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegReadsDomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec)
    (hExpCmpReads : Γ.Has "mpoly_exp_cmp" mpolyExpCmpReadsSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec) :
    ∀ xs m Q X, fmpzMpolyAddsubReadsSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_addsub.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, isSub, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvALt, hnvEq, hm, hQ⟩
  let Res := if isSub = 0#64 then mpolyAdd A B else mpolySub A B
  obtain ⟨mStatic, mR0, nvRes, alRes, hRaS, hRbS, hR0, hmStat, hUnpackSlot, hUnpackFail,
    hFinishAt⟩ := mpoly_bin_reads_setup hnvALt hm
  obtain ⟨hcanA, hu32A, hlaLt, cA, eA, hsA, hlenA, hdenA, hldCA0, hldEA0, hldLA0, hldNvA0,
    hldAi0, hrowA0'⟩ := fmpzMpolyReads_unpack hRaS
  obtain ⟨hcanB, hu32B, hlbLt, cB, eB, hsB, hlenB, hdenB, hldCB0, hldEB0, hldLB0, hldNvB0,
    hldBi0, hrowB0'⟩ := fmpzMpolyReads_unpack hRbS
  have hnvBLt : B.nvars < 2 ^ 64 := hnvEq ▸ hnvALt
  have hrowA0 := hrowA0' hnvALt
  have hrowB0 : ∀ i (hi : i.toNat < B.terms.length),
      Array32Reads mStatic (eB + i * BitVec.ofNat 64 A.nvars * 4#64)
        ((B.terms[i.toNat]'hi).exp.map (BitVec.ofNat 32)) := by
    rw [hnvEq]; exact hrowB0' hnvBLt
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hlaNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := cas_bv64_lt56 hlaLt
  have hlbNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length := cas_bv64_lt56 hlbLt
  have hUnpCtx := mpolyCtxPtrs_unpack (m := m) hmStat
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hUnpCtx)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (fperm% hUnpCtx)
  have hldNvA := loadVal_of_sep_eq_right (m := m) hldNvA0 (fperm% hUnpCtx)
  have hldNvB := loadVal_of_sep_eq_right (m := m) hldNvB0 (fperm% hUnpCtx)
  have hldLenA := loadVal_of_sep_eq_right (m := m) hldLA0 (fperm% hUnpCtx)
  have hldLenB := loadVal_of_sep_eq_right (m := m) hldLB0 (fperm% hUnpCtx)
  dsimp only [Func.wp, fmpz_mpoly_addsub, fmpz_mpoly_addsub_body]
  fsteps_straight; refine wp_ld hldNvA ?_; fsteps_straight; refine wp_ld hldNvB ?_
  fbranch hnvNe hnvEqBv
  · exact absurd (congrArg (BitVec.ofNat 64) hnvEq) hnvNe
  fsteps_straight; refine wp_ld hldNvA ?_; fsteps_straight; refine wp_ld hldLenA ?_
  fsteps_straight; refine wp_ld hldLenB ?_
  fbranch hlb0 hlbNz
  · have hBnil : B.terms = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hlb0; rw [hlbNat] at this; exact this)
    have hBzero : B = mpolyZero A.nvars := by
      cases B; dsimp only at hnvEq hBnil; subst hnvEq; subst hBnil; rfl
    have hResA : Res = A := by
      dsimp only [Res]; rw [hBzero]
      by_cases hs : isSub = 0#64
      · simp only [hs, ↓reduceIte]; exact mpolyAdd_zero hcanA
      · simp only [hs, ↓reduceIte]; exact mpolySub_zero hcanA
    fsteps_straight; refine wp_ld hldAr ?_; fsteps_straight
    by_cases hra : resPtr = aPtr
    · subst hra
      let PR : Mem 64 → Prop := fun mR => (resPtr ≠ resPtr → FmpzMpolyReads st mR resPtr A) ∧
        FmpzMpolyReads st mR bPtr B ∧ R mR
      have hm1 : (MpolyCtxPtrs ctx pool arena st ar ⋆
          (WithDom (FmpzMpolyAt st resPtr A) dRes ⋆ PR)) m := by
        have h : (MpolyCtxPtrs ctx pool arena st ar ⋆
          WithDom (if resPtr = resPtr then FmpzMpolyAt st resPtr A else FmpzMpolySlot resPtr) dRes ⋆
          PR) m := hm
        simp only [↓reduceIte] at h; exact fperm% h
      have hmU := mpolyCtxPtrs_unpack (m := m) hm1
      obtain ⟨alA, hmCap⟩ := fmpzMpolyAt_withDom_to_cap_a hnvALt
        (fperm% hmU : (WithDom (FmpzMpolyAt st resPtr A) dRes ⋆ _) m)
      have hPre : (FlintArenaAt arena ar ⋆
          FmpzMpolyUnaryCapPre st resPtr resPtr A A.nvars alA alA dRes dRes ⋆
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ PR)) m := by
        unfold FmpzMpolyUnaryCapPre; simp only [↓reduceIte]
        let PSelf : Mem 64 → Prop := fun m0 =>
          True ∧ WithDom (FmpzMpolyAtCap st resPtr A alA) dRes m0
        have h1 : (PSelf ⋆ (FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
            BiPool.At pool st ⋆ PR)) m := sep_mono (fun _ hw => ⟨trivial, hw⟩) (fperm% hmCap)
        change (FlintArenaAt arena ar ⋆ PSelf ⋆ _) m; exact fperm% h1
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar, A, A.nvars, alA, alA, dRes, dRes, _, hwfSt, hwfAr, hPre, ?_⟩
      dsimp only; intro rc ar' al' dRes' m' hrc hwfAr' hExtAr' hCons' _
      have hDropR : ∀ (P : Mem 64 → Prop) (m1 : Mem 64), (P ⋆ PR) m1 → (P ⋆ R) m1 :=
        fun _ _ h => sep_mono_r (fun _ hpr => hpr.2.2) h
      refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
      · subst h1; fsteps_straight
        unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
        have hCtx' := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m') (fperm% hm')
        have hAt' := withDom_mono_pred (P' := FmpzMpolyAt st resPtr A)
          (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (fperm% hCtx' : (WithDom (FmpzMpolyAtCap st resPtr A al') dRes' ⋆
            (MpolyCtxPtrs ctx pool arena st ar' ⋆ PR)) m')
        have hPost := hDropR (MpolyCtxPtrs ctx pool arena st ar' ⋆
          WithDom (FmpzMpolyAt st resPtr A) dRes') m' (fperm% hAt')
        have hQ1 := (hQ 1#64 st ar' dRes' m' (Or.inr rfl)
          ⟨hwfSt, PoolState.Extends.refl st, hwfAr', hExtAr'⟩ hCons').1 rfl
        dsimp only [Res] at hResA; rw [hResA] at hQ1
        exact hQ1 (by change (MpolyCtxPtrs ctx pool arena st ar' ⋆ _ ⋆ _) m'; exact fperm% hPost)
      · subst h0; fsteps_straight
        unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm'; simp only [↓reduceIte] at hm'
        have hCtx' := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m') (fperm% hm')
        have hSl' := withDom_mono_pred (P' := FmpzMpolySlot resPtr)
          (fun _ hs => fmpzMpolySlotCap_to_slot hs)
          (fperm% hCtx' : (WithDom (FmpzMpolySlotCap resPtr al') dRes' ⋆
            (MpolyCtxPtrs ctx pool arena st ar' ⋆ PR)) m')
        have hFail := hDropR (MpolyCtxPtrs ctx pool arena st ar' ⋆
          WithDom (FmpzMpolySlot resPtr) dRes') m' (fperm% hSl')
        exact (hQ 0#64 st ar' dRes' m' (Or.inl rfl)
          ⟨hwfSt, PoolState.Extends.refl st, hwfAr', hExtAr'⟩ hCons').2 rfl
          (by change (MpolyCtxPtrs ctx pool arena st ar' ⋆ _ ⋆ _) m'; exact fperm% hFail)
    · let PR0 : Mem 64 → Prop := fun mR => (resPtr ≠ aPtr → FmpzMpolyReads st mR aPtr A) ∧
        FmpzMpolyReads st mR bPtr B ∧ R mR
      let PRa : Mem 64 → Prop := fun mR => FmpzMpolyReads st mR aPtr A ∧ R mR
      have hm2 : (MpolyCtxPtrs ctx pool arena st ar ⋆
          (WithDom (FmpzMpolySlot resPtr) dRes ⋆ PRa)) m := by
        have h : (MpolyCtxPtrs ctx pool arena st ar ⋆
          WithDom (if resPtr = aPtr then FmpzMpolyAt st resPtr A else FmpzMpolySlot resPtr) dRes ⋆
          PR0) m := hm
        simp only [hra, ↓reduceIte] at h
        exact fperm% (sep_mono_r (Q' := PRa) (fun _ ⟨ha, _, hr⟩ => ⟨ha hra, hr⟩)
          (fperm% h : ((MpolyCtxPtrs ctx pool arena st ar ⋆
            WithDom (FmpzMpolySlot resPtr) dRes) ⋆ PR0) m))
      have hmU := mpolyCtxPtrs_unpack (m := m) hm2
      let Fr : Mem 64 → Prop := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st
      have hmPreM : ((FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes) ⋆
          (Fr ⋆ (fun mR => FmpzMpolyReads st mR aPtr A ∧ R mR))) m := by
        change ((FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes) ⋆ (Fr ⋆ PRa)) m
        dsimp only [Fr]; exact fperm% hmU
      have hmMerged := sep_merge_reads_frame
        (fun hsub ⟨ms, hs, ha⟩ => ⟨ms, memSub_trans hs hsub, ha⟩) hmPreM
      refine wp_call_spec hSetReads ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar, A, dRes, Fr ⋆ R, hwfSt, hwfAr, hnvALt, ?_, ?_⟩
      · let PRa' : Mem 64 → Prop := fun mR => FmpzMpolyReads st mR aPtr A ∧ (Fr ⋆ R) mR
        change (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ PRa') m
        exact fperm%
          (hmMerged : ((FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlot resPtr) dRes) ⋆ PRa') m)
      dsimp only; intro rc ar' dRes' m' hrc hwfAr' hExtAr' hCons'
      refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
      · subst h1; fsteps_straight
        have hCtx' := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m')
          (by dsimp only [Fr] at hm'; exact fperm% hm')
        have hQ1 := (hQ 1#64 st ar' dRes' m' (Or.inr rfl)
          ⟨hwfSt, PoolState.Extends.refl st, hwfAr', hExtAr'⟩ hCons').1 rfl
        dsimp only [Res] at hResA; rw [hResA] at hQ1
        exact hQ1 (by change (MpolyCtxPtrs ctx pool arena st ar' ⋆ _ ⋆ _) m'; exact fperm% hCtx')
      · subst h0; fsteps_straight
        have hCtx' := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m')
          (by dsimp only [Fr] at hm'; exact fperm% hm')
        exact (hQ 0#64 st ar' dRes' m' (Or.inl rfl)
          ⟨hwfSt, PoolState.Extends.refl st, hwfAr', hExtAr'⟩ hCons').2 rfl
          (by change (MpolyCtxPtrs ctx pool arena st ar' ⋆ _ ⋆ _) m'; exact fperm% hCtx')
  · fbranch hla0 hlaNz
    · have hAnil : A.terms = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hla0; rw [hlaNat] at this; exact this)
      have hAzero : A = mpolyZero B.nvars := by
        cases A; dsimp only at hnvEq hAnil; rw [hnvEq]; subst hAnil; rfl
      obtain ⟨hmNeg, hmSetB⟩ := addsub_reads_la0_prep hnvALt hm
      refine wp_join_state1 (fun rv : Val i64 => rv) (fun rv m' => Q (rv, ()) m')
        (fun _ _ _ h => by simp only [Blocks.get]; fsteps_straight; exact h) (fun J hJ => ?_)
      fbranch hsubNz hsubZ
      · have hResNeg : Res = mpolyNeg B := by
          have hsubNe : isSub ≠ 0#64 := hsubNz
          dsimp only [Res]; simp only [hsubNe, ↓reduceIte]; rw [hAzero]
          exact mpolyZero_sub (fun t ht => (hcanB.1 t ht).2)
        fsteps_straight; refine wp_call_spec hNegReads ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, arena, st, ar, B, dRes, R, hwfSt, hwfAr, hnvBLt, hmNeg, ?_⟩
        dsimp only; intro rc st' ar' dRes' m' hrc hStep hCons'
        refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
        · subst h1; fsteps_straight
          have hQ1 := (hQ 1#64 st' ar' dRes' m' (Or.inr rfl) hStep hCons').1 rfl
          dsimp only [Res] at hResNeg; rw [hResNeg] at hQ1; exact hJ 1#64 m' (hQ1 hm')
        · subst h0; fsteps_straight
          exact hJ 0#64 m' ((hQ 0#64 st' ar' dRes' m' (Or.inl rfl) hStep hCons').2 rfl hm')
      · have hResB : Res = B := by
          dsimp only [Res]; simp only [hsubZ]; rw [hAzero]; exact mpolyZero_add hcanB
        fsteps_straight; refine wp_ld hldAr ?_
        fsteps_straight; refine wp_call_spec hSetReads ?_; dsimp only [vals, Arg.val]
        refine ⟨st, ar, B, dRes, _, hwfSt, hwfAr, hnvBLt, hmSetB, ?_⟩
        dsimp only; intro rc ar' dRes' m' hrc hwfAr' hExtAr' hCons'
        refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
        · subst h1; fsteps_straight
          have hCtx' := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m') (fperm% hm')
          have hQ1 := (hQ 1#64 st ar' dRes' m' (Or.inr rfl)
            ⟨hwfSt, PoolState.Extends.refl st, hwfAr', hExtAr'⟩ hCons').1 rfl
          dsimp only [Res] at hResB; rw [hResB] at hQ1
          exact hJ 1#64 m' (hQ1 (by
            change (MpolyCtxPtrs ctx pool arena st ar' ⋆ _ ⋆ _) m'; exact fperm% hCtx'))
        · subst h0; fsteps_straight
          have hCtx' := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m') (fperm% hm')
          exact hJ 0#64 m' ((hQ 0#64 st ar' dRes' m' (Or.inl rfl)
            ⟨hwfSt, PoolState.Extends.refl st, hwfAr', hExtAr'⟩ hCons').2 rfl (by
            change (MpolyCtxPtrs ctx pool arena st ar' ⋆ _ ⋆ _) m'; exact fperm% hCtx'))
    · have hcapNat : (BitVec.ofNat 64 A.terms.length + BitVec.ofNat 64 B.terms.length).toNat =
          A.terms.length + B.terms.length := by
        rw [BitVec.toNat_add, hlaNat, hlbNat,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add hlaLt hlbLt) (by decide))]
      have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
        loadVal_cell64 (fperm% [FlintArenaAt] hUnpCtx)
      have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar) (fperm% hUnpCtx)
      fsteps_straight; refine wp_ld hldAr ?_; fsteps_straight; refine wp_ld hldPool ?_
      fsteps_straight; refine wp_ld hldTop ?_
      fsteps_straight; refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired hwfAr, fperm% hmFrm, ?_⟩
      dsimp only; intro tmp arF dTmp csT0 esT0 m1 hwfF hExtF
      refine ⟨fun htmp0 hCons0 hm1 => ?_, fun htmpNz hcapLe hesT0Len hConsF hm1 => ?_⟩
      · subst htmp0; fguard; fsteps_straight
        exact wp_st_ret (mpoly_reads_alloc_fail (m1 := m1) hwfF hExtF hCons0 hUnpackFail
          (fperm% hm1)
          ((hQ 0#64 st ar dRes _ (Or.inl rfl)
            ⟨hwfSt, PoolState.Extends.refl st, hwfAr, ArenaState.Extends.refl ar⟩
            (ArenaState.Conserves.refl ar dRes)).2 rfl))
      · fguard; fsteps_straight
        rw [hcapNat] at hcapLe; rw [hnvANat] at hesT0Len hm1
        obtain ⟨cT, eT, _, hcsT0Lt, _, _, hesT0BytesLt, hDT, hflatT⟩ :=
          fmpzMpolyBufAt_withDom_unpack (fperm% hm1)
        let cap := csT0.length
        have hcsT0Len : csT0.length = cap := rfl
        have hDT' : ∀ k, dTmp k ↔ inRange tmp 40 k ∨ inRange cT (8 * cap) k ∨
            inRange eT (4 * (cap * A.nvars)) k := by
          intro k; rw [hDT k, hcsT0Len, hesT0Len]
        have hesT0BytesLt' : 4 * (cap * A.nvars) < 2 ^ 64 := by
          rw [← hcsT0Len, ← hesT0Len]; exact hesT0BytesLt
        let loopInv := addsubReadsLoopInv ctx pool arena tmp cT eT isSub st ar arF A B cap mStatic
        fwhile_vars (μ := fun ia ib _ => (A.terms.length - ia.toNat) + (B.terms.length - ib.toNat))
          (inv := fun ia ib out ml => loopInv ia ib out ml)
        · rintro ⟨stl, outTs, csL, esL, hwfL, hExtL, hInv, hml⟩
          have hBackMain := hBack
          refine wp_join0_same (ia.toNat = A.terms.length ∨ ib.toNat = B.terms.length)
            (fun _ hDone => ?_) (fun Jexit hExit => ?_)
          · simp only [Blocks.get]
            exact addsub_reads_tail_wp hSet hNegOom hExpCopy hwfAr hwfF hExtF hConsF hnvEq
              hcanA hu32A hcanB hu32B hnvALt hlaLt hlbLt hcsT0Lt hcapLe hesT0BytesLt' hDT'
              hlenA hdenA hldCA0 hldEA0 hldAi0 hrowA0 hlenB hdenB hldCB0 hldEB0 hldBi0 hrowB0
              hUnpackSlot hUnpackFail hFinishAt hDone hwfL hExtL hInv hml hQ
          · fbranch hiaLt hiaGe
            · rw [hlaNat] at hiaLt
              fbranch hibLt hibGe
              · rw [hlbNat] at hibLt
                have hia' : (ia + 1#64).toNat = ia.toNat + 1 := ar_bv_add1 hiaLt hlaLt
                have hib' : (ib + 1#64).toNat = ib.toNat + 1 := ar_bv_add1 hibLt hlbLt
                have houtLt : out.toNat < cap :=
                  cas_out_lt hInv.2.2.1 (Or.inl ⟨hiaLt, hInv.2.1⟩) hcapLe
                have hout' : (out + 1#64).toNat = out.toNat + 1 := ar_bv_add1 houtLt hcsT0Lt
                have hiaA : ia.toNat < hsA.length := hlenA.symm ▸ hiaLt
                have hibB : ib.toNat < hsB.length := hlenB.symm ▸ hibLt
                have hdAiL : BigInt.Denotes stl (hsA[ia.toNat]'hiaA)
                    (A.terms[ia.toNat]'hiaLt).coeff := by
                  have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hdenA) ia.toNat
                    hiaA (by simp [hiaLt])
                  simpa [List.getElem_map] using h
                have hdBiL : BigInt.Denotes stl (hsB[ib.toNat]'hibB)
                    (B.terms[ib.toNat]'hibLt).coeff := by
                  have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hdenB) ib.toNat
                    hibB (by simp [hibLt])
                  simpa [List.getElem_map] using h
                fjoin_vars (inv := fun cmp mlC =>
                  mlC = ml ∧ cmp = ordToBv64 (mpolyExpCmp (A.terms[ia.toNat]'hiaLt).exp
                    (B.terms[ib.toNat]'hibLt).exp))
                · rintro ⟨hmlCEq, hcmpEq⟩; rw [hmlCEq]
                  let stepInv := fun (ia' ib' out' : BitVec 64) (ml' : Mem 64) =>
                    (A.terms.length - ia'.toNat) + (B.terms.length - ib'.toNat) <
                      (A.terms.length - ia.toNat) + (B.terms.length - ib.toNat) ∧
                    loopInv ia' ib' out' ml'
                  fjoin_vars (inv := fun ia' ib' out' ml' => stepInv ia' ib' out' ml')
                  · rintro ⟨hdec, hLoop'⟩; fsteps_straight
                    exact hBackMain ia' ib' out' ml' hdec hLoop'
                  · have hJStep0 := hJ
                    fbranch hgt0 hle0
                    · have hgtOrd : mpolyExpCmp (A.terms[ia.toNat]'hiaLt).exp
                          (B.terms[ib.toNat]'hibLt).exp = .gt := by
                        rw [hcmpEq] at hgt0
                        cases ho : mpolyExpCmp (A.terms[ia.toNat]'hiaLt).exp
                            (B.terms[ib.toNat]'hibLt).exp with
                        | gt => rfl
                        | eq => rw [ho] at hgt0; simp [ordToBv64] at hgt0
                        | lt => rw [ho] at hgt0; simp [ordToBv64] at hgt0
                      have hldCT : loadVal ml i64 tmp = some cT := loadVal_cell64 (fperm% hml)
                      have hldCAL := loadVal_of_sep_eq_right (m := ml) hldCA0 (fperm% hml)
                      have hldAiL :=
                        loadVal_of_sep_eq_right (m := ml) (hldAi0 ia hiaLt) (fperm% hml)
                      obtain ⟨hstC, hmla⟩ := array64_store_idx_mp (i := out)
                        (v := hsA[ia.toNat]'hiaA) (hInv.2.2.2.2.1.symm ▸ houtLt) (fperm% hml)
                      let ma := storeMem ml i64 (cT + out * 8#64) (hsA[ia.toNat]'hiaA)
                      refine ⟨cT, hldCT, cA, hldCAL, hsA[ia.toNat]'hiaA, hldAiL, hstC, ?_⟩
                      refine wp_join0 (fun mlb =>
                        ∃ esL' : List (BitVec 32),
                          esL'.length = cap * A.nvars ∧
                          esL'.take ((out.toNat + 1) * A.nvars) =
                            mpolyEncodeExps (outTs ++ [A.terms[ia.toNat]'hiaLt]) ∧
                          (BiPool.At pool stl ⋆
                           array64 cT (csL.set out.toNat (hsA[ia.toNat]'hiaA)) ⋆
                           array (t := i32) eT esL' ⋆ FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                           cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                           cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                           cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) mlb)
                        (fun _ mlb ⟨esL', hesL'L, hpref', hmlb⟩ => by
                          simp only [Blocks.get]; fsteps_straight
                          have hStep := addSubReads_step_take_a hcanA hu32A hcapLe hiaLt hdAiL
                            (fun _ => hgtOrd) hesL'L hpref' hInv
                          exact hJStep0 (ia + 1#64) ib (out + 1#64) mlb
                            ⟨by rw [hia']; exact Nat.add_lt_add_right (cas_sub_dec hiaLt) _,
                             stl, _, _, esL', hwfL, hExtL,
                             by rw [hia', hout']; exact hStep, hmlb⟩)
                        (fun J1 hJ1 => ?_)
                      fbranch hnvPos hnvZero
                      · have hldET : loadVal ma i64 (tmp + 8#64) = some eT :=
                          loadVal_cell64 (by dsimp only [ma]; exact fperm% hmla)
                        have hldEA1 := loadVal_of_sep_eq_right (m := ma) hldEA0
                          (by dsimp only [ma]; exact fperm% hmla)
                        fsteps_straight; refine wp_ld hldET ?_
                        fsteps_straight; refine wp_ld hldEA1 ?_
                        fsteps_straight; refine wp_call_spec hExpCopy ?_
                        dsimp only [vals, Arg.val, lift2]
                        have hInvEs := hInv.2.2.2.2.2.1
                        exact mpoly_reads_expCopy_call (m := ma) hnvALt houtLt hInvEs
                          hesT0BytesLt' (hcanA.1 _ (List.getElem_mem hiaLt)).2
                          hInv.2.2.2.2.2.2.2.2.2.1 (hrowA0 ia hiaLt)
                          (by dsimp only [ma]; exact fperm% hmla)
                          (fun esL' mlb hl' hp' hmlb => by
                            fsteps_straight; exact hJ1 mlb ⟨esL', hl', hp', fperm% hmlb⟩)
                      · have hnv0 : A.nvars = 0 := by
                          have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                          rw [hnvANat] at this; exact this
                        have hp0 : esL.take ((out.toNat + 1) * A.nvars) =
                            mpolyEncodeExps (outTs ++ [A.terms[ia.toNat]'hiaLt]) := by
                          rw [hnv0, ← hInv.2.2.2.1]
                          exact addsub_reads_exps_nv0_ok
                            (fun u hu => (hInv.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
                            ((hcanA.1 _ (List.getElem_mem hiaLt)).2.trans hnv0)
                        exact hJ1 ma ⟨esL, hInv.2.2.2.2.2.1, hp0,
                          by dsimp only [ma]; fperm hmla⟩
                    · fjoin_vars (inv := fun ia' ib' out' ml' => stepInv ia' ib' out' ml')
                      · intro hStep'; exact hJStep0 ia' ib' out' ml' hStep'
                      · exact addsub_reads_cmple_wp hNegOom hAddOom hSubOom hExpCopy
                          hwfF hExtF hConsF hnvEq hcanA hu32A hcanB hu32B hnvALt hcsT0Lt hcapLe
                          hesT0BytesLt' hDT' hiaLt hibLt hia' hib' hout' hlenA hlenB
                          hldCA0 hldEA0 hldAi0 hrowA0 hldCB0 hldEB0 hldBi0 hrowB0 hdAiL hdBiL
                          hcmpEq hle0 hwfL hExtL hUnpackFail hInv hml
                          (fun ia' ib' out' ml' h => hJ ia' ib' out' ml' h)
                          (fun st' m' h1 h2 => (hQ 0#64 st' ar dRes m' (Or.inl rfl)
                            ⟨h1, h2, hwfAr, ArenaState.Extends.refl ar⟩
                            (ArenaState.Conserves.refl ar dRes)).2 rfl)
                · fbranch hnv0 hnvNe0
                  · have hnvEq0 : A.nvars = 0 := by
                      have := congrArg BitVec.toNat hnv0; rw [hnvANat] at this; exact this
                    have hA0 : (A.terms[ia.toNat]'hiaLt).exp = [] :=
                      List.eq_nil_of_length_eq_zero
                        ((hcanA.1 _ (List.getElem_mem hiaLt)).2.trans hnvEq0)
                    have hB0 : (B.terms[ib.toNat]'hibLt).exp = [] :=
                      List.eq_nil_of_length_eq_zero
                        (((hcanB.1 _ (List.getElem_mem hibLt)).2.trans hnvEq.symm).trans hnvEq0)
                    fsteps_straight
                    exact hJ 0#64 ml ⟨rfl, by simp [hA0, hB0, mpolyExpCmp, ordToBv64]⟩
                  · have hldEAL := loadVal_of_sep_eq_right (m := ml) hldEA0 (fperm% hml)
                    have hldEBL := loadVal_of_sep_eq_right (m := ml) hldEB0 (fperm% hml)
                    fsteps_straight; refine wp_ld hldEAL ?_; fsteps_straight; refine wp_ld hldEBL ?_
                    fsteps_straight; refine wp_call_spec hExpCmpReads ?_
                    dsimp only [vals, Arg.val, lift2]
                    refine ⟨(A.terms[ia.toNat]'hiaLt).exp.map (BitVec.ofNat 32),
                      (B.terms[ib.toNat]'hibLt).exp.map (BitVec.ofNat 32),
                      by rw [List.length_map, (hcanA.1 _ (List.getElem_mem hiaLt)).2, hnvANat],
                      by rw [List.length_map, (hcanB.1 _ (List.getElem_mem hibLt)).2, ← hnvEq,
                        hnvANat],
                      array32Reads_of_sep_right (hrowA0 ia hiaLt) (fperm% hml),
                      array32Reads_of_sep_right (hrowB0 ib hibLt) (fperm% hml), ?_⟩
                    rw [bv32_map_ofNat_toNat (hu32A _ (List.getElem_mem hiaLt)),
                      bv32_map_ofNat_toNat (hu32B _ (List.getElem_mem hibLt))]
                    fsteps_straight; exact hJ _ ml ⟨rfl, rfl⟩
              · rw [hlbNat] at hibGe; fsteps_straight
                exact hExit (Or.inr (Nat.le_antisymm hInv.2.1 hibGe))
            · rw [hlaNat] at hiaGe; fsteps_straight
              exact hExit (Or.inl (Nat.le_antisymm hInv.1 hiaGe))
        · fsteps_straight
          exact hJ 0#64 0#64 0#64 m1 ⟨st, [], csT0, esT0, hwfSt, PoolState.Extends.refl st,
            addSubReads_inv_init hcsT0Len hesT0Len,
            by rw [hcsT0Len] at hflatT; exact fperm% hflatT⟩

/-- Calcium-dependency WP proof for `fmpz_mpoly_add` (`Reads` mode, `A.nvars < 2 ^ 64`). -/
theorem fmpz_mpoly_add_ca_wp (Γ : Env)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubReadsSpec) :
    ∀ xs m Q X, fmpzMpolyAddCaSpec xs m Q X → Func.wp Γ fmpz_mpoly_add.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvALt, hnvEq, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_add, fmpz_mpoly_add_body]
  refine wp_call_spec hAddsub ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvALt, hnvEq, hm, ?_⟩
  dsimp only; intro rc st' ar' dRes' m' hrc hStep hCons
  refine ⟨fun h1 hm' => (hQ rc st' ar' dRes' (mpolyAdd A B) m' hrc hStep hCons).1 h1 rfl
      (evalMpolyC_add A B) (by simpa using hm'),
    fun h0 hm' => (hQ rc st' ar' dRes' A m' hrc hStep hCons).2 h0 hm'⟩

/-- Calcium-dependency WP proof for `fmpz_mpoly_sub` (`Reads` mode, `A.nvars < 2 ^ 64`). -/
theorem fmpz_mpoly_sub_ca_wp (Γ : Env)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubReadsSpec) :
    ∀ xs m Q X, fmpzMpolySubCaSpec xs m Q X → Func.wp Γ fmpz_mpoly_sub.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvALt, hnvEq, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_sub, fmpz_mpoly_sub_body]
  refine wp_call_spec hAddsub ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvALt, hnvEq, hm, ?_⟩
  dsimp only; intro rc st' ar' dRes' m' hrc hStep hCons
  refine ⟨fun h1 hm' => (hQ rc st' ar' dRes' (mpolySub A B) m' hrc hStep hCons).1 h1 rfl
      (evalMpolyC_sub A B) (by simpa [show (1#64 : BitVec 64) ≠ 0#64 by decide] using hm'),
    fun h0 hm' => (hQ rc st' ar' dRes' A m' hrc hStep hCons).2 h0 hm'⟩


#assert_std3 fmpz_mpoly_addsub_reads_wp
#assert_std3 fmpz_mpoly_add_ca_wp
#assert_std3 fmpz_mpoly_sub_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
