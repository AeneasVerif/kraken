/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Shared Array & Monomial Helper Lemmas for `Proofs.Poly` (`Arisca.Proofs.Poly.Basic`)

Shared `u32` array load/store WP lemmas, `List.getD` / `monoTotalWords` / `sigBit` / `tMem`
helpers extracted from legacy `Poly0Base` + `Poly0` (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` hub imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Proofs.Lib

/-! ## 1. `BitVec` & `u32` Array Address / Load / Store Helpers -/

public theorem bv32_eq_of_ult_false {a b : BitVec 32} (h1 : ¬ a.toNat < b.toNat)
    (h2 : ¬ b.toNat < a.toNat) : a = b :=
  BitVec.eq_of_toNat_eq (by omega)

public theorem bv32_lt2_cases {x : BitVec 32} (hx : x.toNat < 2) : x = 0#32 ∨ x = 1#32 := by
  have hx' : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases hx' with h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; exact BitVec.eq_of_toNat_eq h

public theorem arr32_elem_addr (base : BitVec 64) (off i : Nat) :
    base + BitVec.ofNat 64 (4 * off) + BitVec.ofNat 64 (4 * i) =
      base + BitVec.ofNat 64 (4 * (off + i)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_add]

public theorem arr32_idx_addr (base : BitVec 64) (off : Nat) (i : BitVec 32) :
    base + BitVec.ofNat 64 (4 * off) + BitVec.setWidth 64 i * 4 =
      base + BitVec.ofNat 64 (4 * (off + i.toNat)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mul_add, Nat.mul_comm i.toNat 4]

public theorem loadVal_arr32_at {base : BitVec 64} {xs : List (BitVec 32)} {off i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : off + i < xs.length)
    (h : (array (t := i32) base xs ⋆ R) m) :
    loadVal m i32 (base + BitVec.ofNat 64 (4 * off) + BitVec.ofNat 64 (4 * i)) =
      some (xs[off + i]) := by
  rw [arr32_elem_addr]
  exact loadVal_array (t := i32) (by decide) hi h

public theorem wp_load_arr32 {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    {base : BitVec 64} {xs : List (BitVec 32)} {off i : Nat} {R : Mem 64 → Prop}
    (ha : a.val = base + BitVec.ofNat 64 (4 * off) + BitVec.ofNat 64 (4 * i))
    (hi : off + i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[off + i])) m) : wp Γ Q X (.load i32 a k) m :=
  head_wp_load ha (loadVal_arr32_at hi hm) hk

public theorem wp_load_arr32_idx {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    {base : BitVec 64} {xs : List (BitVec 32)} {off : Nat} {i : BitVec 32} {R : Mem 64 → Prop}
    (ha : a.val = base + BitVec.ofNat 64 (4 * off) + BitVec.setWidth 64 i * 4)
    (hi : off + i.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[off + i.toNat])) m) : wp Γ Q X (.load i32 a k) m := by
  rw [arr32_idx_addr] at ha
  exact head_wp_load ha (loadVal_array (t := i32) (by decide) hi hm) hk

public theorem wp_load_arr32_abs {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    {base : BitVec 64} {xs : List (BitVec 32)} {i : BitVec 64} {R : Mem 64 → Prop}
    (ha : a.val = base + i * 4) (hi : i.toNat < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[i.toNat])) m) : wp Γ Q X (.load i32 a k) m := by
  have ha' : a.val = base + BitVec.ofNat 64 (4 * i.toNat) := by
    rw [ha]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm i.toNat 4]
  exact head_wp_load ha' (loadVal_array (t := i32) (by decide) hi hm) hk

public theorem wp_store_arr32_idx {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {v : Arg Val i32} {a : Arg Val i64} {val : BitVec 32}
    {k : Expr Val Cont rs} {base : BitVec 64} {xs : List (BitVec 32)} {idx : BitVec 32}
    {R : Mem 64 → Prop}
    (hv : v.val = val) (ha : a.val = base + BitVec.setWidth 64 idx * 4)
    (hi : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set idx.toNat val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m := by
  have ha' : a.val = base + BitVec.ofNat 64 (4 * idx.toNat) := by
    rw [ha]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mul_comm idx.toNat 4]
  exact head_wp_store hv ha' (store_array (t := i32) val (by decide) hi hm) hk

public theorem wp_store_arr32_abs {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {v : Arg Val i32} {a : Arg Val i64} {val : BitVec 32}
    {k : Expr Val Cont rs} {base : BitVec 64} {xs : List (BitVec 32)} {idx : BitVec 64}
    {R : Mem 64 → Prop}
    (hv : v.val = val) (ha : a.val = base + idx * 4)
    (hi : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set idx.toNat val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m := by
  have ha' : a.val = base + BitVec.ofNat 64 (4 * idx.toNat) := by
    rw [ha]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm idx.toNat 4]
  exact head_wp_store hv ha' (store_array (t := i32) val (by decide) hi hm) hk

public theorem wp_load_arr32_0 {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    {base : BitVec 64} {xs : List (BitVec 32)} {off : Nat} {R : Mem 64 → Prop}
    (ha : a.val = base + BitVec.ofNat 64 (4 * off) + 0#64 * 4)
    (hi : off < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[off])) m) : wp Γ Q X (.load i32 a k) m := by
  have ha' : a.val = base + BitVec.ofNat 64 (4 * off) := by
    rw [ha]; simp [BitVec.add_zero]
  exact head_wp_load ha' (loadVal_array (t := i32) (by decide) hi hm) hk

/-! ## 2. `List.getD`, Monomial Words, Signatures & `tMem` Focusing -/

public theorem getD_eq_getElem {α : Type} (xs : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : xs.getD i d = xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

public theorem getD_set_eq {α : Type} (xs : List α) (d v : α) {i j : Nat}
    (hi : i < xs.length) : (xs.set i v).getD j d = if j = i then v else xs.getD j d := by
  by_cases hji : j = i
  · subst hji; rw [getD_eq_getElem _ _ (by simp [hi])]; simp
  · have hij : i ≠ j := Ne.symm hji
    simp [List.getD_eq_getElem?_getD, hji, hij]

public theorem monoTotalWords_zero (pool tm : List (BitVec 32)) :
    monoTotalWords pool tm 0 = 0 := rfl

public theorem monoTotalWords_succ (pool tm : List (BitVec 32)) (n : Nat) :
    monoTotalWords pool tm (n + 1) =
      monoTotalWords pool tm n + ((pool.getD (tm.getD n 0#32).toNat 0#32).toNat + 1) := by
  simp only [monoTotalWords, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

public theorem symListAt_set_zero (xs : List (BitVec 32)) (k : BitVec 32)
    (hk : 0 < xs.length) :
    symListAt (xs.set 0 k) 0 =
      (List.range k.toNat).map (fun i => (xs.getD (1 + i) 0#32).toNat) := by
  simp only [symListAt, Nat.zero_add, getD_set_eq xs 0#32 k hk, ↓reduceIte]
  apply List.map_congr_left
  intro i _
  simp only [show 1 + i ≠ 0 by omega, ↓reduceIte]

public theorem polyEval_congr_symListAt (n_out : Nat) (σ : Nat → Bool)
    (pool1 tm1 pool2 tm2 : List (BitVec 32)) (tl th : List (BitVec 64)) (n : Nat)
    (h : ∀ i < n, symListAt pool1 (tm1.getD i 0#32).toNat =
      symListAt pool2 (tm2.getD i 0#32).toNat) :
    polyEval n_out σ pool1 tm1 tl th n = polyEval n_out σ pool2 tm2 tl th n := by
  induction n with
  | zero => simp [polyEval_zero]
  | succ n ih =>
    rw [polyEval_succ, polyEval_succ, ih (fun i hi => h i (by omega))]
    congr 1
    simp only [termEval, h n (Nat.lt_succ_self n)]

private theorem sigBit_testBit (s : BitVec 32) :
    (sigBit s).toNat.testBit (((s * 0x9E3779B1#32) >>> 26).toNat) = true := by
  let k := ((s * 0x9E3779B1#32) >>> 26).toNat
  have hk : k < 64 := by
    dsimp only [k]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (s * 0x9E3779B1#32).isLt
    omega
  have hlt : 1 <<< k < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) hk
  change (1#64 <<< k).toNat.testBit k = true
  rw [BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt,
    Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp

public theorem or_and_sigBit_ne_zero (g : BitVec 64) (s : BitVec 32) :
    ((g ||| sigBit s) &&& sigBit s) ≠ 0#64 := by
  intro h
  have hb := congrArg
    (fun x : BitVec 64 => x.toNat.testBit (((s * 0x9E3779B1#32) >>> 26).toNat)) h
  rw [BitVec.toNat_and, BitVec.toNat_or, Nat.testBit_and, Nat.testBit_or,
    sigBit_testBit, Bool.or_true, Bool.and_true, BitVec.toNat_zero, Nat.zero_testBit] at hb
  cases hb

public theorem and_sigBit_or_left {g r t : BitVec 64} (h : (g &&& t) ≠ 0#64) :
    ((g ||| r) &&& t) ≠ 0#64 := by
  intro hz
  apply h
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro k
  have hzk := congrArg (fun x : BitVec 64 => x.toNat.testBit k) hz
  simp only [BitVec.toNat_and, BitVec.toNat_or, Nat.testBit_and, Nat.testBit_or,
    BitVec.toNat_zero, Nat.zero_testBit] at hzk ⊢
  cases hg : g.toNat.testBit k <;> cases ht : t.toNat.testBit k <;> simp_all

public theorem mhas_not_found_of_lo1 {xs : List (BitVec 32)} {off : Nat} {s : BitVec 32}
    (h : ∀ idx, 1 ≤ idx → idx ≤ (xs.getD off 0#32).toNat → xs.getD (off + idx) 0#32 ≠ s) :
    s.toNat ∉ symListAt xs off := by
  intro hmem
  rw [mem_symListAt_iff] at hmem
  obtain ⟨idx, h1, hle, hval⟩ := hmem
  exact h idx h1 hle (BitVec.eq_of_toNat_eq hval)

@[expose] public def u32PadTail (p : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  region (p + BitVec.ofNat 64 (4 * n)) (align8 (4 * n) - 4 * n)

public theorem arrayPad_u32_unfold (p : BitVec 64) (xs : List (BitVec 32)) :
    arrayPad i32 p xs = (array (t := i32) p xs ⋆ u32PadTail p xs.length) := by
  simp only [arrayPad, u32PadTail, SlabSeg.ofArrayAlign8, SlabSeg.ofArray, Ty.bytes, Ty.size]

public theorem tMem_focus_eq (s : ArCtxState)
    (hpc : s.pc.toNat < 2) (htc : s.tc.toNat < 2)
    (tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
    (pool0 pool1 : List (BitVec 32)) :
    ∃ rest : Mem 64 → Prop,
      (tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 =
        (array (t := i32) (s.pool.getD s.pc.toNat 0#64)
            (if s.pc.toNat = 0 then pool0 else pool1) ⋆
          array (t := i32) (s.pool.getD (1 - s.pc.toNat) 0#64)
            (if s.pc.toNat = 0 then pool1 else pool0) ⋆
          array (t := i32) (s.tm.getD s.tc.toNat 0#64)
            (if s.tc.toNat = 0 then tm0 else tm1) ⋆
          rest)) ∧
      (∀ (s' : ArCtxState), s'.tm = s.tm → s'.ts = s.ts → s'.tl = s.tl →
          s'.th = s.th → s'.pool = s.pool →
        ∀ (tmAct' poolDst' : List (BitVec 32)),
          tmAct'.length = (if s.tc.toNat = 0 then tm0 else tm1).length →
          poolDst'.length = (if s.pc.toNat = 0 then pool1 else pool0).length →
          tMem s' (if s.tc.toNat = 0 then tmAct' else tm0)
              (if s.tc.toNat = 0 then tm1 else tmAct') ts0 tl0 th0 ts1 tl1 th1
              (if s.pc.toNat = 0 then pool0 else poolDst')
              (if s.pc.toNat = 0 then poolDst' else pool1) =
            (array (t := i32) (s.pool.getD s.pc.toNat 0#64)
                (if s.pc.toNat = 0 then pool0 else pool1) ⋆
              array (t := i32) (s.pool.getD (1 - s.pc.toNat) 0#64) poolDst' ⋆
              array (t := i32) (s.tm.getD s.tc.toNat 0#64) tmAct' ⋆
              rest)) := by
  rcases bv32_lt2_cases hpc with hpc0 | hpc1 <;> rcases bv32_lt2_cases htc with htc0 | htc1
  · simp only [hpc0, htc0, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      Nat.sub_zero, ↓reduceIte]
    refine ⟨array64 (s.ts.getD 0 0#64) ts0 ⋆ array64 (s.tl.getD 0 0#64) tl0 ⋆
      array64 (s.th.getD 0 0#64) th0 ⋆ arrayPad i32 (s.tm.getD 1 0#64) tm1 ⋆
      array64 (s.ts.getD 1 0#64) ts1 ⋆ array64 (s.tl.getD 1 0#64) tl1 ⋆
      array64 (s.th.getD 1 0#64) th1 ⋆ u32PadTail (s.pool.getD 0 0#64) pool0.length ⋆
      u32PadTail (s.pool.getD 1 0#64) pool1.length ⋆ u32PadTail (s.tm.getD 0 0#64) tm0.length,
      by simp only [tMem, arrayPad_u32_unfold]; ac_rfl, fun _ hm hs hl hh hp _ _ h1 h2 => by
        simp only [tMem, hm, hs, hl, hh, hp, arrayPad_u32_unfold]; rw [h1, h2]; ac_rfl⟩
  · simp only [hpc0, htc1, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      show ¬ (1 : Nat) = 0 by decide, Nat.sub_zero, ↓reduceIte]
    refine ⟨arrayPad i32 (s.tm.getD 0 0#64) tm0 ⋆ array64 (s.ts.getD 0 0#64) ts0 ⋆
      array64 (s.tl.getD 0 0#64) tl0 ⋆ array64 (s.th.getD 0 0#64) th0 ⋆
      array64 (s.ts.getD 1 0#64) ts1 ⋆ array64 (s.tl.getD 1 0#64) tl1 ⋆
      array64 (s.th.getD 1 0#64) th1 ⋆ u32PadTail (s.pool.getD 0 0#64) pool0.length ⋆
      u32PadTail (s.pool.getD 1 0#64) pool1.length ⋆ u32PadTail (s.tm.getD 1 0#64) tm1.length,
      by simp only [tMem, arrayPad_u32_unfold]; ac_rfl, fun _ hm hs hl hh hp _ _ h1 h2 => by
        simp only [tMem, hm, hs, hl, hh, hp, arrayPad_u32_unfold]; rw [h1, h2]; ac_rfl⟩
  · simp only [hpc1, htc0, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      show ¬ (1 : Nat) = 0 by decide, Nat.sub_self, ↓reduceIte]
    refine ⟨array64 (s.ts.getD 0 0#64) ts0 ⋆ array64 (s.tl.getD 0 0#64) tl0 ⋆
      array64 (s.th.getD 0 0#64) th0 ⋆ arrayPad i32 (s.tm.getD 1 0#64) tm1 ⋆
      array64 (s.ts.getD 1 0#64) ts1 ⋆ array64 (s.tl.getD 1 0#64) tl1 ⋆
      array64 (s.th.getD 1 0#64) th1 ⋆ u32PadTail (s.pool.getD 1 0#64) pool1.length ⋆
      u32PadTail (s.pool.getD 0 0#64) pool0.length ⋆ u32PadTail (s.tm.getD 0 0#64) tm0.length,
      by simp only [tMem, arrayPad_u32_unfold]; ac_rfl, fun _ hm hs hl hh hp _ _ h1 h2 => by
        simp only [tMem, hm, hs, hl, hh, hp, arrayPad_u32_unfold]; rw [h1, h2]; ac_rfl⟩
  · simp only [hpc1, htc1, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      show ¬ (1 : Nat) = 0 by decide, Nat.sub_self, ↓reduceIte]
    refine ⟨arrayPad i32 (s.tm.getD 0 0#64) tm0 ⋆ array64 (s.ts.getD 0 0#64) ts0 ⋆
      array64 (s.tl.getD 0 0#64) tl0 ⋆ array64 (s.th.getD 0 0#64) th0 ⋆
      array64 (s.ts.getD 1 0#64) ts1 ⋆ array64 (s.tl.getD 1 0#64) tl1 ⋆
      array64 (s.th.getD 1 0#64) th1 ⋆ u32PadTail (s.pool.getD 1 0#64) pool1.length ⋆
      u32PadTail (s.pool.getD 0 0#64) pool0.length ⋆ u32PadTail (s.tm.getD 1 0#64) tm1.length,
      by simp only [tMem, arrayPad_u32_unfold]; ac_rfl, fun _ hm hs hl hh hp _ _ h1 h2 => by
        simp only [tMem, hm, hs, hl, hh, hp, arrayPad_u32_unfold]; rw [h1, h2]; ac_rfl⟩

end LeanQbe.T.Examples.Arisca.Proofs.Poly
