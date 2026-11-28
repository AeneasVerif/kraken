/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.Logic.C0HeadStep
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.PrintCpp
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0HeadStep
meta import LeanQbe.T.PrintCpp

/-!
# Prototype Verification Suite: C0 Multi-Return Ergonomics (`C0ProtoMultiretTest`)

Verifies C0 extension 3 (multi-return ergonomics):
1. `C0_RET4` / `C0_TUP4` / `C0_TIE4` and `C0_TIE{2,3,4}` lvalue targets across `Parser.lean`,
   `Lower.lean`, and `c0.h`.
2. Generalized `Stmt.callStmt` `CallTarget` LHS:
   - fresh declarations: `(bool ok, u64 val, u64 pos) = fn(...);`
   - direct lvalue stores: `(h->start, h->len, ok) = fn(...);` (and `*p`, `arr[i]`, `s.f`)
   - `_` discards: `(_, val, _) = fn(...);`
3. ABI checks (`f64` rejected in multi-return, `|args| <= 6 && |rets| <= 7`, positive `6`-arg /
   `7`-ret boundary, backward compatibility for single-return `f64` and `7`-arg functions).
4. Lean `Func.Wf` (`t_wf_reify`) + `Func.wp` (`c0_hcall`) proofs with `#print axioms` strictly
   `<= [propext, Classical.choice, Quot.sound]`.
5. `PrintCpp` extraction + `main` harness for 3-way differential parity of the identical C source
   via `c0.h` under `clang -std=c99 -Wall -Wextra -Werror`, `clang++ -std=c++20`, and `PrintCpp`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.C0ProtoMultiretTest

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Frontend.C0 LeanQbe.T.C0Step LeanQbe.T.C0HeadStep

/-! ## 1. Shared C99 / C++20 / C0 Source (`c0.h` Parity + `c0_hcall` WP) -/

def sharedC0Src : String :=
"#include \"c0.h\"

typedef struct {
  u64 start;
  u64 len;
  u64 acc;
  u32 tag;
  u8 ok;
} ScanHdr;

typedef C0_RET4(bool, u64, u64, u32) scan4_res;
typedef C0_RET3(bool, u64, u64) scan3_res;
typedef C0_RET4(u8, u16, u32, u64) pack4_res;

static inline pack4_res inl_pack4(u64 x) {
  return C0_TUP4(pack4_res,
    (u8)(x & 0xFFULL),
    (u16)((x >> 8) & 0xFFFFULL),
    (u32)((x >> 24) & 0xFFFFFFFFULL),
    x * 3ULL + 1ULL);
}

scan4_res scan_step4(const u8 *buf, u64 n, u64 pos, u32 tag) {
  if (pos >= n) {
    return C0_TUP4(scan4_res, false, 0ULL, pos, tag);
  }
  u8 b = buf[pos];
  if (b == (u8)35) {
    return C0_TUP4(scan4_res, false, 0ULL, pos + 1ULL, tag);
  }
  return C0_TUP4(scan4_res, true, (u64)b, pos + 1ULL, tag + 1u);
}

scan3_res scan_u16_le3(const u8 *buf, u64 n, u64 pos) {
  if (n < 2ULL || pos > n - 2ULL) {
    return C0_TUP3(scan3_res, false, 0ULL, pos);
  }
  u64 lo = (u64)buf[pos];
  u64 hi = (u64)buf[pos + 1ULL];
  return C0_TUP3(scan3_res, true, lo | (hi << 8), pos + 2ULL);
}

u64 run_tie4_lvals(const u8 *buf, u64 n, u64 pos, ScanHdr *h) {
  bool ok = false;
  u64 next_pos = 0ULL;
  C0_TIE4(ok, h->start, next_pos, h->tag, scan_step4(buf, n, pos, h->tag));
  h->ok = ok ? (u8)1 : (u8)0;
  h->len = next_pos - pos;
  if (ok) {
    h->acc = h->acc + h->start;
    return h->start + h->len + h->acc + (u64)h->tag;
  }
  return 0ULL;
}

u64 run_tie3_inl4(const u8 *buf, u64 n, u64 pos, ScanHdr *h) {
  bool ok = false;
  C0_TIE3(ok, h->start, h->len, scan_u16_le3(buf, n, pos));
  h->ok = ok ? (u8)1 : (u8)0;
  u8 a = (u8)0;
  u16 b = (u16)0;
  u32 c = 0u;
  u64 d = 0ULL;
  C0_TIE4(a, b, c, d, inl_pack4(h->start + h->len));
  h->acc = h->acc + (u64)a + (u64)b + (u64)c + d;
  return ok ? h->acc : (u64)c;
}
"

namespace Shared
c0_decl_and_layout! shared "
#include \"c0.h\"

typedef struct {
  u64 start;
  u64 len;
  u64 acc;
  u32 tag;
  u8 ok;
} ScanHdr;

typedef C0_RET4(bool, u64, u64, u32) scan4_res;
typedef C0_RET3(bool, u64, u64) scan3_res;
typedef C0_RET4(u8, u16, u32, u64) pack4_res;

static inline pack4_res inl_pack4(u64 x) {
  return C0_TUP4(pack4_res,
    (u8)(x & 0xFFULL),
    (u16)((x >> 8) & 0xFFFFULL),
    (u32)((x >> 24) & 0xFFFFFFFFULL),
    x * 3ULL + 1ULL);
}

scan4_res scan_step4(const u8 *buf, u64 n, u64 pos, u32 tag) {
  if (pos >= n) {
    return C0_TUP4(scan4_res, false, 0ULL, pos, tag);
  }
  u8 b = buf[pos];
  if (b == (u8)35) {
    return C0_TUP4(scan4_res, false, 0ULL, pos + 1ULL, tag);
  }
  return C0_TUP4(scan4_res, true, (u64)b, pos + 1ULL, tag + 1u);
}

scan3_res scan_u16_le3(const u8 *buf, u64 n, u64 pos) {
  if (n < 2ULL || pos > n - 2ULL) {
    return C0_TUP3(scan3_res, false, 0ULL, pos);
  }
  u64 lo = (u64)buf[pos];
  u64 hi = (u64)buf[pos + 1ULL];
  return C0_TUP3(scan3_res, true, lo | (hi << 8), pos + 2ULL);
}

u64 run_tie4_lvals(const u8 *buf, u64 n, u64 pos, ScanHdr *h) {
  bool ok = false;
  u64 next_pos = 0ULL;
  C0_TIE4(ok, h->start, next_pos, h->tag, scan_step4(buf, n, pos, h->tag));
  h->ok = ok ? (u8)1 : (u8)0;
  h->len = next_pos - pos;
  if (ok) {
    h->acc = h->acc + h->start;
    return h->start + h->len + h->acc + (u64)h->tag;
  }
  return 0ULL;
}

u64 run_tie3_inl4(const u8 *buf, u64 n, u64 pos, ScanHdr *h) {
  bool ok = false;
  C0_TIE3(ok, h->start, h->len, scan_u16_le3(buf, n, pos));
  h->ok = ok ? (u8)1 : (u8)0;
  u8 a = (u8)0;
  u16 b = (u16)0;
  u32 c = 0u;
  u64 d = 0ULL;
  C0_TIE4(a, b, c, d, inl_pack4(h->start + h->len));
  h->acc = h->acc + (u64)a + (u64)b + (u64)c + d;
  return ok ? h->acc : (u64)c;
}
"

theorem inl_pack4_wf : Func.Wf inl_pack4_body := by t_wf_reify
theorem scan_step4_wf : Func.Wf scan_step4_body := by t_wf_reify
theorem scan_u16_le3_wf : Func.Wf scan_u16_le3_body := by t_wf_reify
theorem run_tie4_lvals_wf : Func.Wf run_tie4_lvals_body := by t_wf_reify
theorem run_tie3_inl4_wf : Func.Wf run_tie3_inl4_body := by t_wf_reify

#guard (do
  let tfs ← compileC0Source [] sharedC0Src
  let s1 ← PrintCpp.ppModule shared_fns
  let s2 ← PrintCpp.ppModule (tflatFnsToFns tfs)
  pure (s1 == s2)).toOption == some true

/-! ### Lean WP Proofs (`c0_hcall`) for `Shared` -/

private theorem bv8_setWidth32_eq {x : BitVec 8} {n : Nat} (hn : n < 256) :
    x.setWidth 32 = BitVec.ofNat 32 n ↔ x = BitVec.ofNat 8 n := by
  constructor <;> intro h
  · apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht
    have hx := x.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, ht]
  · subst h
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

def scanStep4Spec : Spec [i64, i64, i64, i32] [.bool, i64, i64, i32] :=
  fun (buf, n, pos, tag, ()) m Q _ =>
    ∃ (bs : List (BitVec 8)) (R : Mem 64 → Prop),
      (array (t := i8) buf bs ⋆ R) m ∧ bs.length = n.toNat ∧
      if pos.toNat < n.toNat then
        let b := bs[pos.toNat]?.getD 0#8
        if b == 35#8 then
          Q (false, 0#64, pos + 1#64, tag, ()) m
        else
          Q (true, b.setWidth 64, pos + 1#64, tag + 1#32, ()) m
      else
        Q (false, 0#64, pos, tag, ()) m

theorem scan_step4_wp (Γ : Env) :
    ∀ a m Q X, scanStep4Spec a m Q X → Func.wp Γ scan_step4_body a m Q X := by
  rintro ⟨buf, n, pos, tag, ⟨⟩⟩ m Q X ⟨bs, R, hm, hlen, hQ⟩
  unfold Func.wp scan_step4_body
  c0_hsteps_nogrp
  · have hge : ¬ pos.toNat < n.toNat := by simpa [BitVec.ule] using hc
    simp only [hge, ↓reduceIte] at hQ
    exact hQ
  · have hlt : pos.toNat < n.toNat := by omega
    have hi : pos.toNat < bs.length := by omega
    have hget : bs[pos.toNat]?.getD 0#8 = bs[pos.toNat]'hi := by
      rw [List.getElem?_eq_getElem hi, Option.getD_some]
    have hb : bs[pos.toNat]'hi = 35#8 := (bv8_setWidth32_eq (by omega)).mp hc
    simp only [hlt, ↓reduceIte, hget, hb, beq_self_eq_true] at hQ
    exact hQ
  · have hlt : pos.toNat < n.toNat := by omega
    have hi : pos.toNat < bs.length := by omega
    have hget : bs[pos.toNat]?.getD 0#8 = bs[pos.toNat]'hi := by
      rw [List.getElem?_eq_getElem hi, Option.getD_some]
    have hb : bs[pos.toNat]'hi ≠ 35#8 := fun heq =>
      hc ((bv8_setWidth32_eq (n := 35) (by decide)).mpr heq)
    have hbeq : (bs[pos.toNat]'hi == 35#8) = false := beq_false_of_ne hb
    simp only [hlt, ↓reduceIte, hget, hbeq, Bool.false_eq_true] at hQ
    exact hQ

def runTie4LvalsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (buf, n, pos, hp, ()) m Q _ =>
    ∃ (bs : List (BitVec 8)) (h : ScanHdr) (R : Mem 64 → Prop),
      (array (t := i8) buf bs ⋆ ScanHdr.At hp h ⋆ R) m ∧ bs.length = n.toNat ∧
      if pos.toNat < n.toNat then
        let b := bs[pos.toNat]?.getD 0#8
        if b == 35#8 then
          let h' := { h with start := 0#64, ok := 0#8, len := (pos + 1#64) - pos }
          ∀ m', (array (t := i8) buf bs ⋆ ScanHdr.At hp h' ⋆ R) m' → Q (0#64, ()) m'
        else
          let v := b.setWidth 64
          let len' := (pos + 1#64) - pos
          let acc' := h.acc + v
          let tag' := h.tag + 1#32
          let h' := { h with start := v, tag := tag', ok := 1#8, len := len', acc := acc' }
          ∀ m', (array (t := i8) buf bs ⋆ ScanHdr.At hp h' ⋆ R) m' →
            Q (v + len' + acc' + tag'.setWidth 64, ()) m'
      else
        let h' := { h with start := 0#64, ok := 0#8, len := pos - pos }
        ∀ m', (array (t := i8) buf bs ⋆ ScanHdr.At hp h' ⋆ R) m' → Q (0#64, ()) m'

theorem run_tie4_lvals_wp (Γ : Env)
    (hScan : Γ.Has "scan_step4" scanStep4Spec) :
    ∀ a m Q X, runTie4LvalsSpec a m Q X → Func.wp Γ run_tie4_lvals_body a m Q X := by
  rintro ⟨buf, n, pos, hp, ⟨⟩⟩ m Q X ⟨bs, h, R, hm, hlen, hQ⟩
  unfold Func.wp run_tie4_lvals_body
  c0_hsteps_nogrp
  c0_hcall hScan
  refine ⟨bs, (ScanHdr.At hp h ⋆ R), (by simpa [sep_assoc] using hm), hlen, ?_⟩
  by_cases hlt : pos.toNat < n.toNat
  · have hi : pos.toNat < bs.length := by omega
    have hget : bs[pos.toNat]?.getD 0#8 = bs[pos.toNat]'hi := by
      rw [List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [hlt, ↓reduceIte, hget] at hQ ⊢
    by_cases hb : bs[pos.toNat]'hi == 35#8
    · simp only [hb, ↓reduceIte] at hQ ⊢
      c0_hsteps!
      all_goals (try contradiction)
      exact hQ _ (by
        dsimp only [OfNat.ofNat] at hm ⊢
        simp only [ScanHdr.At, sep_emp, BitVec.ofNat_eq_ofNat] at hm ⊢
        c0_frame)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      c0_hsteps!
      all_goals (try contradiction)
      exact hQ _ (by
        dsimp only [OfNat.ofNat] at hm ⊢
        simp only [ScanHdr.At, sep_emp, BitVec.ofNat_eq_ofNat] at hm ⊢
        c0_frame)
  · simp only [hlt, ↓reduceIte] at hQ ⊢
    c0_hsteps!
    all_goals (try contradiction)
    exact hQ _ (by
      dsimp only [OfNat.ofNat] at hm ⊢
      simp only [ScanHdr.At, sep_emp, BitVec.ofNat_eq_ofNat, BitVec.sub_self] at hm ⊢
      c0_frame)

#print axioms scan_step4_wp
#print axioms run_tie4_lvals_wp

end Shared

/-! ## 2. Ergonomic `CallTarget` Syntax (Fresh Decl, LValue Store, `_` Discard) + WP (`c0_hcall`) -/

namespace Ergo

c0_decl_and_layout! ergo "
typedef struct {
  u64 start;
  u64 len;
  u64 acc;
  u32 tag;
  u8 ok;
} ErgoHdr;

typedef struct {
  u32 a;
  u32 b;
} RegPair;

(bool, u64, u64, u32) scan4_tup(const u8 *buf, u64 n, u64 pos, u32 tag) {
  if (pos >= n) {
    return (false, 0ULL, pos, tag);
  }
  u8 b = buf[pos];
  return (true, (u64)b, pos + 1ULL, tag + 1u);
}

(bool, u64, u64) scan3_tup(const u8 *buf, u64 n, u64 pos) {
  if (pos >= n) {
    return (false, 0ULL, pos);
  }
  u8 b = buf[pos];
  return (true, (u64)b + 10ULL, pos + 1ULL);
}

(u64, u64, bool) scan_bounds3(const u8 *buf, u64 n, u64 pos) {
  if (pos + 2ULL > n || n < 2ULL) {
    return (pos, 0ULL, false);
  }
  u64 lo = (u64)buf[pos];
  u64 hi = (u64)buf[pos + 1ULL];
  return (pos, lo + hi, true);
}

static inline (bool, u64, u64, u32) inl_scan4(u64 x, u32 t) {
  if (x == 0ULL) {
    return (false, 0ULL, 0ULL, t);
  }
  return (true, x * 2ULL, x + 1ULL, t + 5u);
}

u64 ergo_mixed_calls(const u8 *buf, u64 n, u64 pos, ErgoHdr *h) {
  (bool ok, u64 val, u64 next_pos) = scan3_tup(buf, n, pos);
  bool ok2 = false;
  (h->start, h->len, ok2) = scan_bounds3(buf, n, next_pos);
  (_, u64 val4, _, h->tag) = scan4_tup(buf, n, pos, h->tag);
  h->ok = (ok && ok2) ? (u8)1 : (u8)0;
  h->acc = val + val4;
  return ok ? (h->start + h->len + h->acc + (u64)h->tag) : val4;
}

u64 ergo_all_lvals_and_inl(const u8 *buf, u64 n, u64 pos, ErgoHdr *h, u64 *arr, bool *flag_out) {
  RegPair rp = {0};
  (rp.a, arr[0], *flag_out, _) = scan4_tup(buf, n, pos, h->tag);
  (_, u64 hi) = c0_umul128(arr[0] + (u64)rp.a, pos + 7ULL);
  (bool ok_i, u64 vi, _, u32 ti) = inl_scan4(pos + 1ULL, h->tag);
  h->tag = ti;
  return (ok_i ? vi : 0ULL) + hi + (u64)(*flag_out ? 1u : 0u);
}

u64 ergo_loop_mutation(const u8 *buf, u64 n, u32 tag) {
  u64 cur = 0ULL;
  u64 sum = 0ULL;
  while (cur < n) {
    (bool ok, u64 val, cur) = scan3_tup(buf, n, cur);
    if (ok) {
      sum = sum + val;
    }
    if (cur < n) {
      (bool ok, u64 v2, _, u32 t2) = scan4_tup(buf, n, cur, tag);
      if (ok) {
        sum = sum + v2 + (u64)t2;
      }
      tag = t2;
    }
  }
  return sum + (u64)tag;
}

(u8, u16, u32, u64, bool, u8, u32) max_abi_6_7(
    u8 a0, u16 a1, u32 a2, u64 a3, bool a4, u8 a5) {
  return (a0, a1, a2, a3, a4, a5, (u32)a0 + a2);
}
"

theorem scan4_tup_wf : Func.Wf scan4_tup_body := by t_wf_reify
theorem scan3_tup_wf : Func.Wf scan3_tup_body := by t_wf_reify
theorem scan_bounds3_wf : Func.Wf scan_bounds3_body := by t_wf_reify
theorem inl_scan4_wf : Func.Wf inl_scan4_body := by t_wf_reify
theorem ergo_mixed_calls_wf : Func.Wf ergo_mixed_calls_body := by t_wf_reify
theorem ergo_all_lvals_and_inl_wf : Func.Wf ergo_all_lvals_and_inl_body := by t_wf_reify
theorem ergo_loop_mutation_wf : Func.Wf ergo_loop_mutation_body := by t_wf_reify
theorem max_abi_6_7_wf : Func.Wf max_abi_6_7_body := by t_wf_reify

def scan3TupSpec : Spec [i64, i64, i64] [.bool, i64, i64] :=
  fun (buf, n, pos, ()) m Q _ =>
    ∃ (bs : List (BitVec 8)) (R : Mem 64 → Prop),
      (array (t := i8) buf bs ⋆ R) m ∧ bs.length = n.toNat ∧
      if pos.toNat < n.toNat then
        Q (true, (bs[pos.toNat]?.getD 0#8).setWidth 64 + 10#64, pos + 1#64, ()) m
      else
        Q (false, 0#64, pos, ()) m

def scanBounds3Spec : Spec [i64, i64, i64] [i64, i64, .bool] :=
  fun (buf, n, pos, ()) m Q _ =>
    ∃ (bs : List (BitVec 8)) (R : Mem 64 → Prop),
      (array (t := i8) buf bs ⋆ R) m ∧ bs.length = n.toNat ∧
      if (pos + 2#64).toNat ≤ n.toNat ∧ 2 ≤ n.toNat ∧ pos.toNat + 1 < n.toNat then
        let lo := (bs[pos.toNat]?.getD 0#8).setWidth 64
        let hi := (bs[pos.toNat + 1]?.getD 0#8).setWidth 64
        Q (pos, lo + hi, true, ()) m
      else
        Q (pos, 0#64, false, ()) m

def scan4TupSpec : Spec [i64, i64, i64, i32] [.bool, i64, i64, i32] :=
  fun (buf, n, pos, tag, ()) m Q _ =>
    ∃ (bs : List (BitVec 8)) (R : Mem 64 → Prop),
      (array (t := i8) buf bs ⋆ R) m ∧ bs.length = n.toNat ∧
      if pos.toNat < n.toNat then
        Q (true, (bs[pos.toNat]?.getD 0#8).setWidth 64, pos + 1#64, tag + 1#32, ()) m
      else
        Q (false, 0#64, pos, tag, ()) m

theorem scan3_tup_wp (Γ : Env) :
    ∀ a m Q X, scan3TupSpec a m Q X → Func.wp Γ scan3_tup_body a m Q X := by
  rintro ⟨buf, n, pos, ⟨⟩⟩ m Q X ⟨bs, R, hm, hlen, hQ⟩
  unfold Func.wp scan3_tup_body
  c0_hsteps_nogrp
  · have hge : ¬ pos.toNat < n.toNat := by simpa [BitVec.ule] using hc
    simp only [hge, ↓reduceIte] at hQ
    exact hQ
  · have hlt : pos.toNat < n.toNat := by
      have : ¬ n.toNat ≤ pos.toNat := by simpa [BitVec.ule] using hc
      omega
    have hi : pos.toNat < bs.length := by omega
    have hget : bs[pos.toNat]?.getD 0#8 = bs[pos.toNat]'hi := by
      rw [List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [hlt, ↓reduceIte, hget] at hQ
    c0_hsteps
    exact hQ

theorem scan4_tup_wp (Γ : Env) :
    ∀ a m Q X, scan4TupSpec a m Q X → Func.wp Γ scan4_tup_body a m Q X := by
  rintro ⟨buf, n, pos, tag, ⟨⟩⟩ m Q X ⟨bs, R, hm, hlen, hQ⟩
  unfold Func.wp scan4_tup_body
  c0_hsteps_nogrp
  · have hge : ¬ pos.toNat < n.toNat := by simpa [BitVec.ule] using hc
    simp only [hge, ↓reduceIte] at hQ
    exact hQ
  · have hlt : pos.toNat < n.toNat := by
      have : ¬ n.toNat ≤ pos.toNat := by simpa [BitVec.ule] using hc
      omega
    have hi : pos.toNat < bs.length := by omega
    have hget : bs[pos.toNat]?.getD 0#8 = bs[pos.toNat]'hi := by
      rw [List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [hlt, ↓reduceIte, hget] at hQ
    c0_hsteps
    exact hQ

private theorem sep_assoc5_pull (a b c d e p r : Mem 64 → Prop) {m : Mem 64}
    (h : (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ (p ⋆ r)))))) m) :
    (p ⋆ (a ⋆ (b ⋆ (c ⋆ (d ⋆ (e ⋆ r)))))) m := by
  have swapL : ∀ x y z : Mem 64 → Prop, (x ⋆ (y ⋆ z)) = (y ⋆ (x ⋆ z)) := by
    intro x y z; rw [← sep_assoc x y z, sep_comm x y, sep_assoc y x z]
  rw [swapL e p] at h
  rw [swapL d p] at h
  rw [swapL c p] at h
  rw [swapL b p] at h
  rw [swapL a p] at h
  exact h

/-- WP proof using `c0_hcall` across fresh declarations, direct lvalue stores, and `_` discards
in `ergo_mixed_calls`. -/
theorem ergo_mixed_calls_wp (Γ : Env)
    (hScan3 : Γ.Has "scan3_tup" scan3TupSpec)
    (hBounds3 : Γ.Has "scan_bounds3" scanBounds3Spec)
    (hScan4 : Γ.Has "scan4_tup" scan4TupSpec)
    (buf n pos hp : BitVec 64) (bs : List (BitVec 8)) (h : ErgoHdr) (R : Mem 64 → Prop)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hm : (array (t := i8) buf bs ⋆ ErgoHdr.At hp h ⋆ R) m)
    (hlen : bs.length = n.toNat)
    (hlt : pos.toNat < n.toNat)
    (hnext : ((pos + 1#64) + 2#64).toNat ≤ n.toNat ∧ 2 ≤ n.toNat ∧
      (pos + 1#64).toNat + 1 < n.toNat) :
    let v0 := (bs[pos.toNat]'(by omega)).setWidth 64
    let val := v0 + 10#64
    let nextPos := pos + 1#64
    let lo := (bs[(pos + 1#64).toNat]'(by omega)).setWidth 64
    let hi := (bs[(pos + 1#64).toNat + 1]'(by omega)).setWidth 64
    let tag' := h.tag + 1#32
    let h' := { h with start := nextPos, len := lo + hi, tag := tag', ok := 1#8, acc := val + v0 }
    (∀ m', (array (t := i8) buf bs ⋆ ErgoHdr.At hp h' ⋆ R) m' →
      Q (nextPos + (lo + hi) + (val + v0) + tag'.setWidth 64, ()) m') →
    Func.wp Γ ergo_mixed_calls_body (buf, n, pos, hp, ()) m Q X := by
  intro v0 val nextPos lo hi tag' h' hQ
  have hpos0 : pos.toNat < bs.length := by omega
  have hpos1 : (pos + 1#64).toNat < bs.length := by omega
  have hpos2 : (pos + 1#64).toNat + 1 < bs.length := by omega
  have hg0 : bs[pos.toNat]?.getD 0#8 = bs[pos.toNat]'hpos0 := by
    rw [List.getElem?_eq_getElem hpos0, Option.getD_some]
  have hg1 : bs[(pos + 1#64).toNat]?.getD 0#8 = bs[(pos + 1#64).toNat]'hpos1 := by
    rw [List.getElem?_eq_getElem hpos1, Option.getD_some]
  have hg2 : bs[(pos + 1#64).toNat + 1]?.getD 0#8 = bs[(pos + 1#64).toNat + 1]'hpos2 := by
    rw [List.getElem?_eq_getElem hpos2, Option.getD_some]
  unfold Func.wp ergo_mixed_calls_body
  c0_hcall hScan3
  refine ⟨bs, (ErgoHdr.At hp h ⋆ R), (by simpa [sep_assoc] using hm), hlen, ?_⟩
  simp only [hlt, ↓reduceIte, hg0]
  c0_hcall hBounds3
  refine ⟨bs, (ErgoHdr.At hp h ⋆ R), (by simpa [sep_assoc] using hm), hlen, ?_⟩
  simp only [hnext, and_self, ↓reduceIte, hg1, hg2]
  c0_hsteps!
  all_goals (try contradiction)
  c0_hcall hScan4
  refine ⟨bs, (ErgoHdr.At hp { h with start := nextPos, len := lo + hi } ⋆ R), (by
    dsimp only [nextPos, lo, hi, OfNat.ofNat] at hm ⊢
    simp only [ErgoHdr.At, sep_emp, BitVec.ofNat_eq_ofNat, sep_assoc] at hm ⊢
    exact sep_assoc5_pull _ _ _ _ _ _ _ hm), hlen, ?_⟩
  simp only [hlt, ↓reduceIte, hg0]
  c0_hsteps!
  all_goals (try contradiction)
  exact hQ _ (by
    dsimp only [h', nextPos, val, v0, lo, hi, tag', OfNat.ofNat] at hm ⊢
    simp only [ErgoHdr.At, sep_emp, BitVec.ofNat_eq_ofNat, sep_assoc] at hm ⊢
    first | exact hm | exact sep_assoc5_pull _ _ _ _ _ _ _ hm)

#print axioms scan3_tup_wp
#print axioms scan4_tup_wp
#print axioms ergo_mixed_calls_wp

end Ergo

/-! ## 3. Negative Diagnostics & Compatibility Checks -/

section Diagnostics

private def lowerC0Str (src : String) : Except String LModule := do
  let tu ← parseC0 src
  lowerTranslationUnit tu

private def errHas (src needle : String) : Bool :=
  match lowerC0Str src with
  | .ok _ => false
  | .error e => (e.splitOn needle).length > 1

-- Explicit f64 rejections in multi-return (both returns and parameters, fnDef and extern)
#guard errHas
  "typedef C0_RET2(u64, f64) r2f; r2f f(u64 x) { return C0_TUP2(r2f, x, 1.0); }" "f64"
#guard errHas
  "typedef C0_RET4(bool, u64, u32, f64) r4f;
   r4f f(u64 x) { return C0_TUP4(r4f, true, x, 0u, 1.0); }" "f64"
#guard errHas
  "(u64, f64) f(u64 x) { return (x, 1.0); }" "f64"
#guard errHas
  "typedef C0_RET2(u64, u64) r2; r2 f(u64 x, f64 y) { return C0_TUP2(r2, x, (u64)y); }" "f64"
#guard errHas
  "extern C0_RET2(u64, f64) ext_bad(u64 x); u64 g(u64 x) { return x; }" "f64"

-- ABI limit checks: |args| <= 6 and |rets| <= 7 on multi-return
#guard errHas
  "(u8, u8, u8, u8, u8, u8, u8, u8) f(u8 x) { return (x, x, x, x, x, x, x, x); }"
  "exceeds dual-arch ABI limit of 7"
#guard errHas
  "typedef C0_RET2(u64, u64) r2;
   r2 f(u64 a0, u64 a1, u64 a2, u64 a3, u64 a4, u64 a5, u64 a6) {
     return C0_TUP2(r2, a0, a6);
   }"
  "exceeding dual-arch ABI limit of 6"
#guard errHas
  "extern (u64, u64) ext7(u64 a0, u64 a1, u64 a2, u64 a3, u64 a4, u64 a5, u64 a6);
   u64 g(u64 x) { return x; }"
  "exceeding dual-arch ABI limit of 6"

-- Single-return f64 and 7-arg single-return compatibility preserved
#guard (lowerC0Str "f64 f1(f64 x, u64 y) { return x + (f64)y; }").isOk
#guard (lowerC0Str
  "u64 f7(u64 a0, u64 a1, u64 a2, u64 a3, u64 a4, u64 a5, u64 a6) {
     return a0 + a6;
   }").isOk

-- CallTarget negative checks (arity mismatch, duplicate decl, unbound lvalue)
#guard errHas
  "(bool, u64, u64) f(u64 x) { return (true, x, x + 1ULL); }
   u64 g(u64 x) { (bool ok, u64 v) = f(x); return v; }"
  "returned 3 value(s), assigned to 2"
#guard errHas
  "(u64, u64) f(u64 x) { return (x, x); }
   u64 g(u64 x) { (u64 y, u64 y) = f(x); return y; }"
  "duplicate declaration 'y'"
#guard errHas
  "(u64, u64) f(u64 x) { return (x, x); }
   u64 g(u64 x) { u64 a = 0ULL; (a, nope) = f(x); return a; }"
  "unbound local variable 'nope'"

#guard (PrintCpp.ppModule Shared.shared_fns).isOk
#guard (PrintCpp.ppModule Ergo.ergo_fns).isOk

end Diagnostics

/-! ## 4. Differential C99 / C++20 / `PrintCpp` Artifact Emitter -/

def emitNamespace (ns : String) (fns : List Fn) : Except String String := do
  let symMap ← PrintCpp.buildSymMap fns
  let decls := String.join (fns.map (PrintCpp.ppFnDecl symMap))
  let defs := String.intercalate "\n" (fns.map (PrintCpp.ppFn symMap))
  pure (s!"namespace {ns} " ++ "{\n" ++ decls ++ "\n" ++ defs ++ "\n} // namespace " ++ ns ++ "\n")

def runGenerate (outDir : String) : IO UInt32 := do
  IO.FS.writeFile s!"{outDir}/shared.c" sharedC0Src
  for (ns, fns) in [("c0_shared", Shared.shared_fns), ("c0_ergo", Ergo.ergo_fns)] do
    match emitNamespace ns fns with
    | .ok body =>
      IO.FS.writeFile s!"{outDir}/{ns}.hpp" ("#pragma once\n#include \"tqbe_rt.hpp\"\n\n" ++ body)
    | .error e => throw (IO.userError s!"emitNamespace {ns}: {e}")
  IO.println s!"Generated multiret parity fixtures in {outDir}."
  pure 0

end LeanQbeTest.T.C0ProtoMultiretTest

def main (args : List String) : IO UInt32 :=
  LeanQbeTest.T.C0ProtoMultiretTest.runGenerate (args.headD "/tmp/c0-proto-multiret")
