/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Strconv.Base

import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `strconv` Integer Core Module (`Hare.Std.Strconv`)

Implements Hare's `strconv` integer parsing & formatting core (`stou64`, `stoi64`, `stou32`,
`stoi32`, `u64tos`, `i64tos`, `u32tos`, `i32tos`) across bases `{2, 8, 10, 16}` in verified Hare
Core PHOAS with:
- Branchless constant-time arithmetic digit decode/encode and zero `.rodata` lookup tables.
- Signed/unsigned two's-complement safety without signed overflow UB (even at `INT64_MIN` /
  `INT32_MIN`) using a shared unsigned magnitude core `strconv_parse_mag` / `strconv_fmt_mag`
  within SysV x86-64 `≤ 6` GPR arg / `≤ 7` GPR ret ABI limits.
- Explicit `(T | invalid | overflow)` / `(size | invalid | truncated)` tagged error unions and
  total abort-freedom (`A := fun _ _ => False`), compiled via `ClosedModule.toT_ok <= std3`.
- Pure mathematical proofs of `parse(format(n)) = ok n` round-trip and strict lowercase/no-leading-0
  canonicality (`isCanonical s → parse s = ok v → format v = ok s`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation

/-! ## 4. Well-Formedness, Total Abort-Free WP & `ClosedModule.toT_ok` (`<= std3`) -/

section WfAndHelpers

local macro "hare_mem" : tactic =>
  `(tactic| (repeat (first | exact .head _ | assumption | apply List.Mem.tail)))

/-! ### 4a. Shared Pure BitVec & Memory Helpers -/

private def strconvDigitPackedBV (base c : BitVec 8) : BitVec 16 :=
  let x := c.setWidth 16
  let xLo := x ||| 0x20#16
  let mDig := (((47#16 - x) &&& (x - 58#16)) >>> 15) &&& 1#16
  let mHex := (((96#16 - xLo) &&& (xLo - 103#16)) >>> 15) &&& 1#16
  let inSet := mDig ||| mHex
  let dVal := ((0#16 - mDig) &&& (x - 48#16)) ||| ((0#16 - mHex) &&& (xLo - 87#16))
  let mLt := ((dVal - base.setWidth 16) >>> 15) &&& 1#16
  let ok := inSet &&& mLt
  (ok <<< 8) ||| (dVal &&& 0x0f#16)

private theorem forall_fin256 (P : Fin 256 → Prop)
    (h : ∀ hi : Fin 16, ∀ lo : Fin 16, P ⟨hi.1 * 16 + lo.1, by omega⟩) :
    ∀ i : Fin 256, P i := by
  intro i
  have hdiv : i.1 / 16 < 16 := by omega
  have hmod : i.1 % 16 < 16 := Nat.mod_lt _ (by decide)
  have heq : (⟨i.1 / 16 * 16 + i.1 % 16, by omega⟩ : Fin 256) = i := by
    apply Fin.ext; dsimp only; omega
  rw [← heq]
  exact h ⟨i.1 / 16, hdiv⟩ ⟨i.1 % 16, hmod⟩

private theorem bv8_validBase_eq (b : BitVec 8) :
    ((b == 2#8) || (b == 8#8) || (b == 10#8) || (b == 16#8)) =
      strconvValidBase (UInt8.ofBitVec b) := by
  have h256 : ∀ i : Fin 256,
      let v := BitVec.ofNat 8 i.1
      ((v == 2#8) || (v == 8#8) || (v == 10#8) || (v == 16#8)) =
        strconvValidBase (UInt8.ofBitVec v) :=
    forall_fin256 _ (by decide)
  simpa using h256 ⟨b.toNat, b.isLt⟩

private def strconvDigitPackedMatch (b c : BitVec 8) : Bool :=
  match strconvDigit? b.toNat (UInt8.ofBitVec c) with
  | none => strconvDigitPackedBV b c >>> 8 == 0#16
  | some d =>
      !(strconvDigitPackedBV b c >>> 8 == 0#16) &&
        ((strconvDigitPackedBV b c &&& 0x0f#16).setWidth 64 == BitVec.ofNat 64 d)

private theorem strconvDigitPackedBV_eq (base c : BitVec 8)
    (hb : strconvValidBase (UInt8.ofBitVec base) = true) :
    match strconvDigit? base.toNat (UInt8.ofBitVec c) with
    | none => (strconvDigitPackedBV base c >>> 8 == 0#16) = true
    | some d =>
        (strconvDigitPackedBV base c >>> 8 == 0#16) = false ∧
          (strconvDigitPackedBV base c &&& 0x0f#16).setWidth 64 = BitVec.ofNat 64 d := by
  have h2 : ∀ i : Fin 256, strconvDigitPackedMatch 2#8 (BitVec.ofNat 8 i.1) = true :=
    forall_fin256 _ (by decide)
  have h8 : ∀ i : Fin 256, strconvDigitPackedMatch 8#8 (BitVec.ofNat 8 i.1) = true :=
    forall_fin256 _ (by decide)
  have h10 : ∀ i : Fin 256, strconvDigitPackedMatch 10#8 (BitVec.ofNat 8 i.1) = true :=
    forall_fin256 _ (by decide)
  have h16 : ∀ i : Fin 256, strconvDigitPackedMatch 16#8 (BitVec.ofNat 8 i.1) = true :=
    forall_fin256 _ (by decide)
  have hbv : base = 2#8 ∨ base = 8#8 ∨ base = 10#8 ∨ base = 16#8 := by
    have := hb
    rw [← bv8_validBase_eq] at this
    simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at this
    exact this
  have hmatch : strconvDigitPackedMatch base c = true := by
    rcases hbv with rfl | rfl | rfl | rfl
    · simpa using h2 ⟨c.toNat, c.isLt⟩
    · simpa using h8 ⟨c.toNat, c.isLt⟩
    · simpa using h10 ⟨c.toNat, c.isLt⟩
    · simpa using h16 ⟨c.toNat, c.isLt⟩
  unfold strconvDigitPackedMatch at hmatch
  cases hdig : strconvDigit? base.toNat (UInt8.ofBitVec c) with
  | none =>
      rw [hdig] at hmatch
      exact hmatch
  | some d =>
      rw [hdig] at hmatch
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hmatch
      exact hmatch

private theorem bv8_strconvDigitChar (d : Nat) (hd : d < 16) :
    let d8 := BitVec.ofNat 8 d
    let over9 := ((d8 &&& 0x0f#8) + 6#8) >>> 4
    let adj := (0#8 - over9) &&& 39#8
    (d8 &&& 0x0f#8) + 48#8 + adj = (strconvDigitChar d).toBitVec := by
  have h16 : ∀ i : Fin 16,
      let d8 := BitVec.ofNat 8 i.1
      let over9 := ((d8 &&& 0x0f#8) + 6#8) >>> 4
      let adj := (0#8 - over9) &&& 39#8
      (d8 &&& 0x0f#8) + 48#8 + adj = (strconvDigitChar i.1).toBitVec := by decide
  exact h16 ⟨d, hd⟩

private theorem strconvFormatMag_len_le_64 (base : Nat) (hb : 2 ≤ base) (mag : BitVec 64) :
    (strconvFormatMag base mag.toNat).length ≤ 64 := by
  have hpow : 2 ^ 64 ≤ base ^ 64 := Nat.pow_le_pow_left hb 64
  exact strconvFormatMag_length_le hb (Nat.lt_of_lt_of_le mag.isLt hpow) (by decide)

private theorem strconvFormatMag_len_eq_succ_div {base n : Nat} (hb : 2 ≤ base) :
    (strconvFormatMag base n).length =
      1 + if n / base = 0 then 0 else (strconvFormatMagAux base hb (n / base)).length := by
  by_cases h0 : n = 0
  · subst h0; simp [strconvFormatMag, hb]
  · unfold strconvFormatMag
    simp only [hb, ↓reduceDIte, h0, ↓reduceIte, List.length_reverse]
    rw [strconvFormatMagAux_ne hb h0, List.length_cons]
    by_cases hq : n / base = 0
    · simp [hq, strconvFormatMagAux]
    · simp [hq]; omega

private theorem list_drop_take_append_drop {α : Type} (xs : List α) (p n : Nat)
    (_hle : p + n ≤ xs.length) :
    (xs.drop p).take n ++ xs.drop (p + n) = xs.drop p := by
  conv => rhs; rw [← List.take_append_drop n (xs.drop p)]
  rw [List.drop_drop]

private theorem list_set_mid_eq {α : Type} (l r : List α) (old x : α) :
    (l ++ [old] ++ r).set l.length x = l ++ [x] ++ r := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]

private theorem list_set_mid_append {α : Type} (pfx mid suf : List α) (x : α)
    (hm : 0 < mid.length) :
    (pfx ++ mid ++ suf).set (pfx.length + (mid.length - 1)) x =
      pfx ++ mid.take (mid.length - 1) ++ [x] ++ suf := by
  have hmid : mid = mid.take (mid.length - 1) ++ [mid[mid.length - 1]'(by omega)] := by
    have hd : mid.drop (mid.length - 1) = [mid[mid.length - 1]'(by omega)] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    rw [← hd, List.take_append_drop]
  have hlen : pfx.length + (mid.length - 1) = (pfx ++ mid.take (mid.length - 1)).length := by
    rw [List.length_append, List.length_take, Nat.min_eq_left (by omega)]
  have hsplit : pfx ++ mid ++ suf =
      (pfx ++ mid.take (mid.length - 1)) ++ [mid[mid.length - 1]'(by omega)] ++ suf := by
    conv => lhs; rw [hmid]
    simp only [List.append_assoc]
  rw [hsplit, hlen]
  simpa only [List.append_assoc] using
    list_set_mid_eq (pfx ++ mid.take (mid.length - 1)) suf _ x

/-! ### 4b. WP Combinators -/

private theorem wp_let {retTy t₁ t₂ : HareTy} {ρ : _} {Q : Post t₂} {Qret : Post retTy}
    {A : AbortPost} {e₁ : Expr Val Label FnSpec retTy t₁}
    {e₂ : Val t₁ → Expr Val Label FnSpec retTy t₂} {m : _root_.Mem 64}
    (h : Expr.Wp ρ (fun v m' => Expr.Wp ρ Q Qret A (e₂ v) m') Qret A e₁ m) :
    Expr.Wp ρ Q Qret A (.let_ e₁ e₂) m := h

private theorem wp_if {retTy resTy : HareTy} {ρ : _} {c : Expr Val Label FnSpec retTy .bool}
    {t e : Expr Val Label FnSpec retTy resTy} {Q : Post resTy} {Qret : Post retTy}
    {A : AbortPost} {m : _root_.Mem 64}
    (h : Expr.Wp ρ (fun b m' =>
      (b = true → Expr.Wp ρ Q Qret A t m') ∧
      (b = false → Expr.Wp ρ Q Qret A e m')) Qret A c m) :
    Expr.Wp ρ Q Qret A (.if_ c t e) m := h

private theorem wp_lnot_or {retTy : HareTy} {ρ : _} {e : Expr Val Label FnSpec retTy .bool}
    {m : _root_.Mem 64} {b0 : Bool}
    (he : ∀ (Q' : Post .bool) R A, Q' b0 m → Expr.Wp ρ Q' R A e m)
    (Q : Post .bool) (R : Post retTy) (A : AbortPost) (h : Q (!b0) m) :
    Expr.Wp ρ Q R A (Builders.lnot e) m :=
  he _ R A h

private theorem wp_or_bool {retTy : HareTy} {ρ : _} {R : Post retTy} {A : AbortPost}
    {e1 e2 : Expr Val Label FnSpec retTy .bool} {m : _root_.Mem 64} {b1 b2 : Bool}
    (h1 : ∀ (Q' : Post .bool), Q' b1 m → Expr.Wp ρ Q' R A e1 m)
    (h2 : ∀ (Q' : Post .bool), Q' b2 m → Expr.Wp ρ Q' R A e2 m)
    {Q : Post .bool} (h : Q (b1 || b2) m) :
    Expr.Wp ρ Q R A (e1 ||ₕ e2) m := by
  refine h1 _ ⟨fun ht => ?_, fun hf => ?_⟩
  · subst ht; dsimp only [Expr.Wp]; simpa using h
  · rw [hf] at h; exact h2 Q (by simpa using h)

private theorem wp_and_bool {retTy : HareTy} {ρ : _} {R : Post retTy} {A : AbortPost}
    {e1 e2 : Expr Val Label FnSpec retTy .bool} {m : _root_.Mem 64} {b1 b2 : Bool}
    (h1 : ∀ (Q' : Post .bool), Q' b1 m → Expr.Wp ρ Q' R A e1 m)
    (h2 : ∀ (Q' : Post .bool), Q' b2 m → Expr.Wp ρ Q' R A e2 m)
    {Q : Post .bool} (h : Q (b1 && b2) m) :
    Expr.Wp ρ Q R A (e1 &&ₕ e2) m := by
  refine h1 _ ⟨fun ht => ?_, fun hf => ?_⟩
  · rw [ht] at h; exact h2 Q (by simpa using h)
  · subst hf; dsimp only [Expr.Wp]; simpa using h

private theorem wp_cmp_eq8 {retTy : HareTy} {ρ : _} (b k : BitVec 8) (m : _root_.Mem 64)
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost} (h : Q (b == k) m) :
    Expr.Wp ρ Q Qret A (.var (V := Val) b ==ₕ u8 k) m := by
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  exact h

private theorem wp_cmp_gt_u64 {retTy : HareTy} {ρ : _} (a b : BitVec 64) (m : _root_.Mem 64)
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost} (h : Q (b.ult a) m) :
    Expr.Wp ρ Q Qret A (.var (V := Val) (t := .u64) a >ₕ .var b) m := by
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, IntTy.isSigned]
  simpa using h

private theorem wp_cmp_eq_u64 {retTy : HareTy} {ρ : _} (a b : BitVec 64) (m : _root_.Mem 64)
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost} (h : Q (a == b) m) :
    Expr.Wp ρ Q Qret A (.var (V := Val) (t := .u64) a ==ₕ .var b) m := by
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  exact h

private theorem wp_strconvValidBase {retTy : HareTy} {ρ : _} (b : BitVec 8)
    (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (strconvValidBase (UInt8.ofBitVec b)) m) :
    Expr.Wp ρ Q Qret A (strconvValidBaseExpr (V := Val) b) m := by
  unfold strconvValidBaseExpr
  refine wp_or_bool (b1 := b == 2#8) (b2 := (b == 8#8) || ((b == 10#8) || (b == 16#8)))
    (fun _ h' => wp_cmp_eq8 b 2#8 m h')
    (fun _ h' => wp_or_bool (b1 := b == 8#8) (b2 := (b == 10#8) || (b == 16#8))
      (fun _ h'' => wp_cmp_eq8 b 8#8 m h'')
      (fun _ h'' => wp_or_bool (b1 := b == 10#8) (b2 := b == 16#8)
        (fun _ h3 => wp_cmp_eq8 b 10#8 m h3)
        (fun _ h3 => wp_cmp_eq8 b 16#8 m h3) h'') h') ?_
  simp only [← Bool.or_assoc, bv8_validBase_eq]
  exact h

private theorem unwindIfNever_nil (r : HareTy) (K : _root_.Mem 64 → Prop) (m : _root_.Mem 64) :
    unwindIfNever r [] K m ↔ K m := by
  cases r <;> rfl

private theorem wp_call2_vc {retTy r t₁ t₂ : HareTy}
    (f : FnSpec [t₁, t₂] r) (a : Val t₁) (b : Val t₂) (m : _root_.Mem 64)
    {Q : Post r} {Qret : Post retTy} {A : AbortPost}
    (h : f (a, (b, ())) m Q A) :
    Expr.Wp [] Q Qret A (.call f (.cons (.var a) (.cons (.var b) .nil))) m := by
  dsimp only [Expr.Wp, ExprList.Wp]
  rw [unwindIfNever_nil]
  exact ⟨Q, A, h, fun _ _ hp => hp, fun _ _ ha => ha⟩

private theorem wp_call4_eval {retTy r t₁ t₂ t₃ t₄ : HareTy}
    (f : FnSpec [t₁, t₂, t₃, t₄] r)
    {e₁ : Expr Val Label FnSpec retTy t₁} {e₂ : Expr Val Label FnSpec retTy t₂}
    {e₃ : Expr Val Label FnSpec retTy t₃} {e₄ : Expr Val Label FnSpec retTy t₄}
    {m : _root_.Mem 64} {Q : Post r} {Qret : Post retTy} {A : AbortPost}
    {v₁ : Val t₁} {v₂ : Val t₂} {v₃ : Val t₃} {v₄ : Val t₄}
    (h₁ : ∀ Q' : Post t₁, Q' v₁ m → Expr.Wp [] Q' Qret A e₁ m)
    (h₂ : ∀ Q' : Post t₂, Q' v₂ m → Expr.Wp [] Q' Qret A e₂ m)
    (h₃ : ∀ Q' : Post t₃, Q' v₃ m → Expr.Wp [] Q' Qret A e₃ m)
    (h₄ : ∀ Q' : Post t₄, Q' v₄ m → Expr.Wp [] Q' Qret A e₄ m)
    (hf : f (v₁, (v₂, (v₃, (v₄, ())))) m Q A) :
    Expr.Wp [] Q Qret A (.call f (.cons e₁ (.cons e₂ (.cons e₃ (.cons e₄ .nil))))) m := by
  dsimp only [Expr.Wp, ExprList.Wp]
  refine h₁ _ (h₂ _ (h₃ _ (h₄ _ ?_)))
  rw [unwindIfNever_nil]
  exact ⟨Q, A, hf, fun _ _ hp => hp, fun _ _ ha => ha⟩

private theorem wp_let_val {retTy t₁ t₂ : HareTy} {ρ : _}
    {e₁ : Expr Val Label FnSpec retTy t₁} {e₂ : Val t₁ → Expr Val Label FnSpec retTy t₂}
    {Q : Post t₂} {Qret : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    {v₁ : Val t₁}
    (he : ∀ (Q' : Post t₁), Q' v₁ m → Expr.Wp ρ Q' Qret A e₁ m)
    (hk : Expr.Wp ρ Q Qret A (e₂ v₁) m) :
    Expr.Wp ρ Q Qret A (.let_ e₁ e₂) m :=
  he _ hk

private theorem wp_let_proj2_1 {retTy t₁ t₂ t : HareTy} {ρ : _}
    {a : Val t₁} {b : Val t₂} {e₂ : Val t₁ → Expr Val Label FnSpec retTy t}
    {Q : Post t} {Qret : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (hk : Expr.Wp ρ Q Qret A (e₂ a) m) :
    Expr.Wp ρ Q Qret A
      (.let_ (.projTuple .here (.var (V := Val) (t := .tuple [t₁, t₂]) (a, (b, ())))) e₂) m :=
  hk

private theorem wp_let_proj2_2 {retTy t₁ t₂ t : HareTy} {ρ : _}
    {a : Val t₁} {b : Val t₂} {e₂ : Val t₂ → Expr Val Label FnSpec retTy t}
    {Q : Post t} {Qret : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (hk : Expr.Wp ρ Q Qret A (e₂ b) m) :
    Expr.Wp ρ Q Qret A
      (.let_ (.projTuple (.there .here)
        (.var (V := Val) (t := .tuple [t₁, t₂]) (a, (b, ())))) e₂) m :=
  hk

private theorem wp_if_eval {retTy resTy : HareTy} {ρ : _}
    {c : Expr Val Label FnSpec retTy .bool}
    {t e : Expr Val Label FnSpec retTy resTy}
    {Q : Post resTy} {Qret : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    {b0 : Bool}
    (hc : ∀ (Q' : Post .bool), Q' b0 m → Expr.Wp ρ Q' Qret A c m)
    (ht : b0 = true → Expr.Wp ρ Q Qret A t m)
    (he : b0 = false → Expr.Wp ρ Q Qret A e m) :
    Expr.Wp ρ Q Qret A (.if_ c t e) m :=
  hc _ ⟨ht, he⟩

private theorem wp_loop_pair {retTy t₁ t₂ t : HareTy} {Q : Post t} {R : Post retTy}
    {A : AbortPost} {e₁ : Expr Val Label FnSpec retTy t₁} {e₂ : Expr Val Label FnSpec retTy t₂}
    {body : Label (.tuple [t₁, t₂]) → Label t → Val (.tuple [t₁, t₂]) →
      Expr Val Label FnSpec retTy (.tuple [t₁, t₂])} {m : _root_.Mem 64}
    {a : Val t₁} {b : Val t₂}
    (he₁ : ∀ Q' : Post t₁, Q' a m → Expr.Wp [] Q' R A e₁ m)
    (he₂ : ∀ Q' : Post t₂, Q' b m → Expr.Wp [] Q' R A e₂ m)
    (h : ∀ Inv : Post (.tuple [t₁, t₂]),
      (∀ s m', Expr.Wp [] Inv R A (body (0, Inv) (0, Q) s) m' → Inv s m') →
      Inv (a, (b, ())) m) :
    Expr.Wp [] Q R A (.loop (.mkTuple (.cons e₁ (.cons e₂ .nil))) body) m := by
  dsimp only [Expr.Wp, ExprList.Wp]
  exact he₁ _ (he₂ _ h)

private theorem bv_signExtend_self {w : Nat} (x : BitVec w) : x.signExtend w = x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend]
  simp

private theorem evalIntCast_u64_i64 (x : BitVec 64) :
    evalIntCast .u64 .i64 x = x := BitVec.setWidth_eq x

private theorem evalIntCast_u64_u32 (x : BitVec 64) :
    evalIntCast .u64 .u32 x = x.setWidth 32 := rfl

private theorem evalIntCast_u32_i32 (x : BitVec 32) :
    evalIntCast .u32 .i32 x = x := BitVec.setWidth_eq x

private theorem wp_jump_break {retTy s t : HareTy} {e : Expr Val Label FnSpec retTy t}
    {Inv : Post s} {Q : Post t} {R : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (h : Expr.Wp [] Q R A e m) :
    Expr.Wp [] Inv R A (.jump (0, Q) e) m := by
  dsimp only [Expr.Wp, unwind]
  exact h

private theorem wp_match_here {retTy r t : HareTy} {ts : List HareTy}
    {v : Val t} {br : Val t → Expr Val Label FnSpec retTy r}
    {rest : MatchArms Val Label FnSpec retTy r ts}
    {Q : Post r} {Qret : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (h : Expr.Wp [] Q Qret A (br v) m) :
    MatchArms.Wp [] Q Qret A (ValTagged.inj .here v) (.cons br rest) m := h

private theorem wp_sliceLen {retTy : HareTy} {ρ : _} (t : HareTy) (s : SliceVal)
    (m : _root_.Mem 64) {Q : Post .size} {Qret : Post retTy} {A : AbortPost}
    (h : Q s.len m) :
    Expr.Wp ρ Q Qret A (.sliceLen (.var (t := .slice t) (V := Val) s)) m := h

private theorem wp_sliceIndexByte {retTy : HareTy} {ρ : _} {s : SliceVal} {bs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} (i : BitVec 64) (hi : i.toNat < bs.length)
    (hm : (sliceBytes s bs ⋆ R) m) {Q : Post .u8} {Qret : Post retTy} {A : AbortPost}
    (h : Q bs[i.toNat].toBitVec m) :
    Expr.Wp ρ Q Qret A (.sliceIndex (.var (V := Val) s) (.var (V := Val) i)) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hlt : i.toNat < s.len.toNat := hProps.2.1 ▸ hi
  dsimp only [Expr.Wp]
  simp only [hlt, ↓reduceIte]
  obtain ⟨p, hp, hld⟩ := loadHare_sliceBytes hi hm
  exact ⟨p, bs[i.toNat].toBitVec, hp, hld, h⟩

private theorem wp_sliceIndexByte_const {retTy : HareTy} {ρ : _} {s : SliceVal}
    {bs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (i : BitVec 64) (hi : i.toNat < bs.length)
    (hm : (sliceBytes s bs ⋆ R) m) {Q : Post .u8} {Qret : Post retTy} {A : AbortPost}
    (h : Q bs[i.toNat].toBitVec m) :
    Expr.Wp ρ Q Qret A (.sliceIndex (.var (V := Val) s) (.const (t := .size) i)) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hlt : i.toNat < s.len.toNat := hProps.2.1 ▸ hi
  dsimp only [Expr.Wp]
  simp only [hlt, ↓reduceIte]
  obtain ⟨p, hp, hld⟩ := loadHare_sliceBytes hi hm
  exact ⟨p, bs[i.toNat].toBitVec, hp, hld, h⟩

private theorem wp_sliceStoreByte_idx {retTy : HareTy} {ρ : _} {s : SliceVal}
    {bs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (i : BitVec 64) (v : BitVec 8) (hi : i.toNat < bs.length)
    (hm : (sliceBytes s bs ⋆ R) m) {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (hCont : ∀ m', (sliceBytes s (bs.set i.toNat (UInt8.ofBitVec v)) ⋆ R) m' → Q () m') :
    Expr.Wp ρ Q Qret A
      (.sliceStore (.var (V := Val) s) (.var (V := Val) i) (.var (t := .u8) (V := Val) v)) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hlt : i.toNat < s.len.toNat := hProps.2.1 ▸ hi
  dsimp only [Expr.Wp]
  simp only [hlt, ↓reduceIte]
  obtain ⟨p, hp, hok, hm1⟩ := store_sliceBytes v hi hm
  exact ⟨p, hp, hok, hCont _ hm1⟩

private theorem wp_sliceStoreByte_const {retTy : HareTy} {ρ : _} {s : SliceVal}
    {bs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (i : BitVec 64) (v : BitVec 8) (hi : i.toNat < bs.length)
    (hm : (sliceBytes s bs ⋆ R) m) {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (hCont : ∀ m', (sliceBytes s (bs.set i.toNat (UInt8.ofBitVec v)) ⋆ R) m' → Q () m') :
    Expr.Wp ρ Q Qret A
      (.sliceStore (.var (V := Val) s) (.const (t := .size) i) (.const (t := .u8) v)) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hlt : i.toNat < s.len.toNat := hProps.2.1 ▸ hi
  dsimp only [Expr.Wp]
  simp only [hlt, ↓reduceIte]
  obtain ⟨p, hp, hok, hm1⟩ := store_sliceBytes v hi hm
  exact ⟨p, hp, hok, hCont _ hm1⟩

private theorem wp_let_if_const {retTy t₁ t₂ : HareTy} {ρ : _}
    {c : Expr Val Label FnSpec retTy .bool} {v₁ v₂ : Val t₁}
    {e₂ : Val t₁ → Expr Val Label FnSpec retTy t₂}
    {Q : Post t₂} {Qret : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    {b0 : Bool}
    (hc : ∀ (Q' : Post .bool), Q' b0 m → Expr.Wp ρ Q' Qret A c m)
    (ht : b0 = true → Expr.Wp ρ Q Qret A (e₂ v₁) m)
    (he : b0 = false → Expr.Wp ρ Q Qret A (e₂ v₂) m) :
    Expr.Wp ρ Q Qret A (.let_ (.if_ c (.const v₁) (.const v₂)) e₂) m :=
  hc _ ⟨ht, he⟩

private theorem wp_loop_pair_init {retTy t₁ t₂ t : HareTy} {Q : Post t} {R : Post retTy}
    {A : AbortPost} (a : Val t₁) (b : Val t₂)
    {body : Label (.tuple [t₁, t₂]) → Label t → Val (.tuple [t₁, t₂]) →
      Expr Val Label FnSpec retTy (.tuple [t₁, t₂])} {m : _root_.Mem 64}
    (h : ∀ Inv : Post (.tuple [t₁, t₂]),
      (∀ s m', Expr.Wp [] Inv R A (body (0, Inv) (0, Q) s) m' → Inv s m') →
      Inv (a, (b, ())) m) :
    Expr.Wp [] Q R A
      (.loop (.mkTuple (.cons (.const a) (.cons (.const b) .nil))) body) m := h

private theorem valTuple_get2_1 {t₁ t₂ : HareTy} (a : Val t₁) (b : Val t₂) :
    ValTuple.get (ts := [t₁, t₂]) (a, (b, ())) .here = a := rfl

private theorem valTuple_get2_2 {t₁ t₂ : HareTy} (a : Val t₁) (b : Val t₂) :
    ValTuple.get (ts := [t₁, t₂]) (a, (b, ())) (.there .here) = b := rfl

private theorem wp_fst_ltLen {retTy t t₂ : HareTy} {s : SliceVal}
    (st : BitVec 64 × (Val t₂ × Unit)) (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (h : Q (st.1.ult s.len) m) :
    Expr.Wp [] Q Qret A
      (Builders.cmp .lt (.projTuple .here (.var (V := Val) (t := .tuple [.size, t₂]) st))
        (.sliceLen (.var (V := Val) (t := .slice t) s))) m := h

private theorem wp_fst_ltVar {retTy t₂ : HareTy} (st : BitVec 64 × (Val t₂ × Unit))
    (b : BitVec 64) (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q (st.1.ult b) m) :
    Expr.Wp [] Q Qret A
      (Builders.cmp .lt (.projTuple .here (.var (V := Val) (t := .tuple [.size, t₂]) st))
        (.var (V := Val) (t := .size) b)) m := h

private theorem wp_fst_gt0 {retTy t₂ : HareTy} (st : BitVec 64 × (Val t₂ × Unit))
    (m : _root_.Mem 64) {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (h : Q ((0#64 : BitVec 64).ult st.1) m) :
    Expr.Wp [] Q Qret A
      (Builders.cmp .gt (.projTuple .here (.var (V := Val) (t := .tuple [.u64, t₂]) st))
        (u64 0#64)) m := h

private theorem wp_jump_ret {retTy : HareTy} {e : Expr Val Label FnSpec retTy retTy}
    {Q : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (h : Expr.Wp [] Q Q A e m) :
    Expr.Wp [] Q Q A (.jump (0, Q) e) m := by
  dsimp only [Expr.Wp, unwind]
  exact h

private theorem wp_jump_cont {retTy t₁ t₂ : HareTy}
    {e : Expr Val Label FnSpec retTy (.tuple [t₁, t₂])}
    {Inv : Post (.tuple [t₁, t₂])} {Q : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (h : Expr.Wp [] Inv Q A e m) :
    Expr.Wp [] Inv Q A (.jump (0, Inv) e) m := by
  dsimp only [Expr.Wp, unwind]
  exact h

/-! ### 4c. Well-Formedness Proofs (`strconvMod_wf`) -/

private theorem strconvValidBaseExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {b₁ : V₁ .u8} {b₂ : V₂ .u8} (hb : ⟨.u8, b₁, b₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (strconvValidBaseExpr b₁) (strconvValidBaseExpr b₂) := by
  unfold strconvValidBaseExpr Expr.or_
  repeat (first
    | exact .var hb
    | exact .const _
    | refine .if_ ?_ ?_ ?_
    | refine .binop _ ?_ ?_)

private theorem strconvDigitPackedExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {b₁ : V₁ .u8} {b₂ : V₂ .u8} {c₁ : V₁ .u8} {c₂ : V₂ .u8}
    (hb : ⟨.u8, b₁, b₂⟩ ∈ Gv) (hc : ⟨.u8, c₁, c₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (strconvDigitPackedExpr b₁ c₁) (strconvDigitPackedExpr b₂ c₂) := by
  unfold strconvDigitPackedExpr
  repeat (first
    | exact .var (by hare_mem)
    | exact .const _
    | refine .let_ ?_ fun _ _ => ?_
    | refine .cast _ ?_
    | refine .binop _ ?_ ?_)

private theorem strconvParseMagBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u8, .u8] .u16} {f₂ : F₂ [.u8, .u8] .u16} (hf : ⟨([.u8, .u8], .u16), f₁, f₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    {st₁ : V₁ .size} {st₂ : V₂ .size} (hst : ⟨.size, st₁, st₂⟩ ∈ Gv)
    {b₁ : V₁ .u8} {b₂ : V₂ .u8} (hb : ⟨.u8, b₁, b₂⟩ ∈ Gv)
    {lm₁ : V₁ .u64} {lm₂ : V₂ .u64} (hlm : ⟨.u64, lm₁, lm₂⟩ ∈ Gv) :
    Expr.Wf Gv Gl Gf
      (strconvParseMagBody f₁ s₁ st₁ b₁ lm₁) (strconvParseMagBody f₂ s₂ st₂ b₂ lm₂) := by
  unfold strconvParseMagBody Expr.forWhile Expr.mkTagged Expr.or_ Expr.and_
  refine .if_ (.unop _ (strconvValidBaseExpr_wf hb)) (.cast _ (.const _)) ?_
  refine .if_ (.binop _ (.sliceLen (.var hs)) (.var hst)) (.cast _ (.const _)) ?_
  refine .let_ (.cast _ (.var hb)) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.var (.head _))) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.var (by hare_mem))) fun _ _ => ?_
  refine Expr.Wf.loop (.mkTuple (.cons (.var (by hare_mem)) (.cons (.const _) .nil)))
    fun _ _ _ _ _ _ => ?_
  refine .if_ (.binop _ (.projTuple _ (.var (.head _))) (.sliceLen (.var (by hare_mem)))) ?_
    (.jump (by simp) (.cast _ (.projTuple _ (.var (.head _)))))
  refine .let_ (.projTuple _ (.var (.head _))) fun _ _ =>
    .let_ (.projTuple _ (.var (by hare_mem))) fun _ _ =>
    .let_ (.sliceIndex (.var (by hare_mem)) (.var (by hare_mem))) fun _ _ =>
    .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (.head _)) .nil))) fun _ _ => ?_
  refine .if_ (.binop _ (.binop _ (.var (.head _)) (.const _)) (.const _))
    (.jump (by simp) (.cast _ (.const _))) ?_
  refine .let_ (.cast _ (.binop _ (.var (.head _)) (.const _))) fun _ _ => ?_
  refine .if_
    (.if_ (.binop _ (.var (by hare_mem)) (.var (by hare_mem))) (.const _)
      (.if_ (.binop _ (.var (by hare_mem)) (.var (by hare_mem)))
        (.binop _ (.var (.head _)) (.var (by hare_mem))) (.const _)))
    (.jump (by simp) (.cast _ (.const _)))
    (.jump (by simp) (.mkTuple
      (.cons (.binop _ (.var (by hare_mem)) (.const _))
        (.cons (.binop _ (.binop _ (.var (by hare_mem)) (.var (by hare_mem)))
          (.var (.head _))) .nil))))

private theorem strconvFmtMagBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)} (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv)
    {m₁ : V₁ .u64} {m₂ : V₂ .u64} (hm : ⟨.u64, m₁, m₂⟩ ∈ Gv)
    {n₁ : V₁ .u8} {n₂ : V₂ .u8} (hn : ⟨.u8, n₁, n₂⟩ ∈ Gv)
    {b₁ : V₁ .u8} {b₂ : V₂ .u8} (hb : ⟨.u8, b₁, b₂⟩ ∈ Gv) :
    Expr.Wf Gv Gl Gf (strconvFmtMagBody d₁ m₁ n₁ b₁) (strconvFmtMagBody d₂ m₂ n₂ b₂) := by
  unfold strconvFmtMagBody Expr.forWhile Expr.mkTagged Expr.seq Expr.voidLit
  refine .if_ (.unop _ (strconvValidBaseExpr_wf hb)) (.cast _ (.const _)) ?_
  refine .let_ (.cast _ (.var hb)) fun _ _ => ?_
  refine .let_ (.loop (.mkTuple (.cons (.binop _ (.var (by hare_mem)) (.var (.head _)))
      (.cons (.const _) .nil))) fun _ _ _ _ _ _ =>
    .if_ (.binop _ (.projTuple _ (.var (.head _))) (.const _))
      (.let_ (.projTuple _ (.var (.head _))) fun _ _ =>
        .let_ (.projTuple _ (.var (by hare_mem))) fun _ _ =>
        .jump (by simp) (.mkTuple
          (.cons (.binop _ (.var (by hare_mem)) (.var (by hare_mem)))
            (.cons (.binop _ (.var (.head _)) (.const _)) .nil))))
      (.jump (by simp) (.projTuple _ (.var (.head _))))) fun _ _ => ?_
  refine .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _) (.const _))
    fun _ _ => ?_
  refine .let_ (.binop _ (.var (.head _)) (.var (by hare_mem))) fun _ _ => ?_
  refine .if_ (.binop _ (.sliceLen (.var (by hare_mem))) (.var (.head _)))
    (.cast _ (.const _)) ?_
  refine .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _))
      (.sliceStore (.var (by hare_mem)) (.const _) (.const _)) (.const _)) fun _ _ => ?_
  refine Expr.Wf.loop (.mkTuple (.cons (.const _) (.cons (.var (by hare_mem)) .nil)))
    fun _ _ _ _ _ _ => ?_
  refine .if_ (.binop _ (.projTuple _ (.var (.head _))) (.var (by hare_mem))) ?_
    (.jump (by simp) (.cast _ (.var (by hare_mem))))
  refine .let_ (.projTuple _ (.var (.head _))) fun _ _ =>
    .let_ (.projTuple _ (.var (by hare_mem))) fun _ _ =>
    .let_ (.cast _ (.binop _ (.var (.head _)) (.var (by hare_mem)))) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.var (.head _)) (.const _)) (.const _)) (.const _))
      fun _ _ =>
    .let_ (.binop _ (.binop _ (.const _) (.var (.head _))) (.const _)) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.const _))
      (.var (.head _))) fun _ _ =>
    .let_ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.var (by hare_mem)))
      fun _ _ =>
    .let_ (.sliceStore (.var (by hare_mem)) (.var (.head _)) (.var (by hare_mem))) fun _ _ =>
    .jump (by simp) (.mkTuple
      (.cons (.binop _ (.var (by hare_mem)) (.const _))
        (.cons (.binop _ (.var (by hare_mem)) (.var (by hare_mem))) .nil)))

private theorem strconvStoi64Body_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.slice .u8, .size, .u8, .u64] StrconvU64RetTy}
    {f₂ : F₂ [.slice .u8, .size, .u8, .u64] StrconvU64RetTy}
    (hf : ⟨([.slice .u8, .size, .u8, .u64], StrconvU64RetTy), f₁, f₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    {b₁ : V₁ .u8} {b₂ : V₂ .u8} (hb : ⟨.u8, b₁, b₂⟩ ∈ Gv) :
    Expr.Wf Gv Gl Gf (strconvStoi64Body f₁ s₁ b₁) (strconvStoi64Body f₂ s₂ b₂) := by
  unfold strconvStoi64Body strconvCall4 Expr.mkTagged
  refine .if_ (.unop _ (strconvValidBaseExpr_wf hb)) (.cast _ (.const _)) ?_
  refine .if_ (.binop _ (.sliceLen (.var hs)) (.const _)) (.cast _ (.const _)) ?_
  refine .let_ (.sliceIndex (.var hs) (.const _)) fun _ _ =>
    .if_ (.binop _ (.var (.head _)) (.const _))
      (.let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.const _)
        (.cons (.var (by hare_mem)) (.cons (.const _) .nil))))) fun _ _ =>
        .match_ (.var (.head _))
          (.cons (fun _ _ => .cast _ (.cast _ (.binop _ (.const _) (.var (.head _)))))
          (.cons (fun _ _ => .cast _ (.const _))
          (.cons (fun _ _ => .cast _ (.const _)) .nil))))
      (.let_ (.if_ (.binop _ (.var (.head _)) (.const _)) (.const _) (.const _)) fun _ _ =>
        .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (.head _))
          (.cons (.var (by hare_mem)) (.cons (.const _) .nil))))) fun _ _ =>
        .match_ (.var (.head _))
          (.cons (fun _ _ => .cast _ (.cast _ (.var (.head _))))
          (.cons (fun _ _ => .cast _ (.const _))
          (.cons (fun _ _ => .cast _ (.const _)) .nil))))

private theorem strconvStoi32Body_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.slice .u8, .size, .u8, .u64] StrconvU64RetTy}
    {f₂ : F₂ [.slice .u8, .size, .u8, .u64] StrconvU64RetTy}
    (hf : ⟨([.slice .u8, .size, .u8, .u64], StrconvU64RetTy), f₁, f₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    {b₁ : V₁ .u8} {b₂ : V₂ .u8} (hb : ⟨.u8, b₁, b₂⟩ ∈ Gv) :
    Expr.Wf Gv Gl Gf (strconvStoi32Body f₁ s₁ b₁) (strconvStoi32Body f₂ s₂ b₂) := by
  unfold strconvStoi32Body strconvCall4 Expr.mkTagged
  refine .if_ (.unop _ (strconvValidBaseExpr_wf hb)) (.cast _ (.const _)) ?_
  refine .if_ (.binop _ (.sliceLen (.var hs)) (.const _)) (.cast _ (.const _)) ?_
  refine .let_ (.sliceIndex (.var hs) (.const _)) fun _ _ =>
    .if_ (.binop _ (.var (.head _)) (.const _))
      (.let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.const _)
        (.cons (.var (by hare_mem)) (.cons (.const _) .nil))))) fun _ _ =>
        .match_ (.var (.head _))
          (.cons (fun _ _ => .let_ (.cast _ (.var (.head _))) fun _ _ =>
            .cast _ (.cast _ (.binop _ (.const _) (.var (.head _)))))
          (.cons (fun _ _ => .cast _ (.const _))
          (.cons (fun _ _ => .cast _ (.const _)) .nil))))
      (.let_ (.if_ (.binop _ (.var (.head _)) (.const _)) (.const _) (.const _)) fun _ _ =>
        .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (.head _))
          (.cons (.var (by hare_mem)) (.cons (.const _) .nil))))) fun _ _ =>
        .match_ (.var (.head _))
          (.cons (fun _ _ => .cast _ (.cast _ (.cast _ (.var (.head _)))))
          (.cons (fun _ _ => .cast _ (.const _))
          (.cons (fun _ _ => .cast _ (.const _)) .nil))))

/-- Well-formedness of `strconvMod` (`<= std3`). -/
public theorem strconvMod_wf : strconvMod.Wf := by
  intro V₁ V₂ L₁ L₂ F₁ F₂
  unfold strconvMod
  refine .letFn _ (fun _ _ => strconvDigitPackedExpr_wf (.head _) (.tail _ (.head _)))
    fun _ _ => ?_
  refine .letFn _ (fun _ _ => strconvParseMagBody_wf (.head _) (.head _)
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))))
    fun _ _ => ?_
  refine .letFn _ (fun _ _ => strconvFmtMagBody_wf (.head _) (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _))))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by unfold strconvCall4; hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => strconvStoi64Body_wf (.tail _ (.tail _ (.head _))) (.head _)
    (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by
    unfold strconvStou32Body strconvCall4 Expr.mkTagged; hare_wf) fun _ _ => ?_
  refine .letFn _
    (fun _ _ => strconvStoi32Body_wf (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (.head _) (.tail _ (.head _)))
    fun _ _ => ?_
  refine .letFn _ (fun _ _ => by unfold strconvCall4; hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by
    unfold strconvI64tosBody strconvCall4; hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by unfold strconvCall4; hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by
    unfold strconvI32tosBody strconvCall4; hare_wf) fun _ _ => ?_
  refine .export_ ?_
  repeat (first
    | exact LeanQbe.T.Frontend.Hare.TRel.nil_wf
    | apply LeanQbe.T.Frontend.Hare.TRel.cons_wf
    | exact .head _
    | apply List.Mem.tail)

/-! ### 4d. WP Correctness Proofs (`strconvMod_wp`, `strconvMod_toT_ok <= std3`) -/

private def strconvDigitSpec : FnSpec [.u8, .u8] .u16 :=
  fun (base, c, ()) m Q _ => Q (strconvDigitPackedBV base c) m

private theorem strconvDigitBody_wp {retTy : HareTy} (base c : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .u16) (R : Post retTy) (A : AbortPost) (h : Q (strconvDigitPackedBV base c) m) :
    Expr.Wp [] Q R A (strconvDigitPackedExpr (V := Val) base c) m := by
  unfold strconvDigitPackedExpr
  dsimp only [Expr.Wp, BinOp.wp, CastOp.wp, shrWp, shlWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h15 : (15#32 : BitVec 32).toNat < IntTy.u16.width := by decide
  have h8 : (8#32 : BitVec 32).toNat < IntTy.u16.width := by decide
  intro r1 hr1; rw [hr1 h15]
  intro r2 hr2; rw [hr2 h15]
  intro r3 hr3; rw [hr3 h15]
  intro r4 hr4; rw [hr4 h8]
  unfold evalShrExact evalShlExact evalIntCast
  simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
  exact h

private theorem strconvParseMagBody_wp {s : SliceVal} {start : BitVec 64}
    {base : BitVec 8} {limit : BitVec 64} {m : _root_.Mem 64}
    {Q : Post StrconvU64RetTy} {A : AbortPost}
    (h : strconvParseMagSpec (s, start, base, limit, ()) m Q A) :
    Expr.Wp [] Q Q A (strconvParseMagBody (V := Val) strconvDigitSpec s start base limit) m := by
  rcases h with ⟨sbs, R, hm, hQ⟩
  have hProps := sliceBytes_props_of_sep hm
  have hsLen : s.len.toNat = sbs.length := hProps.2.1
  have hsLt : sbs.length < 2 ^ 64 := hProps.2.2
  unfold strconvParseMagBody
  unfold strconvParseMagPure at hQ
  simp only [UInt8.toNat_ofBitVec] at hQ
  refine wp_if (wp_lnot_or (fun _ R' A' h' => wp_strconvValidBase base m h') _ Q A ?_)
  by_cases hvb : strconvValidBase (UInt8.ofBitVec base) = true
  · have hbnds := strconvValidBase_le hvb
    rw [UInt8.toNat_ofBitVec] at hbnds
    have hvbBV : (!strconvValidBase (UInt8.ofBitVec base)) = false := by simp [hvb]
    simp only [hvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hQ
    refine ⟨fun hf => by rw [hvbBV] at hf; contradiction, fun _ => ?_⟩
    by_cases hEmpty : sbs.length ≤ start.toNat
    · have hUle : s.len.ule start = true := by simp [BitVec.ule, hsLen, hEmpty]
      have hDropNil : (sbs.drop start.toNat).isEmpty = true := by
        rw [List.isEmpty_iff, List.drop_eq_nil_of_le hEmpty]
      simp only [hDropNil, ↓reduceIte] at hQ
      refine wp_if_eval (b0 := true) (fun Q' hQ' => ?_) (fun _ => hQ) (by simp)
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
      rw [hUle]; exact hQ'
    · have hLtStart : start.toNat < sbs.length := Nat.lt_of_not_le hEmpty
      have hUle : s.len.ule start = false := by simp [BitVec.ule, hsLen, hEmpty]
      have hDropNe : (sbs.drop start.toNat).isEmpty = false := by
        cases hd : sbs.drop start.toNat with
        | nil =>
            have := List.length_drop (i := start.toNat) (l := sbs)
            rw [hd] at this; simp at this; omega
        | cons _ _ => rfl
      simp only [hDropNe, Bool.false_eq_true, ↓reduceIte] at hQ
      refine wp_if_eval (b0 := false) (fun Q' hQ' => ?_) (by simp) (fun _ => ?_)
      · dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
        rw [hUle]; exact hQ'
      let base64 : BitVec 64 := base.setWidth 64
      have hblt : base.toNat < 256 := base.isLt
      have hBase64 : base64.toNat = base.toNat := by
        simp only [base64, BitVec.toNat_setWidth]
        omega
      have hBaseNz : base64 ≠ 0#64 := by
        intro hz
        have := congrArg BitVec.toNat hz
        rw [hBase64] at this
        change _ = (0#64 : BitVec 64).toNat at this
        simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
        omega
      refine wp_let_val (v₁ := base64) (fun Q' hQ' => ?_) ?_
      · dsimp only [Expr.Wp, CastOp.wp, IntTy.isSigned, evalIntCast]
        simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
        exact hQ'
      let qLim : BitVec 64 := limit / base64
      let rLim : BitVec 64 := limit % base64
      have hqLimNat : qLim.toNat = limit.toNat / base.toNat := by
        simp only [qLim, BitVec.toNat_udiv, hBase64]
      have hrLimNat : rLim.toNat = limit.toNat % base.toNat := by
        simp only [rLim, BitVec.toNat_umod, hBase64]
      refine wp_let_val (v₁ := qLim) (fun Q' hQ' => ?_) ?_
      · dsimp only [Expr.Wp, BinOp.wp, divWp, IntTy.isSigned]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hBaseNz, hQ'⟩
      refine wp_let_val (v₁ := rLim) (fun Q' hQ' => ?_) ?_
      · dsimp only [Expr.Wp, BinOp.wp, remWp, IntTy.isSigned]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hBaseNz, hQ'⟩
      unfold Expr.forWhile
      refine wp_loop_pair (t₁ := .size) (t₂ := .u64) (a := start) (b := 0#64)
        (fun _ h => h) (fun _ h => h) (fun Inv hclosed => ?_)
      let I : Val (.tuple [.size, .u64]) → _root_.Mem 64 → Prop := fun st m' =>
        m' = m ∧ start.toNat ≤ st.1.toNat ∧ st.1.toNat ≤ sbs.length ∧
          st.2.1.toNat ≤ limit.toNat ∧
          strconvParseLimitAux base.toNat limit.toNat (sbs.drop start.toNat) 0 =
          strconvParseLimitAux base.toNat limit.toNat (sbs.drop st.1.toNat) st.2.1.toNat
      let μ : Val (.tuple [.size, .u64]) → _root_.Mem 64 → Nat := fun st _ =>
        sbs.length - st.1.toNat
      refine loop_inv_of_measure I μ Inv ?_
        (hi := ⟨rfl, Nat.le_refl _, Nat.le_of_lt hLtStart, Nat.zero_le _, rfl⟩)
      intro ⟨pos, acc, ()⟩ m' ⟨hmEq, hStartLe, hPosLe, hAccLe, hEqLim⟩ hRec
      dsimp only at hStartLe hPosLe hAccLe hEqLim
      rcases hmEq.symm with rfl
      refine hclosed (pos, (acc, ())) m ?_
      refine wp_if (wp_fst_ltLen (pos, (acc, ())) m ?_)
      by_cases hMore : pos.toNat < sbs.length
      · have hUlt : pos.ult s.len = true := by simp [BitVec.ult, hsLen, hMore]
        refine ⟨fun _ => ?_, fun hf => by rw [hUlt] at hf; contradiction⟩
        have hDrop : sbs.drop pos.toNat =
            (sbs[pos.toNat]'hMore) :: sbs.drop (pos.toNat + 1) :=
          List.drop_eq_getElem_cons hMore
        rw [hDrop] at hEqLim
        refine wp_let_proj2_1 ?_
        refine wp_let_proj2_2 ?_
        refine wp_let (wp_sliceIndexByte pos hMore hm ?_)
        let ch := sbs[pos.toNat]'hMore
        refine wp_let (Qret := Q) (A := A)
          (wp_call2_vc strconvDigitSpec base ch.toBitVec m ?_)
        unfold strconvDigitSpec
        let pk := strconvDigitPackedBV base ch.toBitVec
        have hpk := strconvDigitPackedBV_eq base ch.toBitVec hvb
        have hch : UInt8.ofBitVec ch.toBitVec = ch := by simp
        rw [hch] at hpk
        have h8lt : (8#32 : BitVec 32).toNat < IntTy.u16.width := by decide
        have h8nat : (8#32 : BitVec 32).toNat = 8 := rfl
        cases hdig : strconvDigit? base.toNat ch with
        | none =>
            rw [hdig] at hpk
            dsimp only [ch] at hdig
            simp only [strconvParseLimitAux, hdig] at hEqLim
            rw [hEqLim] at hQ
            refine wp_if_eval (b0 := true) (fun Q' hQ' => ?_) (fun _ => wp_jump_break hQ) (by simp)
            dsimp only [Expr.Wp, BinOp.wp, shrWp, HareCmp.evalBits, IntTy.isSigned]
            simp only [Bool.false_eq_true, ↓reduceIte]
            intro r8 hr8
            rw [hr8 h8lt]
            unfold evalShrExact
            simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
            rw [h8nat, hpk]; exact hQ'
        | some d =>
            rw [hdig] at hpk
            dsimp only [ch] at hdig
            rcases hpk with ⟨hpkF, hdw⟩
            have hdBounds := strconvDigit_lt hdig
            have hdLt : d < base.toNat := hdBounds.1
            have hd64 : d < 2 ^ 64 := by omega
            refine wp_if_eval (b0 := false) (fun Q' hQ' => ?_) (by simp) (fun _ => ?_)
            · dsimp only [Expr.Wp, BinOp.wp, shrWp, HareCmp.evalBits, IntTy.isSigned]
              simp only [Bool.false_eq_true, ↓reduceIte]
              intro r8 hr8
              rw [hr8 h8lt]
              unfold evalShrExact
              simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
              rw [h8nat, hpkF]; exact hQ'
            let dBV : BitVec 64 := BitVec.ofNat 64 d
            have hdBVNat : dBV.toNat = d := by
              simp only [dBV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
            refine wp_let_val (v₁ := dBV) (fun Q' hQ' => ?_) ?_
            · dsimp only [Expr.Wp, CastOp.wp, BinOp.wp, IntTy.isSigned, evalIntCast]
              simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
              rw [hdw]
              exact hQ'
            refine wp_if (Qret := Q) (A := A) ?_
            refine wp_or_bool (b1 := qLim.ult acc) (b2 := (acc == qLim) && rLim.ult dBV)
              (fun _ h' => wp_cmp_gt_u64 acc qLim m h')
              (fun _ h' => wp_and_bool (b1 := acc == qLim) (b2 := rLim.ult dBV)
                (fun _ h'' => wp_cmp_eq_u64 acc qLim m h'')
                (fun _ h'' => wp_cmp_gt_u64 dBV rLim m h'') h') ?_
            have hLimIff :=
              strconv_limit_iff acc.toNat d limit.toNat base.toNat hbnds.1 hdLt
            by_cases hOv : limit.toNat < acc.toNat * base.toNat + d
            · have hOvCond : (qLim.ult acc || (acc == qLim && rLim.ult dBV)) = true := by
                rcases hLimIff.mp hOv with hq | ⟨heq, hr⟩
                · have h1 : qLim.ult acc = true := by
                    simp [BitVec.ult, hqLimNat]; omega
                  simp [h1]
                · have h1 : (acc == qLim) = true := by
                    simp only [beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by omega)
                  have h2 : rLim.ult dBV = true := by
                    simp [BitVec.ult, hrLimNat, hdBVNat]; omega
                  simp [h1, h2]
              simp only [strconvParseLimitAux, hdig, hOv, ↓reduceIte] at hEqLim
              rw [hEqLim] at hQ
              refine ⟨fun _ => wp_jump_break hQ, fun hf => by rw [hOvCond] at hf; contradiction⟩
            · have hFitCond : (qLim.ult acc || (acc == qLim && rLim.ult dBV)) = false := by
                have hNotOr := mt hLimIff.mpr hOv
                have h1 : qLim.ult acc = false := by
                  simp only [BitVec.ult, hqLimNat, decide_eq_false_iff_not]
                  intro hq; exact hNotOr (Or.inl hq)
                have h2 : ((acc == qLim) && rLim.ult dBV) = false := by
                  by_cases heq : acc = qLim
                  · subst heq
                    have hlt : ¬ rLim.toNat < dBV.toNat := by
                      intro hr; exact hNotOr (Or.inr ⟨by simp [hqLimNat], by omega⟩)
                    simp [BitVec.ult, hlt]
                  · simp [heq]
                simp [h1, h2]
              refine ⟨fun ht => by rw [hFitCond] at ht; contradiction, fun _ => wp_jump_cont ?_⟩
              dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp]
              have hPos1 : (pos + 1#64).toNat = pos.toNat + 1 := by
                have h1nat : (1#64 : BitVec 64).toNat = 1 := rfl
                rw [BitVec.toNat_add, h1nat,
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hMore) hsLt)]
              have hNextBound : acc.toNat * base.toNat + d ≤ limit.toNat := Nat.le_of_not_lt hOv
              have hNextLt : acc.toNat * base.toNat + d < 2 ^ 64 :=
                Nat.lt_of_le_of_lt hNextBound limit.isLt
              have hProdBound : acc.toNat * base64.toNat < 2 ^ 64 := by
                rw [hBase64]
                exact Nat.lt_of_le_of_lt (Nat.le_add_right _ d) hNextLt
              have hProdMod : acc.toNat * base.toNat % 2 ^ 64 = acc.toNat * base.toNat := by
                rw [← hBase64]
                exact Nat.mod_eq_of_lt hProdBound
              have hNextNat : (acc * base64 + dBV).toNat = acc.toNat * base.toNat + d := by
                simp only [BitVec.toNat_add, BitVec.toNat_mul, hdBVNat, hBase64, IntTy.width]
                rw [hProdMod, Nat.mod_eq_of_lt hNextLt]
              simp only [strconvParseLimitAux, hdig, hOv, ↓reduceIte] at hEqLim
              refine hRec (pos + 1#64, (acc * base64 + dBV, ())) m ?_ (by simp [μ, hPos1]; omega)
              refine ⟨rfl, ?_, ?_, ?_, ?_⟩
              · rw [hPos1]; exact Nat.le_trans hStartLe (Nat.le_succ _)
              · rw [hPos1]; exact Nat.succ_le_of_lt hMore
              · rw [hNextNat]; exact hNextBound
              · rw [hPos1, hNextNat]; exact hEqLim
      · have hUlt : pos.ult s.len = false := by
          simp only [BitVec.ult, hsLen, decide_eq_false_iff_not]; exact hMore
        have hPosEq : pos.toNat = sbs.length := Nat.le_antisymm hPosLe (Nat.not_lt.mp hMore)
        have hDropNil : sbs.drop pos.toNat = [] := by
          rw [hPosEq]; exact List.drop_length
        rw [hDropNil] at hEqLim
        simp only [strconvParseLimitAux] at hEqLim
        rw [hEqLim] at hQ
        refine ⟨fun ht => by rw [hUlt] at ht; contradiction, fun _ => wp_jump_break ?_⟩
        dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp]
        dsimp only at hQ
        rw [BitVec.ofNat_toNat] at hQ
        exact hQ
  · simp only [hvb, Bool.not_false, ↓reduceIte] at hQ
    have hvbBV : (!strconvValidBase (UInt8.ofBitVec base)) = true := by simp [hvb]
    refine ⟨fun _ => ?_, fun hf => by rw [hvbBV] at hf; contradiction⟩
    exact hQ

private theorem strconvFmtLoop1_wp {mag base64 : BitVec 64} {m : _root_.Mem 64}
    {Q : Post .size} {R : Post StrconvFmtRetTy} {A : AbortPost}
    (hb : 2 ≤ base64.toNat) (hNz : base64 ≠ 0#64)
    (hQ : Q (BitVec.ofNat 64 (strconvFormatMag base64.toNat mag.toNat).length) m) :
    Expr.Wp [] Q R A
      (Expr.forWhile
        (.mkTuple
          (.cons (Builders.div (.var (V := Val) (t := .u64) mag) (.var base64))
            (.cons (size 1#64) .nil)))
        (fun st => .projTuple .here (.var st) >ₕ u64 0#64)
        (fun cont _ st =>
          letₕ t := .projTuple .here (.var st);
          letₕ c := .projTuple (.there .here) (.var st);
          .jump cont
            (.mkTuple (.cons (Builders.div (.var t) (.var base64))
              (.cons (.var c +ₕ size 1#64) .nil))))
        (fun st => .projTuple (.there .here) (.var st))) m := by
  let magLen := (strconvFormatMag base64.toNat mag.toNat).length
  have hMagLe : magLen ≤ 64 := by
    have hpow : 2 ^ 64 ≤ base64.toNat ^ 64 := Nat.pow_le_pow_left hb 64
    exact strconvFormatMag_length_le hb (Nat.lt_of_lt_of_le mag.isLt hpow) (by decide)
  have hMagSucc := strconvFormatMag_len_eq_succ_div (n := mag.toNat) hb
  unfold Expr.forWhile
  refine wp_loop_pair (t₁ := .u64) (t₂ := .size) (a := mag / base64) (b := 1#64)
    (fun Q' hQ' => ?_) (fun _ hQ' => hQ') (fun Inv hclosed => ?_)
  · dsimp only [Expr.Wp, BinOp.wp, divWp, IntTy.isSigned]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hNz, hQ'⟩
  let I : Val (.tuple [.u64, .size]) → _root_.Mem 64 → Prop := fun st m' =>
    m' = m ∧ 1 ≤ st.2.1.toNat ∧ st.2.1.toNat ≤ magLen ∧
      magLen = st.2.1.toNat +
        if st.1.toNat = 0 then 0 else (strconvFormatMagAux base64.toNat hb st.1.toNat).length
  let μ : Val (.tuple [.u64, .size]) → _root_.Mem 64 → Nat := fun st _ => st.1.toNat
  have hInit : I (mag / base64, (1#64, ())) m := by
    refine ⟨rfl, by simp, ?_, ?_⟩
    · dsimp only [magLen]
      rw [hMagSucc]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
      omega
    · simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
      exact hMagSucc
  refine loop_inv_of_measure I μ Inv ?_ (hi := hInit)
  intro ⟨t, c, ()⟩ m' ⟨hmEq, hc1, hcLe, hEq⟩ hRec
  dsimp only at hc1 hcLe hEq
  rcases hmEq.symm with rfl
  refine hclosed (t, (c, ())) m ?_
  refine wp_if (wp_fst_gt0 (t, (c, ())) m ?_)
  by_cases htPos : 0 < t.toNat
  · have htNz : t.toNat ≠ 0 := by omega
    have hUlt : (0#64 : BitVec 64).ult t = true := by simp [BitVec.ult, htPos]
    simp only [htNz, ↓reduceIte] at hEq
    have hAuxCons :
        (strconvFormatMagAux base64.toNat hb t.toNat).length =
          1 + if t.toNat / base64.toNat = 0 then 0
              else (strconvFormatMagAux base64.toNat hb (t.toNat / base64.toNat)).length := by
      conv => lhs; arg 1; unfold strconvFormatMagAux
      simp only [htNz, ↓reduceDIte, List.length_cons]
      by_cases hq : t.toNat / base64.toNat = 0
      · simp [hq, strconvFormatMagAux]
      · simp [hq]; omega
    refine ⟨fun _ => ?_, fun hf => by rw [hUlt] at hf; contradiction⟩
    refine wp_let_proj2_1 ?_
    refine wp_let_proj2_2 ?_
    refine wp_jump_cont ?_
    dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, divWp, IntTy.isSigned]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hNz, ?_⟩
    have hcNextLe : c.toNat + 1 ≤ magLen := by
      rw [hEq, hAuxCons]
      omega
    have hc1Nat : (c + 1#64).toNat = c.toNat + 1 := by
      have h1nat : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [BitVec.toNat_add, h1nat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hcNextLe (Nat.lt_of_le_of_lt hMagLe (by decide)))]
    have hDivNat : (t / base64).toNat = t.toNat / base64.toNat := BitVec.toNat_udiv
    have hDivLt : t.toNat / base64.toNat < t.toNat := Nat.div_lt_self htPos hb
    refine hRec (t / base64, (c + 1#64, ())) m ?_ (by simp [μ, hDivNat]; exact hDivLt)
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [hc1Nat]; exact Nat.le_add_left 1 c.toNat
    · rw [hc1Nat]; exact hcNextLe
    · rw [hc1Nat, hDivNat]; rw [hEq, hAuxCons]; omega
  · have htZero : t.toNat = 0 := by omega
    have hUlt : (0#64 : BitVec 64).ult t = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]; exact htPos
    simp only [htZero, ↓reduceIte, Nat.add_zero] at hEq
    refine ⟨fun ht => by rw [hUlt] at ht; contradiction, fun _ => wp_jump_break ?_⟩
    dsimp only [Expr.Wp]
    rw [valTuple_get2_2]
    have hclt : c.toNat < 2 ^ 64 := c.isLt
    have hcEq : c = BitVec.ofNat 64 magLen := by
      apply BitVec.eq_of_toNat_eq
      rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclt]
    rw [hcEq]
    exact hQ

private theorem strconvFmtLoop2_wp {dst : SliceVal}
    {pfxBytes mid digs dbsSuffix : List UInt8}
    {mag need nDigs base64 : BitVec 64} {m : _root_.Mem 64} {R : _root_.Mem 64 → Prop}
    {Q : Post StrconvFmtRetTy} {A : AbortPost}
    (hb : 2 ≤ base64.toNat) (hb16 : base64.toNat ≤ 16) (hNz : base64 ≠ 0#64)
    (hDigs : digs = strconvFormatMag base64.toNat mag.toNat)
    (hnDigs : nDigs.toNat = digs.length)
    (hMidLen : mid.length = digs.length)
    (hNeedNat : need.toNat = pfxBytes.length + digs.length)
    (hm : (sliceBytes dst (pfxBytes ++ mid ++ dbsSuffix) ⋆ R) m)
    (hPost : ∀ m', (sliceBytes dst (pfxBytes ++ digs ++ dbsSuffix) ⋆ R) m' →
      Q (ValTagged.inj (ts := [.size, errInvalid, errTruncated]) .here need) m') :
    Expr.Wp [] Q Q A
      (Expr.forWhile
        (.mkTuple (.cons (size 0#64) (.cons (.var (V := Val) mag) .nil)))
        (fun st => .projTuple .here (.var st) <ₕ .var nDigs)
        (fun cont _ st =>
          letₕ k := .projTuple .here (.var st);
          letₕ cur := .projTuple (.there .here) (.var st);
          letₕ d8 := .cast (.intCast .u64 .u8) (Builders.rem (.var cur) (.var base64));
          letₕ over9 := (Builders.bitAnd (.var d8) (u8 0x0f#8) +ₕ u8 6#8) >>ₕ u32 4#32;
          letₕ adj := Builders.bitAnd (u8 0#8 -ₕ .var over9) (u8 39#8);
          letₕ ch := Builders.bitAnd (.var d8) (u8 0x0f#8) +ₕ u8 48#8 +ₕ .var adj;
          letₕ wIdx := (.var need -ₕ size 1#64) -ₕ .var k;
          .sliceStore (.var dst) (.var wIdx) (.var ch) ;ₕ
          .jump cont
            (.mkTuple (.cons (.var k +ₕ size 1#64)
              (.cons (Builders.div (.var cur) (.var base64)) .nil))))
        (fun _ => .mkTagged .here (.var need))) m := by
  let magLen := digs.length
  have hMagPos : 0 < magLen := by
    dsimp only [magLen]; rw [hDigs]; exact strconvFormatMag_nonempty hb
  unfold Expr.forWhile
  refine wp_loop_pair (t₁ := .size) (t₂ := .u64) (a := 0#64) (b := mag)
    (fun _ h => h) (fun _ h => h) (fun Inv hclosed => ?_)
  let I : Val (.tuple [.size, .u64]) → _root_.Mem 64 → Prop := fun st m' =>
    st.1.toNat ≤ magLen ∧
    st.2.1.toNat = mag.toNat / base64.toNat ^ st.1.toNat ∧
    ∃ unwr : List UInt8, unwr.length = magLen - st.1.toNat ∧
      (sliceBytes dst (pfxBytes ++ unwr ++ digs.drop (magLen - st.1.toNat) ++ dbsSuffix) ⋆ R) m'
  let μ : Val (.tuple [.size, .u64]) → _root_.Mem 64 → Nat := fun st _ => magLen - st.1.toNat
  have hInit : I (0#64, (mag, ())) m := by
    refine ⟨Nat.zero_le _, by simp, mid, by simpa using hMidLen, ?_⟩
    simpa [magLen, Nat.sub_zero, List.drop_length] using hm
  refine loop_inv_of_measure I μ Inv ?_ (hi := hInit)
  intro ⟨k, cur, ()⟩ m' ⟨hkLe, hCur, unwr, hUnwrLen, hm'⟩ hRec
  dsimp only at hkLe hCur
  have hProps' := sliceBytes_props_of_sep hm'
  have hBsLen : (pfxBytes ++ unwr ++ digs.drop (magLen - k.toNat) ++ dbsSuffix).length =
      pfxBytes.length + magLen + dbsSuffix.length := by
    simp only [List.length_append, List.length_drop, hUnwrLen]
    dsimp only [magLen] at *
    omega
  have hTotLt : pfxBytes.length + magLen + dbsSuffix.length < 2 ^ 64 := by
    rw [← hBsLen]; exact hProps'.2.2
  refine hclosed (k, (cur, ())) m' ?_
  refine wp_if (wp_fst_ltVar (k, (cur, ())) nDigs m' ?_)
  by_cases hMore : k.toNat < magLen
  · have hUlt : k.ult nDigs = true := by
      simp only [BitVec.ult, hnDigs]
      exact decide_eq_true hMore
    refine ⟨fun _ => ?_, fun hf => by rw [hUlt] at hf; contradiction⟩
    refine wp_let_proj2_1 ?_
    refine wp_let_proj2_2 ?_
    let dNat := cur.toNat % base64.toNat
    have hdLtBase : dNat < base64.toNat := Nat.mod_lt _ (by omega)
    have hdLt16 : dNat < 16 := by omega
    have hd8Eq : (cur % base64).setWidth 8 = BitVec.ofNat 8 dNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_umod, BitVec.toNat_ofNat]
      rfl
    refine wp_let_val (v₁ := BitVec.ofNat 8 dNat) (fun Q' hQ' => ?_) ?_
    · dsimp only [Expr.Wp, CastOp.wp, BinOp.wp, remWp, IntTy.isSigned, evalIntCast]
      simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
      refine ⟨hNz, ?_⟩
      rw [hd8Eq]
      exact hQ'
    let over9 : BitVec 8 := ((BitVec.ofNat 8 dNat &&& 0x0f#8) + 6#8) >>> 4
    have h4lt : (4#32 : BitVec 32).toNat < IntTy.u8.width := by decide
    have h4nat : (4#32 : BitVec 32).toNat = 4 := rfl
    refine wp_let_val (v₁ := over9) (fun Q' hQ' => ?_) ?_
    · dsimp only [Expr.Wp, BinOp.wp, shrWp, IntTy.isSigned]
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro r4 hr4
      rw [hr4 h4lt]
      unfold evalShrExact
      simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
      rw [h4nat]
      exact hQ'
    let adj : BitVec 8 := (0#8 - over9) &&& 39#8
    refine wp_let_val (v₁ := adj) (fun Q' hQ' => ?_) ?_
    · dsimp only [Expr.Wp, BinOp.wp]
      exact hQ'
    refine wp_let_val (v₁ := (strconvDigitChar dNat).toBitVec) (fun Q' hQ' => ?_) ?_
    · dsimp only [Expr.Wp, BinOp.wp]
      dsimp only [adj, over9]
      rw [bv8_strconvDigitChar dNat hdLt16]
      exact hQ'
    have hDigElem :
        digs[magLen - 1 - k.toNat]'(by dsimp only [magLen]; omega) = strconvDigitChar dNat := by
      have hkDig : k.toNat < (strconvFormatMag base64.toNat mag.toNat).length := by
        simpa [magLen, hDigs] using hMore
      have hge := strconvFormatMag_getElem hb hkDig
      have hdivEq : mag.toNat / base64.toNat ^ k.toNat % base64.toNat = dNat := by
        dsimp only [dNat]; rw [hCur]
      rw [hdivEq] at hge
      simpa [magLen, hDigs] using hge
    let wIdx : BitVec 64 := (need - 1#64) - k
    have hwIdxNat : wIdx.toNat = pfxBytes.length + (unwr.length - 1) := by
      have h1nat : (1#64 : BitVec 64).toNat = 1 := rfl
      have hneedLt : need.toNat < 2 ^ 64 := need.isLt
      have hlt1 : 1 ≤ need.toNat := by rw [hNeedNat]; omega
      have h1 : (need - 1#64).toNat = need.toNat - 1 := by
        rw [BitVec.toNat_sub, h1nat]
        omega
      have hkle : k.toNat ≤ need.toNat - 1 := by
        dsimp only [magLen] at *
        rw [hNeedNat]
        omega
      rw [BitVec.toNat_sub, h1]
      dsimp only [magLen] at *
      omega
    have hwIdxLt :
        wIdx.toNat < (pfxBytes ++ unwr ++ digs.drop (magLen - k.toNat) ++ dbsSuffix).length := by
      rw [hBsLen, hwIdxNat, hUnwrLen]
      dsimp only [magLen] at *
      omega
    refine wp_let_val (v₁ := wIdx) (fun Q' hQ' => ?_) ?_
    · dsimp only [Expr.Wp, BinOp.wp]
      exact hQ'
    refine wp_let (Qret := Q) (A := A) ?_
    refine wp_sliceStoreByte_idx wIdx (strconvDigitChar dNat).toBitVec hwIdxLt hm'
      (fun m'' hm'' => ?_)
    refine wp_jump_cont ?_
    dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, divWp, IntTy.isSigned]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hNz, ?_⟩
    have hk1Lt : k.toNat + 1 < 2 ^ 64 := by
      have hsucc : k.toNat + 1 ≤ magLen := Nat.succ_le_of_lt hMore
      have hleTot : magLen ≤ pfxBytes.length + magLen + dbsSuffix.length :=
        Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
      exact Nat.lt_of_le_of_lt hsucc (Nat.lt_of_le_of_lt hleTot hTotLt)
    have hk1Nat : (k + 1#64).toNat = k.toNat + 1 := by
      have h1nat : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [BitVec.toNat_add, h1nat, Nat.mod_eq_of_lt hk1Lt]
    have hDivNat : (cur / base64).toNat = mag.toNat / base64.toNat ^ (k.toNat + 1) := by
      simp only [BitVec.toNat_udiv]
      rw [hCur, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have hUnwrPos : 0 < unwr.length := by
      rw [hUnwrLen]
      exact Nat.sub_pos_of_lt hMore
    have hmSet :
        (sliceBytes dst (pfxBytes ++ unwr.take (unwr.length - 1) ++
          digs.drop (magLen - (k.toNat + 1)) ++ dbsSuffix) ⋆ R) m'' := by
      have hSetEq := list_set_mid_append pfxBytes unwr (digs.drop (magLen - k.toNat) ++ dbsSuffix)
        (UInt8.ofBitVec (strconvDigitChar dNat).toBitVec) hUnwrPos
      have hRew :
          (pfxBytes ++ unwr ++ digs.drop (magLen - k.toNat) ++ dbsSuffix).set wIdx.toNat
            (UInt8.ofBitVec (strconvDigitChar dNat).toBitVec) =
            pfxBytes ++ unwr.take (unwr.length - 1) ++
              digs.drop (magLen - (k.toNat + 1)) ++ dbsSuffix := by
        rw [List.append_assoc (pfxBytes ++ unwr)]
        rw [← hwIdxNat] at hSetEq
        rw [hSetEq]
        simp only [UInt8.ofBitVec_toBitVec, ← hDigElem]
        have hdrop : [digs[magLen - 1 - k.toNat]'(by dsimp only [magLen]; omega)] ++
            digs.drop (magLen - k.toNat) = digs.drop (magLen - (k.toNat + 1)) := by
          have hIdxEq : magLen - 1 - k.toNat = magLen - (k.toNat + 1) := by omega
          have hsuc : magLen - (k.toNat + 1) + 1 = magLen - k.toNat := by omega
          conv => rhs; rw [List.drop_eq_getElem_cons (by dsimp only [magLen]; omega)]
          simp only [List.singleton_append, hsuc, hIdxEq]
        have hdrop' :
            [digs[magLen - 1 - k.toNat]'(by dsimp only [magLen]; omega)] ++
              (digs.drop (magLen - k.toNat) ++ dbsSuffix) =
            digs.drop (magLen - (k.toNat + 1)) ++ dbsSuffix := by
          rw [← List.append_assoc, hdrop]
        simp only [List.append_assoc]
        rw [hdrop']
      simpa only [hRew] using hm''
    refine hRec (k + 1#64, (cur / base64, ())) m'' ?_
      (by dsimp only [μ]; rw [hk1Nat]; exact Nat.sub_succ_lt_self magLen k.toNat hMore)
    refine ⟨by rw [hk1Nat]; exact Nat.succ_le_of_lt hMore, by rw [hk1Nat, hDivNat],
      unwr.take (unwr.length - 1), ?_, ?_⟩
    · rw [hk1Nat, List.length_take, Nat.min_eq_left (Nat.sub_le _ _), hUnwrLen, Nat.sub_sub]
    · simpa [hk1Nat] using hmSet
  · have hkEq : k.toNat = magLen := Nat.le_antisymm hkLe (Nat.not_lt.mp hMore)
    have hUlt : k.ult nDigs = false := by
      simp only [BitVec.ult, hnDigs, decide_eq_false_iff_not]; exact hMore
    have hUnwrNil : unwr = [] := by
      rw [hkEq, Nat.sub_self] at hUnwrLen
      exact List.eq_nil_of_length_eq_zero hUnwrLen
    have hmDone : (sliceBytes dst (pfxBytes ++ digs ++ dbsSuffix) ⋆ R) m' := by
      simpa [hkEq, hUnwrNil] using hm'
    refine ⟨fun ht => by rw [hUlt] at ht; contradiction, fun _ => wp_jump_break ?_⟩
    dsimp only [Expr.Wp]
    exact hPost m' hmDone

private theorem strconvFmtMagBody_wp {dst : SliceVal} {mag : BitVec 64}
    {isNeg base : BitVec 8} {m : _root_.Mem 64}
    {Q : Post StrconvFmtRetTy} {A : AbortPost}
    (h : strconvFmtMagSpec (dst, mag, isNeg, base, ()) m Q A) :
    Expr.Wp [] Q Q A (strconvFmtMagBody (V := Val) dst mag isNeg base) m := by
  rcases h with ⟨dbs, R, hm, hQ⟩
  have hProps := sliceBytes_props_of_sep hm
  have hdLen : dst.len.toNat = dbs.length := hProps.2.1
  have hdLt : dbs.length < 2 ^ 64 := hProps.2.2
  unfold strconvFmtMagBody
  unfold strconvFmtPure at hQ
  refine wp_if (wp_lnot_or (fun _ R' A' h' => wp_strconvValidBase base m h') _ Q A ?_)
  by_cases hvb : strconvValidBase (UInt8.ofBitVec base) = true
  · have hbnds := strconvValidBase_le hvb
    rw [UInt8.toNat_ofBitVec] at hbnds
    have hvbBV : (!strconvValidBase (UInt8.ofBitVec base)) = false := by simp [hvb]
    simp only [hvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hQ
    refine ⟨fun hf => by rw [hvbBV] at hf; contradiction, fun _ => ?_⟩
    refine wp_let_val (v₁ := base.setWidth 64) (fun Q' hQ' => ?_) ?_
    · dsimp only [Expr.Wp, CastOp.wp, IntTy.isSigned, evalIntCast]
      simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
      exact hQ'
    let base64 : BitVec 64 := base.setWidth 64
    have hblt : base.toNat < 256 := base.isLt
    have hBase64 : base64.toNat = base.toNat := by
      simp only [base64, BitVec.toNat_setWidth]
      omega
    have hBaseNz : base64 ≠ 0#64 := by
      intro hz
      have := congrArg BitVec.toNat hz
      rw [hBase64] at this
      change _ = (0#64 : BitVec 64).toNat at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      omega
    obtain ⟨digs, hDigs⟩ : ∃ digs, digs = strconvFormatMag base.toNat mag.toNat := ⟨_, rfl⟩
    let magLen : Nat := digs.length
    have hMagPos : 0 < magLen := by
      dsimp only [magLen]; rw [hDigs]; exact strconvFormatMag_nonempty hbnds.1
    have hMagLe : magLen ≤ 64 := by
      dsimp only [magLen]; rw [hDigs]; exact strconvFormatMag_len_le_64 base.toNat hbnds.1 mag
    refine wp_let (Qret := Q) (A := A) ?_
    refine strconvFmtLoop1_wp (mag := mag) (base64 := base64) (hb := by omega) hBaseNz ?_
    rw [hBase64, ← hDigs]
    generalize hnDigsDef : BitVec.ofNat 64 magLen = nDigs
    have hnDigs : nDigs.toNat = magLen := by
      rw [← hnDigsDef, BitVec.toNat_ofNat]
      omega
    by_cases hNeg : isNeg = 0#8
    · have hbne : bne isNeg 0#8 = false := by simp [hNeg]
      have hFmtSigned :
          strconvFormatMagSigned (isNeg != 0#8) (UInt8.ofBitVec base).toNat mag.toNat = digs := by
        rw [show (isNeg != 0#8) = false from hbne, UInt8.toNat_ofBitVec,
          strconvFormatMagSigned, ← hDigs]
        rfl
      refine wp_let_if_const (b0 := false) (fun Q' hQ' => ?_) (by simp) (fun _ => ?_)
      · dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
        rw [hbne]; exact hQ'
      let need : BitVec 64 := 0#64 + nDigs
      have hNeedNat : need.toNat = magLen := by
        simp only [need, BitVec.zero_add]; exact hnDigs
      refine wp_let_val (v₁ := need) (fun Q' hQ' => ?_) ?_
      · dsimp only [Expr.Wp, BinOp.wp]; exact hQ'
      by_cases hTrunc : dbs.length < magLen
      · have hUlt : dst.len.ult need = true := by simp [BitVec.ult, hdLen, hNeedNat, hTrunc]
        have hTruncB : dbs.length < (strconvFormatMagSigned (isNeg != 0#8)
            (UInt8.ofBitVec base).toNat mag.toNat).length := by
          rw [hFmtSigned]; exact hTrunc
        simp only [hTruncB, ↓reduceIte] at hQ
        refine wp_if_eval (b0 := true) (fun Q' hQ' => ?_) (fun _ => hQ) (by simp)
        dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
        rw [hUlt]; exact hQ'
      · have hFit : magLen ≤ dbs.length := Nat.le_of_not_lt hTrunc
        have hUlt : dst.len.ult need = false := by
          simp only [BitVec.ult, hdLen, hNeedNat, decide_eq_false_iff_not]; exact hTrunc
        have hTruncF : ¬ dbs.length < (strconvFormatMagSigned (isNeg != 0#8)
            (UInt8.ofBitVec base).toNat mag.toNat).length := by
          rw [hFmtSigned]; exact hTrunc
        simp only [hTruncF, ↓reduceIte] at hQ
        refine wp_if_eval (b0 := false) (fun Q' hQ' => ?_) (by simp) (fun _ => ?_)
        · dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
          rw [hUlt]; exact hQ'
        refine wp_let_val (v₁ := ()) (fun Q' hQ' => ?_) ?_
        · refine wp_if_eval (b0 := false) (fun Q'' hQ'' => ?_) (by simp) (fun _ => ?_)
          · dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
            rw [hbne]; exact hQ''
          exact hQ'
        have hmSplit : (sliceBytes dst ([] ++ dbs.take magLen ++ dbs.drop magLen) ⋆ R) m := by
          simpa [List.take_append_drop] using hm
        refine strconvFmtLoop2_wp (dst := dst) (pfxBytes := []) (mid := dbs.take magLen)
          (digs := digs) (dbsSuffix := dbs.drop magLen) (mag := mag) (need := need)
          (nDigs := nDigs) (base64 := base64) (hb := by omega) (hb16 := by omega) hBaseNz
          (by rw [hBase64]; exact hDigs) hnDigs (by rw [List.length_take, Nat.min_eq_left hFit])
          (by rw [hNeedNat, List.length_nil, Nat.zero_add])
          hmSplit (fun m' hm' => ?_)
        have hOutDrop : ([] ++ digs ++ dbs.drop magLen) =
            strconvFormatMagSigned (isNeg != 0#8) (UInt8.ofBitVec base).toNat mag.toNat ++
              dbs.drop (strconvFormatMagSigned (isNeg != 0#8)
                (UInt8.ofBitVec base).toNat mag.toNat).length := by
          rw [hFmtSigned]; rfl
        rw [hOutDrop] at hm'
        have hneedEq : BitVec.ofNat 64 (strconvFormatMagSigned (isNeg != 0#8)
            (UInt8.ofBitVec base).toNat mag.toNat).length = need := by
          rw [hFmtSigned]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, hNeedNat]
          exact Nat.mod_eq_of_lt (by dsimp only [magLen] at hMagLe ⊢; omega)
        rw [← hneedEq]
        exact hQ m' hm'
    · have hbne : bne isNeg 0#8 = true := by simp only [bne_iff_ne, ne_eq]; exact hNeg
      have hFmtSigned :
          strconvFormatMagSigned (isNeg != 0#8) (UInt8.ofBitVec base).toNat mag.toNat =
            [45] ++ digs := by
        rw [show (isNeg != 0#8) = true from hbne, UInt8.toNat_ofBitVec,
          strconvFormatMagSigned, ← hDigs]
        rfl
      refine wp_let_if_const (b0 := true) (fun Q' hQ' => ?_) (fun _ => ?_) (by simp)
      · dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
        rw [hbne]; exact hQ'
      let need : BitVec 64 := 1#64 + nDigs
      have hNeedNat : need.toNat = 1 + magLen := by
        simp only [need, BitVec.toNat_add, BitVec.toNat_ofNat, hnDigs]
        rw [Nat.mod_eq_of_lt (by omega)]
      refine wp_let_val (v₁ := need) (fun Q' hQ' => ?_) ?_
      · dsimp only [Expr.Wp, BinOp.wp]; exact hQ'
      by_cases hTrunc : dbs.length < 1 + magLen
      · have hUlt : dst.len.ult need = true := by simp [BitVec.ult, hdLen, hNeedNat, hTrunc]
        have hTruncB : dbs.length < (strconvFormatMagSigned (isNeg != 0#8)
            (UInt8.ofBitVec base).toNat mag.toNat).length := by
          rw [hFmtSigned, List.length_append, List.length_singleton]
          exact hTrunc
        simp only [hTruncB, ↓reduceIte] at hQ
        refine wp_if_eval (b0 := true) (fun Q' hQ' => ?_) (fun _ => hQ) (by simp)
        dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
        rw [hUlt]; exact hQ'
      · have hFit : 1 + magLen ≤ dbs.length := Nat.le_of_not_lt hTrunc
        have hUlt : dst.len.ult need = false := by
          simp only [BitVec.ult, hdLen, hNeedNat, decide_eq_false_iff_not]; exact hTrunc
        have hTruncF : ¬ dbs.length < (strconvFormatMagSigned (isNeg != 0#8)
            (UInt8.ofBitVec base).toNat mag.toNat).length := by
          rw [hFmtSigned, List.length_append, List.length_singleton]
          exact hTrunc
        simp only [hTruncF, ↓reduceIte] at hQ
        refine wp_if_eval (b0 := false) (fun Q' hQ' => ?_) (by simp) (fun _ => ?_)
        · dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
          rw [hUlt]; exact hQ'
        refine wp_let (Qret := Q) (A := A) (e₁ := ifₕ (.var isNeg !=ₕ u8 0#8) thenₕ
          .sliceStore (.var dst) (size 0#64) (u8 45#8) elseₕ Expr.voidLit) ?_
        refine wp_if_eval (b0 := true) (fun Q' hQ' => ?_) (fun _ => ?_) (by simp)
        · dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
          rw [hbne]; exact hQ'
        refine wp_sliceStoreByte_const 0#64 45#8
          (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega) hm (fun m₁ hm₁ => ?_)
        have hdbsPos : 0 < dbs.length := by omega
        have hSet0 : dbs.set 0 45 =
            [45] ++ (dbs.drop 1).take magLen ++ dbs.drop (1 + magLen) := by
          rcases dbs with _ | ⟨hd, tl⟩
          · simp at hdbsPos
          · have hdrop1 : (hd :: tl).drop 1 = tl := rfl
            have hdropN : (hd :: tl).drop (1 + magLen) = tl.drop magLen := by
              rw [← List.drop_drop, hdrop1]
            rw [List.set_cons_zero, List.append_assoc, List.singleton_append, hdrop1, hdropN,
              List.take_append_drop]
        have hm₁Split : (sliceBytes dst ([45] ++ (dbs.drop 1).take magLen ++
            dbs.drop (1 + magLen)) ⋆ R) m₁ := by
          simpa [hSet0] using hm₁
        refine strconvFmtLoop2_wp (dst := dst) (pfxBytes := [45])
          (mid := (dbs.drop 1).take magLen) (digs := digs)
          (dbsSuffix := dbs.drop (1 + magLen)) (mag := mag) (need := need)
          (nDigs := nDigs) (base64 := base64) (hb := by omega) (hb16 := by omega) hBaseNz
          (by rw [hBase64]; exact hDigs) hnDigs
          (by rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)])
          (by rw [hNeedNat, List.length_singleton]) hm₁Split (fun m' hm' => ?_)
        have hOutDrop : ([45] ++ digs ++ dbs.drop (1 + magLen)) =
            strconvFormatMagSigned (isNeg != 0#8) (UInt8.ofBitVec base).toNat mag.toNat ++
              dbs.drop (strconvFormatMagSigned (isNeg != 0#8)
                (UInt8.ofBitVec base).toNat mag.toNat).length := by
          rw [hFmtSigned, List.length_append, List.length_singleton]
        rw [hOutDrop] at hm'
        have hneedEq : BitVec.ofNat 64 (strconvFormatMagSigned (isNeg != 0#8)
            (UInt8.ofBitVec base).toNat mag.toNat).length = need := by
          rw [hFmtSigned, List.length_append, List.length_singleton]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, hNeedNat]
          exact Nat.mod_eq_of_lt (by change 1 + magLen < 2 ^ 64; omega)
        rw [← hneedEq]
        exact hQ m' hm'
  · simp only [hvb, Bool.not_false, ↓reduceIte] at hQ
    have hvbBV : (!strconvValidBase (UInt8.ofBitVec base)) = true := by simp [hvb]
    refine ⟨fun _ => ?_, fun hf => by rw [hvbBV] at hf; contradiction⟩
    exact hQ

private theorem setWidth32_ofNat64 (n : Nat) :
    (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem bv64_neg_of_slt (v : BitVec 64) (hv : v.toInt < 0) :
    0#64 - v = BitVec.ofNat 64 v.toInt.natAbs := by
  apply BitVec.eq_of_toNat_eq
  have h1 := BitVec.toInt_eq_toNat_cond v
  split at h1
  · omega
  · simp [BitVec.toNat_ofNat, h1]; omega

private theorem bv64_nonneg_of_slt (v : BitVec 64) (hv : ¬ v.toInt < 0) :
    v = BitVec.ofNat 64 v.toInt.natAbs := by
  apply BitVec.eq_of_toNat_eq
  have h1 := BitVec.toInt_eq_toNat_cond v
  split at h1
  · simp [h1]
  · omega

private theorem bv32_neg_setWidth64_of_slt (v : BitVec 32) (hv : v.toInt < 0) :
    (0#32 - v).setWidth 64 = BitVec.ofNat 64 v.toInt.natAbs := by
  apply BitVec.eq_of_toNat_eq
  have h1 := BitVec.toInt_eq_toNat_cond v
  split at h1
  · omega
  · simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h1]; omega

private theorem bv32_nonneg_setWidth64_of_slt (v : BitVec 32) (hv : ¬ v.toInt < 0) :
    v.setWidth 64 = BitVec.ofNat 64 v.toInt.natAbs := by
  apply BitVec.eq_of_toNat_eq
  have h1 := BitVec.toInt_eq_toNat_cond v
  split at h1
  · simp [BitVec.toNat_setWidth, h1]
  · omega

private theorem strconvStoi64Body_wp {s : SliceVal} {base : BitVec 8} {m : _root_.Mem 64}
    {Q : Post StrconvI64RetTy} {A : AbortPost}
    (h : strconvStoi64Spec (s, base, ()) m Q A) :
    Expr.Wp [] Q Q A (strconvStoi64Body (V := Val) strconvParseMagSpec s base) m := by
  rcases h with ⟨sbs, R, hm, hQ⟩
  have hProps := sliceBytes_props_of_sep hm
  have hsLen : s.len.toNat = sbs.length := hProps.2.1
  unfold strconvStoi64Body strconvCall4
  unfold strconvParseI at hQ
  refine wp_if (wp_lnot_or (fun _ R' A' h' => wp_strconvValidBase base m h') _ Q A ?_)
  by_cases hvb : strconvValidBase (UInt8.ofBitVec base) = true
  · have hvbBV : (!strconvValidBase (UInt8.ofBitVec base)) = false := by simp [hvb]
    simp only [hvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hQ
    refine ⟨fun hf => by rw [hvbBV] at hf; contradiction, fun _ => ?_⟩
    rcases sbs with _ | ⟨b0Byte, tl⟩
    · have hZero : (s.len == 0#64) = true := by
        simp only [beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simp [hsLen])
      simp only [strconvParsePost] at hQ
      refine wp_if_eval (b0 := true) (fun Q' hQ' => ?_) (fun _ => hQ) (by simp)
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
      rw [hZero]; exact hQ'
    · have hNz : (s.len == 0#64) = false := by
        rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; intro hz
        have := congrArg BitVec.toNat hz
        rw [hsLen] at this
        change _ = (0#64 : BitVec 64).toNat at this
        simp only [List.length_cons, BitVec.toNat_ofNat, Nat.zero_mod] at this
        omega
      refine wp_if_eval (b0 := false) (fun Q' hQ' => ?_) (by simp) (fun _ => ?_)
      · dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
        rw [hNz]; exact hQ'
      refine wp_let (wp_sliceIndexByte_const 0#64 (by simp) hm ?_)
      have hIdx0 : (b0Byte :: tl)[(0#64 : BitVec 64).toNat]'(by simp) = b0Byte := rfl
      rw [hIdx0]
      refine wp_if (wp_cmp_eq8 b0Byte.toBitVec 45#8 m ?_)
      by_cases hNeg : b0Byte = 45
      · have hEq45 : (b0Byte.toBitVec == 45#8) = true := by simp [hNeg]
        have hEq45B : (b0Byte == 45) = true := by simp [hNeg]
        simp only [hEq45B, ↓reduceIte] at hQ
        refine ⟨fun _ => ?_, fun hf => by rw [hEq45] at hf; contradiction⟩
        refine wp_let (Qret := Q) (A := A)
          (wp_call4_eval strconvParseMagSpec (fun _ h => h) (fun _ h => h)
            (fun _ h => h) (fun _ h => h) ?_)
        refine ⟨b0Byte :: tl, R, hm, ?_⟩
        have hLim : (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ (64 - 1) := by decide
        have hSt : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [hLim, hSt]
        cases hRes : strconvParseMagPure (UInt8.ofBitVec base) (2 ^ (64 - 1)) (b0Byte :: tl) 1 with
        | ok v =>
            rw [hRes] at hQ
            dsimp only [Expr.Wp]
            refine wp_match_here ?_
            dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp, BinOp.wp]
            rw [evalIntCast_u64_i64]
            dsimp only [strconvParsePost] at hQ ⊢
            exact hQ
        | invalid => rw [hRes] at hQ; exact hQ
        | overflow => rw [hRes] at hQ; exact hQ
      · have hEq45 : (b0Byte.toBitVec == 45#8) = false := by
          rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; intro h; apply hNeg
          have := congrArg UInt8.ofBitVec h; simpa using this
        have hEq45B : (b0Byte == 45) = false := by simp [hNeg]
        simp only [hEq45B, Bool.false_eq_true, ↓reduceIte] at hQ
        refine ⟨fun ht => by rw [hEq45] at ht; contradiction, fun _ => ?_⟩
        have hLim : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ (64 - 1) - 1 := by decide
        by_cases hPlus : b0Byte = 43
        · have hEq43 : (b0Byte.toBitVec == 43#8) = true := by simp [hPlus]
          have hEq43B : (b0Byte == 43) = true := by simp [hPlus]
          simp only [hEq43B, ↓reduceIte] at hQ
          refine wp_let_val (v₁ := (1#64 : BitVec 64)) (fun Q' hQ' => ?_) ?_
          · refine wp_if (wp_cmp_eq8 b0Byte.toBitVec 43#8 m ?_)
            refine ⟨fun _ => hQ', fun hf => by rw [hEq43] at hf; contradiction⟩
          refine wp_let (Qret := Q) (A := A)
            (wp_call4_eval strconvParseMagSpec (fun _ h => h) (fun _ h => h)
              (fun _ h => h) (fun _ h => h) ?_)
          refine ⟨b0Byte :: tl, R, hm, ?_⟩
          have hSt : (1#64 : BitVec 64).toNat = 1 := rfl
          rw [hLim, hSt]
          cases hRes :
              strconvParseMagPure (UInt8.ofBitVec base) (2 ^ (64 - 1) - 1) (b0Byte :: tl) 1 with
          | ok v =>
              rw [hRes] at hQ
              dsimp only [Expr.Wp]
              refine wp_match_here ?_
              dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp]
              rw [evalIntCast_u64_i64]
              dsimp only [strconvParsePost] at hQ ⊢
              exact hQ
          | invalid => rw [hRes] at hQ; exact hQ
          | overflow => rw [hRes] at hQ; exact hQ
        · have hEq43 : (b0Byte.toBitVec == 43#8) = false := by
            rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; intro h; apply hPlus
            have := congrArg UInt8.ofBitVec h; simpa using this
          have hEq43B : (b0Byte == 43) = false := by simp [hPlus]
          simp only [hEq43B, Bool.false_eq_true, ↓reduceIte] at hQ
          refine wp_let_val (v₁ := (0#64 : BitVec 64)) (fun Q' hQ' => ?_) ?_
          · refine wp_if (wp_cmp_eq8 b0Byte.toBitVec 43#8 m ?_)
            refine ⟨fun ht => by rw [hEq43] at ht; contradiction, fun _ => hQ'⟩
          refine wp_let (Qret := Q) (A := A)
            (wp_call4_eval strconvParseMagSpec (fun _ h => h) (fun _ h => h)
              (fun _ h => h) (fun _ h => h) ?_)
          refine ⟨b0Byte :: tl, R, hm, ?_⟩
          have hSt : (0#64 : BitVec 64).toNat = 0 := rfl
          rw [hLim, hSt]
          cases hRes :
              strconvParseMagPure (UInt8.ofBitVec base) (2 ^ (64 - 1) - 1) (b0Byte :: tl) 0 with
          | ok v =>
              rw [hRes] at hQ
              dsimp only [Expr.Wp]
              refine wp_match_here ?_
              dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp]
              rw [evalIntCast_u64_i64]
              dsimp only [strconvParsePost] at hQ ⊢
              exact hQ
          | invalid => rw [hRes] at hQ; exact hQ
          | overflow => rw [hRes] at hQ; exact hQ
  · simp only [hvb, Bool.not_false, ↓reduceIte, strconvParsePost] at hQ
    have hvbBV : (!strconvValidBase (UInt8.ofBitVec base)) = true := by simp [hvb]
    refine ⟨fun _ => hQ, fun hf => by rw [hvbBV] at hf; contradiction⟩

private theorem strconvStou32Body_wp {s : SliceVal} {base : BitVec 8} {m : _root_.Mem 64}
    {Q : Post StrconvU32RetTy} {A : AbortPost}
    (h : strconvStou32Spec (s, base, ()) m Q A) :
    Expr.Wp [] Q Q A (strconvStou32Body (V := Val) strconvParseMagSpec s base) m := by
  rcases h with ⟨sbs, R, hm, hQ⟩
  unfold strconvStou32Body strconvCall4
  unfold strconvParseU at hQ
  refine wp_let (Qret := Q) (A := A)
    (wp_call4_eval strconvParseMagSpec (fun _ h => h) (fun _ h => h)
      (fun _ h => h) (fun _ h => h) ?_)
  refine ⟨sbs, R, hm, ?_⟩
  have hLim : (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
  have hSt : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [hLim, hSt]
  cases hRes : strconvParseMagPure (UInt8.ofBitVec base) (2 ^ 32 - 1) sbs 0 with
  | ok v =>
      rw [hRes] at hQ
      dsimp only [Expr.Wp]
      refine wp_match_here ?_
      dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp]
      rw [evalIntCast_u64_u32, setWidth32_ofNat64]
      exact hQ
  | invalid => rw [hRes] at hQ; exact hQ
  | overflow => rw [hRes] at hQ; exact hQ

private theorem strconvStoi32Body_wp {s : SliceVal} {base : BitVec 8} {m : _root_.Mem 64}
    {Q : Post StrconvI32RetTy} {A : AbortPost}
    (h : strconvStoi32Spec (s, base, ()) m Q A) :
    Expr.Wp [] Q Q A (strconvStoi32Body (V := Val) strconvParseMagSpec s base) m := by
  rcases h with ⟨sbs, R, hm, hQ⟩
  have hProps := sliceBytes_props_of_sep hm
  have hsLen : s.len.toNat = sbs.length := hProps.2.1
  unfold strconvStoi32Body strconvCall4
  unfold strconvParseI at hQ
  refine wp_if (wp_lnot_or (fun _ R' A' h' => wp_strconvValidBase base m h') _ Q A ?_)
  by_cases hvb : strconvValidBase (UInt8.ofBitVec base) = true
  · have hvbBV : (!strconvValidBase (UInt8.ofBitVec base)) = false := by simp [hvb]
    simp only [hvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hQ
    refine ⟨fun hf => by rw [hvbBV] at hf; contradiction, fun _ => ?_⟩
    rcases sbs with _ | ⟨b0Byte, tl⟩
    · have hZero : (s.len == 0#64) = true := by
        simp only [beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simp [hsLen])
      simp only [strconvParsePost] at hQ
      refine wp_if_eval (b0 := true) (fun Q' hQ' => ?_) (fun _ => hQ) (by simp)
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
      rw [hZero]; exact hQ'
    · have hNz : (s.len == 0#64) = false := by
        rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; intro hz
        have := congrArg BitVec.toNat hz
        rw [hsLen] at this
        change _ = (0#64 : BitVec 64).toNat at this
        simp only [List.length_cons, BitVec.toNat_ofNat, Nat.zero_mod] at this
        omega
      refine wp_if_eval (b0 := false) (fun Q' hQ' => ?_) (by simp) (fun _ => ?_)
      · dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
        rw [hNz]; exact hQ'
      refine wp_let (wp_sliceIndexByte_const 0#64 (by simp) hm ?_)
      have hIdx0 : (b0Byte :: tl)[(0#64 : BitVec 64).toNat]'(by simp) = b0Byte := rfl
      rw [hIdx0]
      refine wp_if (wp_cmp_eq8 b0Byte.toBitVec 45#8 m ?_)
      by_cases hNeg : b0Byte = 45
      · have hEq45 : (b0Byte.toBitVec == 45#8) = true := by simp [hNeg]
        have hEq45B : (b0Byte == 45) = true := by simp [hNeg]
        simp only [hEq45B, ↓reduceIte] at hQ
        refine ⟨fun _ => ?_, fun hf => by rw [hEq45] at hf; contradiction⟩
        refine wp_let (Qret := Q) (A := A)
          (wp_call4_eval strconvParseMagSpec (fun _ h => h) (fun _ h => h)
            (fun _ h => h) (fun _ h => h) ?_)
        refine ⟨b0Byte :: tl, R, hm, ?_⟩
        have hLim : (0x80000000#64 : BitVec 64).toNat = 2 ^ (32 - 1) := by decide
        have hSt : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [hLim, hSt]
        cases hRes : strconvParseMagPure (UInt8.ofBitVec base) (2 ^ (32 - 1)) (b0Byte :: tl) 1 with
        | ok v =>
            rw [hRes] at hQ
            refine wp_let_val (v₁ := BitVec.ofNat 32 v) (fun Q' hQ' => ?_) ?_
            · dsimp only [Expr.Wp, CastOp.wp, IntTy.isSigned, evalIntCast]
              simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
              rw [setWidth32_ofNat64]
              exact hQ'
            dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp, BinOp.wp, IntTy.isSigned, evalIntCast]
            simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width, BitVec.setWidth_eq]
            dsimp only [strconvParsePost] at hQ ⊢
            exact hQ
        | invalid => rw [hRes] at hQ; exact hQ
        | overflow => rw [hRes] at hQ; exact hQ
      · have hEq45 : (b0Byte.toBitVec == 45#8) = false := by
          rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; intro h; apply hNeg
          have := congrArg UInt8.ofBitVec h; simpa using this
        have hEq45B : (b0Byte == 45) = false := by simp [hNeg]
        simp only [hEq45B, Bool.false_eq_true, ↓reduceIte] at hQ
        refine ⟨fun ht => by rw [hEq45] at ht; contradiction, fun _ => ?_⟩
        have hLim : (0x7FFFFFFF#64 : BitVec 64).toNat = 2 ^ (32 - 1) - 1 := by decide
        by_cases hPlus : b0Byte = 43
        · have hEq43 : (b0Byte.toBitVec == 43#8) = true := by simp [hPlus]
          have hEq43B : (b0Byte == 43) = true := by simp [hPlus]
          simp only [hEq43B, ↓reduceIte] at hQ
          refine wp_let_val (v₁ := (1#64 : BitVec 64)) (fun Q' hQ' => ?_) ?_
          · refine wp_if (wp_cmp_eq8 b0Byte.toBitVec 43#8 m ?_)
            refine ⟨fun _ => hQ', fun hf => by rw [hEq43] at hf; contradiction⟩
          refine wp_let (Qret := Q) (A := A)
            (wp_call4_eval strconvParseMagSpec (fun _ h => h) (fun _ h => h)
              (fun _ h => h) (fun _ h => h) ?_)
          refine ⟨b0Byte :: tl, R, hm, ?_⟩
          have hSt : (1#64 : BitVec 64).toNat = 1 := rfl
          rw [hLim, hSt]
          cases hRes :
              strconvParseMagPure (UInt8.ofBitVec base) (2 ^ (32 - 1) - 1) (b0Byte :: tl) 1 with
          | ok v =>
              rw [hRes] at hQ
              dsimp only [Expr.Wp]
              refine wp_match_here ?_
              dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp]
              rw [evalIntCast_u64_u32, setWidth32_ofNat64, evalIntCast_u32_i32]
              dsimp only [strconvParsePost] at hQ ⊢
              exact hQ
          | invalid => rw [hRes] at hQ; exact hQ
          | overflow => rw [hRes] at hQ; exact hQ
        · have hEq43 : (b0Byte.toBitVec == 43#8) = false := by
            rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; intro h; apply hPlus
            have := congrArg UInt8.ofBitVec h; simpa using this
          have hEq43B : (b0Byte == 43) = false := by simp [hPlus]
          simp only [hEq43B, Bool.false_eq_true, ↓reduceIte] at hQ
          refine wp_let_val (v₁ := (0#64 : BitVec 64)) (fun Q' hQ' => ?_) ?_
          · refine wp_if (wp_cmp_eq8 b0Byte.toBitVec 43#8 m ?_)
            refine ⟨fun ht => by rw [hEq43] at ht; contradiction, fun _ => hQ'⟩
          refine wp_let (Qret := Q) (A := A)
            (wp_call4_eval strconvParseMagSpec (fun _ h => h) (fun _ h => h)
              (fun _ h => h) (fun _ h => h) ?_)
          refine ⟨b0Byte :: tl, R, hm, ?_⟩
          have hSt : (0#64 : BitVec 64).toNat = 0 := rfl
          rw [hLim, hSt]
          cases hRes :
              strconvParseMagPure (UInt8.ofBitVec base) (2 ^ (32 - 1) - 1) (b0Byte :: tl) 0 with
          | ok v =>
              rw [hRes] at hQ
              dsimp only [Expr.Wp]
              refine wp_match_here ?_
              dsimp only [Expr.Wp, Expr.mkTagged, CastOp.wp]
              rw [evalIntCast_u64_u32, setWidth32_ofNat64, evalIntCast_u32_i32]
              dsimp only [strconvParsePost] at hQ ⊢
              exact hQ
          | invalid => rw [hRes] at hQ; exact hQ
          | overflow => rw [hRes] at hQ; exact hQ
  · simp only [hvb, Bool.not_false, ↓reduceIte, strconvParsePost] at hQ
    have hvbBV : (!strconvValidBase (UInt8.ofBitVec base)) = true := by simp [hvb]
    refine ⟨fun _ => hQ, fun hf => by rw [hvbBV] at hf; contradiction⟩

private theorem strconvI64tosBody_wp {dst : SliceVal} {v : BitVec 64} {base : BitVec 8}
    {m : _root_.Mem 64} {Q : Post StrconvFmtRetTy} {A : AbortPost}
    (h : strconvI64tosSpec (dst, v, base, ()) m Q A) :
    Expr.Wp [] Q Q A (strconvI64tosBody (V := Val) strconvFmtMagSpec dst v base) m := by
  unfold strconvI64tosSpec at h
  unfold strconvI64tosBody strconvCall4
  by_cases hv : v.toInt < 0
  · have hSlt : decide (v.toInt < (0#64 : BitVec 64).toInt) = true := by simp [hv]
    refine wp_if_eval (b0 := true) (fun Q' hQ' => ?_) (fun _ => ?_) (by simp)
    · dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, IntTy.isSigned, BitVec.slt]
      rw [hSlt]; exact hQ'
    refine wp_call4_eval strconvFmtMagSpec
      (fun _ h => h) (v₂ := 0#64 - v) ?_ (fun _ h => h) (fun _ h => h) ?_
    · intro Q' hQ'
      dsimp only [Expr.Wp, CastOp.wp, BinOp.wp, IntTy.isSigned, evalIntCast]
      simp only [↓reduceIte, IntTy.width, bv_signExtend_self]
      exact hQ'
    · simp only [hv, ↓reduceIte] at h
      rw [bv64_neg_of_slt v hv]
      exact h
  · have hSlt : decide (v.toInt < (0#64 : BitVec 64).toInt) = false := by
      simp only [decide_eq_false_iff_not]; simpa using hv
    refine wp_if_eval (b0 := false) (fun Q' hQ' => ?_) (by simp) (fun _ => ?_)
    · dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, IntTy.isSigned, BitVec.slt]
      rw [hSlt]; exact hQ'
    refine wp_call4_eval strconvFmtMagSpec
      (fun _ h => h) (v₂ := v) ?_ (fun _ h => h) (fun _ h => h) ?_
    · intro Q' hQ'
      dsimp only [Expr.Wp, CastOp.wp, IntTy.isSigned, evalIntCast]
      simp only [↓reduceIte, IntTy.width, bv_signExtend_self]
      exact hQ'
    · simp only [hv, ↓reduceIte] at h
      rw [bv64_nonneg_of_slt v hv]
      exact h

private theorem strconvI32tosBody_wp {dst : SliceVal} {v : BitVec 32} {base : BitVec 8}
    {m : _root_.Mem 64} {Q : Post StrconvFmtRetTy} {A : AbortPost}
    (h : strconvI32tosSpec (dst, v, base, ()) m Q A) :
    Expr.Wp [] Q Q A (strconvI32tosBody (V := Val) strconvFmtMagSpec dst v base) m := by
  unfold strconvI32tosSpec at h
  unfold strconvI32tosBody strconvCall4
  by_cases hv : v.toInt < 0
  · have hSlt : decide (v.toInt < (0#32 : BitVec 32).toInt) = true := by simp [hv]
    refine wp_if_eval (b0 := true) (fun Q' hQ' => ?_) (fun _ => ?_) (by simp)
    · dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, IntTy.isSigned, BitVec.slt]
      rw [hSlt]; exact hQ'
    refine wp_call4_eval strconvFmtMagSpec
      (fun _ h => h) (v₂ := (0#32 - v).setWidth 64) ?_ (fun _ h => h) (fun _ h => h) ?_
    · intro Q' hQ'
      dsimp only [Expr.Wp, CastOp.wp, BinOp.wp, IntTy.isSigned, evalIntCast]
      simp only [↓reduceIte, Bool.false_eq_true, IntTy.width, bv_signExtend_self]
      exact hQ'
    · simp only [hv, ↓reduceIte] at h
      rw [bv32_neg_setWidth64_of_slt v hv]
      exact h
  · have hSlt : decide (v.toInt < (0#32 : BitVec 32).toInt) = false := by
      simp only [decide_eq_false_iff_not]; simpa using hv
    refine wp_if_eval (b0 := false) (fun Q' hQ' => ?_) (by simp) (fun _ => ?_)
    · dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, IntTy.isSigned, BitVec.slt]
      rw [hSlt]; exact hQ'
    refine wp_call4_eval strconvFmtMagSpec
      (fun _ h => h) (v₂ := v.setWidth 64) ?_ (fun _ h => h) (fun _ h => h) ?_
    · intro Q' hQ'
      dsimp only [Expr.Wp, CastOp.wp, IntTy.isSigned, evalIntCast]
      simp only [↓reduceIte, Bool.false_eq_true, IntTy.width, bv_signExtend_self]
      exact hQ'
    · simp only [hv, ↓reduceIte] at h
      rw [bv32_nonneg_setWidth64_of_slt v hv]
      exact h

/-- Total abort-free WP correctness of `strconvMod` (`A := fun _ _ => False`, `<= std3`). -/
public theorem strconvMod_wp : strconvMod.Wp strconvSpecs := by
  unfold ClosedModule.Wp strconvMod
  dsimp only [Module.Wp]
  refine ⟨strconvDigitSpec, fun ⟨base, c, ()⟩ m Q A h => strconvDigitBody_wp base c m Q Q A h, ?_⟩
  refine ⟨strconvParseMagSpec, fun ⟨s, start, base, limit, ()⟩ m Q A h =>
    strconvParseMagBody_wp h, ?_⟩
  refine ⟨strconvFmtMagSpec, fun ⟨dst, mag, isNeg, base, ()⟩ m Q A h =>
    strconvFmtMagBody_wp h, ?_⟩
  refine ⟨strconvStou64Spec, fun ⟨s, base, ()⟩ m Q A h => by
    rcases h with ⟨sbs, R, hm, hQ⟩
    unfold strconvCall4
    refine wp_call4_eval strconvParseMagSpec (fun _ h => h) (fun _ h => h)
      (fun _ h => h) (fun _ h => h) ?_
    refine ⟨sbs, R, hm, ?_⟩
    have hLim : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    have hSt : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [hLim, hSt]
    unfold strconvParseU at hQ
    cases hRes : strconvParseMagPure (UInt8.ofBitVec base) (2 ^ 64 - 1) sbs 0 with
    | ok v => rw [hRes] at hQ; exact hQ
    | invalid => rw [hRes] at hQ; exact hQ
    | overflow => rw [hRes] at hQ; exact hQ, ?_⟩
  refine ⟨strconvStoi64Spec, fun ⟨s, base, ()⟩ m Q A h => strconvStoi64Body_wp h, ?_⟩
  refine ⟨strconvStou32Spec, fun ⟨s, base, ()⟩ m Q A h => strconvStou32Body_wp h, ?_⟩
  refine ⟨strconvStoi32Spec, fun ⟨s, base, ()⟩ m Q A h => strconvStoi32Body_wp h, ?_⟩
  refine ⟨strconvU64tosSpec, fun ⟨dst, v, base, ()⟩ m Q A h => by
    unfold strconvCall4
    exact wp_call4_eval strconvFmtMagSpec (fun _ h => h) (fun _ h => h)
      (fun _ h => h) (fun _ h => h) h, ?_⟩
  refine ⟨strconvI64tosSpec, fun ⟨dst, v, base, ()⟩ m Q A h => strconvI64tosBody_wp h, ?_⟩
  refine ⟨strconvU32tosSpec, fun ⟨dst, v, base, ()⟩ m Q A h => by
    unfold strconvCall4
    refine wp_call4_eval strconvFmtMagSpec (fun _ h => h) ?_ (fun _ h => h) (fun _ h => h) h
    intro Q' hQ'
    dsimp only [Expr.Wp, CastOp.wp, IntTy.isSigned, evalIntCast]
    simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
    exact hQ', ?_⟩
  refine ⟨strconvI32tosSpec, fun ⟨dst, v, base, ()⟩ m Q A h => strconvI32tosBody_wp h, ?_⟩
  repeat (first
    | exact LeanQbe.T.Frontend.Hare.TRel.nil_wf
    | apply LeanQbe.T.Frontend.Hare.TRel.cons_wf
    | exact (fun _ _ _ _ h => h))

/-- End-to-end compiler correctness for `strconvMod` via `ClosedModule.toT_ok` (`<= std3`). -/
public theorem strconvMod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      ModuleOk Γ strconvTMod ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym)
        strconvSpecs strconvMod.exportSyms :=
  strconvMod.toT_ok strconvMod_wf strconvMod_wp

end WfAndHelpers

end LeanQbe.T.Frontend.Hare.Std
