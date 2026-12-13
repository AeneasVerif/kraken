/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Base64.ValidateB32

import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `encoding::base64` & `encoding::base32` Module (`Hare.Std.Base64`)

Implements Hare's RFC 4648 `encoding::base64` (`std` and `url`, padded and raw unpadded) and
`encoding::base32` (`std` and `hex`, padded and raw unpadded) packages in verified Hare Core PHOAS
with branchless constant-time arithmetic, zero `.rodata` lookup tables, parameterized shared core
`.letFn` helpers (`≤ 6` GPR ABI limits), zero `.rodata` LUTs, and zero aborts
(`A := fun _ _ => False`),
compiled via `ClosedModule.toT_ok <= std3`.

Proves exact round-trip and strict RFC 4648 canonicality (rejecting non-canonical trailing pad
bits, invalid lengths `% 4 == 1` / `% 8 ∈ {1, 3, 6}`, and misplaced `'='` padding).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation

private theorem b64EncodeBytes_chunk (isUrl usePad : Bool) :
    ∀ (k : Nat) (s : List UInt8) (_hk : 3 * k + 2 < s.length),
    (b64EncodeBytes isUrl usePad s).take (4 * (k + 1)) =
      (b64EncodeBytes isUrl usePad s).take (4 * k) ++
        [b64EncodeChar isUrl ((s[3 * k]'(by omega)).toNat / 4),
         b64EncodeChar isUrl ((s[3 * k]'(by omega)).toNat % 4 * 16 +
           (s[3 * k + 1]'(by omega)).toNat / 16),
         b64EncodeChar isUrl ((s[3 * k + 1]'(by omega)).toNat % 16 * 4 +
           (s[3 * k + 2]'(by omega)).toNat / 64),
         b64EncodeChar isUrl ((s[3 * k + 2]'(by omega)).toNat % 64)]
  | 0, _ :: _ :: _ :: _, _ => by dsimp only [b64EncodeBytes]; simp [Nat.mul_zero]
  | k + 1, _ :: _ :: _ :: rest, hk => by
      have ih := b64EncodeBytes_chunk isUrl usePad k rest (by simp at hk; omega)
      dsimp only [b64EncodeBytes]
      simp only [show 4 * (k + 1 + 1) = (4 * (k + 1)).succ.succ.succ.succ from rfl,
        show 4 * (k + 1) = (4 * k).succ.succ.succ.succ from rfl,
        List.take_succ_cons, show 3 * (k + 1) = 3 * k + 3 from rfl,
        List.getElem_cons_succ, List.cons_append]
      exact congrArg (fun tl => _ :: _ :: _ :: _ :: tl) ih

private theorem b64EncodeBytes_split (isUrl usePad : Bool) :
    ∀ (s : List UInt8),
    b64EncodeBytes isUrl usePad s =
      (b64EncodeBytes isUrl usePad s).take (4 * (s.length / 3)) ++
        b64EncodeBytes isUrl usePad (s.drop (3 * (s.length / 3)))
  | [] | [_] | [_, _] => by simp
  | b0 :: b1 :: b2 :: rest => by
      have ih := b64EncodeBytes_split isUrl usePad rest
      have hDiv : (b0 :: b1 :: b2 :: rest).length / 3 = rest.length / 3 + 1 := by simp; omega
      rw [hDiv, show 4 * (rest.length / 3 + 1) =
          (4 * (rest.length / 3)).succ.succ.succ.succ from rfl,
        show 3 * (rest.length / 3 + 1) = (3 * (rest.length / 3)).succ.succ.succ from rfl]
      dsimp only [b64EncodeBytes]
      simp only [List.drop_succ_cons, List.take_succ_cons, List.cons_append]
      exact congrArg (fun tl => _ :: _ :: _ :: _ :: tl) ih

private theorem b64_4mul_le_len (usePad : Bool) (n : Nat) :
    4 * (n / 3) ≤ b64EncodedLenNat usePad n := by
  dsimp only [b64EncodedLenNat]
  rcases n % 3 with _ | _ | _
  · exact Nat.le_of_eq (Nat.mul_comm _ _)
  all_goals exact Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.le_add_right _ _)

private theorem b64EncodedLen_bounds (usePad : Bool) (n : Nat) :
    (n % 3 = 0 → b64EncodedLenNat usePad n = 4 * (n / 3)) ∧
    (n % 3 ≠ 0 → usePad = true → b64EncodedLenNat usePad n = 4 * (n / 3) + 4) ∧
    (n % 3 ≠ 0 → usePad = false →
      4 * (n / 3) < b64EncodedLenNat usePad n ∧ b64EncodedLenNat usePad n < 4 * (n / 3) + 4) := by
  dsimp only [b64EncodedLenNat]
  rcases n % 3 with _ | _ | _
  · exact ⟨fun _ => Nat.mul_comm _ _, fun h => absurd rfl h, fun h => absurd rfl h⟩
  all_goals
    refine ⟨(by intro h; cases h), ?_, ?_⟩
    · intro _ hu; rw [hu]; simp [Nat.mul_comm]
    · intro _ hu; rw [hu]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_comm (n / 3) 4]; omega

private theorem b64EncodeBytes_take_le (isUrl usePad : Bool) (s : List UInt8)
    (k : Nat) (hk : k ≤ s.length / 3) :
    ((b64EncodeBytes isUrl usePad s).take (4 * k)).length = 4 * k :=
  List.length_take_of_le (b64EncodeBytes_length isUrl usePad s ▸
    Nat.le_trans (Nat.mul_le_mul_left 4 hk) (b64_4mul_le_len usePad s.length))

public theorem radixEncodedLen_ovf_iff {inB outB qMax : Nat}
    (lenNat : Bool → Nat → Nat) (houtB : 0 < outB)
    (hB : ∀ usePad n,
      (n % inB = 0 → lenNat usePad n = outB * (n / inB)) ∧
      (n % inB ≠ 0 → usePad = true → lenNat usePad n = outB * (n / inB) + outB) ∧
      (n % inB ≠ 0 → usePad = false →
        outB * (n / inB) < lenNat usePad n ∧ lenNat usePad n < outB * (n / inB) + outB))
    (hqMax : outB * (qMax + 1) = 2 ^ 64) (usePad : Bool) (n : Nat) :
    (¬(n / inB < qMax + 1) ∨ (usePad = true ∧ n / inB = qMax ∧ n % inB ≠ 0)) ↔
      2 ^ 64 ≤ lenNat usePad n := by
  have hqSum : outB * qMax + outB = 2 ^ 64 := by rw [← Nat.mul_succ, hqMax]
  have hLeQ : ∀ _ : n / inB < qMax + 1, outB * (n / inB) ≤ outB * qMax := fun h =>
    Nat.mul_le_mul_left outB (Nat.le_of_lt_succ h)
  have hGeQ : ∀ _ : ¬(n / inB < qMax + 1), 2 ^ 64 ≤ outB * (n / inB) := fun h => by
    rw [← hqMax]; exact Nat.mul_le_mul_left outB (Nat.not_lt.mp h)
  cases usePad
  · have hb := hB false n
    by_cases hlt : n / inB < qMax + 1
    · have _ := hLeQ hlt
      simp only [hlt, not_true_eq_false, Bool.false_eq_true, false_and, or_false, false_iff,
        Nat.not_le]
      by_cases hm0 : n % inB = 0
      · rw [hb.1 hm0]; omega
      · obtain ⟨_, _⟩ := hb.2.2 hm0 rfl; omega
    · have hge := hGeQ hlt
      simp only [hlt, not_false_eq_true, Bool.false_eq_true, false_and, or_false, true_iff]
      by_cases hm0 : n % inB = 0
      · rw [hb.1 hm0]; exact hge
      · obtain ⟨_, _⟩ := hb.2.2 hm0 rfl; omega
  · have hb := hB true n
    by_cases hlt : n / inB < qMax + 1
    · have _ := hLeQ hlt
      by_cases hm0 : n % inB = 0
      · rw [hb.1 hm0]
        simp only [hlt, not_true_eq_false, hm0, ne_eq, and_false, or_false, false_iff, Nat.not_le]
        omega
      · rw [hb.2.1 hm0 rfl]
        simp only [hlt, not_true_eq_false, true_and, ne_eq, hm0, not_false_eq_true, and_true,
          false_or]
        by_cases heq : n / inB = qMax
        · simp only [heq, true_iff]; omega
        · have hlt2 : n / inB < qMax := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) heq
          have : outB * (n / inB) + outB ≤ outB * qMax := by
            calc outB * (n / inB) + outB = outB * (n / inB + 1) := (Nat.mul_succ _ _).symm
              _ ≤ outB * qMax := Nat.mul_le_mul_left outB hlt2
          simp only [heq, false_iff, Nat.not_le]; omega
    · have hge := hGeQ hlt
      simp only [hlt, not_false_eq_true, true_or, true_iff]
      by_cases hm0 : n % inB = 0
      · rw [hb.1 hm0]; exact hge
      · rw [hb.2.1 hm0 rfl]; omega

private theorem b64EncodedLen_ovf_iff (usePad : Bool) (n : Nat) :
    (¬(n / 3 < 0x4000000000000000) ∨
      (usePad = true ∧ n / 3 = 0x3fffffffffffffff ∧ n % 3 ≠ 0)) ↔
    2 ^ 64 ≤ b64EncodedLenNat usePad n :=
  radixEncodedLen_ovf_iff b64EncodedLenNat (by decide) b64EncodedLen_bounds (by decide) usePad n

/-- Shared block-store finish lemma for `b64EncodeCore_wp` and `b32EncodeCore_wp`. -/
public theorem encode_blk_store_finish {retTy : HareTy}
    {dst : SliceVal} {R : _root_.Mem 64 → Prop} {m' : _root_.Mem 64}
    {Q' : Post .void} {Qret : Post retTy} {A : AbortPost}
    (outB : Nat) {k : Nat} {out dbs : List UInt8} (cs : List UInt8) (diBV : BitVec 64)
    (hcsLen : cs.length = outB)
    (hdiNat : diBV.toNat = outB * k)
    (hPrefLen : (out.take (outB * k)).length = outB * k)
    (hFitBlk : outB * (k + 1) ≤ dbs.length)
    (hdLt : dbs.length < 2 ^ 64)
    (hChunk : out.take (outB * (k + 1)) = out.take (outB * k) ++ cs)
    (hm' : (sliceBytes dst (out.take (outB * k) ++ dbs.drop (outB * k)) ⋆ R) m')
    (hCont : ∀ m'',
      (sliceBytes dst (out.take (outB * (k + 1)) ++ dbs.drop (outB * (k + 1))) ⋆ R) m'' →
      Q' () m'') :
    Expr.Wp [] Q' Qret A (storeSeqExpr dst diBV 0 (cs.map UInt8.toBitVec)) m' := by
  have hMulAdd : outB * (k + 1) = outB * k + outB := by rw [Nat.mul_add, Nat.mul_one]
  have hYsLen : (cs.map UInt8.toBitVec).length ≤ (dbs.drop (outB * k)).length := by
    rw [List.length_map, hcsLen, List.length_drop]; omega
  have hTotLt : (out.take (outB * k)).length + (dbs.drop (outB * k)).length < 2 ^ 64 := by
    rw [hPrefLen, List.length_drop]; omega
  refine storeSeqExpr_wp (cs.map UInt8.toBitVec) 0 (out.take (outB * k)) (dbs.drop (outB * k))
    diBV m' (by rw [hdiNat, hPrefLen, Nat.add_zero]) hYsLen hTotLt hm' ?_
  intro m'' hm''
  have hMap : ∀ l : List UInt8, (l.map UInt8.toBitVec).map UInt8.ofBitVec = l := fun l => by
    induction l with
    | nil => rfl
    | cons x _ ih => exact congrArg (x :: ·) ih
  rw [List.length_map, hcsLen, list_drop_add, ← hMulAdd, hMap cs, ← hChunk] at hm''
  exact hCont m'' hm''

/-! ### Encode Cores (`5` GPR arguments: `dst`, `src`, `flags`) -/

@[expose] public def radixEncodeCore
    (inB qHiMax qEdgeMax : BitVec 64)
    (lenCore : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      V .bool → V .size → Expr V L F retTy .size)
    (mulIn mulOut : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      V .size → Expr V L F retTy .size)
    (blk : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      F [.u8, .u8] .u8 → V (.slice .u8) → V (.slice .u8) →
      V .size → V .size → V .u8 → Expr V L F retTy .void)
    (tail : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      F [.u8, .u8] .u8 → V (.slice .u8) → V (.slice .u8) →
      V .size → V .size → V .size → V .bool → V .u8 → Expr V L F retTy .void)
    {V L F retTy} (fEncChar : F [.u8, .u8] .u8)
    (dst src : V (.slice .u8)) (flags : V .u8) : Expr V L F retTy HexEncodeRetTy :=
  letₕ sLen := (Expr.var src).sliceLen;
  letₕ dLen := (Expr.var dst).sliceLen;
  letₕ q := Builders.div (.var sLen) (size inB);
  letₕ r := Builders.rem (.var sLen) (size inB);
  letₕ usePad := Builders.cmp .ne (Builders.bitAnd (.var flags) (u8 2#8)) (u8 0#8);
  letₕ qHi := .unop .boolNot (Builders.cmp .lt (.var q) (size qHiMax));
  letₕ qEdge := hAnd (.var usePad)
    (hAnd (Builders.cmp .eq (.var q) (size qEdgeMax))
      (Builders.cmp .ne (.var r) (size 0#64)));
  letₕ ovf := hOr (.var qHi) (.var qEdge);
  ifₕ .var ovf thenₕ Expr.mkTagged Member.here.there (.const ())
  elseₕ
  letₕ need := lenCore usePad sLen;
  ifₕ Builders.cmp .lt (.var dLen) (.var need) thenₕ Expr.mkTagged Member.here.there (.const ())
  elseₕ
  ((size 0#64).forWhile
    (fun k => Builders.cmp .lt (.var k) (.var q))
    (fun cont _ k =>
      letₕ si := mulIn k;
      letₕ di := mulOut k;
      (blk fEncChar dst src si di flags).seq
        (Expr.jump cont (.var k +ₕ size 1#64)))
    (fun _ =>
      letₕ baseSrc := mulIn q;
      letₕ baseDst := mulOut q;
      (ifₕ Builders.cmp .eq (.var r) (size 0#64) thenₕ (.const ())
      elseₕ tail fEncChar dst src baseSrc baseDst r usePad flags).seq
      (Expr.mkTagged Member.here (.var need))))

@[expose] public def b64EncodeBlkExpr {V L F retTy} (fEncChar : F [.u8, .u8] .u8)
    (dst src : V (.slice .u8)) (si di : V .size) (flags : V .u8) : Expr V L F retTy .void :=
  letₕ b0 := (Expr.var src).sliceIndex (.var si);
  letₕ b1 := (Expr.var src).sliceIndex (.var si +ₕ size 1#64);
  letₕ b2 := (Expr.var src).sliceIndex (.var si +ₕ size 2#64);
  letₕ d0 := u8ShrAndExpr b0 2#32 0x3f#8;
  letₕ d1 := u8Pack2Expr b0 3#8 4#32 b1 4#32;
  letₕ d2 := u8Pack2Expr b1 15#8 2#32 b2 6#32;
  letₕ d3 := u8ShrAndExpr b2 0#32 0x3f#8;
  letₕ c0 := .call fEncChar (.cons (.var flags) (.cons (.var d0) .nil));
  letₕ c1 := .call fEncChar (.cons (.var flags) (.cons (.var d1) .nil));
  letₕ c2 := .call fEncChar (.cons (.var flags) (.cons (.var d2) .nil));
  letₕ c3 := .call fEncChar (.cons (.var flags) (.cons (.var d3) .nil));
  storeSeqExpr dst di 0 [c0, c1, c2, c3]

@[expose] public def b64EncodeTailExpr {V L F retTy} (fEncChar : F [.u8, .u8] .u8)
    (dst src : V (.slice .u8)) (baseSrc baseDst r : V .size) (usePad : V .bool) (flags : V .u8) :
    Expr V L F retTy .void :=
  letₕ b0 := (Expr.var src).sliceIndex (.var baseSrc);
  letₕ b1 := ifₕ Builders.cmp .eq (.var r) (size 2#64)
    thenₕ (Expr.var src).sliceIndex (.var baseSrc +ₕ size 1#64) elseₕ u8 0#8;
  letₕ zero := u8 0#8;
  letₕ d0 := u8ShrAndExpr b0 2#32 0x3f#8;
  letₕ d1 := u8Pack2Expr b0 3#8 4#32 b1 4#32;
  letₕ d2 := u8Pack2Expr b1 15#8 2#32 zero 0#32;
  letₕ c0 := .call fEncChar (.cons (.var flags) (.cons (.var d0) .nil));
  letₕ c1 := .call fEncChar (.cons (.var flags) (.cons (.var d1) .nil));
  letₕ c2 := .call fEncChar (.cons (.var flags) (.cons (.var d2) .nil));
  (storeSeqExpr dst baseDst 0 [c0, c1]).seq
  ((ifₕ Builders.cmp .eq (.var r) (size 2#64)
    thenₕ .sliceStore (.var dst) (.var baseDst +ₕ size 2#64) (.var c2) elseₕ .const ()).seq
  (ifₕ .var usePad thenₕ
    (ifₕ Builders.cmp .eq (.var r) (size 1#64)
      thenₕ .sliceStore (.var dst) (.var baseDst +ₕ size 2#64) (u8 61#8) elseₕ .const ()).seq
    (.sliceStore (.var dst) (.var baseDst +ₕ size 3#64) (u8 61#8))
  elseₕ .const ()))

@[expose] public def b64EncodeCore {V L F retTy} (fEncChar : F [.u8, .u8] .u8)
    (dst src : V (.slice .u8)) (flags : V .u8) : Expr V L F retTy HexEncodeRetTy :=
  radixEncodeCore 3#64 0x4000000000000000#64 0x3fffffffffffffff#64
    b64EncodedLenCore (fun k => (.var k <<ₕ u32 1#32) +ₕ .var k) (fun k => .var k <<ₕ u32 2#32)
    b64EncodeBlkExpr b64EncodeTailExpr fEncChar dst src flags

@[expose] public def b32EncodeBlkExpr {V L F retTy} (fEncChar : F [.u8, .u8] .u8)
    (dst src : V (.slice .u8)) (si di : V .size) (flags : V .u8) : Expr V L F retTy .void :=
  letₕ b0 := (Expr.var src).sliceIndex (.var si);
  letₕ b1 := (Expr.var src).sliceIndex (.var si +ₕ size 1#64);
  letₕ b2 := (Expr.var src).sliceIndex (.var si +ₕ size 2#64);
  letₕ b3 := (Expr.var src).sliceIndex (.var si +ₕ size 3#64);
  letₕ b4 := (Expr.var src).sliceIndex (.var si +ₕ size 4#64);
  letₕ d0 := u8ShrAndExpr b0 3#32 31#8;
  letₕ d1 := u8Pack2Expr b0 7#8 2#32 b1 6#32;
  letₕ d2 := u8ShrAndExpr b1 1#32 31#8;
  letₕ d3 := u8Pack2Expr b1 1#8 4#32 b2 4#32;
  letₕ d4 := u8Pack2Expr b2 15#8 1#32 b3 7#32;
  letₕ d5 := u8ShrAndExpr b3 2#32 31#8;
  letₕ d6 := u8Pack2Expr b3 3#8 3#32 b4 5#32;
  letₕ d7 := u8ShrAndExpr b4 0#32 31#8;
  letₕ c0 := .call fEncChar (.cons (.var flags) (.cons (.var d0) .nil));
  letₕ c1 := .call fEncChar (.cons (.var flags) (.cons (.var d1) .nil));
  letₕ c2 := .call fEncChar (.cons (.var flags) (.cons (.var d2) .nil));
  letₕ c3 := .call fEncChar (.cons (.var flags) (.cons (.var d3) .nil));
  letₕ c4 := .call fEncChar (.cons (.var flags) (.cons (.var d4) .nil));
  letₕ c5 := .call fEncChar (.cons (.var flags) (.cons (.var d5) .nil));
  letₕ c6 := .call fEncChar (.cons (.var flags) (.cons (.var d6) .nil));
  letₕ c7 := .call fEncChar (.cons (.var flags) (.cons (.var d7) .nil));
  storeSeqExpr dst di 0 [c0, c1, c2, c3, c4, c5, c6, c7]

@[expose] public def b32EncodeTailExpr {V L F retTy} (fEncChar : F [.u8, .u8] .u8)
    (dst src : V (.slice .u8)) (baseSrc baseDst r : V .size) (usePad : V .bool) (flags : V .u8) :
    Expr V L F retTy .void :=
  letₕ b0 := (Expr.var src).sliceIndex (.var baseSrc);
  letₕ b1 := ifₕ Builders.cmp .lt (.var r) (size 2#64) thenₕ u8 0#8
    elseₕ (Expr.var src).sliceIndex (.var baseSrc +ₕ size 1#64);
  letₕ b2 := ifₕ Builders.cmp .lt (.var r) (size 3#64) thenₕ u8 0#8
    elseₕ (Expr.var src).sliceIndex (.var baseSrc +ₕ size 2#64);
  letₕ b3 := ifₕ Builders.cmp .lt (.var r) (size 4#64) thenₕ u8 0#8
    elseₕ (Expr.var src).sliceIndex (.var baseSrc +ₕ size 3#64);
  letₕ zero := u8 0#8;
  letₕ d0 := u8ShrAndExpr b0 3#32 31#8;
  letₕ d1 := u8Pack2Expr b0 7#8 2#32 b1 6#32;
  letₕ d2 := u8ShrAndExpr b1 1#32 31#8;
  letₕ d3 := u8Pack2Expr b1 1#8 4#32 b2 4#32;
  letₕ d4 := u8Pack2Expr b2 15#8 1#32 b3 7#32;
  letₕ d5 := u8ShrAndExpr b3 2#32 31#8;
  letₕ d6 := u8Pack2Expr b3 3#8 3#32 zero 0#32;
  letₕ c0 := .call fEncChar (.cons (.var flags) (.cons (.var d0) .nil));
  letₕ c1 := .call fEncChar (.cons (.var flags) (.cons (.var d1) .nil));
  letₕ c2 := .call fEncChar (.cons (.var flags) (.cons (.var d2) .nil));
  letₕ c3 := .call fEncChar (.cons (.var flags) (.cons (.var d3) .nil));
  letₕ c4 := .call fEncChar (.cons (.var flags) (.cons (.var d4) .nil));
  letₕ c5 := .call fEncChar (.cons (.var flags) (.cons (.var d5) .nil));
  letₕ c6 := .call fEncChar (.cons (.var flags) (.cons (.var d6) .nil));
  (storeSeqExpr dst baseDst 0 [c0, c1]).seq
  ((ifₕ Builders.cmp .lt (.var r) (size 2#64) thenₕ .const ()
    elseₕ storeSeqExpr dst baseDst 2 [c2, c3]).seq
  ((ifₕ Builders.cmp .lt (.var r) (size 3#64) thenₕ .const ()
    elseₕ (Expr.var dst).sliceStore (.var baseDst +ₕ size 4#64) (.var c4)).seq
  ((ifₕ Builders.cmp .lt (.var r) (size 4#64) thenₕ .const ()
    elseₕ storeSeqExpr dst baseDst 5 [c5, c6]).seq
  (ifₕ .var usePad thenₕ
    letₕ tailC := ifₕ Builders.cmp .eq (.var r) (size 1#64) thenₕ size 2#64
      elseₕ ifₕ Builders.cmp .eq (.var r) (size 2#64) thenₕ size 4#64
      elseₕ ifₕ Builders.cmp .eq (.var r) (size 3#64) thenₕ size 5#64 elseₕ size 7#64;
    (Expr.var tailC).forWhile
      (fun j => Builders.cmp .lt (.var j) (size 8#64))
      (fun cont _ j =>
        ((Expr.var dst).sliceStore (.var baseDst +ₕ .var j) (u8 61#8)).seq
          (Expr.jump cont (.var j +ₕ size 1#64)))
      (fun _ => .const ())
  elseₕ .const ()))))

@[expose] public def b32EncodeCore {V L F retTy} (fEncChar : F [.u8, .u8] .u8)
    (dst src : V (.slice .u8)) (flags : V .u8) : Expr V L F retTy HexEncodeRetTy :=
  radixEncodeCore 5#64 0x2000000000000000#64 0x1fffffffffffffff#64
    b32EncodedLenCore (fun k => (.var k <<ₕ u32 2#32) +ₕ .var k) (fun k => .var k <<ₕ u32 3#32)
    b32EncodeBlkExpr b32EncodeTailExpr fEncChar dst src flags

private theorem wp_encOvf_edge {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (usePad : Bool) (q r cq cr : Val .size) (m : _root_.Mem 64)
    (hQ : Q (usePad && ((q == cq) && (r != cr))) m) :
    Expr.Wp ρ Q Qret A
      (hAnd (.var usePad) (hAnd (Builders.cmp .eq (.var q) (size cq))
        (Builders.cmp .ne (.var r) (size cr)))) m := by
  dsimp only [hAnd, Expr.Wp, BinOp.wp, HareCmp.evalBits]
  cases usePad
  · exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => hQ⟩
  · refine ⟨fun _ => ⟨fun hq => by simpa [hq] using hQ, fun hq => by simpa [hq] using hQ⟩,
      fun h => absurd h (by decide)⟩

public theorem radixEncodeCore_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    (inB qHiMax qEdgeMax : BitVec 64)
    (lenCore : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      V .bool → V .size → Expr V L F retTy .size)
    (mulIn mulOut : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      V .size → Expr V L F retTy .size)
    (blk : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      F [.u8, .u8] .u8 → V (.slice .u8) → V (.slice .u8) →
      V .size → V .size → V .u8 → Expr V L F retTy .void)
    (tail : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      F [.u8, .u8] .u8 → V (.slice .u8) → V (.slice .u8) →
      V .size → V .size → V .size → V .bool → V .u8 → Expr V L F retTy .void)
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    (hLenWf : ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂}
      {p₁ : V₁ .bool} {p₂ : V₂ .bool} {n₁ : V₁ .size} {n₂ : V₂ .size},
      ⟨.bool, p₁, p₂⟩ ∈ Gv' → ⟨.size, n₁, n₂⟩ ∈ Gv' →
      Expr.Wf (retTy := retTy) Gv' Gl' Gf (lenCore p₁ n₁) (lenCore p₂ n₂))
    (hMulInWf : ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂} {x₁ : V₁ .size} {x₂ : V₂ .size},
      ⟨.size, x₁, x₂⟩ ∈ Gv' → Expr.Wf (retTy := retTy) Gv' Gl' Gf (mulIn x₁) (mulIn x₂))
    (hMulOutWf : ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂} {x₁ : V₁ .size} {x₂ : V₂ .size},
      ⟨.size, x₁, x₂⟩ ∈ Gv' → Expr.Wf (retTy := retTy) Gv' Gl' Gf (mulOut x₁) (mulOut x₂))
    (hBlkWf : ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂}
      {f₁ : F₁ [.u8, .u8] .u8} {f₂ : F₂ [.u8, .u8] .u8}
      {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
      {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
      {si₁ : V₁ .size} {si₂ : V₂ .size} {di₁ : V₁ .size} {di₂ : V₂ .size}
      {fl₁ : V₁ .u8} {fl₂ : V₂ .u8},
      ⟨([.u8, .u8], .u8), f₁, f₂⟩ ∈ Gf → ⟨.slice .u8, d₁, d₂⟩ ∈ Gv' →
      ⟨.slice .u8, s₁, s₂⟩ ∈ Gv' → ⟨.size, si₁, si₂⟩ ∈ Gv' → ⟨.size, di₁, di₂⟩ ∈ Gv' →
      ⟨.u8, fl₁, fl₂⟩ ∈ Gv' →
      Expr.Wf (retTy := retTy) Gv' Gl' Gf (blk f₁ d₁ s₁ si₁ di₁ fl₁) (blk f₂ d₂ s₂ si₂ di₂ fl₂))
    (hTailWf : ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂}
      {f₁ : F₁ [.u8, .u8] .u8} {f₂ : F₂ [.u8, .u8] .u8}
      {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
      {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
      {bs₁ : V₁ .size} {bs₂ : V₂ .size} {bd₁ : V₁ .size} {bd₂ : V₂ .size}
      {r₁ : V₁ .size} {r₂ : V₂ .size}
      {pad₁ : V₁ .bool} {pad₂ : V₂ .bool} {fl₁ : V₁ .u8} {fl₂ : V₂ .u8},
      ⟨([.u8, .u8], .u8), f₁, f₂⟩ ∈ Gf → ⟨.slice .u8, d₁, d₂⟩ ∈ Gv' →
      ⟨.slice .u8, s₁, s₂⟩ ∈ Gv' → ⟨.size, bs₁, bs₂⟩ ∈ Gv' → ⟨.size, bd₁, bd₂⟩ ∈ Gv' →
      ⟨.size, r₁, r₂⟩ ∈ Gv' → ⟨.bool, pad₁, pad₂⟩ ∈ Gv' → ⟨.u8, fl₁, fl₂⟩ ∈ Gv' →
      Expr.Wf (retTy := retTy) Gv' Gl' Gf
        (tail f₁ d₁ s₁ bs₁ bd₁ r₁ pad₁ fl₁) (tail f₂ d₂ s₂ bs₂ bd₂ r₂ pad₂ fl₂))
    {f₁ : F₁ [.u8, .u8] .u8} {f₂ : F₂ [.u8, .u8] .u8}
    (hf : ⟨([.u8, .u8], .u8), f₁, f₂⟩ ∈ Gf)
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8}
    (_hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    (_hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (radixEncodeCore inB qHiMax qEdgeMax lenCore mulIn mulOut blk tail f₁ d₁ s₁ fl₁)
      (radixEncodeCore inB qHiMax qEdgeMax lenCore mulIn mulOut blk tail f₂ d₂ s₂ fl₂) := by
  unfold radixEncodeCore
  refine .let_ (.sliceLen (.var hs)) fun _ _ =>
    .let_ (.sliceLen (.var (by hare_mem))) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)) fun _ _ =>
    .let_ (.unop _ (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
    .let_ (hAnd_wf (.var (by hare_mem))
      (hAnd_wf (.binop _ (.var (by hare_mem)) (.const _))
        (.binop _ (.var (by hare_mem)) (.const _)))) fun _ _ =>
    .let_ (hOr_wf (.var (by hare_mem)) (.var (by hare_mem))) fun _ _ =>
    .if_ (.var (.head _)) (.cast _ (.const _))
      (.let_ (hLenWf (by hare_mem) (by hare_mem)) fun _ _ =>
      .if_ (.binop _ (.var (by hare_mem)) (.var (.head _))) (.cast _ (.const _))
        (.loop (.const _)
          (fun _ _ _ _ _ _ =>
            .if_ (.binop _ (.var (.head _)) (.var (by hare_mem)))
              (.let_ (hMulInWf (.head _)) fun _ _ =>
              .let_ (hMulOutWf (by hare_mem)) fun _ _ =>
              .let_ (hBlkWf hf (by hare_mem) (by hare_mem) (by hare_mem) (.head _)
                (by hare_mem)) fun _ _ =>
              .jump (by hare_mem) (.binop _ (.var (by hare_mem)) (.const _)))
              (.jump (by hare_mem)
                (.let_ (hMulInWf (by hare_mem)) fun _ _ =>
                .let_ (hMulOutWf (by hare_mem)) fun _ _ =>
                .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
                  (hTailWf hf (by hare_mem) (by hare_mem) (by hare_mem) (.head _)
                    (by hare_mem) (by hare_mem) (by hare_mem))) fun _ _ =>
                .cast _ (.var (by hare_mem)))))))

public theorem b64EncodeCore_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u8, .u8] .u8} {f₂ : F₂ [.u8, .u8] .u8}
    (hf : ⟨([.u8, .u8], .u8), f₁, f₂⟩ ∈ Gf)
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    (hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (b64EncodeCore f₁ d₁ s₁ fl₁) (b64EncodeCore f₂ d₂ s₂ fl₂) := by
  unfold b64EncodeCore
  refine radixEncodeCore_wf 3#64 0x4000000000000000#64 0x3fffffffffffffff#64
    b64EncodedLenCore (fun k => (.var k <<ₕ u32 1#32) +ₕ .var k) (fun k => .var k <<ₕ u32 2#32)
    b64EncodeBlkExpr b64EncodeTailExpr
    b64EncodedLenCore_wf
    (fun hk => .binop _ (.binop _ (.var hk) (.const _)) (.var hk))
    (fun hk => .binop _ (.var hk) (.const _))
    (fun hf' _ hs' hsi _ _ => by
      unfold b64EncodeBlkExpr
      refine .let_ (.sliceIndex (.var hs') (.var hsi)) fun _ _ =>
        .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
          fun _ _ =>
        .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
          fun _ _ =>
        .let_ (u8ShrAndExpr_wf (by hare_mem) 2#32 0x3f#8) fun _ _ =>
        .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 3#8 4#32 4#32) fun _ _ =>
        .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 15#8 2#32 6#32) fun _ _ =>
        .let_ (u8ShrAndExpr_wf (by hare_mem) 0#32 0x3f#8) fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        storeSeqExpr_wf (by hare_mem) (by hare_mem) 0
          (.cons (by hare_mem) (.cons (by hare_mem) (.cons (by hare_mem)
            (.cons (by hare_mem) .nil)))))
    (fun hf' _ hs' hbs _ _ _ _ => by
      unfold b64EncodeTailExpr
      refine .let_ (.sliceIndex (.var hs') (.var hbs)) fun _ _ =>
        .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _))
          (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
          (.const _)) fun _ _ =>
        .let_ (.const _) fun _ _ =>
        .let_ (u8ShrAndExpr_wf (by hare_mem) 2#32 0x3f#8) fun _ _ =>
        .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 3#8 4#32 4#32) fun _ _ =>
        .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 15#8 2#32 0#32) fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (.call hf' (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
          fun _ _ =>
        .let_ (storeSeqExpr_wf (by hare_mem) (by hare_mem) 0
          (.cons (by hare_mem) (.cons (by hare_mem) .nil))) fun _ _ =>
        .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _))
          (.sliceStore (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _))
            (.var (by hare_mem)))
          (.const _)) fun _ _ =>
        .if_ (.var (by hare_mem))
          (.let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _))
            (.sliceStore (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _))
              (.const _))
            (.const _)) fun _ _ =>
            .sliceStore (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _))
              (.const _))
          (.const _))
    hf hd hs hfl

private theorem b64Enc_d0 (b0 : UInt8) :
    ((b0.toBitVec >>> (2#32).toNat) &&& 0x3f#8).toNat = b0.toNat / 4 := by
  have := b0.toNat_lt
  rw [enc_shrAnd_toNat b0 2#32 0x3f#8 2 6 (by decide) rfl rfl]; omega

private theorem b64Enc_d1 (b0 b1 : UInt8) :
    (((b0.toBitVec &&& 3#8) <<< (4#32).toNat) ||| (b1.toBitVec >>> (4#32).toNat)).toNat =
      b0.toNat % 4 * 16 + b1.toNat / 16 :=
  enc_pack2_toNat b0 b1 3#8 4#32 4#32 2 4 4 (by decide) b1.toNat_lt rfl rfl rfl

private theorem b64Enc_d2 (b1 b2 : UInt8) :
    (((b1.toBitVec &&& 15#8) <<< (2#32).toNat) ||| (b2.toBitVec >>> (6#32).toNat)).toNat =
      b1.toNat % 16 * 4 + b2.toNat / 64 :=
  enc_pack2_toNat b1 b2 15#8 2#32 6#32 4 2 6 (by decide) b2.toNat_lt rfl rfl rfl

private theorem b64Enc_d3 (b2 : UInt8) :
    ((b2.toBitVec >>> (0#32).toNat) &&& 0x3f#8).toNat = b2.toNat % 64 := by
  rw [enc_shrAnd_toNat b2 0#32 0x3f#8 0 6 (by decide) rfl rfl]; simp

private theorem b64TailPad_wp {retTy : HareTy} (flags : BitVec 8) {dst src : SliceVal}
    {dbs sbs prefTail : List UInt8} {R : _root_.Mem 64 → Prop} {mCur : _root_.Mem 64}
    (rBV baseDstBV : BitVec 64)
    (hrNat : rBV.toNat = sbs.length % 3) (hr12 : sbs.length % 3 = 1 ∨ sbs.length % 3 = 2)
    (hBD : baseDstBV.toNat = 4 * (sbs.length / 3))
    (hFit : b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length ≤ dbs.length)
    (hPrefLen : prefTail.length = sbs.length % 3 + 1)
    (hmCur : (sliceBytes dst ((b64EncodeBytes ((flags &&& 1#8) != 0#8)
        ((flags &&& 2#8) != 0#8) sbs).take (4 * (sbs.length / 3)) ++ prefTail ++
          dbs.drop (4 * (sbs.length / 3) + prefTail.length)) ⋆ (sliceBytes src sbs ⋆ R)) mCur)
    (hTailEq : b64EncodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8)
        (sbs.drop (3 * (sbs.length / 3))) =
      if ((flags &&& 2#8) != 0#8) then
        (if sbs.length % 3 = 1 then prefTail ++ [61, 61] else prefTail ++ [61])
      else prefTail)
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (hPost : ∀ mFinal,
      (sliceBytes dst (b64EncodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs ++
          dbs.drop (b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length)) ⋆
        (sliceBytes src sbs ⋆ R)) mFinal → Q () mFinal) :
    Expr.Wp [] Q Qret A
      (ifₕ .var ((flags &&& 2#8) != 0#8) thenₕ
        (ifₕ Builders.cmp .eq (.var rBV) (size 1#64)
          thenₕ .sliceStore (.var dst) (.var baseDstBV +ₕ size 2#64) (u8 61#8) elseₕ .const ()).seq
        (.sliceStore (.var dst) (.var baseDstBV +ₕ size 3#64) (u8 61#8))
      elseₕ .const ()) mCur := by
  let isUrl := (flags &&& 1#8) != 0#8
  let usePad := (flags &&& 2#8) != 0#8
  change b64EncodedLenNat usePad sbs.length ≤ dbs.length at hFit
  let out := b64EncodeBytes isUrl usePad sbs
  have hTakeLen : (out.take (4 * (sbs.length / 3))).length = 4 * (sbs.length / 3) :=
    b64EncodeBytes_take_le isUrl usePad sbs (sbs.length / 3) (Nat.le_refl _)
  have hSplit := b64EncodeBytes_split isUrl usePad sbs
  by_cases hP : usePad = true
  · refine wp_if_true hP ?_
    have hNeedEq : b64EncodedLenNat usePad sbs.length = 4 * (sbs.length / 3) + 4 := by
      unfold b64EncodedLenNat
      rcases hr12 with h | h <;> rw [h] <;> simp [hP] <;> omega
    have hYs1b : 1 ≤ (dbs.drop (4 * (sbs.length / 3) + 3)).length := by
      rw [List.length_drop]; omega
    refine wp_seq.mpr (wp_if (wp_cmpSize .eq rBV 1#64 mCur ?_))
    rcases hr12 with hr1 | hr2
    · have hrEq : rBV = 1#64 := BitVec.eq_of_toNat_eq (hrNat.trans hr1)
      constructor
      · intro _
        have hYs1a : 1 ≤ (dbs.drop (4 * (sbs.length / 3) + 2)).length := by
          rw [List.length_drop]; omega
        have hLenA : baseDstBV.toNat + (2#64 : BitVec 64).toNat =
            (out.take (4 * (sbs.length / 3)) ++ prefTail).length := by
          rw [List.length_append, hTakeLen, hPrefLen, hr1, hBD]; rfl
        have hm1' : (sliceBytes dst ((out.take (4 * (sbs.length / 3)) ++ prefTail) ++
            dbs.drop (4 * (sbs.length / 3) + 2)) ⋆ (sliceBytes src sbs ⋆ R)) mCur := by
          simpa [hPrefLen, hr1] using hmCur
        refine wp_sliceStore_const baseDstBV 2#64 61#8 hLenA hYs1a hm1' fun m2 hm2 => ?_
        have hLenB : baseDstBV.toNat + (3#64 : BitVec 64).toNat =
            (out.take (4 * (sbs.length / 3)) ++ prefTail ++ [61]).length := by
          simp [hTakeLen, hBD, hPrefLen, hr1]
        rw [list_drop_add] at hm2
        refine wp_sliceStore_const baseDstBV 3#64 61#8 hLenB hYs1b hm2 fun m3 hm3 => ?_
        have hTail : b64EncodeBytes isUrl usePad (sbs.drop (3 * (sbs.length / 3))) =
            prefTail ++ [61, 61] := by simpa [usePad, hP, hr1] using hTailEq
        have hOut : out.take (4 * (sbs.length / 3)) ++ prefTail ++ [61, 61] = out := by
          rw [List.append_assoc, ← hTail]; exact hSplit.symm
        rw [list_drop_add, show 4 * (sbs.length / 3) + (2 + 1) + 1 =
            b64EncodedLenNat usePad sbs.length by omega] at hm3
        have hCat : out.take (4 * (sbs.length / 3)) ++ prefTail ++ [61] ++ [⟨61#8⟩] =
            out.take (4 * (sbs.length / 3)) ++ prefTail ++ [61, 61] := by
          simp only [List.append_assoc]; rfl
        change (sliceBytes dst
            ((out.take (4 * (sbs.length / 3)) ++ prefTail ++ [61] ++ [⟨61#8⟩]) ++
            dbs.drop (b64EncodedLenNat usePad sbs.length)) ⋆ (sliceBytes src sbs ⋆ R)) m3 at hm3
        rw [hCat, hOut] at hm3
        exact hPost m3 hm3
      · intro h1f; rw [hrEq] at h1f; exact absurd h1f (by decide)
    · have hNe1 : rBV ≠ 1#64 := fun h => by
        have := congrArg BitVec.toNat h; rw [hrNat, hr2] at this; exact absurd this (by decide)
      constructor
      · intro h1t; exact absurd (eq_of_beq h1t) hNe1
      · intro _
        refine wp_const (t := .void) () mCur ?_
        have hLenB : baseDstBV.toNat + (3#64 : BitVec 64).toNat =
            (out.take (4 * (sbs.length / 3)) ++ prefTail).length := by
          rw [List.length_append, hTakeLen, hPrefLen, hr2, hBD]; rfl
        have hm2' : (sliceBytes dst ((out.take (4 * (sbs.length / 3)) ++ prefTail) ++
            dbs.drop (4 * (sbs.length / 3) + 3)) ⋆ (sliceBytes src sbs ⋆ R)) mCur := by
          simpa [hPrefLen, hr2] using hmCur
        refine wp_sliceStore_const baseDstBV 3#64 61#8 hLenB hYs1b hm2' fun m3 hm3 => ?_
        have hTail : b64EncodeBytes isUrl usePad (sbs.drop (3 * (sbs.length / 3))) =
            prefTail ++ [61] := by simpa [usePad, hP, hr2] using hTailEq
        have hOut : out.take (4 * (sbs.length / 3)) ++ prefTail ++ [61] = out := by
          rw [List.append_assoc, ← hTail]; exact hSplit.symm
        rw [list_drop_add, show 4 * (sbs.length / 3) + 3 + 1 =
            b64EncodedLenNat usePad sbs.length from hNeedEq.symm] at hm3
        change (sliceBytes dst ((out.take (4 * (sbs.length / 3)) ++ prefTail ++ [⟨61#8⟩]) ++
            dbs.drop (b64EncodedLenNat usePad sbs.length)) ⋆ (sliceBytes src sbs ⋆ R)) m3 at hm3
        rw [show (⟨61#8⟩ : UInt8) = 61 from rfl, hOut] at hm3
        exact hPost m3 hm3
  · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
    refine wp_if_false hPf (wp_const (t := .void) () mCur ?_)
    have hTail : b64EncodeBytes isUrl usePad (sbs.drop (3 * (sbs.length / 3))) = prefTail := by
      simpa [usePad, hPf] using hTailEq
    have hOut : out.take (4 * (sbs.length / 3)) ++ prefTail = out := by
      rw [← hTail]; exact hSplit.symm
    have hNeedEq : b64EncodedLenNat usePad sbs.length = 4 * (sbs.length / 3) + prefTail.length := by
      unfold b64EncodedLenNat
      rcases hr12 with h | h <;> rw [h] <;> simp [hPf, hPrefLen, h] <;> omega
    rw [← hNeedEq, hOut] at hmCur
    exact hPost mCur hmCur

private theorem b64EncodeTail_wp {retTy : HareTy}
    {fEncChar : FnSpec [.u8, .u8] .u8} (flags : BitVec 8)
    (hEncSpec : ∀ d' : BitVec 8, ∀ Q' A' m',
      Q' (b64EncodeChar ((flags &&& 1#8) != 0#8) d'.toNat).toBitVec m' →
        fEncChar ⟨flags, d', ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m' : _root_.Mem 64}
    (rBV baseSrcBV baseDstBV : BitVec 64)
    (hrNat : rBV.toNat = sbs.length % 3) (hrNz : sbs.length % 3 ≠ 0)
    (hBS : baseSrcBV.toNat = 3 * (sbs.length / 3))
    (hBD : baseDstBV.toNat = 4 * (sbs.length / 3))
    (hFit : b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length ≤ dbs.length)
    (hDLt : dbs.length < 2 ^ 64)
    (hm' : (sliceBytes dst ((b64EncodeBytes ((flags &&& 1#8) != 0#8)
        ((flags &&& 2#8) != 0#8) sbs).take (4 * (sbs.length / 3)) ++
          dbs.drop (4 * (sbs.length / 3))) ⋆
      (sliceBytes src sbs ⋆ R)) m')
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (hPost : ∀ mFinal,
      (sliceBytes dst (b64EncodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs ++
          dbs.drop (b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length)) ⋆
        (sliceBytes src sbs ⋆ R)) mFinal →
      Q () mFinal) :
    Expr.Wp [] Q Qret A
      (b64EncodeTailExpr (V := Val) fEncChar dst src baseSrcBV baseDstBV rBV
        ((flags &&& 2#8) != 0#8) flags) m' := by
  unfold b64EncodeTailExpr
  let isUrl := (flags &&& 1#8) != 0#8
  let usePad := (flags &&& 2#8) != 0#8
  change b64EncodedLenNat usePad sbs.length ≤ dbs.length at hFit
  let out := b64EncodeBytes isUrl usePad sbs
  have hi0' : 3 * (sbs.length / 3) < sbs.length := divB_zero_lt hrNz
  have hi0 : baseSrcBV.toNat < sbs.length := hBS ▸ hi0'
  have hPrefLen : (out.take (4 * (sbs.length / 3))).length = 4 * (sbs.length / 3) :=
    b64EncodeBytes_take_le isUrl usePad sbs (sbs.length / 3) (Nat.le_refl _)
  have hIdx1 : rBV = 2#64 → baseSrcBV.toNat + (1#64 : BitVec 64).toNat < sbs.length := fun h => by
    have hr2 : sbs.length % 3 = 2 := by rw [← hrNat, h]; rfl
    rw [hBS, show (1#64 : BitVec 64).toNat = 1 from rfl]; exact divB_rem_lt (by omega)
  refine wp_let (wp_srcIndex_var baseSrcBV hi0 hm' ?_)
  let b0 := sbs[3 * (sbs.length / 3)]'hi0'
  have hb0Eq : sbs[baseSrcBV.toNat]'hi0 = b0 := by congr 1
  rw [hb0Eq]
  refine wp_let (wp_guardSrcIndex_eq rBV baseSrcBV 1#64 2#64 hIdx1 hm' ?_)
  intro b1 hb1Zero hb1Idx
  refine wp_let (wp_const (t := .u8) 0#8 m' ?_)
  refine wp_let (u8ShrAndExpr_wp b0.toBitVec 2#32 0x3f#8 (by decide) m' ?_)
  refine wp_let (u8Pack2Expr_wp b0.toBitVec 3#8 4#32 b1.toBitVec 4#32 (by decide) (by decide) m' ?_)
  refine wp_let (u8Pack2Expr_wp b1.toBitVec 15#8 2#32 0#8 0#32 (by decide) (by decide) m' ?_)
  have hd2Nat : (((b1.toBitVec &&& 15#8) <<< (2#32).toNat) |||
      (0#8 >>> (0#32).toNat)).toNat = b1.toNat % 16 * 4 := by
    simpa using b64Enc_d2 b1 0
  refine wp_let (wp_call_encChar (b64EncodeChar isUrl) flags _ m' hEncSpec ?_)
  refine wp_let (wp_call_encChar (b64EncodeChar isUrl) flags _ m' hEncSpec ?_)
  refine wp_let (wp_call_encChar (b64EncodeChar isUrl) flags _ m' hEncSpec ?_)
  let c0 := b64EncodeChar isUrl (b0.toNat / 4)
  let c1 := b64EncodeChar isUrl (b0.toNat % 4 * 16 + b1.toNat / 16)
  let c2 := b64EncodeChar isUrl (b1.toNat % 16 * 4)
  rw [b64Enc_d0 b0, b64Enc_d1 b0 b1, hd2Nat]
  have hr12 : sbs.length % 3 = 1 ∨ sbs.length % 3 = 2 := by
    have := Nat.mod_lt sbs.length (by decide : 0 < 3); omega
  have hMin : 4 * (sbs.length / 3) + 2 ≤ dbs.length ∧
      (sbs.length % 3 = 2 → 4 * (sbs.length / 3) + 3 ≤ dbs.length) := by
    dsimp only [b64EncodedLenNat] at hFit
    by_cases hU : usePad = true
    · rcases hr12 with h | h <;> rw [h] at hFit <;> simp only [hU, ↓reduceIte] at hFit <;> omega
    · have hUf : usePad = false := Bool.eq_false_iff.mpr hU
      rcases hr12 with h | h <;> rw [h] at hFit <;>
        simp only [hUf, Bool.false_eq_true, ↓reduceIte] at hFit <;> omega
  have hYs2 : 2 ≤ (dbs.drop (4 * (sbs.length / 3))).length := by rw [List.length_drop]; omega
  have hTot2 : (out.take (4 * (sbs.length / 3))).length +
      (dbs.drop (4 * (sbs.length / 3))).length < 2 ^ 64 := by
    rw [hPrefLen, List.length_drop]; omega
  refine wp_seq.mpr (storeSeqExpr_wp [c0.toBitVec, c1.toBitVec] 0
    (out.take (4 * (sbs.length / 3))) (dbs.drop (4 * (sbs.length / 3))) baseDstBV m'
    (by rw [hBD, hPrefLen, Nat.add_zero]) hYs2 hTot2 hm' ?_)
  intro m1 hm1
  have hm1' : (sliceBytes dst ((out.take (4 * (sbs.length / 3)) ++ [c0, c1]) ++
      dbs.drop (4 * (sbs.length / 3) + 2)) ⋆ (sliceBytes src sbs ⋆ R)) m1 := by
    rw [← list_drop_add]; exact hm1
  have hOffC : rBV = 2#64 →
      baseDstBV.toNat + 2 = (out.take (4 * (sbs.length / 3)) ++ [c0, c1]).length := fun _ => by
    simp [hPrefLen, hBD]
  have hYsC : rBV = 2#64 → 1 ≤ (dbs.drop (4 * (sbs.length / 3) + 2)).length := fun h => by
    have hr2 : sbs.length % 3 = 2 := by rw [← hrNat, h]; rfl
    have := hMin.2 hr2; rw [List.length_drop]; omega
  have hTotC : (out.take (4 * (sbs.length / 3)) ++ [c0, c1]).length +
      (dbs.drop (4 * (sbs.length / 3) + 2)).length < 2 ^ 64 := by
    rw [List.length_append, hPrefLen, List.length_drop]
    simp only [List.length_cons, List.length_nil]; omega
  refine wp_seq.mpr (wp_guardSliceStore1_eq rBV 2#64 baseDstBV 2
    (out.take (4 * (sbs.length / 3)) ++ [c0, c1]) c2.toBitVec
    (dbs.drop (4 * (sbs.length / 3) + 2)) hOffC hYsC hTotC hm1' ?_)
  intro add2 m2 hAddNe hAddEq hm2
  rw [list_drop_add] at hm2
  rcases hr12 with hr1 | hr2
  · have hNe2 : rBV ≠ 2#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [hrNat, hr1] at this; cases this
    rw [hAddNe hNe2, List.append_nil, List.length_nil, Nat.add_zero] at hm2
    have hb1z := hb1Zero hNe2
    have hDrop1 : sbs.drop (3 * (sbs.length / 3)) = [b0] :=
      list_drop_end1 (3 * (sbs.length / 3)) sbs (by have := Nat.div_add_mod sbs.length 3; omega)
    have hTailEq : b64EncodeBytes isUrl usePad (sbs.drop (3 * (sbs.length / 3))) =
        if usePad then (if sbs.length % 3 = 1 then [c0, c1] ++ [61, 61] else [c0, c1] ++ [61])
        else [c0, c1] := by
      rw [hDrop1]; dsimp only [b64EncodeBytes]
      cases usePad <;> simp [hr1, hb1z, c0, c1]
    exact b64TailPad_wp flags rBV baseDstBV hrNat (Or.inl hr1) hBD hFit (by simp [hr1]) hm2
      hTailEq hPost
  · have hEq2 : rBV = 2#64 := BitVec.eq_of_toNat_eq (hrNat.trans hr2)
    rw [hAddEq hEq2, UInt8.ofBitVec_toBitVec] at hm2
    have hm2' : (sliceBytes dst ((out.take (4 * (sbs.length / 3)) ++ [c0, c1, c2]) ++
        dbs.drop (4 * (sbs.length / 3) + 3)) ⋆ (sliceBytes src sbs ⋆ R)) m2 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.length_singleton]
        using hm2
    have hDrop2 : sbs.drop (3 * (sbs.length / 3)) = [b0, b1] := by
      rw [list_drop_end2 (3 * (sbs.length / 3)) sbs
        (by have := Nat.div_add_mod sbs.length 3; omega), hb1Idx hEq2]
      congr 2; congr 1; rw [hBS]; rfl
    have hTailEq : b64EncodeBytes isUrl usePad (sbs.drop (3 * (sbs.length / 3))) =
        if usePad then (if sbs.length % 3 = 1 then [c0, c1, c2] ++ [61, 61]
          else [c0, c1, c2] ++ [61])
        else [c0, c1, c2] := by
      rw [hDrop2]; dsimp only [b64EncodeBytes]
      cases usePad <;> simp [hr2, c0, c1, c2]
    exact b64TailPad_wp flags rBV baseDstBV hrNat (Or.inr hr2) hBD hFit (by simp [hr2]) hm2'
      hTailEq hPost

public theorem radixEncodeCore_wp {retTy : HareTy}
    (inB_nat outB_nat : Nat) (inB qHiMax qEdgeMax : BitVec 64)
    (lenCore : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      V .bool → V .size → Expr V L F retTy .size)
    (mulIn mulOut : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      V .size → Expr V L F retTy .size)
    (blk : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      F [.u8, .u8] .u8 → V (.slice .u8) → V (.slice .u8) →
      V .size → V .size → V .u8 → Expr V L F retTy .void)
    (tail : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      F [.u8, .u8] .u8 → V (.slice .u8) → V (.slice .u8) →
      V .size → V .size → V .size → V .bool → V .u8 → Expr V L F retTy .void)
    (lenNat : Bool → Nat → Nat) (encodeBytes : Bool → Bool → List UInt8 → List UInt8)
    {fEncChar : FnSpec [.u8, .u8] .u8} (flags : BitVec 8)
    (hinB : inB.toNat = inB_nat) (hinBPos : 0 < inB_nat)
    (hLen0 : ∀ usePad {n}, n % inB_nat = 0 → lenNat usePad n = outB_nat * (n / inB_nat))
    (hLenGe : ∀ usePad n, outB_nat * (n / inB_nat) ≤ lenNat usePad n)
    (hOvfIff : ∀ usePad n,
      (¬(n / inB_nat < qHiMax.toNat) ∨
        (usePad = true ∧ n / inB_nat = qEdgeMax.toNat ∧ n % inB_nat ≠ 0)) ↔
      2 ^ 64 ≤ lenNat usePad n)
    (hSplit0 : ∀ isAlt usePad s, s.length % inB_nat = 0 →
      (encodeBytes isAlt usePad s).take (outB_nat * (s.length / inB_nat)) =
        encodeBytes isAlt usePad s)
    (hLenCore : ∀ usePad (n : BitVec 64) m' Q' (R' : Post retTy) A',
      Q' (BitVec.ofNat 64 (lenNat usePad n.toNat)) m' →
      Expr.Wp [] Q' R' A' (lenCore (V := Val) usePad n) m')
    (mulInFn mulOutFn : BitVec 64 → BitVec 64)
    (hmulInNat : ∀ k : BitVec 64, inB_nat * k.toNat < 2 ^ 64 →
      (mulInFn k).toNat = inB_nat * k.toNat)
    (hmulOutNat : ∀ k : BitVec 64, outB_nat * k.toNat < 2 ^ 64 →
      (mulOutFn k).toNat = outB_nat * k.toNat)
    (hmulInWp : ∀ k m' Q' (R' : Post retTy) A',
      Q' (mulInFn k) m' → Expr.Wp [] Q' R' A' (mulIn k) m')
    (hmulOutWp : ∀ k m' Q' (R' : Post retTy) A',
      Q' (mulOutFn k) m' → Expr.Wp [] Q' R' A' (mulOut k) m')
    {dst src : SliceVal} {dbs sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    {Qret : Post retTy} {A : AbortPost}
    (hBlkWp : ∀ k siBV diBV m' (Q' : Post .void),
      k.toNat < sbs.length / inB_nat →
      siBV.toNat = inB_nat * k.toNat →
      diBV.toNat = outB_nat * k.toNat →
      dbs.length < 2 ^ 64 →
      lenNat ((flags &&& 2#8) != 0#8) sbs.length ≤ dbs.length →
      (k + 1#64).toNat = k.toNat + 1 →
      (sliceBytes dst ((encodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs).take
          (outB_nat * k.toNat) ++ dbs.drop (outB_nat * k.toNat)) ⋆
        (sliceBytes src sbs ⋆ R)) m' →
      (∀ m'', (sliceBytes dst
          ((encodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs).take
            (outB_nat * (k.toNat + 1)) ++ dbs.drop (outB_nat * (k.toNat + 1))) ⋆
          (sliceBytes src sbs ⋆ R)) m'' → Q' () m'') →
      Expr.Wp [] Q' Qret A (blk (V := Val) fEncChar dst src siBV diBV flags) m')
    (hTailWp : ∀ rBV baseSrcBV baseDstBV m' (Q' : Post .void),
      rBV.toNat = sbs.length % inB_nat →
      sbs.length % inB_nat ≠ 0 →
      baseSrcBV.toNat = inB_nat * (sbs.length / inB_nat) →
      baseDstBV.toNat = outB_nat * (sbs.length / inB_nat) →
      dbs.length < 2 ^ 64 →
      lenNat ((flags &&& 2#8) != 0#8) sbs.length ≤ dbs.length →
      (sliceBytes dst ((encodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs).take
          (outB_nat * (sbs.length / inB_nat)) ++ dbs.drop (outB_nat * (sbs.length / inB_nat))) ⋆
        (sliceBytes src sbs ⋆ R)) m' →
      (∀ mFinal, (sliceBytes dst
          (encodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs ++
            dbs.drop (lenNat ((flags &&& 2#8) != 0#8) sbs.length)) ⋆
          (sliceBytes src sbs ⋆ R)) mFinal → Q' () mFinal) →
      Expr.Wp [] Q' Qret A
        (tail (V := Val) fEncChar dst src baseSrcBV baseDstBV rBV
          ((flags &&& 2#8) != 0#8) flags) m')
    (hm : (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m)
    {Q : Post HexEncodeRetTy}
    (hQ : if dbs.length < lenNat ((flags &&& 2#8) != 0#8) sbs.length then
        Q (ValTagged.inj Member.here.there ()) m
      else
        ∀ m', (sliceBytes dst
          (encodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs ++
            dbs.drop (lenNat ((flags &&& 2#8) != 0#8) sbs.length)) ⋆
            (sliceBytes src sbs ⋆ R)) m' →
          Q (ValTagged.inj Member.here
            (BitVec.ofNat 64 (lenNat ((flags &&& 2#8) != 0#8) sbs.length))) m') :
    Expr.Wp [] Q Qret A
      (radixEncodeCore inB qHiMax qEdgeMax lenCore mulIn mulOut blk tail fEncChar dst src flags)
      m := by
  let isAlt := (flags &&& 1#8) != 0#8
  let usePad := (flags &&& 2#8) != 0#8
  change if dbs.length < lenNat usePad sbs.length then
      Q (ValTagged.inj Member.here.there ()) m
    else
      ∀ m', (sliceBytes dst (encodeBytes isAlt usePad sbs ++
          dbs.drop (lenNat usePad sbs.length)) ⋆
          (sliceBytes src sbs ⋆ R)) m' →
        Q (ValTagged.inj Member.here (BitVec.ofNat 64 (lenNat usePad sbs.length))) m'
    at hQ
  have hSProps := sliceBytes_props_of_sep
    (sep_swap2 (sliceBytes dst dbs) (sliceBytes src sbs) R ▸ hm)
  have hDProps := sliceBytes_props_of_sep hm
  have hsLen : src.len.toNat = sbs.length := hSProps.2.1
  have hdLen : dst.len.toNat = dbs.length := hDProps.2.1
  have hsLt : sbs.length < 2 ^ 64 := hsLen ▸ src.len.isLt
  have hdLt : dbs.length < 2 ^ 64 := hdLen ▸ dst.len.isLt
  have hneIn : inB ≠ 0#64 := fun h => by
    have : (0 : Nat) < inB_nat := hinBPos
    rw [← hinB, h] at this; exact Nat.lt_irrefl 0 this
  have hqNat : (src.len / inB).toNat = sbs.length / inB_nat := by
    rw [BitVec.toNat_udiv, hinB, hsLen]
  have hrNat : (src.len % inB).toNat = sbs.length % inB_nat := by
    rw [BitVec.toNat_umod, hinB, hsLen]
  unfold radixEncodeCore
  refine wp_let (wp_sliceLen (t := .u8) src m ?_)
  refine wp_let (wp_sliceLen (t := .u8) dst m ?_)
  refine wp_let (wp_divSize src.len inB hneIn m ?_)
  refine wp_let (wp_remSize src.len inB hneIn m ?_)
  refine wp_let (wp_bitFlag flags 2#8 m ?_)
  refine wp_let (wp_boolNot _ m (wp_cmpSize .lt _ _ m ?_))
  refine wp_let (wp_encOvf_edge usePad _ _ qEdgeMax 0#64 m ?_)
  refine wp_let (wp_hOr_vars _ _ m ?_)
  refine wp_if (wp_var (t := .bool) _ m ?_)
  let qBV := src.len / inB
  let rBV := src.len % inB
  let qHiBV := !(decide (qBV.toNat < qHiMax.toNat))
  let qEdgeBV := usePad && ((qBV == qEdgeMax) && (rBV != 0#64))
  have hEqEdge : qEdgeBV = true ↔
      (usePad = true ∧ sbs.length / inB_nat = qEdgeMax.toNat ∧ sbs.length % inB_nat ≠ 0) := by
    simp only [qEdgeBV, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    constructor
    · rintro ⟨hp, hq', hr'⟩
      refine ⟨hp, hqNat ▸ congrArg BitVec.toNat hq', fun h0 => hr' ?_⟩
      apply BitVec.eq_of_toNat_eq
      simpa only [rBV, hrNat, BitVec.toNat_ofNat, show (0 : Nat) % 2 ^ 64 = 0 by decide] using h0
    · rintro ⟨hp, hq', hr'⟩
      refine ⟨hp, BitVec.eq_of_toNat_eq (hqNat ▸ hq'), fun h0 => hr' ?_⟩
      simpa only [rBV, hrNat, BitVec.toNat_ofNat, show (0 : Nat) % 2 ^ 64 = 0 by decide] using
        congrArg BitVec.toNat h0
  have hOvfIff : (qHiBV || qEdgeBV) = true ↔ 2 ^ 64 ≤ lenNat usePad sbs.length := by
    rw [Bool.or_eq_true, ← hOvfIff usePad sbs.length]
    have hHi : qHiBV = true ↔ ¬(sbs.length / inB_nat < qHiMax.toNat) := by
      dsimp only [qHiBV, qBV]
      rw [hqNat, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [hHi, hEqEdge]
  constructor
  · intro hOvf
    have hGe64 : 2 ^ 64 ≤ lenNat usePad sbs.length := hOvfIff.mp hOvf
    have hShort : dbs.length < lenNat usePad sbs.length := by omega
    refine wp_mkTagged_const (ts := [.size, errTruncated]) Member.here.there () m ?_
    simp only [hShort, ↓reduceIte] at hQ; exact hQ
  · intro hNoOvf
    have hNeedLt : lenNat usePad sbs.length < 2 ^ 64 := by
      by_cases hGe : 2 ^ 64 ≤ lenNat usePad sbs.length
      · exfalso
        have ht : (qHiBV || qEdgeBV) = true := hOvfIff.mpr hGe
        have hNoOvf' : (qHiBV || qEdgeBV) = false := by
          rw [← hNoOvf]
          dsimp only [qHiBV, qEdgeBV, qBV, rBV, HareCmp.evalBits, BitVec.ult]
        rw [hNoOvf'] at ht; cases ht
      · omega
    refine wp_let (hLenCore usePad src.len m _ _ _ ?_)
    let needBV := BitVec.ofNat 64 (lenNat usePad src.len.toNat)
    have hNeedNat : needBV.toNat = lenNat usePad sbs.length := by
      dsimp [needBV]; rw [hsLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNeedLt]
    have hNeedEqBV : needBV = BitVec.ofNat 64 (lenNat usePad sbs.length) := by
      dsimp [needBV]; rw [hsLen]
    refine wp_if (wp_var_lt dst.len needBV m ?_)
    constructor
    · intro hShortBV
      have hShort : dbs.length < lenNat usePad sbs.length := by
        simpa only [hdLen, hNeedNat] using of_decide_eq_true hShortBV
      refine wp_mkTagged_const (ts := [.size, errTruncated]) Member.here.there () m ?_
      simp only [hShort, ↓reduceIte] at hQ; exact hQ
    · intro hFitBV
      have hFit : lenNat usePad sbs.length ≤ dbs.length := by
        have h1 : ¬(dst.len.toNat < needBV.toNat) := decide_eq_false_iff_not.mp hFitBV
        omega
      have hNotShort : ¬(dbs.length < lenNat usePad sbs.length) := by omega
      simp only [hNotShort, ↓reduceIte] at hQ
      have hInLeSbs : inB_nat * (sbs.length / inB_nat) ≤ sbs.length := by
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
      have hOutLeLen := hLenGe usePad sbs.length
      have hOutLeDbs : outB_nat * (sbs.length / inB_nat) ≤ dbs.length := by omega
      dsimp only [Expr.forWhile]
      conv => whnf
      intro Inv hInd
      let out := encodeBytes isAlt usePad sbs
      let I : BitVec 64 → _root_.Mem 64 → Prop := fun k m' =>
        k.toNat ≤ sbs.length / inB_nat ∧
        (sliceBytes dst (out.take (outB_nat * k.toNat) ++ dbs.drop (outB_nat * k.toNat)) ⋆
          (sliceBytes src sbs ⋆ R)) m'
      let μ : BitVec 64 → _root_.Mem 64 → Nat := fun k _ => sbs.length / inB_nat - k.toNat
      have hBase : I 0#64 m := ⟨Nat.zero_le _, by simpa [out] using hm⟩
      refine loop_inv_of_measure I μ Inv (fun k m' ⟨hkLe, hm'⟩ hRec => ?_) hBase
      apply hInd k m'
      refine wp_if (wp_var_lt k qBV m' ?_)
      constructor
      · intro hLtBV
        have hkLt : k.toNat < sbs.length / inB_nat := by
          simpa only [qBV, hqNat] using of_decide_eq_true hLtBV
        have hInLt : inB_nat * k.toNat < 2 ^ 64 := by
          have := Nat.mul_lt_mul_of_pos_left hkLt hinBPos; omega
        have hOutLt : outB_nat * k.toNat < 2 ^ 64 := by
          have := Nat.mul_le_mul_left outB_nat (Nat.le_of_lt hkLt); omega
        have hsiNat := hmulInNat k hInLt
        have hdiNat := hmulOutNat k hOutLt
        have hDivLe : sbs.length / inB_nat ≤ sbs.length := Nat.div_le_self _ _
        have hk1 : (k + 1#64).toNat = k.toNat + 1 := bv64_add_one_toNat k (by omega) hsLt
        refine wp_let (hmulInWp k m' _ _ _ ?_)
        refine wp_let (hmulOutWp k m' _ _ _ ?_)
        refine wp_seq.mpr (hBlkWp k (mulInFn k) (mulOutFn k) m' _
          hkLt hsiNat hdiNat hdLt hFit hk1 hm' ?_)
        intro m'' hm''
        dsimp only [Expr.Wp]
        exact hRec (k + 1#64) m'' ⟨by rw [hk1]; omega, by simpa only [hk1] using hm''⟩
          (by dsimp only [μ]; rw [hk1]; omega)
      · intro hGeBV
        have hkGe : sbs.length / inB_nat ≤ k.toNat := by
          have h1 : ¬(k.toNat < qBV.toNat) := decide_eq_false_iff_not.mp hGeBV
          rwa [hqNat, Nat.not_lt] at h1
        have hkEq : k.toNat = sbs.length / inB_nat := Nat.le_antisymm hkLe hkGe
        rw [hkEq] at hm'
        dsimp only [Expr.Wp, unwind, List.length_nil, Nat.sub_zero]
        have hBSNat : (mulInFn qBV).toNat = inB_nat * (sbs.length / inB_nat) := by
          rw [hmulInNat qBV (by rw [hqNat]; omega), hqNat]
        have hBDNat : (mulOutFn qBV).toNat = outB_nat * (sbs.length / inB_nat) := by
          rw [hmulOutNat qBV (by rw [hqNat]; omega), hqNat]
        refine hmulInWp qBV m' _ Qret A ?_
        refine hmulOutWp qBV m' _ Qret A ?_
        refine wp_if (wp_cmpSize .eq rBV 0#64 m' ?_)
        constructor
        · intro hr0BV
          have hr0 : sbs.length % inB_nat = 0 := by
            simpa only [rBV, hrNat, BitVec.toNat_ofNat,
              show (0 : Nat) % 2 ^ 64 = 0 by decide] using
              congrArg BitVec.toNat (of_decide_eq_true hr0BV)
          refine wp_const (t := .void) () m' ?_
          refine wp_mkTagged_var (t := .size) (ts := [.size, errTruncated])
            Member.here needBV m' ?_
          rw [hSplit0 isAlt usePad sbs hr0, ← hLen0 usePad hr0] at hm'
          rw [← hNeedEqBV] at hQ
          exact hQ m' hm'
        · intro hrNzBV
          have hrNz : sbs.length % inB_nat ≠ 0 := fun h0 =>
            decide_eq_false_iff_not.mp hrNzBV (BitVec.eq_of_toNat_eq
              (by simpa only [rBV, hrNat, BitVec.toNat_ofNat,
                show (0 : Nat) % 2 ^ 64 = 0 by decide] using h0))
          refine hTailWp rBV (mulInFn qBV) (mulOutFn qBV) m' _ hrNat hrNz hBSNat hBDNat
            hdLt hFit hm' fun mFinal hmFinal => ?_
          refine wp_mkTagged_var (t := .size) (ts := [.size, errTruncated])
            Member.here needBV mFinal ?_
          rw [← hNeedEqBV] at hQ
          exact hQ mFinal hmFinal

public theorem b64EncodeCore_wp {retTy : HareTy}
    {fEncChar : FnSpec [.u8, .u8] .u8} (flags : BitVec 8)
    (hEncSpec : ∀ d' : BitVec 8, ∀ Q' A' m',
      Q' (b64EncodeChar ((flags &&& 1#8) != 0#8) d'.toNat).toBitVec m' →
        fEncChar ⟨flags, d', ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (hm : (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m)
    {Q : Post HexEncodeRetTy} {Qret : Post retTy} {A : AbortPost}
    (hQ : if dbs.length < b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length then
        Q (ValTagged.inj Member.here.there ()) m
      else
        ∀ m', (sliceBytes dst
          (b64EncodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs ++
            dbs.drop (b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length)) ⋆
            (sliceBytes src sbs ⋆ R)) m' →
          Q (ValTagged.inj Member.here
            (BitVec.ofNat 64 (b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length))) m') :
    Expr.Wp [] Q Qret A (b64EncodeCore (V := Val) fEncChar dst src flags) m := by
  let isUrl := (flags &&& 1#8) != 0#8
  let usePad := (flags &&& 2#8) != 0#8
  unfold b64EncodeCore
  refine radixEncodeCore_wp (Qret := Qret) (A := A)
    3 4 3#64 0x4000000000000000#64 0x3fffffffffffffff#64
    b64EncodedLenCore (fun k => (.var k <<ₕ u32 1#32) +ₕ .var k) (fun k => .var k <<ₕ u32 2#32)
    b64EncodeBlkExpr b64EncodeTailExpr
    b64EncodedLenNat b64EncodeBytes flags (by decide) (by decide)
    (fun u {_} h => (b64EncodedLen_bounds u _).1 h) b64_4mul_le_len
    b64EncodedLen_ovf_iff
    (fun isA u s hr0 => by
      have hSp := b64EncodeBytes_split isA u s
      have hDiv := Nat.div_add_mod s.length 3
      rw [hr0, Nat.add_zero] at hDiv
      rw [List.drop_eq_nil_of_le (Nat.le_of_eq hDiv.symm),
        show b64EncodeBytes isA u [] = [] from rfl, List.append_nil] at hSp
      exact hSp.symm)
    b64EncodedLenCore_wp
    (fun k => (k <<< (1#32).toNat) + k) (fun k => k <<< (2#32).toNat)
    bv64_mul3_toNat bv64_mul4_toNat
    (fun k m' Q' R' A' h => wp_shlAdd k 1#32 (by decide) m' h)
    (fun k m' Q' R' A' h => wp_shlConst k 2#32 (by decide) m' h)
    (fun k siBV diBV m' Q' hkLt hsiNat hdiNat hdLt hFit _ hm' hCont => by
      have hi0 : siBV.toNat < sbs.length := by
        simpa [hsiNat] using divB_blk_lt hkLt (k := 0) (by decide)
      have hi1 : siBV.toNat + (1#64 : BitVec 64).toNat < sbs.length :=
        hsiNat ▸ divB_blk_lt hkLt (k := 1) (by decide)
      have hi2 : siBV.toNat + (2#64 : BitVec 64).toNat < sbs.length :=
        hsiNat ▸ divB_blk_lt hkLt (k := 2) (by decide)
      unfold b64EncodeBlkExpr
      refine wp_let (wp_srcIndex_var siBV hi0 hm' ?_)
      refine wp_let (wp_srcIndex_off siBV 1#64 hi1 hm' ?_)
      refine wp_let (wp_srcIndex_off siBV 2#64 hi2 hm' ?_)
      let b0 := sbs[siBV.toNat]'hi0
      let b1 := sbs[siBV.toNat + (1#64 : BitVec 64).toNat]'hi1
      let b2 := sbs[siBV.toNat + (2#64 : BitVec 64).toNat]'hi2
      refine wp_let (u8ShrAndExpr_wp b0.toBitVec 2#32 0x3f#8 (by decide) m' ?_)
      refine wp_let (u8Pack2Expr_wp b0.toBitVec 3#8 4#32 b1.toBitVec 4#32
        (by decide) (by decide) m' ?_)
      refine wp_let (u8Pack2Expr_wp b1.toBitVec 15#8 2#32 b2.toBitVec 6#32
        (by decide) (by decide) m' ?_)
      refine wp_let (u8ShrAndExpr_wp b2.toBitVec 0#32 0x3f#8 (by decide) m' ?_)
      refine wp_let (wp_call_encChar (b64EncodeChar isUrl) flags _ m' hEncSpec ?_)
      refine wp_let (wp_call_encChar (b64EncodeChar isUrl) flags _ m' hEncSpec ?_)
      refine wp_let (wp_call_encChar (b64EncodeChar isUrl) flags _ m' hEncSpec ?_)
      refine wp_let (wp_call_encChar (b64EncodeChar isUrl) flags _ m' hEncSpec ?_)
      let c0 := b64EncodeChar isUrl (b0.toNat / 4)
      let c1 := b64EncodeChar isUrl (b0.toNat % 4 * 16 + b1.toNat / 16)
      let c2 := b64EncodeChar isUrl (b1.toNat % 16 * 4 + b2.toNat / 64)
      let c3 := b64EncodeChar isUrl (b2.toNat % 64)
      rw [b64Enc_d0 b0, b64Enc_d1 b0 b1, b64Enc_d2 b1 b2, b64Enc_d3 b2]
      have hFit4 : 4 * (k.toNat + 1) ≤ dbs.length :=
        Nat.le_trans (Nat.mul_le_mul_left 4 hkLt)
          (Nat.le_trans (b64_4mul_le_len usePad sbs.length) hFit)
      have hb0 : b0 = sbs[3 * k.toNat]'(hsiNat ▸ hi0) := by dsimp [b0]; congr 1
      have hb1 : b1 = sbs[3 * k.toNat + 1]'(divB_blk_lt hkLt (by decide)) := by
        dsimp [b1]; congr 1; rw [hsiNat]
      have hb2 : b2 = sbs[3 * k.toNat + 2]'(divB_blk_lt hkLt (by decide)) := by
        dsimp [b2]; congr 1; rw [hsiNat]
      refine encode_blk_store_finish 4 [c0, c1, c2, c3] diBV rfl hdiNat
        (b64EncodeBytes_take_le isUrl usePad sbs k.toNat (Nat.le_of_lt hkLt))
        hFit4 hdLt ?_ hm' hCont
      simpa only [c0, c1, c2, c3, hb0, hb1, hb2] using
        b64EncodeBytes_chunk isUrl usePad k.toNat sbs (divB_blk_lt hkLt (by decide)))
    (fun rBV bs bd _ Q' hr hne hbs hbd hdlt hfit hm' hPost =>
      b64EncodeTail_wp flags hEncSpec rBV bs bd hr hne hbs hbd hfit hdlt hm' hPost) hm hQ

end LeanQbe.T.Frontend.Hare.Std
