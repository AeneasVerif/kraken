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

local macro "hare_mem" : tactic =>
  `(tactic| (repeat (first | exact .head _ | assumption | apply List.Mem.tail)))

/-! ## 4b. Shared Low-Level Bit-Pack, Decode, and Sequential Store Helpers -/

@[expose] public def u8ShrAndExpr {V L F retTy} (x : V .u8) (sh : BitVec 32) (mask : BitVec 8) :
    Expr V L F retTy .u8 :=
  Builders.bitAnd (Expr.var x >>ₕ u32 sh) (u8 mask)

@[expose] public def u8Pack2Expr {V L F retTy} (a : V .u8) (maskA : BitVec 8) (shA : BitVec 32)
    (b : V .u8) (shB : BitVec 32) : Expr V L F retTy .u8 :=
  Builders.bitOr (Builders.shl (Builders.bitAnd (Expr.var a) (u8 maskA)) (u32 shA))
    (Builders.shr (Expr.var b) (u32 shB))

@[expose] public def u8Pack3Expr {V L F retTy} (a : V .u8) (maskA : BitVec 8) (shA : BitVec 32)
    (b : V .u8) (shB : BitVec 32) (c : V .u8) (shC : BitVec 32) : Expr V L F retTy .u8 :=
  Builders.bitOr
    (Builders.bitOr (Builders.shl (Builders.bitAnd (Expr.var a) (u8 maskA)) (u32 shA))
      (Builders.shl (Expr.var b) (u32 shB)))
    (Builders.shr (Expr.var c) (u32 shC))

@[expose] public def decValExpr {V L F retTy} (fDec : F [.u8, .u8] .u16)
    (src : V (.slice .u8)) (base : V .size) (off : BitVec 64) (flags : V .u8) :
    Expr V L F retTy .u8 :=
  letₕ c := .sliceIndex (.var src) (.var base +ₕ size off);
  letₕ p := .call fDec (.cons (.var flags) (.cons (.var c) .nil));
  .cast (.intCast .u16 .u8) (Builders.bitAnd (.var p) (u16 0x3f#16))

@[expose] public def storeSeqExpr {V L F retTy} (dst : V (.slice .u8))
    (base : V .size) (off : Nat) :
    List (V .u8) → Expr V L F retTy .void
  | [] => .const .unit
  | [v] => .sliceStore (.var dst) (.var base +ₕ size (BitVec.ofNat 64 off)) (.var v)
  | v :: vs =>
      .seq (.sliceStore (.var dst) (.var base +ₕ size (BitVec.ofNat 64 off)) (.var v))
        (storeSeqExpr dst base (off + 1) vs)

public inductive VarsMem {V₁ V₂ : HareTy → Type} (Gv : VarCtx V₁ V₂) :
    List (V₁ .u8) → List (V₂ .u8) → Prop
  | nil : VarsMem Gv [] []
  | cons {v₁ v₂ vs₁ vs₂} : ⟨.u8, v₁, v₂⟩ ∈ Gv → VarsMem Gv vs₁ vs₂ →
      VarsMem Gv (v₁ :: vs₁) (v₂ :: vs₂)

private theorem VarsMem.mapTail {V₁ V₂ : HareTy → Type} {Gv : VarCtx V₁ V₂}
    {x : (a : HareTy) × V₁ a × V₂ a} :
    ∀ {vs₁ vs₂}, VarsMem Gv vs₁ vs₂ → VarsMem (x :: Gv) vs₁ vs₂
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hr => .cons (List.Mem.tail _ h) (VarsMem.mapTail hr)

public theorem u8ShrAndExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {x₁ : V₁ .u8} {x₂ : V₂ .u8} (hx : ⟨.u8, x₁, x₂⟩ ∈ Gv)
    (sh : BitVec 32) (mask : BitVec 8) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (u8ShrAndExpr x₁ sh mask) (u8ShrAndExpr x₂ sh mask) :=
  .binop _ (.binop _ (.var hx) (.const _)) (.const _)

public theorem u8Pack2Expr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {a₁ : V₁ .u8} {a₂ : V₂ .u8} {b₁ : V₁ .u8} {b₂ : V₂ .u8}
    (ha : ⟨.u8, a₁, a₂⟩ ∈ Gv) (hb : ⟨.u8, b₁, b₂⟩ ∈ Gv)
    (maskA : BitVec 8) (shA shB : BitVec 32) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (u8Pack2Expr a₁ maskA shA b₁ shB) (u8Pack2Expr a₂ maskA shA b₂ shB) :=
  .binop _ (.binop _ (.binop _ (.var ha) (.const _)) (.const _))
    (.binop _ (.var hb) (.const _))

public theorem u8Pack3Expr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {a₁ : V₁ .u8} {a₂ : V₂ .u8} {b₁ : V₁ .u8} {b₂ : V₂ .u8}
    {c₁ : V₁ .u8} {c₂ : V₂ .u8}
    (ha : ⟨.u8, a₁, a₂⟩ ∈ Gv) (hb : ⟨.u8, b₁, b₂⟩ ∈ Gv) (hc : ⟨.u8, c₁, c₂⟩ ∈ Gv)
    (maskA : BitVec 8) (shA shB shC : BitVec 32) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (u8Pack3Expr a₁ maskA shA b₁ shB c₁ shC) (u8Pack3Expr a₂ maskA shA b₂ shB c₂ shC) :=
  .binop _ (.binop _ (.binop _ (.binop _ (.var ha) (.const _)) (.const _))
    (.binop _ (.var hb) (.const _))) (.binop _ (.var hc) (.const _))

public theorem decValExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u8, .u8] .u16} {f₂ : F₂ [.u8, .u8] .u16}
    (hf : ⟨([.u8, .u8], .u16), f₁, f₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    {b₁ : V₁ .size} {b₂ : V₂ .size} {fl₁ : V₁ .u8} {fl₂ : V₂ .u8}
    (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) (hb : ⟨.size, b₁, b₂⟩ ∈ Gv) (hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv)
    (off : BitVec 64) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (decValExpr f₁ s₁ b₁ off fl₁) (decValExpr f₂ s₂ b₂ off fl₂) := by
  unfold decValExpr
  refine .let_ (.sliceIndex (.var hs) (.binop _ (.var hb) (.const _))) fun _ _ =>
    .let_ (.call hf (.cons (.var (by repeat (first | exact hfl | apply List.Mem.tail)))
      (.cons (.var (.head _)) .nil))) fun _ _ =>
    .cast _ (.binop _ (.var (.head _)) (.const _))

public theorem storeSeqExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)} {b₁ : V₁ .size} {b₂ : V₂ .size}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hb : ⟨.size, b₁, b₂⟩ ∈ Gv)
    (off : Nat) : ∀ {vs₁ : List (V₁ .u8)} {vs₂ : List (V₂ .u8)},
    VarsMem Gv vs₁ vs₂ →
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (storeSeqExpr d₁ b₁ off vs₁) (storeSeqExpr d₂ b₂ off vs₂)
  | [], [], .nil => .const _
  | [_], [_], .cons hv .nil =>
      .sliceStore (.var hd) (.binop _ (.var hb) (.const _)) (.var hv)
  | _ :: _v₁ :: _vs₁, _ :: _v₂ :: _vs₂, .cons hv (.cons hv2 hrest) =>
      .let_ (.sliceStore (.var hd) (.binop _ (.var hb) (.const _)) (.var hv)) fun _ _ =>
        storeSeqExpr_wf (List.Mem.tail _ hd) (List.Mem.tail _ hb) (off + 1)
          (VarsMem.mapTail (.cons hv2 hrest))

public theorem u8ShrAndExpr_wp {retTy : HareTy} {ρ : _} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} (x : Val .u8) (sh : BitVec 32) (mask : BitVec 8)
    (hsh : sh.toNat < 8) (m : _root_.Mem 64)
    (hQ : Q ((x >>> sh.toNat) &&& mask) m) :
    Expr.Wp ρ Q Qret A (u8ShrAndExpr x sh mask) m := by
  unfold u8ShrAndExpr
  dsimp only [Expr.Wp, BinOp.wp, shrWp, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr hsh]; exact hQ

public theorem u8Pack2Expr_wp {retTy : HareTy} {ρ : _} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} (a : Val .u8) (maskA : BitVec 8) (shA : BitVec 32)
    (b : Val .u8) (shB : BitVec 32) (ha : shA.toNat < 8) (hb : shB.toNat < 8)
    (m : _root_.Mem 64)
    (hQ : Q (((a &&& maskA) <<< shA.toNat) ||| (b >>> shB.toNat)) m) :
    Expr.Wp ρ Q Qret A (u8Pack2Expr a maskA shA b shB) m := by
  unfold u8Pack2Expr
  dsimp only [Expr.Wp, BinOp.wp, shlWp, shrWp, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r1 hr1 r2 hr2
  rw [hr1 ha, hr2 hb]; exact hQ

public theorem u8Pack3Expr_wp {retTy : HareTy} {ρ : _} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} (a : Val .u8) (maskA : BitVec 8) (shA : BitVec 32)
    (b : Val .u8) (shB : BitVec 32) (c : Val .u8) (shC : BitVec 32)
    (ha : shA.toNat < 8) (hb : shB.toNat < 8) (hc : shC.toNat < 8) (m : _root_.Mem 64)
    (hQ : Q ((((a &&& maskA) <<< shA.toNat) ||| (b <<< shB.toNat)) ||| (c >>> shC.toNat)) m) :
    Expr.Wp ρ Q Qret A (u8Pack3Expr a maskA shA b shB c shC) m := by
  unfold u8Pack3Expr
  dsimp only [Expr.Wp, BinOp.wp, shlWp, shrWp, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r1 hr1 r2 hr2 r3 hr3
  rw [hr1 ha, hr2 hb, hr3 hc]; exact hQ

public theorem decValExpr_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} (decChar : UInt8 → Option UInt8)
    {src : SliceVal} {sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (base off : BitVec 64) (flags : BitVec 8)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(decChar c).isSome →
        (∀ d, decChar c = some d → (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) →
          Q' p m') →
      fDec ⟨flags, c.toBitVec, ()⟩ m' Q' A')
    (hIdx : base.toNat + off.toNat < sbs.length)
    {d : UInt8} (hd : decChar (sbs[base.toNat + off.toNat]'hIdx) = some d)
    (hm : (sliceBytes src sbs ⋆ R) m)
    {Q : Post .u8} {Qret : Post retTy} {A : AbortPost} (hQ : Q d.toBitVec m) :
    Expr.Wp [] Q Qret A (decValExpr (V := Val) fDec src base off flags) m := by
  unfold decValExpr
  refine wp_let (wp_sliceIndex_off base off hIdx hm ?_)
  refine wp_let (wp_call_decChar decChar flags (sbs[base.toNat + off.toNat]'hIdx).toBitVec m
    hDecSpec ?_)
  intro p _ hSome
  dsimp only [Expr.Wp, CastOp.wp, BinOp.wp, evalIntCast, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [(hSome d hd).1]
  exact hQ

public theorem list_drop_add {α : Type _} (a b : Nat) (xs : List α) :
    (xs.drop a).drop b = xs.drop (a + b) := by
  rw [List.drop_drop, Nat.add_comm]

public theorem storeSeqExpr_wp {retTy : HareTy} {dst : SliceVal} {R : _root_.Mem 64 → Prop}
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost} :
    ∀ (vs : List (BitVec 8)) (off : Nat) (pref ys : List UInt8) (base : BitVec 64)
      (m : _root_.Mem 64),
      base.toNat + off = pref.length →
      vs.length ≤ ys.length →
      pref.length + ys.length < 2 ^ 64 →
      (sliceBytes dst (pref ++ ys) ⋆ R) m →
      (∀ m', (sliceBytes dst ((pref ++ vs.map UInt8.ofBitVec) ++ ys.drop vs.length) ⋆ R) m' →
        Q () m') →
      Expr.Wp [] Q Qret A (storeSeqExpr dst base off vs) m
  | [], _, pref, ys, _, m, _, _, _, hm, hQ => by
      have hm' : (sliceBytes dst ((pref ++ ([] : List (BitVec 8)).map UInt8.ofBitVec) ++
          ys.drop ([] : List (BitVec 8)).length) ⋆ R) m := by simpa using hm
      exact hQ m hm'
  | [v], off, pref, ys, base, m, hOff, hLen, hLt, hm, hQ => by
      unfold storeSeqExpr
      have hk : (BitVec.ofNat 64 off).toNat = off := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine wp_sliceStore_off base (BitVec.ofNat 64 off) v (by rw [hk]; exact hOff) hLen hm ?_
      intro m' hm'
      simpa [List.append_assoc] using hQ m' hm'
  | v :: v' :: vs, off, pref, ys, base, m, hOff, hLen, hLt, hm, hQ => by
      unfold storeSeqExpr
      refine wp_seq.mpr ?_
      have hk : (BitVec.ofNat 64 off).toNat = off := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h1 : 1 ≤ ys.length := by simp only [List.length_cons] at hLen; omega
      refine wp_sliceStore_off base (BitVec.ofNat 64 off) v (by rw [hk]; exact hOff) h1 hm ?_
      intro m1 hm1
      have hm1' : (sliceBytes dst ((pref ++ [UInt8.ofBitVec v]) ++ ys.drop 1) ⋆ R) m1 := by
        simpa [List.append_assoc] using hm1
      have hOff' : base.toNat + (off + 1) = (pref ++ [UInt8.ofBitVec v]).length := by
        rw [List.length_append, List.length_singleton, ← hOff, Nat.add_assoc]
      have hLen' : (v' :: vs).length ≤ (ys.drop 1).length := by
        simp only [List.length_cons, List.length_drop] at hLen ⊢; omega
      have hLt' : (pref ++ [UInt8.ofBitVec v]).length + (ys.drop 1).length < 2 ^ 64 := by
        rw [List.length_append, List.length_singleton, List.length_drop]; omega
      refine storeSeqExpr_wp (v' :: vs) (off + 1) (pref ++ [UInt8.ofBitVec v]) (ys.drop 1)
        base m1 hOff' hLen' hLt' hm1' ?_
      intro m' hm'
      have hm'' : (sliceBytes dst
          ((pref ++ (v :: v' :: vs).map UInt8.ofBitVec) ++
            ys.drop (v :: v' :: vs).length) ⋆ R) m' := by
        simpa [List.append_assoc, List.drop_drop, Nat.add_comm 1] using hm'
      exact hQ m' hm''

public theorem wp_call_encChar {retTy : HareTy} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} {fEnc : FnSpec [.u8, .u8] .u8} (encChar : Nat → UInt8)
    (flags d : BitVec 8) (m : _root_.Mem 64)
    (hEncSpec : ∀ d' : BitVec 8, ∀ Q' A' m',
      Q' (encChar d'.toNat).toBitVec m' → fEnc ⟨flags, d', ()⟩ m' Q' A')
    (hQ : Q (encChar d.toNat).toBitVec m) :
    Expr.Wp [] Q Qret A (.call fEnc (.cons (.var flags) (.cons (.var d) .nil))) m :=
  ⟨Q, (fun _ _ => False), hEncSpec d Q (fun _ _ => False) m hQ,
    ⟨fun _ _ h => h, fun _ _ hf => False.elim hf⟩⟩

public theorem wp_call_validate {retTy : HareTy} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} {fVal : FnSpec [.slice .u8, .u8] .size}
    (src : SliceVal) (flags : BitVec 8) (m : _root_.Mem 64)
    (hValSpec : fVal ⟨src, flags, ()⟩ m Q A) :
    Expr.Wp [] Q Qret A (.call fVal (.cons (.var src) (.cons (.var flags) .nil))) m :=
  ⟨Q, A, hValSpec, ⟨fun _ _ h => h, fun _ _ h => h⟩⟩

private theorem nat_two_mul_or_two_mul_add (x y b : Nat) (hb : b < 2) :
    (2 * x) ||| (2 * y + b) = 2 * (x ||| y) + b := by
  apply Nat.eq_of_testBit_eq
  intro j
  cases j with
  | zero =>
      rw [Nat.testBit_or]
      simp only [Nat.testBit, Nat.shiftRight_zero]
      have hx0 : (2 * x) % 2 = 0 := Nat.mul_mod_right 2 x
      have hyb : (2 * y + b) % 2 = b := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      have hrb : (2 * (x ||| y) + b) % 2 = b := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      cases hb with
      | refl => simp [hx0, hyb, hrb]
      | step h =>
          have hb0 : b = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ h)
          subst hb0; simp [hx0]
  | succ j' =>
      rw [Nat.testBit_or]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm _ 2,
        ← Nat.div_div_eq_div_mul]
      rw [Nat.mul_div_right _ (Nat.zero_lt_succ _),
        show (2 * y + b) / 2 = y from by
          rw [Nat.mul_add_div Nat.zero_lt_two, Nat.div_eq_of_lt hb, Nat.add_zero],
        show (2 * (x ||| y) + b) / 2 = (x ||| y) from by
          rw [Nat.mul_add_div Nat.zero_lt_two, Nat.div_eq_of_lt hb, Nat.add_zero]]
      have h := (Nat.testBit_or x y j').symm
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow] at h
      exact h

public theorem nat_mul_two_pow_or_eq_add : ∀ (u k r : Nat), r < 2 ^ k →
    (u * 2 ^ k) ||| r = u * 2 ^ k + r
  | _, 0, r, hr => by
      have hr0 : r = 0 := Nat.lt_one_iff.mp hr
      subst hr0; simp
  | u, k + 1, r, hr => by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hr2 : r / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (h2 ▸ hr)
      have ihr := nat_mul_two_pow_or_eq_add u k (r / 2) hr2
      have hrEq : r = 2 * (r / 2) + r % 2 := (Nat.div_add_mod r 2).symm
      have hPow : u * 2 ^ (k + 1) = 2 * (u * 2 ^ k) := by rw [h2, Nat.mul_left_comm]
      rw [show (u * 2 ^ (k + 1) ||| r) = ((2 * (u * 2 ^ k)) ||| (2 * (r / 2) + r % 2)) by
          rw [hPow, ← hrEq]]
      rw [nat_two_mul_or_two_mul_add _ _ _ (Nat.mod_lt r Nat.zero_lt_two), ihr]
      rw [Nat.mul_add, ← hPow, Nat.add_assoc, ← hrEq]

public theorem bv8_shrAnd_toNat (x : UInt8) (sh mask : Nat) (hm : mask < 256) :
    ((x.toBitVec >>> sh) &&& BitVec.ofNat 8 mask).toNat = (x.toNat / 2 ^ sh) &&& mask := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, UInt8.toNat_toBitVec,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hm]

public theorem bv8_pack2_toNat (a b : UInt8) (mask shL shR : Nat)
    (hm : mask < 256) (hB : (a.toNat &&& mask) * 2 ^ shL < 256)
    (hD : b.toNat / 2 ^ shR < 2 ^ shL) :
    (((a.toBitVec &&& BitVec.ofNat 8 mask) <<< shL) ||| (b.toBitVec >>> shR)).toNat =
      (a.toNat &&& mask) * 2 ^ shL + b.toNat / 2 ^ shR := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, UInt8.toNat_toBitVec, UInt8.toNat_toBitVec]
  change ((((a.toNat &&& mask) <<< shL) % 2 ^ 8) ||| (b.toNat >>> shR)) = _
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hB]
  exact nat_mul_two_pow_or_eq_add (a.toNat &&& mask) shL (b.toNat / 2 ^ shR) hD

public theorem bv8_pack3_toNat (a b c : UInt8) (mask shA shB shC : Nat)
    (hm : mask < 256) (hshA : shA ≤ 8) (hshBA : shB ≤ shA)
    (hAB : (a.toNat &&& mask) * 2 ^ shA < 256)
    (hBC : b.toNat * 2 ^ shB < 2 ^ shA) (hCD : c.toNat / 2 ^ shC < 2 ^ shB) :
    ((((a.toBitVec &&& BitVec.ofNat 8 mask) <<< shA) ||| (b.toBitVec <<< shB)) |||
        (c.toBitVec >>> shC)).toNat =
      (a.toNat &&& mask) * 2 ^ shA + b.toNat * 2 ^ shB + c.toNat / 2 ^ shC := by
  have hp256 : 2 ^ shA ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hshA
  have hbLt : b.toNat * 2 ^ shB < 2 ^ 8 := Nat.lt_of_lt_of_le hBC hp256
  have h1 : (((a.toBitVec &&& BitVec.ofNat 8 mask) <<< shA) ||| (b.toBitVec <<< shB)).toNat =
      (a.toNat &&& mask) * 2 ^ shA + b.toNat * 2 ^ shB := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_and,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, UInt8.toNat_toBitVec, UInt8.toNat_toBitVec]
    change (((a.toNat &&& mask) <<< shA) % 2 ^ 8 ||| (b.toNat <<< shB) % 2 ^ 8) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hAB, Nat.mod_eq_of_lt hbLt]
    exact nat_mul_two_pow_or_eq_add (a.toNat &&& mask) shA (b.toNat * 2 ^ shB) hBC
  rw [BitVec.toNat_or, h1, BitVec.toNat_ushiftRight, UInt8.toNat_toBitVec,
    Nat.shiftRight_eq_div_pow]
  have h2 : (a.toNat &&& mask) * 2 ^ shA + b.toNat * 2 ^ shB =
      ((a.toNat &&& mask) * 2 ^ (shA - shB) + b.toNat) * 2 ^ shB := by
    have hpow : 2 ^ shA = 2 ^ (shA - shB) * 2 ^ shB := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hshBA]
    rw [hpow, Nat.add_mul, Nat.mul_assoc]
  rw [show ((a.toNat &&& mask) * 2 ^ shA + b.toNat * 2 ^ shB ||| c.toNat / 2 ^ shC) =
      (((a.toNat &&& mask) * 2 ^ (shA - shB) + b.toNat) * 2 ^ shB ||| c.toNat / 2 ^ shC) by
      rw [h2]]
  rw [nat_mul_two_pow_or_eq_add _ shB _ hCD, ← h2, Nat.add_assoc]

private theorem b64EncodeBytes_chunk (isUrl usePad : Bool) :
    ∀ (k : Nat) (s : List UInt8) (hk : 3 * k + 2 < s.length),
    (b64EncodeBytes isUrl usePad s).take (4 * (k + 1)) =
      (b64EncodeBytes isUrl usePad s).take (4 * k) ++
        [b64EncodeChar isUrl ((s[3 * k]'(by omega)).toNat / 4),
         b64EncodeChar isUrl ((s[3 * k]'(by omega)).toNat % 4 * 16 +
           (s[3 * k + 1]'(by omega)).toNat / 16),
         b64EncodeChar isUrl ((s[3 * k + 1]'(by omega)).toNat % 16 * 4 +
           (s[3 * k + 2]'(by omega)).toNat / 64),
         b64EncodeChar isUrl ((s[3 * k + 2]'(by omega)).toNat % 64)]
  | 0, b0 :: b1 :: b2 :: _, _ => by
      simp [b64EncodeBytes, Nat.mul_zero]
  | k + 1, b0 :: b1 :: b2 :: rest, hk => by
      have hk' : 3 * k + 2 < rest.length := by simp at hk; omega
      have ih := b64EncodeBytes_chunk isUrl usePad k rest hk'
      simp only [b64EncodeBytes, show 4 * (k + 1 + 1) = (4 * (k + 1)).succ.succ.succ.succ from rfl,
        show 4 * (k + 1) = (4 * k).succ.succ.succ.succ from rfl,
        List.take_succ_cons, show 3 * (k + 1) = 3 * k + 3 from rfl,
        List.getElem_cons_succ, List.cons_append]
      exact congrArg (fun tl => _ :: _ :: _ :: _ :: tl) ih

private theorem b64EncodeBytes_split (isUrl usePad : Bool) :
    ∀ (s : List UInt8),
    b64EncodeBytes isUrl usePad s =
      (b64EncodeBytes isUrl usePad s).take (4 * (s.length / 3)) ++
        b64EncodeBytes isUrl usePad (s.drop (3 * (s.length / 3)))
  | [] => by simp [b64EncodeBytes]
  | [b0] => by simp [b64EncodeBytes]
  | [b0, b1] => by simp [b64EncodeBytes]
  | b0 :: b1 :: b2 :: rest => by
      have ih := b64EncodeBytes_split isUrl usePad rest
      have hDiv : (b0 :: b1 :: b2 :: rest).length / 3 = rest.length / 3 + 1 := by
        simp; omega
      rw [hDiv, show 4 * (rest.length / 3 + 1) =
          (4 * (rest.length / 3)).succ.succ.succ.succ from rfl,
        show 3 * (rest.length / 3 + 1) = (3 * (rest.length / 3)).succ.succ.succ from rfl]
      simp only [b64EncodeBytes, List.drop_succ_cons, List.take_succ_cons, List.cons_append]
      exact congrArg (fun tl => _ :: _ :: _ :: _ :: tl) ih

public theorem b32EncodeBytes_chunk (isHex usePad : Bool) :
    ∀ (k : Nat) (s : List UInt8) (hk : 5 * k + 4 < s.length),
    (b32EncodeBytes isHex usePad s).take (8 * (k + 1)) =
      (b32EncodeBytes isHex usePad s).take (8 * k) ++
        [b32EncodeChar isHex ((s[5 * k]'(by omega)).toNat / 8),
         b32EncodeChar isHex ((s[5 * k]'(by omega)).toNat % 8 * 4 +
           (s[5 * k + 1]'(by omega)).toNat / 64),
         b32EncodeChar isHex ((s[5 * k + 1]'(by omega)).toNat % 64 / 2),
         b32EncodeChar isHex ((s[5 * k + 1]'(by omega)).toNat % 2 * 16 +
           (s[5 * k + 2]'(by omega)).toNat / 16),
         b32EncodeChar isHex ((s[5 * k + 2]'(by omega)).toNat % 16 * 2 +
           (s[5 * k + 3]'(by omega)).toNat / 128),
         b32EncodeChar isHex ((s[5 * k + 3]'(by omega)).toNat % 128 / 4),
         b32EncodeChar isHex ((s[5 * k + 3]'(by omega)).toNat % 4 * 8 +
           (s[5 * k + 4]'(by omega)).toNat / 32),
         b32EncodeChar isHex ((s[5 * k + 4]'(by omega)).toNat % 32)]
  | 0, b0 :: b1 :: b2 :: b3 :: b4 :: _, _ => by
      simp [b32EncodeBytes, Nat.mul_zero]
  | k + 1, b0 :: b1 :: b2 :: b3 :: b4 :: rest, hk => by
      have hk' : 5 * k + 4 < rest.length := by simp at hk; omega
      have ih := b32EncodeBytes_chunk isHex usePad k rest hk'
      simp only [b32EncodeBytes,
        show 8 * (k + 1 + 1) = (8 * (k + 1)).succ.succ.succ.succ.succ.succ.succ.succ from rfl,
        show 8 * (k + 1) = (8 * k).succ.succ.succ.succ.succ.succ.succ.succ from rfl,
        List.take_succ_cons, show 5 * (k + 1) = 5 * k + 5 from rfl,
        List.getElem_cons_succ, List.cons_append]
      exact congrArg (fun tl => _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: tl) ih

public theorem b32EncodeBytes_split (isHex usePad : Bool) :
    ∀ (s : List UInt8),
    b32EncodeBytes isHex usePad s =
      (b32EncodeBytes isHex usePad s).take (8 * (s.length / 5)) ++
        b32EncodeBytes isHex usePad (s.drop (5 * (s.length / 5)))
  | [] => by simp [b32EncodeBytes]
  | [b0] => by simp [b32EncodeBytes]
  | [b0, b1] => by simp [b32EncodeBytes]
  | [b0, b1, b2] => by simp [b32EncodeBytes]
  | [b0, b1, b2, b3] => by simp [b32EncodeBytes]
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest => by
      have ih := b32EncodeBytes_split isHex usePad rest
      have hDiv : (b0 :: b1 :: b2 :: b3 :: b4 :: rest).length / 5 = rest.length / 5 + 1 := by
        simp; omega
      rw [hDiv,
        show 8 * (rest.length / 5 + 1) =
          (8 * (rest.length / 5)).succ.succ.succ.succ.succ.succ.succ.succ from rfl,
        show 5 * (rest.length / 5 + 1) =
          (5 * (rest.length / 5)).succ.succ.succ.succ.succ from rfl]
      simp only [b32EncodeBytes, List.drop_succ_cons, List.take_succ_cons, List.cons_append]
      exact congrArg (fun tl => _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: tl) ih

private theorem b64_4mul_le_len (usePad : Bool) (n : Nat) :
    4 * (n / 3) ≤ b64EncodedLenNat usePad n := by
  unfold b64EncodedLenNat
  split
  · exact Nat.le_of_eq (Nat.mul_comm _ _)
  · exact Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.le_add_right _ _)
  · exact Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.le_add_right _ _)

private theorem b32_8mul_le_len (usePad : Bool) (n : Nat) :
    8 * (n / 5) ≤ b32EncodedLenNat usePad n := by
  unfold b32EncodedLenNat
  split
  · exact Nat.le_of_eq (Nat.mul_comm _ _)
  all_goals exact Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.le_add_right _ _)

private theorem b64EncodedLen_bounds (usePad : Bool) (n : Nat) :
    (n % 3 = 0 → b64EncodedLenNat usePad n = 4 * (n / 3)) ∧
    (n % 3 ≠ 0 → usePad = true → b64EncodedLenNat usePad n = 4 * (n / 3) + 4) ∧
    (n % 3 ≠ 0 → usePad = false →
      4 * (n / 3) < b64EncodedLenNat usePad n ∧ b64EncodedLenNat usePad n < 4 * (n / 3) + 4) := by
  refine ⟨fun h => by unfold b64EncodedLenNat; simp [h, Nat.mul_comm],
    fun h hu => by subst hu; unfold b64EncodedLenNat; split <;> simp_all [Nat.mul_comm],
    fun h hu => by subst hu; unfold b64EncodedLenNat; split <;> simp_all <;> omega⟩

private theorem b32EncodedLen_bounds (usePad : Bool) (n : Nat) :
    (n % 5 = 0 → b32EncodedLenNat usePad n = 8 * (n / 5)) ∧
    (n % 5 ≠ 0 → usePad = true → b32EncodedLenNat usePad n = 8 * (n / 5) + 8) ∧
    (n % 5 ≠ 0 → usePad = false →
      8 * (n / 5) < b32EncodedLenNat usePad n ∧ b32EncodedLenNat usePad n < 8 * (n / 5) + 8) := by
  refine ⟨fun h => by unfold b32EncodedLenNat; simp [h, Nat.mul_comm],
    fun h hu => by subst hu; unfold b32EncodedLenNat; split <;> simp_all [Nat.mul_comm],
    fun h hu => by subst hu; unfold b32EncodedLenNat; split <;> simp_all <;> omega⟩

private theorem b64EncodeBytes_take_le (isUrl usePad : Bool) (s : List UInt8)
    (k : Nat) (hk : k ≤ s.length / 3) :
    ((b64EncodeBytes isUrl usePad s).take (4 * k)).length = 4 * k := by
  have hLen := b64EncodeBytes_length isUrl usePad s
  have hB : 4 * k ≤ b64EncodedLenNat usePad s.length :=
    Nat.le_trans (Nat.mul_le_mul_left 4 hk) (b64_4mul_le_len usePad s.length)
  exact List.length_take_of_le (hLen ▸ hB)

public theorem b32EncodeBytes_take_le (isHex usePad : Bool) (s : List UInt8)
    (k : Nat) (hk : k ≤ s.length / 5) :
    ((b32EncodeBytes isHex usePad s).take (8 * k)).length = 8 * k := by
  have hLen := b32EncodeBytes_length isHex usePad s
  have hB : 8 * k ≤ b32EncodedLenNat usePad s.length :=
    Nat.le_trans (Nat.mul_le_mul_left 8 hk) (b32_8mul_le_len usePad s.length)
  exact List.length_take_of_le (hLen ▸ hB)

private theorem b64EncodedLen_ovf_iff (usePad : Bool) (n : Nat) :
    (¬(n / 3 < 0x4000000000000000) ∨
      (usePad = true ∧ n / 3 = 0x3fffffffffffffff ∧ n % 3 ≠ 0)) ↔
    2 ^ 64 ≤ b64EncodedLenNat usePad n := by
  cases usePad
  · have hb := b64EncodedLen_bounds false n
    by_cases hm0 : n % 3 = 0
    · rw [hb.1 hm0]; simp [hm0]; omega
    · obtain ⟨hLo, hHi⟩ := hb.2.2 hm0 rfl
      simp [hm0]; omega
  · have hb := b64EncodedLen_bounds true n
    by_cases hm0 : n % 3 = 0
    · rw [hb.1 hm0]; simp [hm0]; omega
    · rw [hb.2.1 hm0 rfl]
      simp [hm0]; omega

public theorem b32EncodedLen_ovf_iff (usePad : Bool) (n : Nat) :
    (¬(n / 5 < 0x2000000000000000) ∨
      (usePad = true ∧ n / 5 = 0x1fffffffffffffff ∧ n % 5 ≠ 0)) ↔
    2 ^ 64 ≤ b32EncodedLenNat usePad n := by
  cases usePad
  · have hb := b32EncodedLen_bounds false n
    by_cases hm0 : n % 5 = 0
    · rw [hb.1 hm0]; simp [hm0]; omega
    · obtain ⟨hLo, hHi⟩ := hb.2.2 hm0 rfl
      simp [hm0]; omega
  · have hb := b32EncodedLen_bounds true n
    by_cases hm0 : n % 5 = 0
    · rw [hb.1 hm0]; simp [hm0]; omega
    · rw [hb.2.1 hm0 rfl]
      simp [hm0]; omega

public theorem list_replicate_append_single {α : Type _} (n : Nat) (a : α) :
    List.replicate n a ++ [a] = List.replicate (n + 1) a := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private theorem b64EncodeBytes_slice_eq (isUrl usePad : Bool) (s dbs : List UInt8)
    (k : Nat) (hk : 4 * k ≤ dbs.length) (hks : k ≤ s.length / 3)
    (_hd : b64EncodedLenNat usePad s.length ≤ dbs.length) :
    ((b64EncodeBytes isUrl usePad s).take (4 * k) ++ dbs.drop (4 * k)).length = dbs.length := by
  have h1 := b64EncodeBytes_take_le isUrl usePad s k hks
  simp [h1]; omega

private theorem b32EncodeBytes_slice_eq (isHex usePad : Bool) (s dbs : List UInt8)
    (k : Nat) (hk : 8 * k ≤ dbs.length) (hks : k ≤ s.length / 5)
    (_hd : b32EncodedLenNat usePad s.length ≤ dbs.length) :
    ((b32EncodeBytes isHex usePad s).take (8 * k) ++ dbs.drop (8 * k)).length = dbs.length := by
  have h1 := b32EncodeBytes_take_le isHex usePad s k hks
  simp [h1]; omega

/-! ### Encode Cores (`5` GPR arguments: `dst`, `src`, `flags`) -/

@[expose] public def b64EncodeCore {V L F retTy} (fEncChar : F [.u8, .u8] .u8)
    (dst src : V (.slice .u8)) (flags : V .u8) : Expr V L F retTy HexEncodeRetTy :=
  letₕ sLen := (Expr.var src).sliceLen;
  letₕ dLen := (Expr.var dst).sliceLen;
  letₕ q := Builders.div (.var sLen) (size 3#64);
  letₕ r := Builders.rem (.var sLen) (size 3#64);
  letₕ usePad := Builders.cmp .ne (Builders.bitAnd (.var flags) (u8 2#8)) (u8 0#8);
  letₕ qHi := .unop .boolNot (Builders.cmp .lt (.var q) (size 0x4000000000000000#64));
  letₕ qEdge := hAnd (.var usePad)
    (hAnd (Builders.cmp .eq (.var q) (size 0x3fffffffffffffff#64))
      (Builders.cmp .ne (.var r) (size 0#64)));
  letₕ ovf := hOr (.var qHi) (.var qEdge);
  ifₕ .var ovf thenₕ Expr.mkTagged Member.here.there (.const ())
  elseₕ
  letₕ need := b64EncodedLenCore usePad sLen;
  ifₕ Builders.cmp .lt (.var dLen) (.var need) thenₕ Expr.mkTagged Member.here.there (.const ())
  elseₕ
  ((size 0#64).forWhile
    (fun k => Builders.cmp .lt (.var k) (.var q))
    (fun cont _ k =>
      letₕ si := (.var k <<ₕ u32 1#32) +ₕ .var k;
      letₕ di := .var k <<ₕ u32 2#32;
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
      (storeSeqExpr dst di 0 [c0, c1, c2, c3]).seq
        (Expr.jump cont (.var k +ₕ size 1#64)))
    (fun _ =>
      letₕ baseSrc := (.var q <<ₕ u32 1#32) +ₕ .var q;
      letₕ baseDst := .var q <<ₕ u32 2#32;
      (ifₕ Builders.cmp .eq (.var r) (size 0#64) thenₕ (.const ())
      elseₕ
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
        elseₕ .const ()))).seq
      (Expr.mkTagged .here (.var need))))

@[expose] public def b32EncodeCore {V L F retTy} (fEncChar : F [.u8, .u8] .u8)
    (dst src : V (.slice .u8)) (flags : V .u8) : Expr V L F retTy HexEncodeRetTy :=
  letₕ sLen := (Expr.var src).sliceLen;
  letₕ dLen := (Expr.var dst).sliceLen;
  letₕ q := Builders.div (.var sLen) (size 5#64);
  letₕ r := Builders.rem (.var sLen) (size 5#64);
  letₕ usePad := Builders.cmp .ne (Builders.bitAnd (.var flags) (u8 2#8)) (u8 0#8);
  letₕ qHi := .unop .boolNot (Builders.cmp .lt (.var q) (size 0x2000000000000000#64));
  letₕ qEdge := hAnd (.var usePad)
    (hAnd (Builders.cmp .eq (.var q) (size 0x1fffffffffffffff#64))
      (Builders.cmp .ne (.var r) (size 0#64)));
  letₕ ovf := hOr (.var qHi) (.var qEdge);
  ifₕ .var ovf thenₕ Expr.mkTagged Member.here.there (.const ())
  elseₕ
  letₕ need := b32EncodedLenCore usePad sLen;
  ifₕ Builders.cmp .lt (.var dLen) (.var need) thenₕ Expr.mkTagged Member.here.there (.const ())
  elseₕ
  ((size 0#64).forWhile
    (fun k => Builders.cmp .lt (.var k) (.var q))
    (fun cont _ k =>
      letₕ si := (.var k <<ₕ u32 2#32) +ₕ .var k;
      letₕ di := .var k <<ₕ u32 3#32;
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
      (storeSeqExpr dst di 0 [c0, c1, c2, c3, c4, c5, c6, c7]).seq
        (Expr.jump cont (.var k +ₕ size 1#64)))
    (fun _ =>
      letₕ baseSrc := (.var q <<ₕ u32 2#32) +ₕ .var q;
      letₕ baseDst := .var q <<ₕ u32 3#32;
      (ifₕ Builders.cmp .eq (.var r) (size 0#64) thenₕ (.const ())
      elseₕ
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
        elseₕ .const ()))))).seq
      (Expr.mkTagged Member.here (.var need))))

public theorem sep_swap2 {key value : Type} [BEq key] [EquivBEq key] [Hashable key]
    [LawfulHashable key] [LawfulBEq key]
    (P Q R : Std.ExtHashMap key value → Prop) : (P ⋆ (Q ⋆ R)) = (Q ⋆ (P ⋆ R)) := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm P Q, Std.ExtHashMap.sep_assoc]

public theorem wp_divSize {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x k : Val .size) (hk : k ≠ 0#64) (m : _root_.Mem 64)
    (hQ : Q (x / k) m) :
    Expr.Wp ρ Q Qret A (Builders.div (.var x) (size k)) m := by
  dsimp only [Expr.Wp, BinOp.wp, divWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨hk, hQ⟩

public theorem wp_remSize {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x k : Val .size) (hk : k ≠ 0#64) (m : _root_.Mem 64)
    (hQ : Q (x % k) m) :
    Expr.Wp ρ Q Qret A (Builders.rem (.var x) (size k)) m := by
  dsimp only [Expr.Wp, BinOp.wp, remWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨hk, hQ⟩

public theorem wp_boolNot {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (e : Expr Val Label FnSpec retTy .bool) (m : _root_.Mem 64)
    (hE : Expr.Wp ρ (fun b m' => Q (!b) m') Qret A e m) :
    Expr.Wp ρ Q Qret A (.unop .boolNot e) m := by
  dsimp only [Expr.Wp, UnOp.wp, UnOp.eval]
  exact hE

public theorem wp_sliceStore_const {retTy : HareTy} {dst : SliceVal} {pref ys : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .void} {Qret : Post retTy}
    {A : AbortPost} (base k : BitVec 64) (v : BitVec 8)
    (hBaseK : base.toNat + k.toNat = pref.length) (h1ys : 1 ≤ ys.length)
    (hm : (sliceBytes dst (pref ++ ys) ⋆ R) m)
    (hQ : ∀ m', (sliceBytes dst (pref ++ [⟨v⟩] ++ ys.drop 1) ⋆ R) m' → Q () m') :
    Expr.Wp [] Q Qret A ((Expr.var dst).sliceStore (.var base +ₕ size k) (u8 v)) m := by
  have h := wp_sliceStore_off (retTy := retTy) (Qret := Qret) (A := A) base k v hBaseK h1ys hm hQ
  dsimp only [Expr.Wp] at h ⊢
  exact h

public theorem wp_mkTagged_const {retTy errT : HareTy} {ts : List HareTy} {ρ : _}
    {Q : Post (.tagged ts)} {Qret : Post retTy} {A : AbortPost}
    (mem : Member errT ts) (v : Val errT) (m : _root_.Mem 64)
    (hQ : Q (ValTagged.inj mem v) m) :
    Expr.Wp ρ Q Qret A (Expr.mkTagged mem (.const v)) m := by
  dsimp only [Expr.mkTagged, Expr.Wp, CastOp.wp]
  exact hQ

public theorem wp_mkTagged_var {retTy t : HareTy} {ts : List HareTy} {ρ : _}
    {Q : Post (.tagged ts)} {Qret : Post retTy} {A : AbortPost}
    (mem : Member t ts) (v : Val t) (m : _root_.Mem 64) (hQ : Q (ValTagged.inj mem v) m) :
    Expr.Wp ρ Q Qret A (Expr.mkTagged mem (.var v)) m := by
  dsimp only [Expr.mkTagged, Expr.Wp, CastOp.wp]
  exact hQ

public theorem wp_encOvf_edge {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (usePad : Bool) (q r cq cr : Val .size) (m : _root_.Mem 64)
    (hQ : Q (usePad && ((q == cq) && (r != cr))) m) :
    Expr.Wp ρ Q Qret A
      (hAnd (.var usePad) (hAnd (Builders.cmp .eq (.var q) (size cq))
        (Builders.cmp .ne (.var r) (size cr)))) m := by
  dsimp only [hAnd, Expr.Wp, BinOp.wp, HareCmp.evalBits]
  cases usePad
  · exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => hQ⟩
  · refine ⟨fun _ => ⟨fun hq => ?_, fun hq => ?_⟩, fun h => absurd h (by decide)⟩
    · simpa [hq] using hQ
    · simpa [hq] using hQ

public theorem wp_shlAdd {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (k : Val .size) (sh : BitVec 32) (hsh : sh.toNat < 64)
    (m : _root_.Mem 64) (hQ : Q ((k <<< sh.toNat) + k) m) :
    Expr.Wp ρ Q Qret A ((Expr.var k <<ₕ u32 sh) +ₕ Expr.var k) m := by
  dsimp only [Expr.Wp, BinOp.wp, shlWp, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr hsh]
  exact hQ

public theorem wp_shlAdd_cont (k : Val .size) (sh : BitVec 32) (hsh : sh.toNat < 64)
    {rest : Val .size → Prop} (hQ : rest ((k <<< sh.toNat) + k)) :
    (BinOp.shl IntTy.size IntTy.u32).wp k sh
      (fun r => (BinOp.add IntTy.size).wp r k rest) := by
  dsimp only [BinOp.wp, shlWp, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr hsh]
  exact hQ

public theorem wp_shlConst_cont (k : Val .size) (sh : BitVec 32) (hsh : sh.toNat < 64)
    {rest : Val .size → Prop} (hQ : rest (k <<< sh.toNat)) :
    (BinOp.shl IntTy.size IntTy.u32).wp k sh rest := by
  dsimp only [BinOp.wp, shlWp, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr hsh]
  exact hQ

public theorem wp_hOr_vars {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (a b : Bool) (m : _root_.Mem 64) (hQ : Q (a || b) m) :
    Expr.Wp ρ Q Qret A (hOr (.var a) (.var b)) m := by
  dsimp only [hOr, Expr.Wp]
  cases a <;> cases b <;> simpa using hQ

public theorem bv64_mul3_toNat (k : BitVec 64) (hk : 3 * k.toNat < 2 ^ 64) :
    ((k <<< (1#32).toNat) + k).toNat = 3 * k.toNat := by
  have h1 : (k <<< (1#32).toNat).toNat = 2 * k.toNat := by
    rw [BitVec.toNat_shiftLeft, show (1#32 : BitVec 32).toNat = 1 by decide]
    change (k.toNat <<< 1) % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

public theorem bv64_mul4_toNat (k : BitVec 64) (hk : 4 * k.toNat < 2 ^ 64) :
    (k <<< (2#32).toNat).toNat = 4 * k.toNat := by
  rw [BitVec.toNat_shiftLeft, show (2#32 : BitVec 32).toNat = 2 by decide]
  change (k.toNat <<< 2) % 2 ^ 64 = _
  rw [Nat.shiftLeft_eq, show 2 ^ 2 = 4 by decide, Nat.mod_eq_of_lt (by omega)]
  omega

public theorem bv64_mul5_toNat (k : BitVec 64) (hk : 5 * k.toNat < 2 ^ 64) :
    ((k <<< (2#32).toNat) + k).toNat = 5 * k.toNat := by
  have h1 : (k <<< (2#32).toNat).toNat = 4 * k.toNat := bv64_mul4_toNat k (by omega)
  rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

public theorem bv64_mul8_toNat (k : BitVec 64) (hk : 8 * k.toNat < 2 ^ 64) :
    (k <<< (3#32).toNat).toNat = 8 * k.toNat := by
  rw [BitVec.toNat_shiftLeft, show (3#32 : BitVec 32).toNat = 3 by decide]
  change (k.toNat <<< 3) % 2 ^ 64 = _
  rw [Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  omega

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
      (.let_ (b64EncodedLenCore_wf (by hare_mem) (by hare_mem)) fun _ _ =>
      .if_ (.binop _ (.var (by hare_mem)) (.var (.head _))) (.cast _ (.const _))
        (.loop (.const _)
          (fun _ _ _ _ _ _ =>
            .if_ (.binop _ (.var (.head _)) (.var (by hare_mem)))
              (.let_ (.binop _ (.binop _ (.var (.head _)) (.const _))
                (.var (.head _))) fun _ _ =>
              .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
              .let_ (.sliceIndex (.var (by hare_mem)) (.var (by hare_mem))) fun _ _ =>
              .let_ (.sliceIndex (.var (by hare_mem))
                (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
              .let_ (.sliceIndex (.var (by hare_mem))
                (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
              .let_ (u8ShrAndExpr_wf (by hare_mem) 2#32 0x3f#8) fun _ _ =>
              .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 3#8 4#32 4#32) fun _ _ =>
              .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 15#8 2#32 6#32) fun _ _ =>
              .let_ (u8ShrAndExpr_wf (by hare_mem) 0#32 0x3f#8) fun _ _ =>
              .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                fun _ _ =>
              .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                fun _ _ =>
              .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                fun _ _ =>
              .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                fun _ _ =>
              .let_ (storeSeqExpr_wf (by hare_mem) (by hare_mem) 0
                (.cons (by hare_mem) (.cons (by hare_mem) (.cons (by hare_mem)
                  (.cons (by hare_mem) .nil))))) fun _ _ =>
              .jump (by hare_mem) (.binop _ (.var (by hare_mem)) (.const _)))
              (.jump (by hare_mem)
                (.let_ (.binop _ (.binop _ (.var (by hare_mem)) (.const _))
                  (.var (by hare_mem))) fun _ _ =>
                .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
                .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
                  (.let_ (.sliceIndex (.var (by hare_mem)) (.var (by hare_mem))) fun _ _ =>
                  .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _))
                    (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
                    (.const _)) fun _ _ =>
                  .let_ (.const _) fun _ _ =>
                  .let_ (u8ShrAndExpr_wf (by hare_mem) 2#32 0x3f#8) fun _ _ =>
                  .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 3#8 4#32 4#32) fun _ _ =>
                  .let_ (u8Pack2Expr_wf (by hare_mem) (by hare_mem) 15#8 2#32 0#32) fun _ _ =>
                  .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                    fun _ _ =>
                  .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
                    fun _ _ =>
                  .let_ (.call hf (.cons (.var (by hare_mem)) (.cons (.var (by hare_mem)) .nil)))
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
                    (.const _))) fun _ _ =>
                .cast _ (.var (by hare_mem)))))))

private theorem b64Enc_d0 (b0 : UInt8) :
    ((b0.toBitVec >>> (2#32).toNat) &&& 0x3f#8).toNat = b0.toNat / 4 := by
  rw [show (2#32 : BitVec 32).toNat = 2 by rfl,
    show (0x3f#8 : BitVec 8) = BitVec.ofNat 8 63 by rfl, bv8_shrAnd_toNat b0 2 63 (by decide)]
  have hb := b0.toNat_lt
  rw [show 2 ^ 2 = 4 by rfl, show 63 = 2 ^ 6 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

private theorem b64Enc_d1 (b0 b1 : UInt8) :
    ((((b0.toBitVec &&& 3#8) <<< (4#32).toNat) ||| (b1.toBitVec >>> (4#32).toNat))).toNat =
      b0.toNat % 4 * 16 + b1.toNat / 16 := by
  have hb1 := b1.toNat_lt
  rw [show (4#32 : BitVec 32).toNat = 4 by rfl,
    show (3#8 : BitVec 8) = BitVec.ofNat 8 3 by rfl,
    bv8_pack2_toNat b0 b1 3 4 4 (by decide)
      (by rw [show 3 = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (by rw [show 2 ^ 4 = 16 by rfl]; omega)]
  rw [show 3 = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 4 = 16 by rfl, show 2 ^ 2 = 4 by rfl]

private theorem b64Enc_d2 (b1 b2 : UInt8) :
    ((((b1.toBitVec &&& 15#8) <<< (2#32).toNat) ||| (b2.toBitVec >>> (6#32).toNat))).toNat =
      b1.toNat % 16 * 4 + b2.toNat / 64 := by
  have hb2 := b2.toNat_lt
  rw [show (2#32 : BitVec 32).toNat = 2 by rfl,
    show (6#32 : BitVec 32).toNat = 6 by rfl,
    show (15#8 : BitVec 8) = BitVec.ofNat 8 15 by rfl,
    bv8_pack2_toNat b1 b2 15 2 6 (by decide)
      (by rw [show 15 = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (by rw [show 2 ^ 6 = 64 by rfl, show 2 ^ 2 = 4 by rfl]; omega)]
  rw [show 15 = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ 2 = 4 by rfl, show 2 ^ 6 = 64 by rfl, show 2 ^ 4 = 16 by rfl]

private theorem b64Enc_d3 (b2 : UInt8) :
    ((b2.toBitVec >>> (0#32).toNat) &&& 0x3f#8).toNat = b2.toNat % 64 := by
  rw [show (0#32 : BitVec 32).toNat = 0 by rfl,
    show (0x3f#8 : BitVec 8) = BitVec.ofNat 8 63 by rfl, bv8_shrAnd_toNat b2 0 63 (by decide)]
  rw [Nat.pow_zero, Nat.div_one, show 63 = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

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
    have hYs1b : 1 ≤ (dbs.drop (4 * (sbs.length / 3) + 3)).length := by
      rw [List.length_drop]; unfold b64EncodedLenNat at hFit
      rcases hr12 with h1 | h2
      · simp [hP, h1] at hFit; omega
      · simp [hP, h2] at hFit; omega
    have hNeedEq : b64EncodedLenNat usePad sbs.length = 4 * (sbs.length / 3) + 4 := by
      unfold b64EncodedLenNat
      rcases hr12 with h1 | h2
      · simp [hP, h1]; omega
      · simp [hP, h2]; omega
    refine wp_seq.mpr (wp_if (wp_cmpSize .eq rBV 1#64 mCur ?_))
    rcases hr12 with hr1 | hr2
    · have hrEq : rBV = 1#64 := BitVec.eq_of_toNat_eq (hrNat.trans hr1)
      have hEq1t : HareCmp.evalBits false HareCmp.eq rBV 1#64 = true := by rw [hrEq]; decide
      constructor
      · intro _
        have hYs1a : 1 ≤ (dbs.drop (4 * (sbs.length / 3) + 2)).length := by
          rw [List.length_drop]; unfold b64EncodedLenNat at hFit; simp [hP, hr1] at hFit; omega
        have hLenA : baseDstBV.toNat + (2#64 : BitVec 64).toNat =
            (out.take (4 * (sbs.length / 3)) ++ prefTail).length := by
          rw [List.length_append, hTakeLen, hPrefLen, hr1, hBD]; simp [Nat.mul_comm]
        have hm1' : (sliceBytes dst ((out.take (4 * (sbs.length / 3)) ++ prefTail) ++
            dbs.drop (4 * (sbs.length / 3) + 2)) ⋆ (sliceBytes src sbs ⋆ R)) mCur := by
          simpa [hPrefLen, hr1] using hmCur
        refine wp_sliceStore_const baseDstBV 2#64 61#8 hLenA hYs1a hm1' ?_
        intro m2 hm2
        have hLenB : baseDstBV.toNat + (3#64 : BitVec 64).toNat =
            (out.take (4 * (sbs.length / 3)) ++ prefTail ++ [61]).length := by
          simp [hTakeLen, hBD, hPrefLen, hr1]
        have hm2' : (sliceBytes dst ((out.take (4 * (sbs.length / 3)) ++ prefTail ++ [61]) ++
            dbs.drop (4 * (sbs.length / 3) + 3)) ⋆ (sliceBytes src sbs ⋆ R)) m2 := by
          rw [show (dbs.drop (4 * (sbs.length / 3) + 3)) =
            (dbs.drop (4 * (sbs.length / 3) + 2)).drop 1 by rw [list_drop_add]]
          exact hm2
        refine wp_sliceStore_const baseDstBV 3#64 61#8 hLenB hYs1b hm2' ?_
        intro m3 hm3
        have hTail : b64EncodeBytes isUrl usePad (sbs.drop (3 * (sbs.length / 3))) =
            prefTail ++ [61, 61] := by
          simpa [usePad, hP, hr1] using hTailEq
        have hOut : out.take (4 * (sbs.length / 3)) ++ prefTail ++ [61, 61] = out := by
          rw [List.append_assoc, ← hTail]; exact hSplit.symm
        have hm3' : (sliceBytes dst (out ++ dbs.drop (b64EncodedLenNat usePad sbs.length)) ⋆
            (sliceBytes src sbs ⋆ R)) m3 := by
          have hCat : out.take (4 * (sbs.length / 3)) ++ prefTail ++ [61] ++ [⟨61#8⟩] =
              out.take (4 * (sbs.length / 3)) ++ prefTail ++ [61, 61] := by
            simp only [List.append_assoc]; rfl
          rw [list_drop_add, show 4 * (sbs.length / 3) + 3 + 1 =
              b64EncodedLenNat usePad sbs.length from hNeedEq.symm] at hm3
          change (sliceBytes dst
              ((out.take (4 * (sbs.length / 3)) ++ prefTail ++ [61] ++ [⟨61#8⟩]) ++
              dbs.drop (b64EncodedLenNat usePad sbs.length)) ⋆ (sliceBytes src sbs ⋆ R)) m3 at hm3
          rwa [hCat, hOut] at hm3
        exact hPost m3 hm3'
      · intro h1f; exact absurd h1f (by rw [hEq1t]; decide)
    · have hNe1 : rBV ≠ 1#64 := fun h => by
        have := congrArg BitVec.toNat h; rw [hrNat, hr2] at this; exact absurd this (by decide)
      have hEq1f : HareCmp.evalBits false HareCmp.eq rBV 1#64 = false := beq_false_of_ne hNe1
      constructor
      · intro h1t; exact absurd h1t (by rw [hEq1f]; decide)
      · intro _
        refine wp_const (t := .void) () mCur ?_
        have hLenB : baseDstBV.toNat + (3#64 : BitVec 64).toNat =
            (out.take (4 * (sbs.length / 3)) ++ prefTail).length := by
          rw [List.length_append, hTakeLen, hPrefLen, hr2, hBD]; simp [Nat.mul_comm]
        have hm2' : (sliceBytes dst ((out.take (4 * (sbs.length / 3)) ++ prefTail) ++
            dbs.drop (4 * (sbs.length / 3) + 3)) ⋆ (sliceBytes src sbs ⋆ R)) mCur := by
          simpa [hPrefLen, hr2] using hmCur
        refine wp_sliceStore_const baseDstBV 3#64 61#8 hLenB hYs1b hm2' ?_
        intro m3 hm3
        have hTail : b64EncodeBytes isUrl usePad (sbs.drop (3 * (sbs.length / 3))) =
            prefTail ++ [61] := by
          simpa [usePad, hP, hr2] using hTailEq
        have hOut : out.take (4 * (sbs.length / 3)) ++ prefTail ++ [61] = out := by
          rw [List.append_assoc, ← hTail]; exact hSplit.symm
        have hm3' : (sliceBytes dst (out ++ dbs.drop (b64EncodedLenNat usePad sbs.length)) ⋆
            (sliceBytes src sbs ⋆ R)) m3 := by
          have hCat : out.take (4 * (sbs.length / 3)) ++ prefTail ++ [⟨61#8⟩] =
              out.take (4 * (sbs.length / 3)) ++ prefTail ++ [61] := by rfl
          rw [list_drop_add, show 4 * (sbs.length / 3) + 3 + 1 =
              b64EncodedLenNat usePad sbs.length from hNeedEq.symm] at hm3
          change (sliceBytes dst ((out.take (4 * (sbs.length / 3)) ++ prefTail ++ [⟨61#8⟩]) ++
              dbs.drop (b64EncodedLenNat usePad sbs.length)) ⋆ (sliceBytes src sbs ⋆ R)) m3 at hm3
          rwa [hCat, hOut] at hm3
        exact hPost m3 hm3'
  · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
    refine wp_if_false hPf (wp_const (t := .void) () mCur ?_)
    have hTail : b64EncodeBytes isUrl usePad (sbs.drop (3 * (sbs.length / 3))) = prefTail := by
      simpa [usePad, hPf] using hTailEq
    have hOut : out.take (4 * (sbs.length / 3)) ++ prefTail = out := by
      rw [← hTail]; exact hSplit.symm
    have hNeedEq : b64EncodedLenNat usePad sbs.length = 4 * (sbs.length / 3) + prefTail.length := by
      unfold b64EncodedLenNat
      rcases hr12 with h1 | h2
      · simp [hPf, h1, hPrefLen]; omega
      · simp [hPf, h2, hPrefLen]; omega
    rw [← hNeedEq, hOut] at hmCur
    exact hPost mCur hmCur

private theorem b64_tail_rem_ys2 (usePad : Bool) (n dbsLen : Nat)
    (hr : n % 3 = 1 ∨ n % 3 = 2)
    (hFit : b64EncodedLenNat usePad n ≤ dbsLen) :
    2 ≤ dbsLen - 4 * (n / 3) ∧
      (n % 3 = 2 → 1 ≤ dbsLen - (4 * (n / 3) + 2)) := by
  have hb := b64EncodedLen_bounds usePad n
  have hNe0 : n % 3 ≠ 0 := by rcases hr with h | h <;> rw [h] <;> decide
  cases hU : usePad
  · obtain ⟨hLo, _⟩ := hb.2.2 hNe0 hU
    unfold b64EncodedLenNat at hFit
    rcases hr with h1 | h2
    · rw [h1] at hFit; simp only [hU, Bool.false_eq_true, ↓reduceIte] at hFit; omega
    · rw [h2] at hFit; simp only [hU, Bool.false_eq_true, ↓reduceIte] at hFit; omega
  · have hEq := hb.2.1 hNe0 hU
    omega

private theorem b64_tail_rem_lt (usePad : Bool) (n dbsLen : Nat) (hdLt : dbsLen < 2 ^ 64)
    (hFit : b64EncodedLenNat usePad n ≤ dbsLen) :
    4 * (n / 3) + (dbsLen - 4 * (n / 3)) < 2 ^ 64 := by
  have h4 := b64_4mul_le_len usePad n
  omega

private theorem b64_loop_step_arith (k n dbsLen : Nat) (usePad : Bool)
    (hkLt : k < n / 3) (hFit : b64EncodedLenNat usePad n ≤ dbsLen) {M : Nat} (hdLt : dbsLen < M) :
    3 * k < M ∧ 4 * k < M ∧ 3 * k < n ∧ 3 * k + 1 < n ∧ 3 * k + 2 < n ∧
    4 ≤ dbsLen - 4 * k ∧ 4 * k + (dbsLen - 4 * k) < M ∧ k + 1 < M ∧
    k + 1 ≤ n / 3 := by
  have h4q := b64_4mul_le_len usePad n
  have h3 := Nat.div_add_mod n 3
  omega

private theorem b64_loop_hm_step {dst src : SliceVal} {dbs sbs out : List UInt8}
    {R : _root_.Mem 64 → Prop} {m'' : _root_.Mem 64} {kBV : BitVec 64}
    {isUrl usePad : Bool} (hout : out = b64EncodeBytes isUrl usePad sbs)
    (hk1 : (kBV + 1#64).toNat = kBV.toNat + 1) (hk3 : 3 * kBV.toNat + 2 < sbs.length)
    (h0 : 3 * kBV.toNat < sbs.length) (h1 : 3 * kBV.toNat + 1 < sbs.length)
    (c0 c1 c2 c3 : UInt8)
    (hc0 : c0 = b64EncodeChar isUrl ((sbs[3 * kBV.toNat]'h0).toNat / 4))
    (hc1 : c1 = b64EncodeChar isUrl
      ((sbs[3 * kBV.toNat]'h0).toNat % 4 * 16 + (sbs[3 * kBV.toNat + 1]'h1).toNat / 16))
    (hc2 : c2 = b64EncodeChar isUrl
      ((sbs[3 * kBV.toNat + 1]'h1).toNat % 16 * 4 + (sbs[3 * kBV.toNat + 2]'hk3).toNat / 64))
    (hc3 : c3 = b64EncodeChar isUrl ((sbs[3 * kBV.toNat + 2]'hk3).toNat % 64))
    (hm'' : (sliceBytes dst ((out.take (4 * kBV.toNat) ++
        [c0.toBitVec, c1.toBitVec, c2.toBitVec, c3.toBitVec].map UInt8.ofBitVec) ++
        (dbs.drop (4 * kBV.toNat)).drop 4) ⋆ (sliceBytes src sbs ⋆ R)) m'') :
    (sliceBytes dst (out.take (4 * (kBV + 1#64).toNat) ++
        dbs.drop (4 * (kBV + 1#64).toNat)) ⋆ (sliceBytes src sbs ⋆ R)) m'' := by
  have hDrop4 : (dbs.drop (4 * kBV.toNat)).drop 4 = dbs.drop (4 * (kBV + 1#64).toNat) := by
    rw [list_drop_add, hk1, Nat.mul_add, Nat.mul_one]
  have hChunk := b64EncodeBytes_chunk isUrl usePad kBV.toNat sbs hk3
  have hPrefEq : out.take (4 * kBV.toNat) ++
      [c0.toBitVec, c1.toBitVec, c2.toBitVec, c3.toBitVec].map UInt8.ofBitVec =
      out.take (4 * (kBV + 1#64).toNat) := by
    rw [hk1]; simpa [hout, hc0, hc1, hc2, hc3] using hChunk.symm
  rwa [hDrop4, hPrefEq] at hm''

private theorem b64_loop_exit_arith {dbsLen n : Nat} (usePad : Bool) (hLt : dbsLen < 2 ^ 64)
    (hFit : b64EncodedLenNat usePad n ≤ dbsLen) :
    3 * (n / 3) < 2 ^ 64 ∧ 4 * (n / 3) < 2 ^ 64 ∧
    (n % 3 = 0 → b64EncodedLenNat usePad n = 4 * (n / 3)) := by
  have h3 := Nat.div_add_mod n 3
  have h4 := b64_4mul_le_len usePad n
  exact ⟨by omega, by omega, fun hr0 => (b64EncodedLen_bounds usePad n).1 hr0⟩

private theorem b64EncodeTail_rem1_wp {retTy : HareTy}
    {fEncChar : FnSpec [.u8, .u8] .u8} (flags : BitVec 8)
    (hEncSpec : ∀ d' : BitVec 8, ∀ Q' A' m',
      Q' (b64EncodeChar ((flags &&& 1#8) != 0#8) d'.toNat).toBitVec m' →
        fEncChar ⟨flags, d', ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m' : _root_.Mem 64}
    (rBV baseSrcBV baseDstBV : BitVec 64)
    (hrNat : rBV.toNat = sbs.length % 3) (hr1 : sbs.length % 3 = 1)
    (hi0 : 3 * (sbs.length / 3) < sbs.length)
    (hBD : baseDstBV.toNat = 4 * (sbs.length / 3))
    (hFit : b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length ≤ dbs.length)
    (hDLt : dbs.length < 2 ^ 64)
    (hm' : (sliceBytes dst ((b64EncodeBytes ((flags &&& 1#8) != 0#8)
        ((flags &&& 2#8) != 0#8) sbs).take (4 * (sbs.length / 3)) ++
          dbs.drop (4 * (sbs.length / 3))) ⋆ (sliceBytes src sbs ⋆ R)) m')
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (hPost : ∀ mFinal,
      (sliceBytes dst (b64EncodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs ++
          dbs.drop (b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length)) ⋆
        (sliceBytes src sbs ⋆ R)) mFinal → Q () mFinal) :
    let b0 := sbs[3 * (sbs.length / 3)]'hi0
    Expr.Wp [] Q Qret A
      (letₕ b1 := ifₕ Builders.cmp .eq (.var rBV) (size 2#64)
        thenₕ (Expr.var src).sliceIndex (.var baseSrcBV +ₕ size 1#64) elseₕ u8 0#8;
      letₕ zero := u8 0#8;
      letₕ d0 := u8ShrAndExpr b0.toBitVec 2#32 0x3f#8;
      letₕ d1 := u8Pack2Expr b0.toBitVec 3#8 4#32 b1 4#32;
      letₕ d2 := u8Pack2Expr b1 15#8 2#32 zero 0#32;
      letₕ c0 := .call fEncChar (.cons (.var flags) (.cons (.var d0) .nil));
      letₕ c1 := .call fEncChar (.cons (.var flags) (.cons (.var d1) .nil));
      letₕ c2 := .call fEncChar (.cons (.var flags) (.cons (.var d2) .nil));
      (storeSeqExpr dst baseDstBV 0 [c0, c1]).seq
      ((ifₕ Builders.cmp .eq (.var rBV) (size 2#64)
        thenₕ .sliceStore (.var dst) (.var baseDstBV +ₕ size 2#64) (.var c2) elseₕ .const ()).seq
      (ifₕ .var ((flags &&& 2#8) != 0#8) thenₕ
        (ifₕ Builders.cmp .eq (.var rBV) (size 1#64)
          thenₕ .sliceStore (.var dst) (.var baseDstBV +ₕ size 2#64) (u8 61#8) elseₕ .const ()).seq
        (.sliceStore (.var dst) (.var baseDstBV +ₕ size 3#64) (u8 61#8))
      elseₕ .const ()))) m' := by
  let isUrl := (flags &&& 1#8) != 0#8
  let usePad := (flags &&& 2#8) != 0#8
  change b64EncodedLenNat usePad sbs.length ≤ dbs.length at hFit
  let out := b64EncodeBytes isUrl usePad sbs
  let b0 := sbs[3 * (sbs.length / 3)]'hi0
  have hNe2 : rBV ≠ 2#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hrNat, hr1] at this; exact absurd this (by decide)
  have hEq2f : HareCmp.evalBits false HareCmp.eq rBV 2#64 = false := beq_false_of_ne hNe2
  have hPrefLen : (out.take (4 * (sbs.length / 3))).length = 4 * (sbs.length / 3) :=
    b64EncodeBytes_take_le isUrl usePad sbs (sbs.length / 3) (Nat.le_refl _)
  refine wp_let (wp_if (wp_cmpSize .eq rBV 2#64 m' ?_))
  constructor
  · intro h2t; exact absurd h2t (by rw [hEq2f]; decide)
  · intro _
    refine wp_const (t := .u8) 0#8 m' ?_
    refine wp_let (wp_const (t := .u8) 0#8 m' ?_)
    refine wp_let (u8ShrAndExpr_wp b0.toBitVec 2#32 0x3f#8 (by decide) m' ?_)
    refine wp_let (u8Pack2Expr_wp b0.toBitVec 3#8 4#32 0#8 4#32 (by decide) (by decide) m' ?_)
    refine wp_let (u8Pack2Expr_wp 0#8 15#8 2#32 0#8 0#32 (by decide) (by decide) m' ?_)
    have hd1Nat : ((((b0.toBitVec &&& 3#8) <<< (4#32).toNat) |||
        (0#8 >>> (4#32).toNat))).toNat = b0.toNat % 4 * 16 := by
      simpa using b64Enc_d1 b0 0
    refine wp_let (wp_call_encChar (b64EncodeChar isUrl) flags _ m' hEncSpec ?_)
    refine wp_let (wp_call_encChar (b64EncodeChar isUrl) flags _ m' hEncSpec ?_)
    refine wp_let (wp_call_encChar (b64EncodeChar isUrl) flags _ m' hEncSpec ?_)
    let c0 := b64EncodeChar isUrl (b0.toNat / 4)
    let c1 := b64EncodeChar isUrl (b0.toNat % 4 * 16)
    rw [b64Enc_d0 b0, hd1Nat]
    have hYs2 : 2 ≤ (dbs.drop (4 * (sbs.length / 3))).length := by
      rw [List.length_drop]
      exact (b64_tail_rem_ys2 usePad sbs.length dbs.length (Or.inl hr1) hFit).1
    have hTotLt : (out.take (4 * (sbs.length / 3))).length +
        (dbs.drop (4 * (sbs.length / 3))).length < 2 ^ 64 := by
      rw [hPrefLen, List.length_drop]; exact b64_tail_rem_lt usePad sbs.length dbs.length hDLt hFit
    refine wp_seq.mpr (storeSeqExpr_wp [c0.toBitVec, c1.toBitVec] 0
      (out.take (4 * (sbs.length / 3))) (dbs.drop (4 * (sbs.length / 3))) baseDstBV m'
      (by rw [hBD, hPrefLen, Nat.add_zero]) hYs2 hTotLt hm' ?_)
    intro m1 hm1
    refine wp_seq.mpr (wp_if (wp_cmpSize .eq rBV 2#64 m1 ?_))
    constructor
    · intro h2t; exact absurd h2t (by rw [hEq2f]; decide)
    · intro _
      refine wp_const (t := .void) () m1 ?_
      have hDrop1 : sbs.drop (3 * (sbs.length / 3)) = [b0] := by
        have hEnd : sbs.length ≤ 3 * (sbs.length / 3) + 1 := by
          have := Nat.div_add_mod sbs.length 3; omega
        rw [list_drop_eq_cons (3 * (sbs.length / 3)) sbs hi0, List.drop_eq_nil_of_le hEnd]
      have hm1' : (sliceBytes dst ((out.take (4 * (sbs.length / 3)) ++ [c0, c1]) ++
          dbs.drop (4 * (sbs.length / 3) + 2)) ⋆ (sliceBytes src sbs ⋆ R)) m1 := by
        rw [← list_drop_add]; exact hm1
      have hTailEq : b64EncodeBytes isUrl usePad (sbs.drop (3 * (sbs.length / 3))) =
          if usePad then (if sbs.length % 3 = 1 then [c0, c1] ++ [61, 61] else [c0, c1] ++ [61])
          else [c0, c1] := by
        rw [hDrop1]
        by_cases hP : usePad = true <;> simp [b64EncodeBytes, hP, hr1, c0, c1]
      exact b64TailPad_wp flags rBV baseDstBV hrNat (Or.inl hr1) hBD hFit
        (by simp [hr1]) hm1' hTailEq hPost

private theorem b64EncodeTail_rem2_wp {retTy : HareTy}
    {fEncChar : FnSpec [.u8, .u8] .u8} (flags : BitVec 8)
    (hEncSpec : ∀ d' : BitVec 8, ∀ Q' A' m',
      Q' (b64EncodeChar ((flags &&& 1#8) != 0#8) d'.toNat).toBitVec m' →
        fEncChar ⟨flags, d', ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m' : _root_.Mem 64}
    (rBV baseSrcBV baseDstBV : BitVec 64)
    (hrNat : rBV.toNat = sbs.length % 3) (hr2 : sbs.length % 3 = 2)
    (hBS : baseSrcBV.toNat = 3 * (sbs.length / 3))
    (hBD : baseDstBV.toNat = 4 * (sbs.length / 3))
    (hi0 : 3 * (sbs.length / 3) < sbs.length)
    (hFit : b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length ≤ dbs.length)
    (hDLt : dbs.length < 2 ^ 64)
    (hm' : (sliceBytes dst ((b64EncodeBytes ((flags &&& 1#8) != 0#8)
        ((flags &&& 2#8) != 0#8) sbs).take (4 * (sbs.length / 3)) ++
          dbs.drop (4 * (sbs.length / 3))) ⋆ (sliceBytes src sbs ⋆ R)) m')
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (hPost : ∀ mFinal,
      (sliceBytes dst (b64EncodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs ++
          dbs.drop (b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length)) ⋆
        (sliceBytes src sbs ⋆ R)) mFinal → Q () mFinal) :
    let b0 := sbs[3 * (sbs.length / 3)]'hi0
    Expr.Wp [] Q Qret A
      (letₕ b1 := ifₕ Builders.cmp .eq (.var rBV) (size 2#64)
        thenₕ (Expr.var src).sliceIndex (.var baseSrcBV +ₕ size 1#64) elseₕ u8 0#8;
      letₕ zero := u8 0#8;
      letₕ d0 := u8ShrAndExpr b0.toBitVec 2#32 0x3f#8;
      letₕ d1 := u8Pack2Expr b0.toBitVec 3#8 4#32 b1 4#32;
      letₕ d2 := u8Pack2Expr b1 15#8 2#32 zero 0#32;
      letₕ c0 := .call fEncChar (.cons (.var flags) (.cons (.var d0) .nil));
      letₕ c1 := .call fEncChar (.cons (.var flags) (.cons (.var d1) .nil));
      letₕ c2 := .call fEncChar (.cons (.var flags) (.cons (.var d2) .nil));
      (storeSeqExpr dst baseDstBV 0 [c0, c1]).seq
      ((ifₕ Builders.cmp .eq (.var rBV) (size 2#64)
        thenₕ .sliceStore (.var dst) (.var baseDstBV +ₕ size 2#64) (.var c2) elseₕ .const ()).seq
      (ifₕ .var ((flags &&& 2#8) != 0#8) thenₕ
        (ifₕ Builders.cmp .eq (.var rBV) (size 1#64)
          thenₕ .sliceStore (.var dst) (.var baseDstBV +ₕ size 2#64) (u8 61#8) elseₕ .const ()).seq
        (.sliceStore (.var dst) (.var baseDstBV +ₕ size 3#64) (u8 61#8))
      elseₕ .const ()))) m' := by
  let isUrl := (flags &&& 1#8) != 0#8
  let usePad := (flags &&& 2#8) != 0#8
  change b64EncodedLenNat usePad sbs.length ≤ dbs.length at hFit
  let out := b64EncodeBytes isUrl usePad sbs
  let b0 := sbs[3 * (sbs.length / 3)]'hi0
  have hDiv3 := Nat.div_add_mod sbs.length 3
  have hm'Src : (sliceBytes src sbs ⋆
      (sliceBytes dst (out.take (4 * (sbs.length / 3)) ++ dbs.drop (4 * (sbs.length / 3))) ⋆
        R)) m' := by rw [sep_swap2]; exact hm'
  have hEq2 : rBV = 2#64 := BitVec.eq_of_toNat_eq (hrNat.trans hr2)
  have hEq2t : HareCmp.evalBits false HareCmp.eq rBV 2#64 = true := by rw [hEq2]; decide
  have hi1 : baseSrcBV.toNat + (1#64 : BitVec 64).toNat < sbs.length := by
    have hDiv := Nat.div_add_mod sbs.length 3
    rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  have hPrefLen : (out.take (4 * (sbs.length / 3))).length = 4 * (sbs.length / 3) :=
    b64EncodeBytes_take_le isUrl usePad sbs (sbs.length / 3) (Nat.le_refl _)
  refine wp_let (wp_if (wp_cmpSize .eq rBV 2#64 m' ?_))
  constructor
  · intro _
    refine wp_sliceIndex_off baseSrcBV 1#64 hi1 hm'Src ?_
    let b1 := sbs[baseSrcBV.toNat + (1#64 : BitVec 64).toNat]'hi1
    refine wp_let (wp_const (t := .u8) 0#8 m' ?_)
    refine wp_let (u8ShrAndExpr_wp b0.toBitVec 2#32 0x3f#8 (by decide) m' ?_)
    refine wp_let (u8Pack2Expr_wp b0.toBitVec 3#8 4#32 b1.toBitVec 4#32 (by decide) (by decide)
      m' ?_)
    refine wp_let (u8Pack2Expr_wp b1.toBitVec 15#8 2#32 0#8 0#32 (by decide) (by decide) m' ?_)
    have hd2Nat : ((((b1.toBitVec &&& 15#8) <<< (2#32).toNat) |||
        (0#8 >>> (0#32).toNat))).toNat = b1.toNat % 16 * 4 := by
      simpa using b64Enc_d2 b1 0
    refine wp_let (wp_call_encChar (b64EncodeChar isUrl) flags _ m' hEncSpec ?_)
    refine wp_let (wp_call_encChar (b64EncodeChar isUrl) flags _ m' hEncSpec ?_)
    refine wp_let (wp_call_encChar (b64EncodeChar isUrl) flags _ m' hEncSpec ?_)
    let c0 := b64EncodeChar isUrl (b0.toNat / 4)
    let c1 := b64EncodeChar isUrl (b0.toNat % 4 * 16 + b1.toNat / 16)
    let c2 := b64EncodeChar isUrl (b1.toNat % 16 * 4)
    rw [b64Enc_d0 b0, b64Enc_d1 b0 b1, hd2Nat]
    have hYs2 : 2 ≤ (dbs.drop (4 * (sbs.length / 3))).length := by
      rw [List.length_drop]
      exact (b64_tail_rem_ys2 usePad sbs.length dbs.length (Or.inr hr2) hFit).1
    have hTotLt : (out.take (4 * (sbs.length / 3))).length +
        (dbs.drop (4 * (sbs.length / 3))).length < 2 ^ 64 := by
      rw [hPrefLen, List.length_drop]; exact b64_tail_rem_lt usePad sbs.length dbs.length hDLt hFit
    refine wp_seq.mpr (storeSeqExpr_wp [c0.toBitVec, c1.toBitVec] 0
      (out.take (4 * (sbs.length / 3))) (dbs.drop (4 * (sbs.length / 3))) baseDstBV m'
      (by rw [hBD, hPrefLen, Nat.add_zero]) hYs2 hTotLt hm' ?_)
    intro m1 hm1
    refine wp_seq.mpr (wp_if (wp_cmpSize .eq rBV 2#64 m1 ?_))
    constructor
    · intro _
      have hYs1c : 1 ≤ (dbs.drop (4 * (sbs.length / 3) + 2)).length := by
        rw [List.length_drop]
        exact (b64_tail_rem_ys2 usePad sbs.length dbs.length (Or.inr hr2) hFit).2 hr2
      have hLenC : baseDstBV.toNat + (2#64 : BitVec 64).toNat =
          (out.take (4 * (sbs.length / 3)) ++ [c0, c1]).length := by
        simp [hPrefLen, hBD, show (2#64 : BitVec 64).toNat = 2 by rfl]
      have hm1' : (sliceBytes dst ((out.take (4 * (sbs.length / 3)) ++ [c0, c1]) ++
          dbs.drop (4 * (sbs.length / 3) + 2)) ⋆ (sliceBytes src sbs ⋆ R)) m1 := by
        rw [← list_drop_add]; exact hm1
      refine wp_sliceStore_off baseDstBV 2#64 c2.toBitVec hLenC hYs1c hm1' ?_
      intro m2 hm2
      have hDrop2 : sbs.drop (3 * (sbs.length / 3)) = [b0, b1] := by
        have hEnd : sbs.length ≤ 3 * (sbs.length / 3) + 1 + 1 := by omega
        have hi1' : 3 * (sbs.length / 3) + 1 < sbs.length := by rw [← hBS]; exact hi1
        rw [list_drop_eq_cons (3 * (sbs.length / 3)) sbs hi0,
          list_drop_eq_cons (3 * (sbs.length / 3) + 1) sbs hi1',
          List.drop_eq_nil_of_le hEnd]
        congr 2; congr 1; rw [hBS, show (1#64 : BitVec 64).toNat = 1 from rfl]
      have hm2' : (sliceBytes dst ((out.take (4 * (sbs.length / 3)) ++ [c0, c1, c2]) ++
          dbs.drop (4 * (sbs.length / 3) + 3)) ⋆ (sliceBytes src sbs ⋆ R)) m2 := by
        rw [show (out.take (4 * (sbs.length / 3)) ++ [c0, c1, c2]) =
            (out.take (4 * (sbs.length / 3)) ++ [c0, c1]) ++ [⟨c2.toBitVec⟩] by
            rw [List.append_assoc]; rfl,
          show dbs.drop (4 * (sbs.length / 3) + 3) =
            (dbs.drop (4 * (sbs.length / 3) + 2)).drop 1 by rw [list_drop_add]]
        exact hm2
      have hTailEq : b64EncodeBytes isUrl usePad (sbs.drop (3 * (sbs.length / 3))) =
          if usePad then (if sbs.length % 3 = 1 then [c0, c1, c2] ++ [61, 61]
            else [c0, c1, c2] ++ [61])
          else [c0, c1, c2] := by
        rw [hDrop2]
        by_cases hP : usePad = true <;> simp [b64EncodeBytes, hP, hr2, c0, c1, c2]
      exact b64TailPad_wp flags rBV baseDstBV hrNat (Or.inr hr2) hBD hFit
        (by simp [hr2]) hm2' hTailEq hPost
    · intro h2f; exact absurd h2f (by rw [hEq2t]; decide)
  · intro h2f; exact absurd h2f (by rw [hEq2t]; decide)

private theorem b64EncodeTail_wp {retTy : HareTy}
    {fEncChar : FnSpec [.u8, .u8] .u8} (flags : BitVec 8)
    (hEncSpec : ∀ d' : BitVec 8, ∀ Q' A' m',
      Q' (b64EncodeChar ((flags &&& 1#8) != 0#8) d'.toNat).toBitVec m' →
        fEncChar ⟨flags, d', ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m' : _root_.Mem 64}
    (rBV baseSrcBV baseDstBV : BitVec 64)
    (hrNat : rBV.toNat = sbs.length % 3)
    (hrNz : sbs.length % 3 ≠ 0)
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
      (letₕ b0 := (Expr.var src).sliceIndex (.var baseSrcBV);
      letₕ b1 := ifₕ Builders.cmp .eq (.var rBV) (size 2#64)
        thenₕ (Expr.var src).sliceIndex (.var baseSrcBV +ₕ size 1#64) elseₕ u8 0#8;
      letₕ zero := u8 0#8;
      letₕ d0 := u8ShrAndExpr b0 2#32 0x3f#8;
      letₕ d1 := u8Pack2Expr b0 3#8 4#32 b1 4#32;
      letₕ d2 := u8Pack2Expr b1 15#8 2#32 zero 0#32;
      letₕ c0 := .call fEncChar (.cons (.var flags) (.cons (.var d0) .nil));
      letₕ c1 := .call fEncChar (.cons (.var flags) (.cons (.var d1) .nil));
      letₕ c2 := .call fEncChar (.cons (.var flags) (.cons (.var d2) .nil));
      (storeSeqExpr dst baseDstBV 0 [c0, c1]).seq
      ((ifₕ Builders.cmp .eq (.var rBV) (size 2#64)
        thenₕ .sliceStore (.var dst) (.var baseDstBV +ₕ size 2#64) (.var c2) elseₕ .const ()).seq
      (ifₕ .var ((flags &&& 2#8) != 0#8) thenₕ
        (ifₕ Builders.cmp .eq (.var rBV) (size 1#64)
          thenₕ .sliceStore (.var dst) (.var baseDstBV +ₕ size 2#64) (u8 61#8) elseₕ .const ()).seq
        (.sliceStore (.var dst) (.var baseDstBV +ₕ size 3#64) (u8 61#8))
      elseₕ .const ()))) m' := by
  have hDiv3 := Nat.div_add_mod sbs.length 3
  have hm'Src : (sliceBytes src sbs ⋆
      (sliceBytes dst ((b64EncodeBytes ((flags &&& 1#8) != 0#8)
          ((flags &&& 2#8) != 0#8) sbs).take (4 * (sbs.length / 3)) ++
            dbs.drop (4 * (sbs.length / 3))) ⋆ R)) m' := by
    rw [sep_swap2]; exact hm'
  have hi0 : baseSrcBV.toNat < sbs.length := by omega
  have hi0' : 3 * (sbs.length / 3) < sbs.length := hBS ▸ hi0
  refine wp_let (wp_sliceIndex_var baseSrcBV hi0 hm'Src ?_)
  have hbEq : sbs[baseSrcBV.toNat]'hi0 = sbs[3 * (sbs.length / 3)]'hi0' := by congr 1
  rw [hbEq]
  rcases (show sbs.length % 3 = 1 ∨ sbs.length % 3 = 2 by omega) with hr1 | hr2
  · exact b64EncodeTail_rem1_wp flags hEncSpec rBV baseSrcBV baseDstBV hrNat hr1 hi0' hBD hFit
      hDLt hm' hPost
  · exact b64EncodeTail_rem2_wp flags hEncSpec rBV baseSrcBV baseDstBV hrNat hr2 hBS hBD hi0' hFit
      hDLt hm' hPost

private theorem b64EncodeCore_loop_wp {retTy : HareTy}
    {fEncChar : FnSpec [.u8, .u8] .u8} (flags : BitVec 8)
    (hEncSpec : ∀ d' : BitVec 8, ∀ Q' A' m',
      Q' (b64EncodeChar ((flags &&& 1#8) != 0#8) d'.toNat).toBitVec m' →
        fEncChar ⟨flags, d', ()⟩ m' Q' A')
    {dst src : SliceVal} {dbs sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (qBV rBV needBV : BitVec 64)
    (_hsLen : src.len.toNat = sbs.length)
    (hqNat : qBV.toNat = sbs.length / 3) (hrNat : rBV.toNat = sbs.length % 3)
    (hdLt : dbs.length < 2 ^ 64)
    (hFit : b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length ≤ dbs.length)
    (hNeedEqBV : needBV = BitVec.ofNat 64 (b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length))
    (hm : (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m)
    {Q : Post HexEncodeRetTy} {Qret : Post retTy} {A : AbortPost}
    (hQ : ∀ m',
      (sliceBytes dst (b64EncodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs ++
          dbs.drop (b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length)) ⋆
        (sliceBytes src sbs ⋆ R)) m' →
      Q (ValTagged.inj Member.here
        (BitVec.ofNat 64 (b64EncodedLenNat ((flags &&& 2#8) != 0#8) sbs.length))) m') :
    let usePadBV := ((flags &&& 2#8) != 0#8)
    Expr.Wp [] Q Qret A
      ((size 0#64).forWhile
        (fun k => Builders.cmp .lt (.var k) (.var qBV))
        (fun cont _ k =>
          letₕ si := (.var k <<ₕ u32 1#32) +ₕ .var k;
          letₕ di := .var k <<ₕ u32 2#32;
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
          (storeSeqExpr dst di 0 [c0, c1, c2, c3]).seq
            (Expr.jump cont (.var k +ₕ size 1#64)))
        (fun _ =>
          letₕ baseSrc := (.var qBV <<ₕ u32 1#32) +ₕ .var qBV;
          letₕ baseDst := .var qBV <<ₕ u32 2#32;
          (ifₕ Builders.cmp .eq (.var rBV) (size 0#64) thenₕ (.const ())
          elseₕ
            letₕ b0 := (Expr.var src).sliceIndex (.var baseSrc);
            letₕ b1 := ifₕ Builders.cmp .eq (.var rBV) (size 2#64)
              thenₕ (Expr.var src).sliceIndex (.var baseSrc +ₕ size 1#64) elseₕ u8 0#8;
            letₕ zero := u8 0#8;
            letₕ d0 := u8ShrAndExpr b0 2#32 0x3f#8;
            letₕ d1 := u8Pack2Expr b0 3#8 4#32 b1 4#32;
            letₕ d2 := u8Pack2Expr b1 15#8 2#32 zero 0#32;
            letₕ c0 := .call fEncChar (.cons (.var flags) (.cons (.var d0) .nil));
            letₕ c1 := .call fEncChar (.cons (.var flags) (.cons (.var d1) .nil));
            letₕ c2 := .call fEncChar (.cons (.var flags) (.cons (.var d2) .nil));
            (storeSeqExpr dst baseDst 0 [c0, c1]).seq
            ((ifₕ Builders.cmp .eq (.var rBV) (size 2#64) thenₕ
                .sliceStore (.var dst) (.var baseDst +ₕ size 2#64) (.var c2) elseₕ .const ()).seq
            (ifₕ .var usePadBV thenₕ
              (ifₕ Builders.cmp .eq (.var rBV) (size 1#64)
                thenₕ .sliceStore (.var dst) (.var baseDst +ₕ size 2#64) (u8 61#8)
                elseₕ .const ()).seq
              (.sliceStore (.var dst) (.var baseDst +ₕ size 3#64) (u8 61#8))
            elseₕ .const ()))).seq
          (Expr.mkTagged .here (.var needBV)))) m := by
  let isUrl := (flags &&& 1#8) != 0#8
  let usePad := (flags &&& 2#8) != 0#8
  change b64EncodedLenNat usePad sbs.length ≤ dbs.length at hFit
  let out := b64EncodeBytes isUrl usePad sbs
  have hDiv3 := Nat.div_add_mod sbs.length 3
  have hqMul4 : 4 * (sbs.length / 3) ≤ b64EncodedLenNat usePad sbs.length :=
    b64_4mul_le_len usePad sbs.length
  dsimp only [Expr.forWhile]
  conv => whnf
  intro Inv hInd
  let I : BitVec 64 → _root_.Mem 64 → Prop := fun k m' =>
    k.toNat ≤ sbs.length / 3 ∧
    (sliceBytes dst (out.take (4 * k.toNat) ++ dbs.drop (4 * k.toNat)) ⋆
      (sliceBytes src sbs ⋆ R)) m'
  let μ : BitVec 64 → _root_.Mem 64 → Nat := fun k _ => sbs.length / 3 - k.toNat
  have hBase : I 0#64 m := ⟨Nat.zero_le _, by simpa [out] using hm⟩
  refine loop_inv_of_measure I μ Inv (fun k m' ⟨hkLe, hm'⟩ hRec => ?_) hBase
  apply hInd k m'
  refine wp_if (wp_var_lt k qBV m' ?_)
  constructor
  · intro hLtBV
    have hkLt : k.toNat < sbs.length / 3 := by simpa [hqNat] using of_decide_eq_true hLtBV
    have hAr := b64_loop_step_arith k.toNat sbs.length dbs.length usePad hkLt hFit hdLt
    have hm'Src : (sliceBytes src sbs ⋆
        (sliceBytes dst (out.take (4 * k.toNat) ++ dbs.drop (4 * k.toNat)) ⋆ R)) m' := by
      rw [sep_swap2]; exact hm'
    refine wp_let (wp_shlAdd k 1#32 (by decide) m' ?_)
    refine wp_let (wp_shlConst k 2#32 (by decide) m' ?_)
    let siBV := (k <<< (1#32).toNat) + k
    let diBV := k <<< (2#32).toNat
    have hsiNat : siBV.toNat = 3 * k.toNat := bv64_mul3_toNat k hAr.1
    have hdiNat : diBV.toNat = 4 * k.toNat := bv64_mul4_toNat k hAr.2.1
    have hi0 : siBV.toNat < sbs.length := hsiNat ▸ hAr.2.2.1
    have hi1 : siBV.toNat + (1#64 : BitVec 64).toNat < sbs.length := by
      rw [hsiNat, show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hAr.2.2.2.1
    have hi2 : siBV.toNat + (2#64 : BitVec 64).toNat < sbs.length := by
      rw [hsiNat, show (2#64 : BitVec 64).toNat = 2 from rfl]; exact hAr.2.2.2.2.1
    refine wp_let (wp_sliceIndex_var siBV hi0 hm'Src ?_)
    refine wp_let (wp_sliceIndex_off siBV 1#64 hi1 hm'Src ?_)
    refine wp_let (wp_sliceIndex_off siBV 2#64 hi2 hm'Src ?_)
    let b0 := sbs[siBV.toNat]'hi0
    let b1 := sbs[siBV.toNat + (1#64 : BitVec 64).toNat]'hi1
    let b2 := sbs[siBV.toNat + (2#64 : BitVec 64).toNat]'hi2
    refine wp_let (u8ShrAndExpr_wp b0.toBitVec 2#32 0x3f#8 (by decide) m' ?_)
    refine wp_let (u8Pack2Expr_wp b0.toBitVec 3#8 4#32 b1.toBitVec 4#32 (by decide) (by decide)
      m' ?_)
    refine wp_let (u8Pack2Expr_wp b1.toBitVec 15#8 2#32 b2.toBitVec 6#32 (by decide) (by decide)
      m' ?_)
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
    refine wp_seq.mpr ?_
    have hPrefLen : (out.take (4 * k.toNat)).length = 4 * k.toNat :=
      b64EncodeBytes_take_le isUrl usePad sbs k.toNat hkLe
    have hYsLen : 4 ≤ (dbs.drop (4 * k.toNat)).length := by
      rw [List.length_drop]; exact hAr.2.2.2.2.2.1
    have hTotLt : (out.take (4 * k.toNat)).length + (dbs.drop (4 * k.toNat)).length < 2 ^ 64 := by
      rw [hPrefLen, List.length_drop]; exact hAr.2.2.2.2.2.2.1
    refine storeSeqExpr_wp [c0.toBitVec, c1.toBitVec, c2.toBitVec, c3.toBitVec] 0
      (out.take (4 * k.toNat)) (dbs.drop (4 * k.toNat)) diBV m'
      (by rw [hdiNat, hPrefLen, Nat.add_zero]) hYsLen hTotLt hm' ?_
    intro m'' hm''
    have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
      rw [BitVec.toNat_add]
      change (k.toNat + (1#64 : BitVec 64).toNat) % 2 ^ 64 = _
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hAr.2.2.2.2.2.2.2.1]
    have hbEq0 : b0 = sbs[3 * k.toNat]'hAr.2.2.1 := by dsimp only [b0]; congr 1
    have hbEq1 : b1 = sbs[3 * k.toNat + 1]'hAr.2.2.2.1 := by
      dsimp only [b1]; congr 1; rw [hsiNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
    have hbEq2 : b2 = sbs[3 * k.toNat + 2]'hAr.2.2.2.2.1 := by
      dsimp only [b2]; congr 1; rw [hsiNat, show (2#64 : BitVec 64).toNat = 2 from rfl]
    have hm''Clean := b64_loop_hm_step rfl hk1 hAr.2.2.2.2.1 hAr.2.2.1 hAr.2.2.2.1 c0 c1 c2 c3
      (by simp [c0, hbEq0]) (by simp [c1, hbEq0, hbEq1]) (by simp [c2, hbEq1, hbEq2])
      (by simp [c3, hbEq2]) hm''
    dsimp only [Expr.Wp]
    exact hRec (k + 1#64) m'' ⟨hk1 ▸ hAr.2.2.2.2.2.2.2.2, hm''Clean⟩
      (by dsimp only [μ]; rw [hk1]; exact Nat.sub_succ_lt_self _ _ hkLt)
  · intro hGeBV
    have hkGe : sbs.length / 3 ≤ k.toNat := by
      have h1 : ¬(k.toNat < qBV.toNat) := decide_eq_false_iff_not.mp hGeBV
      rwa [hqNat, Nat.not_lt] at h1
    have hkEq : k.toNat = sbs.length / 3 := Nat.le_antisymm hkLe hkGe
    rw [hkEq] at hm'
    have hEx := b64_loop_exit_arith usePad hdLt hFit
    dsimp only [Expr.Wp]
    refine wp_shlAdd_cont qBV 1#32 (by decide) ?_
    refine wp_shlConst_cont qBV 2#32 (by decide) ?_
    dsimp only [unwind, List.length_nil, Nat.sub_zero]
    let baseSrcBV := (qBV <<< (1#32).toNat) + qBV
    let baseDstBV := qBV <<< (2#32).toNat
    have hBSNat : baseSrcBV.toNat = 3 * (sbs.length / 3) := by
      rw [bv64_mul3_toNat qBV (hqNat ▸ hEx.1), hqNat]
    have hBDNat : baseDstBV.toNat = 4 * (sbs.length / 3) := by
      rw [bv64_mul4_toNat qBV (hqNat ▸ hEx.2.1), hqNat]
    refine wp_seq.mpr (wp_if (wp_cmpSize .eq rBV 0#64 m' ?_))
    constructor
    · intro hr0BV
      have hr0 : sbs.length % 3 = 0 := by
        simpa [hrNat] using congrArg BitVec.toNat (of_decide_eq_true hr0BV)
      refine wp_const (t := .void) () m' ?_
      refine wp_mkTagged_var (t := .size) (ts := [.size, errTruncated]) Member.here needBV m' ?_
      have hSplit := b64EncodeBytes_split isUrl usePad sbs
      have hDropNil : sbs.drop (3 * (sbs.length / 3)) = [] := by
        have hDiv := Nat.div_add_mod sbs.length 3
        rw [hr0, Nat.add_zero] at hDiv
        exact List.drop_eq_nil_of_le (Nat.le_of_eq hDiv.symm)
      have hOutEq : out.take (4 * (sbs.length / 3)) = out := by
        rw [hDropNil, show b64EncodeBytes isUrl usePad [] = [] by rfl] at hSplit
        simpa only [out, List.append_nil] using hSplit.symm
      rw [hOutEq, ← hEx.2.2 hr0] at hm'
      rw [← hNeedEqBV] at hQ; exact hQ m' hm'
    · intro hrNzBV
      have hrNz : sbs.length % 3 ≠ 0 := by
        intro h0; apply decide_eq_false_iff_not.mp hrNzBV
        exact BitVec.eq_of_toNat_eq (by simpa [hrNat] using h0)
      refine b64EncodeTail_wp flags hEncSpec rBV baseSrcBV baseDstBV hrNat hrNz hBSNat hBDNat
        hFit hdLt hm' ?_
      intro mFinal hmFinal
      refine wp_mkTagged_var (t := .size) (ts := [.size, errTruncated])
        Member.here needBV mFinal ?_
      rw [← hNeedEqBV] at hQ; exact hQ mFinal hmFinal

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
  change if dbs.length < b64EncodedLenNat usePad sbs.length then
      Q (ValTagged.inj Member.here.there ()) m
    else
      ∀ m', (sliceBytes dst (b64EncodeBytes isUrl usePad sbs ++
          dbs.drop (b64EncodedLenNat usePad sbs.length)) ⋆
          (sliceBytes src sbs ⋆ R)) m' →
        Q (ValTagged.inj Member.here (BitVec.ofNat 64 (b64EncodedLenNat usePad sbs.length))) m'
    at hQ
  have hmSrc : (sliceBytes src sbs ⋆ (sliceBytes dst dbs ⋆ R)) m := by
    rw [sep_swap2]; exact hm
  have hSProps := sliceBytes_props_of_sep hmSrc
  have hDProps := sliceBytes_props_of_sep hm
  have hsLen : src.len.toNat = sbs.length := hSProps.2.1
  have hdLen : dst.len.toNat = dbs.length := hDProps.2.1
  have hsLt : sbs.length < 2 ^ 64 := hsLen ▸ src.len.isLt
  have hdLt : dbs.length < 2 ^ 64 := hdLen ▸ dst.len.isLt
  have hne3 : (3#64 : BitVec 64) ≠ 0#64 := by decide
  have hqNat : (src.len / 3#64).toNat = sbs.length / 3 := by
    rw [BitVec.toNat_udiv, show (3#64 : BitVec 64).toNat = 3 by rfl, hsLen]
  have hrNat : (src.len % 3#64).toNat = sbs.length % 3 := by
    rw [BitVec.toNat_umod, show (3#64 : BitVec 64).toNat = 3 by rfl, hsLen]
  unfold b64EncodeCore
  refine wp_let (wp_sliceLen (t := .u8) src m ?_)
  refine wp_let (wp_sliceLen (t := .u8) dst m ?_)
  refine wp_let (wp_divSize src.len 3#64 hne3 m ?_)
  refine wp_let (wp_remSize src.len 3#64 hne3 m ?_)
  refine wp_let (wp_bitFlag flags 2#8 m ?_)
  refine wp_let (wp_boolNot _ m (wp_cmpSize .lt _ _ m ?_))
  refine wp_let (wp_encOvf_edge usePad _ _ 0x3fffffffffffffff#64 0#64 m ?_)
  refine wp_let (wp_hOr_vars _ _ m ?_)
  refine wp_if (wp_var (t := .bool) _ m ?_)
  let qBV := src.len / 3#64
  let rBV := src.len % 3#64
  let qHiBV := !(decide (qBV.toNat < (0x4000000000000000#64 : BitVec 64).toNat))
  let qEdgeBV := usePad && ((qBV == 0x3fffffffffffffff#64) && (rBV != 0#64))
  have hEqEdge : qEdgeBV = true ↔
      (usePad = true ∧ sbs.length / 3 = 0x3fffffffffffffff ∧ sbs.length % 3 ≠ 0) := by
    simp only [qEdgeBV, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    constructor
    · rintro ⟨hp, hq', hr'⟩
      refine ⟨hp, ?_, ?_⟩
      · have := congrArg BitVec.toNat hq'
        rw [hqNat, show (0x3fffffffffffffff#64 : BitVec 64).toNat = 0x3fffffffffffffff by rfl]
          at this
        exact this
      · intro h0; apply hr'; apply BitVec.eq_of_toNat_eq; simpa [rBV, hrNat] using h0
    · rintro ⟨hp, hq', hr'⟩
      refine ⟨hp, BitVec.eq_of_toNat_eq (by rw [hqNat, hq']; decide), fun h0 => ?_⟩
      apply hr'; have := congrArg BitVec.toNat h0; simpa [rBV, hrNat] using this
  have hOvfIff : (qHiBV || qEdgeBV) = true ↔ 2 ^ 64 ≤ b64EncodedLenNat usePad sbs.length := by
    rw [Bool.or_eq_true, ← b64EncodedLen_ovf_iff usePad sbs.length]
    have hHi : qHiBV = true ↔ ¬(sbs.length / 3 < 0x4000000000000000) := by
      dsimp only [qHiBV, qBV]
      rw [hqNat]
      simp [show (0x4000000000000000#64 : BitVec 64).toNat = 0x4000000000000000 by rfl]
    rw [hHi, hEqEdge]
  constructor
  · intro hOvf
    have hGe64 : 2 ^ 64 ≤ b64EncodedLenNat usePad sbs.length := hOvfIff.mp hOvf
    have hShort : dbs.length < b64EncodedLenNat usePad sbs.length := by omega
    refine wp_mkTagged_const (ts := [.size, errTruncated]) Member.here.there () m ?_
    by_cases hc : dbs.length < b64EncodedLenNat usePad sbs.length
    · simp only [hc, ↓reduceIte] at hQ; exact hQ
    · exact absurd hShort hc
  · intro hNoOvf
    have hNeedLt : b64EncodedLenNat usePad sbs.length < 2 ^ 64 := by
      by_cases hGe : 2 ^ 64 ≤ b64EncodedLenNat usePad sbs.length
      · exfalso
        have ht : (qHiBV || qEdgeBV) = true := hOvfIff.mpr hGe
        have hNoOvf' : (qHiBV || qEdgeBV) = false := by
          rw [← hNoOvf]
          dsimp only [qHiBV, qEdgeBV, qBV, rBV, HareCmp.evalBits, BitVec.ult]
        rw [hNoOvf'] at ht
        cases ht
      · omega
    refine wp_let (b64EncodedLenCore_wp usePad src.len m _ _ _ ?_)
    let needBV := BitVec.ofNat 64 (b64EncodedLenNat usePad src.len.toNat)
    have hNeedNat : needBV.toNat = b64EncodedLenNat usePad sbs.length := by
      dsimp [needBV]; rw [hsLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNeedLt]
    refine wp_if (wp_var_lt dst.len needBV m ?_)
    constructor
    · intro hShortBV
      have hShort : dbs.length < b64EncodedLenNat usePad sbs.length := by
        have h1 := of_decide_eq_true hShortBV
        simpa [hdLen, hNeedNat] using h1
      refine wp_mkTagged_const (ts := [.size, errTruncated]) Member.here.there () m ?_
      by_cases hc : dbs.length < b64EncodedLenNat usePad sbs.length
      · simp only [hc, ↓reduceIte] at hQ; exact hQ
      · exact absurd hShort hc
    · intro hFitBV
      have hFit : b64EncodedLenNat usePad sbs.length ≤ dbs.length := by
        have h1 : ¬(dst.len.toNat < needBV.toNat) := decide_eq_false_iff_not.mp hFitBV
        omega
      by_cases hc : dbs.length < b64EncodedLenNat usePad sbs.length
      · exfalso; omega
      simp only [hc, ↓reduceIte] at hQ
      exact b64EncodeCore_loop_wp flags hEncSpec qBV rBV needBV hsLen hqNat hrNat hdLt hFit
        (by dsimp [needBV]; rw [hsLen]) hm hQ


end LeanQbe.T.Frontend.Hare.Std
