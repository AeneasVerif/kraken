/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Base64.CodecChars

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

/-- Shared constant-time tail validation loop for Base64/Base32 (`nChars > 0`): verifies
`src[base .. base + nChars - 1]` are valid symbols via `fDec`, checks `(lastV &&& padMask) == 0`,
and returns `okRet` or `0xffffffffffffffff#64`. -/
@[expose] public def tailCharsCheckExpr {V L F retTy} (fDec : F [.u8, .u8] .u16)
    (src : V (.slice .u8)) (base : V .size) (flags : V .u8)
    (nChars padMask okRet : V .size) : Expr V L F retTy .size :=
  Expr.forWhile (size 0#64)
    (fun st => (.var st >>ₕ u32 8#32) <ₕ .var nChars)
    (fun cont brk st =>
      letₕ j := .var st >>ₕ u32 8#32;
      letₕ c := .sliceIndex (.var src) (.var base +ₕ .var j);
      letₕ p := .call fDec (.cons (.var flags) (.cons (.var c) .nil));
      ifₕ (Builders.cmp .eq (Builders.bitAnd (.var p) (u16 0x100#16)) (u16 0#16))
      thenₕ .jump brk (size 0xffffffffffffffff#64)
      elseₕ
        letₕ v := .cast (.intCast .u16 .size) (Builders.bitAnd (.var p) (u16 0x3f#16));
        .jump cont (((.var j +ₕ size 1#64) <<ₕ u32 8#32) +ₕ .var v))
    (fun st =>
      letₕ lastV := Builders.bitAnd (.var st) (size 0x3f#64);
      ifₕ (Builders.cmp .ne (Builders.bitAnd (.var lastV) (.var padMask)) (size 0#64))
      thenₕ size 0xffffffffffffffff#64
      elseₕ .var okRet)

private theorem tailCharsCheckExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u8, .u8] .u16} {f₂ : F₂ [.u8, .u8] .u16}
    (hfDec : ⟨([.u8, .u8], .u16), f₁, f₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    {b₁ : V₁ .size} {b₂ : V₂ .size} (hb : ⟨.size, b₁, b₂⟩ ∈ Gv)
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8} (hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv)
    {nc₁ : V₁ .size} {nc₂ : V₂ .size} (hnc : ⟨.size, nc₁, nc₂⟩ ∈ Gv)
    {pm₁ : V₁ .size} {pm₂ : V₂ .size} (hpm : ⟨.size, pm₁, pm₂⟩ ∈ Gv)
    {ok₁ : V₁ .size} {ok₂ : V₂ .size} (hok : ⟨.size, ok₁, ok₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (tailCharsCheckExpr f₁ s₁ b₁ fl₁ nc₁ pm₁ ok₁)
      (tailCharsCheckExpr f₂ s₂ b₂ fl₂ nc₂ pm₂ ok₂) := by
  unfold tailCharsCheckExpr Expr.forWhile
  refine Expr.Wf.loop (.const _) fun _ _ _ _ _ _ =>
    .if_ (.binop _ (.binop _ (.var (.head _)) (.const _)) (.var (by hare_mem))) ?_ ?_
  · refine .let_ (.binop _ (.var (.head _)) (.const _)) fun _ _ =>
      .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.var (.head _))))
        fun _ _ =>
      .let_ (.call hfDec (.cons (.var (by hare_mem)) (.cons (.var (.head _)) .nil))) fun _ _ =>
      .if_ (.binop _ (.binop _ (.var (.head _)) (.const _)) (.const _))
        (.jump (by hare_mem) (.const _))
        (.let_ (.cast _ (.binop _ (.var (.head _)) (.const _))) fun _ _ =>
          .jump (by hare_mem) (.binop _ (.binop _ (.binop _ (.var (by hare_mem)) (.const _))
            (.const _)) (.var (.head _))))
  · exact .jump (by hare_mem) (.let_ (.binop _ (.var (.head _)) (.const _)) fun _ _ =>
      .if_ (.binop _ (.binop _ (.var (.head _)) (.var (by hare_mem))) (.const _))
        (.const _) (.var (by hare_mem)))

public theorem wp_let {retTy t₁ t₂ : HareTy} {ρ : _} {Q : Post t₂} {Qret : Post retTy}
    {A : AbortPost} {e : Expr Val Label FnSpec retTy t₁}
    {k : Val t₁ → Expr Val Label FnSpec retTy t₂} {m : _root_.Mem 64}
    (h : Expr.Wp ρ (fun v m' => Expr.Wp ρ Q Qret A (k v) m') Qret A e m) :
    Expr.Wp ρ Q Qret A (.let_ e k) m := h

public theorem wp_if {retTy t : HareTy} {ρ : _} {Q : Post t} {Qret : Post retTy}
    {A : AbortPost} {c : Expr Val Label FnSpec retTy .bool}
    {bt bf : Expr Val Label FnSpec retTy t} {m : _root_.Mem 64}
    (h : Expr.Wp ρ (fun (b : Val .bool) m' =>
        (b = true → Expr.Wp ρ Q Qret A bt m') ∧ (b = false → Expr.Wp ρ Q Qret A bf m'))
        Qret A c m) :
    Expr.Wp ρ Q Qret A (.if_ c bt bf) m := h

private theorem wp_shr8 {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (st : BitVec 64) (m : _root_.Mem 64)
    (hQ : Q (st >>> (8#32).toNat) m) :
    Expr.Wp ρ Q Qret A (.var st >>ₕ u32 8#32) m := by
  dsimp only [Expr.Wp, BinOp.wp, shrWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr (by decide : (8#32 : BitVec 32).toNat < IntTy.size.width)]
  unfold evalShrExact
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact hQ

private theorem wp_shr_lt {retTy : HareTy} {ρ : _} {Q : Val .bool → _root_.Mem 64 → Prop}
    {Qret : Post retTy} {A : AbortPost} (st n : Val .size) (m : _root_.Mem 64)
    (hQ : Q (decide ((st >>> (8#32).toNat).toNat < n.toNat)) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp .lt (.var st >>ₕ u32 8#32) (.var n)) m := by
  refine wp_shr8 st m ?_
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, BitVec.ult]
  exact hQ

private theorem wp_sliceIndex_add {retTy : HareTy} {s : SliceVal} {bs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} (base off : BitVec 64)
    (hidx : base.toNat + off.toNat < bs.length) (hm : (sliceBytes s bs ⋆ R) m)
    (hQ : Q (bs[base.toNat + off.toNat]) m) :
    Expr.Wp [] Q Qret A (.sliceIndex (.var s) (.var base +ₕ .var off)) m := by
  have h := wp_sliceIndex_off (Q := Q) (Qret := Qret) (A := A) base off hidx hm hQ
  dsimp only [Expr.Wp, BinOp.wp] at h ⊢
  exact h

public theorem tailCharsCheckExpr_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} (decChar : UInt8 → Option UInt8)
    {src : SliceVal} {sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (flags : BitVec 8) (base nChars padMask okRet : BitVec 64)
    (hDecSpec : ∀ c Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(decChar c).isSome →
        (∀ d, decChar c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c, ()⟩ m' Q' A')
    (hnPos : 1 ≤ nChars.toNat) (hnLe : nChars.toNat ≤ 8)
    (hBound : base.toNat + nChars.toNat ≤ sbs.length)
    (hm : (sliceBytes src sbs ⋆ R) m)
    {Q : Post .size} {Qret : Post retTy} {A : AbortPost}
    (hInvalid : (∃ k, k < nChars.toNat ∧ ∃ hk : base.toNat + k < sbs.length,
        decChar (sbs[base.toNat + k]) = none) → Q 0xffffffffffffffff#64 m)
    (hValid : ∀ dLast,
      (∀ k, ∀ hk : base.toNat + k < sbs.length, k < nChars.toNat →
        (decChar sbs[base.toNat + k]).isSome = true) →
      decChar (sbs[base.toNat + (nChars.toNat - 1)]'(by omega)) = some dLast →
      ((BitVec.ofNat 64 dLast.toNat &&& padMask) ≠ 0#64 → Q 0xffffffffffffffff#64 m) ∧
      ((BitVec.ofNat 64 dLast.toNat &&& padMask) = 0#64 → Q okRet m)) :
    Expr.Wp [] Q Qret A
      (tailCharsCheckExpr (V := Val) fDec src base flags nChars padMask okRet) m := by
  unfold tailCharsCheckExpr
  dsimp only [Expr.forWhile]
  conv => whnf
  intro Inv hInd
  refine loop_inv_of_measure
    (st := .size)
    (fun st m' => m' = m ∧ st.toNat / 256 ≤ nChars.toNat ∧ st.toNat < 256 * 16 ∧
      (∀ k, ∀ hk : base.toNat + k < sbs.length, k < st.toNat / 256 →
        (decChar sbs[base.toNat + k]).isSome = true) ∧
      (0 < st.toNat / 256 →
        ∃ hk : base.toNat + (st.toNat / 256 - 1) < sbs.length,
        ∃ d, decChar sbs[base.toNat + (st.toNat / 256 - 1)] = some d ∧
          (st &&& 0x3f#64) = BitVec.ofNat 64 d.toNat))
    (fun st _ => nChars.toNat - st.toNat / 256)
    Inv ?_ (s0 := 0#64) (m0 := m)
    ⟨rfl, Nat.zero_le _, by decide, fun _ _ hk => absurd hk (Nat.not_lt_zero _),
      fun h => absurd h (Nat.lt_irrefl _)⟩
  intro st m' ⟨hmEq, hjLe, hstLt, hpre, hlast⟩ hRec
  subst hmEq
  apply hInd st m'
  refine wp_if (wp_shr_lt st nChars m' ?_)
  have hjNat : (st >>> (8#32).toNat).toNat = st.toNat / 256 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    change st.toNat >>> 8 = st.toNat / 256
    rw [Nat.shiftRight_eq_div_pow, show (2 ^ 8 : Nat) = 256 by decide]
  rw [hjNat]
  constructor
  · intro hltBV
    have hj : st.toNat / 256 < nChars.toNat := decide_eq_true_eq.mp hltBV
    have hidx : base.toNat + (st >>> (8#32).toNat).toNat < sbs.length := by rw [hjNat]; omega
    have hidx' : base.toNat + st.toNat / 256 < sbs.length := by omega
    have hbyte : sbs[base.toNat + (st >>> (8#32).toNat).toNat]'hidx =
        sbs[base.toNat + st.toNat / 256]'hidx' := by congr 1; rw [hjNat]
    refine wp_let (wp_shr8 st m' ?_)
    refine wp_let (wp_sliceIndex_add base (st >>> (8#32).toNat) hidx hm ?_)
    dsimp only [Expr.Wp, ExprList.Wp, unwind]
    refine ⟨_, fun _ _ => False, hDecSpec _ _ _ _ fun p hpEq hpOk => ?_,
      fun _ _ h => h, fun _ _ hf => False.elim hf⟩
    dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
    constructor
    · intro hbad
      rw [hpEq] at hbad
      have hnone : decChar sbs[base.toNat + (st >>> (8#32).toNat).toNat] = none := by
        cases hdec : decChar sbs[base.toNat + (st >>> (8#32).toNat).toNat] with
        | none => rfl
        | some d =>
            exfalso
            rw [hdec] at hbad
            cases hbad
      rw [hbyte] at hnone
      exact hInvalid ⟨st.toNat / 256, hj, hidx', hnone⟩
    · intro hgood
      rw [hpEq] at hgood
      have hsome : (decChar sbs[base.toNat + (st >>> (8#32).toNat).toNat]).isSome = true := by
        cases h : (decChar sbs[base.toNat + (st >>> (8#32).toNat).toNat]).isSome with
        | true => rfl
        | false => rw [h] at hgood; cases hgood
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨hdVec, hdLt⟩ := hpOk d hd
      rw [hbyte] at hsome hd
      dsimp only [Expr.Wp, CastOp.wp, BinOp.wp, shrWp, shlWp, IntTy.isSigned, unwind]
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro rSh hrSh
      have hsh8' : (8#32 : BitVec 32).toNat < IntTy.size.width := by decide
      rw [hrSh hsh8']
      unfold evalShlExact evalIntCast
      simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
      have hdSet : (p &&& 0x3f#16).setWidth 64 = BitVec.ofNat 64 d.toNat := by
        have hlt16 : (p &&& 0x3f#16).toNat < 64 := by
          rw [BitVec.toNat_and, BitVec.toNat_ofNat]
          exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        apply BitVec.eq_of_toNat_eq
        have ht := congrArg BitVec.toNat hdVec
        change ((p &&& 0x3f#16).setWidth 8).toNat = d.toNat at ht
        rw [BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by omega : (p &&& 0x3f#16).toNat < 2 ^ 8)] at ht
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : (p &&& 0x3f#16).toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64), ht]
      let st' := ((st >>> (8#32).toNat + 1#64) <<< (8#32).toNat) + (p &&& 0x3f#16).setWidth 64
      have hst'Nat : st'.toNat = (st.toNat / 256 + 1) * 256 + d.toNat := by
        have hq16 : st.toNat / 256 < 16 := by omega
        have hj1 : ((st >>> (8#32).toNat) + 1#64).toNat = st.toNat / 256 + 1 := by
          rw [BitVec.toNat_add, hjNat, show (1#64 : BitVec 64).toNat = 1 by decide]
          simp only [IntTy.width]
          rw [Nat.mod_eq_of_lt]; omega
        have hshVal : (((st >>> (8#32).toNat) + 1#64) <<< (8#32).toNat).toNat =
            (st.toNat / 256 + 1) * 256 := by
          rw [BitVec.toNat_shiftLeft, hj1, show (8#32 : BitVec 32).toNat = 8 by decide]
          simp only [IntTy.width]
          change ((st.toNat / 256 + 1) <<< 8) % 2 ^ 64 = _
          rw [Nat.shiftLeft_eq, show (2 ^ 8 : Nat) = 256 by decide, Nat.mod_eq_of_lt]; omega
        rw [BitVec.toNat_add, hshVal, hdSet, BitVec.toNat_ofNat]
        simp only [IntTy.width]
        rw [Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64), Nat.mod_eq_of_lt]; omega
      refine hRec st' m' ⟨rfl, by rw [hst'Nat]; omega, by rw [hst'Nat]; omega, ?_, ?_⟩ (by omega)
      · intro k hk hlt
        rw [hst'Nat] at hlt
        have hk' : k < st.toNat / 256 + 1 := by omega
        by_cases hkj : k < st.toNat / 256
        · exact hpre k hk hkj
        · have rflk : k = st.toNat / 256 := by omega
          subst rflk; exact hsome
      · intro _
        rw [hst'Nat, show ((st.toNat / 256 + 1) * 256 + d.toNat) / 256 - 1 =
          st.toNat / 256 by omega]
        refine ⟨by omega, d, hd, ?_⟩
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hst'Nat,
          show (63 % 2 ^ 64 : Nat) = 63 by decide,
          Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64),
          Nat.and_two_pow_sub_one_eq_mod _ 6, show (2 ^ 6 : Nat) = 64 by decide]
        omega
  · intro hgeBV
    have hge : nChars.toNat ≤ st.toNat / 256 := by
      have := decide_eq_false_iff_not.mp hgeBV; omega
    have heq : st.toNat / 256 = nChars.toNat := by omega
    obtain ⟨hk, dLast, hdecLast, hMask⟩ := hlast (by omega)
    have hPreAll : ∀ k, ∀ hk' : base.toNat + k < sbs.length, k < nChars.toNat →
        (decChar sbs[base.toNat + k]).isSome = true := by
      intro k hk' hkn; exact hpre k hk' (by omega)
    have hFin := hValid dLast hPreAll (by simpa only [heq] using hdecLast)
    dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, unwind]
    rw [hMask]
    constructor
    · intro hne
      exact hFin.1 (bne_iff_ne.mp hne)
    · intro hzero
      apply hFin.2
      cases h : ((BitVec.ofNat 64 dLast.toNat &&& padMask) == 0#64) with
      | true => exact eq_of_beq h
      | false => simp only [bne, h, Bool.not_false] at hzero; cases hzero

private theorem b64DecodeChar_pad_eq_none (isUrl : Bool) :
    b64DecodeChar isUrl 61 = none := by cases isUrl <;> decide

private theorem b32DecodeChar_pad_eq_none (isHex : Bool) :
    b32DecodeChar isHex 61 = none := by cases isHex <;> decide

/-- Boolean conjunction helper in Hare Core AST. -/
@[expose] public def hAnd {V L F retTy} (a b : Expr V L F retTy .bool) : Expr V L F retTy .bool :=
  ifₕ a thenₕ b elseₕ .const (t := .bool) false

public theorem hAnd_wf {V₁ V₂ L₁ L₂ : HareTy → Type} {F₁ F₂ : List HareTy → HareTy → Type}
    {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {a₁ a₂ b₁ b₂ : _} (ha : Expr.Wf Gv Gl Gf a₁ a₂) (hb : Expr.Wf Gv Gl Gf b₁ b₂) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (hAnd a₁ b₁) (hAnd a₂ b₂) :=
  .if_ ha hb (.const _)

public theorem bit64_and_mask_ne_zero {d : UInt8} {mask : Nat}
    (hm : mask = 0 ∨ mask = 1 ∨ mask = 3 ∨ mask = 7 ∨ mask = 15) :
    ((BitVec.ofNat 64 d.toNat &&& BitVec.ofNat 64 mask) ≠ 0#64) ↔
      d.toNat % (mask + 1) ≠ 0 := by
  have hd : d.toNat < 256 := d.toNat_lt
  have hlt : mask < 2 ^ 64 := by omega
  have hEq : (BitVec.ofNat 64 d.toNat &&& BitVec.ofNat 64 mask).toNat =
      d.toNat % (mask + 1) := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt]
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · rw [Nat.mod_one]; exact Nat.and_zero _
    · rw [show (1 : Nat) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    · rw [show (3 : Nat) = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    · rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    · rw [show (15 : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro hne hzero
    apply hne; apply BitVec.eq_of_toNat_eq; rw [hEq, hzero]; rfl
  · intro hnz heq
    apply hnz; rw [← hEq, heq]; rfl

/-- Boolean disjunction helper in Hare Core AST. -/
@[expose] public def hOr {V L F retTy} (a b : Expr V L F retTy .bool) : Expr V L F retTy .bool :=
  ifₕ a thenₕ .const (t := .bool) true elseₕ b

public theorem hOr_wf {V₁ V₂ L₁ L₂ : HareTy → Type} {F₁ F₂ : List HareTy → HareTy → Type}
    {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {a₁ a₂ b₁ b₂ : _} (ha : Expr.Wf Gv Gl Gf a₁ a₂) (hb : Expr.Wf Gv Gl Gf b₁ b₂) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (hOr a₁ b₁) (hOr a₂ b₂) :=
  .if_ ha (.const _) hb

private theorem bv16_bit8_zero (x : BitVec 16) :
    ((x &&& 0x100#16) == 0#16) = !(x.getLsbD 8) := by
  have hzero : ∀ j : Fin 16, j.val ≠ 8 → (0x100#16 : BitVec 16).getLsbD j.val = false := by
    decide
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, Bool.not_eq_true']
  constructor
  · intro h
    have hb := congrArg (fun v : BitVec 16 => v.getLsbD 8) h
    rw [BitVec.getLsbD_and, show (0x100#16 : BitVec 16).getLsbD 8 = true by decide,
      Bool.and_true, BitVec.getLsbD_zero] at hb
    exact hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi8 : i = 8
    · subst hi8
      have h256 : (0x100#16 : BitVec 16).getLsbD 8 = true := by decide
      rw [h, h256]; rfl
    · simp only [hzero ⟨i, hi⟩ hi8, Bool.and_false]

private theorem bv16_and_bit8_zero (a b : BitVec 16) :
    (((a &&& b) &&& 0x100#16) == 0#16) =
      (((a &&& 0x100#16) == 0#16) || ((b &&& 0x100#16) == 0#16)) := by
  simp only [bv16_bit8_zero, BitVec.getLsbD_and, Bool.not_and]

public theorem wp_sliceLen {retTy t : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (s : SliceVal) (m : _root_.Mem 64) (hQ : Q s.len m) :
    Expr.Wp ρ Q Qret A (.sliceLen (.var (t := .slice t) s)) m := hQ

public theorem wp_shlConst {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x : Val .size) (k : BitVec 32) (hk : k.toNat < 64) (m : _root_.Mem 64)
    (hQ : Q (x <<< k.toNat) m) :
    Expr.Wp ρ Q Qret A (.var x <<ₕ u32 k) m := by
  dsimp only [Expr.Wp, BinOp.wp, shlWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr (by dsimp only [IntTy.width]; exact hk)]
  unfold evalShlExact
  simp only [IntTy.width]
  exact hQ

public theorem wp_shrConst {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x : Val .size) (k : BitVec 32) (hk : k.toNat < 64) (m : _root_.Mem 64)
    (hQ : Q (x >>> k.toNat) m) :
    Expr.Wp ρ Q Qret A (.var x >>ₕ u32 k) m := by
  dsimp only [Expr.Wp, BinOp.wp, shrWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr (by dsimp only [IntTy.width]; exact hk)]
  unfold evalShrExact
  simp only [IntTy.width]
  exact hQ

public theorem wp_var_lt {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (x y : Val .size) (m : _root_.Mem 64)
    (hQ : Q (decide (x.toNat < y.toNat)) m) :
    Expr.Wp ρ Q Qret A (.var x <ₕ .var y) m := by
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, BitVec.ult]
  exact hQ

public theorem wp_call_decChar {retTy : HareTy} {ρ : _} {Q : Post .u16} {Qret : Post retTy}
    {A : AbortPost} {fDec : FnSpec [.u8, .u8] .u16} (decChar : UInt8 → Option UInt8)
    (flags c : BitVec 8) (m : _root_.Mem 64)
    (hDecSpec : ∀ c' : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(decChar c').isSome →
        (∀ d, decChar c' = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c', ()⟩ m' Q' A')
    (hQ : ∀ p : BitVec 16,
      ((p &&& 0x100#16) == 0#16) = !(decChar ⟨c⟩).isSome →
      (∀ d, decChar ⟨c⟩ = some d →
        (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) →
      Q p m) :
    Expr.Wp ρ Q Qret A (.call fDec (.cons (.var flags) (.cons (.var c) .nil))) m := by
  dsimp only [Expr.Wp, ExprList.Wp, unwind]
  exact ⟨_, fun _ _ => False, hDecSpec ⟨c⟩ _ _ _ hQ, fun _ _ h => h, fun _ _ hf => hf.elim⟩

/-- Constant-time validates `n` consecutive bytes `src[base .. base + n - 1]`, returning a
`u16` whose `0x100` bit is clear iff any byte fails to decode. -/
@[expose] public def allValidMaskExpr {V L F retTy} (fDec : F [.u8, .u8] .u16)
    (src : V (.slice .u8)) (base : V .size) (flags : V .u8) : Nat → Expr V L F retTy .u16
  | 0 => u16 0x100#16
  | n + 1 =>
    letₕ acc := allValidMaskExpr fDec src base flags n;
    letₕ c := .sliceIndex (.var src) (.var base +ₕ size (BitVec.ofNat 64 n));
    letₕ p := .call fDec (.cons (.var flags) (.cons (.var c) .nil));
    Builders.bitAnd (.var acc) (.var p)

private theorem allValidMaskExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u8, .u8] .u16} {f₂ : F₂ [.u8, .u8] .u16}
    (hfDec : ⟨([.u8, .u8], .u16), f₁, f₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    {b₁ : V₁ .size} {b₂ : V₂ .size} (hb : ⟨.size, b₁, b₂⟩ ∈ Gv)
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8} (hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv) :
    ∀ n, Expr.Wf (retTy := retTy) Gv Gl Gf
      (allValidMaskExpr f₁ s₁ b₁ fl₁ n) (allValidMaskExpr f₂ s₂ b₂ fl₂ n)
  | 0 => .const _
  | n + 1 =>
    .let_ (allValidMaskExpr_wf hfDec hs hb hfl n) fun _ _ =>
    .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
      fun _ _ =>
    .let_ (.call hfDec (.cons (.var (by hare_mem)) (.cons (.var (.head _)) .nil))) fun _ _ =>
    .binop _ (.var (by hare_mem)) (.var (.head _))

private theorem allValidMaskExpr_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} (decChar : UInt8 → Option UInt8)
    {src : SliceVal} {sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (flags : BitVec 8) (base : BitVec 64)
    (hDecSpec : ∀ c Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(decChar c).isSome →
        (∀ d, decChar c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c, ()⟩ m' Q' A')
    (hm : (sliceBytes src sbs ⋆ R) m) :
    ∀ n, base.toNat + n ≤ sbs.length →
      ∀ {Q : Post .u16} {Qret : Post retTy} {A : AbortPost},
      (∀ acc : BitVec 16,
        (((acc &&& 0x100#16) == 0#16) = true ↔
          ∃ k < n, ∃ hk : base.toNat + k < sbs.length, decChar sbs[base.toNat + k] = none) →
        Q acc m) →
      Expr.Wp [] Q Qret A (allValidMaskExpr (V := Val) fDec src base flags n) m
  | 0, _, _, _, _, hQ => by
    apply hQ 0x100#16
    simp only [show (0x100#16 &&& 0x100#16 : BitVec 16) ≠ 0#16 by decide, beq_iff_eq,
      false_iff, not_exists]
    intro _ hk; omega
  | n + 1, hn, Q, Qret, A, hQ => by
    dsimp only [allValidMaskExpr]
    refine wp_let (allValidMaskExpr_wp decChar flags base hDecSpec hm n (by omega)
      fun acc hAcc => ?_)
    have hn64 : (BitVec.ofNat 64 n).toNat = n := by
      have hProps := sliceBytes_props_of_sep hm
      have hlt64 : sbs.length < 2 ^ 64 := hProps.2.1 ▸ src.len.isLt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hidx : base.toNat + (BitVec.ofNat 64 n).toNat < sbs.length := by rw [hn64]; omega
    have hidx' : base.toNat + n < sbs.length := by omega
    have hbyte : sbs[base.toNat + (BitVec.ofNat 64 n).toNat]'hidx =
        sbs[base.toNat + n]'hidx' := by congr 1; rw [hn64]
    refine wp_let (wp_sliceIndex_off base (BitVec.ofNat 64 n) hidx hm ?_)
    refine wp_let (wp_call_decChar decChar flags _ m hDecSpec fun p hp _ => ?_)
    dsimp only [Expr.Wp, BinOp.wp]
    apply hQ (acc &&& p)
    rw [bv16_and_bit8_zero, Bool.or_eq_true, hAcc, hp, hbyte]
    constructor
    · rintro (⟨k, hk, hkb, hnone⟩ | hpBad)
      · exact ⟨k, Nat.lt_succ_of_lt hk, hkb, hnone⟩
      · refine ⟨n, Nat.lt_succ_self n, hidx', ?_⟩
        cases hdec : decChar sbs[base.toNat + n] with
        | none => rfl
        | some _ => rw [hdec] at hpBad; cases hpBad
    · rintro ⟨k, hk, hkb, hnone⟩
      by_cases hkn : k < n
      · exact Or.inl ⟨k, hkn, hkb, hnone⟩
      · have hkeq : k = n := by omega
        subst hkeq; right; simp only [hnone, Option.isSome_none, Bool.not_false]

/-- Validates `fullBlocks` blocks of `blockLen` (`= 2 ^ blockShift`) bytes in `src`. -/
@[expose] public def checkBlocksExpr {V L F retTy} (fDec : F [.u8, .u8] .u16)
    (src : V (.slice .u8)) (flags : V .u8) (fullBlocks : V .size)
    (blockShift : BitVec 32) (blockLen : Nat) : Expr V L F retTy .bool :=
  Expr.forWhile (size 0#64)
    (fun i => .var i <ₕ .var fullBlocks)
    (fun cont brk i =>
      letₕ sIdx := .var i <<ₕ u32 blockShift;
      letₕ mask := allValidMaskExpr fDec src sIdx flags blockLen;
      ifₕ (Builders.cmp .eq (Builders.bitAnd (.var mask) (u16 0x100#16)) (u16 0#16))
      thenₕ .jump brk (.const (t := .bool) false)
      elseₕ .jump cont (.var i +ₕ size 1#64))
    (fun _ => .const (t := .bool) true)

private theorem checkBlocksExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u8, .u8] .u16} {f₂ : F₂ [.u8, .u8] .u16}
    (hfDec : ⟨([.u8, .u8], .u16), f₁, f₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8} (hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv)
    {fb₁ : V₁ .size} {fb₂ : V₂ .size} (hfb : ⟨.size, fb₁, fb₂⟩ ∈ Gv)
    (blockShift : BitVec 32) (blockLen : Nat) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (checkBlocksExpr f₁ s₁ fl₁ fb₁ blockShift blockLen)
      (checkBlocksExpr f₂ s₂ fl₂ fb₂ blockShift blockLen) := by
  unfold checkBlocksExpr Expr.forWhile
  refine Expr.Wf.loop (.const _) fun _ _ _ _ _ _ => ?_
  refine .if_ (.binop _ (.var (.head _)) (.var (by hare_mem))) ?_
    (.jump (by hare_mem) (.const _))
  refine .let_ (.binop _ (.var (.head _)) (.const _)) fun _ _ =>
    .let_ (allValidMaskExpr_wf hfDec (by hare_mem) (.head _) (by hare_mem) blockLen) fun _ _ =>
    .if_ (.binop _ (.binop _ (.var (.head _)) (.const _)) (.const _))
      (.jump (by hare_mem) (.const _))
      (.jump (by hare_mem) (.binop _ (.var (by hare_mem)) (.const _)))

public theorem checkBlocksExpr_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} (decChar : UInt8 → Option UInt8)
    {src : SliceVal} {sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (flags : BitVec 8) (fullBlocks : BitVec 64)
    (blockShift : BitVec 32) (blockLen : Nat)
    (hDecSpec : ∀ c Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(decChar c).isSome →
        (∀ d, decChar c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c, ()⟩ m' Q' A')
    (hShift : blockShift.toNat < 64) (hMul : blockLen = 2 ^ blockShift.toNat)
    (hBound : fullBlocks.toNat * blockLen ≤ sbs.length)
    (hm : (sliceBytes src sbs ⋆ R) m)
    {Q : Post .bool} {Qret : Post retTy} {A : AbortPost}
    (hFalse : (∃ b < fullBlocks.toNat, ∃ k < blockLen,
        ∃ hk : b * blockLen + k < sbs.length, decChar sbs[b * blockLen + k] = none) → Q false m)
    (hTrue : (∀ b < fullBlocks.toNat, ∀ k < blockLen,
        ∃ hk : b * blockLen + k < sbs.length, (decChar sbs[b * blockLen + k]).isSome = true) →
      Q true m) :
    Expr.Wp [] Q Qret A
      (checkBlocksExpr (V := Val) fDec src flags fullBlocks blockShift blockLen) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hlt64 : sbs.length < 2 ^ 64 := hProps.2.1 ▸ src.len.isLt
  have hPos : 0 < blockLen := by rw [hMul]; exact Nat.two_pow_pos _
  unfold checkBlocksExpr
  dsimp only [Expr.forWhile]
  conv => whnf
  intro Inv hInd
  refine loop_inv_of_measure (st := .size)
    (fun i m' => m' = m ∧ i.toNat ≤ fullBlocks.toNat ∧
      (∀ b < i.toNat, ∀ k < blockLen, ∃ hk : b * blockLen + k < sbs.length,
        (decChar sbs[b * blockLen + k]).isSome = true))
    (fun i _ => fullBlocks.toNat - i.toNat) Inv ?_ (s0 := 0#64) (m0 := m)
    ⟨rfl, Nat.zero_le _, fun _ hb => absurd hb (Nat.not_lt_zero _)⟩
  intro i m' ⟨hmEq, hiLe, hpre⟩ hRec
  subst hmEq
  apply hInd i m'
  refine wp_if (wp_var_lt i fullBlocks m' ?_)
  constructor
  · intro hltBV
    have hi : i.toNat < fullBlocks.toNat := decide_eq_true_eq.mp hltBV
    have hMulBound : i.toNat * blockLen + blockLen ≤ sbs.length :=
      calc i.toNat * blockLen + blockLen = (i.toNat + 1) * blockLen :=
          (Nat.succ_mul i.toNat blockLen).symm
        _ ≤ fullBlocks.toNat * blockLen := Nat.mul_le_mul_right blockLen hi
        _ ≤ sbs.length := hBound
    have hsIdxNat : (i <<< blockShift.toNat).toNat = i.toNat * blockLen := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hMul]
      simp only [IntTy.width]
      rw [Nat.mod_eq_of_lt]; omega
    refine wp_let (wp_shlConst i blockShift hShift m' ?_)
    refine wp_let (allValidMaskExpr_wp decChar flags (i <<< blockShift.toNat) hDecSpec hm
      blockLen (by rw [hsIdxNat]; exact hMulBound) fun mask hMask => ?_)
    refine wp_if ?_
    dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, unwind]
    constructor
    · intro hbad
      rw [hMask] at hbad
      obtain ⟨k, hk, hkBound, hnone⟩ := hbad
      have hkb2 : i.toNat * blockLen + k < sbs.length := by omega
      have hnone' : decChar (sbs[i.toNat * blockLen + k]'hkb2) = none := by
        simpa only [hsIdxNat] using hnone
      exact hFalse ⟨i.toNat, hi, k, hk, hkb2, hnone'⟩
    · intro hgood
      have hAllBlk : ∀ k < blockLen, ∃ hkb : i.toNat * blockLen + k < sbs.length,
          (decChar (sbs[i.toNat * blockLen + k]'hkb)).isSome = true := by
        intro k hk
        have hnoneNot :
            ¬ ∃ k' < blockLen, ∃ hkb' : (i <<< blockShift.toNat).toNat + k' < sbs.length,
            decChar (sbs[(i <<< blockShift.toNat).toNat + k']'hkb') = none := by
          rw [← hMask]; simp only [hgood, Bool.false_eq_true, not_false_eq_true]
        have hkb : (i <<< blockShift.toNat).toNat + k < sbs.length := by rw [hsIdxNat]; omega
        have hkb2 : i.toNat * blockLen + k < sbs.length := by omega
        have hnot : decChar (sbs[(i <<< blockShift.toNat).toNat + k]'hkb) ≠ none := fun h =>
          hnoneNot ⟨k, hk, hkb, h⟩
        have hnot' : decChar (sbs[i.toNat * blockLen + k]'hkb2) ≠ none := by
          simpa only [hsIdxNat] using hnot
        refine ⟨hkb2, ?_⟩
        cases hdec : decChar (sbs[i.toNat * blockLen + k]'hkb2)
        · exact absurd hdec hnot'
        · rfl
      have hi1Nat : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide]
        simp only [IntTy.width]; rw [Nat.mod_eq_of_lt]; omega
      refine hRec (i + 1#64) m' ⟨rfl, by rw [hi1Nat]; omega, ?_⟩ (by omega)
      intro b hb k hk
      rw [hi1Nat] at hb
      by_cases hbi : b < i.toNat
      · exact hpre b hbi k hk
      · have rflb : b = i.toNat := by omega
        subst rflb; exact hAllBlk k hk
  · intro hgeBV
    have hge : fullBlocks.toNat ≤ i.toNat := by
      have := decide_eq_false_iff_not.mp hgeBV; omega
    have heq : i.toNat = fullBlocks.toNat := by omega
    dsimp only [Expr.Wp, unwind]
    exact hTrue (fun b hb => hpre b (by omega))

public theorem wp_const {retTy t : HareTy} {ρ : _} {Q : Post t} {Qret : Post retTy}
    {A : AbortPost} (v : Val t) (m : _root_.Mem 64) (hQ : Q v m) :
    Expr.Wp ρ Q Qret A (.const v) m := hQ

public theorem wp_var {retTy t : HareTy} {ρ : _} {Q : Post t} {Qret : Post retTy}
    {A : AbortPost} (v : Val t) (m : _root_.Mem 64) (hQ : Q v m) :
    Expr.Wp ρ Q Qret A (.var v) m := hQ

public theorem wp_cmpSize {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (op : HareCmp) (x k : Val .size) (m : _root_.Mem 64)
    (hQ : Q (HareCmp.evalBits false op x k) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp op (.var x) (size k)) m := by
  dsimp only [Expr.Wp, BinOp.wp]
  exact hQ

public theorem wp_andSize {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x k : Val .size) (m : _root_.Mem 64) (hQ : Q (x &&& k) m) :
    Expr.Wp ρ Q Qret A (Builders.bitAnd (.var x) (size k)) m := by
  dsimp only [Expr.Wp, BinOp.wp]
  exact hQ

public theorem wp_bitFlag {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (fl k : Val .u8) (m : _root_.Mem 64)
    (hQ : Q ((fl &&& k) != 0#8) m) :
    Expr.Wp ρ Q Qret A
      (Builders.cmp .ne (Builders.bitAnd (.var fl) (u8 k)) (u8 0#8)) m := by
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  exact hQ

private theorem wp_subSizeConst {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x k : Val .size) (m : _root_.Mem 64) (hQ : Q (x - k) m) :
    Expr.Wp ρ Q Qret A (.var x -ₕ size k) m := by
  dsimp only [Expr.Wp, BinOp.wp]
  exact hQ

public theorem wp_addSize {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x y : Val .size) (m : _root_.Mem 64) (hQ : Q (x + y) m) :
    Expr.Wp ρ Q Qret A (.var x +ₕ .var y) m := by
  dsimp only [Expr.Wp, BinOp.wp]
  exact hQ

public theorem wp_if_true {retTy t : HareTy} {ρ : _} {Q : Post t} {Qret : Post retTy}
    {A : AbortPost} {c : Bool} {bt bf : Expr Val Label FnSpec retTy t} {m : _root_.Mem 64}
    (hc : c = true) (h : Expr.Wp ρ Q Qret A bt m) :
    Expr.Wp ρ Q Qret A (ifₕ .var c thenₕ bt elseₕ bf) m :=
  ⟨fun _ => h, fun hf => by rw [hc] at hf; cases hf⟩

public theorem wp_if_false {retTy t : HareTy} {ρ : _} {Q : Post t} {Qret : Post retTy}
    {A : AbortPost} {c : Bool} {bt bf : Expr Val Label FnSpec retTy t} {m : _root_.Mem 64}
    (hc : c = false) (h : Expr.Wp ρ Q Qret A bf m) :
    Expr.Wp ρ Q Qret A (ifₕ .var c thenₕ bt elseₕ bf) m :=
  ⟨(fun ht => by rw [hc] at ht; cases ht), fun _ => h⟩

public theorem wp_hAnd_cmpU8 {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (a b k₁ k₂ : Val .u8) (m : _root_.Mem 64)
    (hQ : Q ((a == k₁) && (b == k₂)) m) :
    Expr.Wp ρ Q Qret A
      (hAnd (V := Val) (retTy := retTy)
        (Builders.cmp .eq (.var a) (u8 k₁)) (Builders.cmp .eq (.var b) (u8 k₂))) m := by
  unfold hAnd
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  constructor
  · intro ha; simp only [ha, Bool.true_and] at hQ ⊢; exact hQ
  · intro hna; simp only [hna, Bool.false_and] at hQ ⊢; exact hQ

public theorem wp_hAnd_vars {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (a b : Bool) (m : _root_.Mem 64) (hQ : Q (a && b) m) :
    Expr.Wp ρ Q Qret A (hAnd (V := Val) (retTy := retTy) (.var a) (.var b)) m := by
  unfold hAnd; constructor
  · intro ha; simp only [ha, Bool.true_and] at hQ ⊢; exact hQ
  · intro hna; simp only [hna, Bool.false_and] at hQ ⊢; exact hQ

public theorem wp_hOr_cmpSize3 {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (x k₁ k₂ k₃ : Val .size) (m : _root_.Mem 64)
    (hQ : Q ((x == k₁) || ((x == k₂) || (x == k₃))) m) :
    Expr.Wp ρ Q Qret A
      (hOr (V := Val) (retTy := retTy) (Builders.cmp .eq (.var x) (size k₁))
        (hOr (Builders.cmp .eq (.var x) (size k₂))
          (Builders.cmp .eq (.var x) (size k₃)))) m := by
  unfold hOr
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  constructor
  · intro h1; simp only [h1, Bool.true_or] at hQ ⊢; exact hQ
  · intro hn1
    simp only [hn1, Bool.false_or] at hQ
    constructor
    · intro h2; simp only [h2, Bool.true_or] at hQ ⊢; exact hQ
    · intro hn2; simp only [hn2, Bool.false_or] at hQ; exact hQ

private theorem bv64_and3_toNat (x : BitVec 64) : (x &&& 3#64).toNat = x.toNat % 4 := by
  rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 2 : Nat) = 4 by decide]

private theorem bv64_and7_toNat (x : BitVec 64) : (x &&& 7#64).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 3 : Nat) = 8 by decide]

public theorem bv64_shr2_toNat (x : BitVec 64) : (x >>> (2#32).toNat).toNat = x.toNat / 4 := by
  rw [BitVec.toNat_ushiftRight, show (2#32 : BitVec 32).toNat = 2 by decide]
  change x.toNat >>> 2 = x.toNat / 4
  rw [Nat.shiftRight_eq_div_pow, show (2 ^ 2 : Nat) = 4 by decide]

public theorem bv64_shr3_toNat (x : BitVec 64) : (x >>> (3#32).toNat).toNat = x.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, show (3#32 : BitVec 32).toNat = 3 by decide]
  change x.toNat >>> 3 = x.toNat / 8
  rw [Nat.shiftRight_eq_div_pow, show (2 ^ 3 : Nat) = 8 by decide]

/-- Strict RFC 4648 Base64 validation + byte-count core (`(src, flags) -> .size`), returning
`0xffffffffffffffff#64` if invalid, else decoded output length (`< 2^63`). -/
@[expose] public def b64ValidateCountBody {V L F retTy} (fDec : F [.u8, .u8] .u16)
    (src : V (.slice .u8)) (flags : V .u8) : Expr V L F retTy .size :=
  letₕ len := .sliceLen (.var src);
  ifₕ (Builders.cmp .eq (.var len) (size 0#64)) thenₕ size 0#64
  elseₕ
    letₕ usePad := Builders.cmp .ne (Builders.bitAnd (.var flags) (u8 2#8)) (u8 0#8);
    letₕ r4 := Builders.bitAnd (.var len) (size 3#64);
    letₕ badLen := ifₕ .var usePad
      thenₕ Builders.cmp .ne (.var r4) (size 0#64)
      elseₕ Builders.cmp .eq (.var r4) (size 1#64);
    ifₕ .var badLen thenₕ size 0xffffffffffffffff#64
    elseₕ
      letₕ q := .var len >>ₕ u32 2#32;
      letₕ fullBlocks := ifₕ .var usePad thenₕ (.var q -ₕ size 1#64) elseₕ .var q;
      letₕ fullOut := (.var fullBlocks <<ₕ u32 1#32) +ₕ .var fullBlocks;
      letₕ allOk := checkBlocksExpr fDec src flags fullBlocks 2#32 4;
      ifₕ .var allOk thenₕ
        letₕ base := .var fullBlocks <<ₕ u32 2#32;
        letₕ nc := ifₕ .var usePad thenₕ
          letₕ a2 := .sliceIndex (.var src) (.var base +ₕ size 2#64);
          letₕ a3 := .sliceIndex (.var src) (.var base +ₕ size 3#64);
          ifₕ hAnd (Builders.cmp .eq (.var a2) (u8 61#8))
            (Builders.cmp .eq (.var a3) (u8 61#8)) thenₕ size 2#64
          elseₕ ifₕ (Builders.cmp .eq (.var a3) (u8 61#8)) thenₕ size 3#64
          elseₕ size 4#64
        elseₕ .var r4;
        ifₕ (Builders.cmp .eq (.var nc) (size 0#64)) thenₕ .var fullOut
        elseₕ
          letₕ pm := ifₕ (Builders.cmp .eq (.var nc) (size 2#64)) thenₕ size 0x0f#64
            elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 3#64)) thenₕ size 0x03#64
            elseₕ size 0#64;
          letₕ okRet := .var fullOut +ₕ (.var nc -ₕ size 1#64);
          tailCharsCheckExpr fDec src base flags nc pm okRet
      elseₕ size 0xffffffffffffffff#64

public theorem b64ValidateCountBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u8, .u8] .u16} {f₂ : F₂ [.u8, .u8] .u16}
    (hfDec : ⟨([.u8, .u8], .u16), f₁, f₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8} (hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (b64ValidateCountBody f₁ s₁ fl₁) (b64ValidateCountBody f₂ s₂ fl₂) := by
  unfold b64ValidateCountBody
  refine .let_ (.sliceLen (.var hs)) fun _ _ =>
    .if_ (.binop _ (.var (.head _)) (.const _)) (.const _) ?_
  refine .let_ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (.if_ (.var (by hare_mem)) (.binop _ (.var (.head _)) (.const _))
      (.binop _ (.var (.head _)) (.const _))) fun _ _ =>
    .if_ (.var (.head _)) (.const _) ?_
  refine .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (.if_ (.var (by hare_mem)) (.binop _ (.var (.head _)) (.const _)) (.var (.head _)))
      fun _ _ =>
    .let_ (.binop _ (.binop _ (.var (.head _)) (.const _)) (.var (.head _))) fun _ _ =>
    .let_ (checkBlocksExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 2#32 4)
      fun _ _ =>
    .if_ (.var (.head _)) ?_ (.const _)
  refine .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (.if_ (.var (by hare_mem)) ?_ (.var (by hare_mem))) fun _ _ =>
    .if_ (.binop _ (.var (.head _)) (.const _)) (.var (by hare_mem))
      (.let_ (.if_ (.binop _ (.var (.head _)) (.const _)) (.const _)
        (.if_ (.binop _ (.var (.head _)) (.const _)) (.const _) (.const _))) fun _ _ =>
       .let_ (.binop _ (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
       tailCharsCheckExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem)
         (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.head _))
  exact .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
      fun _ _ =>
    .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
      fun _ _ =>
    .if_ (hAnd_wf (.binop _ (.var (by hare_mem)) (.const _))
        (.binop _ (.var (.head _)) (.const _))) (.const _)
      (.if_ (.binop _ (.var (.head _)) (.const _)) (.const _) (.const _))

/-- Strict RFC 4648 Base32 validation + byte-count core (`(src, flags) -> .size`), returning
`0xffffffffffffffff#64` if invalid, else decoded output length (`< 2^63`). -/
@[expose] public def b32ValidateCountBody {V L F retTy} (fDec : F [.u8, .u8] .u16)
    (src : V (.slice .u8)) (flags : V .u8) : Expr V L F retTy .size :=
  letₕ len := .sliceLen (.var src);
  ifₕ (Builders.cmp .eq (.var len) (size 0#64)) thenₕ size 0#64
  elseₕ
    letₕ usePad := Builders.cmp .ne (Builders.bitAnd (.var flags) (u8 2#8)) (u8 0#8);
    letₕ r8 := Builders.bitAnd (.var len) (size 7#64);
    letₕ badLen := ifₕ .var usePad
      thenₕ Builders.cmp .ne (.var r8) (size 0#64)
      elseₕ hOr (Builders.cmp .eq (.var r8) (size 1#64))
        (hOr (Builders.cmp .eq (.var r8) (size 3#64))
          (Builders.cmp .eq (.var r8) (size 6#64)));
    ifₕ .var badLen thenₕ size 0xffffffffffffffff#64
    elseₕ
      letₕ q := .var len >>ₕ u32 3#32;
      letₕ fullBlocks := ifₕ .var usePad thenₕ (.var q -ₕ size 1#64) elseₕ .var q;
      letₕ fullOut := (.var fullBlocks <<ₕ u32 2#32) +ₕ .var fullBlocks;
      letₕ allOk := checkBlocksExpr fDec src flags fullBlocks 3#32 8;
      ifₕ .var allOk thenₕ
        letₕ base := .var fullBlocks <<ₕ u32 3#32;
        letₕ nc := ifₕ .var usePad thenₕ
          letₕ a2 := .sliceIndex (.var src) (.var base +ₕ size 2#64);
          letₕ a3 := .sliceIndex (.var src) (.var base +ₕ size 3#64);
          letₕ a4 := .sliceIndex (.var src) (.var base +ₕ size 4#64);
          letₕ a5 := .sliceIndex (.var src) (.var base +ₕ size 5#64);
          letₕ a6 := .sliceIndex (.var src) (.var base +ₕ size 6#64);
          letₕ a7 := .sliceIndex (.var src) (.var base +ₕ size 7#64);
          letₕ eq23 := hAnd (Builders.cmp .eq (.var a2) (u8 61#8))
            (Builders.cmp .eq (.var a3) (u8 61#8));
          letₕ eq4 := Builders.cmp .eq (.var a4) (u8 61#8);
          letₕ eq56 := hAnd (Builders.cmp .eq (.var a5) (u8 61#8))
            (Builders.cmp .eq (.var a6) (u8 61#8));
          letₕ eq7 := Builders.cmp .eq (.var a7) (u8 61#8);
          ifₕ hAnd (.var eq56) (.var eq7) thenₕ
            ifₕ hAnd (.var eq23) (.var eq4) thenₕ size 2#64
            elseₕ ifₕ .var eq4 thenₕ size 4#64
            elseₕ size 5#64
          elseₕ ifₕ .var eq7 thenₕ size 7#64
          elseₕ size 8#64
        elseₕ .var r8;
        ifₕ (Builders.cmp .eq (.var nc) (size 0#64)) thenₕ .var fullOut
        elseₕ
          letₕ pm := ifₕ (Builders.cmp .eq (.var nc) (size 2#64)) thenₕ size 3#64
            elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 4#64)) thenₕ size 15#64
            elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 5#64)) thenₕ size 1#64
            elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 7#64)) thenₕ size 7#64
            elseₕ size 0#64;
          letₕ outTail := ((.var nc <<ₕ u32 2#32) +ₕ .var nc) >>ₕ u32 3#32;
          letₕ okRet := .var fullOut +ₕ .var outTail;
          tailCharsCheckExpr fDec src base flags nc pm okRet
      elseₕ size 0xffffffffffffffff#64

public theorem b32ValidateCountBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u8, .u8] .u16} {f₂ : F₂ [.u8, .u8] .u16}
    (hfDec : ⟨([.u8, .u8], .u16), f₁, f₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8} (hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (b32ValidateCountBody f₁ s₁ fl₁) (b32ValidateCountBody f₂ s₂ fl₂) := by
  unfold b32ValidateCountBody
  refine .let_ (.sliceLen (.var hs)) fun _ _ =>
    .if_ (.binop _ (.var (.head _)) (.const _)) (.const _) ?_
  refine .let_ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (.if_ (.var (by hare_mem)) (.binop _ (.var (.head _)) (.const _))
      (hOr_wf (.binop _ (.var (.head _)) (.const _))
        (hOr_wf (.binop _ (.var (.head _)) (.const _))
          (.binop _ (.var (.head _)) (.const _))))) fun _ _ =>
    .if_ (.var (.head _)) (.const _) ?_
  refine .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (.if_ (.var (by hare_mem)) (.binop _ (.var (.head _)) (.const _)) (.var (.head _)))
      fun _ _ =>
    .let_ (.binop _ (.binop _ (.var (.head _)) (.const _)) (.var (.head _))) fun _ _ =>
    .let_ (checkBlocksExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) 3#32 8)
      fun _ _ =>
    .if_ (.var (.head _)) ?_ (.const _)
  refine .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (.if_ (.var (by hare_mem)) ?_ (.var (by hare_mem))) fun _ _ =>
    .if_ (.binop _ (.var (.head _)) (.const _)) (.var (by hare_mem))
      (.let_ (.if_ (.binop _ (.var (.head _)) (.const _)) (.const _)
        (.if_ (.binop _ (.var (.head _)) (.const _)) (.const _)
          (.if_ (.binop _ (.var (.head _)) (.const _)) (.const _)
            (.if_ (.binop _ (.var (.head _)) (.const _)) (.const _) (.const _))))) fun _ _ =>
       .let_ (.binop _ (.binop _ (.binop _ (.var (by hare_mem)) (.const _))
         (.var (by hare_mem))) (.const _)) fun _ _ =>
       .let_ (.binop _ (.var (by hare_mem)) (.var (.head _))) fun _ _ =>
       tailCharsCheckExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem)
         (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (.head _))
  exact .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
      fun _ _ =>
    .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
      fun _ _ =>
    .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
      fun _ _ =>
    .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
      fun _ _ =>
    .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
      fun _ _ =>
    .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
      fun _ _ =>
    .let_ (hAnd_wf (.binop _ (.var (by hare_mem)) (.const _))
        (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (hAnd_wf (.binop _ (.var (by hare_mem)) (.const _))
        (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .if_ (hAnd_wf (.var (by hare_mem)) (.var (.head _)))
      (.if_ (hAnd_wf (.var (by hare_mem)) (.var (by hare_mem))) (.const _)
        (.if_ (.var (by hare_mem)) (.const _) (.const _)))
      (.if_ (.var (.head _)) (.const _) (.const _))

private theorem wp_badLen_b64 {retTy : HareTy} {ρ : _} {Q : Post .bool} {Qret : Post retTy}
    {A : AbortPost} (usePad : Bool) (r4 : BitVec 64) (m : _root_.Mem 64)
    (hQ : Q (if usePad then (r4 != 0#64) else (r4 == 1#64)) m) :
    Expr.Wp ρ Q Qret A
      (ifₕ .var usePad thenₕ Builders.cmp .ne (.var r4) (size 0#64)
        elseₕ Builders.cmp .eq (.var r4) (size 1#64)) m := by
  cases usePad <;> dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  · exact ⟨fun h => False.elim (by cases h),
      fun _ => by simp only [Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ⟩
  · exact ⟨fun _ => by simp only [↓reduceIte] at hQ; exact hQ, fun h => False.elim (by cases h)⟩

public theorem wp_fullBlocks {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (usePad : Bool) (q : BitVec 64) (m : _root_.Mem 64)
    (hQ : Q (if usePad then q - 1#64 else q) m) :
    Expr.Wp ρ Q Qret A
      (ifₕ .var usePad thenₕ (.var q -ₕ size 1#64) elseₕ .var q) m := by
  cases usePad <;> dsimp only [Expr.Wp, BinOp.wp]
  · exact ⟨fun h => False.elim (by cases h),
      fun _ => by simp only [Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ⟩
  · exact ⟨fun _ => by simp only [↓reduceIte] at hQ; exact hQ, fun h => False.elim (by cases h)⟩

private theorem wp_mul3_size {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x : Val .size) (m : _root_.Mem 64)
    (hQ : Q ((x <<< (1#32).toNat) + x) m) :
    Expr.Wp ρ Q Qret A ((.var x <<ₕ u32 1#32) +ₕ .var x) m := by
  refine wp_shlConst x 1#32 (by decide) m ?_
  dsimp only [Expr.Wp, BinOp.wp]
  exact hQ

public theorem wp_mul5_size {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x : Val .size) (m : _root_.Mem 64)
    (hQ : Q ((x <<< (2#32).toNat) + x) m) :
    Expr.Wp ρ Q Qret A ((.var x <<ₕ u32 2#32) +ₕ .var x) m := by
  refine wp_shlConst x 2#32 (by decide) m ?_
  dsimp only [Expr.Wp, BinOp.wp]
  exact hQ

private theorem wp_pm_b64 {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (nc : BitVec 64) (m : _root_.Mem 64)
    (hQ : Q (if nc == 2#64 then 0x0f#64 else if nc == 3#64 then 0x03#64 else 0#64) m) :
    Expr.Wp ρ Q Qret A
      (ifₕ (Builders.cmp .eq (.var nc) (size 2#64)) thenₕ size 0x0f#64
        elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 3#64)) thenₕ size 0x03#64
        elseₕ size 0#64) m := by
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  constructor
  · intro h2; simp only [h2, ↓reduceIte] at hQ ⊢; exact hQ
  · intro hn2
    simp only [hn2, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
    constructor
    · intro h3; simp only [h3, ↓reduceIte] at hQ ⊢; exact hQ
    · intro hn3; simp only [hn3, Bool.false_eq_true, ↓reduceIte] at hQ ⊢; exact hQ

private theorem wp_okRet_b64 {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (fullOut nc : BitVec 64) (m : _root_.Mem 64)
    (hQ : Q (fullOut + (nc - 1#64)) m) :
    Expr.Wp ρ Q Qret A (.var fullOut +ₕ (.var nc -ₕ size 1#64)) m := by
  dsimp only [Expr.Wp, BinOp.wp]; exact hQ

public theorem list_drop_eq_cons {α : Type _} :
    ∀ (k : Nat) (l : List α) (hk : k < l.length),
      l.drop k = l[k]'hk :: l.drop (k + 1)
  | 0, _ :: _, _ => rfl
  | k + 1, _ :: xs, hk =>
      list_drop_eq_cons k xs (by simp only [List.length_cons] at hk; omega)

public theorem u8_toBV_beq (x y : UInt8) : (x.toBitVec == y.toBitVec) = (x == y) := by
  cases x; cases y; rfl

public theorem b64DecodeBytes_badLen (isUrl usePad : Bool) :
    ∀ bs : List UInt8, bs ≠ [] →
    (if usePad then bs.length % 4 ≠ 0 else bs.length % 4 = 1) →
    b64DecodeBytes isUrl usePad bs = none
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by cases usePad <;> rfl
  | [_, _], _, hBad => by
    cases usePad
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hBad
      omega
    · dsimp only [b64DecodeBytes]; simp only [↓reduceIte]
  | [_, _, _], _, hBad => by
    cases usePad
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hBad
      omega
    · dsimp only [b64DecodeBytes]; simp only [↓reduceIte]
  | a0 :: a1 :: a2 :: a3 :: rest, _, hBad => by
    cases hP : usePad
    · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hBad
      have hneR : rest ≠ [] := by
        intro h; subst h; simp only [List.length_cons, List.length_nil] at hBad; omega
      have ih := b64DecodeBytes_badLen isUrl false rest hneR
        (by simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hBad ⊢; omega)
      dsimp only [b64DecodeBytes]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih]
      cases b64DecodeChar isUrl a0 with
      | none => rfl
      | some _ => cases b64DecodeChar isUrl a1 with
        | none => rfl
        | some _ => cases b64DecodeChar isUrl a2 with
          | none => rfl
          | some _ => cases b64DecodeChar isUrl a3 <;> rfl
    · simp only [hP, ↓reduceIte] at hBad
      have hneR : rest ≠ [] := by
        intro h; subst h; simp only [List.length_cons, List.length_nil] at hBad; omega
      have hEmp : rest.isEmpty = false := List.isEmpty_eq_false_iff.mpr hneR
      have ih := b64DecodeBytes_badLen isUrl true rest hneR
        (by simp only [↓reduceIte, List.length_cons] at hBad ⊢; omega)
      dsimp only [b64DecodeBytes]
      simp only [Bool.and_true, hEmp, Bool.false_eq_true, ↓reduceIte, ih]
      cases b64DecodeChar isUrl a0 with
      | none => rfl
      | some _ => cases b64DecodeChar isUrl a1 with
        | none => rfl
        | some _ => cases b64DecodeChar isUrl a2 with
          | none => rfl
          | some _ => cases b64DecodeChar isUrl a3 <;> rfl

private theorem b64Tail2_spec (isUrl usePad : Bool) (c0 c1 : UInt8) (t : List UInt8)
    (ht : if usePad then t = [c0, c1, 61, 61] else t = [c0, c1]) :
    ((b64DecodeChar isUrl c0 = none ∨ b64DecodeChar isUrl c1 = none) →
      b64DecodeBytes isUrl usePad t = none) ∧
    (∀ d0 d1, b64DecodeChar isUrl c0 = some d0 → b64DecodeChar isUrl c1 = some d1 →
      (d1.toNat % 16 ≠ 0 → b64DecodeBytes isUrl usePad t = none) ∧
      (d1.toNat % 16 = 0 → ∃ bs, b64DecodeBytes isUrl usePad t = some bs ∧ bs.length = 1)) := by
  cases usePad
  · simp only [Bool.false_eq_true, ↓reduceIte] at ht; subst ht
    constructor
    · rintro (h0 | h1)
      · dsimp only [b64DecodeBytes]; simp only [Bool.false_eq_true, ↓reduceIte, h0]
      · cases h0 : b64DecodeChar isUrl c0 <;>
          dsimp only [b64DecodeBytes] <;> simp only [Bool.false_eq_true, ↓reduceIte, h0, h1]
    · intro d0 d1 h0 h1
      dsimp only [b64DecodeBytes]
      simp only [Bool.false_eq_true, ↓reduceIte, h0, h1]
      constructor
      · intro hne
        have hne' : (d1.toNat % 16 == 0) = false := beq_false_of_ne hne
        simp only [hne', Bool.false_eq_true, ↓reduceIte]
      · intro hz; simp only [hz, beq_self_eq_true, ↓reduceIte]
        exact ⟨_, rfl, rfl⟩
  · simp only [↓reduceIte] at ht; subst ht
    constructor
    · rintro (h0 | h1)
      · dsimp only [b64DecodeBytes]
        simp only [List.isEmpty_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte, h0]
      · cases h0 : b64DecodeChar isUrl c0 <;> dsimp only [b64DecodeBytes] <;>
          simp only [List.isEmpty_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte, h0, h1]
    · intro d0 d1 h0 h1
      dsimp only [b64DecodeBytes]
      simp only [List.isEmpty_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte, h0, h1]
      constructor
      · intro hne
        have hne' : (d1.toNat % 16 == 0) = false := beq_false_of_ne hne
        simp only [hne', Bool.false_eq_true, ↓reduceIte]
      · intro hz; simp only [hz, beq_self_eq_true, ↓reduceIte]
        exact ⟨_, rfl, rfl⟩

private theorem b64Tail3_spec (isUrl usePad : Bool) (c0 c1 c2 : UInt8) (t : List UInt8)
    (ht : if usePad then t = [c0, c1, c2, 61] else t = [c0, c1, c2])
    (hne2 : usePad = true → c2 ≠ 61) :
    ((b64DecodeChar isUrl c0 = none ∨ b64DecodeChar isUrl c1 = none ∨
        b64DecodeChar isUrl c2 = none) →
      b64DecodeBytes isUrl usePad t = none) ∧
    (∀ d0 d1 d2, b64DecodeChar isUrl c0 = some d0 → b64DecodeChar isUrl c1 = some d1 →
      b64DecodeChar isUrl c2 = some d2 →
      (d2.toNat % 4 ≠ 0 → b64DecodeBytes isUrl usePad t = none) ∧
      (d2.toNat % 4 = 0 → ∃ bs, b64DecodeBytes isUrl usePad t = some bs ∧ bs.length = 2)) := by
  cases usePad
  · simp only [Bool.false_eq_true, ↓reduceIte] at ht; subst ht
    constructor
    · rintro (h0 | h1 | h2)
      · dsimp only [b64DecodeBytes]; simp only [Bool.false_eq_true, ↓reduceIte, h0]
      · cases h0 : b64DecodeChar isUrl c0 <;>
          dsimp only [b64DecodeBytes] <;> simp only [Bool.false_eq_true, ↓reduceIte, h0, h1]
      · cases h0 : b64DecodeChar isUrl c0 <;> cases h1 : b64DecodeChar isUrl c1 <;>
          dsimp only [b64DecodeBytes] <;> simp only [Bool.false_eq_true, ↓reduceIte, h0, h1, h2]
    · intro d0 d1 d2 h0 h1 h2
      dsimp only [b64DecodeBytes]
      simp only [Bool.false_eq_true, ↓reduceIte, h0, h1, h2]
      constructor
      · intro hne
        have hne' : (d2.toNat % 4 == 0) = false := beq_false_of_ne hne
        simp only [hne', Bool.false_eq_true, ↓reduceIte]
      · intro hz; simp only [hz, beq_self_eq_true, ↓reduceIte]
        exact ⟨_, rfl, rfl⟩
  · simp only [↓reduceIte] at ht; subst ht
    have hc2 : (c2 == 61) = false := beq_false_of_ne (hne2 rfl)
    have hnc2 : (c2 != 61) = true := bne_iff_ne.mpr (hne2 rfl)
    constructor
    · rintro (h0 | h1 | h2)
      · dsimp only [b64DecodeBytes]
        simp only [List.isEmpty_nil, Bool.and_true, hc2, hnc2, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte, h0]
      · cases h0 : b64DecodeChar isUrl c0 <;> dsimp only [b64DecodeBytes] <;>
          simp only [List.isEmpty_nil, Bool.and_true, hc2, hnc2, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte, h0, h1]
      · cases h0 : b64DecodeChar isUrl c0 <;> cases h1 : b64DecodeChar isUrl c1 <;>
          dsimp only [b64DecodeBytes] <;>
          simp only [List.isEmpty_nil, Bool.and_true, hc2, hnc2, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte, h0, h1, h2]
    · intro d0 d1 d2 h0 h1 h2
      dsimp only [b64DecodeBytes]
      simp only [List.isEmpty_nil, hnc2, Bool.and_true, hc2,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, h0, h1, h2]
      constructor
      · intro hne
        have hne' : (d2.toNat % 4 == 0) = false := beq_false_of_ne hne
        simp only [hne', Bool.false_eq_true, ↓reduceIte]
      · intro hz; simp only [hz, beq_self_eq_true, ↓reduceIte]
        exact ⟨_, rfl, rfl⟩

public theorem bit64_and_mask_eq_zero {d : UInt8} {mask : Nat}
    (hm : mask = 0 ∨ mask = 1 ∨ mask = 3 ∨ mask = 7 ∨ mask = 15) :
    ((BitVec.ofNat 64 d.toNat &&& BitVec.ofNat 64 mask) = 0#64) ↔
      d.toNat % (mask + 1) = 0 := by
  constructor
  · intro heq
    by_cases hnz : d.toNat % (mask + 1) = 0
    · exact hnz
    · exact absurd heq ((bit64_and_mask_ne_zero hm).mpr hnz)
  · intro hz
    by_cases heq : BitVec.ofNat 64 d.toNat &&& BitVec.ofNat 64 mask = 0#64
    · exact heq
    · exact absurd hz ((bit64_and_mask_ne_zero hm).mp heq)

private theorem b64Tail4_spec (isUrl : Bool) (c0 c1 c2 c3 : UInt8) (hne3 : c3 ≠ 61) :
    ((b64DecodeChar isUrl c0 = none ∨ b64DecodeChar isUrl c1 = none ∨
        b64DecodeChar isUrl c2 = none ∨ b64DecodeChar isUrl c3 = none) →
      b64DecodeBytes isUrl true [c0, c1, c2, c3] = none) ∧
    (∀ d0 d1 d2 d3, b64DecodeChar isUrl c0 = some d0 → b64DecodeChar isUrl c1 = some d1 →
      b64DecodeChar isUrl c2 = some d2 → b64DecodeChar isUrl c3 = some d3 →
      ∃ bs, b64DecodeBytes isUrl true [c0, c1, c2, c3] = some bs ∧ bs.length = 3) := by
  have hc3 : (c3 == 61) = false := beq_false_of_ne hne3
  constructor
  · rintro (h0 | h1 | h2 | h3)
    · dsimp only [b64DecodeBytes]
      simp only [List.isEmpty_nil, Bool.and_true, hc3, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, h0]
    · cases h0 : b64DecodeChar isUrl c0 <;> dsimp only [b64DecodeBytes] <;>
        simp only [List.isEmpty_nil, Bool.and_true, hc3, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, h0, h1]
    · cases h0 : b64DecodeChar isUrl c0 <;> cases h1 : b64DecodeChar isUrl c1 <;>
        dsimp only [b64DecodeBytes] <;>
        simp only [List.isEmpty_nil, Bool.and_true, hc3, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, h0, h1, h2]
    · cases h0 : b64DecodeChar isUrl c0 <;> cases h1 : b64DecodeChar isUrl c1 <;>
        cases h2 : b64DecodeChar isUrl c2 <;> dsimp only [b64DecodeBytes] <;>
        simp only [List.isEmpty_nil, Bool.and_true, hc3, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, h0, h1, h2, h3]
  · intro d0 d1 d2 d3 h0 h1 h2 h3
    dsimp only [b64DecodeBytes]
    simp only [List.isEmpty_nil, Bool.and_true, hc3, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, h0, h1, h2, h3]
    exact ⟨_, rfl, rfl⟩

private theorem wp_nc_b64 {retTy : HareTy} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} {src : SliceVal} {sbs : List UInt8} {R : _root_.Mem 64 → Prop}
    {m : _root_.Mem 64} (usePad : Bool) (base r4 : BitVec 64)
    (hBound : usePad = true → base.toNat + 4 ≤ sbs.length)
    (hm : (sliceBytes src sbs ⋆ R) m)
    (hQ : Q (if usePad then
        let a2 := sbs.getD (base.toNat + 2) 0
        let a3 := sbs.getD (base.toNat + 3) 0
        if a2.toBitVec == 61#8 && a3.toBitVec == 61#8 then 2#64
        else if a3.toBitVec == 61#8 then 3#64 else 4#64
      else r4) m) :
    Expr.Wp [] Q Qret A
      (ifₕ .var usePad thenₕ
        letₕ a2 := .sliceIndex (.var src) (.var base +ₕ size 2#64);
        letₕ a3 := .sliceIndex (.var src) (.var base +ₕ size 3#64);
        ifₕ hAnd (Builders.cmp .eq (.var a2) (u8 61#8))
          (Builders.cmp .eq (.var a3) (u8 61#8)) thenₕ size 2#64
        elseₕ ifₕ (Builders.cmp .eq (.var a3) (u8 61#8)) thenₕ size 3#64
        elseₕ size 4#64
      elseₕ .var r4) m := by
  by_cases hP : usePad = true
  · have hb : base.toNat + 4 ≤ sbs.length := hBound hP
    have hProps := sliceBytes_props_of_sep hm
    have hlt64 : sbs.length < 2 ^ 64 := hProps.2.1 ▸ src.len.isLt
    have h2 : (2#64 : BitVec 64).toNat = 2 := by decide
    have h3 : (3#64 : BitVec 64).toNat = 3 := by decide
    have hidx2 : base.toNat + (2#64 : BitVec 64).toNat < sbs.length := by rw [h2]; omega
    have hidx3 : base.toNat + (3#64 : BitVec 64).toNat < sbs.length := by rw [h3]; omega
    have ha2 : sbs[base.toNat + 2]?.getD 0 =
        sbs[base.toNat + (2#64 : BitVec 64).toNat]'hidx2 := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1
    have ha3 : sbs[base.toNat + 3]?.getD 0 =
        sbs[base.toNat + (3#64 : BitVec 64).toNat]'hidx3 := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1
    refine wp_if_true hP ?_
    refine wp_let (wp_sliceIndex_off base 2#64 hidx2 hm ?_)
    refine wp_let (wp_sliceIndex_off base 3#64 hidx3 hm ?_)
    refine wp_if (wp_hAnd_cmpU8 _ _ 61#8 61#8 m ?_)
    simp only [hP, ↓reduceIte, List.getD, ha2, ha3] at hQ
    constructor
    · intro h22
      refine wp_const (t := .size) 2#64 m ?_
      simp only [h22, ↓reduceIte] at hQ; exact hQ
    · intro hn22
      refine wp_if ?_
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
      constructor
      · intro h3_
        rw [hn22] at hQ
        simp only [Bool.false_eq_true, ↓reduceIte, h3_] at hQ; exact hQ
      · intro hn3
        rw [hn22] at hQ
        simp only [Bool.false_eq_true, ↓reduceIte, hn3] at hQ; exact hQ
  · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
    refine wp_if_false hPf (wp_var (t := .size) r4 m ?_)
    simpa only [hPf, Bool.false_eq_true, ↓reduceIte] using hQ

private theorem b64Validate_raw_tail_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} {src : SliceVal} {sbs pref : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (flags : BitVec 8) (isUrl : Bool) (r4BV fbBV fOutBV baseBV : BitVec 64)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(b64DecodeChar isUrl c).isSome →
        (∀ d, b64DecodeChar isUrl c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c, ()⟩ m' Q' A')
    (hm : (sliceBytes src sbs ⋆ R) m) (hlt64 : sbs.length < 2 ^ 64)
    (hOkLen : sbs.length % 4 ≠ 1) (hr4 : r4BV.toNat = sbs.length % 4)
    (hfbNat : fbBV.toNat = sbs.length / 4) (hfOutNat : fOutBV.toNat = 3 * fbBV.toNat)
    (hBaseNat : baseBV.toNat = 4 * fbBV.toNat) (hPrefLen : pref.length = 3 * fbBV.toNat)
    (hSp' : ∀ outOpt, b64DecodeBytes isUrl false (sbs.drop (4 * fbBV.toNat)) = outOpt →
      b64DecodeBytes isUrl false sbs = match outOpt with
        | some suf => some (pref ++ suf) | none => none)
    {Q : Post .size} {Qret : Post retTy} {A : AbortPost}
    (hNone : b64DecodeBytes isUrl false sbs = none → Q 0xffffffffffffffff#64 m)
    (hSome : ∀ out, b64DecodeBytes isUrl false sbs = some out →
      out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m) :
    Expr.Wp [] Q Qret A
      (ifₕ (Builders.cmp .eq (.var (V := Val) (t := .size) r4BV) (size 0#64))
        thenₕ .var fOutBV
        elseₕ
          letₕ pm := ifₕ (Builders.cmp .eq (.var r4BV) (size 2#64)) thenₕ size 0x0f#64
            elseₕ ifₕ (Builders.cmp .eq (.var r4BV) (size 3#64)) thenₕ size 0x03#64
            elseₕ size 0#64;
          letₕ okRet := .var fOutBV +ₕ (.var r4BV -ₕ size 1#64);
          tailCharsCheckExpr fDec src baseBV flags r4BV pm okRet) m := by
  have hPf : (false : Bool) = false := rfl
  have hr4Mod : sbs.length % 4 = 0 ∨ sbs.length % 4 = 2 ∨ sbs.length % 4 = 3 := by omega
  refine wp_if (wp_cmpSize .eq r4BV 0#64 m ?_)
  rcases hr4Mod with hm0 | hm2 | hm3
  · have hr0 : r4BV = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr4, hm0]; rfl)
    have heq0 : HareCmp.evalBits false HareCmp.eq r4BV 0#64 = true := by
      rw [hr0]; decide
    constructor
    · intro _
      refine wp_var (t := .size) fOutBV m ?_
      have hDrop0 : sbs.drop (4 * fbBV.toNat) = [] := by
        rw [← hBaseNat]; exact List.drop_eq_nil_of_le (by rw [hBaseNat, hfbNat]; omega)
      have hOut := hSp' (some []) (by rw [hDrop0]; rfl)
      simp only [List.append_nil] at hOut
      have hLenEq : pref.length = fOutBV.toNat := by rw [hPrefLen, hfOutNat]
      have hLeSbs : pref.length ≤ sbs.length := by omega
      have hBV : BitVec.ofNat 64 pref.length = fOutBV :=
        BitVec.eq_of_toNat_eq
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hLenEq])
      exact hBV ▸ hSome pref hOut hLeSbs
    · intro h; exact absurd h (by rw [heq0]; decide)
  · have hr2 : r4BV = 2#64 := BitVec.eq_of_toNat_eq (by rw [hr4, hm2]; rfl)
    have hne0 : HareCmp.evalBits false HareCmp.eq r4BV 0#64 = false := by
      rw [hr2]; decide
    constructor
    · intro h; exact absurd h (by rw [hne0]; decide)
    · intro _
      refine wp_let (wp_pm_b64 r4BV m ?_)
      refine wp_let (wp_okRet_b64 fOutBV r4BV m ?_)
      let pmBV := if r4BV == 2#64 then 0x0f#64 else if r4BV == 3#64 then 0x03#64 else 0#64
      let okBV := fOutBV + (r4BV - 1#64)
      have hBaseLen : baseBV.toNat + 2 = sbs.length := by rw [hBaseNat, hfbNat]; omega
      have hDrop2 : sbs.drop (4 * fbBV.toNat) =
          [sbs[baseBV.toNat]'(by omega), sbs[baseBV.toNat + 1]'(by omega)] := by
        rw [← hBaseNat]
        rw [list_drop_eq_cons baseBV.toNat sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 1) sbs (by omega),
          List.drop_eq_nil_of_le (by omega)]
      let c0 := sbs[baseBV.toNat]'(by omega)
      let c1 := sbs[baseBV.toNat + 1]'(by omega)
      refine tailCharsCheckExpr_wp (b64DecodeChar isUrl) flags baseBV r4BV pmBV okBV
        hDecSpec (by rw [hr2]; decide) (by rw [hr2]; decide)
        (by rw [hr2, show (2#64 : BitVec 64).toNat = 2 by decide]; omega) hm ?_ ?_
      · intro ⟨k, hk, hkb, hnone⟩
        apply hNone
        rw [hr2, show (2#64 : BitVec 64).toNat = 2 by decide] at hk
        have hts := (b64Tail2_spec isUrl false c0 c1 [c0, c1] rfl).1 (by
          have hk2 : k = 0 ∨ k = 1 := by omega
          rcases hk2 with rfl | rfl
          · left; simpa only [Nat.add_zero] using hnone
          · right; exact hnone)
        exact hSp' none (by rw [hDrop2]; simpa only [hPf] using hts)
      · intro dLast hPre hLast
        have hpm : pmBV = BitVec.ofNat 64 15 := by simp only [pmBV, hr2]; decide
        have h0o := hPre 0 (by omega) (by rw [hr2]; decide)
        obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp h0o
        have hd1 : b64DecodeChar isUrl c1 = some dLast := by
          simpa only [hr2, show (2#64 : BitVec 64).toNat = 2 by decide] using hLast
        have hts := (b64Tail2_spec isUrl false c0 c1 [c0, c1] rfl).2
          d0 dLast (by simpa only [Nat.add_zero] using hd0) hd1
        have hbm := bit64_and_mask_ne_zero (d := dLast) (mask := 15) (by decide)
        have hbz := bit64_and_mask_eq_zero (d := dLast) (mask := 15) (by decide)
        rw [hpm, hbm, hbz]
        constructor
        · intro hne16
          exact hNone (hSp' none (by rw [hDrop2]; simpa only [hPf] using hts.1 hne16))
        · intro hz16
          obtain ⟨bs, hbs, hbsLen⟩ := hts.2 hz16
          have hOut := hSp' (some bs) (by rw [hDrop2]; simpa only [hPf] using hbs)
          have hLen : (pref ++ bs).length = okBV.toNat := by
            simp only [List.length_append, hPrefLen, hbsLen, okBV, hr2]
            rw [BitVec.toNat_add, hfOutNat, show ((2#64 : BitVec 64) - 1#64).toNat = 1
              by decide, Nat.mod_eq_of_lt] <;> omega
          have hLeSbs : (pref ++ bs).length ≤ sbs.length := by
            simp only [List.length_append, hPrefLen, hbsLen]; omega
          have hBV : BitVec.ofNat 64 (pref ++ bs).length = okBV :=
            BitVec.eq_of_toNat_eq
              (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hLen])
          exact hBV ▸ hSome (pref ++ bs) hOut hLeSbs
  · have hr3 : r4BV = 3#64 := BitVec.eq_of_toNat_eq (by rw [hr4, hm3]; rfl)
    have hne0 : HareCmp.evalBits false HareCmp.eq r4BV 0#64 = false := by
      rw [hr3]; decide
    constructor
    · intro h; exact absurd h (by rw [hne0]; decide)
    · intro _
      refine wp_let (wp_pm_b64 r4BV m ?_)
      refine wp_let (wp_okRet_b64 fOutBV r4BV m ?_)
      let pmBV := if r4BV == 2#64 then 0x0f#64 else if r4BV == 3#64 then 0x03#64 else 0#64
      let okBV := fOutBV + (r4BV - 1#64)
      have hBaseLen : baseBV.toNat + 3 = sbs.length := by rw [hBaseNat, hfbNat]; omega
      have hDrop3 : sbs.drop (4 * fbBV.toNat) =
          [sbs[baseBV.toNat]'(by omega), sbs[baseBV.toNat + 1]'(by omega),
           sbs[baseBV.toNat + 2]'(by omega)] := by
        rw [← hBaseNat]
        rw [list_drop_eq_cons baseBV.toNat sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 1) sbs (by omega),
          list_drop_eq_cons (baseBV.toNat + 2) sbs (by omega),
          List.drop_eq_nil_of_le (by omega)]
      let c0 := sbs[baseBV.toNat]'(by omega)
      let c1 := sbs[baseBV.toNat + 1]'(by omega)
      let c2 := sbs[baseBV.toNat + 2]'(by omega)
      refine tailCharsCheckExpr_wp (b64DecodeChar isUrl) flags baseBV r4BV pmBV okBV
        hDecSpec (by rw [hr3]; decide) (by rw [hr3]; decide)
        (by rw [hr3, show (3#64 : BitVec 64).toNat = 3 by decide]; omega) hm ?_ ?_
      · intro ⟨k, hk, hkb, hnone⟩
        apply hNone
        rw [hr3, show (3#64 : BitVec 64).toNat = 3 by decide] at hk
        have hts := (b64Tail3_spec isUrl false c0 c1 c2 [c0, c1, c2]
          rfl (fun h => absurd h Bool.false_ne_true)).1 (by
            have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
            rcases hk3 with rfl | rfl | rfl
            · left; simpa only [Nat.add_zero] using hnone
            · right; left; exact hnone
            · right; right; exact hnone)
        exact hSp' none (by rw [hDrop3]; simpa only [hPf] using hts)
      · intro dLast hPre hLast
        have hpm : pmBV = BitVec.ofNat 64 3 := by simp only [pmBV, hr3]; decide
        have h0o := hPre 0 (by omega) (by rw [hr3]; decide)
        have h1o := hPre 1 (by omega) (by rw [hr3]; decide)
        obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp h0o
        obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp h1o
        have hd2 : b64DecodeChar isUrl c2 = some dLast := by
          simpa only [hr3, show (3#64 : BitVec 64).toNat = 3 by decide] using hLast
        have hts := (b64Tail3_spec isUrl false c0 c1 c2 [c0, c1, c2]
          rfl (fun h => absurd h Bool.false_ne_true)).2 d0 d1 dLast
          (by simpa only [Nat.add_zero] using hd0) hd1 hd2
        have hbm := bit64_and_mask_ne_zero (d := dLast) (mask := 3) (by decide)
        have hbz := bit64_and_mask_eq_zero (d := dLast) (mask := 3) (by decide)
        rw [hpm, hbm, hbz]
        constructor
        · intro hne4
          exact hNone (hSp' none (by rw [hDrop3]; simpa only [hPf] using hts.1 hne4))
        · intro hz4
          obtain ⟨bs, hbs, hbsLen⟩ := hts.2 hz4
          have hOut := hSp' (some bs) (by rw [hDrop3]; simpa only [hPf] using hbs)
          have hLen : (pref ++ bs).length = okBV.toNat := by
            simp only [List.length_append, hPrefLen, hbsLen, okBV, hr3]
            rw [BitVec.toNat_add, hfOutNat, show ((3#64 : BitVec 64) - 1#64).toNat = 2
              by decide, Nat.mod_eq_of_lt] <;> omega
          have hLeSbs : (pref ++ bs).length ≤ sbs.length := by
            simp only [List.length_append, hPrefLen, hbsLen]; omega
          have hBV : BitVec.ofNat 64 (pref ++ bs).length = okBV :=
            BitVec.eq_of_toNat_eq
              (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hLen])
          exact hBV ▸ hSome (pref ++ bs) hOut hLeSbs

public theorem b64ValidateCountBody_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} {src : SliceVal} {sbs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} (flags : BitVec 8)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) =
          !(b64DecodeChar ((flags &&& 1#8) != 0#8) c).isSome →
        (∀ d, b64DecodeChar ((flags &&& 1#8) != 0#8) c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c, ()⟩ m' Q' A')
    (hm : (sliceBytes src sbs ⋆ R) m)
    {Q : Post .size} {Qret : Post retTy} {A : AbortPost}
    (hNone : b64DecodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs = none →
      Q 0xffffffffffffffff#64 m)
    (hSome : ∀ out,
      b64DecodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs = some out →
      out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m) :
    Expr.Wp [] Q Qret A (b64ValidateCountBody (V := Val) fDec src flags) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hLenNat : src.len.toNat = sbs.length := hProps.2.1
  have hlt64 : sbs.length < 2 ^ 64 := hLenNat ▸ src.len.isLt
  let isUrl := (flags &&& 1#8) != 0#8
  let usePad := (flags &&& 2#8) != 0#8
  unfold b64ValidateCountBody
  refine wp_let (wp_sliceLen (t := .u8) src m ?_)
  refine wp_if (wp_cmpSize .eq src.len 0#64 m ?_)
  constructor
  · intro hZeroBV
    have hZero : sbs.length = 0 := by
      have : src.len = 0#64 := by simpa only [HareCmp.evalBits, beq_iff_eq] using hZeroBV
      rw [← hLenNat, this]; rfl
    have hsbs : sbs = [] := List.eq_nil_of_length_eq_zero hZero
    subst hsbs
    exact hSome [] rfl (Nat.le_refl _)
  · intro hPosBV
    have hPos : 0 < sbs.length := by
      have hne : src.len ≠ 0#64 := by
        intro h; rw [h] at hPosBV; exact absurd hPosBV (by decide)
      have : src.len.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
      omega
    refine wp_let (wp_bitFlag flags 2#8 m ?_)
    refine wp_let (wp_andSize src.len 3#64 m ?_)
    have hr4 : (src.len &&& 3#64).toNat = sbs.length % 4 := by
      rw [bv64_and3_toNat, hLenNat]
    refine wp_let (wp_badLen_b64 usePad (src.len &&& 3#64) m ?_)
    refine wp_if (wp_var _ m ?_)
    have hne : sbs ≠ [] := List.ne_nil_of_length_pos hPos
    constructor
    · intro hBadBV
      have hBad : (if usePad then sbs.length % 4 ≠ 0 else sbs.length % 4 = 1) := by
        by_cases hP : usePad = true
        · simp only [hP, ↓reduceIte] at hBadBV ⊢
          intro hMod0
          have heq0 : (src.len &&& 3#64) = 0#64 :=
            BitVec.eq_of_toNat_eq (by rw [hr4, hMod0]; rfl)
          rw [heq0] at hBadBV; exact absurd hBadBV (by decide)
        · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
          simp only [hPf, Bool.false_eq_true, ↓reduceIte] at hBadBV ⊢
          have heq1 : (src.len &&& 3#64) = 1#64 := eq_of_beq hBadBV
          rw [← hr4, heq1]; decide
      exact hNone (b64DecodeBytes_badLen isUrl usePad sbs hne hBad)
    · intro hOkLenBV
      have hOkLen : (if usePad then sbs.length % 4 = 0 else sbs.length % 4 ≠ 1) := by
        by_cases hP : usePad = true
        · simp only [hP, ↓reduceIte] at hOkLenBV ⊢
          have heq0 : (src.len &&& 3#64) = 0#64 := by
            cases h : (src.len &&& 3#64 == 0#64) with
            | true => exact eq_of_beq h
            | false => simp only [bne, h, Bool.not_false] at hOkLenBV
                       cases hOkLenBV
          rw [← hr4, heq0]; decide
        · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
          simp only [hPf, Bool.false_eq_true, ↓reduceIte] at hOkLenBV ⊢
          intro hMod1
          have heq1 : (src.len &&& 3#64) = 1#64 :=
            BitVec.eq_of_toNat_eq (by rw [hr4, hMod1]; rfl)
          rw [heq1] at hOkLenBV; exact absurd hOkLenBV (by decide)
      have hSp := b64DecodeBytes_split isUrl usePad sbs hne hOkLen
      refine wp_let (wp_shrConst src.len 2#32 (by decide) m ?_)
      have hq : (src.len >>> (2#32).toNat).toNat = sbs.length / 4 := by
        rw [bv64_shr2_toNat, hLenNat]
      refine wp_let (wp_fullBlocks usePad (src.len >>> (2#32).toNat) m ?_)
      let fbBV := if usePad then (src.len >>> (2#32).toNat) - 1#64 else (src.len >>> (2#32).toNat)
      have hfbNat : fbBV.toNat = if usePad then sbs.length / 4 - 1 else sbs.length / 4 := by
        by_cases hP : usePad = true
        · simp only [fbBV, hP, ↓reduceIte]
          have hqPos : 0 < sbs.length / 4 := by simp only [hP, ↓reduceIte] at hOkLen; omega
          have hle1 : (1#64 : BitVec 64) ≤ src.len >>> (2#32).toNat := by
            rw [BitVec.le_def, hq, show (1#64 : BitVec 64).toNat = 1 by decide]; exact hqPos
          rw [BitVec.toNat_sub_of_le hle1, hq, show (1#64 : BitVec 64).toNat = 1 by decide]
        · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
          simp only [fbBV, hPf, Bool.false_eq_true, ↓reduceIte]
          exact hq
      have hfbMul : fbBV.toNat * 4 ≤ sbs.length := by
        rw [hfbNat]
        by_cases hP : usePad = true
        · simp only [hP, ↓reduceIte]; omega
        · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
          simp only [hPf, Bool.false_eq_true, ↓reduceIte]; omega
      refine wp_let (wp_mul3_size fbBV m ?_)
      let fOutBV := (fbBV <<< (1#32).toNat) + fbBV
      have hfOutNat : fOutBV.toNat = 3 * fbBV.toNat := by
        have h1 : (fbBV <<< (1#32).toNat).toNat = 2 * fbBV.toNat := by
          rw [BitVec.toNat_shiftLeft, show (1#32 : BitVec 32).toNat = 1 by decide]
          change (fbBV.toNat <<< 1) % 2 ^ 64 = _
          rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt] <;> omega
        rw [BitVec.toNat_add, h1]
        rw [Nat.mod_eq_of_lt] <;> omega
      refine wp_let (checkBlocksExpr_wp (b64DecodeChar isUrl) flags fbBV 2#32 4
        hDecSpec (by decide) (by decide) hfbMul hm ?_ ?_)
      · intro hBlkBad
        refine wp_if_false rfl ?_
        apply hNone
        rw [hSp]
        obtain ⟨b, hb, k, hk, hkb, hnone⟩ := hBlkBad
        have hFullNone : b64DecodeFull isUrl
            (if usePad then sbs.length / 4 - 1 else sbs.length / 4) sbs = none := by
          cases hF : b64DecodeFull isUrl
              (if usePad then sbs.length / 4 - 1 else sbs.length / 4) sbs
          · rfl
          · exfalso
            have hSomeF : (b64DecodeFull isUrl fbBV.toNat sbs).isSome = true := by
              rw [hfbNat, hF]; rfl
            have hAll := (b64DecodeFull_isSome_iff isUrl fbBV.toNat sbs
              (by rw [Nat.mul_comm]; exact hfbMul)).mp hSomeF
            have hkb4 : 4 * b + 3 < sbs.length := by omega
            have h4 := hAll b hkb4 hb
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
            · have hkb0 : 4 * b < sbs.length := by omega
              have hnone0 : b64DecodeChar isUrl (sbs[4 * b]'hkb0) = none := by
                simpa only [Nat.mul_comm b 4, Nat.add_zero] using hnone
              rw [hnone0] at h4; exact absurd h4.1 (by decide)
            · have hkb1 : 4 * b + 1 < sbs.length := by omega
              have hnone1 : b64DecodeChar isUrl (sbs[4 * b + 1]'hkb1) = none := by
                simpa only [Nat.mul_comm b 4] using hnone
              rw [hnone1] at h4; exact absurd h4.2.1 (by decide)
            · have hkb2 : 4 * b + 2 < sbs.length := by omega
              have hnone2 : b64DecodeChar isUrl (sbs[4 * b + 2]'hkb2) = none := by
                simpa only [Nat.mul_comm b 4] using hnone
              rw [hnone2] at h4; exact absurd h4.2.2.1 (by decide)
            · have hnone3 : b64DecodeChar isUrl (sbs[4 * b + 3]'hkb4) = none := by
                simpa only [Nat.mul_comm b 4] using hnone
              rw [hnone3] at h4; exact absurd h4.2.2.2 (by decide)
        rw [hFullNone]
      · intro hBlkOk
        refine wp_if_true rfl ?_
        have hAllBlk4 : ∀ (k : Nat) (hk : 4 * k + 3 < sbs.length), k < fbBV.toNat →
            (b64DecodeChar isUrl sbs[4 * k]).isSome = true ∧
            (b64DecodeChar isUrl sbs[4 * k + 1]).isSome = true ∧
            (b64DecodeChar isUrl sbs[4 * k + 2]).isSome = true ∧
            (b64DecodeChar isUrl sbs[4 * k + 3]).isSome = true := by
          intro k hk hkb
          have h0 := hBlkOk k hkb 0 (by decide)
          have h1 := hBlkOk k hkb 1 (by decide)
          have h2 := hBlkOk k hkb 2 (by decide)
          have h3 := hBlkOk k hkb 3 (by decide)
          refine ⟨?_, ?_, ?_, ?_⟩
          · obtain ⟨_, hs0⟩ := h0; simpa only [Nat.mul_comm k 4, Nat.add_zero] using hs0
          · obtain ⟨_, hs1⟩ := h1; simpa only [Nat.mul_comm k 4] using hs1
          · obtain ⟨_, hs2⟩ := h2; simpa only [Nat.mul_comm k 4] using hs2
          · obtain ⟨_, hs3⟩ := h3; simpa only [Nat.mul_comm k 4] using hs3
        have hFullSome : (b64DecodeFull isUrl fbBV.toNat sbs).isSome = true :=
          (b64DecodeFull_isSome_iff isUrl fbBV.toNat sbs
            (by rw [Nat.mul_comm]; exact hfbMul)).mpr hAllBlk4
        obtain ⟨pref, hPref⟩ := Option.isSome_iff_exists.mp hFullSome
        have hPrefLen : pref.length = 3 * fbBV.toNat :=
          b64DecodeFull_length isUrl fbBV.toNat sbs pref hPref
        have hPref' : b64DecodeFull isUrl
            (if usePad then sbs.length / 4 - 1 else sbs.length / 4) sbs = some pref := by
          rw [← hfbNat]; exact hPref
        have hSp' : ∀ outOpt,
            b64DecodeBytes isUrl usePad (sbs.drop (4 * fbBV.toNat)) = outOpt →
            b64DecodeBytes isUrl usePad sbs =
              match outOpt with
              | some suf => some (pref ++ suf)
              | none => none := by
          intro outOpt hOut; rw [hSp, hPref', ← hfbNat, hOut]; cases outOpt <;> rfl
        refine wp_let (wp_shlConst fbBV 2#32 (by decide) m ?_)
        let baseBV := fbBV <<< (2#32).toNat
        have hBaseNat : baseBV.toNat = 4 * fbBV.toNat := by
          rw [BitVec.toNat_shiftLeft, show (2#32 : BitVec 32).toNat = 2 by decide]
          change (fbBV.toNat <<< 2) % 2 ^ 64 = _
          rw [Nat.shiftLeft_eq, show (2 ^ 2 : Nat) = 4 by decide, Nat.mod_eq_of_lt] <;> omega
        have hBound4 : usePad = true → baseBV.toNat + 4 ≤ sbs.length := by
          intro hP; rw [hBaseNat, hfbNat]; simp only [hP, ↓reduceIte] at hOkLen ⊢; omega
        refine wp_let (wp_nc_b64 usePad baseBV (src.len &&& 3#64) hBound4 hm ?_)
        by_cases hP : usePad = true
        · have hBaseLen : baseBV.toNat + 4 = sbs.length := by
            simp only [hP, ↓reduceIte] at hOkLen hfbNat
            rw [hBaseNat, hfbNat]; omega
          have hDrop4 : sbs.drop (4 * fbBV.toNat) =
              [sbs[baseBV.toNat]'(by omega), sbs[baseBV.toNat + 1]'(by omega),
               sbs[baseBV.toNat + 2]'(by omega), sbs[baseBV.toNat + 3]'(by omega)] := by
            rw [← hBaseNat]
            rw [list_drop_eq_cons baseBV.toNat sbs (by omega),
              list_drop_eq_cons (baseBV.toNat + 1) sbs (by omega),
              list_drop_eq_cons (baseBV.toNat + 2) sbs (by omega),
              list_drop_eq_cons (baseBV.toNat + 3) sbs (by omega),
              List.drop_eq_nil_of_le (by omega)]
          simp only [hP, ↓reduceIte]
          let c0 := sbs[baseBV.toNat]'(by omega)
          let c1 := sbs[baseBV.toNat + 1]'(by omega)
          let c2 := sbs[baseBV.toNat + 2]'(by omega)
          let c3 := sbs[baseBV.toNat + 3]'(by omega)
          have hgd2 : sbs.getD (baseBV.toNat + 2) 0 = c2 := by
            change sbs[baseBV.toNat + 2]?.getD 0 = c2
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hgd3 : sbs.getD (baseBV.toNat + 3) 0 = c3 := by
            change sbs[baseBV.toNat + 3]?.getD 0 = c3
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [hgd2, hgd3]
          let ncBV : BitVec 64 :=
            if c2.toBitVec == 61#8 && c3.toBitVec == 61#8 then 2#64
            else if c3.toBitVec == 61#8 then 3#64 else 4#64
          have hncRange : ncBV = 2#64 ∨ ncBV = 3#64 ∨ ncBV = 4#64 := by
            by_cases h1 : (c2.toBitVec == 61#8 && c3.toBitVec == 61#8) = true
            · exact Or.inl (by dsimp only [ncBV]; rw [h1]; rfl)
            · have h1f : (c2.toBitVec == 61#8 && c3.toBitVec == 61#8) = false :=
                Bool.eq_false_iff.mpr h1
              by_cases h2 : (c3.toBitVec == 61#8) = true
              · exact Or.inr (Or.inl (by dsimp only [ncBV]; rw [h1f, h2]; rfl))
              · have h2f : (c3.toBitVec == 61#8) = false := Bool.eq_false_iff.mpr h2
                exact Or.inr (Or.inr (by dsimp only [ncBV]; rw [h1f, h2f]; rfl))
          refine wp_if (wp_cmpSize .eq ncBV 0#64 m ?_)
          have hncNe0 : HareCmp.evalBits false HareCmp.eq ncBV 0#64 = false := by
            rcases hncRange with h | h | h <;> rw [h] <;> decide
          constructor
          · intro h; exact absurd h (by rw [hncNe0]; decide)
          · intro _
            refine wp_let (wp_pm_b64 ncBV m ?_)
            refine wp_let (wp_okRet_b64 fOutBV ncBV m ?_)
            let pmBV := if ncBV == 2#64 then 0x0f#64 else if ncBV == 3#64 then 0x03#64 else 0#64
            let okBV := fOutBV + (ncBV - 1#64)
            have hnPos : 1 ≤ ncBV.toNat := by rcases hncRange with h | h | h <;> rw [h] <;> decide
            have hnLe : ncBV.toNat ≤ 8 := by rcases hncRange with h | h | h <;> rw [h] <;> decide
            have hBoundNc : baseBV.toNat + ncBV.toNat ≤ sbs.length := by
              rcases hncRange with h | h | h <;> rw [h] <;>
                simp only [show (2#64 : BitVec 64).toNat = 2 by decide,
                  show (3#64 : BitVec 64).toNat = 3 by decide,
                  show (4#64 : BitVec 64).toNat = 4 by decide] <;> omega
            have heq2 : (c2.toBitVec == 61#8) = (c2 == 61) := u8_toBV_beq c2 61
            have heq3 : (c3.toBitVec == 61#8) = (c3 == 61) := u8_toBV_beq c3 61
            refine tailCharsCheckExpr_wp (b64DecodeChar isUrl) flags baseBV ncBV pmBV okBV
              hDecSpec hnPos hnLe hBoundNc hm ?_ ?_
            · intro ⟨k, hk, hkb, hnone⟩
              apply hNone
              by_cases hc3 : c3 = 61
              · by_cases hc2 : c2 = 61
                · have hnc2 : ncBV = 2#64 := by
                    dsimp only [ncBV]; rw [heq2, heq3, hc2, hc3]; rfl
                  rw [hnc2, show (2#64 : BitVec 64).toNat = 2 by decide] at hk
                  have hts := (b64Tail2_spec isUrl true c0 c1 [c0, c1, c2, c3]
                    (by simp only [↓reduceIte, hc2, hc3])).1 (by
                      have hk2 : k = 0 ∨ k = 1 := by omega
                      rcases hk2 with rfl | rfl
                      · left; simpa only [Nat.add_zero] using hnone
                      · right; exact hnone)
                  exact hSp' none (by rw [hDrop4]; simpa only [hP] using hts)
                · have hnc3 : ncBV = 3#64 := by
                    have hne2 : (c2 == 61) = false := beq_false_of_ne hc2
                    dsimp only [ncBV]; rw [heq2, heq3, hne2, hc3]; rfl
                  rw [hnc3, show (3#64 : BitVec 64).toNat = 3 by decide] at hk
                  have hts := (b64Tail3_spec isUrl true c0 c1 c2 [c0, c1, c2, c3]
                    (by simp only [↓reduceIte, hc3]) (fun _ => hc2)).1 (by
                      have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
                      rcases hk3 with rfl | rfl | rfl
                      · left; simpa only [Nat.add_zero] using hnone
                      · right; left; exact hnone
                      · right; right; exact hnone)
                  exact hSp' none (by rw [hDrop4]; simpa only [hP] using hts)
              · have hne3 : (c3 == 61) = false := beq_false_of_ne hc3
                have hnc4 : ncBV = 4#64 := by
                  dsimp only [ncBV]; rw [heq3, hne3, Bool.and_false]; rfl
                rw [hnc4, show (4#64 : BitVec 64).toNat = 4 by decide] at hk
                have hts := (b64Tail4_spec isUrl c0 c1 c2 c3 hc3).1 (by
                  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                  rcases hk4 with rfl | rfl | rfl | rfl
                  · left; simpa only [Nat.add_zero] using hnone
                  · right; left; exact hnone
                  · right; right; left; exact hnone
                  · right; right; right; exact hnone)
                exact hSp' none (by rw [hDrop4]; simpa only [hP] using hts)
            · intro dLast hPre hLast
              by_cases hc3 : c3 = 61
              · by_cases hc2 : c2 = 61
                · have hnc2 : ncBV = 2#64 := by
                    dsimp only [ncBV]; rw [heq2, heq3, hc2, hc3]; rfl
                  have hpm : pmBV = BitVec.ofNat 64 15 := by simp only [pmBV, hnc2]; decide
                  have h0o := hPre 0 (by omega) (by rw [hnc2]; decide)
                  obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp h0o
                  have hd1 : b64DecodeChar isUrl c1 = some dLast := by
                    simpa only [hnc2, show (2#64 : BitVec 64).toNat = 2 by decide] using hLast
                  have hts := (b64Tail2_spec isUrl true c0 c1 [c0, c1, c2, c3]
                    (by simp only [↓reduceIte, hc2, hc3])).2 d0 dLast
                    (by simpa only [Nat.add_zero] using hd0) hd1
                  have hbm := bit64_and_mask_ne_zero (d := dLast) (mask := 15) (by decide)
                  have hbz := bit64_and_mask_eq_zero (d := dLast) (mask := 15) (by decide)
                  rw [hpm, hbm, hbz]
                  constructor
                  · intro hne16
                    exact hNone (hSp' none (by rw [hDrop4]; simpa only [hP] using hts.1 hne16))
                  · intro hz16
                    obtain ⟨bs, hbs, hbsLen⟩ := hts.2 hz16
                    have hOut := hSp' (some bs) (by rw [hDrop4]; simpa only [hP] using hbs)
                    have hLen : (pref ++ bs).length = okBV.toNat := by
                      simp only [List.length_append, hPrefLen, hbsLen, okBV, hnc2]
                      rw [BitVec.toNat_add, hfOutNat, show ((2#64 : BitVec 64) - 1#64).toNat = 1
                        by decide, Nat.mod_eq_of_lt] <;> omega
                    have hLeSbs : (pref ++ bs).length ≤ sbs.length := by
                      simp only [List.length_append, hPrefLen, hbsLen]; omega
                    have hBV : BitVec.ofNat 64 (pref ++ bs).length = okBV :=
                      BitVec.eq_of_toNat_eq
                        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hLen])
                    exact hBV ▸ hSome (pref ++ bs) hOut hLeSbs
                · have hnc3 : ncBV = 3#64 := by
                    have hne2 : (c2 == 61) = false := beq_false_of_ne hc2
                    dsimp only [ncBV]; rw [heq2, heq3, hne2, hc3]; rfl
                  have hpm : pmBV = BitVec.ofNat 64 3 := by simp only [pmBV, hnc3]; decide
                  have h0o := hPre 0 (by omega) (by rw [hnc3]; decide)
                  have h1o := hPre 1 (by omega) (by rw [hnc3]; decide)
                  obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp h0o
                  obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp h1o
                  have hd2 : b64DecodeChar isUrl c2 = some dLast := by
                    simpa only [hnc3, show (3#64 : BitVec 64).toNat = 3 by decide] using hLast
                  have hts := (b64Tail3_spec isUrl true c0 c1 c2 [c0, c1, c2, c3]
                    (by simp only [↓reduceIte, hc3]) (fun _ => hc2)).2 d0 d1 dLast
                    (by simpa only [Nat.add_zero] using hd0) hd1 hd2
                  have hbm := bit64_and_mask_ne_zero (d := dLast) (mask := 3) (by decide)
                  have hbz := bit64_and_mask_eq_zero (d := dLast) (mask := 3) (by decide)
                  rw [hpm, hbm, hbz]
                  constructor
                  · intro hne4
                    exact hNone (hSp' none (by rw [hDrop4]; simpa only [hP] using hts.1 hne4))
                  · intro hz4
                    obtain ⟨bs, hbs, hbsLen⟩ := hts.2 hz4
                    have hOut := hSp' (some bs) (by rw [hDrop4]; simpa only [hP] using hbs)
                    have hLen : (pref ++ bs).length = okBV.toNat := by
                      simp only [List.length_append, hPrefLen, hbsLen, okBV, hnc3]
                      rw [BitVec.toNat_add, hfOutNat, show ((3#64 : BitVec 64) - 1#64).toNat = 2
                        by decide, Nat.mod_eq_of_lt] <;> omega
                    have hLeSbs : (pref ++ bs).length ≤ sbs.length := by
                      simp only [List.length_append, hPrefLen, hbsLen]; omega
                    have hBV : BitVec.ofNat 64 (pref ++ bs).length = okBV :=
                      BitVec.eq_of_toNat_eq
                        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hLen])
                    exact hBV ▸ hSome (pref ++ bs) hOut hLeSbs
              · have hne3 : (c3 == 61) = false := beq_false_of_ne hc3
                have hnc4 : ncBV = 4#64 := by
                  dsimp only [ncBV]; rw [heq3, hne3, Bool.and_false]; rfl
                have hpm : pmBV = BitVec.ofNat 64 0 := by simp only [pmBV, hnc4]; decide
                have h0o := hPre 0 (by omega) (by rw [hnc4]; decide)
                have h1o := hPre 1 (by omega) (by rw [hnc4]; decide)
                have h2o := hPre 2 (by omega) (by rw [hnc4]; decide)
                obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp h0o
                obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp h1o
                obtain ⟨d2, hd2⟩ := Option.isSome_iff_exists.mp h2o
                have hd3 : b64DecodeChar isUrl c3 = some dLast := by
                  simpa only [hnc4, show (4#64 : BitVec 64).toNat = 4 by decide] using hLast
                obtain ⟨bs, hbs, hbsLen⟩ := (b64Tail4_spec isUrl c0 c1 c2 c3 hc3).2
                  d0 d1 d2 dLast (by simpa only [Nat.add_zero] using hd0) hd1 hd2 hd3
                have hbm := bit64_and_mask_ne_zero (d := dLast) (mask := 0) (by decide)
                have hbz := bit64_and_mask_eq_zero (d := dLast) (mask := 0) (by decide)
                rw [hpm, hbm, hbz]
                constructor
                · intro hne1; exact absurd (Nat.mod_one dLast.toNat) hne1
                · intro _
                  have hOut := hSp' (some bs) (by rw [hDrop4]; simpa only [hP] using hbs)
                  have hLen : (pref ++ bs).length = okBV.toNat := by
                    simp only [List.length_append, hPrefLen, hbsLen, okBV, hnc4]
                    rw [BitVec.toNat_add, hfOutNat, show ((4#64 : BitVec 64) - 1#64).toNat = 3
                      by decide, Nat.mod_eq_of_lt] <;> omega
                  have hLeSbs : (pref ++ bs).length ≤ sbs.length := by
                    simp only [List.length_append, hPrefLen, hbsLen]; omega
                  have hBV : BitVec.ofNat 64 (pref ++ bs).length = okBV :=
                    BitVec.eq_of_toNat_eq
                      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hLen])
                  exact hBV ▸ hSome (pref ++ bs) hOut hLeSbs
        · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
          have hUf : ((flags &&& 2#8) != 0#8) = false := hPf
          simp only [hPf, hUf, Bool.false_eq_true, ↓reduceIte] at hOkLen hfbNat hSp' hNone hSome ⊢
          exact b64Validate_raw_tail_wp flags isUrl (src.len &&& 3#64) fbBV fOutBV baseBV
            hDecSpec hm hlt64 hOkLen hr4 hfbNat hfOutNat hBaseNat hPrefLen hSp' hNone hSome

end LeanQbe.T.Frontend.Hare.Std
