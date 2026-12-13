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
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (_hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    {b₁ : V₁ .size} {b₂ : V₂ .size} (_hb : ⟨.size, b₁, b₂⟩ ∈ Gv)
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8} (_hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv)
    {nc₁ : V₁ .size} {nc₂ : V₂ .size} (_hnc : ⟨.size, nc₁, nc₂⟩ ∈ Gv)
    {pm₁ : V₁ .size} {pm₂ : V₂ .size} (_hpm : ⟨.size, pm₁, pm₂⟩ ∈ Gv)
    {ok₁ : V₁ .size} {ok₂ : V₂ .size} (_hok : ⟨.size, ok₁, ok₂⟩ ∈ Gv) :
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

private theorem wp_shr_lt {retTy : HareTy} {ρ : _} {Q : Val .bool → _root_.Mem 64 → Prop}
    {Qret : Post retTy} {A : AbortPost} (st n : Val .size) (m : _root_.Mem 64)
    (hQ : Q (decide ((st >>> (8#32).toNat).toNat < n.toNat)) m) :
    Expr.Wp ρ Q Qret A (Builders.cmp .lt (.var st >>ₕ u32 8#32) (.var n)) m :=
  wp_shrConst st 8#32 (by decide) m (by
    dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, BitVec.ult]; exact hQ)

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
    refine wp_let (wp_shrConst st 8#32 (by decide) m' ?_)
    refine wp_let (wp_sliceIndex_add base (st >>> (8#32).toNat) hidx hm ?_)
    refine wp_let (wp_call_decChar decChar flags _ m' hDecSpec fun p hpEq hpOk => ?_)
    dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
    constructor
    · intro hbad
      rw [hpEq] at hbad
      have hnone : decChar sbs[base.toNat + (st >>> (8#32).toNat).toNat] = none := by
        cases hdec : decChar sbs[base.toNat + (st >>> (8#32).toNat).toNat] with
        | none => rfl
        | some _ => rw [hdec] at hbad; cases hbad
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
      rw [hrSh (by decide : (8#32 : BitVec 32).toNat < IntTy.size.width)]
      unfold evalShlExact evalIntCast
      simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
      have hdSet : (p &&& 0x3f#16).setWidth 64 = BitVec.ofNat 64 d.toNat := by
        have hlt16 : (p &&& 0x3f#16).toNat < 64 := by
          rw [BitVec.toNat_and, BitVec.toNat_ofNat]
          exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        apply BitVec.eq_of_toNat_eq
        have ht := congrArg BitVec.toNat hdVec
        change ((p &&& 0x3f#16).setWidth 8).toNat = d.toNat at ht
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at ht
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : (p &&& 0x3f#16).toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64), ht]
      let st' := ((st >>> (8#32).toNat + 1#64) <<< (8#32).toNat) + (p &&& 0x3f#16).setWidth 64
      have hst'Nat : st'.toNat = (st.toNat / 256 + 1) * 256 + d.toNat := by
        have hj1 : ((st >>> (8#32).toNat) + 1#64).toNat = st.toNat / 256 + 1 := by
          rw [BitVec.toNat_add, hjNat, show (1#64 : BitVec 64).toNat = 1 by decide]
          simp only [IntTy.width]; rw [Nat.mod_eq_of_lt]; omega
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
        by_cases hkj : k < st.toNat / 256
        · exact hpre k hk hkj
        · have rflk : k = st.toNat / 256 := by omega
          subst rflk; exact hsome
      · intro _
        rw [hst'Nat, show ((st.toNat / 256 + 1) * 256 + d.toNat) / 256 - 1 =
          st.toNat / 256 by omega]
        refine ⟨by omega, d, hd, BitVec.eq_of_toNat_eq ?_⟩
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hst'Nat,
          show (63 % 2 ^ 64 : Nat) = 63 by decide,
          Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64),
          Nat.and_two_pow_sub_one_eq_mod _ 6, show (2 ^ 6 : Nat) = 64 by decide]
        omega
  · intro hgeBV
    have heq : st.toNat / 256 = nChars.toNat := by
      have := decide_eq_false_iff_not.mp hgeBV; omega
    obtain ⟨_, dLast, hdecLast, hMask⟩ := hlast (by omega)
    have hFin := hValid dLast (fun k hk' hkn => hpre k hk' (by omega))
      (by simpa only [heq] using hdecLast)
    dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, unwind]
    rw [hMask]
    refine ⟨fun hne => hFin.1 (bne_iff_ne.mp hne), fun hzero => hFin.2 ?_⟩
    cases h : ((BitVec.ofNat 64 dLast.toNat &&& padMask) == 0#64) with
    | true => exact eq_of_beq h
    | false => simp only [bne, h, Bool.not_false] at hzero; cases hzero

private theorem bit64_and_mask_eq_zero {d : UInt8} {mask : Nat}
    (hm : mask = 0 ∨ mask = 1 ∨ mask = 3 ∨ mask = 7 ∨ mask = 15) :
    ((BitVec.ofNat 64 d.toNat &&& BitVec.ofNat 64 mask) = 0#64) ↔
      d.toNat % (mask + 1) = 0 := by
  have hd : d.toNat < 256 := d.toNat_lt
  have hEq : (BitVec.ofNat 64 d.toNat &&& BitVec.ofNat 64 mask).toNat = d.toNat % (mask + 1) := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : mask < 2 ^ 64)]
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · rw [Nat.mod_one]; exact Nat.and_zero _
    · rw [show (1 : Nat) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    · rw [show (3 : Nat) = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    · rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    · rw [show (15 : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨fun heq => by rw [← hEq, heq]; rfl,
    fun hz => BitVec.eq_of_toNat_eq (by rw [hEq, hz]; rfl)⟩

/-- Shared final pad-bit check combinator for Base64 and Base32 tail validation. -/
public theorem radix_tail_mask_ok
    {decTail : Option (List UInt8)} {decFull : Option (List UInt8)}
    {sbs pref : List UInt8} {fOutBV outTailBV : BitVec 64} {m : _root_.Mem 64}
    {Q : Post .size} {dLast : UInt8} {mask tailLen : Nat}
    (hm : mask = 0 ∨ mask = 1 ∨ mask = 3 ∨ mask = 7 ∨ mask = 15)
    (hSp' : ∀ r, decTail = r →
      decFull = match r with | some suf => some (pref ++ suf) | none => none)
    (hts : (dLast.toNat % (mask + 1) ≠ 0 → decTail = none) ∧
      (dLast.toNat % (mask + 1) = 0 → ∃ bs, decTail = some bs ∧ bs.length = tailLen))
    (hfOutNat : fOutBV.toNat = pref.length)
    (hTailNat : outTailBV.toNat = tailLen)
    (hTotalLe : pref.length + tailLen ≤ sbs.length)
    (hSbsLt : sbs.length < 2 ^ 64)
    (hNone : decFull = none → Q 0xffffffffffffffff#64 m)
    (hSome : ∀ out, decFull = some out →
      out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m) :
    (BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 mask ≠ 0#64 →
      Q 0xffffffffffffffff#64 m) ∧
    (BitVec.ofNat 64 dLast.toNat &&& BitVec.ofNat 64 mask = 0#64 →
      Q (fOutBV + outTailBV) m) := by
  have hbz := bit64_and_mask_eq_zero (d := dLast) (mask := mask) hm
  refine ⟨fun hne => hNone (hSp' none (hts.1 (mt hbz.mpr hne))), fun hz => ?_⟩
  obtain ⟨bs, hbs, hbsLen⟩ := hts.2 (hbz.mp hz)
  have hOut := hSp' (some bs) hbs
  have hLen : (pref ++ bs).length = (fOutBV + outTailBV).toNat := by
    rw [List.length_append, BitVec.toNat_add, hfOutNat, hTailNat, hbsLen,
      Nat.mod_eq_of_lt (by omega)]
  have hBV : BitVec.ofNat 64 (pref ++ bs).length = fOutBV + outTailBV :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by rw [List.length_append, hbsLen]; omega), hLen])
  exact hBV ▸ hSome (pref ++ bs) hOut (by rw [List.length_append, hbsLen]; exact hTotalLe)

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
      rw [h, show (0x100#16 : BitVec 16).getLsbD 8 = true by decide]; rfl
    · simp only [hzero ⟨i, hi⟩ hi8, Bool.and_false]

private theorem bv16_and_bit8_zero (a b : BitVec 16) :
    (((a &&& b) &&& 0x100#16) == 0#16) =
      (((a &&& 0x100#16) == 0#16) || ((b &&& 0x100#16) == 0#16)) := by
  simp only [bv16_bit8_zero, BitVec.getLsbD_and, Bool.not_and]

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
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (_hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8} (_hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv)
    {fb₁ : V₁ .size} {fb₂ : V₂ .size} (_hfb : ⟨.size, fb₁, fb₂⟩ ∈ Gv)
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

private theorem checkBlocksExpr_wp {retTy : HareTy}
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
      simp only [IntTy.width]; rw [Nat.mod_eq_of_lt]; omega
    refine wp_let (wp_shlConst i blockShift hShift m' ?_)
    refine wp_let (allValidMaskExpr_wp decChar flags (i <<< blockShift.toNat) hDecSpec hm
      blockLen (by rw [hsIdxNat]; exact hMulBound) fun mask hMask => ?_)
    refine wp_if ?_
    dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, unwind]
    constructor
    · intro hbad
      rw [hMask] at hbad
      obtain ⟨k, hk, _, hnone⟩ := hbad
      have hkb2 : i.toNat * blockLen + k < sbs.length := by omega
      exact hFalse ⟨i.toNat, hi, k, hk, hkb2, by simpa only [hsIdxNat] using hnone⟩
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
        have hnot' : decChar (sbs[i.toNat * blockLen + k]'hkb2) ≠ none := by
          simpa only [hsIdxNat] using (fun h => hnoneNot ⟨k, hk, hkb, h⟩)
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
    dsimp only [Expr.Wp, unwind]
    exact hTrue (fun b hb => hpre b (by omega))

/-- Parameterized RFC 4648 Base64/Base32 validation + decoded-length skeleton. -/
@[expose] public def radixValidateCountCore
    (remMask : BitVec 64) (blkShift outShift : BitVec 32) (blkLen : Nat)
    (badRaw : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      V .size → Expr V L F retTy .bool)
    (padNc : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      V (.slice .u8) → V .size → Expr V L F retTy .size)
    (tailCheck : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      F [.u8, .u8] .u16 → V (.slice .u8) → V .size → V .u8 → V .size → V .size →
      Expr V L F retTy .size)
    {V L F retTy} (fDec : F [.u8, .u8] .u16)
    (src : V (.slice .u8)) (flags : V .u8) : Expr V L F retTy .size :=
  letₕ len := .sliceLen (.var src);
  ifₕ (Builders.cmp .eq (.var len) (size 0#64)) thenₕ size 0#64
  elseₕ
    letₕ usePad := Builders.cmp .ne (Builders.bitAnd (.var flags) (u8 2#8)) (u8 0#8);
    letₕ rem := Builders.bitAnd (.var len) (size remMask);
    letₕ badLen := ifₕ .var usePad
      thenₕ Builders.cmp .ne (.var rem) (size 0#64)
      elseₕ badRaw rem;
    ifₕ .var badLen thenₕ size 0xffffffffffffffff#64
    elseₕ
      letₕ q := .var len >>ₕ u32 blkShift;
      letₕ fullBlocks := ifₕ .var usePad thenₕ (.var q -ₕ size 1#64) elseₕ .var q;
      letₕ fullOut := (.var fullBlocks <<ₕ u32 outShift) +ₕ .var fullBlocks;
      letₕ allOk := checkBlocksExpr fDec src flags fullBlocks blkShift blkLen;
      ifₕ .var allOk thenₕ
        letₕ base := .var fullBlocks <<ₕ u32 blkShift;
        letₕ nc := ifₕ .var usePad thenₕ padNc src base elseₕ .var rem;
        ifₕ (Builders.cmp .eq (.var nc) (size 0#64)) thenₕ .var fullOut
        elseₕ tailCheck fDec src base flags nc fullOut
      elseₕ size 0xffffffffffffffff#64

private theorem radixValidateCountCore_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    (remMask : BitVec 64) (blkShift outShift : BitVec 32) (blkLen : Nat)
    (badRaw : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      V .size → Expr V L F retTy .bool)
    (padNc : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      V (.slice .u8) → V .size → Expr V L F retTy .size)
    (tailCheck : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      F [.u8, .u8] .u16 → V (.slice .u8) → V .size → V .u8 → V .size → V .size →
      Expr V L F retTy .size)
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    (hBadRawWf : ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂} {r₁ : V₁ .size} {r₂ : V₂ .size},
      ⟨.size, r₁, r₂⟩ ∈ Gv' → Expr.Wf (retTy := retTy) Gv' Gl' Gf (badRaw r₁) (badRaw r₂))
    (hPadNcWf : ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂}
      {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} {b₁ : V₁ .size} {b₂ : V₂ .size},
      ⟨.slice .u8, s₁, s₂⟩ ∈ Gv' → ⟨.size, b₁, b₂⟩ ∈ Gv' →
      Expr.Wf (retTy := retTy) Gv' Gl' Gf (padNc s₁ b₁) (padNc s₂ b₂))
    (hTailWf : ∀ {Gv' : VarCtx V₁ V₂} {Gl' : LblCtx L₁ L₂}
      {f₁ : F₁ [.u8, .u8] .u16} {f₂ : F₂ [.u8, .u8] .u16}
      {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} {b₁ : V₁ .size} {b₂ : V₂ .size}
      {fl₁ : V₁ .u8} {fl₂ : V₂ .u8} {nc₁ : V₁ .size} {nc₂ : V₂ .size}
      {fo₁ : V₁ .size} {fo₂ : V₂ .size},
      ⟨([.u8, .u8], .u16), f₁, f₂⟩ ∈ Gf → ⟨.slice .u8, s₁, s₂⟩ ∈ Gv' →
      ⟨.size, b₁, b₂⟩ ∈ Gv' → ⟨.u8, fl₁, fl₂⟩ ∈ Gv' →
      ⟨.size, nc₁, nc₂⟩ ∈ Gv' → ⟨.size, fo₁, fo₂⟩ ∈ Gv' →
      Expr.Wf (retTy := retTy) Gv' Gl' Gf
        (tailCheck f₁ s₁ b₁ fl₁ nc₁ fo₁) (tailCheck f₂ s₂ b₂ fl₂ nc₂ fo₂))
    {f₁ : F₁ [.u8, .u8] .u16} {f₂ : F₂ [.u8, .u8] .u16}
    (hfDec : ⟨([.u8, .u8], .u16), f₁, f₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8} (_hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (radixValidateCountCore remMask blkShift outShift blkLen badRaw padNc tailCheck f₁ s₁ fl₁)
      (radixValidateCountCore remMask blkShift outShift blkLen badRaw padNc tailCheck f₂ s₂ fl₂) :=
  .let_ (.sliceLen (.var hs)) fun _ _ =>
  .if_ (.binop _ (.var (.head _)) (.const _)) (.const _)
    (.let_ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)) fun _ _ =>
     .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
     .let_ (.if_ (.var (by hare_mem)) (.binop _ (.var (.head _)) (.const _))
       (hBadRawWf (.head _))) fun _ _ =>
     .if_ (.var (.head _)) (.const _)
       (.let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
        .let_ (.if_ (.var (by hare_mem)) (.binop _ (.var (.head _)) (.const _)) (.var (.head _)))
          fun _ _ =>
        .let_ (.binop _ (.binop _ (.var (.head _)) (.const _)) (.var (.head _))) fun _ _ =>
        .let_ (checkBlocksExpr_wf hfDec (by hare_mem) (by hare_mem) (by hare_mem) blkShift blkLen)
          fun _ _ =>
        .if_ (.var (.head _))
          (.let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
           .let_ (.if_ (.var (by hare_mem)) (hPadNcWf (by hare_mem) (.head _))
             (.var (by hare_mem))) fun _ _ =>
           .if_ (.binop _ (.var (.head _)) (.const _)) (.var (by hare_mem))
             (hTailWf hfDec (by hare_mem) (by hare_mem) (by hare_mem) (.head _) (by hare_mem)))
          (.const _)))

public theorem radixValidateCountCore_wp {retTy : HareTy}
    (remMask : BitVec 64) (blkShift outShift : BitVec 32) (blkLen outLen : Nat)
    (badRaw : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      V .size → Expr V L F retTy .bool)
    (padNc : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      V (.slice .u8) → V .size → Expr V L F retTy .size)
    (tailCheck : ∀ {V L : HareTy → Type} {F : List HareTy → HareTy → Type} {retTy : HareTy},
      F [.u8, .u8] .u16 → V (.slice .u8) → V .size → V .u8 → V .size → V .size →
      Expr V L F retTy .size)
    (decChar : UInt8 → Option UInt8)
    (decodeFull : Nat → List UInt8 → Option (List UInt8))
    (decodeBytes : Bool → List UInt8 → Option (List UInt8))
    (badRawBool : BitVec 64 → Bool) (okLenProp : Bool → Nat → Prop)
    (padNcFn : List UInt8 → Nat → BitVec 64)
    {fDec : FnSpec [.u8, .u8] .u16} {src : SliceVal} {sbs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} (flags : BitVec 8)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(decChar c).isSome →
        (∀ d, decChar c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c, ()⟩ m' Q' A')
    (hBlkShift : blkShift.toNat < 64) (hOutShift : outShift.toNat < 64)
    (hBlkPow : blkLen = 2 ^ blkShift.toNat) (hOutPow : outLen = 2 ^ outShift.toNat + 1)
    (hOutLeBlk : outLen ≤ blkLen) (hRemMask : remMask.toNat = 2 ^ blkShift.toNat - 1)
    (hDecNil : ∀ u, decodeBytes u [] = some [])
    {Q : Post .size} {Qret : Post retTy} {A : AbortPost}
    (hBadRawWp : ∀ r (Q' : Post .bool), Q' (badRawBool r) m →
      Expr.Wp [] Q' Qret A (badRaw r) m)
    (hBadLen : ∀ (usePad : Bool) (remBV : BitVec 64),
      sbs ≠ [] → remBV.toNat = sbs.length % blkLen →
      ((if usePad then remBV != 0#64 else badRawBool remBV) = true →
        decodeBytes usePad sbs = none) ∧
      ((if usePad then remBV != 0#64 else badRawBool remBV) = false →
        okLenProp usePad sbs.length ∧ (usePad = true → sbs.length % blkLen = 0)))
    (hSplit : ∀ usePad, sbs ≠ [] → okLenProp usePad sbs.length →
      let q := if usePad then sbs.length / blkLen - 1 else sbs.length / blkLen
      decodeBytes usePad sbs =
        match decodeFull q sbs, decodeBytes usePad (sbs.drop (blkLen * q)) with
        | some pref, some suf => some (pref ++ suf)
        | _, _ => none)
    (hFullLen : ∀ q full, decodeFull q sbs = some full → full.length = outLen * q)
    (hFullBad : ∀ q, q * blkLen ≤ sbs.length →
      (∃ b < q, ∃ k < blkLen, ∃ _ : b * blkLen + k < sbs.length,
        decChar sbs[b * blkLen + k] = none) → decodeFull q sbs = none)
    (hFullGood : ∀ q, q * blkLen ≤ sbs.length →
      (∀ b < q, ∀ k < blkLen, ∃ _ : b * blkLen + k < sbs.length,
        (decChar sbs[b * blkLen + k]).isSome = true) → (decodeFull q sbs).isSome = true)
    (hPadNcWp : ∀ baseBV : BitVec 64, baseBV.toNat + blkLen ≤ sbs.length →
      ∀ Q' : Post .size, Q' (padNcFn sbs baseBV.toNat) m →
      Expr.Wp [] Q' Qret A (padNc (V := Val) src baseBV) m)
    (hPadNcNe0 : ∀ b, b + blkLen ≤ sbs.length → padNcFn sbs b ≠ 0#64)
    (hTailWp : ∀ (usePad : Bool) (remBV fbBV fOutBV baseBV ncBV : BitVec 64)
      (pref : List UInt8),
      usePad = ((flags &&& 2#8) != 0#8) →
      0 < sbs.length → sbs.length < 2 ^ 64 →
      okLenProp usePad sbs.length →
      (usePad = true → sbs.length % blkLen = 0) →
      remBV.toNat = sbs.length % blkLen →
      fbBV.toNat = (if usePad then sbs.length / blkLen - 1 else sbs.length / blkLen) →
      fOutBV.toNat = outLen * fbBV.toNat →
      baseBV.toNat = blkLen * fbBV.toNat →
      pref.length = outLen * fbBV.toNat →
      ncBV = (if usePad then padNcFn sbs baseBV.toNat else remBV) →
      ncBV ≠ 0#64 →
      (∀ r, decodeBytes usePad (sbs.drop (blkLen * fbBV.toNat)) = r →
        decodeBytes usePad sbs = match r with
          | some suf => some (pref ++ suf) | none => none) →
      Expr.Wp [] Q Qret A (tailCheck (V := Val) fDec src baseBV flags ncBV fOutBV) m)
    (hm : (sliceBytes src sbs ⋆ R) m)
    (hNone : decodeBytes ((flags &&& 2#8) != 0#8) sbs = none → Q 0xffffffffffffffff#64 m)
    (hSome : ∀ out, decodeBytes ((flags &&& 2#8) != 0#8) sbs = some out →
      out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m) :
    Expr.Wp [] Q Qret A
      (radixValidateCountCore (V := Val) remMask blkShift outShift blkLen
        badRaw padNc tailCheck fDec src flags) m := by
  have hProps := sliceBytes_props_of_sep hm
  have hLenNat : src.len.toNat = sbs.length := hProps.2.1
  have hSbsLt : sbs.length < 2 ^ 64 := hLenNat ▸ src.len.isLt
  have hBlkPos : 0 < blkLen := hBlkPow ▸ Nat.two_pow_pos _
  let usePad := (flags &&& 2#8) != 0#8
  unfold radixValidateCountCore
  refine wp_let (wp_sliceLen (t := .u8) src m ?_)
  refine wp_if (wp_cmpSize .eq src.len 0#64 m ?_)
  constructor
  · intro hZeroBV
    have hNil : sbs = [] := List.eq_nil_of_length_eq_zero
      (by rw [← hLenNat, eq_of_beq hZeroBV]; rfl)
    subst hNil
    exact hSome [] (hDecNil _) (Nat.zero_le _)
  · intro hPosBV
    have hPos : 0 < sbs.length := Nat.pos_of_ne_zero fun h0 => by
      have hz : src.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [hLenNat, h0]; rfl)
      rw [hz] at hPosBV; exact absurd hPosBV (by decide)
    have hne : sbs ≠ [] := List.ne_nil_of_length_pos hPos
    refine wp_let (wp_bitFlag flags 2#8 m ?_)
    refine wp_let (wp_andSize src.len remMask m ?_)
    let remBV := src.len &&& remMask
    have hRemNat : remBV.toNat = sbs.length % blkLen := by
      dsimp only [remBV]
      rw [BitVec.toNat_and, hRemMask, Nat.and_two_pow_sub_one_eq_mod, ← hBlkPow, hLenNat]
    have hBadStep : ∀ Q' : Post .bool,
        Q' (if usePad then remBV != 0#64 else badRawBool remBV) m →
        Expr.Wp [] Q' Qret A
          (ifₕ .var usePad thenₕ Builders.cmp .ne (.var remBV) (size 0#64)
            elseₕ badRaw remBV) m := by
      intro Q' hQ'
      by_cases hP : usePad = true
      · refine wp_if_true hP ?_
        dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
        simpa only [hP, ↓reduceIte] using hQ'
      · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
        exact wp_if_false hPf (hBadRawWp remBV Q'
          (by simpa only [hPf, Bool.false_eq_true, ↓reduceIte] using hQ'))
    refine wp_let (hBadStep _ ?_)
    refine wp_if (wp_var (t := .bool) _ m ?_)
    have hBL := hBadLen usePad remBV hne hRemNat
    constructor
    · intro hBadBV; exact hNone (hBL.1 hBadBV)
    · intro hOkBV
      obtain ⟨hOkLen, hPadMod0⟩ := hBL.2 hOkBV
      have hSp := hSplit usePad hne hOkLen
      refine wp_let (wp_shrConst src.len blkShift hBlkShift m ?_)
      have hq : (src.len >>> blkShift.toNat).toNat = sbs.length / blkLen := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hBlkPow, hLenNat]
      refine wp_let (wp_fullBlocks usePad (src.len >>> blkShift.toNat) m ?_)
      let fbBV :=
        if usePad then (src.len >>> blkShift.toNat) - 1#64 else (src.len >>> blkShift.toNat)
      have hfbNat :
          fbBV.toNat = if usePad then sbs.length / blkLen - 1 else sbs.length / blkLen := by
        by_cases hP : usePad = true
        · simp only [fbBV, hP, ↓reduceIte]
          have hqPos : 0 < sbs.length / blkLen :=
            Nat.div_pos (Nat.le_of_dvd hPos (Nat.dvd_of_mod_eq_zero (hPadMod0 hP))) hBlkPos
          have hle1 : (1#64 : BitVec 64) ≤ src.len >>> blkShift.toNat := by
            rw [BitVec.le_def, hq]; exact hqPos
          rw [BitVec.toNat_sub_of_le hle1, hq]; rfl
        · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
          simp only [fbBV, hPf, Bool.false_eq_true, ↓reduceIte, hq]
      have hfbMul : fbBV.toNat * blkLen ≤ sbs.length := by
        rw [hfbNat]; cases usePad
        · simpa only [Bool.false_eq_true, ↓reduceIte] using Nat.div_mul_le_self sbs.length blkLen
        · simpa only [↓reduceIte] using
            Nat.le_trans (Nat.mul_le_mul_right blkLen (Nat.sub_le _ _))
              (Nat.div_mul_le_self sbs.length blkLen)
      have hBlkFbLt : blkLen * fbBV.toNat < 2 ^ 64 := by
        rw [Nat.mul_comm]; exact Nat.lt_of_le_of_lt hfbMul hSbsLt
      have hOutFbLt : outLen * fbBV.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hOutLeBlk) hBlkFbLt
      refine wp_let (wp_shlAdd fbBV outShift hOutShift m ?_)
      let fOutBV := (fbBV <<< outShift.toNat) + fbBV
      have hfOutNat : fOutBV.toNat = outLen * fbBV.toNat := by
        have hSh : (fbBV <<< outShift.toNat).toNat = 2 ^ outShift.toNat * fbBV.toNat := by
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
            (Nat.mul_le_mul_right _ (by omega : 2 ^ outShift.toNat ≤ outLen)) hOutFbLt)
        dsimp only [fOutBV]
        rw [BitVec.toNat_add, hSh, show 2 ^ outShift.toNat * fbBV.toNat + fbBV.toNat =
          outLen * fbBV.toNat by rw [hOutPow, Nat.add_mul, Nat.one_mul],
          Nat.mod_eq_of_lt hOutFbLt]
      refine wp_let (checkBlocksExpr_wp decChar flags fbBV blkShift blkLen
        hDecSpec hBlkShift hBlkPow hfbMul hm ?_ ?_)
      · intro hBlkBad
        refine wp_if_false rfl ?_
        apply hNone
        rw [hSp, ← hfbNat, hFullBad fbBV.toNat hfbMul hBlkBad]
      · intro hBlkOk
        refine wp_if_true rfl ?_
        obtain ⟨pref, hPref⟩ :=
          Option.isSome_iff_exists.mp (hFullGood fbBV.toNat hfbMul hBlkOk)
        have hPrefLen : pref.length = outLen * fbBV.toNat := hFullLen fbBV.toNat pref hPref
        have hSp' : ∀ r, decodeBytes usePad (sbs.drop (blkLen * fbBV.toNat)) = r →
            decodeBytes usePad sbs = match r with
              | some suf => some (pref ++ suf) | none => none := by
          intro r hr; rw [hSp, ← hfbNat, hPref, hr]; cases r <;> rfl
        refine wp_let (wp_shlConst fbBV blkShift hBlkShift m ?_)
        let baseBV := fbBV <<< blkShift.toNat
        have hBaseNat : baseBV.toNat = blkLen * fbBV.toNat := by
          dsimp only [baseBV]
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hBlkPow, Nat.mul_comm,
            Nat.mod_eq_of_lt hBlkFbLt]
        have hPadBound : usePad = true → baseBV.toNat + blkLen ≤ sbs.length := by
          intro hP
          have hMod := hPadMod0 hP
          have hqPos : 1 ≤ sbs.length / blkLen :=
            Nat.div_pos (Nat.le_of_dvd hPos (Nat.dvd_of_mod_eq_zero hMod)) hBlkPos
          have hDivEq := Nat.div_add_mod sbs.length blkLen
          rw [hMod, Nat.add_zero] at hDivEq
          rw [hBaseNat, hfbNat, hP]
          simp only [↓reduceIte]
          calc blkLen * (sbs.length / blkLen - 1) + blkLen
              = blkLen * (sbs.length / blkLen - 1 + 1) := (Nat.mul_succ _ _).symm
            _ = blkLen * (sbs.length / blkLen) := by rw [Nat.sub_add_cancel hqPos]
            _ ≤ sbs.length := Nat.le_of_eq hDivEq
        have hNcStep : ∀ Q' : Post .size,
            Q' (if usePad then padNcFn sbs baseBV.toNat else remBV) m →
            Expr.Wp [] Q' Qret A
              (ifₕ .var usePad thenₕ padNc src baseBV elseₕ .var remBV) m := by
          intro Q' hQ'
          by_cases hP : usePad = true
          · exact wp_if_true hP (hPadNcWp baseBV (hPadBound hP) Q'
              (by simpa only [hP, ↓reduceIte] using hQ'))
          · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
            exact wp_if_false hPf (wp_var (t := .size) remBV m
              (by simpa only [hPf, Bool.false_eq_true, ↓reduceIte] using hQ'))
        refine wp_let (hNcStep _ ?_)
        let ncBV := if usePad then padNcFn sbs baseBV.toNat else remBV
        refine wp_if (wp_cmpSize .eq ncBV 0#64 m ?_)
        constructor
        · intro hNc0BV
          have hNc0 : ncBV = 0#64 := eq_of_beq hNc0BV
          by_cases hP : usePad = true
          · have : padNcFn sbs baseBV.toNat = 0#64 := by
              simpa only [ncBV, hP, ↓reduceIte] using hNc0
            exact absurd this (hPadNcNe0 baseBV.toNat (hPadBound hP))
          · have hPf : usePad = false := Bool.eq_false_iff.mpr hP
            have hRem0 : sbs.length % blkLen = 0 := by
              have : remBV = 0#64 := by
                simpa only [ncBV, hPf, Bool.false_eq_true, ↓reduceIte] using hNc0
              rw [← hRemNat, this]; rfl
            refine wp_var (t := .size) fOutBV m ?_
            have hDivEq := Nat.div_add_mod sbs.length blkLen
            rw [hRem0, Nat.add_zero] at hDivEq
            have hfbEq : fbBV.toNat = sbs.length / blkLen := by
              simpa only [hPf, Bool.false_eq_true, ↓reduceIte] using hfbNat
            have hDrop0 : sbs.drop (blkLen * fbBV.toNat) = [] :=
              List.drop_eq_nil_of_le (by rw [hfbEq]; exact Nat.le_of_eq hDivEq.symm)
            have hOut := hSp' (some []) (by rw [hDrop0, hDecNil])
            simp only [List.append_nil] at hOut
            have hLeSbs : pref.length ≤ sbs.length := by
              rw [hPrefLen]; exact Nat.le_trans (Nat.mul_le_mul_right _ hOutLeBlk)
                (Nat.mul_comm blkLen fbBV.toNat ▸ hfbMul)
            have hBV : BitVec.ofNat 64 pref.length = fOutBV :=
              BitVec.eq_of_toNat_eq (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hLeSbs hSbsLt),
                  hPrefLen, hfOutNat])
            exact hBV ▸ hSome pref hOut hLeSbs
        · intro hNcNzBV
          have hNcNz : ncBV ≠ 0#64 := fun h => by
            rw [h] at hNcNzBV; exact absurd hNcNzBV (by decide)
          exact hTailWp usePad remBV fbBV fOutBV baseBV ncBV pref rfl hPos hSbsLt hOkLen
            hPadMod0 hRemNat hfbNat hfOutNat hBaseNat hPrefLen rfl hNcNz hSp'

/-- Strict RFC 4648 Base64 validation + byte-count core (`(src, flags) -> .size`), returning
`0xffffffffffffffff#64` if invalid, else decoded output length (`< 2^63`). -/
@[expose] public def b64ValidateCountBody {V L F retTy} (fDec : F [.u8, .u8] .u16)
    (src : V (.slice .u8)) (flags : V .u8) : Expr V L F retTy .size :=
  radixValidateCountCore 3#64 2#32 1#32 4
    (fun r4 => Builders.cmp .eq (.var r4) (size 1#64))
    (fun src base =>
      letₕ a2 := .sliceIndex (.var src) (.var base +ₕ size 2#64);
      letₕ a3 := .sliceIndex (.var src) (.var base +ₕ size 3#64);
      ifₕ hAnd (Builders.cmp .eq (.var a2) (u8 61#8))
        (Builders.cmp .eq (.var a3) (u8 61#8)) thenₕ size 2#64
      elseₕ ifₕ (Builders.cmp .eq (.var a3) (u8 61#8)) thenₕ size 3#64
      elseₕ size 4#64)
    (fun fDec src base flags nc fullOut =>
      letₕ pm := ifₕ (Builders.cmp .eq (.var nc) (size 2#64)) thenₕ size 0x0f#64
        elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 3#64)) thenₕ size 0x03#64
        elseₕ size 0#64;
      letₕ okRet := .var fullOut +ₕ (.var nc -ₕ size 1#64);
      tailCharsCheckExpr fDec src base flags nc pm okRet)
    fDec src flags

public theorem b64ValidateCountBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u8, .u8] .u16} {f₂ : F₂ [.u8, .u8] .u16}
    (hfDec : ⟨([.u8, .u8], .u16), f₁, f₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8} (hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (b64ValidateCountBody f₁ s₁ fl₁) (b64ValidateCountBody f₂ s₂ fl₂) :=
  radixValidateCountCore_wf 3#64 2#32 1#32 4 _ _ _
    (fun hr => .binop _ (.var hr) (.const _))
    (fun hs' hb' =>
      .let_ (.sliceIndex (.var hs') (.binop _ (.var hb') (.const _))) fun _ _ =>
      .let_ (.sliceIndex (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _)))
        fun _ _ =>
      .if_ (hAnd_wf (.binop _ (.var (by hare_mem)) (.const _))
          (.binop _ (.var (.head _)) (.const _))) (.const _)
        (.if_ (.binop _ (.var (.head _)) (.const _)) (.const _) (.const _)))
    (fun hfD hs' hb' hfl' hnc hfo =>
      .let_ (.if_ (.binop _ (.var hnc) (.const _)) (.const _)
        (.if_ (.binop _ (.var hnc) (.const _)) (.const _) (.const _))) fun _ _ =>
      .let_ (.binop _ (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
      tailCharsCheckExpr_wf hfD (by hare_mem) (by hare_mem) (by hare_mem)
        (by hare_mem) (.tail _ (.head _)) (.head _))
    hfDec hs hfl

/-- Strict RFC 4648 Base32 validation + byte-count core (`(src, flags) -> .size`), returning
`0xffffffffffffffff#64` if invalid, else decoded output length (`< 2^63`). -/
@[expose] public def b32ValidateCountBody {V L F retTy} (fDec : F [.u8, .u8] .u16)
    (src : V (.slice .u8)) (flags : V .u8) : Expr V L F retTy .size :=
  radixValidateCountCore 7#64 3#32 2#32 8
    (fun r8 => hOr (Builders.cmp .eq (.var r8) (size 1#64))
      (hOr (Builders.cmp .eq (.var r8) (size 3#64))
        (Builders.cmp .eq (.var r8) (size 6#64))))
    (fun src base =>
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
      elseₕ size 8#64)
    (fun fDec src base flags nc fullOut =>
      letₕ pm := ifₕ (Builders.cmp .eq (.var nc) (size 2#64)) thenₕ size 3#64
        elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 4#64)) thenₕ size 15#64
        elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 5#64)) thenₕ size 1#64
        elseₕ ifₕ (Builders.cmp .eq (.var nc) (size 7#64)) thenₕ size 7#64
        elseₕ size 0#64;
      letₕ outTail := ((.var nc <<ₕ u32 2#32) +ₕ .var nc) >>ₕ u32 3#32;
      letₕ okRet := .var fullOut +ₕ .var outTail;
      tailCharsCheckExpr fDec src base flags nc pm okRet)
    fDec src flags

public theorem b32ValidateCountBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u8, .u8] .u16} {f₂ : F₂ [.u8, .u8] .u16}
    (hfDec : ⟨([.u8, .u8], .u16), f₁, f₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv)
    {fl₁ : V₁ .u8} {fl₂ : V₂ .u8} (hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (b32ValidateCountBody f₁ s₁ fl₁) (b32ValidateCountBody f₂ s₂ fl₂) :=
  radixValidateCountCore_wf 7#64 3#32 2#32 8 _ _ _
    (fun hr => hOr_wf (.binop _ (.var hr) (.const _))
      (hOr_wf (.binop _ (.var hr) (.const _)) (.binop _ (.var hr) (.const _))))
    (fun hs' hb' =>
      .let_ (.sliceIndex (.var hs') (.binop _ (.var hb') (.const _))) fun _ _ =>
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
        (.if_ (.var (.head _)) (.const _) (.const _)))
    (fun hfD hs' hb' hfl' hnc hfo =>
      .let_ (.if_ (.binop _ (.var hnc) (.const _)) (.const _)
        (.if_ (.binop _ (.var hnc) (.const _)) (.const _)
          (.if_ (.binop _ (.var hnc) (.const _)) (.const _)
            (.if_ (.binop _ (.var hnc) (.const _)) (.const _) (.const _))))) fun _ _ =>
      .let_ (.binop _ (.binop _ (.binop _ (.var (by hare_mem)) (.const _))
        (.var (by hare_mem))) (.const _)) fun _ _ =>
      .let_ (.binop _ (.var (by hare_mem)) (.var (.head _))) fun _ _ =>
      tailCharsCheckExpr_wf hfD (by hare_mem) (by hare_mem) (by hare_mem)
        (by hare_mem) (.tail _ (.tail _ (.head _))) (.head _))
    hfDec hs hfl

public theorem b64DecodeBytes_badLen (isUrl usePad : Bool) :
    ∀ bs : List UInt8, bs ≠ [] →
    (if usePad then bs.length % 4 ≠ 0 else bs.length % 4 = 1) →
    b64DecodeBytes isUrl usePad bs = none
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by cases usePad <;> rfl
  | [_, _], _, hBad | [_, _, _], _, hBad => by
    cases usePad
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hBad; omega
    · dsimp only [b64DecodeBytes]; simp only [↓reduceIte]
  | a0 :: a1 :: a2 :: a3 :: rest, _, hBad => by
    cases hP : usePad
    · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hBad
      have hneR : rest ≠ [] := fun h => by
        subst h; simp only [List.length_cons, List.length_nil] at hBad; omega
      have ih := b64DecodeBytes_badLen isUrl false rest hneR
        (by simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hBad ⊢; omega)
      dsimp only [b64DecodeBytes]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih]
      cases b64DecodeChar isUrl a0 <;> first | rfl |
      cases b64DecodeChar isUrl a1 <;> first | rfl |
      cases b64DecodeChar isUrl a2 <;> first | rfl |
      cases b64DecodeChar isUrl a3 <;> rfl
    · simp only [hP, ↓reduceIte] at hBad
      have hneR : rest ≠ [] := fun h => by
        subst h; simp only [List.length_cons, List.length_nil] at hBad; omega
      have ih := b64DecodeBytes_badLen isUrl true rest hneR
        (by simp only [↓reduceIte, List.length_cons] at hBad ⊢; omega)
      dsimp only [b64DecodeBytes]
      simp only [Bool.and_true, List.isEmpty_eq_false_iff.mpr hneR, Bool.false_eq_true,
        ↓reduceIte, ih]
      cases b64DecodeChar isUrl a0 <;> first | rfl |
      cases b64DecodeChar isUrl a1 <;> first | rfl |
      cases b64DecodeChar isUrl a2 <;> first | rfl |
      cases b64DecodeChar isUrl a3 <;> rfl

attribute [local simp] bind_const_none some_bind

private theorem b64Tail2_spec (isUrl usePad : Bool) (c0 c1 : UInt8) (t : List UInt8)
    (ht : if usePad then t = [c0, c1, 61, 61] else t = [c0, c1]) :
    ((b64DecodeChar isUrl c0 = none ∨ b64DecodeChar isUrl c1 = none) →
      b64DecodeBytes isUrl usePad t = none) ∧
    (∀ d0 d1, b64DecodeChar isUrl c0 = some d0 → b64DecodeChar isUrl c1 = some d1 →
      (d1.toNat % 16 ≠ 0 → b64DecodeBytes isUrl usePad t = none) ∧
      (d1.toNat % 16 = 0 → ∃ bs, b64DecodeBytes isUrl usePad t = some bs ∧ bs.length = 1)) := by
  cases usePad <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht <;> subst ht <;>
    dsimp only [b64DecodeBytes, List.isEmpty_nil]
  · refine ⟨by rintro (h | h) <;> simp [h], fun d0 d1 h0 h1 => ?_⟩
    simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, some_bind]
    exact ⟨fun hne => by simp [beq_false_of_ne hne], fun hz => by simp [hz]⟩
  · refine ⟨by rintro (h | h) <;> simp [h], fun d0 d1 h0 h1 => ?_⟩
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, h0, h1, some_bind]
    exact ⟨fun hne => by simp [beq_false_of_ne hne], fun hz => by simp [hz]⟩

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
  cases usePad <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht <;> subst ht <;>
    dsimp only [b64DecodeBytes, List.isEmpty_nil]
  · refine ⟨by rintro (h | h | h) <;> simp [h], fun d0 d1 d2 h0 h1 h2 => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, h0, h1, h2, some_bind]
    exact ⟨fun hne => by simp [beq_false_of_ne hne], fun hz => by simp [hz]⟩
  · have hc2 : (c2 == 61) = false := beq_false_of_ne (hne2 rfl)
    have hnc2 : (c2 != 61) = true := bne_iff_ne.mpr (hne2 rfl)
    refine ⟨by rintro (h | h | h) <;> simp [hc2, hnc2, h], fun d0 d1 d2 h0 h1 h2 => ?_⟩
    simp only [Bool.and_true, hc2, hnc2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      h0, h1, h2, some_bind]
    exact ⟨fun hne => by simp [beq_false_of_ne hne], fun hz => by simp [hz]⟩

private theorem b64Tail4_spec (isUrl : Bool) (c0 c1 c2 c3 : UInt8) (hne3 : c3 ≠ 61) :
    ((b64DecodeChar isUrl c0 = none ∨ b64DecodeChar isUrl c1 = none ∨
        b64DecodeChar isUrl c2 = none ∨ b64DecodeChar isUrl c3 = none) →
      b64DecodeBytes isUrl true [c0, c1, c2, c3] = none) ∧
    (∀ d0 d1 d2 d3, b64DecodeChar isUrl c0 = some d0 → b64DecodeChar isUrl c1 = some d1 →
      b64DecodeChar isUrl c2 = some d2 → b64DecodeChar isUrl c3 = some d3 →
      ∃ bs, b64DecodeBytes isUrl true [c0, c1, c2, c3] = some bs ∧ bs.length = 3) := by
  have hc3 : (c3 == 61) = false := beq_false_of_ne hne3
  dsimp only [b64DecodeBytes, List.isEmpty_nil]
  refine ⟨by rintro (h | h | h | h) <;> simp [hc3, h], fun d0 d1 d2 d3 h0 h1 h2 h3 => ?_⟩
  simp only [Bool.and_true, hc3, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    h0, h1, h2, h3, some_bind]
  exact ⟨_, rfl, rfl⟩

private def b64PadNcFn (sbs : List UInt8) (b : Nat) : BitVec 64 :=
  let a2 := sbs.getD (b + 2) 0
  let a3 := sbs.getD (b + 3) 0
  if a2.toBitVec == 61#8 && a3.toBitVec == 61#8 then 2#64
  else if a3.toBitVec == 61#8 then 3#64 else 4#64

private theorem wp_padNc_b64 {retTy : HareTy} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} {src : SliceVal} {sbs : List UInt8} {R : _root_.Mem 64 → Prop}
    {m : _root_.Mem 64} (base : BitVec 64) (hb : base.toNat + 4 ≤ sbs.length)
    (hm : (sliceBytes src sbs ⋆ R) m) (hQ : Q (b64PadNcFn sbs base.toNat) m) :
    Expr.Wp [] Q Qret A
      (letₕ a2 := .sliceIndex (.var src) (.var base +ₕ size 2#64);
       letₕ a3 := .sliceIndex (.var src) (.var base +ₕ size 3#64);
       ifₕ hAnd (Builders.cmp .eq (.var a2) (u8 61#8))
         (Builders.cmp .eq (.var a3) (u8 61#8)) thenₕ size 2#64
       elseₕ ifₕ (Builders.cmp .eq (.var a3) (u8 61#8)) thenₕ size 3#64
       elseₕ size 4#64) m := by
  have hidx2 : base.toNat + (2#64 : BitVec 64).toNat < sbs.length := by
    rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; omega
  have hidx3 : base.toNat + (3#64 : BitVec 64).toNat < sbs.length := by
    rw [show (3#64 : BitVec 64).toNat = 3 from rfl]; omega
  refine wp_let (wp_sliceIndex_off base 2#64 hidx2 hm ?_)
  refine wp_let (wp_sliceIndex_off base 3#64 hidx3 hm ?_)
  refine wp_if (wp_hAnd_cmpU8 _ _ 61#8 61#8 m ?_)
  dsimp only [b64PadNcFn] at hQ
  have ha2 : sbs.getD (base.toNat + 2) 0 = sbs[base.toNat + (2#64).toNat]'hidx2 :=
    getD_eq_getElem (by omega)
  have ha3 : sbs.getD (base.toNat + 3) 0 = sbs[base.toNat + (3#64).toNat]'hidx3 :=
    getD_eq_getElem (by omega)
  rw [ha2, ha3] at hQ
  constructor
  · intro h22; exact wp_const (t := .size) 2#64 m (by simpa only [h22, ↓reduceIte] using hQ)
  · intro hn22
    refine wp_if ?_
    dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
    rw [hn22] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
    exact ⟨fun h3 => by simpa only [h3, ↓reduceIte] using hQ,
      fun hn3 => by simpa only [hn3, Bool.false_eq_true, ↓reduceIte] using hQ⟩

private theorem wp_okRet_b64 {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (fullOut nc : BitVec 64) (m : _root_.Mem 64)
    (hQ : Q (fullOut + (nc - 1#64)) m) :
    Expr.Wp ρ Q Qret A (.var fullOut +ₕ (.var nc -ₕ size 1#64)) m := by
  dsimp only [Expr.Wp, BinOp.wp]; exact hQ

private theorem b64Validate_tail_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} {src : SliceVal} {sbs pref : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (flags : BitVec 8) (isUrl usePad : Bool) (fbBV fOutBV baseBV ncBV : BitVec 64)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(b64DecodeChar isUrl c).isSome →
        (∀ d, b64DecodeChar isUrl c = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c, ()⟩ m' Q' A')
    (hm : (sliceBytes src sbs ⋆ R) m) (hSbsLt : sbs.length < 2 ^ 64)
    (hfOutNat : fOutBV.toNat = 3 * fbBV.toNat) (hBaseNat : baseBV.toNat = 4 * fbBV.toNat)
    (hPrefLen : pref.length = 3 * fbBV.toNat)
    (hSp' : ∀ r, b64DecodeBytes isUrl usePad (sbs.drop (4 * fbBV.toNat)) = r →
      b64DecodeBytes isUrl usePad sbs = match r with
        | some suf => some (pref ++ suf) | none => none)
    (hCls : (∃ c0 c1, ncBV = 2#64 ∧ baseBV.toNat + 2 ≤ sbs.length ∧
        (if usePad then sbs.drop baseBV.toNat = [c0, c1, 61, 61]
          else sbs.drop baseBV.toNat = [c0, c1]) ∧
        ∃ h01 : baseBV.toNat + 1 < sbs.length,
          c0 = sbs[baseBV.toNat]'(by omega) ∧ c1 = sbs[baseBV.toNat + 1]'h01) ∨
      (∃ c0 c1 c2, ncBV = 3#64 ∧ baseBV.toNat + 3 ≤ sbs.length ∧
        (if usePad then sbs.drop baseBV.toNat = [c0, c1, c2, 61]
          else sbs.drop baseBV.toNat = [c0, c1, c2]) ∧
        (usePad = true → c2 ≠ 61) ∧
        ∃ h02 : baseBV.toNat + 2 < sbs.length,
          c0 = sbs[baseBV.toNat]'(by omega) ∧ c1 = sbs[baseBV.toNat + 1]'(by omega) ∧
          c2 = sbs[baseBV.toNat + 2]'h02) ∨
      (∃ c0 c1 c2 c3, usePad = true ∧ ncBV = 4#64 ∧ baseBV.toNat + 4 = sbs.length ∧
        sbs.drop baseBV.toNat = [c0, c1, c2, c3] ∧ c3 ≠ 61 ∧
        ∃ h03 : baseBV.toNat + 3 < sbs.length,
          c0 = sbs[baseBV.toNat]'(by omega) ∧ c1 = sbs[baseBV.toNat + 1]'(by omega) ∧
          c2 = sbs[baseBV.toNat + 2]'(by omega) ∧ c3 = sbs[baseBV.toNat + 3]'h03))
    {Q : Post .size} {Qret : Post retTy} {A : AbortPost}
    (hNone : b64DecodeBytes isUrl usePad sbs = none → Q 0xffffffffffffffff#64 m)
    (hSome : ∀ out, b64DecodeBytes isUrl usePad sbs = some out →
      out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m) :
    Expr.Wp [] Q Qret A
      (letₕ pm := ifₕ (Builders.cmp .eq (.var ncBV) (size 2#64)) thenₕ size 0x0f#64
        elseₕ ifₕ (Builders.cmp .eq (.var ncBV) (size 3#64)) thenₕ size 0x03#64
        elseₕ size 0#64;
      letₕ okRet := .var fOutBV +ₕ (.var ncBV -ₕ size 1#64);
      tailCharsCheckExpr fDec src baseBV flags ncBV pm okRet) m := by
  refine wp_let (wp_if_cmpEq_size ncBV 2#64 0x0f#64 _ m
    (fun _ => wp_if_cmpEq_size ncBV 3#64 0x03#64 _ m (fun _ => wp_const (t := .size) 0#64 m)) ?_)
  refine wp_let (wp_okRet_b64 fOutBV ncBV m ?_)
  rcases hCls with ⟨c0, c1, rfl, hBnd, ht, _, rfl, rfl⟩ |
      ⟨c0, c1, c2, rfl, hBnd, ht, hne2, _, rfl, rfl, rfl⟩ |
      ⟨c0, c1, c2, c3, hUp, rfl, hBnd, ht, hne3, _, rfl, rfl, rfl, rfl⟩
  · refine tailCharsCheckExpr_wp (b64DecodeChar isUrl) flags baseBV 2#64 _ _
      hDecSpec (by decide) (by decide) hBnd hm ?_ ?_
    · intro ⟨k, hk, _, hnone⟩
      have hts := (b64Tail2_spec isUrl usePad _ _ (sbs.drop baseBV.toNat) ht).1 (by
        rcases (show k = 0 ∨ k = 1 by
          rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at hk; omega) with rfl | rfl
        · left; simpa only [Nat.add_zero] using hnone
        · right; exact hnone)
      exact hNone (hSp' none (hBaseNat ▸ hts))
    · intro dLast hPre hLast
      obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp (hPre 0 (by omega) (by decide))
      have hts := (b64Tail2_spec isUrl usePad _ _ (sbs.drop baseBV.toNat) ht).2
        d0 dLast (by simpa only [Nat.add_zero] using hd0) hLast
      exact radix_tail_mask_ok (mask := 15) (tailLen := 1) (by decide) hSp'
        (hBaseNat ▸ hts) (hfOutNat.trans hPrefLen.symm) rfl
        (by rw [hPrefLen]; omega) hSbsLt hNone hSome
  · refine tailCharsCheckExpr_wp (b64DecodeChar isUrl) flags baseBV 3#64 _ _
      hDecSpec (by decide) (by decide) hBnd hm ?_ ?_
    · intro ⟨k, hk, _, hnone⟩
      have hts := (b64Tail3_spec isUrl usePad _ _ _ (sbs.drop baseBV.toNat) ht hne2).1 (by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by
          rw [show (3#64 : BitVec 64).toNat = 3 from rfl] at hk; omega) with rfl | rfl | rfl
        · left; simpa only [Nat.add_zero] using hnone
        · right; left; exact hnone
        · right; right; exact hnone)
      exact hNone (hSp' none (hBaseNat ▸ hts))
    · intro dLast hPre hLast
      obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp (hPre 0 (by omega) (by decide))
      obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp (hPre 1 (by omega) (by decide))
      have hts := (b64Tail3_spec isUrl usePad _ _ _ (sbs.drop baseBV.toNat) ht hne2).2
        d0 d1 dLast (by simpa only [Nat.add_zero] using hd0) hd1 hLast
      exact radix_tail_mask_ok (mask := 3) (tailLen := 2) (by decide) hSp'
        (hBaseNat ▸ hts) (hfOutNat.trans hPrefLen.symm) rfl
        (by rw [hPrefLen]; omega) hSbsLt hNone hSome
  · subst hUp
    refine tailCharsCheckExpr_wp (b64DecodeChar isUrl) flags baseBV 4#64 _ _
      hDecSpec (by decide) (by decide) (Nat.le_of_eq hBnd) hm ?_ ?_
    · intro ⟨k, hk, _, hnone⟩
      have hts := (b64Tail4_spec isUrl
        (sbs[baseBV.toNat]'(by omega)) (sbs[baseBV.toNat + 1]'(by omega))
        (sbs[baseBV.toNat + 2]'(by omega)) (sbs[baseBV.toNat + 3]'(by omega)) hne3).1 (by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by
          rw [show (4#64 : BitVec 64).toNat = 4 from rfl] at hk; omega) with rfl | rfl | rfl | rfl
        · left; simpa only [Nat.add_zero] using hnone
        · right; left; exact hnone
        · right; right; left; exact hnone
        · right; right; right; exact hnone)
      exact hNone (hSp' none (by rw [← hBaseNat, ht]; exact hts))
    · intro dLast hPre hLast
      obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp (hPre 0 (by omega) (by decide))
      obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp (hPre 1 (by omega) (by decide))
      obtain ⟨d2, hd2⟩ := Option.isSome_iff_exists.mp (hPre 2 (by omega) (by decide))
      obtain ⟨bs, hbs, hbsLen⟩ := (b64Tail4_spec isUrl _ _ _ _ hne3).2
        d0 d1 d2 dLast (by simpa only [Nat.add_zero] using hd0) hd1 hd2 hLast
      exact radix_tail_mask_ok (mask := 0) (tailLen := 3) (by decide) hSp'
        ⟨fun hne => absurd (Nat.mod_one dLast.toNat) hne,
         fun _ => ⟨bs, by rw [← hBaseNat, ht]; exact hbs, hbsLen⟩⟩
        (hfOutNat.trans hPrefLen.symm) rfl (by rw [hPrefLen]; omega) hSbsLt hNone hSome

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
  let isUrl := (flags &&& 1#8) != 0#8
  refine radixValidateCountCore_wp (Qret := Qret) (A := A) 3#64 2#32 1#32 4 3 _ _ _
    (b64DecodeChar isUrl) (b64DecodeFull isUrl) (b64DecodeBytes isUrl)
    (fun r4 => r4 == 1#64) (fun u n => if u then n % 4 = 0 else n % 4 ≠ 1) b64PadNcFn
    flags hDecSpec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => rfl) (fun r _ h => wp_cmpSize .eq r 1#64 m h)
    (fun u rBV hne hr4 => by
      cases u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun h => b64DecodeBytes_badLen isUrl false sbs hne ?_,
          fun h => ⟨fun hm1 => ?_, fun hT => by cases hT⟩⟩
        · rw [← hr4, eq_of_beq h]; rfl
        · have : rBV = 1#64 := BitVec.eq_of_toNat_eq (hr4.trans hm1)
          rw [this] at h; cases h
      · simp only [↓reduceIte]
        refine ⟨fun h => b64DecodeBytes_badLen isUrl true sbs hne fun hm0 => ?_,
          fun h => ?_⟩
        · have : rBV = 0#64 := BitVec.eq_of_toNat_eq (hr4.trans hm0)
          rw [this] at h; cases h
        · have hz : rBV = 0#64 := by
            cases hb : (rBV == 0#64) with
            | true => exact eq_of_beq hb
            | false => simp only [bne, hb, Bool.not_false] at h; cases h
          have hm0 : sbs.length % 4 = 0 := by rw [← hr4, hz]; rfl
          exact ⟨hm0, fun _ => hm0⟩)
    (fun u hne hOk => b64DecodeBytes_split isUrl u sbs hne hOk)
    (fun q full hF => b64DecodeFull_length isUrl q sbs full hF)
    (fun q hMul ⟨b, hb, k, hk, hkb, hnone⟩ => by
      cases hF : b64DecodeFull isUrl q sbs
      · rfl
      · exfalso
        have h4 := (b64DecodeFull_isSome_iff isUrl q sbs (Nat.mul_comm q 4 ▸ hMul)).mp
          (by rw [hF]; rfl) b (by omega) hb
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
        · have h0 : b64DecodeChar isUrl (sbs[4 * b]'(by omega)) = none := by
            simpa only [Nat.mul_comm b 4, Nat.add_zero] using hnone
          rw [h0] at h4; exact absurd h4.1 (by decide)
        · have h1 : b64DecodeChar isUrl (sbs[4 * b + 1]'(by omega)) = none := by
            simpa only [Nat.mul_comm b 4] using hnone
          rw [h1] at h4; exact absurd h4.2.1 (by decide)
        · have h2 : b64DecodeChar isUrl (sbs[4 * b + 2]'(by omega)) = none := by
            simpa only [Nat.mul_comm b 4] using hnone
          rw [h2] at h4; exact absurd h4.2.2.1 (by decide)
        · have h3 : b64DecodeChar isUrl (sbs[4 * b + 3]'(by omega)) = none := by
            simpa only [Nat.mul_comm b 4] using hnone
          rw [h3] at h4; exact absurd h4.2.2.2 (by decide))
    (fun q hMul hBlkOk => (b64DecodeFull_isSome_iff isUrl q sbs (Nat.mul_comm q 4 ▸ hMul)).mpr
      fun k _ hkb => by
        obtain ⟨_, h0⟩ := hBlkOk k hkb 0 (by decide)
        obtain ⟨_, h1⟩ := hBlkOk k hkb 1 (by decide)
        obtain ⟨_, h2⟩ := hBlkOk k hkb 2 (by decide)
        obtain ⟨_, h3⟩ := hBlkOk k hkb 3 (by decide)
        exact ⟨by simpa only [Nat.mul_comm k 4, Nat.add_zero] using h0,
          by simpa only [Nat.mul_comm k 4] using h1,
          by simpa only [Nat.mul_comm k 4] using h2,
          by simpa only [Nat.mul_comm k 4] using h3⟩)
    (fun baseBV hb _ h => wp_padNc_b64 baseBV hb hm h)
    (fun b _ => by
      dsimp only [b64PadNcFn]
      split
      · decide
      · split <;> decide)
    (fun usePad remBV fbBV fOutBV baseBV ncBV pref hUp hPos hSbsLt hOkLen hPadMod0 hRemNat
        hfbNat hfOutNat hBaseNat hPrefLen hNcEq hNcNz hSp' => by
      refine b64Validate_tail_wp flags isUrl usePad fbBV fOutBV baseBV ncBV
        hDecSpec hm hSbsLt hfOutNat hBaseNat hPrefLen hSp' ?_
        (hUp ▸ hNone) (hUp ▸ hSome)
      cases hP : usePad
      · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hOkLen hfbNat hNcEq ⊢
        subst hNcEq
        have hRemNz : sbs.length % 4 ≠ 0 := fun h0 =>
          hNcNz (BitVec.eq_of_toNat_eq (hRemNat.trans h0))
        have hBaseAdd : baseBV.toNat + sbs.length % 4 = sbs.length := by
          rw [hBaseNat, hfbNat]; exact Nat.div_add_mod sbs.length 4
        rcases (show sbs.length % 4 = 2 ∨ sbs.length % 4 = 3 by omega) with hm2 | hm3
        · left
          refine ⟨_, _, BitVec.eq_of_toNat_eq (hRemNat.trans hm2), by omega,
            list_drop_end2 baseBV.toNat sbs (by omega), by omega, rfl, rfl⟩
        · right; left
          refine ⟨_, _, _, BitVec.eq_of_toNat_eq (hRemNat.trans hm3), by omega,
            list_drop_end3 baseBV.toNat sbs (by omega),
            fun h => False.elim h, by omega, rfl, rfl, rfl⟩
      · simp only [hP, ↓reduceIte] at hOkLen hfbNat hNcEq ⊢
        have hBaseLen : baseBV.toNat + 4 = sbs.length := by rw [hBaseNat, hfbNat]; omega
        have hDrop4 := list_drop_end4 baseBV.toNat sbs hBaseLen
        let c0 := sbs[baseBV.toNat]'(by omega)
        let c1 := sbs[baseBV.toNat + 1]'(by omega)
        let c2 := sbs[baseBV.toNat + 2]'(by omega)
        let c3 := sbs[baseBV.toNat + 3]'(by omega)
        have hNcDef : ncBV = (if (c2 == 61) && (c3 == 61) then 2#64
            else if c3 == 61 then 3#64 else 4#64) := by
          rw [hNcEq]; dsimp only [b64PadNcFn]
          rw [getD_eq_getElem (by omega), getD_eq_getElem (by omega),
            show (61#8 : BitVec 8) = (61 : UInt8).toBitVec from rfl,
            u8_toBV_beq, u8_toBV_beq]
        by_cases hc3 : c3 = 61
        · by_cases hc2 : c2 = 61
          · left
            have h2 : ncBV = 2#64 := by rw [hNcDef, hc2, hc3]; rfl
            exact ⟨c0, c1, h2, by omega,
              by rw [hDrop4]; simp only [c2, c3] at hc2 hc3; rw [hc2, hc3], by omega, rfl, rfl⟩
          · right; left
            have h3 : ncBV = 3#64 := by
              rw [hNcDef, beq_false_of_ne hc2, hc3]; rfl
            exact ⟨c0, c1, c2, h3, by omega, by rw [hDrop4]; simp only [c3] at hc3; rw [hc3],
              fun _ => hc2, by omega, rfl, rfl, rfl⟩
        · right; right
          have h4 : ncBV = 4#64 := by
            rw [hNcDef, beq_false_of_ne hc3, Bool.and_false]; rfl
          exact ⟨c0, c1, c2, c3, trivial, h4, hBaseLen, hDrop4, hc3,
            by omega, rfl, rfl, rfl, rfl⟩)
    hm hNone hSome

end LeanQbe.T.Frontend.Hare.Std
