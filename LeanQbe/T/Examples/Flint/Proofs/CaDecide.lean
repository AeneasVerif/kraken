/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
import LeanQbe.T.Examples.Flint.Proofs.CaDecideLogBody
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for Calcium Decision Engine (`Flint/Proofs/CaDecide.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_ext_is_i` (Fn 53), `ca_simplify_logs_is_zero` (Fn 55), `ca_check_is_zero` (Fn 56), and
`ca_check_equal` (Fn 57) of `Flint/Src/Ca.lean`.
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
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

public section

private theorem caReadPre_mono_cd {L : CaCtxLayout} {st1 st2 : PoolState} {cs1 cs2 : CaCtxState}
    {p : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st1.Extends st2) (hcs : cs1.Extends cs2) (h : CaReadPre L st1 cs1 p x R m) :
    CaReadPre L st2 cs2 p x R m := ⟨CaReadable.mono hst hcs h.1, h.2⟩

private theorem caReadPairPre_mono_cd {L : CaCtxLayout} {st1 st2 : PoolState}
    {cs1 cs2 : CaCtxState} {px py : BitVec 64} {x y : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st1.Extends st2) (hcs : cs1.Extends cs2) (h : CaReadPairPre L st1 cs1 px py x y R m) :
    CaReadPairPre L st2 cs2 px py x y R m :=
  ⟨CaReadable.mono hst hcs h.1, CaReadable.mono hst hcs h.2.1, h.2.2⟩

private theorem caFullSlot_of_reg144_cd {p : BitVec 64} {m : Mem 64} (h : region p 144 m) :
    CaFullSlot p m := caHdrSlot_to_caFullSlot h

private theorem bv64_shl_one_gt_cd {pr lim : BitVec 64}
    (hge : 64 ≤ pr.toNat) (hle : pr.toNat ≤ lim.toNat) (hlim : lim.toNat ≤ 16777216) :
    pr.toNat < (pr <<< (1 : BitVec 64)).toNat := by
  have hsh : (pr <<< (1 : BitVec 64)).toNat = (pr.toNat * 2) % 2 ^ 64 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [hsh, Nat.mod_eq_of_lt (by omega)]; omega

private theorem creal_neg_one_not_pos_cd (h : (0 : CReal) < -1) : False :=
  CReal.zero_lt_one.2 (CReal.le_antisymm CReal.zero_lt_one.1 (by grind))

private theorem cComplex_mul_i_eq_zero_cd {z : CComplex}
    (h : CComplex.cMul (0, 1) z = (0, 0)) : z = (0, 0) := by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [CComplex.cMul] at h1 h2; apply CComplex.ext <;> dsimp only <;> grind

private theorem cComplex_sub_eq_zero_cd {a b : CComplex}
    (h : CComplex.cSub a b = (0, 0)) : a = b := by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [CComplex.cSub] at h1 h2; apply CComplex.ext <;> grind

private theorem cComplex_sub_self_cd (a : CComplex) : CComplex.cSub a a = (0, 0) := by
  apply CComplex.ext <;> simp only [CComplex.cSub] <;> grind

private theorem ca_eval_acb_pre_of_full {L : CaCtxLayout} {ctx tmp ball xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {tmpE x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st tmp tmpE ⋆ AcbSlot ball ⋆
           CaReadPre L st cs xPtr x R) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ AcbSlot ball ⋆
      CaReadPre L st cs tmp tmpE (CaFullAt st tmp tmpE ⋆ CaReadPre L st cs xPtr x R)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp (fperm% hm :
    (CaCtxFullAt L ctx st ar cs ⋆
      (AcbSlot ball ⋆ (CaFullAt st tmp tmpE ⋆ CaReadPre L st cs xPtr x R))) m)
  obtain ⟨mBall, mO, rfl, hdB, hBall, hO⟩ := sep_iff.mp hB
  have hRdT : CaReadPre L st cs tmp tmpE (CaFullAt st tmp tmpE ⋆ CaReadPre L st cs xPtr x R) mO :=
    ⟨Or.inl (caFullAt_to_caReads (fperm% hO)), hO⟩
  exact fperm% (sep_iff.mpr ⟨mCtx, mBall.union mO, hu, hd, hCtx,
    sep_iff.mpr ⟨mBall, mO, rfl, hdB, hBall, hRdT⟩⟩)

/-! ## 1. `ca_ext_is_i_wp` (Fn 53) -/

theorem ca_ext_is_i_wp (Γ : Env) (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec) :
    ∀ xs m Q X, caExtIsIFullSpec xs m Q X → Func.wp Γ ca_ext_is_i.body xs m Q X := by
  rintro ⟨ctx, extIdx, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, e, R, hst, har, hGet, hm, hQ⟩
  obtain ⟨hcsWf, hUnp⟩ := caCtxFullAt_unpack hm
  obtain ⟨_, _, _, hUnpQ⟩ := caQqbarCtxPtrs_unpack (fperm% hUnp :
    (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
      _) m)
  have hlt : extIdx.toNat < cs.exts.length := (List.getElem?_eq_some_iff.mp hGet).1
  have heEq : cs.exts[extIdx.toNat]'hlt = e :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hGet)
  have heWf : e.WfAt cs extIdx.toNat := by
    rw [← heEq]; exact hcsWf.2.2.2.2.2.1 extIdx.toNat hlt
  have heBv : BitVec.ofNat 64 extIdx.toNat = extIdx :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt extIdx.isLt])
  have hmul224 : extIdx * 224 = BitVec.ofNat 64 (224 * extIdx.toNat) := by
    conv => lhs; rw [← heBv]
    exact bv64_mul_224_eq extIdx.toNat
  obtain ⟨mEx, mPoolRest, huEx, hdEx, hExArr, hPoolRest⟩ := sep_iff.mp (fperm% hUnpQ :
    (CaExtArrayAt st L.extsPtr cs.exts ⋆ (BiPool.At L.poolPtr st ⋆ _)) m)
  obtain ⟨F1, hEx1⟩ := caExtArrayAt_split_elem hlt (fperm% hExArr :
    (CaExtArrayAt st L.extsPtr cs.exts ⋆ emp) mEx)
  rw [heEq] at hEx1
  have hExt0 : ∃ FR : Mem 64 → Prop,
      (CaExtFullAt st (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat)) e ⋆
        (BiPool.At L.poolPtr st ⋆ FR)) m :=
    ⟨_, fperm% (sep_iff.mpr ⟨mEx, mPoolRest, huEx, hdEx, hEx1, hPoolRest⟩)⟩
  obtain ⟨_, hExt0'⟩ := hExt0
  obtain ⟨mE, mF, huE, hdE, ⟨hash, auxFlag, hECells⟩, hF⟩ := sep_iff.mp hExt0'
  have hExtFlat := sep_iff.mpr ⟨mE, mF, huE, hdE, hECells, hF⟩
  have hldKind : loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat)) =
      some (caExtTag e.kind) := loadVal_cell64 (fperm% hExtFlat)
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, ca_ext_is_i, ca_ext_is_i_body]
  fsteps_straight; refine ⟨L.extsPtr, caCtxFullAt_load_exts hm, ?_⟩
  fsteps_straight; rw [hmul224]
  refine ⟨L.polyPtr, caCtxFullAt_load_poly hm, ?_⟩
  fsteps_straight; refine ⟨L.poolPtr, caCtxFullAt_load_pool hm, ?_⟩
  fsteps_straight; refine ⟨caExtTag e.kind, hldKind, ?_⟩
  cases hKind : e.kind with
  | constPi | constLog2 | expOf _ | sqrtOf _ | logOf _ | atanOf _ | atanhOf _ =>
    dsimp only [caExtTag]; fguard; fsteps_straight; exact hRet0
  | qqbar poly z =>
    dsimp only [caExtTag]; fguard
    rw [hKind] at hExtFlat; dsimp only at hExtFlat
    obtain ⟨mPoly, mOP, huP, hdP, ⟨_, cPtr, hs, tail, hhsLen, htotLt, hListDen, hPolyCells⟩, hOP⟩ :=
      sep_iff.mp (fperm% hExtFlat :
        (FmpzPolyAt st (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64) poly ⋆ _) m)
    have hPFlat := sep_iff.mpr ⟨mPoly, mOP, huP, hdP, hPolyCells, hOP⟩
    have hldLen : loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 40#64) =
        some (BitVec.ofNat 64 poly.length) := by
      have h := loadVal_cell64 (fperm% hPFlat :
        (cell64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64 + 8#64)
          (BitVec.ofNat 64 poly.length) ⋆ _) m)
      rwa [show L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64 + 8#64 =
        L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 40#64 by rw [BitVec.add_assoc]; rfl] at h
    fsteps_straight; refine ⟨BitVec.ofNat 64 poly.length, hldLen, ?_⟩
    fguard_ok hRet0 => hlenEq3
    have hlen3 : poly.length = 3 := by
      have := congrArg BitVec.toNat hlenEq3
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (3#64 : BitVec 64).toNat = 3 from rfl] at this
    have hldCPtr : loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64) =
        some cPtr := loadVal_cell64 (fperm% hPFlat)
    have hldH0 : loadVal m i64 (cPtr + 0#64) = some (hs[0]'(by omega)) := by
      have h := loadVal_array64 (i := 0) (by simp; omega : 0 < (hs ++ tail).length)
        (fperm% hPFlat : (array64 cPtr (hs ++ tail) ⋆ _) m)
      rw [List.getElem_append_left (by omega)] at h
      simpa only [Nat.mul_zero] using h
    have hldH1 : loadVal m i64 (cPtr + 8#64) = some (hs[1]'(by omega)) := by
      have h := loadVal_array64 (i := 1) (by simp; omega : 1 < (hs ++ tail).length)
        (fperm% hPFlat : (array64 cPtr (hs ++ tail) ⋆ _) m)
      rw [List.getElem_append_left (by omega)] at h
      simpa only [show 8 * 1 = 8 by decide] using h
    have hldH2 : loadVal m i64 (cPtr + 16#64) = some (hs[2]'(by omega)) := by
      have h := loadVal_array64 (i := 2) (by simp; omega : 2 < (hs ++ tail).length)
        (fperm% hPFlat : (array64 cPtr (hs ++ tail) ⋆ _) m)
      rw [List.getElem_append_left (by omega)] at h
      simpa only [show 8 * 2 = 16 by decide] using h
    obtain ⟨Fp, hSpP, _, _⟩ := caCtxFullAt_split_pool hm
    have hOneDen : BigInt.Denotes st 3#64 1 :=
      Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
    fsteps_straight; refine ⟨cPtr, hldCPtr, ?_⟩
    fsteps_straight; refine ⟨hs[0]'(by omega), hldH0, ?_⟩
    refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨st, poly[0]'(by omega), 1, _, hst,
      bigIntListDenotes_getElem hListDen 0 (by omega) (by omega), hOneDen, fperm% hSpP, ?_⟩
    dsimp only; fguard_split hc0Eq _
    · have hp0 : poly[0]'(by omega) = 1 := cmpInt64_eq_zero_iff.mp hc0Eq
      fsteps_straight; refine ⟨cPtr, hldCPtr, ?_⟩
      fsteps_straight; refine ⟨hs[1]'(by omega), hldH1, ?_⟩
      fguard_split hh1Eq _
      · have hp1 : poly[1]'(by omega) = 0 :=
          (bigInt_denotes_zero_iff
            (bigIntListDenotes_getElem hListDen 1 (by omega) (by omega))).mp hh1Eq
        fsteps_straight; refine ⟨cPtr, hldCPtr, ?_⟩
        fsteps_straight; refine ⟨hs[2]'(by omega), hldH2, ?_⟩
        refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨st, poly[2]'(by omega), 1, _, hst,
          bigIntListDenotes_getElem hListDen 2 (by omega) (by omega), hOneDen, fperm% hSpP, ?_⟩
        dsimp only; fguard_split hc2Eq _
        · have hp2 : poly[2]'(by omega) = 1 := cmpInt64_eq_zero_iff.mp hc2Eq
          obtain ⟨mAcb, mOA, huA, hdA, hAcb, hOA⟩ := sep_iff.mp (fperm% hExtFlat :
            (AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 136#64) e.enc ⋆ _) m)
          unfold AcbAt at hAcb
          have hAFlat := sep_iff.mpr ⟨mAcb, mOA, huA, hdA, hAcb, hOA⟩
          have hArbIm : ∃ FIm : Mem 64 → Prop, (BiPool.At L.poolPtr st ⋆
              ArbAt st (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 176#64) e.enc.2 ⋆
              FIm) m := by
            have h1 : ∃ FIm : Mem 64 → Prop, (BiPool.At L.poolPtr st ⋆
                ArbAt st (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 136#64 + 40#64)
                  e.enc.2 ⋆ FIm) m := ⟨_, fperm% hAFlat⟩
            rwa [show L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 136#64 + 40#64 =
              L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 176#64 by
                rw [BitVec.add_assoc]; rfl] at h1
          obtain ⟨FIm, hArbIm'⟩ := hArbIm
          fsteps_straight; refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
          refine ⟨st, e.enc.2, FIm, hst, hArbIm', fun rcP hrcP hPos => ?_⟩
          dsimp only; fguard_split hPosNz _
          · fsteps_straight
            have hrc1 : rcP = 1#64 := by rcases hrcP with rfl | rfl; exact absurd rfl hPosNz; rfl
            refine hQ 1#64 (Or.inr rfl) (fun _ => ?_)
            have hPolyEq : poly = [1, 0, 1] := by
              rcases poly with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen3
              simp at hp0 hp1 hp2; rw [hp0, hp1, hp2]
            have hRoot : evalZPolyC [1, 0, 1] z = (0, 0) := by
              have hw := heWf.1; rw [hKind, hPolyEq] at hw; exact hw.2
            have hz2Pos : (0 : CReal) < z.2 :=
              hPos hrc1 z.2 (by have h := heWf.2.1; rw [hKind] at h; exact h.2)
            rcases evalZPolyC_one_zero_one_roots hRoot with h1 | hm1
            · rw [hKind]; exact h1
            · rw [hm1] at hz2Pos; exact (creal_neg_one_not_pos_cd hz2Pos).elim
          · fsteps_straight; exact hRet0
        · fsteps_straight; exact hRet0
      · fsteps_straight; exact hRet0
    · fsteps_straight; exact hRet0

/-! ## 2. Shared Entry Denominator-Nonzero Certification Helper -/

private theorem caReads_load_field_idx {st : PoolState} {m : Mem 64} {p : BitVec 64}
    {x : CaElemRef} (hNotSp : ∀ tag, x ≠ .special tag) (hRd : CaReads st m p x) :
    loadVal m i64 p = some (BitVec.ofNat 64 (caElemFieldIdx x)) := by
  cases x with
  | rat _ => exact hRd.1
  | nf _ _ => exact hRd.1
  | mpolyQ _ _ _ => exact hRd.1
  | special tag => exact absurd rfl (hNotSp tag)

private theorem caDecide_cert_den_some_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hMpIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneReadsSpec)
    (hMpOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbZ : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec)
    {L : CaCtxLayout} {ctx xPtr failRet : BitVec 64} {limArg : Arg Val i64}
    {st st1 : PoolState} {ar ar1 : ArenaState} {cs cs1 : CaCtxState}
    {x : CaElemRef} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jden : Cont []}
    {m1 : Mem 64}
    (hcsWf : cs.Wf L) (hStep1 : CaStep st st1 ar ar1 cs cs1)
    (hwfX : CaElemWf cs x) (hNotSp : ∀ tag, x ≠ .special tag)
    (hLimLe : limArg.val.toNat ≤ 16777216)
    (hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaReadPre L st1 cs1 xPtr x R) m1)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' xPtr x R) m' →
      Q (failRet, ()) m')
    (hJden : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (m' : Mem 64),
      CaStep st st' ar ar' cs cs' → (∃ z : CComplex, caDen cs.toRef x = some z) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaReadPre L st' cs' xPtr x R) m' → Jden () m') :
    wp Γ Q X
      (.load i64 (Arg.var (L.fieldsPtr + BitVec.ofNat 64 (96 * caElemFieldIdx x))) fun ldK =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var ldK, Arg.imm 2, ()) } fun bK =>
       .jnz (Arg.var bK.1)
         (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 104, ()) } fun pDen =>
          .call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_is_one"
            (Arg.var L.poolPtr, Arg.var pDen.1, ()) fun rOne =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rOne.1, Arg.imm 0, ()) }
            fun bOne =>
          .jnz (Arg.var bOne.1)
            (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
               (Arg.var L.arenaPtr, Arg.imm 144, ()) fun xDen =>
             .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
               (Arg.var L.arenaPtr, Arg.imm 80, ()) fun db =>
             .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var xDen.1, Arg.imm 0, ()) }
               fun b1 =>
             .jnz (Arg.var b1.1) (.ret (Arg.imm failRet, ()))
               (.let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var db.1, Arg.imm 0, ()) }
                  fun b2 =>
                .jnz (Arg.var b2.1) (.ret (Arg.imm failRet, ()))
                  (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 136, ()) } fun pNv =>
                   .load i64 (Arg.var pNv.1) fun ldNv =>
                   .call (as := [i64]) (bs := []) "ca_init" (Arg.var xDen.1, ()) fun _ =>
                   .load i64 (Arg.var xPtr) fun ldFi =>
                   .store (t := i64) (Arg.var ldFi) (Arg.var xDen.1)
                   (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 104, ()) } fun p1 =>
                    .load i64 (Arg.var p1.1) fun ldC =>
                    .let_ { code := .add i64, args := (Arg.var xDen.1, Arg.imm 64, ()) } fun p2 =>
                    .store (t := i64) (Arg.var ldC) (Arg.var p2.1)
                    (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 112, ()) } fun p3 =>
                     .load i64 (Arg.var p3.1) fun ldE =>
                     .let_ { code := .add i64, args := (Arg.var xDen.1, Arg.imm 72, ()) } fun p4 =>
                     .store (t := i64) (Arg.var ldE) (Arg.var p4.1)
                     (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 120, ()) } fun p5 =>
                      .load i64 (Arg.var p5.1) fun ldL =>
                      .let_ { code := .add i64, args := (Arg.var xDen.1, Arg.imm 80, ()) } fun p6 =>
                      .store (t := i64) (Arg.var ldL) (Arg.var p6.1)
                      (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 128, ()) } fun p7 =>
                       .load i64 (Arg.var p7.1) fun ldA =>
                       .let_ { code := .add i64, args := (Arg.var xDen.1, Arg.imm 88, ()) }
                          fun p8 =>
                       .store (t := i64) (Arg.var ldA) (Arg.var p8.1)
                       (.let_ { code := .add i64, args := (Arg.var xDen.1, Arg.imm 96, ()) }
                          fun p9 =>
                        .store (t := i64) (Arg.var ldNv) (Arg.var p9.1)
                        (.let_ { code := .add i64, args := (Arg.var xDen.1, Arg.imm 136, ()) }
                           fun p10 =>
                         .store (t := i64) (Arg.var ldNv) (Arg.var p10.1)
                         (.let_ { code := .add i64, args := (Arg.var xDen.1, Arg.imm 104, ()) }
                            fun p11 =>
                          .call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_one"
                            (Arg.var L.arenaPtr, Arg.var p11.1, ()) fun p12 =>
                          .let_
                            { code := .cmp .eq i64 .bool rfl,
                              args := (Arg.var p12.1, Arg.imm 0, ()) } fun p13 =>
                          .jnz (Arg.var p13.1) (.ret (Arg.imm failRet, ()))
                            (.group (sig := [[i64, i64]]) (fun _Js1 => Blocks.cons (fun p =>
                              .let_
                                { code := .cmp .eq i64 .bool rfl,
                                  args := (Arg.var p.1, Arg.imm 0, ()) } fun b =>
                              .jnz (Arg.var b.1) (.ret (Arg.imm failRet, ())) (.jump Jden ()))
                              Blocks.nil)
                             fun Jdone =>
                             .group (sig := [[i64]]) (fun Jlp => Blocks.cons (fun pd =>
                               .let_
                                 { code := .cmp .ule i64 .bool rfl,
                                   args := (Arg.var pd.1, limArg, ()) } fun bLe =>
                               .jnz (Arg.var bLe.1)
                                 (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_eval_acb"
                                    (Arg.var ctx, Arg.var db.1, Arg.var xDen.1, Arg.var pd.1, ())
                                    fun rE =>
                                  .let_
                                    { code := .cmp .eq i64 .bool rfl,
                                      args := (Arg.var rE.1, Arg.imm 0, ()) } fun bE =>
                                  .jnz (Arg.var bE.1) (.ret (Arg.imm failRet, ()))
                                    (.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
                                       (Arg.var L.poolPtr, Arg.var db.1, ()) fun rZ =>
                                     .let_
                                       { code := .cmp .eq i64 .bool rfl,
                                         args := (Arg.var rZ.1, Arg.imm 0, ()) } fun bZ =>
                                     .jnz (Arg.var bZ.1)
                                       (.jump Jdone.1 (Arg.imm 1, Arg.var pd.1, ()))
                                       (.let_
                                          { code := .shl i64,
                                            args := (Arg.var pd.1, Arg.imm 1, ()) }
                                          fun pn => .jump Jlp.1 (Arg.var pn.1, ()))))
                                 (.jump Jdone.1 (Arg.imm 0, Arg.var pd.1, ()))) Blocks.nil)
                             fun Jlp => .jump Jlp.1 (Arg.imm 64, ()))))))))))))
            (.jump Jden ()))
         (.jump Jden ())) m1 := by
  obtain ⟨hcs1Wf, hU1⟩ := caCtxFullAt_unpack (fperm% hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ _) m1)
  cases x with
  | special tag => exact absurd rfl (hNotSp tag)
  | rat q =>
    have hf0 : 0 < cs1.fields.length := (List.getElem?_eq_some_iff.mp hcs1Wf.2.2.2.2.1).1
    obtain ⟨_, hF0⟩ := caFieldArrayAt_split_elem_dc hf0
      (fperm% hU1 : (CaFieldArrayAt st1 L.fieldsPtr cs1.fields ⋆ _) m1)
    have hF0Eq : cs1.fields[0]'hf0 = .qq :=
      Option.some.inj ((List.getElem?_eq_getElem hf0).symm.trans hcs1Wf.2.2.2.2.1)
    rw [hF0Eq] at hF0; simp only [CaFieldFullAt, caElemFieldIdx, Nat.mul_zero, BitVec.add_zero]
      at hF0 ⊢
    refine ⟨0#64, loadVal_cell64 (fperm% hF0), ?_⟩
    fguard; fsteps_straight
    exact hJden st1 ar1 cs1 m1 hStep1 ⟨(CReal.ofRat q, 0), rfl⟩ hm1
  | nf fi poly =>
    rcases hwfX with ⟨hfiLt, ⟨e0, nfMod, hGetF⟩, _⟩
    have hGetF1 : cs1.fields[fi]? = some (.nf e0 nfMod) := by
      rw [hStep1.2.2.2.2.1.2.2.2.2.1 fi hfiLt, hGetF]
    have hfiLt1 : fi < cs1.fields.length := (List.getElem?_eq_some_iff.mp hGetF1).1
    obtain ⟨_, hFf⟩ := caFieldArrayAt_split_elem_dc hfiLt1
      (fperm% hU1 : (CaFieldArrayAt st1 L.fieldsPtr cs1.fields ⋆ _) m1)
    have hFEq : cs1.fields[fi]'hfiLt1 = .nf e0 nfMod :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt1).symm.trans hGetF1)
    rw [hFEq] at hFf
    obtain ⟨mF, mOF, huF, hdF, ⟨_, hFC⟩, hOF⟩ := sep_iff.mp hFf
    have hFlat := sep_iff.mpr ⟨mF, mOF, huF, hdF, hFC, hOF⟩
    dsimp only [caElemFieldIdx]
    refine ⟨1#64, loadVal_cell64 (fperm% hFlat), ?_⟩
    fguard; fsteps_straight
    exact hJden st1 ar1 cs1 m1 hStep1
      ⟨evalQPolyC poly (((CaFieldEntry.nf e0 nfMod).toRef cs.exts).env 0),
       by simp [caDen, CaCtxState.toRef, hGetF]⟩ hm1
  | mpolyQ fi Nx Dx =>
    rcases hwfX with ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, _, hU32D⟩
    have hfiLt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
    have hGetF1 : cs1.fields[fi]? = some (.mpoly es ideal isVieta sc vp) := by
      rw [hStep1.2.2.2.2.1.2.2.2.2.1 fi hfiLt, hGetF]
    have hfiLt1 : fi < cs1.fields.length := (List.getElem?_eq_some_iff.mp hGetF1).1
    have hFEq : cs.fields[fi]'hfiLt = .mpoly es ideal isVieta sc vp :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    have hFEq1 : cs1.fields[fi]'hfiLt1 = .mpoly es ideal isVieta sc vp :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt1).symm.trans hGetF1)
    have hFldWf := hcsWf.2.2.2.2.2.2.1 _ (List.getElem_mem hfiLt)
    rw [hFEq] at hFldWf
    rcases hFldWf.2 with ⟨hesLt, hesLenLt, _, _, _, _⟩
    obtain ⟨_, hFf⟩ := caFieldArrayAt_split_elem_dc hfiLt1
      (fperm% hU1 : (CaFieldArrayAt st1 L.fieldsPtr cs1.fields ⋆ _) m1)
    rw [hFEq1] at hFf
    obtain ⟨mF, mOF, huF, hdF, ⟨_, _, _, _, _, _, _, hFC⟩, hOF⟩ := sep_iff.mp hFf
    have hFlat := sep_iff.mpr ⟨mF, mOF, huF, hdF, hFC, hOF⟩
    dsimp only [caElemFieldIdx]
    refine ⟨2#64, loadVal_cell64 (fperm% hFlat), ?_⟩
    fguard; fsteps_straight
    have hDenSome : ∀ env, env = ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env →
        evalMpolyC Dx env ≠ (0, 0) → ∃ z, caDen cs.toRef (.mpolyQ fi Nx Dx) = some z := by
      intro env hEnv hNz; subst hEnv
      let ev := ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env
      refine ⟨caComplexDiv (evalMpolyC Nx ev) (evalMpolyC Dx ev), ?_⟩
      simp only [caDen, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some]
      split
      · exact absurd ‹_› hNz
      · rfl
    obtain ⟨FPR, hSpPR⟩ := caCtxFullAt_split_pool_reads (m := m1) (PExtra := emp) (fperm% hm1)
    refine wp_call_spec hMpIsOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, Dx, FPR, hStep1.1, ?_, ?_⟩
    · obtain ⟨m1a, m1b, hu, hd, hP, ⟨hRd, hF⟩⟩ := sep_iff.mp hSpPR
      exact sep_iff.mpr ⟨m1a, m1b, hu, hd, hP,
        ⟨by simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104 by decide]
          using hRd.2.2.2.2.2, hF⟩⟩
    dsimp only; fguard_split _ hIsOne
    · refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStep1.2.2.1 rfl 144#64 rfl (by decide)
        hm1 (fun xDen arA mA harA hExtA hmA => ?_)
      refine wp_ca_arena_alloc_opt (al := 80) hAlloc harA rfl 80#64 rfl (by decide)
        (fperm% hmA) (fun db arB mB harB hExtB hmB => ?_)
      have hStepB := CaStep.trans hStep1
        (CaStep.of_arena hStep1.1 harB (ArenaState.Extends.trans hExtA hExtB))
      have hFailB : Q (failRet, ()) mB := hFail st1 arB cs1 _ mB hStepB (fperm% hmB)
      fguard_ok hFailB => hd1Nz
      fguard_ok hFailB => hd2Nz
      simp only [show xDen ≠ 0#64 from hd1Nz, show db ≠ 0#64 from hd2Nz, ↓reduceIte] at hmB
      have hRdB : CaReads st1 mB xPtr (.mpolyQ fi Nx Dx) := by
        obtain ⟨mL, _, rfl, hdO, hL, _⟩ := sep_iff.mp (fperm% hmB :
          ((CaCtxFullAt L ctx st1 arB cs1 ⋆ CaReadPre L st1 cs1 xPtr (.mpolyQ fi Nx Dx) R) ⋆ _) mB)
        exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
      have hDRB : FmpzMpolyReads st1 mB (xPtr + 104#64) Dx := by
        simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide]
          using hRdB.2.2.2.2.2
      obtain ⟨mSub, hSub, _, _, _, _, _, _, _, _, _, _, _, hCells⟩ := hDRB
      have hldNv : loadVal mB i64 (xPtr + 136#64) = some (BitVec.ofNat 64 Dx.nvars) := by
        have h := loadVal_of_memSub hSub (loadVal_cell64 (fperm% hCells :
          (cell64 (xPtr + 104#64 + 32#64) (BitVec.ofNat 64 Dx.nvars) ⋆ _) mSub))
        rwa [show xPtr + 104#64 + 32#64 = xPtr + 136#64 by rw [BitVec.add_assoc]; rfl] at h
      fsteps_straight; refine ⟨BitVec.ofNat 64 Dx.nvars, hldNv, ?_⟩
      exact caCertDenNz_wp Γ hInit hMpOne hEvalAcb hAcbZ hStepB hGetF1 hnvD (by omega)
        hCanQ.2.2.1 hU32D hesLt hLimLe (PExtra := emp) (fperm% hmB) hFail
        (fun st' ar' cs' m' hSt' hNz hm' =>
          hJden st' ar' cs' m' hSt' (hDenSome _ rfl hNz) (fperm% hm'))
    · fsteps_straight
      have hDx1 : Dx.terms = [⟨1, List.replicate Dx.nvars 0⟩] := by
        by_cases h1 : Dx.terms = [⟨1, List.replicate Dx.nvars 0⟩]
        · exact h1
        · simp [h1] at hIsOne
      exact hJden st1 ar1 cs1 m1 hStep1
        (hDenSome _ rfl (evalMpolyC_is_one_ne_zero Dx _ hDx1)) hm1

/-! ## 3. `ca_simplify_logs_is_zero_wp` (Fn 55) -/

theorem ca_simplify_logs_is_zero_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hMpIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneReadsSpec)
    (hMpOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbZ : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hCand : Γ.Has "ca_check_log_lincomb_zero_cand" caCheckLogLincombZeroCandFullSpec) :
    ∀ xs m Q X, caSimplifyLogsIsZeroFullSpec xs m Q X →
      Func.wp Γ ca_simplify_logs_is_zero.body xs m Q X := by
  rintro ⟨ctx, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' xPtr x R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
      obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hmF
      exact hQ 0#64 st' arF cs' m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
        (fun h => absurd h (by decide)) (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
  have hRdX : CaReads st m xPtr x := caReadable_to_caReads_full hm
  obtain ⟨spX, hldSpX, hspX⟩ :=
    caLog_reads_load_special (by cases x <;> first | trivial | exact hwfX) hRdX
  dsimp only [Func.wp, ca_simplify_logs_is_zero, ca_simplify_logs_is_zero_body]
  fsteps_straight; refine ⟨spX, hldSpX, ?_⟩
  fguard_ok (hFail st ar cs emp m (CaStep.refl cs hst har) (fperm% hm)) => hspX0
  have hNotSpX : ∀ tag, x ≠ .special tag := fun tag h => hspX.mpr ⟨tag, h⟩ hspX0
  -- Step 1: `ca_check_log_lincomb_zero_cand(ctx, x)`
  refine wp_call_spec hCand ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, x, CaReadPre L st cs xPtr x R, hst, har, hwfX, ?_,
    fun rc1 st1 ar1 cs1 m1 hrc1 hStep1 hSound1 hm1 => ?_⟩
  · obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨hRd, hR⟩⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, ⟨hRd, hRd, hR⟩⟩
  dsimp only; fguard_split h1Nz _
  · fsteps_straight
    have hrcEq1 : rc1 = 1#64 := by rcases hrc1 with rfl | rfl; exact absurd rfl h1Nz; rfl
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hm1
    exact hQ 1#64 st1 ar1 cs1 m1 (Or.inr rfl) hStep1 (fun _ => hSound1 hrcEq1)
      (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
  · have hRead1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaReadPre L st1 cs1 xPtr x R) m1 := by
      fsep_apply [caReadPre_mono_cd hStep1.2.1 hStep1.2.2.2.2.1] at hm1; exact fperm% hm1
    have hRdX1 : CaReads st1 m1 xPtr x := caReadable_to_caReads_full hRead1
    fsteps_straight; refine ⟨L.polyPtr, caCtxFullAt_load_poly hRead1, ?_⟩
    fsteps_straight; refine ⟨L.arenaPtr, caCtxFullAt_load_arena hRead1, ?_⟩
    fsteps_straight; refine ⟨L.polyPtr, caCtxFullAt_load_poly hRead1, ?_⟩
    fsteps_straight; refine ⟨L.poolPtr, caCtxFullAt_load_pool hRead1, ?_⟩
    fsteps_straight; refine ⟨L.fieldsPtr, caCtxFullAt_load_fields hRead1, ?_⟩
    fsteps_straight
    refine ⟨BitVec.ofNat 64 (caElemFieldIdx x), caReads_load_field_idx hNotSpX hRdX1, ?_⟩
    fsteps_straight
    rw [show BitVec.ofNat 64 (caElemFieldIdx x) * 96 =
      BitVec.ofNat 64 (96 * caElemFieldIdx x) from bv64_mul_96_dc _]
    refine wp_join0 (fun mD => ∃ stD arD csD z0, CaStep st stD ar arD cs csD ∧
        caDen cs.toRef x = some z0 ∧
        (CaCtxFullAt L ctx stD arD csD ⋆ CaReadPre L stD csD xPtr x R) mD)
      (fun _ mD ⟨stD, arD, csD, z0, hStepD, hz0, hmD⟩ => ?_)
      (fun Jden hJden =>
        caDecide_cert_den_some_wp Γ hAlloc hInit hMpIsOne hMpOne hEvalAcb hAcbZ hcsWf hStep1
          hwfX hNotSpX (by decide) hRead1 hFail
          (fun st' ar' cs' m' hSt' ⟨z0, hz0⟩ hm' => hJden m' ⟨st', ar', cs', z0, hSt', hz0, hm'⟩))
    · refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStepD.2.2.1 rfl 144#64 rfl (by decide)
        hmD (fun ic ar2 m2 har2 hExt2 hm2 => ?_)
      refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
        (fperm% hm2) (fun ix ar3 m3 har3 hExt3 hm3 => ?_)
      have hStep03 :=
        CaStep.trans hStepD (CaStep.of_arena hStepD.1 har3 (ArenaState.Extends.trans hExt2 hExt3))
      have hFail3 : Q (0#64, ()) m3 := hFail stD ar3 csD _ m3 hStep03 (fperm% hm3)
      fguard_ok hFail3 => hicNz
      fguard_ok hFail3 => hixNz
      simp only [show ic ≠ 0#64 from hicNz, show ix ≠ 0#64 from hixNz, ↓reduceIte] at hm3
      fsep_apply! [caFullSlot_of_reg144_cd] at hm3
      refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stD, ar3, csD, CaFullSlot ix ⋆ CaReadPre L stD csD xPtr x R,
        hStep03.1, hStep03.2.2.1, fperm% hm3,
        fun rcI stI arI csI icE mI hrcI hStepI => ?_⟩
      dsimp only; refine ⟨fun h1I hwfIc _hscIc hDenIc hmI => ?_, fun h0I hmI => ?_⟩
      · subst h1I; fguard
        have hStep0I := CaStep.trans hStep03 hStepI
        fsep_apply [caReadPre_mono_cd hStepI.2.1 hStepI.2.2.2.2.1] at hmI
        have hMulPre : (CaCtxFullAt L ctx stI arI csI ⋆
            CaBinPre L stI csI ix ic xPtr icE x
              (CaFullAt stI ic icE ⋆ CaReadPre L stI csI xPtr x R)) mI :=
          caFullSlot_readable_to_binPre_ctx (fperm% hmI)
            (fun mR hR => Or.inl (caFullAt_to_caReads (R := CaReadPre L stI csI xPtr x R)
              (fperm% hR)))
            (fun mR hR => by
              obtain ⟨_, mX, rfl, _, _, hRx, _⟩ := sep_iff.mp hR
              exact CaReadable.mono_mem memSub_union_right hRx)
        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stI, arI, csI, icE, x, _, hStep0I.1, hStep0I.2.2.1, hwfIc,
          caElemWf_mono_ctx hStep0I.2.2.2.2.1 hwfX, hMulPre,
          fun rcM stM arM csM ixE mM hrcM hStepM => ?_⟩
        dsimp only; refine ⟨fun h1M hwfIx _hscIx hDenIx _ _ hmM => ?_, fun h0M hmM => ?_⟩
        · subst h1M; fguard
          have hStep0M := CaStep.trans hStep0I hStepM
          have hcsMWf : csM.Wf L :=
            (caCtxFullAt_unpack (fperm% hmM : (CaCtxFullAt L ctx stM arM csM ⋆ _) mM)).1
          fsep_apply [CaFullAt.mono (p := ic) hStepM.2.1,
            caReadPre_mono_cd hStepM.2.1 hStepM.2.2.2.2.1] at hmM
          have hIxDen : caDen csM.toRef ixE = some (CComplex.cMul (0, 1) z0) :=
            hDenIx (0, 1) z0 hDenIc (caDen_mono_ctx hcsWf hStep0I.2.2.2.2.1 hz0)
          obtain ⟨spIx, fiIx, qnIx, hldSpIx, hldFiIx, hldQnIx, hRatIx, _⟩ :=
            caFullAt_load_fields hcsMWf hwfIx (fperm% hmM : (CaFullAt stM ix ixE ⋆ _) mM)
          refine wp_join0 (fun m' => m' = mM) (fun _ m' hm' => by
            subst m'
            have hCandPre : (CaCtxFullAt L ctx stM arM csM ⋆
                CaReadPre L stM csM ix ixE
                  (CaFullAt stM ix ixE ⋆ CaFullAt stM ic icE ⋆ CaReadPre L stM csM xPtr x R)) mM :=
              by
              obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp (fperm% hmM :
                (CaCtxFullAt L ctx stM arM csM ⋆
                  (CaFullAt stM ix ixE ⋆ CaFullAt stM ic icE ⋆ CaReadPre L stM csM xPtr x R)) mM)
              exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
                ⟨Or.inl (caFullAt_to_caReads (fperm% hO)), fperm% hO⟩⟩
            refine wp_call_spec hCand ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stM, arM, csM, ixE, _, hStep0M.1, hStep0M.2.2.1, hwfIx, hCandPre,
              fun rcC stC arC csC mC hrcC hStepC hSoundC hmC => ?_⟩
            dsimp only; fsteps_straight
            obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mC)
              (P := CaFullAt stM ix ixE ⋆ CaFullAt stM ic icE) hStepC.2.2.1 (fperm% hmC)
            obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hmF
            refine hQ rcC stC arF csC mC hrcC
              (CaStep.trans (CaStep.trans hStep0M hStepC) (CaStep.of_arena hStepC.1 harF hExtF))
              (fun h1C hLN => by
                have h0 := hSoundC h1C (hStep0M.2.2.2.2.2.2 hLN)
                rw [hIxDen] at h0; rw [hz0, cComplex_mul_i_eq_zero_cd (Option.some.inj h0)])
              (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩))
            (fun Jfb hJfb => ?_)
          fsteps_straight; refine ⟨spIx, hldSpIx, ?_⟩
          fguard_split hsp0 _
          · fsteps_straight; refine ⟨fiIx, hldFiIx, ?_⟩
            fguard_split hfi0 _
            · fsteps_straight; refine ⟨qnIx, hldQnIx, ?_⟩
              fguard_split hqn1 _
              · fsteps_straight
                obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mM)
                  (P := CaFullAt stM ix ixE ⋆ CaFullAt stM ic icE) hStep0M.2.2.1 (fperm% hmM)
                obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hmF
                refine hQ 1#64 stM arF csM mM (Or.inr rfl)
                  (CaStep.trans hStep0M (CaStep.of_arena hStep0M.1 harF hExtF))
                  (fun _ _ => ?_) (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
                obtain ⟨q, hqEq, hq0⟩ := hRatIx hsp0 hfi0
                have hqZero : q = 0 := hq0.mp hqn1
                rw [hqEq, hqZero] at hIxDen; simp only [caDen, CReal.ofRat_zero] at hIxDen
                rw [hz0, cComplex_mul_i_eq_zero_cd (Option.some.inj hIxDen).symm]
              · fsteps_straight; exact hJfb mM rfl
            · fsteps_straight; exact hJfb mM rfl
          · fsteps_straight; exact hJfb mM rfl
        · subst h0M; fguard; fsteps_straight
          fsep_apply [caReadPre_mono_cd hStepM.2.1 hStepM.2.2.2.2.1] at hmM
          exact hFail stM arM csM (CaFullSlot ix ⋆ CaFullAt stI ic icE) mM
            (CaStep.trans hStep0I hStepM) (fperm% hmM)
      · subst h0I; fguard; fsteps_straight
        fsep_apply [caReadPre_mono_cd hStepI.2.1 hStepI.2.2.2.2.1] at hmI
        exact hFail stI arI csI (CaFullSlot ic ⋆ CaFullSlot ix) mI (CaStep.trans hStep03 hStepI)
          (fperm% hmI)


/-! ## 4. `ca_check_is_zero_wp` (Fn 56) & `ca_check_equal_wp` (Fn 57) -/

theorem ca_check_is_zero_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hMpIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneReadsSpec)
    (hMpOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hRed : Γ.Has "ca_reduce_in_field" caReduceInFieldFullSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbZ : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec)
    (hSimp : Γ.Has "ca_simplify_logs_is_zero" caSimplifyLogsIsZeroFullSpec) :
    ∀ xs m Q X, caCheckIsZeroFullSpec xs m Q X → Func.wp Γ ca_check_is_zero.body xs m Q X := by
  rintro ⟨ctx, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, hLN, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hUnk : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' xPtr x R) m' →
      Q (2#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hmF
    exact hQ 2#64 st' arF cs' m' (Or.inr (Or.inr rfl))
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
  have hRdX : CaReads st m xPtr x := caReadable_to_caReads_full hm
  obtain ⟨spX, hldSpX, hspX⟩ :=
    caLog_reads_load_special (by cases x <;> first | trivial | exact hwfX) hRdX
  dsimp only [Func.wp, ca_check_is_zero, ca_check_is_zero_body]
  fsteps_straight; refine ⟨spX, hldSpX, ?_⟩
  fguard_ok (hUnk st ar cs emp m (CaStep.refl cs hst har) (fperm% hm)) => hspX0
  have hNotSpX : ∀ tag, x ≠ .special tag := fun tag h => hspX.mpr ⟨tag, h⟩ hspX0
  fsteps_straight; refine ⟨L.polyPtr, caCtxFullAt_load_poly hm, ?_⟩
  fsteps_straight; refine ⟨L.arenaPtr, caCtxFullAt_load_arena hm, ?_⟩
  fsteps_straight; refine ⟨L.polyPtr, caCtxFullAt_load_poly hm, ?_⟩
  fsteps_straight; refine ⟨L.poolPtr, caCtxFullAt_load_pool hm, ?_⟩
  fsteps_straight; refine ⟨cs.precLim, caCtxFullAt_load_precLim hm, ?_⟩
  refine wp_join_state1 (α := BitVec 64) (proj := id)
    (fun lim m0 => m0 = m ∧ lim.toNat ≤ 16777216)
    (fun _ lim m0 ⟨hm0, hLimLe⟩ => ?_)
    (fun Jlim hJlim => by
      fguard_split _ hLe
      · fsteps_straight; exact hJlim 16777216#64 m ⟨rfl, by decide⟩
      · fsteps_straight; exact hJlim cs.precLim m ⟨rfl, by omega⟩)
  subst m0; fsteps_straight
  refine ⟨L.fieldsPtr, caCtxFullAt_load_fields hm, ?_⟩
  fsteps_straight
  refine ⟨BitVec.ofNat 64 (caElemFieldIdx x), caReads_load_field_idx hNotSpX hRdX, ?_⟩
  fsteps_straight
  rw [show BitVec.ofNat 64 (caElemFieldIdx x) * 96 =
    BitVec.ofNat 64 (96 * caElemFieldIdx x) from bv64_mul_96_dc _]
  refine wp_join0 (fun mD => ∃ stD arD csD z0, CaStep st stD ar arD cs csD ∧
      caDen cs.toRef x = some z0 ∧
      (CaCtxFullAt L ctx stD arD csD ⋆ CaReadPre L stD csD xPtr x R) mD)
    (fun _ mD ⟨stD, arD, csD, z0, hStepD, hz0, hmD⟩ => ?_)
    (fun Jden hJden =>
      caDecide_cert_den_some_wp Γ hAlloc hInit hMpIsOne hMpOne hEvalAcb hAcbZ hcsWf
        (CaStep.refl cs hst har) hwfX hNotSpX hLimLe hm hUnk
        (fun st' ar' cs' m' hSt' ⟨z0, hz0⟩ hm' => hJden m' ⟨st', ar', cs', z0, hSt', hz0, hm'⟩))
  dsimp only [Blocks.get]
  have hcsDWf : csD.Wf L :=
    (caCtxFullAt_unpack (fperm% hmD : (CaCtxFullAt L ctx stD arD csD ⋆ _) mD)).1
  have hwfXD : CaElemWf csD x := caElemWf_mono_ctx hStepD.2.2.2.2.1 hwfX
  have hz0D : caDen csD.toRef x = some z0 := caDen_mono_ctx hcsWf hStepD.2.2.2.2.1 hz0
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStepD.2.2.1 rfl 144#64 rfl (by decide) hmD
    (fun tmp ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 80) hAlloc har1 rfl 80#64 rfl (by decide)
    (fperm% hm1) (fun ball ar2 m2 har2 hExt2 hm2 => ?_)
  have hExtD2 := ArenaState.Extends.trans hExt1 hExt2
  have hStep02 := CaStep.trans hStepD (CaStep.of_arena hStepD.1 har2 hExtD2)
  have hUnk2 : Q (2#64, ()) m2 := hUnk stD ar2 csD _ m2 hStep02 (fperm% hm2)
  fguard_ok hUnk2 => htNz
  fguard_ok hUnk2 => hbNz
  simp only [show tmp ≠ 0#64 from htNz, show ball ≠ 0#64 from hbNz, ↓reduceIte] at hm2
  fsep_apply [caFullSlot_of_reg144_cd, caTail_region80_to_acbSlot] at hm2
  have hCpPre : (CaCtxFullAt L ctx stD ar2 csD ⋆
      CaUnaryPre L stD csD tmp xPtr x (AcbSlot ball ⋆ CaReadPre L stD csD xPtr x R)) m2 :=
    caFullSlot_readable_to_unaryPre_ctx (fperm% hm2)
      (fun mR hR => by
        obtain ⟨_, mX, rfl, _, _, hRx, _⟩ := sep_iff.mp hR
        exact CaReadable.mono_mem memSub_union_right hRx)
  refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
  refine Or.inl ⟨L, stD, ar2, csD, x, _, hStep02.1, har2, hwfXD, hCpPre,
    fun rcC arC mC hrcC harC hExtC => ?_⟩
  dsimp only; refine ⟨fun h1C hmC => ?_, fun h0C hmC => ?_⟩
  · subst h1C; fguard
    fsep_apply [caFullAt_to_caFullReduceAt] at hmC
    refine wp_call_spec hRed ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stD, arC, csD, x, AcbSlot ball ⋆ CaReadPre L stD csD xPtr x R, hStep02.1, harC,
      caElemWf_to_reduceWf hwfXD, fperm% hmC, fun rcR stR arR tmpE mR hrcR hPSR => ?_⟩
    dsimp only; refine ⟨fun h1R hwfTmp _hscTmp hDenTmp _ hmR => ?_, fun h0R hmR => ?_⟩
    · subst h1R; fguard
      have hStep0R := CaStep.trans hStep02 (CaStep.of_poly ⟨hPSR.1, hPSR.2.1, hPSR.2.2.1,
        ArenaState.Extends.trans hExtC hPSR.2.2.2⟩)
      have hTmpZ0 : caDen csD.toRef tmpE = some z0 := hDenTmp z0 hz0D
      fsep_apply [caReadPre_mono_cd hPSR.2.1 (CaCtxState.Extends.refl csD)] at hmR
      obtain ⟨spT, fiT, qnT, hldSpT, hldFiT, hldQnT, hRatT, _⟩ :=
        caFullAt_load_fields hcsDWf hwfTmp (fperm% hmR : (CaFullAt stR tmp tmpE ⋆ _) mR)
      fsteps_straight; refine ⟨spT, hldSpT, ?_⟩
      fguard_ok (hUnk stR arR csD (CaFullAt stR tmp tmpE ⋆ AcbSlot ball) mR hStep0R
        (fperm% hmR)) => hspT0
      fsteps_straight; refine ⟨fiT, hldFiT, ?_⟩
      fguard_split hfiT0 _
      · obtain ⟨q, hqEq, hq0⟩ := hRatT hspT0 hfiT0
        refine wp_join_state1 (α := BitVec 64) (proj := id)
          (fun rc m' => m' = mR ∧ (rc = 0#64 ∧ q = 0 ∨ rc = 1#64 ∧ q ≠ 0))
          (fun _ rc m' ⟨hm', hrc⟩ => by
            subst m'; fsteps_straight
            obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mR)
              (P := CaFullAt stR tmp tmpE ⋆ AcbSlot ball) hStep0R.2.2.1 (fperm% hmR)
            obtain ⟨mCtx, mO, hu, hd, hCtx, ⟨_, hO⟩⟩ := sep_iff.mp hmF
            rw [hqEq] at hTmpZ0; simp only [caDen] at hTmpZ0
            have hzEq : z0 = (CReal.ofRat q, 0) := (Option.some.inj hTmpZ0).symm
            have hSound : CaIsZeroSound csD.toRef x (CaTruth.fromNat rc.toNat) := by
              rcases hrc with ⟨rfl, rfl⟩ | ⟨rfl, hne⟩
              · exact ⟨fun _ => by rw [hz0D, hzEq, CReal.ofRat_zero],
                  fun h => absurd h (by decide)⟩
              · refine ⟨fun h => absurd h (by decide), fun _ => ⟨z0, hz0D, fun h0 => ?_⟩⟩
                rw [hzEq] at h0
                exact hne ((CReal.ofRat_inj (p := q) (q := 0)).mp
                  (by simpa only [CReal.ofRat_zero] using congrArg Prod.fst h0))
            exact hQ rc stR arF csD mR (by rcases hrc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
              (CaStep.trans hStep0R (CaStep.of_arena hStep0R.1 harF hExtF)) hSound
              (sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx, hO⟩))
          (fun Jq hJq => by
            fsteps_straight; refine ⟨qnT, hldQnT, ?_⟩; fguard_split hqZ hqNz
            · fsteps_straight; exact hJq 0#64 mR ⟨rfl, Or.inl ⟨rfl, hq0.mp hqZ⟩⟩
            · fsteps_straight; exact hJq 1#64 mR ⟨rfl, Or.inr ⟨rfl, fun h => hqNz (hq0.mpr h)⟩⟩)
      · have hRetTrue : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
            (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → z0 = (0, 0) →
            (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' xPtr x R) m' →
            Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hZ hm' => by
          obtain ⟨arF, harF, hExtF, hmF⟩ :=
            caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
          obtain ⟨mCtx, mO, hu, hd, hCtx, ⟨_, hO⟩⟩ := sep_iff.mp hmF
          exact hQ 0#64 st' arF cs' m' (Or.inl rfl)
            (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
            ⟨fun _ => by rw [← hZ]; exact caDen_mono_ctx hcsWf hSt'.2.2.2.2.1 hz0,
             fun h => nomatch h⟩
            (sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx, hO⟩)
        have hRetFalse : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
            (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → z0 ≠ (0, 0) →
            (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' xPtr x R) m' →
            Q (1#64, ()) m' := fun st' ar' cs' P m' hSt' hNz hm' => by
          obtain ⟨arF, harF, hExtF, hmF⟩ :=
            caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
          obtain ⟨mCtx, mO, hu, hd, hCtx, ⟨_, hO⟩⟩ := sep_iff.mp hmF
          exact hQ 1#64 st' arF cs' m' (Or.inr (Or.inl rfl))
            (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
            ⟨fun h => absurd h (by decide),
             fun _ => ⟨z0, caDen_mono_ctx hcsWf hSt'.2.2.2.2.1 hz0, hNz⟩⟩
            (sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx, hO⟩)
        refine wp_join0 (fun mA => ∃ stA csA, CaStep st stA ar arR cs csA ∧ csD.Extends csA ∧
            (CaCtxFullAt L ctx stA arR csA ⋆ CaFullAt stA tmp tmpE ⋆ AcbSlot ball ⋆
             CaReadPre L stA csA xPtr x R) mA)
          (fun _ mA ⟨stA, csA, hStepA, hcsDA, hmA⟩ => ?_)
          (fun Jfast hJfast => ?_)
        · have hSimpPre : (CaCtxFullAt L ctx stA arR csA ⋆
              CaReadPre L stA csA tmp tmpE
                (CaFullAt stA tmp tmpE ⋆ AcbSlot ball ⋆ CaReadPre L stA csA xPtr x R)) mA := by
            obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp (fperm% hmA :
              (CaCtxFullAt L ctx stA arR csA ⋆
                (CaFullAt stA tmp tmpE ⋆ AcbSlot ball ⋆ CaReadPre L stA csA xPtr x R)) mA)
            exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
              ⟨Or.inl (caFullAt_to_caReads (fperm% hO)), hO⟩⟩
          refine wp_call_spec hSimp ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stA, arR, csA, tmpE, _, hStepA.1, hStepA.2.2.1,
            caElemWf_mono_ctx hcsDA hwfTmp, hSimpPre,
            fun rcS stS arS csS mS hrcS hStepS hSoundS hmS => ?_⟩
          dsimp only
          have hStep0S := CaStep.trans hStepA hStepS
          have hcsDS := CaCtxState.Extends.trans hcsDA hStepS.2.2.2.2.1
          fsep_apply [CaFullAt.mono hStepS.2.1,
            caReadPre_mono_cd hStepS.2.1 hStepS.2.2.2.2.1] at hmS
          fguard_split hSimpNz _
          · fsteps_straight
            have hrcEq1 : rcS = 1#64 := by rcases hrcS with rfl | rfl; exact absurd rfl hSimpNz; rfl
            have hS0 := hSoundS hrcEq1 (hStepA.2.2.2.2.2.2 hLN)
            have hTA := caDen_mono_ctx hcsDWf hcsDA hTmpZ0
            rw [hTA] at hS0
            exact hRetTrue stS arS csS (CaFullAt stS tmp tmpE ⋆ AcbSlot ball) mS hStep0S
              (Option.some.inj hS0) (fperm% hmS)
          · fsteps_straight
            refine wp_join_state1 (α := BitVec 64 × PoolState × CaCtxState) (proj := fun s => s.1)
              (fun ⟨_, stU, csU⟩ mU => CaStep st stU ar arS cs csU ∧
                (CaCtxFullAt L ctx stU arS csU ⋆ CaFullAt stU tmp tmpE ⋆ AcbSlot ball ⋆
                 CaReadPre L stU csU xPtr x R) mU)
              (fun _ ⟨_, stU, csU⟩ mU ⟨hStepU, hmU⟩ => by
                fsteps_straight
                exact hUnk stU arS csU (CaFullAt stU tmp tmpE ⋆ AcbSlot ball) mU hStepU
                  (fperm% hmU))
              (fun Jbrk hJbrk => ?_)
            let InvP : BitVec 64 × PoolState × CaCtxState → Prop :=
              fun ⟨prec, stP, csP⟩ =>
                128 ≤ prec.toNat ∧ CaStep st stP ar arS cs csP ∧ csD.Extends csP
            let MemP : BitVec 64 × PoolState × CaCtxState → Mem 64 → Prop :=
              fun ⟨_, stP, csP⟩ =>
                CaCtxFullAt L ctx stP arS csP ⋆ CaFullAt stP tmp tmpE ⋆ AcbSlot ball ⋆
                CaReadPre L stP csP xPtr x R
            refine wp_while_record (α := BitVec 64 × PoolState × CaCtxState)
              (proj := fun s => (s.1, ())) (μ := fun s => 2 ^ 64 - s.1.toNat) InvP MemP emp
              (fun Jp hJp => by
                fsteps_straight
                exact hJp (64#64 <<< (1 : BitVec 64), stS, csS) mS ⟨by decide, hStep0S, hcsDS⟩
                  (by dsimp only [MemP]; fperm hmS))
              (fun Jp ⟨prec, stP, csP⟩ mlP ⟨hprecGe, hStepP, hcsDP⟩ hmlP ihP => ?_)
            dsimp only [Blocks.get]; dsimp only [MemP] at hmlP
            fguard_split hLeLim _
            · refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
              refine ⟨L, stP, arS, csP, tmpE, _, hStepP.1, hStepP.2.2.1,
                caElemWf_mono_ctx hcsDP hwfTmp, ca_eval_acb_pre_of_full (fperm% hmlP),
                fun rcE stE csE vrE mE hrcE hStepE => ?_⟩
              dsimp only; refine ⟨fun h1E hContE hmE => ?_, fun h0E hmE => ?_⟩
              · subst h1E; fguard
                have hStep0E := CaStep.trans hStepP hStepE
                have hcsDE := CaCtxState.Extends.trans hcsDP hStepE.2.2.2.2.1
                fsep_apply [CaFullAt.mono hStepE.2.1,
                  caReadPre_mono_cd hStepE.2.1 hStepE.2.2.2.2.1] at hmE
                obtain ⟨FpE, hSpPE, _, _⟩ :=
                  caCtxFullAt_split_pool (fperm% hmE : (CaCtxFullAt L ctx stE arS csE ⋆ _) mE)
                refine wp_call_spec hAcbZ ?_; dsimp only [vals, Arg.val]
                refine ⟨stE, vrE, _, hStep0E.1, fperm% hSpPE, fun rcZ hrcZ hNot0 => ?_⟩
                dsimp only; fguard_split hz0b _
                · subst hz0b; fsteps_straight
                  refine hRetFalse stE arS csE (AcbAt stE ball vrE ⋆ CaFullAt stE tmp tmpE) mE
                    hStep0E (fun hEq0 => ?_) (fperm% hmE)
                  have hC := hContE z0 (caDen_mono_ctx hcsDWf hcsDE hTmpZ0)
                  rw [hEq0] at hC; exact hNot0 rfl hC
                · fsteps_straight
                  have hShiftGt := bv64_shl_one_gt_cd (by omega) hLeLim hLimLe
                  fsep_apply [acbAt_to_slotC] at hmE
                  exact ihP (prec <<< (1 : BitVec 64), stE, csE) mE (by dsimp only; omega)
                    ⟨by omega, hStep0E, hcsDE⟩ (by dsimp only [MemP]; fperm hmE)
              · subst h0E; fguard; fsteps_straight
                have hStep0E := CaStep.trans hStepP hStepE
                fsep_apply [CaFullAt.mono hStepE.2.1,
                  caReadPre_mono_cd hStepE.2.1 hStepE.2.2.2.2.1] at hmE
                exact hJbrk (prec, stE, csE) mE ⟨hStep0E, fperm% hmE⟩
            · fsteps_straight; exact hJbrk (prec, stP, csP) mlP ⟨hStepP, fperm% hmlP⟩
        · refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stR, arR, csD, tmpE, _, hStep0R.1, hStep0R.2.2.1, hwfTmp,
            ca_eval_acb_pre_of_full (fperm% hmR), fun rcE stE csE vrE mE hrcE hStepE => ?_⟩
          dsimp only; refine ⟨fun h1E hContE hmE => ?_, fun h0E hmE => ?_⟩
          · subst h1E; fguard
            have hStep0E := CaStep.trans hStep0R hStepE
            fsep_apply [CaFullAt.mono hStepE.2.1,
              caReadPre_mono_cd hStepE.2.1 hStepE.2.2.2.2.1] at hmE
            obtain ⟨FpE, hSpPE, _, _⟩ :=
              caCtxFullAt_split_pool (fperm% hmE : (CaCtxFullAt L ctx stE arR csE ⋆ _) mE)
            refine wp_call_spec hAcbZ ?_; dsimp only [vals, Arg.val]
            refine ⟨stE, vrE, _, hStep0E.1, fperm% hSpPE, fun rcZ hrcZ hNot0 => ?_⟩
            dsimp only; fguard_split hz0b _
            · subst hz0b; fsteps_straight
              refine hRetFalse stE arR csE (AcbAt stE ball vrE ⋆ CaFullAt stE tmp tmpE) mE hStep0E
                (fun hEq0 => ?_) (fperm% hmE)
              have hC := hContE z0 (caDen_mono_ctx hcsDWf hStepE.2.2.2.2.1 hTmpZ0)
              rw [hEq0] at hC; exact hNot0 rfl hC
            · fsteps_straight
              fsep_apply [acbAt_to_slotC] at hmE
              exact hJfast mE ⟨stE, csE, hStep0E, hStepE.2.2.2.2.1, fperm% hmE⟩
          · subst h0E; fguard; fsteps_straight
            have hStep0E := CaStep.trans hStep0R hStepE
            fsep_apply [CaFullAt.mono hStepE.2.1,
              caReadPre_mono_cd hStepE.2.1 hStepE.2.2.2.2.1] at hmE
            exact hJfast mE ⟨stE, csE, hStep0E, hStepE.2.2.2.2.1, fperm% hmE⟩
    · subst h0R; fguard; fsteps_straight
      fsep_apply [caReadPre_mono_cd hPSR.2.1 (CaCtxState.Extends.refl csD)] at hmR
      exact hUnk stR arR csD (CaFullSlot tmp ⋆ AcbSlot ball) mR
        (CaStep.trans hStep02 (CaStep.of_poly ⟨hPSR.1, hPSR.2.1, hPSR.2.2.1,
          ArenaState.Extends.trans hExtC hPSR.2.2.2⟩)) (fperm% hmR)
  · subst h0C; fguard; fsteps_straight
    exact hUnk stD arC csD (CaFullSlot tmp ⋆ AcbSlot ball) mC
      (CaStep.trans hStep02 (CaStep.of_arena hStep02.1 harC hExtC)) (fperm% hmC)

theorem ca_check_equal_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hSub : Γ.Has "ca_sub" caSubFullSpec)
    (hIsZero : Γ.Has "ca_check_is_zero" caCheckIsZeroFullSpec) :
    ∀ xs m Q X, caCheckEqualFullSpec xs m Q X → Func.wp Γ ca_check_equal.body xs m Q X := by
  rintro ⟨ctx, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, x, y, R, hst, har, hwfX, hwfY, hLN, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hUnk : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPairPre L st' cs' xPtr yPtr x y R) m' →
      Q (2#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, _, hR⟩⟩ := sep_iff.mp hmF
    exact hQ 2#64 st' arF cs' m' (Or.inr (Or.inr rfl))
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
      (fun _ _ _ _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
      (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
  have hRdX : CaReads st m xPtr x := by
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨hRx, _, hR⟩⟩ := sep_iff.mp hm
    exact caReadable_to_caReads_full (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, ⟨hRx, hR⟩⟩)
  have hRdY : CaReads st m yPtr y := by
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hRy, hR⟩⟩ := sep_iff.mp hm
    exact caReadable_to_caReads_full (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, ⟨hRy, hR⟩⟩)
  obtain ⟨spX, hldSpX, _⟩ := caLog_reads_load_special (by cases x <;> first | trivial | exact hwfX)
    hRdX
  obtain ⟨spY, hldSpY, _⟩ := caLog_reads_load_special (by cases y <;> first | trivial | exact hwfY)
    hRdY
  have hUnk0 : Q (2#64, ()) m := hUnk st ar cs emp m (CaStep.refl cs hst har) (fperm% hm)
  dsimp only [Func.wp, ca_check_equal, ca_check_equal_body]
  fsteps_straight; refine ⟨spX, hldSpX, ?_⟩
  fguard_ok hUnk0 => _
  fsteps_straight; refine ⟨spY, hldSpY, ?_⟩
  fguard_ok hUnk0 => _
  fsteps_straight; refine ⟨L.polyPtr, caCtxFullAt_load_poly hm, ?_⟩
  fsteps_straight; refine ⟨L.arenaPtr, caCtxFullAt_load_arena hm, ?_⟩
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide) hm
    (fun diff ar1 m1 har1 hExt1 hm1 => ?_)
  fguard_ok (hUnk st ar1 cs _ m1 (CaStep.of_arena hst har1 hExt1) (fperm% hm1)) => hdNz
  simp only [show diff ≠ 0#64 from hdNz, ↓reduceIte] at hm1
  fsep_apply [caFullSlot_of_reg144_cd] at hm1
  have hSubPre : (CaCtxFullAt L ctx st ar1 cs ⋆
      CaBinPre L st cs diff xPtr yPtr x y (CaReadPairPre L st cs xPtr yPtr x y R)) m1 :=
    caFullSlot_readable_to_binPre_ctx (fperm% hm1)
      (fun _ ⟨hRx, _, _⟩ => hRx) (fun _ ⟨_, hRy, _⟩ => hRy)
  refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar1, cs, x, y, _, hst, har1, hwfX, hwfY, hSubPre,
    fun rcS stS arS csS diffE mS hrcS hStepS => ?_⟩
  dsimp only; refine ⟨fun h1S hwfDiff _hscDiff hDenDiff _ hmS => ?_, fun h0S hmS => ?_⟩
  · subst h1S; fguard
    have hStep0S := CaStep.trans (CaStep.of_arena hst har1 hExt1) hStepS
    have hZPre : (CaCtxFullAt L ctx stS arS csS ⋆
        CaReadPre L stS csS diff diffE
          (CaFullAt stS diff diffE ⋆ CaReadPairPre L st cs xPtr yPtr x y R)) mS := by
      obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp (fperm% hmS :
        (CaCtxFullAt L ctx stS arS csS ⋆
          (CaFullAt stS diff diffE ⋆ CaReadPairPre L st cs xPtr yPtr x y R)) mS)
      exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
        ⟨Or.inl (caFullAt_to_caReads (fperm% hO)), fperm% hO⟩⟩
    refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stS, arS, csS, diffE, _, hStep0S.1, hStep0S.2.2.1, hwfDiff,
      hStep0S.2.2.2.2.2.2 hLN, hZPre,
      fun rcZ stZ arZ csZ mZ hrcZ hStepZ hSoundZ hmZ => ?_⟩
    dsimp only; fsteps_straight
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := mZ) (P := CaFullAt stS diff diffE) hStepZ.2.2.1 (fperm% hmZ)
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, _, hR⟩⟩ := sep_iff.mp hmF
    have hStep0F :=
      CaStep.trans (CaStep.trans hStep0S hStepZ) (CaStep.of_arena hStepZ.1 harF hExtF)
    refine hQ rcZ stZ arF csZ mZ hrcZ hStep0F (fun zx zy hzx hzy => ?_)
      (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
    have hDiffDen : caDen csS.toRef diffE = some (CComplex.cSub zx zy) :=
      hDenDiff zx zy hzx hzy trivial
    have hzx' := caDen_mono_ctx hcsWf hStep0F.2.2.2.2.1 hzx
    have hzy' := caDen_mono_ctx hcsWf hStep0F.2.2.2.2.1 hzy
    have hDiffDen' := caDen_mono_ctx
      (caCtxFullAt_unpack (fperm% hmS : (CaCtxFullAt L ctx stS arS csS ⋆ _) mS)).1
      hStepZ.2.2.2.2.1 hDiffDen
    refine ⟨fun ht => ?_, fun hf => ?_⟩
    · have h0 := hSoundZ.1 ht; rw [hDiffDen'] at h0
      exact ⟨zx, hzx', by rw [cComplex_sub_eq_zero_cd (Option.some.inj h0)]; exact hzy'⟩
    · obtain ⟨wd, hwd, hwdNe⟩ := hSoundZ.2 hf
      rw [hDiffDen'] at hwd; have hEqW := Option.some.inj hwd
      refine ⟨zx, zy, hzx', hzy', fun hEq => ?_⟩
      rw [hEq] at hEqW; apply hwdNe; rw [← hEqW]; exact cComplex_sub_self_cd zy
  · subst h0S; fguard; fsteps_straight
    fsep_apply [caReadPairPre_mono_cd hStepS.2.1 hStepS.2.2.2.2.1] at hmS
    exact hUnk stS arS csS (CaFullSlot diff) mS
      (CaStep.trans (CaStep.of_arena hst har1 hExt1) hStepS) (fperm% hmS)

#assert_std3 ca_ext_is_i_wp
#assert_std3 ca_simplify_logs_is_zero_wp
#assert_std3 ca_check_is_zero_wp
#assert_std3 ca_check_equal_wp

end

end LeanQbe.T.Examples.Flint.Proofs
