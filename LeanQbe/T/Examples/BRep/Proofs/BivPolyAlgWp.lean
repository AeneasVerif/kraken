/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.BivPoly
public import LeanQbe.T.Examples.BRep.Spec.BivPoly
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
import LeanQbe.T.Examples.BRep.Proofs.BivPolyWallWp
import LeanQbe.T.Examples.BRep.Proofs.BivPolyCoreWp
import LeanQbe.T.Examples.BRep.Proofs.BivPolyEvalWp
import LeanQbe.T.Examples.BRep.Proofs.BivPolyRemWp
import LeanQbe.T.Examples.BRep.Proofs.BivPolySubresHelpers
import LeanQbe.T.Examples.BRep.Proofs.BivPolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyResMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2 WP Proofs — Collins–Brown Subresultant PRS & `12/12` `SegCert`
  (`BRep/Proofs/BivPolyAlgWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`framecalc.check`, `framecalc.foldPk`, `<= std3`, `0 sorry`,
`#assert_std3`) WP proof for `brep_biv_subresultant_res_t_wp` (exact Sylvester resultant
`bivIsResultantT` + common-root vanishing) plus the complete `12/12` `brepBivPolySegCert`
composing `BivPolyWallWp`, `BivPolyCoreWp`, `BivPolyEvalWp`, `BivPolyRemWp`, and this module:
1. `brep_biv_subresultant_res_t_wp` (`11`)
2. `brepBivPoly_allFns_wf`, `brepBivPolySpecs_sigs`, `brepBivPolySegCert` (`12/12` functions)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.BivPoly
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 4. `brep_biv_subresultant_res_t_wp` (`11`) -/

private def SubresHpInv (ctxPtr resPtr fPtr gPtr aPtr bPtr rPtr gpPtr hpPtr tmpPtr divPtr :
    BitVec 64) (st : PoolState) (ar : ArenaState) (F G Acur Bcur Rdiv : BivZPoly)
    (gP' hP : FmpzPoly) (R : Mem 64 → Prop) (mH : Mem 64) : Prop :=
  ∃ (stH : PoolState) (arH : ArenaState) (hP' : FmpzPoly),
    stH.Wf ∧ st.Extends stH ∧ arH.Wf ∧ ar.Extends arH ∧
    zPolyIsNormal hP' ∧ hP' ≠ [] ∧
    ((Acur.length - Bcur.length = 0 ∧ hP' = hP) ∨
     (1 ≤ Acur.length - Bcur.length ∧
       ∀ n : Int, (evalZPolyInt hP' n : Rat) *
         (evalZPolyInt hP n : Rat) ^ (Acur.length - Bcur.length - 1) =
         (evalZPolyInt gP' n : Rat) ^ (Acur.length - Bcur.length))) ∧
    (FlintPolyCtxAt ctxPtr stH arH ⋆ FmpzPolySlot resPtr ⋆
     BivPolyAt stH fPtr F ⋆ BivPolyAt stH gPtr G ⋆
     BivPolyAt stH aPtr Acur ⋆ BivPolyAt stH bPtr Bcur ⋆ BivPolyAt stH rPtr Rdiv ⋆
     FmpzPolyAt stH gpPtr gP' ⋆ FmpzPolyAt stH hpPtr hP' ⋆
     FmpzPolySlot tmpPtr ⋆ FmpzPolySlot divPtr ⋆ R) mH

private def SubresOuterInv (ctxPtr resPtr fPtr gPtr aPtr bPtr rPtr gpPtr hpPtr tmpPtr divPtr :
    BitVec 64) (st : PoolState) (ar : ArenaState) (F G : BivZPoly) (R : Mem 64 → Prop)
    (sign iter : BitVec 64) (mL : Mem 64) : Prop :=
  iter.toNat ≤ 257 ∧ (sign = 0#64 ∨ sign = 1#64) ∧
  ∃ (stL : PoolState) (arL : ArenaState) (Acur Bcur : BivZPoly) (gP hP Bad : FmpzPoly),
    stL.Wf ∧ st.Extends stL ∧ arL.Wf ∧ ar.Extends arL ∧
    2 ≤ Acur.length ∧ Bcur ≠ [] ∧ Bcur.length ≤ Acur.length ∧
    zPolyIsNormal gP ∧ gP ≠ [] ∧ zPolyIsNormal hP ∧ hP ≠ [] ∧
    zPolyIsNormal Bad ∧ Bad ≠ [] ∧
    (∀ n : Int, evalZPolyInt Bad n ≠ 0 →
      evalZPolyInt (F.getD (F.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (G.getD (G.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (Acur.getD (Acur.length - 1) []) n ≠ 0 ∧
      evalZPolyInt (Bcur.getD (Bcur.length - 1) []) n ≠ 0 ∧
      evalZPolyInt gP n ≠ 0 ∧ evalZPolyInt hP n ≠ 0 ∧
      (zPolyResultant (evalBivS F n) (evalBivS G n) : Rat) =
        (if sign = 0#64 then (1 : Rat) else -1) *
          (zPolyResultant (evalBivS Acur n) (evalBivS Bcur n) : Rat) /
          ((evalZPolyInt gP n : Rat) ^ (Bcur.length - 1) *
            (evalZPolyInt hP n : Rat) ^ (Acur.length - 1 - 1))) ∧
    (FlintPolyCtxAt ctxPtr stL arL ⋆ FmpzPolySlot resPtr ⋆
     BivPolyAt stL fPtr F ⋆ BivPolyAt stL gPtr G ⋆
     BivPolyAt stL aPtr Acur ⋆ BivPolyAt stL bPtr Bcur ⋆ BivPolyEmptySlot rPtr ⋆
     FmpzPolyAt stL gpPtr gP ⋆ FmpzPolyAt stL hpPtr hP ⋆
     FmpzPolySlot tmpPtr ⋆ FmpzPolySlot divPtr ⋆ R) mL

private theorem subres_list_eq_nil_of_bv0 {L : BivZPoly} (h56 : L.length < 2 ^ 56)
    (h0 : BitVec.ofNat 64 L.length = 0#64) : L = [] := by
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  exact List.eq_nil_of_length_eq_zero h1

private theorem subres_list_len_one_of_bv1 {L : BivZPoly} (h56 : L.length < 2 ^ 56)
    (h1 : BitVec.ofNat 64 L.length = 1#64) : L.length = 1 := by
  have h := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; simpa using h

private theorem subres_ne_nil_of_bv_ne0 {L : BivZPoly}
    (hNe0 : BitVec.ofNat 64 L.length ≠ 0#64) : L ≠ [] := fun h => hNe0 (by rw [h]; rfl)

private theorem subres_ne_nil_of_len_ge2 {L : BivZPoly} (h : 2 ≤ L.length) : L ≠ [] :=
  List.ne_nil_of_length_pos (by omega)

private theorem wp_subres_init_4slots {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p0 p1 p2 p3 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (region p0 24 ⋆ region p1 24 ⋆ region p2 24 ⋆ region p3 24 ⋆ R) m)
    (hk : ∀ m', (FmpzPolySlot p0 ⋆ FmpzPolySlot p1 ⋆ FmpzPolySlot p2 ⋆ FmpzPolySlot p3 ⋆ R) m' →
      wp Γ Q X k m') :
    let initSlot (p : BitVec 64) (cont : Expr Val Cont rs) : Expr Val Cont rs :=
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p)
        (Expr.let_ (ts := [i64]) ⟨.add i64, (Arg.var p, Arg.imm 8#64, ())⟩ fun a1 =>
          Expr.store (t := i64) (Arg.imm 0#64) (Arg.var a1.fst)
            (Expr.let_ (ts := [i64]) ⟨.add i64, (Arg.var p, Arg.imm 16#64, ())⟩ fun a2 =>
              Expr.store (t := i64) (Arg.imm 0#64) (Arg.var a2.fst) cont))
    wp Γ Q X (initSlot p0 (initSlot p1 (initSlot p2 (initSlot p3 k)))) m := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, hm'⟩ := subres_init_4slots hm
  exact ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, hk _ hm'⟩

private abbrev SubresQ (ctxPtr resPtr fPtr gPtr : BitVec 64) (st : PoolState) (ar : ArenaState)
    (F G : BivZPoly) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (Res : FmpzPoly) (m' : Mem 64),
    (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
    (rc = 1#64 → bivIsResultantT F G Res → ((F.length ≠ 1 ∨ G.length ≠ 1) → ∀ s t : CReal,
      evalBivZPolyCReal F s t = (0 : CReal) → evalBivZPolyCReal G s t = (0 : CReal) →
      evalZPolyCReal Res s = (0 : CReal)) →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' resPtr Res ⋆
        BivPolyAt st' fPtr F ⋆ BivPolyAt st' gPtr G ⋆ R) m' → Q (1#64, ()) m') ∧
    (rc ≠ 1#64 → (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot resPtr ⋆
      BivPolyAt st' fPtr F ⋆ BivPolyAt st' gPtr G ⋆ R) m' → Q (rc, ()) m')

private theorem subres_ret_fail {ctxPtr resPtr fPtr gPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {F G : BivZPoly} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : SubresQ ctxPtr resPtr fPtr gPtr st ar F G R Q) :
    ∀ {rc : BitVec 64} {stF : PoolState} {arF : ArenaState} {P : Mem 64 → Prop} {mF : Mem 64},
      (rc = 0#64 ∨ rc = 2#64) → stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      (FlintPolyCtxAt ctxPtr stF arF ⋆ FmpzPolySlot resPtr ⋆
        BivPolyAt stF fPtr F ⋆ BivPolyAt stF gPtr G ⋆ R ⋆ P) mF → Q (rc, ()) mF := by
  intro rc stF arF P mF hRc hStFWf hStFExt hArFWf hArFExt hmF
  obtain ⟨arR, hArRWf, hArRStep, hmR⟩ := ctx_retire_pred hArFWf
    (by fperm hmF : (FlintPolyCtxAt ctxPtr stF arF ⋆ P ⋆
      (FmpzPolySlot resPtr ⋆ BivPolyAt stF fPtr F ⋆ BivPolyAt stF gPtr G ⋆ R)) mF)
  have hRc3 : rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 := by rcases hRc with rfl | rfl <;> simp
  have hNe1 : rc ≠ 1#64 := by rcases hRc with rfl | rfl <;> decide
  exact (hQ rc stF arR [] mF hRc3 hStFWf hStFExt hArRWf
    (ArenaState.Extends.trans hArFExt hArRStep)).2 hNe1 (by fperm hmR)

private theorem subres_ret_ok {ctxPtr resPtr fPtr gPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {F G : BivZPoly} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : SubresQ ctxPtr resPtr fPtr gPtr st ar F G R Q) :
    ∀ {stF : PoolState} {arF : ArenaState} {Res : FmpzPoly} {P : Mem 64 → Prop} {mF : Mem 64},
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF → bivIsResultantT F G Res →
      ((F.length ≠ 1 ∨ G.length ≠ 1) → ∀ s t : CReal, evalBivZPolyCReal F s t = (0 : CReal) →
        evalBivZPolyCReal G s t = (0 : CReal) → evalZPolyCReal Res s = (0 : CReal)) →
      (FlintPolyCtxAt ctxPtr stF arF ⋆ FmpzPolyAt stF resPtr Res ⋆
        BivPolyAt stF fPtr F ⋆ BivPolyAt stF gPtr G ⋆ R ⋆ P) mF → Q (1#64, ()) mF := by
  intro stF arF Res P mF hStFWf hStFExt hArFWf hArFExt hRes hVan hmF
  obtain ⟨arR, hArRWf, hArRStep, hmR⟩ := ctx_retire_pred hArFWf
    (by fperm hmF : (FlintPolyCtxAt ctxPtr stF arF ⋆ P ⋆
      (FmpzPolyAt stF resPtr Res ⋆ BivPolyAt stF fPtr F ⋆ BivPolyAt stF gPtr G ⋆ R)) mF)
  exact (hQ 1#64 stF arR Res mF (Or.inr (Or.inl rfl)) hStFWf hStFExt hArRWf
    (ArenaState.Extends.trans hArFExt hArRStep)).1 rfl hRes hVan (by fperm hmR)

private theorem wp_subres_norm_and_gp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr rPtr bPtr gpPtr divPtr : BitVec 64} {stJ : PoolState} {arJ : ArenaState}
    {Bcur Rcur Rdiv : BivZPoly} {gP divV : FmpzPoly} {R : Mem 64 → Prop} {mJ : Mem 64}
    {after : Expr Val Cont [i64]}
    (hBivNorm : Γ.Has "brep_biv_normalise" brepBivNormaliseSpec)
    (hPolySet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec)
    (hStJWf : stJ.Wf) (hArJWf : arJ.Wf) (hBNorm : bivIsNormal Bcur) (hBne : Bcur ≠ [])
    (hB56 : Bcur.length < 2 ^ 56) (hRNorm : bivIsNormal Rcur) (hRne : Rcur ≠ [])
    (hRdivLen : Rdiv.length = Rcur.length)
    (hRdivEnt : ∀ (idx : Nat) (h1 : idx < Rdiv.length) (h2 : idx < Rcur.length),
      zPolyIsNormal (Rdiv[idx]'h1) ∧ zPolyMul (Rdiv[idx]'h1) divV = Rcur[idx]'h2)
    (hmJ : (FlintPolyCtxAt ctxPtr stJ arJ ⋆ BivPolyRawAt stJ rPtr Rdiv ⋆
      BivPolyAt stJ bPtr Bcur ⋆ FmpzPolyAt stJ gpPtr gP ⋆ FmpzPolyAt stJ divPtr divV ⋆ R) mJ)
    (hOom : ∀ {ar' P m'}, ar'.Wf → arJ.Extends ar' →
      (FlintPolyCtxAt ctxPtr stJ ar' ⋆ R ⋆ P) m' → Q (0#64, ()) m')
    (hOk : ∀ ar' m', ar'.Wf → arJ.Extends ar' →
      let gP' := Bcur.getD (Bcur.length - 1) []
      zPolyIsNormal gP' ∧ gP' ≠ [] ∧ Rdiv ≠ [] ∧
      (∀ n : Int, evalZPolyInt divV n ≠ 0 → evalZPolyInt (Rcur.getD (Rcur.length - 1) []) n ≠ 0 →
        evalZPolyInt (Rdiv.getD (Rdiv.length - 1) []) n ≠ 0 ∧
        zPolyScale (evalZPolyInt divV n) (evalBivS Rdiv n) = evalBivS Rcur n) →
      (FlintPolyCtxAt ctxPtr stJ ar' ⋆ BivPolyAt stJ rPtr Rdiv ⋆ BivPolyAt stJ bPtr Bcur ⋆
       FmpzPolyAt stJ gpPtr gP' ⋆ FmpzPolySlot divPtr ⋆ R) m' → wp Γ Q X after m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "brep_biv_normalise" (Arg.var rPtr, ()) fun _ =>
      loadField8 ctxPtr fun v1 =>
        Expr.load i64 (Arg.var bPtr) fun bc =>
          Expr.let_ (ts := [i64])
            ⟨.mul i64, (Arg.var (BitVec.ofNat 64 Bcur.length - (1 : BitVec 64)),
              Arg.imm 24, ())⟩ fun off =>
            Expr.let_ (ts := [i64]) ⟨.add i64, (Arg.var bc, Arg.var off.fst, ())⟩ fun src =>
              Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
                (Arg.var v1, Arg.var gpPtr, Arg.var src.fst, ()) (ifZeroRet0 after)) mJ := by
  apply wp_call_of_spec; apply hBivNorm; dsimp only [vals, Arg.val]
  refine ⟨stJ, Rdiv, _, hStJWf, by fperm hmJ, ?_⟩
  intro mN hmN; fsteps_straight
  have hBpos : 0 < Bcur.length := List.length_pos_iff.mpr hBne
  obtain ⟨_, hRdivNe, hRdivIdemp, hRdivScale⟩ :=
    biv_subres_div_step hRNorm hRne hRdivLen (fun idx hi => hRdivEnt idx (by omega) hi)
  rw [hRdivIdemp] at hmN
  obtain ⟨bcB, baB, _, hbaBLe, hbaB56, hmNB⟩ := bivBFrame_unpack hBne
    (by fperm hmN : (BivPolyAt stJ bPtr Bcur ⋆ _) mN)
  have hmNGpSl := fmpzPolyAt_to_slot_sep
    (by fperm hmNB : (FmpzPolyAt stJ gpPtr gP ⋆ _) mN)
  let gP' := Bcur.getD (Bcur.length - 1) []
  have hgP'N : zPolyIsNormal gP' := by
    dsimp only [gP']; rw [list_getD_lt (by omega)]; exact hBNorm.1 _ (List.getElem_mem _)
  have hgP'Ne : gP' ≠ [] := bivIsNormal_last_ne_nil hBNorm hBne
  have hDbPtr : bcB + (BitVec.ofNat 64 Bcur.length - (1 : BitVec 64)) * (24 : BitVec 64) =
      bcB + BitVec.ofNat 64 (24 * (Bcur.length - 1)) := by
    rw [bv24_mul_eq, bv_ofNat_sub1 hBpos hB56, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply wp_subres_set_from_arr_oom (ctxPtr := ctxPtr) (srcBase := bPtr) (srcC := bcB)
    (idx := BitVec.ofNat 64 Bcur.length - (1 : BitVec 64)) hPolySet hStJWf hArJWf
    (by unfold BivBFrame at hmNGpSl; rw [hDbPtr]; fperm hmNGpSl)
    (fun arG2 mG2 h1 h2 hmG2 => by exact hOom h1 h2 (by fperm hmG2))
  intro arG2 mG2 hArG2Wf hArGStep2 hmG2
  have h1 := fmpzPolyAt_to_slot_sep
    (by fperm hmG2 : (FmpzPolyAt stJ divPtr divV ⋆ _) mG2)
  rw [hDbPtr] at h1
  have h2 := bivBFrame_pack hBNorm hBne hbaBLe hbaB56 (m := mG2) (by unfold BivBFrame; fperm h1)
  exact hOk arG2 mG2 hArG2Wf hArGStep2 ⟨hgP'N, hgP'Ne, hRdivNe, hRdivScale⟩ (by fperm h2)

private theorem wp_subres_hp_branch {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr resPtr fPtr gPtr aPtr bPtr rPtr gpPtr hpPtr tmpPtr divPtr delta : BitVec 64}
    {st stJ : PoolState} {ar arG2 : ArenaState} {F G Acur Bcur Rdiv : BivZPoly}
    {gP' hP : FmpzPoly} {R : Mem 64 → Prop} {mG2 : Mem 64} {Jh : Cont []}
    (hOne : Γ.Has "fmpz_poly_one" fmpzPolyOneSpec)
    (hMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulSpec)
    (hDiv : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec)
    (hStJWf : stJ.Wf) (hStJExt : st.Extends stJ) (hArG2Wf : arG2.Wf) (hArG2Ext : ar.Extends arG2)
    (hDeltaToNat : delta.toNat = Acur.length - Bcur.length)
    (hDel56 : Acur.length - Bcur.length < 2 ^ 56)
    (hgP'N : zPolyIsNormal gP') (hgP'Ne : gP' ≠ []) (hhPN : zPolyIsNormal hP) (hhPne : hP ≠ [])
    (hmG2B : (FlintPolyCtxAt ctxPtr stJ arG2 ⋆ FmpzPolySlot resPtr ⋆ BivPolyAt stJ fPtr F ⋆
      BivPolyAt stJ gPtr G ⋆ BivPolyAt stJ aPtr Acur ⋆ BivPolyAt stJ bPtr Bcur ⋆
      BivPolyAt stJ rPtr Rdiv ⋆ FmpzPolyAt stJ gpPtr gP' ⋆ FmpzPolyAt stJ hpPtr hP ⋆
      FmpzPolySlot tmpPtr ⋆ FmpzPolySlot divPtr ⋆ R) mG2)
    (hOom : ∀ {st' ar' P m'}, st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot resPtr ⋆
       BivPolyAt st' fPtr F ⋆ BivPolyAt st' gPtr G ⋆ R ⋆ P) m' → Q (0#64, ()) m')
    (hJH : ∀ m', SubresHpInv ctxPtr resPtr fPtr gPtr aPtr bPtr rPtr gpPtr hpPtr tmpPtr divPtr
      st ar F G Acur Bcur Rdiv gP' hP R m' → Jh () m') :
    (delta = 1#64 → ∃ v, loadVal mG2 i64 (ctxPtr + (8 : BitVec 64)) = some v ∧
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
        (Arg.var v, Arg.var hpPtr, Arg.var gpPtr, ()) (ifZeroRet0 (Expr.jump Jh ()))) mG2) ∧
    (delta ≠ 1#64 → wp Γ Q X (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.jump Jh ()) Blocks.nil)
      (fun J2 => Expr.let_ (ts := [.bool]) ⟨.cmp .ult i64, (Arg.imm 1, Arg.var delta, ())⟩ fun c =>
        Expr.jnz (Arg.var c.fst)
          (loadField8 ctxPtr fun v0 =>
            Expr.call (as := [i64, i64]) "fmpz_poly_one" (Arg.var v0, Arg.var divPtr, ())
              (ifZeroRet0 (subresPowExpr ctxPtr tmpPtr divPtr gpPtr delta
                (subresDivPowExpr ctxPtr tmpPtr divPtr hpPtr delta
                  (loadField8 ctxPtr fun v =>
                    Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
                      (Arg.var v, Arg.var hpPtr, Arg.var divPtr, ())
                      (ifZeroRet0 (Expr.jump J2.fst ())))))))
          (Expr.jump J2.fst ()))) mG2) := by
  let hPInv := SubresHpInv ctxPtr resPtr fPtr gPtr aPtr bPtr rPtr gpPtr hpPtr tmpPtr divPtr
    st ar F G Acur Bcur Rdiv gP' hP R
  constructor
  · intro hDel1Bv
    have hDel1 : Acur.length - Bcur.length = 1 := by
      have h1 := congrArg BitVec.toNat hDel1Bv; rw [hDeltaToNat] at h1; simpa using h1
    have hmG2HpSl := fmpzPolyAt_to_slot_sep
      (by fperm hmG2B : (FmpzPolyAt stJ hpPtr hP ⋆ _) mG2)
    apply wp_subres_set_oom hSet hStJWf hArG2Wf (by fperm hmG2HpSl)
      (fun arH2 mH2 h1 h2 hmH2 => by
        exact hOom hStJWf hStJExt h1 (ArenaState.Extends.trans hArG2Ext h2) (by fperm hmH2))
    intro arH2 mH2 hArH2Wf hArHStep2 hmH2; fsteps_straight
    exact hJH mH2 ⟨stJ, arH2, gP', hStJWf, hStJExt, hArH2Wf,
      ArenaState.Extends.trans hArG2Ext hArHStep2, hgP'N, hgP'Ne,
      Or.inr ⟨by omega, fun n => by rw [hDel1]; simp [Rat.pow_zero, Rat.pow_succ]⟩, by fperm hmH2⟩
  · intro hDelNe1Bv
    have hDelNe1 : Acur.length - Bcur.length ≠ 1 := fun h =>
      hDelNe1Bv (by apply BitVec.eq_of_toNat_eq; rw [hDeltaToNat, h]; rfl)
    apply wp_join0 (P := hPInv)
    · intro _ mH h; exact hJH mH h
    intro _ hJH2; fguard => hDelGt1Bv hDelLe1Bv
    · fsteps_straight
      have hDelGt1 : 1 < Acur.length - Bcur.length := by
        rw [hDeltaToNat] at hDelGt1Bv; exact hDelGt1Bv
      let RFh : PoolState → Mem 64 → Prop := fun st_ =>
        FmpzPolySlot resPtr ⋆ BivPolyAt st_ fPtr F ⋆ BivPolyAt st_ gPtr G ⋆
        BivPolyAt st_ aPtr Acur ⋆ BivPolyAt st_ bPtr Bcur ⋆ BivPolyAt st_ rPtr Rdiv ⋆ R
      apply wp_subres_hp_gt1 (Rest := RFh) hOne hMul hDiv hSet hStJWf hArG2Wf
        (by rw [hDeltaToNat]; exact hDelGt1) (by rw [hDeltaToNat]; omega) hgP'N hgP'Ne hhPne
        (by dsimp only [RFh]; fperm hmG2B)
        (fun {st1' ar1' P m1'} h1 h2 h3 h4 hm1' => by
          dsimp only [RFh] at hm1'
          exact hOom h1 (PoolState.Extends.trans hStJExt h2) h3
            (ArenaState.Extends.trans hArG2Ext h4) (by fperm hm1'))
      intro stE arE3 divE mE3 hStEWf hStES hArE3Wf hArE3S hDivEN hDivENe hDivEEv hmE3
      dsimp only [RFh] at hmE3; fsteps_straight; rw [hDeltaToNat] at hDivEEv
      exact hJH2 mE3 ⟨stE, arE3, divE, hStEWf, PoolState.Extends.trans hStJExt hStES, hArE3Wf,
        ArenaState.Extends.trans hArG2Ext hArE3S, hDivEN, hDivENe,
        Or.inr ⟨by omega, hDivEEv⟩, by fperm hmE3⟩
    · fsteps_straight
      have hDel0 : Acur.length - Bcur.length = 0 := by rw [hDeltaToNat] at hDelLe1Bv; omega
      exact hJH2 mG2 ⟨stJ, arG2, hP, hStJWf, hStJExt, hArG2Wf, hArG2Ext, hhPN, hhPne,
        Or.inl ⟨hDel0, rfl⟩, hmG2B⟩

private theorem wp_subres_alloc24_ext {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr : BitVec 64} {st : PoolState} {ar0 ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hArWf : ar.Wf) (hExt0 : ar0.Extends ar) (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ R) m)
    (hCont : ∀ p ar' m', ar'.Wf → ar0.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ subresOptRegion p 24 ⋆ R) m' → wp Γ Q X (k (p, ())) m') :
    ∃ v, loadVal m i64 (ctxPtr + (8 : BitVec 64)) = some v ∧
      wp Γ Q X (Expr.call (as := [i64, i64]) "fmpz_poly_arena_alloc"
        (Arg.var v, Arg.imm 24, ()) k) m :=
  wp_arena_alloc_ctx24 hAlloc hArWf hm fun p ar' m' hWf hStep hm' =>
    hCont p ar' m' hWf (ArenaState.Extends.trans hExt0 hStep) hm'

private theorem wp_load64_sr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem brep_biv_subresultant_res_t_wp (Γ : Env)
    (hZero : Γ.Has "fmpz_poly_zero" fmpzPolyZeroSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hBivSet : Γ.Has "brep_biv_set" brepBivSetSpec)
    (hOne : Γ.Has "fmpz_poly_one" fmpzPolyOneSpec)
    (hPolyMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulSpec)
    (hPolySet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec)
    (hPolyNeg : Γ.Has "fmpz_poly_neg" fmpzPolyNegSpec)
    (hPseudoRem : Γ.Has "brep_biv_pseudo_rem_t" brepBivPseudoRemTSpec)
    (hIsZero : Γ.Has "fmpz_poly_is_zero" fmpzPolyIsZeroSpec)
    (hDivexact : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactSpec)
    (hBivNorm : Γ.Has "brep_biv_normalise" brepBivNormaliseSpec) :
    ∀ xs m Q X, brepBivSubresultantResTSpec xs m Q X →
      Func.wp Γ brep_biv_subresultant_res_t.body xs m Q X := by
  dsimp [brep_biv_subresultant_res_t]
  rintro ⟨ctxPtr, resPtr, fPtr, gPtr, ⟨⟩⟩ m Q X ⟨st, ar, F, G, R, hStWf, hArWf, hm, hQ⟩
  let hRetFail {rc stF arF P mF} :=
    subres_ret_fail hQ (rc := rc) (stF := stF) (arF := arF) (P := P) (mF := mF)
  let hRetOk {stF arF Res P mF} :=
    subres_ret_ok hQ (stF := stF) (arF := arF) (Res := Res) (P := P) (mF := mF)
  unfold Func.wp brep_biv_subresultant_res_t_body; fsteps_straight
  have hmSl0 := fmpzPolyEmptySlot_to_slot_sep (by fperm hm : (FmpzPolyEmptySlot resPtr ⋆ _) m)
  apply wp_zpoly_zero_sep hZero hStWf (by fperm hmSl0)
  intro m0 hm0; fsteps_straight
  obtain ⟨hFnorm, hF56, hLdFLen⟩ := bivPolyAt_load_len (by fperm hm0 : (BivPolyAt st fPtr F ⋆ _) m0)
  obtain ⟨hGnorm, hG56, hLdGLen⟩ := bivPolyAt_load_len (by fperm hm0 : (BivPolyAt st gPtr G ⋆ _) m0)
  apply wp_load64_sr hLdFLen
  fguard => hF0Bv hFne0
  · fsteps_straight; have hFnil := subres_list_eq_nil_of_bv0 hF56 hF0Bv; subst hFnil
    exact (hQ 1#64 st ar [] m0 (Or.inr (Or.inl rfl)) hStWf (PoolState.Extends.refl st) hArWf
      (ArenaState.Extends.refl ar)).1 rfl (bivIsResultantT_nil_left G)
      (fun _ _ _ _ _ => rfl) (by fperm hm0)
  · fsteps_straight
    have hFne : F ≠ [] := subres_ne_nil_of_bv_ne0 hFne0
    have hFpos : 0 < F.length := List.length_pos_iff.mpr hFne
    apply wp_load64_sr hLdGLen
    fguard => hG0Bv hGne0
    · fsteps_straight; have hGnil := subres_list_eq_nil_of_bv0 hG56 hG0Bv; subst hGnil
      exact (hQ 1#64 st ar [] m0 (Or.inr (Or.inl rfl)) hStWf (PoolState.Extends.refl st) hArWf
        (ArenaState.Extends.refl ar)).1 rfl (bivIsResultantT_nil_right F)
        (fun _ _ _ _ _ => rfl) (by fperm hm0)
    · fsteps_straight
      have hGne : G ≠ [] := subres_ne_nil_of_bv_ne0 hGne0
      have hGpos : 0 < G.length := List.length_pos_iff.mpr hGne
      have hm0Sl := fmpzPolyAt_to_slot_sep (by fperm hm0 : (FmpzPolyAt st resPtr [] ⋆ _) m0)
      apply wp_subres_alloc24_ext hAlloc hArWf (ArenaState.Extends.refl ar) (by fperm hm0Sl)
      intro aPtr ar1 m1 hAr1Wf hAr1Ext hm1; fsteps_straight
      apply wp_subres_alloc24_ext hAlloc hAr1Wf hAr1Ext (by fperm hm1)
      intro bPtr ar2 m2 hAr2Wf hAr2Ext hm2; fsteps_straight
      apply wp_subres_alloc24_ext hAlloc hAr2Wf hAr2Ext (by fperm hm2)
      intro rPtr ar3 m3 hAr3Wf hAr3Ext hm3; fsteps_straight
      apply wp_subres_alloc24_ext hAlloc hAr3Wf hAr3Ext (by fperm hm3)
      intro gpPtr ar4 m4 hAr4Wf hAr4Ext hm4; fsteps_straight
      apply wp_subres_alloc24_ext hAlloc hAr4Wf hAr4Ext (by fperm hm4)
      intro hpPtr ar5 m5 hAr5Wf hAr5Ext hm5; fsteps_straight
      apply wp_subres_alloc24_ext hAlloc hAr5Wf hAr5Ext (by fperm hm5)
      intro tmpPtr ar6 m6 hAr6Wf hAr6Ext hm6; fsteps_straight
      apply wp_subres_alloc24_ext hAlloc hAr6Wf hAr6Ext (by fperm hm6)
      intro divPtr ar7 m7 hAr7Wf hAr7Ext hm7
      have hOom7 : Q (0#64, ()) m7 := hRetFail (Or.inl rfl) hStWf (PoolState.Extends.refl st)
        hAr7Wf hAr7Ext (by fperm hm7)
      fguard_ok hOom7 => haNe; fguard_ok hOom7 => hbNe; fguard_ok hOom7 => hrNe
      fguard_ok hOom7 => hgpNe; fguard_ok hOom7 => hhpNe; fguard_ok hOom7 => htmpNe
      fguard_ok hOom7 => hdivNe; fsteps_straight
      have hm7Reg := subres_alloc7_reg haNe hbNe hrNe hgpNe hhpNe htmpNe hdivNe
        (by fperm hm7 : (subresOptRegion aPtr 24 ⋆ subresOptRegion bPtr 24 ⋆
          subresOptRegion rPtr 24 ⋆ subresOptRegion gpPtr 24 ⋆ subresOptRegion hpPtr 24 ⋆
          subresOptRegion tmpPtr 24 ⋆ subresOptRegion divPtr 24 ⋆
          (FlintPolyCtxAt ctxPtr st ar7 ⋆ FmpzPolySlot resPtr ⋆ BivPolyAt st fPtr F ⋆
           BivPolyAt st gPtr G ⋆ R)) m7)
      apply wp_subres_init_4slots hm7Reg
      intro m11 hm11Raw; fsteps_straight
      apply wp_join_vars1 (t1 := i64)
        (Inv := fun swapped mSw => ∃ (arSw : ArenaState) (A0 B0 : BivZPoly),
          arSw.Wf ∧ ar.Extends arSw ∧
          ((F.length ≥ G.length ∧ A0 = F ∧ B0 = G ∧ swapped = 0#64) ∨
           (F.length < G.length ∧ A0 = G ∧ B0 = F ∧ swapped = 1#64)) ∧
          (FlintPolyCtxAt ctxPtr st arSw ⋆ FmpzPolySlot resPtr ⋆ BivPolyAt st fPtr F ⋆
           BivPolyAt st gPtr G ⋆ BivPolyAt st aPtr A0 ⋆ BivPolyAt st bPtr B0 ⋆
           BivPolyEmptySlot rPtr ⋆ FmpzPolySlot gpPtr ⋆ FmpzPolySlot hpPtr ⋆
           FmpzPolySlot tmpPtr ⋆ FmpzPolySlot divPtr ⋆ R) mSw)
      · intro _ swapped mSw ⟨arSw, A0, B0, hArSwWf, hArSwExt, hSwCase, hmSw⟩; fsteps_straight
        apply wp_join_vars1 (t1 := i64)
          (Inv := fun sign0 mSg => mSw = mSg ∧ (sign0 = 0#64 ∨ sign0 = 1#64) ∧
            ((F.length ≥ G.length ∧ A0 = F ∧ B0 = G ∧ sign0 = 0#64) ∨
             (F.length < G.length ∧ A0 = G ∧ B0 = F ∧
               sign0 = if ((BitVec.ofNat 64 (F.length - 1) &&&
                 BitVec.ofNat 64 (G.length - 1)) &&& 1#64) ≠ 0#64 then 1#64 else 0#64)))
        · intro _ sign0 mSg ⟨rfl, hSign0, hCase0⟩; fsteps_straight
          obtain ⟨hA0Norm, hA056, hLdA0Len⟩ := bivPolyAt_load_len
            (by fperm hmSw : (BivPolyAt st aPtr A0 ⋆ _) mSw)
          obtain ⟨hB0Norm, hB056, hLdB0Len⟩ := bivPolyAt_load_len
            (by fperm hmSw : (BivPolyAt st bPtr B0 ⋆ _) mSw)
          have hA0pos : 0 < A0.length := by
            rcases hCase0 with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> omega
          have hB0LeA0 : B0.length ≤ A0.length := by
            rcases hCase0 with ⟨h, rfl, rfl, _⟩ | ⟨h, rfl, rfl, _⟩ <;> omega
          apply wp_load64_sr hLdB0Len
          fguard => hB0Eq1Bv hB0Ne1Bv
          · -- 5a. Base case `b->len_t == 1ULL`
            fsteps_straight
            obtain ⟨b0, rfl⟩ :=
              List.length_eq_one_iff.mp (subres_list_len_one_of_bv1 hB056 hB0Eq1Bv)
            obtain ⟨bc0, ba0, _, _, _, hmSwB0⟩ := bivPolyAt_singleton_unpack
              (by fperm hmSw : (BivPolyAt st bPtr [b0] ⋆ _) mSw)
            let RF5a : PoolState → Mem 64 → Prop := fun st_ =>
              BivPolyAt st_ fPtr F ⋆ BivPolyAt st_ gPtr G ⋆ BivPolyEmptySlot rPtr ⋆
              cell64 (bPtr + 8#64) 1#64 ⋆ cell64 (bPtr + 16#64) (BitVec.ofNat 64 ba0) ⋆
              FmpzPolySlotsAt (bc0 + 24#64) (ba0 - 1) ⋆ FmpzPolySlot gpPtr ⋆
              FmpzPolySlot hpPtr ⋆ FmpzPolySlot divPtr ⋆ R
            apply wp_subres_base_b1 (Rest := RF5a) hOne hPolyMul hPolySet hStWf hArSwWf
              hA0pos hA056 (subres_case5a_sign0 hCase0) (by dsimp only [RF5a]; fperm hmSwB0)
              (fun {st1 ar1 P m1} h1 h2 h3 h4 hm1 => by
                dsimp only [RF5a] at hm1
                exact hRetFail (Or.inl rfl) h1 h2 h3 (ArenaState.Extends.trans hArSwExt h4)
                  (by fperm hm1))
            intro stP arP ResP mP hStPWf hStPExt hArPWf hArPS hInt hReal hmP
            dsimp only [RF5a] at hmP
            obtain ⟨hRes, hVan⟩ := subres_case5a_post hFne hGne hCase0 hInt hReal
            exact hRetOk (Res := ResP) hStPWf hStPExt hArPWf
              (ArenaState.Extends.trans hArSwExt hArPS) hRes hVan (by fperm hmP)
          · -- 5b. Main Collins–Brown Subresultant PRS (`2 ≤ B0.length ≤ A0.length`)
            fsteps_straight
            have hB0Ge2 : 2 ≤ B0.length := by
              by_cases h1 : B0.length = 1
              · exfalso; exact hB0Ne1Bv (by rw [h1])
              · rcases hCase0 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega
            have hFGe2 : 2 ≤ F.length := by
              rcases hCase0 with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ <;> omega
            have hGGe2 : 2 ≤ G.length := by
              rcases hCase0 with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ <;> omega
            apply wp_subres_one_oom hOne hStWf hArSwWf (by fperm hmSw)
              (fun ar1 m1 h1 h2 hm1 => by
                exact hRetFail (Or.inl rfl) hStWf (PoolState.Extends.refl st) h1
                  (ArenaState.Extends.trans hArSwExt h2) (by fperm hm1))
            intro arG1 mG1 hArG1Wf hArG1Step hmG1; fsteps_straight
            have hArG1Ext := ArenaState.Extends.trans hArSwExt hArG1Step
            apply wp_subres_one_oom hOne hStWf hArG1Wf (by fperm hmG1)
              (fun ar1 m1 h1 h2 hm1 => by
                exact hRetFail (Or.inl rfl) hStWf (PoolState.Extends.refl st) h1
                  (ArenaState.Extends.trans hArG1Ext h2) (by fperm hm1))
            intro arH1 mH1 hArH1Wf hArH1Step hmH1; fsteps_straight
            have hArH1Ext := ArenaState.Extends.trans hArG1Ext hArH1Step
            let OuterInv := SubresOuterInv ctxPtr resPtr fPtr gPtr aPtr bPtr rPtr gpPtr hpPtr
              tmpPtr divPtr st ar F G R
            apply wp_loop_vars2 (t1 := i64) (t2 := i64)
              (μ := fun (_ : BitVec 64) (iter : BitVec 64) => 258 - iter.toNat) (Inv := OuterInv)
            · intro _ sign iter mL ihL hOuter
              obtain ⟨hIterLe, hSign01, stL, arL, Acur, Bcur, gP, hP, Bad,
                hStLWf, hStLExt, hArLWf, hArLExt, hALen2, hBne, hBA, hgPN, hgPne, hhPN, hhPne,
                hBadN, hBadNe, hSubInv, hmL⟩ := hOuter
              fsteps_straight
              obtain ⟨hBNorm, hB56, hLdBLen⟩ := bivPolyAt_load_len
                (by fperm hmL : (BivPolyAt stL bPtr Bcur ⋆ _) mL)
              obtain ⟨hANorm, hA56, hLdALen⟩ := bivPolyAt_load_len
                (by fperm hmL : (BivPolyAt stL aPtr Acur ⋆ _) mL)
              apply wp_load64_sr hLdBLen
              fguard => hBLt1 hBLe1Bv
              · have hBGe2 : 2 ≤ Bcur.length := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hBLt1; omega
                fguard => _ hIterLe256
                · fsteps_straight
                  exact hRetFail (Or.inr rfl) hStLWf hStLExt hArLWf hArLExt (by fperm hmL)
                · fsteps_straight
                  have hIterNat : iter.toNat ≤ 256 := hIterLe256
                  have hIter1ToNat : (iter + (1 : BitVec 64)).toNat = iter.toNat + 1 :=
                    bv_add1_toNat (by omega)
                  apply wp_load64_sr hLdALen; fsteps_straight
                  apply wp_load64_sr hLdBLen; fsteps_straight
                  have hDaEq := bv_ofNat_sub1 (n := Acur.length) (by omega) hA56
                  have hDbEq := bv_ofNat_sub1 (n := Bcur.length) (by omega) hB56
                  have hDeltaToNat := subres_delta_toNat hBGe2 hBA hA56 hB56
                  apply wp_join_vars1 (t1 := i64)
                    (Inv := fun sign' mS => mL = mS ∧
                      sign' = if ((BitVec.ofNat 64 (Acur.length - 1) &&&
                        BitVec.ofNat 64 (Bcur.length - 1)) &&& 1#64) ≠ 0#64
                        then sign ^^^ 1#64 else sign)
                  · intro _ sign' mS ⟨rfl, hSign'Eq⟩; fsteps_straight
                    apply wp_call_of_spec; apply hPseudoRem; dsimp only [vals, Arg.val]
                    refine ⟨stL, arL, Acur, Bcur, FmpzPolySlot resPtr ⋆ BivPolyAt stL fPtr F ⋆
                      BivPolyAt stL gPtr G ⋆ FmpzPolyAt stL gpPtr gP ⋆ FmpzPolyAt stL hpPtr hP ⋆
                      FmpzPolySlot tmpPtr ⋆ FmpzPolySlot divPtr ⋆ R,
                      hStLWf, hArLWf, by fperm hmL, ?_⟩
                    intro rcPr st1 ar1 Rcur m1 _ hSt1Wf hStStep1 hAr1Wf hArStep1 _
                    have hSt1Ext := PoolState.Extends.trans hStLExt hStStep1
                    have hAr1Ext := ArenaState.Extends.trans hArLExt hArStep1
                    constructor
                    · intro hRc1 _ hRLtB hPrem _ hm1; subst hRc1
                      apply wp_ifNeOneRet0_one; fsteps_straight
                      have hm1M := subres_mono4 hStStep1 (by fperm hm1 :
                        (BivPolyAt stL fPtr F ⋆ BivPolyAt stL gPtr G ⋆ FmpzPolyAt stL gpPtr gP ⋆
                         FmpzPolyAt stL hpPtr hP ⋆ (FlintPolyCtxAt ctxPtr st1 ar1 ⋆
                         FmpzPolySlot resPtr ⋆ BivPolyAt st1 aPtr Acur ⋆ BivPolyAt st1 bPtr Bcur ⋆
                         BivPolyAt st1 rPtr Rcur ⋆ FmpzPolySlot tmpPtr ⋆
                         FmpzPolySlot divPtr ⋆ R)) m1)
                      obtain ⟨hRNorm, hR56, hLdRLen⟩ := bivPolyAt_load_len
                        (by fperm hm1M : (BivPolyAt st1 rPtr Rcur ⋆ _) m1)
                      apply wp_load64_sr hLdRLen
                      fguard => hR0Bv hRne0Bv
                      · fsteps_straight
                        have hRnil := subres_list_eq_nil_of_bv0 hR56 hR0Bv; subst hRnil
                        apply wp_zpoly_zero_sep hZero hSt1Wf (by fperm hm1M)
                        intro mZ hmZ; fsteps_straight
                        have hAgree := biv_subres_zero_eq hBne hBGe2 hBA hPrem hSubInv
                        obtain ⟨hRes, hVan⟩ := biv_subres_exact_and_vanishes hFGe2 hGGe2
                          hBadN hBadNe hAgree
                        exact hRetOk (Res := []) hSt1Wf hSt1Ext hAr1Wf hAr1Ext hRes (fun _ => hVan)
                          (by fperm hmZ)
                      · fsteps_straight
                        have hRne : Rcur ≠ [] := subres_ne_nil_of_bv_ne0 hRne0Bv
                        apply wp_subres_set_oom hPolySet hSt1Wf hAr1Wf (by fperm hm1M)
                          (fun ar2 m2 h1 h2 hm2 => by
                            exact hRetFail (Or.inl rfl) hSt1Wf hSt1Ext h1
                              (ArenaState.Extends.trans hAr1Ext h2) (by fperm hm2))
                        intro ar2 m2 hAr2Wf hArStep2 hm2; fsteps_straight
                        have hAr2Ext := ArenaState.Extends.trans hAr1Ext hArStep2
                        -- Loop B: `div = g_p * h_p^delta`
                        let RFb : PoolState → Mem 64 → Prop := fun st_ =>
                          FmpzPolySlot resPtr ⋆ BivPolyAt st_ fPtr F ⋆ BivPolyAt st_ gPtr G ⋆
                          BivPolyAt st_ aPtr Acur ⋆ BivPolyAt st_ bPtr Bcur ⋆
                          BivPolyAt st_ rPtr Rcur ⋆ FmpzPolyAt st_ gpPtr gP ⋆ R
                        apply wp_subres_pow_loop (Rest := RFb) hPolyMul hPolySet hSt1Wf hAr2Wf
                          (by rw [hDeltaToNat]; omega) hgPN hgPne hhPN hhPne
                          (by dsimp only [RFb]; fperm hm2)
                          (fun {st1' ar1' P m1'} h1 h2 h3 h4 hm1' => by
                            dsimp only [RFb] at hm1'
                            exact hRetFail (Or.inl rfl) h1 (PoolState.Extends.trans hSt1Ext h2)
                              h3 (ArenaState.Extends.trans hAr2Ext h4) (by fperm hm1'))
                        intro stK arK divV mK hStKWf hStKStep hArKWf hArKStep hDivN hDivNe hDivEv
                          hmK
                        dsimp only [RFb] at hmK; fsteps_straight
                        have hStKExt := PoolState.Extends.trans hSt1Ext hStKStep
                        have hArKExt := ArenaState.Extends.trans hAr2Ext hArKStep
                        have hDivVal : ∀ n : Int, (evalZPolyInt divV n : Rat) =
                            (evalZPolyInt gP n : Rat) *
                              (evalZPolyInt hP n : Rat) ^ (Acur.length - Bcur.length) := by
                          rw [hDeltaToNat] at hDivEv; exact hDivEv
                        have hmKR : (BivPolyAt stK rPtr Rcur ⋆ (FlintPolyCtxAt ctxPtr stK arK ⋆
                            FmpzPolySlot resPtr ⋆ BivPolyAt stK fPtr F ⋆ BivPolyAt stK gPtr G ⋆
                            BivPolyAt stK aPtr Acur ⋆ BivPolyAt stK bPtr Bcur ⋆
                            FmpzPolyAt stK gpPtr gP ⋆ FmpzPolyAt stK hpPtr hP ⋆
                            FmpzPolySlot tmpPtr ⋆ FmpzPolyAt stK divPtr divV ⋆ R)) mK := by
                          fperm hmK
                        rcases sep_iff.mp hmKR with
                          ⟨mRB, mRR, huR, hdR, ⟨_, rcPtr, raCap, hRLe, hRA56, hRB⟩, hmRR⟩
                        -- Loop `j = 0 .. Rcur.length`: divide `r->c[j]` by `divV`
                        let RFj0 : PoolState → Mem 64 → Prop := fun st_ =>
                          FmpzPolySlot resPtr ⋆ BivPolyAt st_ fPtr F ⋆ BivPolyAt st_ gPtr G ⋆
                          BivPolyAt st_ aPtr Acur ⋆ BivPolyAt st_ bPtr Bcur ⋆
                          FmpzPolyAt st_ gpPtr gP ⋆ FmpzPolyAt st_ hpPtr hP ⋆ R
                        apply wp_subres_div_r_loop (Rest := RFj0) hIsZero hDivexact hPolySet
                          hStKWf hArKWf hRLe hRA56 hDivNe
                          (by dsimp only [RFj0]; have h0 := sep_iff.mpr ⟨mRB, mRR, huR, hdR, hRB,
                                hmRR⟩; fperm h0)
                          (fun {st1' ar1' P m1'} h1 h2 h3 h4 hm1' => by
                            dsimp only [RFj0] at hm1'
                            exact hRetFail (Or.inl rfl) h1 (PoolState.Extends.trans hStKExt h2)
                              h3 (ArenaState.Extends.trans hArKExt h4) (by fperm hm1'))
                        intro stJ arJ Rdiv mJ hStJWf hStJStep hArJWf hArJStep hRdivLen hRdivEnt hmJ
                        dsimp only [RFj0] at hmJ
                        have hStJExt := PoolState.Extends.trans hStKExt hStJStep
                        have hArJExt := ArenaState.Extends.trans hArKExt hArJStep
                        apply wp_subres_norm_and_gp hBivNorm hPolySet hStJWf hArJWf hBNorm hBne
                          hB56 hRNorm hRne hRdivLen hRdivEnt (by fperm hmJ)
                          (fun {arG2 P mG2} h1 h2 hmG2 => by
                            exact hRetFail (Or.inl rfl) hStJWf hStJExt h1
                              (ArenaState.Extends.trans hArJExt h2) (by fperm hmG2))
                        intro arG2 mG2 hArG2Wf hArGStep2
                        dsimp only
                        rintro ⟨hgP'N, hgP'Ne, hRdivNe, hRdivScale⟩ hmG2B
                        let gP' := Bcur.getD (Bcur.length - 1) []
                        have hArG2Ext := ArenaState.Extends.trans hArJExt hArGStep2
                        let hPInv := SubresHpInv ctxPtr resPtr fPtr gPtr aPtr bPtr rPtr
                          gpPtr hpPtr tmpPtr divPtr st ar F G Acur Bcur Rdiv gP' hP R
                        apply wp_join0 (P := hPInv)
                        · intro _ mH hH
                          obtain ⟨stH, arH, hP', hStHWf, hStHExt, hArHWf, hArHExt,
                            hhP'N, hhP'Ne, hH'Spec, hmH⟩ := hH
                          fsteps_straight
                          apply wp_subres_ab_shift hBivSet hStHWf hArHWf (by fperm hmH)
                            (fun {ar1 P m1} h1 h2 hm1 => by
                              exact hRetFail (Or.inl rfl) hStHWf hStHExt h1
                                (ArenaState.Extends.trans hArHExt h2) (by fperm hm1))
                          intro arRr mS2 hArRrWf hArRrS hmRr; fsteps_straight
                          obtain ⟨hBad'N, hBad'Ne, hSign'01, hSubInv'⟩ :=
                            biv_subres_step_inv hBne hBGe2 hBA hRNorm hRne hRLtB hRdivNe
                              (by omega) hBadN hBadNe hSign01 hSign'Eq hPrem hDivVal
                              hRdivScale hH'Spec hSubInv
                          exact ihL sign' (iter + (1 : BitVec 64)) mS2 (by rw [hIter1ToNat]; omega)
                            ⟨by rw [hIter1ToNat]; omega, hSign'01, stH, arRr, Bcur, Rdiv, gP', hP',
                              zPolyMul Bad (Rcur.getD (Rcur.length - 1) []), hStHWf, hStHExt,
                              hArRrWf, ArenaState.Extends.trans hArHExt hArRrS, hBGe2, hRdivNe,
                              by omega, hgP'N, hgP'Ne, hhP'N, hhP'Ne, hBad'N, hBad'Ne, hSubInv',
                              by fperm hmRr⟩
                        · intro _ hJH
                          have hBr := wp_subres_hp_branch (X := X) hOne hPolyMul hDivexact hPolySet
                            hStJWf hStJExt hArG2Wf hArG2Ext hDeltaToNat (by omega) hgP'N hgP'Ne
                            hhPN hhPne (by fperm hmG2B)
                            (fun {st' ar' P m'} h1 h2 h3 h4 hm' => hRetFail (Or.inl rfl) h1 h2 h3
                              h4 hm') hJH
                          fguard => hDel1 hDelNe1
                          · fsteps_straight; exact hBr.1 hDel1
                          · fsteps_straight; exact hBr.2 hDelNe1
                    · intro hRcNe1 hm1
                      apply wp_ifNeOneRet0_ne hRcNe1
                      have hm1M := subres_mono4 hStStep1 (by fperm hm1 :
                        (BivPolyAt stL fPtr F ⋆ BivPolyAt stL gPtr G ⋆ FmpzPolyAt stL gpPtr gP ⋆
                         FmpzPolyAt stL hpPtr hP ⋆ (FlintPolyCtxAt ctxPtr st1 ar1 ⋆
                         FmpzPolySlot resPtr ⋆ BivPolyAt st1 aPtr Acur ⋆ BivPolyAt st1 bPtr Bcur ⋆
                         BivPolyEmptySlot rPtr ⋆ FmpzPolySlot tmpPtr ⋆
                         FmpzPolySlot divPtr ⋆ R)) m1)
                      exact hRetFail (Or.inl rfl) hSt1Wf hSt1Ext hAr1Wf hAr1Ext (by fperm hm1M)
                  · intro _ hJS; fguard => hBitNe hBitEq
                    · fsteps_straight
                      change ((BitVec.ofNat 64 Acur.length - (1 : BitVec 64)) &&&
                        (BitVec.ofNat 64 Bcur.length - (1 : BitVec 64))) &&& 1#64 ≠ 0#64 at hBitNe
                      rw [hDaEq, hDbEq] at hBitNe
                      exact hJS (sign ^^^ 1#64) mL ⟨rfl, (ite_eq_left hBitNe).symm⟩
                    · fsteps_straight
                      change ((BitVec.ofNat 64 Acur.length - (1 : BitVec 64)) &&&
                        (BitVec.ofNat 64 Bcur.length - (1 : BitVec 64))) &&& 1#64 = 0#64 at hBitEq
                      rw [hDaEq, hDbEq] at hBitEq
                      exact hJS sign mL ⟨rfl, (ite_eq_right (fun h => h hBitEq)).symm⟩
              · -- Outer loop exit (`b->len_t ≤ 1ULL`)
                fsteps_straight
                have hBLe1 : Bcur.length ≤ 1 := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hBLe1Bv; omega
                have hBLen1 : Bcur.length = 1 := by
                  have hPos := List.length_pos_iff.mpr hBne; omega
                apply wp_load64_sr hLdBLen
                fguard => hB0 _
                · exfalso; rw [hBLen1] at hB0
                  exact (by decide : (1#64 : BitVec 64) ≠ 0#64) hB0
                · fsteps_straight
                  obtain ⟨b0, rfl⟩ := List.length_eq_one_iff.mp hBLen1
                  obtain ⟨bcF, baF, _, _, _, hmLF⟩ := bivPolyAt_singleton_unpack
                    (by fperm hmL : (BivPolyAt stL bPtr [b0] ⋆ _) mL)
                  apply wp_load64_sr hLdALen; fsteps_straight
                  have hDaFinEq := bv_ofNat_sub1 (n := Acur.length) (by omega) hA56
                  have hDaFinToNat : (BitVec.ofNat 64 Acur.length - (1 : BitVec 64)).toNat =
                      Acur.length - 1 := by
                    rw [hDaFinEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  let RFex : PoolState → Mem 64 → Prop := fun st_ =>
                    BivPolyAt st_ fPtr F ⋆ BivPolyAt st_ gPtr G ⋆ BivPolyAt st_ aPtr Acur ⋆
                    BivPolyEmptySlot rPtr ⋆ cell64 (bPtr + 8#64) 1#64 ⋆
                    cell64 (bPtr + 16#64) (BitVec.ofNat 64 baF) ⋆
                    FmpzPolySlotsAt (bcF + 24#64) (baF - 1) ⋆ FmpzPolyAt st_ gpPtr gP ⋆
                    FmpzPolySlot divPtr ⋆ R
                  apply wp_subres_final_exit (Rest := RFex) hOne hPolyMul hDivexact hPolyNeg
                    hPolySet hStLWf hArLWf (by rw [hDaFinToNat]; omega)
                    (by rw [hDaFinToNat]; omega) hhPne (by dsimp only [RFex]; fperm hmLF)
                    (fun {st1' ar1' P m1'} h1 h2 h3 h4 hm1' => by
                      dsimp only [RFex] at hm1'
                      exact hRetFail (Or.inl rfl) h1 (PoolState.Extends.trans hStLExt h2) h3
                        (ArenaState.Extends.trans hArLExt h4) (by fperm hm1'))
                  intro stFin arFin ResFin mFin hStFinWf hStFinS hArFinWf hArFinS hFinalEq hmFin
                  dsimp only [RFex] at hmFin; rw [hDaFinToNat] at hFinalEq
                  have hAgree := biv_subres_final_eq hALen2 hFinalEq
                    (by simpa [List.length_singleton] using hSubInv)
                  obtain ⟨hRes, hVan⟩ := biv_subres_exact_and_vanishes hFGe2 hGGe2 hBadN hBadNe
                    hAgree
                  exact hRetOk (Res := ResFin) hStFinWf (PoolState.Extends.trans hStLExt hStFinS)
                    hArFinWf (ArenaState.Extends.trans hArLExt hArFinS) hRes (fun _ => hVan)
                    (by fperm hmFin)
            · intro _ hJL; fsteps_straight
              obtain ⟨hBad0N, hBad0Ne, hInitInv⟩ :=
                biv_subres_init_inv hFnorm hGnorm hFGe2 hGGe2 hCase0
              refine hJL sign0 0#64 mH1 ⟨by simp, hSign0, st, arH1, A0, B0, zPolyOne, zPolyOne,
                zPolyMul (F.getD (F.length - 1) []) (G.getD (G.length - 1) []),
                hStWf, PoolState.Extends.refl st, hArH1Wf, hArH1Ext, by omega,
                subres_ne_nil_of_len_ge2 hB0Ge2, hB0LeA0,
                rfl, by decide, rfl, by decide, hBad0N, hBad0Ne, ?_, by fperm hmH1⟩
              intro n hBad0; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hInitInv n hBad0
              exact ⟨h1, h2, h3, h4, h5, h5, h6⟩
        · intro _ hJSg; fguard => hSwNe0 hSwEq0
          · fsteps_straight
            rcases hSwCase with ⟨_, _, _, hSw0⟩ | ⟨hFLtG, hAG, hBF, _⟩
            · exact absurd hSw0 hSwNe0
            · obtain ⟨_, _, hLdFSw⟩ := bivPolyAt_load_len
                (by fperm hmSw : (BivPolyAt st fPtr F ⋆ _) mSw)
              obtain ⟨_, _, hLdGSw⟩ := bivPolyAt_load_len
                (by fperm hmSw : (BivPolyAt st gPtr G ⋆ _) mSw)
              apply wp_load64_sr hLdFSw; fsteps_straight
              apply wp_load64_sr hLdGSw
              fguard => hBitNe hBitEq
              · fsteps_straight
                change ((BitVec.ofNat 64 F.length - (1 : BitVec 64)) &&&
                  (BitVec.ofNat 64 G.length - (1 : BitVec 64))) &&& 1#64 ≠ 0#64 at hBitNe
                rw [bv_ofNat_sub1 hFpos hF56, bv_ofNat_sub1 hGpos hG56] at hBitNe
                exact hJSg 1#64 mSw ⟨rfl, Or.inr rfl, Or.inr ⟨hFLtG, hAG, hBF,
                  (ite_eq_left hBitNe).symm⟩⟩
              · fsteps_straight
                change ((BitVec.ofNat 64 F.length - (1 : BitVec 64)) &&&
                  (BitVec.ofNat 64 G.length - (1 : BitVec 64))) &&& 1#64 = 0#64 at hBitEq
                rw [bv_ofNat_sub1 hFpos hF56, bv_ofNat_sub1 hGpos hG56] at hBitEq
                exact hJSg 0#64 mSw ⟨rfl, Or.inl rfl, Or.inr ⟨hFLtG, hAG, hBF,
                  (ite_eq_right (fun h => h hBitEq)).symm⟩⟩
          · fsteps_straight
            rcases hSwCase with ⟨hFGeG, hAF, hBG, _⟩ | ⟨_, _, _, hSw1⟩
            · exact hJSg 0#64 mSw ⟨rfl, Or.inl rfl, Or.inl ⟨hFGeG, hAF, hBG, rfl⟩⟩
            · exact absurd (hSw1.symm.trans hSwEq0) (by decide)
      · intro _ hJSw; fsteps_straight
        obtain ⟨_, _, hLdF11⟩ := bivPolyAt_load_len
          (by fperm hm11Raw : (BivPolyAt st fPtr F ⋆ _) m11)
        obtain ⟨_, _, hLdG11⟩ := bivPolyAt_load_len
          (by fperm hm11Raw : (BivPolyAt st gPtr G ⋆ _) m11)
        apply wp_load64_sr hLdF11; fsteps_straight
        apply wp_load64_sr hLdG11
        fguard => hFGeGBv hFLtGBv
        · fsteps_straight
          have hFGeG : G.length ≤ F.length := by
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hFGeGBv; exact hFGeGBv
          apply wp_subres_biv_set2 hBivSet hStWf hAr7Wf (by fperm hm11Raw)
            (fun {ar1 P m1} h1 h2 hm1 => by
              exact hRetFail (Or.inl rfl) hStWf (PoolState.Extends.refl st) h1
                (ArenaState.Extends.trans hAr7Ext h2) (by fperm hm1))
          intro arS2 mS2 hArS2Wf hArS2S hmS2; fsteps_straight
          exact hJSw 0#64 mS2 ⟨arS2, F, G, hArS2Wf, ArenaState.Extends.trans hAr7Ext hArS2S,
            Or.inl ⟨hFGeG, rfl, rfl, rfl⟩, by fperm hmS2⟩
        · fsteps_straight
          have hFLtG : F.length < G.length := by
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hFLtGBv; exact hFLtGBv
          apply wp_subres_biv_set2 hBivSet hStWf hAr7Wf (by fperm hm11Raw)
            (fun {ar1 P m1} h1 h2 hm1 => by
              exact hRetFail (Or.inl rfl) hStWf (PoolState.Extends.refl st) h1
                (ArenaState.Extends.trans hAr7Ext h2) (by fperm hm1))
          intro arS2 mS2 hArS2Wf hArS2S hmS2; fsteps_straight
          exact hJSw 1#64 mS2 ⟨arS2, G, F, hArS2Wf, ArenaState.Extends.trans hAr7Ext hArS2S,
            Or.inr ⟨hFLtG, rfl, rfl, rfl⟩, by fperm hmS2⟩

#assert_std3 brep_biv_subresultant_res_t_wp

/-! ## 5. Complete `12/12` Segment Certificate (`brepBivPolySegCert`) -/

public theorem brepBivPoly_allFns_wf : AllFns Fn.Wf brepBivPoly_fns := by
  simp only [AllFns, brepBivPoly_fns]
  exact ⟨brep_biv_init_wf, brep_biv_normalise_wf, brep_biv_is_zero_wf, brep_biv_set_wf,
    brep_biv_content_s_wf, brep_biv_primitive_part_s_wf, brep_biv_deriv_t_wf,
    brep_biv_eval_t_rat_wf, brep_biv_eval_s_rat_wf, brep_biv_pseudo_rem_t_wf,
    brep_biv_subresultant_res_t_wf, brep_biv_bks_wall_nonzero_wf, trivial⟩

public theorem brepBivPolySpecs_sigs :
    brepBivPolySpecs.map SpecEntry.sig = brepBivPoly_fns.map Fn.sig := rfl

public theorem brepBivPolySegCert :
    SegCert
      (bigNumOomSpecs ++ flintFmpzPolyFullSpecs ++ flintArbFullSpecs ++
       flintAcbFullSpecs ++ flintQqbarFullSpecs)
      brepBivPoly_fns brepBivPolySpecs := by
  intro Γ hDeps hOwn
  have hBn : Γ.Sat bigNumOomSpecs := fun e he => hDeps e (by simp [he])
  have hZpFull : Γ.Sat flintFmpzPolyFullSpecs := fun e he => hDeps e (by simp [he])
  have hZp : Γ.Sat fmpzPolySpecs := sat_fmpzPolySpecs_of_full hZpFull
  have hArb : Γ.Sat flintArbFullSpecs := fun e he => hDeps e (by simp [he])
  have hAcb : Γ.Sat flintAcbFullSpecs := fun e he => hDeps e (by simp [he])
  have hQq : Γ.Sat flintQqbarFullSpecs := fun e he => hDeps e (by simp [he])
  have hBiFromI64 := has_bi_from_i64_oom hBn
  have hBiAdd := has_bi_add_oom hBn
  have hBiMul := has_bi_mul_oom hBn
  have hAlloc := has_fmpz_poly_arena_alloc hZpFull
  have hOne := has_fmpz_poly_one hZpFull
  have hPowBi := has_fmpz_poly_pow_bi hZpFull
  have hasZp := fun (n : String) (as bs : List Ty) (sp : Spec as bs)
      (hMem : ⟨n, as, bs, sp, false⟩ ∈ fmpzPolySpecs) =>
    Env.Sat.has_of_noExit_false hZp hMem rfl
  have hZero := hasZp "fmpz_poly_zero" [i64] [] fmpzPolyZeroSpec (by simp [fmpzPolySpecs])
  have hIsZero := hasZp "fmpz_poly_is_zero" [i64] [i64] fmpzPolyIsZeroSpec (by simp [fmpzPolySpecs])
  have hPolySet := hasZp "fmpz_poly_set" _ _ fmpzPolySetSpec (by simp [fmpzPolySpecs])
  have hPolyNeg := hasZp "fmpz_poly_neg" _ _ fmpzPolyNegSpec (by simp [fmpzPolySpecs])
  have hPolyAdd := hasZp "fmpz_poly_add" _ _ fmpzPolyAddSpec (by simp [fmpzPolySpecs])
  have hPolySub := hasZp "fmpz_poly_sub" _ _ fmpzPolySubSpec (by simp [fmpzPolySpecs])
  have hPolyMul := hasZp "fmpz_poly_mul" _ _ fmpzPolyMulSpec (by simp [fmpzPolySpecs])
  have hScalarMul := hasZp "fmpz_poly_scalar_mul_fmpz" _ _ fmpzPolyScalarMulFmpzSpec
    (by simp [fmpzPolySpecs])
  have hDivexact := hasZp "fmpz_poly_divexact" _ _ fmpzPolyDivexactSpec (by simp [fmpzPolySpecs])
  have hGcd := hasZp "fmpz_poly_gcd" _ _ fmpzPolyGcdSpec (by simp [fmpzPolySpecs])
  have hArbNz := has_arb_is_nonzero hArb
  have hAcbSetArb := has_acb_set_arb hAcb
  have hEvalAcb := has_qqbar_eval_poly_acb hQq
  have hasOwn := fun (n : String) (as bs : List Ty) (sp : Spec as bs)
      (hMem : ⟨n, as, bs, sp, false⟩ ∈ brepBivPolySpecs) =>
    Env.Sat.has_of_noExit_false hOwn hMem rfl
  have hBivInit := hasOwn "brep_biv_init" _ _ brepBivInitSpec (by simp [brepBivPolySpecs])
  have hBivNorm := hasOwn "brep_biv_normalise" _ _ brepBivNormaliseSpec (by simp [brepBivPolySpecs])
  have hBivSet := hasOwn "brep_biv_set" _ _ brepBivSetSpec (by simp [brepBivPolySpecs])
  have hBivContent := hasOwn "brep_biv_content_s" _ _ brepBivContentSSpec
    (by simp [brepBivPolySpecs])
  have hBivPseudoRem := hasOwn "brep_biv_pseudo_rem_t" _ _ brepBivPseudoRemTSpec
    (by simp [brepBivPolySpecs])
  simp only [TableImpl, brepBivPoly_fns, brepBivPolySpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_biv_init_wp Γ hAlloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_biv_normalise_wp Γ hIsZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_biv_is_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_biv_set_wp Γ hBivInit hPolySet⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_biv_content_s_wp Γ hZero hAlloc hIsZero hPolySet hGcd⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      brep_biv_primitive_part_s_wp Γ hBivContent hIsZero hBivInit hDivexact hBivNorm⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_biv_deriv_t_wp Γ hBivInit hIsZero hBiFromI64 hScalarMul hBivNorm⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      brep_biv_eval_t_rat_wp Γ hZero hAlloc hIsZero hPowBi hBiMul hScalarMul hPolyAdd hPolySet⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_biv_eval_s_rat_wp Γ hZero hAlloc hPowBi hIsZero hBiMul hBiAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      brep_biv_pseudo_rem_t_wp Γ hBivSet hAlloc hPolySet hPolyMul hPolySub hBivNorm⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_biv_subresultant_res_t_wp Γ hZero hAlloc hBivSet hOne hPolyMul hPolySet
      hPolyNeg hBivPseudoRem hIsZero hDivexact hBivNorm⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_biv_bks_wall_nonzero_wp Γ hIsZero hAlloc hAcbSetArb hEvalAcb hArbNz⟩,
    trivial⟩

#assert_std3 brepBivPoly_allFns_wf
#assert_std3 brepBivPolySpecs_sigs
#assert_std3 brepBivPolySegCert

end LeanQbe.T.Examples.BRep.Proofs
