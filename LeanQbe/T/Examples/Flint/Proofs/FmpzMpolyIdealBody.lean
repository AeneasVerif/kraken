/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyIdealHelpers
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolySortHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly`: Monic Ideal Reduction Phase Sub-Lemmas (`29`)

Phase WP sub-lemmas (`<= std3`, `0` `sorry`, `set_option framecalc.check true`) for
`fmpz_mpoly_divrem_ideal_monic`: fast-path zero `F`, reduction hit/miss branches, and
quotient-array writeback.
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

public section

noncomputable abbrev idealELet0 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (0#64, ())
  | .let_ (ts := [Ty.bits 32]) _ k => k (0#32, ())
  | .let_ (ts := [Ty.bool]) _ k => k (false, ())
  | _ => .hlt

noncomputable abbrev idealELoad64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (Ty.bits 64) _ k => k v
  | _ => .hlt

noncomputable abbrev idealECall64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := [Ty.bits 64]) _ k => k (v, ())
  | _ => .hlt

noncomputable abbrev idealEThen : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t
  | _ => .hlt

noncomputable abbrev idealEElse : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e
  | _ => .hlt

noncomputable abbrev idealEGrp0Body (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) bodies _ => (bodies (J, ())).get .here ()
  | _ => .hlt

noncomputable abbrev idealEGrp0Entry (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) _ k => k (J, ())
  | _ => .hlt

noncomputable abbrev idealEGrp1Body (J : Cont [i64]) (a : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64]]) bodies _ => (bodies (J, ())).get .here (a, ())
  | _ => .hlt

noncomputable abbrev idealEGrp2Body (J : Cont [i64, i64]) (a b : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64]]) bodies _ => (bodies (J, ())).get .here (a, b, ())
  | _ => .hlt

noncomputable abbrev idealEGrp2Entry (J : Cont [i64, i64]) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64]]) _ k => k (J, ())
  | _ => .hlt

noncomputable abbrev idealAfterVal (ctx qPtr rPtr fPtr gensPtr ngens nv pool arena k1 : Val i64) :
    Expr Val Cont [i64] :=
  fmpz_mpoly_divrem_ideal_monic.body Val Cont (ctx, qPtr, rPtr, fPtr, gensPtr, ngens, ())
    |> idealELet0 |> idealELoad64 nv |> idealELoad64 pool |> idealELet0 |> idealELoad64 arena
    |> idealEGrp1Body (fun _ _ => True) k1
    |> idealELet0 |> idealEElse

noncomputable abbrev idealZeroFExpr (qPtr rPtr ngens nv k : Val i64) : Expr Val Cont [i64] :=
  idealAfterVal 0#64 qPtr rPtr 0#64 0#64 ngens nv 0#64 0#64 k
    |> idealELet0 |> idealELoad64 0#64 |> idealELet0 |> idealEThen

noncomputable abbrev idealQtmpGroup
    (ctx qPtr rPtr fPtr gensPtr ngens nv pool arena k1 savedTop pPtr remPtr prodPtr qexp :
      Val i64) :
    Expr Val Cont [i64] :=
  idealAfterVal ctx qPtr rPtr fPtr gensPtr ngens nv pool arena k1
    |> idealELet0 |> idealELoad64 0#64 |> idealELet0 |> idealEElse
    |> idealELet0 |> idealELoad64 savedTop
    |> idealELet0 |> idealELoad64 0#64 |> idealECall64 pPtr
    |> idealECall64 remPtr |> idealECall64 prodPtr
    |> idealEGrp1Body (fun _ _ => True) qexp
    |> idealEGrp0Entry (fun _ _ => True)
    |> idealELet0 |> idealEElse |> idealELet0 |> idealEElse |> idealELet0 |> idealEElse
    |> idealEGrp0Body (fun _ _ => True)

noncomputable abbrev idealQtmpInitExpr (qPtr ngens nv arena k1 savedTop : Val i64)
    (Jqt : Cont [i64, i64]) : Expr Val Cont [i64] :=
  idealQtmpGroup 0#64 qPtr 0#64 0#64 0#64 ngens nv 0#64 arena k1 savedTop 0#64 0#64 0#64 0#64
    |> idealEGrp2Entry Jqt

noncomputable abbrev idealMainLoopExpr
    (ctx qPtr rPtr gensPtr ngens nv arena kQt savedTop pPtr remPtr prodPtr qexp qtmp : Val i64) :
    Expr Val Cont [i64] :=
  idealQtmpGroup ctx qPtr rPtr 0#64 gensPtr ngens nv 0#64 arena 0#64 savedTop pPtr remPtr prodPtr
    qexp
    |> idealEGrp2Body (fun _ _ => True) kQt qtmp
    |> idealECall64 1#64 |> idealELet0 |> idealEElse

noncomputable abbrev idealPostSearch
    (ctx gensPtr ngens nv arena savedTop pPtr remPtr prodPtr qexp qtmp hit : Val i64)
    (Jhm : Cont []) : Expr Val Cont [i64] :=
  idealMainLoopExpr ctx 0#64 0#64 gensPtr ngens nv arena 0#64 savedTop pPtr remPtr prodPtr qexp qtmp
    |> idealEGrp1Body (fun _ _ => True) 0#64
    |> idealELet0 |> idealELoad64 0#64 |> idealELet0 |> idealEThen
    |> idealEGrp2Body (fun _ _ => True) 0#64 hit
    |> idealEGrp0Entry Jhm

noncomputable abbrev idealHitExpr
    (ctx gensPtr nv arena savedTop pPtr prodPtr qexp qtmp hit : Val i64)
    (Jhm : Cont []) : Expr Val Cont [i64] :=
  idealPostSearch ctx gensPtr 0#64 nv arena savedTop pPtr 0#64 prodPtr qexp qtmp hit Jhm
    |> idealELet0 |> idealEThen

noncomputable abbrev idealHitExpSubExpr (gensPtr nv pPtr qexp hit : Val i64)
    (Jsub : Cont []) : Expr Val Cont [i64] :=
  idealHitExpr 0#64 gensPtr nv 0#64 0#64 pPtr 0#64 qexp 0#64 hit (fun _ _ => True)
    |> idealELoad64 0#64 |> idealELet0 |> idealELet0 |> idealELoad64 0#64
    |> idealEGrp0Entry Jsub

noncomputable abbrev idealMissExpr (nv arena savedTop pPtr remPtr : Val i64) (Jhm : Cont []) :
    Expr Val Cont [i64] :=
  idealPostSearch 0#64 0#64 0#64 nv arena savedTop pPtr remPtr 0#64 0#64 0#64 0#64 Jhm
    |> idealELet0 |> idealEElse

noncomputable abbrev idealWbRemExpr
    (qPtr rPtr ngens nv arena kMain savedTop remPtr qtmp : Val i64) : Expr Val Cont [i64] :=
  idealMainLoopExpr 0#64 qPtr rPtr 0#64 ngens nv arena 0#64 savedTop 0#64 remPtr 0#64 0#64 qtmp
    |> idealEGrp1Body (fun _ _ => True) kMain
    |> idealELet0 |> idealELoad64 0#64 |> idealELet0 |> idealEElse

noncomputable abbrev idealWbEndExpr (arena savedTop kept' : Val i64) : Expr Val Cont [i64] :=
  idealWbRemExpr 0#64 0#64 0#64 0#64 arena 0#64 savedTop 0#64 0#64
    |> idealEGrp1Body (fun _ _ => True) 0#64
    |> idealEGrp2Body (fun _ _ => True) 0#64 kept'

noncomputable abbrev idealWbQLoopExpr (qPtr ngens nv arena kMain savedTop qtmp kept : Val i64)
    (JWb : Cont [i64, i64]) : Expr Val Cont [i64] :=
  idealWbRemExpr qPtr 0#64 ngens nv arena kMain savedTop 0#64 qtmp
    |> idealEGrp1Body (fun _ _ => True) kept
    |> idealEGrp2Entry JWb

@[expose] def idealMainInv
    (ctx pool arena qPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp qtmp : BitVec 64)
    (st : PoolState) (ar : ArenaState) (F : FmpzMpoly) (Gs : List FmpzMpoly)
    (nvR alR : Nat) (qSlots : List (Nat × Nat × (BitVec 64 → Prop)))
    (dR dQexp : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (meas : Nat) (_ : Tup Val [i64]) (ml : Mem 64) : Prop :=
  ∃ (stl : PoolState) (arl : ArenaState) (P Rem : FmpzMpoly) (Qs : List FmpzMpoly)
    (qTmpL : List (FmpzMpoly × Nat × (BitVec 64 → Prop)))
    (alPL alRemL alProdL : Nat) (dPL dRemL dProdL : BitVec 64 → Prop)
    (qexpWsL : List (BitVec 32)),
    mpolyLeadMeasure P = meas ∧
    stl.Wf ∧ st.Extends stl ∧ arl.Wf ∧ ar.clearRetired.Extends arl ∧
    P.nvars = F.nvars ∧ Rem.nvars = F.nvars ∧
    ∃ _hQsLen : Qs.length = Gs.length,
    (∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q) ∧
    (qtmp = 0#64 → qTmpL = []) ∧
    (qtmp ≠ 0#64 → qTmpL.map Prod.fst = Qs) ∧
    qexpWsL.length = F.nvars ∧
    (∀ t ∈ Rem.terms, ∀ g ∈ Gs,
      match g.terms with | lt :: _ => mpolyExpDivides t.exp lt.exp = false | [] => True) ∧
    mpolyIdealSum Qs Gs (mpolyAdd Rem P) = F ∧
    (∀ (k : Nat) (hk : k < Gs.length), ∀ t ∈ (Qs[k]'(by rw [_hQsLen]; exact hk)).terms,
      ∀ r ∈ P.terms, ∀ gl, (Gs[k]'hk).terms.head? = some gl →
        mpolyExpCmp (mpolyExpAdd t.exp gl.exp) r.exp = .gt) ∧
    (∀ t ∈ Rem.terms, ∀ r ∈ P.terms, mpolyExpCmp t.exp r.exp = .gt) ∧
    ar.clearRetired.Conserves arl (fun _ => False)
      (fun k => arrCapDom qTmpL k ∨ dQexp k ∨ dProdL k ∨ dRemL k ∨ dPL k) ∧
    (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
     WithDom (FmpzMpolyAtCap stl pPtr P alPL) dPL ⋆
     WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆
     WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
     optExpArrayAt qexp F.nvars qexpWsL ⋆
     FmpzMpolyArrAtCap stl qtmp qTmpL ⋆
     FmpzMpolyArrSlots qPtr qSlots ⋆
     WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
     optFmpzMpolyRest stl rPtr fPtr F ⋆ FmpzMpolyArrayAt stl gensPtr Gs ⋆ R) ml

private theorem ib_bv64_lt56 {n : Nat} (h : n < 2 ^ 56) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
private theorem ib_bv64_add1_of_lt {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx hn)]
private theorem ib_bv64_sub1 {x : BitVec 64} (hx : 1 ≤ x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hx)]; rfl
private theorem ib_sub_dec {n i : Nat} (h : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self i)
private theorem ib_row_le {i m nv : Nat} (h : i < m) : i * nv + nv ≤ m * nv := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right nv h
private theorem ib_len_td {α} {xs : List α} {i m nv : Nat}
    (hl : xs.length = m * nv) (h : i < m) : ((xs.drop (i * nv)).take nv).length = nv :=
  List.length_take_of_le (by rw [List.length_drop, hl]; exact Nat.le_sub_of_add_le' (ib_row_le h))
private theorem ib_row_lt64 {i m nv : Nat} (hi : i < m) (hb : 4 * (m * nv) < 2 ^ 64) :
    i * nv < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right nv (Nat.le_of_lt hi))
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))) hb
private theorem ib_len_step {α β} {xs : List α} {x : α} {y : β} {ys : List β} {n : Nat}
    (h : xs.length + (y :: ys).length = n) : (xs ++ [x]).length + ys.length = n := by
  rw [List.length_cons, Nat.add_succ] at h
  rw [List.length_append, List.length_singleton, Nat.add_right_comm]; exact h
private theorem ib_slot_read {p : BitVec 64} {nv al : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom (FmpzMpolySlotCapNv p nv al) d ⋆ R) m) :
    (BitVec.ofNat 64 nv).toNat = nv ∧ (BitVec.ofNat 64 al).toNat = al ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 nv) ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 al) := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨nK, csK, esK, hlen, hb⟩, hdom⟩, hr⟩
  obtain ⟨_, _, _, hcsLt, hnvLt, _, _, _, hfl⟩ :=
    fmpzMpolyBufAt_withDom_unpack (sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hb, hdom⟩, hr⟩)
  refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt], ib_bv64_lt56 (hlen ▸ hcsLt),
    loadVal_cell64 (fperm% hfl), by rw [hlen] at hfl; exact loadVal_cell64 (fperm% hfl)⟩

set_option maxRecDepth 2048 in
theorem ideal_zero_f_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx pool arena qPtr rPtr fPtr gensPtr ngens k : Val i64}
    {st : PoolState} {ar : ArenaState} {F : FmpzMpoly} {Gs : List FmpzMpoly}
    {nvR alR : Nat} {qSlots : List (Nat × Nat × (BitVec 64 → Prop))}
    {dQ dR : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hnvF : F.nvars < 2 ^ 64)
    (hGsLen : Gs.length = ngens.toNat)
    (hGsOk : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsMonic g)
    (hcanF : mpolyIsCanonical F)
    (hGsBound : 40 * Gs.length < 2 ^ 64)
    (hqSlots0 : qPtr = 0#64 → qSlots = [])
    (hqSlots1 : qPtr ≠ 0#64 → qSlots.length = Gs.length)
    (hdQEq : ∀ k, dQ k ↔ arrSlotsDom qSlots k)
    (hFLenNat : (BitVec.ofNat 64 F.terms.length).toNat = F.terms.length)
    (hFNvNat : (BitVec.ofNat 64 F.nvars).toNat = F.nvars)
    (hfZero : BitVec.ofNat 64 F.terms.length = 0#64)
    (hm1 : (FmpzMpolyArrSlots qPtr qSlots ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
       FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ R)) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (dQ' dR' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun k => dQ k ∨ dR k) (fun k => dQ' k ∨ dR' k) →
        (rc = 1#64 → ∀ (Qs : List FmpzMpoly) (Rem : FmpzMpoly) (alR' : Nat),
          mpolyDivremIdealSpec Qs Rem F Gs →
          (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (optFmpzMpolyArrayAt st' qPtr Qs) dQ' ⋆
           FmpzMpolyIdealOutRF st' rPtr fPtr F Rem alR' dR' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (optFmpzMpolySlotsAt qPtr Gs.length) dQ' ⋆
           FmpzMpolyIdealFailRF st' rPtr fPtr F dR' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (idealZeroFExpr qPtr rPtr ngens (BitVec.ofNat 64 F.nvars) k) m := by
  dsimp only [idealZeroFExpr, idealAfterVal, idealEThen, idealEElse, idealEGrp1Body,
    idealELoad64, idealELet0, fmpz_mpoly_divrem_ideal_monic,
    fmpz_mpoly_divrem_ideal_monic_body, Blocks.get]
  have hFterms0 : F.terms = [] := List.eq_nil_of_length_eq_zero (by
    have h1 := congrArg BitVec.toNat hfZero; rw [hFLenNat] at h1; exact h1)
  have hFzero : F = mpolyZero F.nvars := by
    cases hF : F; simp only [hF] at hFterms0; subst hFterms0; rfl
  have hmRF := sep_mono
    (P' := WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆ optFmpzMpolyRest st rPtr fPtr F)
    (fun _ h => fmpzMpolyIdealRF_to_slot_rest h)
    (by fperm hm1 : (FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ _) m)
  obtain ⟨hnvRLt, hldNvR, hSameR, hDiffR⟩ := fmpzMpolySlotCapNv_zero_reset (m := m) (arena := arena)
    (p := rPtr) (nvOld := nvR) (nvNew := F.nvars) hwfAr hnvF (by fperm hmRF)
  have hnvRNat : (BitVec.ofNat 64 nvR).toNat = nvR := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
  have hGsLt64 : Gs.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 40)) hGsBound
  refine wp_join0 (fun mR =>
      ∃ (arR : ArenaState) (alR' : Nat) (dR' : BitVec 64 → Prop),
        arR.Wf ∧ ar.Extends arR ∧ ar.Conserves arR dR dR' ∧
        storeOk mR i64 (rPtr + 16#64) ∧
        (FlintArenaAt arena arR ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         BiPool.At pool st ⋆ WithDom (FmpzMpolyAtCap st rPtr (mpolyZero F.nvars) alR') dR' ⋆
         optFmpzMpolyRest st rPtr fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆
         FmpzMpolyArrSlots qPtr qSlots ⋆ R) (storeMem mR i64 (rPtr + 16#64) 0#64))
    (fun _ mR ⟨arR, alR', dR', hwfR, hExtR, hConsR, hstRL, hmR⟩ => ?_) (fun Jr hJr => ?_)
  · fsteps_straight
    refine ⟨hstRL, ?_⟩; dsimp only [Arg.val]; fsteps_straight
    fjoin_vars (inv := fun kQ mQ =>
      ∃ (arQ : ArenaState) (qDone : List (FmpzMpoly × Nat × (BitVec 64 → Prop))),
        arQ.Wf ∧ ar.Extends arQ ∧
        (qPtr = 0#64 → qDone = []) ∧
        (qPtr ≠ 0#64 → qDone.map Prod.fst = List.replicate Gs.length (mpolyZero F.nvars)) ∧
        ar.Conserves arQ (fun k => dQ k ∨ dR k) (fun k => arrCapDom qDone k ∨ dR' k) ∧
        (FlintArenaAt arena arQ ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         BiPool.At pool st ⋆ WithDom (FmpzMpolyAtCap st rPtr (mpolyZero F.nvars) alR') dR' ⋆
         optFmpzMpolyRest st rPtr fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆
         FmpzMpolyArrAtCap st qPtr qDone ⋆ R) mQ)
    · rintro ⟨arQ, qDone, hwfQ, hExtQ, hq0, hq1, hConsQ, hmQ⟩
      fsteps_straight
      have hCtxQ : (FlintPolyCtxAt ctx st arQ ⋆
          (WithDom (FmpzMpolyAtCap st rPtr (mpolyZero F.nvars) alR') dR' ⋆
           optFmpzMpolyRest st rPtr fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆
           FmpzMpolyArrAtCap st qPtr qDone ⋆ R)) mQ := by
        have h0 : ((cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
            BiPool.At pool st ⋆ FlintArenaAt arena arQ) ⋆
            (WithDom (FmpzMpolyAtCap st rPtr (mpolyZero F.nvars) alR') dR' ⋆
             optFmpzMpolyRest st rPtr fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆
             FmpzMpolyArrAtCap st qPtr qDone ⋆ R)) mQ := fperm% hmQ
        exact sep_mono (P' := FlintPolyCtxAt ctx st arQ) (fun _ h => ⟨pool, arena, h⟩) h0
      have hOutRF :=
        sep_mono (P' := FmpzMpolyIdealOutRF st rPtr fPtr F (mpolyZero F.nvars) alR' dR')
        (fun _ h => fmpzMpolyIdealOutRF_of_at_rest h)
        (fperm% hCtxQ :
          ((WithDom (FmpzMpolyAtCap st rPtr (mpolyZero F.nvars) alR') dR' ⋆
            optFmpzMpolyRest st rPtr fPtr F) ⋆ _) mQ)
      have hOutQ := optQArr_pack hq0 hq1 (fperm% hOutRF :
        (FmpzMpolyArrAtCap st qPtr qDone ⋆ _) mQ)
      have hSpec0 : mpolyDivremIdealSpec (List.replicate Gs.length (mpolyZero F.nvars))
          (mpolyZero F.nvars) F Gs := by
        refine ⟨by simp, rfl, mpolyZero_isCanonical F.nvars,
          fun q hq => by
            have h := List.eq_of_mem_replicate hq; subst h
            exact ⟨rfl, mpolyZero_isCanonical F.nvars⟩,
          (fun t ht => by cases ht), ?_⟩
        rw [mpolyCanon_of_isCanonical hcanF, hFzero]
        exact (mpolyIdealSum_zeros F.nvars Gs (mpolyZero F.nvars)
          (mpolyZero_isCanonical F.nvars) rfl
          (fun g hg => let h := hGsOk g hg; ⟨fun t ht => (h.2.1.1 t ht).2, h.1⟩)).symm
      exact (hQ 1#64 st arQ (arrCapDom qDone) dR' mQ (Or.inr rfl) hwfSt
        (PoolState.Extends.refl st) hwfQ hExtQ hConsQ).1 rfl _ _ alR' hSpec0
        (fperm% hOutQ)
    · have hJq := hJ
      fbranch hqNz hqZ
      · fwhile_vars (μ := fun k => Gs.length - k.toNat)
          (inv := fun k mlQ =>
            ∃ (arL : ArenaState) (qDone : List (FmpzMpoly × Nat × (BitVec 64 → Prop)))
              (qTodo : List (Nat × Nat × (BitVec 64 → Prop))),
              arL.Wf ∧ ar.Extends arL ∧ k.toNat ≤ Gs.length ∧
              qDone.length = k.toNat ∧ qDone.length + qTodo.length = Gs.length ∧
              qDone.map Prod.fst = List.replicate k.toNat (mpolyZero F.nvars) ∧
              ar.Conserves arL (fun x => dQ x ∨ dR x)
                (fun x => arrCapDom qDone x ∨ arrSlotsDom qTodo x ∨ dR' x) ∧
              (FlintArenaAt arena arL ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               BiPool.At pool st ⋆ WithDom (FmpzMpolyAtCap st rPtr (mpolyZero F.nvars) alR') dR' ⋆
               optFmpzMpolyRest st rPtr fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆
               FmpzMpolyArrAtCap st qPtr qDone ⋆
               FmpzMpolyArrSlots (qPtr + BitVec.ofNat 64 (40 * k.toNat)) qTodo ⋆ R) mlQ)
        · rintro ⟨arL, qDone, qTodo, hwfL, hExtL, hkLe, hdoneLen, hsumLen, hdoneMap, hConsL, hmlQ⟩
          fbranch hkLt hkGe
          · have hkLtN : k.toNat < Gs.length := hGsLen.symm ▸ hkLt
            rcases htodo : qTodo with _ | ⟨⟨nvK, alK, dK⟩, todoRest⟩
            · rw [htodo, List.length_nil, Nat.add_zero, hdoneLen] at hsumLen
              exact absurd (hsumLen ▸ hkLtN) (Nat.lt_irrefl _)
            rw [htodo] at hmlQ hConsL
            unfold FmpzMpolyArrSlots at hmlQ
            have hptrK : qPtr + BitVec.ofNat 64 (40 * k.toNat) = qPtr + k * 40#64 :=
              (bv64_ptr_add_mul40 qPtr k).symm
            rw [hptrK] at hmlQ
            obtain ⟨hnvKLt, hldNvK, hSameK, hDiffK⟩ := fmpzMpolySlotCapNv_zero_reset (m := mlQ)
              (arena := arena) (p := qPtr + k * 40#64) (nvOld := nvK) (nvNew := F.nvars)
              hwfL hnvF (fperm% hmlQ)
            have hnvKNat : (BitVec.ofNat 64 nvK).toNat = nvK := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvKLt]
            have hk1 : (k + 1#64).toNat = k.toNat + 1 := ib_bv64_add1_of_lt hkLtN hGsLt64
            have hptrNext :
              qPtr + k * 40#64 + 40#64 = qPtr + BitVec.ofNat 64 (40 * (k + 1#64).toNat) := by
              rw [bv64_mul40_succ, bv64_ptr_add_mul40]
            fsteps_straight
            refine wp_join0 (fun mlQ' =>
                ∃ (arL' : ArenaState) (alK' : Nat) (dK' : BitVec 64 → Prop),
                  arL'.Wf ∧ arL.Extends arL' ∧ arL.Conserves arL' dK dK' ∧
                  storeOk mlQ' i64 (qPtr + k * 40#64 + 16#64) ∧
                  (FlintArenaAt arena arL' ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                   BiPool.At pool st ⋆
                     WithDom (FmpzMpolyAtCap st rPtr (mpolyZero F.nvars) alR') dR' ⋆
                   optFmpzMpolyRest st rPtr fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆
                   FmpzMpolyArrAtCap st qPtr qDone ⋆
                   WithDom (FmpzMpolyAtCap st (qPtr + k * 40#64) (mpolyZero F.nvars) alK') dK' ⋆
                   FmpzMpolyArrSlots (qPtr + BitVec.ofNat 64 (40 * (k + 1#64).toNat)) todoRest ⋆ R)
                   (storeMem mlQ' i64 (qPtr + k * 40#64 + 16#64) 0#64))
              (fun _ mlQ' ⟨arL', alK', dK', hwfL', hExtLL', hConsLL', hstKL, hmlQ'⟩ => by
                fsteps_straight
                have hCons' : ar.Conserves arL' (fun x => dQ x ∨ dR x)
                    (fun x => arrCapDom (qDone ++ [(mpolyZero F.nvars, alK', dK')]) x ∨
                      arrSlotsDom todoRest x ∨ dR' x) := by
                  have h1 : ar.Conserves arL (fun x => dQ x ∨ dR x)
                      (fun x => dK x ∨ (arrCapDom qDone x ∨ arrSlotsDom todoRest x ∨ dR' x)) :=
                    arena_conserves_congr (fun _ => Iff.rfl) (fun x => by
                      rw [arrSlotsDom_cons]; dsimp only
                      exact ⟨fun h => by rcases h with h | (h | h) | h
                                         · exact Or.inr (Or.inl h)
                                         · exact Or.inl h
                                         · exact Or.inr (Or.inr (Or.inl h))
                                         · exact Or.inr (Or.inr (Or.inr h)),
                             fun h => by rcases h with h | h | h | h
                                         · exact Or.inr (Or.inl (Or.inl h))
                                         · exact Or.inl h
                                         · exact Or.inr (Or.inl (Or.inr h))
                                         · exact Or.inr (Or.inr h)⟩) hConsL
                  have h2 := arena_conserves_update_any hExtL hExtLL' hwfL' h1 hConsLL'
                  exact arena_conserves_congr (fun _ => Iff.rfl) (fun x => by
                    rw [arrCapDom_append_singleton]; dsimp only
                    exact ⟨fun h => by rcases h with h | h | h | h
                                       · exact Or.inl (Or.inr h)
                                       · exact Or.inl (Or.inl h)
                                       · exact Or.inr (Or.inl h)
                                       · exact Or.inr (Or.inr h),
                           fun h => by rcases h with (h | h) | h | h
                                       · exact Or.inr (Or.inl h)
                                       · exact Or.inl h
                                       · exact Or.inr (Or.inr (Or.inl h))
                                       · exact Or.inr (Or.inr (Or.inr h))⟩) h2
                have hApp : (FmpzMpolyArrAtCap st qPtr (qDone ++ [(mpolyZero F.nvars, alK', dK')]) ⋆
                    (FlintArenaAt arena arL' ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                     BiPool.At pool st ⋆
                       WithDom (FmpzMpolyAtCap st rPtr (mpolyZero F.nvars) alR') dR' ⋆
                     optFmpzMpolyRest st rPtr fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆
                     FmpzMpolyArrSlots (qPtr + BitVec.ofNat 64 (40 * (k + 1#64).toNat)) todoRest ⋆
                       R))
                    (storeMem mlQ' i64 (qPtr + k * 40#64 + 16#64) 0#64) :=
                  fmpzMpolyArrAtCap_append_singleton (by
                    rw [hdoneLen, hptrK]; fperm hmlQ')
                refine ⟨hstKL, ?_⟩; dsimp only [Arg.val]; fsteps_straight
                exact hBack (k + 1#64) _ (by rw [hk1]; exact ib_sub_dec hkLtN) ⟨arL',
                  qDone ++ [(mpolyZero F.nvars, alK', dK')], todoRest, hwfL',
                  ArenaState.Extends.trans hExtL hExtLL', hk1.symm ▸ hkLtN,
                  by simp [hdoneLen, hk1],
                  ib_len_step (htodo ▸ hsumLen),
                  by rw [List.map_append, hdoneMap, hk1, List.replicate_succ']; rfl, hCons',
                    fperm% hApp⟩)
              (fun Jk hJk => ?_)
            fsteps_straight; refine ⟨BitVec.ofNat 64 nvK, hldNvK, ?_⟩
            fbranch hnvNe hnvEq
            · have hneNat : nvK ≠ F.nvars := fun h => hnvNe (by rw [h])
              obtain ⟨hs1, hs2, hs3, arL', dK', hwfL', hExtLL', hConsLL', hm3⟩ := hDiffK hneNat
              have hst3 := hm3 st; rw [hptrNext] at hst3
              fsteps_straight; refine ⟨hs1, ?_⟩; fsteps_straight; refine ⟨hs2, ?_⟩
              dsimp only [Arg.val]; fsteps_straight
              exact hJk _ ⟨arL', 0, dK', hwfL', hExtLL', hConsLL', hs3, fperm% hst3⟩
            · have heqNat : nvK = F.nvars := by
                have h := congrArg BitVec.toNat hnvEq; rw [hnvKNat, hFNvNat] at h; exact h
              obtain ⟨hsL, hmL⟩ := hSameK heqNat
              have hstL := hmL st; rw [hptrNext] at hstL; fsteps_straight
              exact hJk mlQ ⟨arL, alK, dK, hwfL, ArenaState.Extends.refl arL,
                ArenaState.Conserves.refl arL dK, hsL, fperm% hstL⟩
          · have hkEq : k.toNat = Gs.length := Nat.le_antisymm hkLe (hGsLen.symm ▸ hkGe)
            have htodoNil : qTodo = [] := List.eq_nil_of_length_eq_zero
              (Nat.add_left_cancel (n := qDone.length)
                (by rw [Nat.add_zero]; exact hsumLen.trans (hdoneLen.trans hkEq).symm))
            rw [htodoNil] at hmlQ hConsL
            unfold FmpzMpolyArrSlots at hmlQ
            have hConsF : ar.Conserves arL (fun x => dQ x ∨ dR x) (fun x =>
              arrCapDom qDone x ∨ dR' x) :=
              arena_conserves_congr (fun _ => Iff.rfl) (fun x => by simp [arrSlotsDom]) hConsL
            fsteps_straight
            exact hJq k mlQ ⟨arL, qDone, hwfL, hExtL, fun h => absurd h hqNz,
              fun _ => by rw [hdoneMap, hkEq], hConsF, fperm% hmlQ⟩
        · fsteps_straight
          have hCons0 : ar.Conserves arR (fun x => dQ x ∨ dR x)
              (fun x => arrCapDom ([] : List (FmpzMpoly × Nat × (BitVec 64 → Prop))) x ∨
                arrSlotsDom qSlots x ∨ dR' x) :=
            arena_conserves_congr (fun _ => Iff.rfl) (fun x => by simp [arrCapDom, hdQEq x])
              (arena_conserves_add_orig (dAdd := dQ) hConsR)
          exact hJ 0#64 _ ⟨arR, [], qSlots, hwfR, hExtR, Nat.zero_le _, rfl,
            by simp [hqSlots1 hqNz], rfl, hCons0,
            by simp only [FmpzMpolyArrAtCap, BitVec.toNat_ofNat, Nat.zero_mod,
                Nat.mul_zero, BitVec.add_zero]; fperm hmR⟩
      · have hqNil := hqSlots0 hqZ; subst hqNil
        unfold FmpzMpolyArrSlots at hmR
        have hCons0 : ar.Conserves arR (fun x => dQ x ∨ dR x)
            (fun x => arrCapDom ([] : List (FmpzMpoly × Nat × (BitVec 64 → Prop))) x ∨ dR' x) :=
          arena_conserves_congr (fun _ => Iff.rfl) (fun x => by simp [arrCapDom, hdQEq x,
            arrSlotsDom])
            (arena_conserves_add_orig (dAdd := dQ) hConsR)
        fsteps_straight
        exact hJq k _ ⟨arR, [], hwfR, hExtR, fun _ => rfl, fun h => absurd hqZ h, hCons0,
          by simp only [FmpzMpolyArrAtCap]; fperm hmR⟩
  · fsteps_straight; refine ⟨BitVec.ofNat 64 nvR, hldNvR, ?_⟩
    fbranch hnvNe hnvEq
    · have hneNat : nvR ≠ F.nvars := fun h => hnvNe (by rw [h])
      obtain ⟨hs1, hs2, hs3, arR, dR', hwfR, hExtR, hConsR, hmR⟩ := hDiffR hneNat
      have hstR := hmR st
      fsteps_straight; refine ⟨hs1, ?_⟩; fsteps_straight; refine ⟨hs2, ?_⟩
      dsimp only [Arg.val]; fsteps_straight
      exact hJr _ ⟨arR, 0, dR', hwfR, hExtR, hConsR, hs3, fperm% hstR⟩
    · have heqNat : nvR = F.nvars := by
        have h := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hFNvNat] at h; exact h
      obtain ⟨hsL, hmL⟩ := hSameR heqNat
      have hstL := hmL st; fsteps_straight
      exact hJr m ⟨ar, alR, dR, hwfAr, ArenaState.Extends.refl ar,
        ArenaState.Conserves.refl ar dR, hsL, fperm% hstL⟩

set_option maxRecDepth 2048 in
private theorem ideal_hit_exp_sub_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hExpSub : Γ.Has "mpoly_exp_sub" mpolyExpSubSpec)
    {ctx pool arena qPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp qtmp hit : Val i64}
    {Jsub : Cont []}
    {stl : PoolState} {ar arl : ArenaState} {F P Rem : FmpzMpoly} {Gs : List FmpzMpoly}
    {p0 g0 : MpolyTerm} {pRest gRest : List MpolyTerm}
    {nvR alR alPL alRemL alProdL : Nat}
    {qSlots : List (Nat × Nat × (BitVec 64 → Prop))}
    {qTmpL : List (FmpzMpoly × Nat × (BitVec 64 → Prop))}
    {dR dPL dRemL dProdL : BitVec 64 → Prop}
    {cP eP : BitVec 64} {hsP cTailP : List (BitVec 64)} {eTailP qexpWsL : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hnvF : F.nvars < 2 ^ 64) (hFNvNat : (BitVec.ofNat 64 F.nvars).toNat = F.nvars)
    (hPNv : P.nvars = F.nvars) (hqeLenL : qexpWsL.length = F.nvars)
    (hcanP : mpolyIsCanonical P) (hu32P : mpolyExpsU32 P.terms) (hnvPLt : P.nvars < 2 ^ 64)
    (hlenP : hsP.length = P.terms.length) (halP : hsP.length + cTailP.length = alPL)
    (hltP : alPL < 2 ^ 56) (hetP : eTailP.length = cTailP.length * P.nvars)
    (hdenP : BigIntListDenotes stl hsP (P.terms.map (·.coeff)))
    (hDP : ∀ k, dPL k ↔ inRange pPtr 40 k ∨ inRange cP (8 * alPL) k ∨
      inRange eP (4 * (alPL * P.nvars)) k)
    (hPHead : P.terms = p0 :: pRest) (hp0Mem : p0 ∈ P.terms)
    (hhitLtN : hit.toNat < Gs.length)
    (hghOk : (Gs[hit.toNat]'hhitLtN).nvars = F.nvars ∧ mpolyIsMonic (Gs[hit.toNat]'hhitLtN))
    (hGHead : (Gs[hit.toNat]'hhitLtN).terms = g0 :: gRest)
    (hdiv : mpolyExpDivides p0.exp g0.exp = true)
    (hflP : (cell64 pPtr cP ⋆ cell64 (pPtr + 8#64) eP ⋆
      cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (pPtr + 24#64) (BitVec.ofNat 64 alPL) ⋆
      cell64 (pPtr + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cP (hsP ++ cTailP) ⋆ array (t := i32) eP (mpolyEncodeExps P.terms ++ eTailP) ⋆
      (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
       WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆
       WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
       optExpArrayAt qexp F.nvars qexpWsL ⋆ FmpzMpolyArrAtCap stl qtmp qTmpL ⋆
       FmpzMpolyArrSlots qPtr qSlots ⋆ WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
       optFmpzMpolyRest stl rPtr fPtr F ⋆ FmpzMpolyArrayAt stl gensPtr Gs ⋆ R)) ml)
    (hml : (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
      WithDom (FmpzMpolyAtCap stl pPtr P alPL) dPL ⋆
      WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆
      WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
      optExpArrayAt qexp F.nvars qexpWsL ⋆ FmpzMpolyArrAtCap stl qtmp qTmpL ⋆
      FmpzMpolyArrSlots qPtr qSlots ⋆ WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
      optFmpzMpolyRest stl rPtr fPtr F ⋆ FmpzMpolyArrayAt stl gensPtr Gs ⋆ R) ml)
    (hJsub : ∀ ml1,
      (∃ qexpWs1 : List (BitVec 32), qexpWs1.length = F.nvars ∧
        qexpWs1.map BitVec.toNat = mpolyExpSub p0.exp g0.exp ∧
        (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
         WithDom (FmpzMpolyAtCap stl pPtr P alPL) dPL ⋆
         WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆
         WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
         optExpArrayAt qexp F.nvars qexpWs1 ⋆ FmpzMpolyArrAtCap stl qtmp qTmpL ⋆
         FmpzMpolyArrSlots qPtr qSlots ⋆ WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
         optFmpzMpolyRest stl rPtr fPtr F ⋆ FmpzMpolyArrayAt stl gensPtr Gs ⋆ R) ml1) →
      Jsub () ml1) :
    wp Γ Q X (idealHitExpSubExpr gensPtr (BitVec.ofNat 64 F.nvars) pPtr qexp hit Jsub) ml := by
  dsimp only [idealHitExpSubExpr, idealHitExpr, idealPostSearch, idealMainLoopExpr, idealQtmpGroup,
    idealAfterVal, idealEThen, idealEElse, idealEGrp0Body, idealEGrp0Entry, idealEGrp1Body,
    idealEGrp2Body, idealECall64, idealELoad64, idealELet0, fmpz_mpoly_divrem_ideal_monic,
    fmpz_mpoly_divrem_ideal_monic_body, Blocks.get]
  fbranch hnvPos hnvZ
  · have hnvGt0 : 0 < F.nvars := by rw [← hFNvNat]; exact hnvPos
    have hnvNe0 : F.nvars ≠ 0 := Nat.ne_of_gt hnvGt0
    have hldEP : loadVal ml i64 (pPtr + 8#64) = some eP :=
      loadVal_cell64 (by fperm hflP)
    obtain ⟨_, hspP, hlenRP, hdecRP⟩ := array32_lead_row_focus (ePtr := eP)
      (eTail := eTailP) hcanP hu32P hPHead
    have hflP' := hflP
    unfold optExpArrayAt at hflP'; simp only [hnvNe0, ↓reduceIte] at hflP'
    rw [hspP] at hflP'
    obtain ⟨Rg, hAtGFull, hRepG⟩ := fmpzMpolyArrayAt_focus_k_sep hhitLtN
      (by fperm hflP' : (FmpzMpolyArrayAt stl gensPtr Gs ⋆ _) ml)
    obtain ⟨alG, dG, hCapG⟩ := fmpzMpolyAt_to_cap_withDom
      (by rw [hghOk.1]; exact hnvF)
      (by fperm hAtGFull : (FmpzMpolyAt stl (gensPtr + hit * 40#64) _ ⋆ _) ml)
    obtain ⟨cG, eG, hsG, cTailG, eTailG, _, hu32G, hnvGLt, hlenG, halG, hltG,
        hetG, _, hdenG, hDG, hflG⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCapG)
    have hldEG : loadVal ml i64 (gensPtr + hit * 40#64 + 8#64) = some eG :=
      loadVal_cell64 (by fperm hflG)
    obtain ⟨_, hspG, hlenRG, hdecRG⟩ := array32_lead_row_focus (ePtr := eG)
      (eTail := eTailG) hghOk.2.1 hu32G hGHead
    have hflBoth := hflG
    rw [hspG] at hflBoth
    refine ⟨eP, hldEP, eG, hldEG, ?_⟩
    refine wp_call_spec hExpSub ?_; dsimp only [vals, Arg.val]
    refine ⟨qexpWsL, p0.exp.map (BitVec.ofNat 32), g0.exp.map (BitVec.ofNat 32), _,
      by rw [hqeLenL, hFNvNat], by rw [hlenRP, hPNv, hFNvNat],
      by rw [hlenRG, hghOk.1, hFNvNat], by rw [hdecRP, hdecRG]; exact hdiv,
      by fperm hflBoth, ?_⟩
    dsimp only; intro ds' ml1 hdsLen hdsMap hml1
    rw [hdecRP, hdecRG] at hdsMap
    have hml1G := sep_mono
      (P' := array (t := i32) eG (mpolyEncodeExps (Gs[hit.toNat]'hhitLtN).terms ++ eTailG))
      (fun _ h => by rw [hspG]; exact h)
      (by fperm hml1 :
        ((array (t := i32) eG (g0.exp.map (BitVec.ofNat 32)) ⋆
          array (t := i32) (eG + BitVec.ofNat 64 (4 * (Gs[hit.toNat]'hhitLtN).nvars))
            ((mpolyEncodeExps (Gs[hit.toNat]'hhitLtN).terms ++ eTailG).drop
              (Gs[hit.toNat]'hhitLtN).nvars)) ⋆ _) ml1)
    have hpackG := fmpzMpolyAtCap_withDom_pack (m := ml1) (p := gensPtr + hit * 40#64)
      (cPtr := cG) (ePtr := eG) (hs := hsG) (cTail := cTailG) (eTail := eTailG)
      (D := dG) hghOk.2.1 hu32G hnvGLt hlenG halG hltG hetG hdenG hDG
      (by fperm hml1G)
    have hAtG1 := sep_mono (P' := FmpzMpolyAt stl (gensPtr + hit * 40#64) (Gs[hit.toNat]'hhitLtN))
      (fun _ hw => fmpzMpolyAtCap_to_at hw.1) hpackG
    have hRepG1 := hRepG stl ml1 (PoolState.Extends.refl stl)
      (by fperm hAtG1)
    have hRepG1P := sep_mono
      (P' := array (t := i32) eP (mpolyEncodeExps P.terms ++ eTailP))
      (fun _ h => by rw [hspP]; exact h)
      (by fperm hRepG1 :
        ((array (t := i32) eP (p0.exp.map (BitVec.ofNat 32)) ⋆
          array (t := i32) (eP + BitVec.ofNat 64 (4 * P.nvars))
            ((mpolyEncodeExps P.terms ++ eTailP).drop P.nvars)) ⋆ _) ml1)
    have hpackP := fmpzMpolyAtCap_withDom_pack (m := ml1) (p := pPtr) (cPtr := cP) (ePtr := eP)
      (hs := hsP) (cTail := cTailP) (eTail := eTailP) (D := dPL)
      hcanP hu32P hnvPLt hlenP halP hltP hetP hdenP hDP (by fperm hRepG1P)
    have hOpt1 := sep_mono (P' := optExpArrayAt qexp F.nvars ds')
      (fun _ ha => by unfold optExpArrayAt; simp only [hnvNe0, ↓reduceIte]; exact ha)
      (by fperm hpackP : (array (t := i32) qexp ds' ⋆ _) ml1)
    exact hJsub ml1 ⟨ds', by rw [hdsLen, hFNvNat], hdsMap, by fperm hOpt1⟩
  · have hnv0 : F.nvars = 0 := by
      have : (BitVec.ofNat 64 F.nvars).toNat = 0 := by
        have h : BitVec.ofNat 64 F.nvars = 0#64 :=
          BitVec.eq_of_toNat_eq (by simpa using hnvZ)
        rw [h]; rfl
      rw [hFNvNat] at this; exact this
    have hp0E : p0.exp = [] :=
      List.eq_nil_of_length_eq_zero ((hcanP.1 p0 hp0Mem).2.trans (hPNv.trans hnv0))
    have hg0E : g0.exp = [] := List.eq_nil_of_length_eq_zero
      ((hghOk.2.1.1 g0 (by rw [hGHead]; exact List.mem_cons_self ..)).2.trans
        (hghOk.1.trans hnv0))
    have hqe0' : qexpWsL = [] := List.eq_nil_of_length_eq_zero (hqeLenL.trans hnv0)
    exact hJsub ml ⟨qexpWsL, hqeLenL, by rw [hqe0', hp0E, hg0E]; rfl, hml⟩

set_option maxRecDepth 2048 in
theorem ideal_hit_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hExpSub : Γ.Has "mpoly_exp_sub" mpolyExpSubSpec)
    (hPush : Γ.Has "fmpz_mpoly_push_term" fmpzMpolyPushTermSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSubCap : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    {ctx pool arena qPtr rPtr fPtr gensPtr ngens pPtr remPtr prodPtr qexp qtmp kOut hit : Val i64}
    {Jhm : Cont []} {Jmain : Cont [i64]}
    {st stl : PoolState} {ar arl : ArenaState} {F P Rem : FmpzMpoly}
    {Gs Qs : List FmpzMpoly} {p0 : MpolyTerm} {pRest : List MpolyTerm}
    {nvR alR alPL alRemL alProdL meas : Nat}
    {qSlots : List (Nat × Nat × (BitVec 64 → Prop))}
    {qTmpL : List (FmpzMpoly × Nat × (BitVec 64 → Prop))}
    {dR dQexp dPL dRemL dProdL : BitVec 64 → Prop}
    {cP eP : BitVec 64} {hsP cTailP : List (BitVec 64)} {eTailP qexpWsL : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hnvF : F.nvars < 2 ^ 64) (hGsLen : Gs.length = ngens.toNat)
    (hGsOk : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsMonic g)
    (hcanF : mpolyIsCanonical F)
    (hFNvNat : (BitVec.ofNat 64 F.nvars).toNat = F.nvars)
    (hMeas : mpolyLeadMeasure P = meas) (hwfL : stl.Wf) (hExtL : st.Extends stl)
    (hwfArL : arl.Wf) (hExtArL : ar.clearRetired.Extends arl)
    (hPNv : P.nvars = F.nvars) (hRemNv : Rem.nvars = F.nvars) (hQsLen : Qs.length = Gs.length)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hqtL0 : qtmp = 0#64 → qTmpL = []) (hqtL1 : qtmp ≠ 0#64 → qTmpL.map Prod.fst = Qs)
    (hqeLenL : qexpWsL.length = F.nvars)
    (hIndivR : ∀ t ∈ Rem.terms, ∀ g ∈ Gs,
      match g.terms with | lt :: _ => mpolyExpDivides t.exp lt.exp = false | [] => True)
    (hInvEq : mpolyIdealSum Qs Gs (mpolyAdd Rem P) = F)
    (hOrderQ : ∀ (k : Nat) (hk : k < Gs.length), ∀ t ∈ (Qs[k]'(by rw [hQsLen]; exact hk)).terms,
      ∀ r ∈ P.terms, ∀ gl, (Gs[k]'hk).terms.head? = some gl →
        mpolyExpCmp (mpolyExpAdd t.exp gl.exp) r.exp = .gt)
    (hOrderR : ∀ t ∈ Rem.terms, ∀ r ∈ P.terms, mpolyExpCmp t.exp r.exp = .gt)
    (hConsL : ar.clearRetired.Conserves arl (fun _ => False)
      (fun k => arrCapDom qTmpL k ∨ dQexp k ∨ dProdL k ∨ dRemL k ∨ dPL k))
    (hcanP : mpolyIsCanonical P) (hcanRem : mpolyIsCanonical Rem)
    (hu32P : mpolyExpsU32 P.terms) (hnvPLt : P.nvars < 2 ^ 64)
    (hlenP : hsP.length = P.terms.length) (halP : hsP.length + cTailP.length = alPL)
    (hltP : alPL < 2 ^ 56) (hetP : eTailP.length = cTailP.length * P.nvars)
    (hdenP : BigIntListDenotes stl hsP (P.terms.map (·.coeff)))
    (hDP : ∀ k, dPL k ↔ inRange pPtr 40 k ∨ inRange cP (8 * alPL) k ∨
      inRange eP (4 * (alPL * P.nvars)) k)
    (hPHead : P.terms = p0 :: pRest) (hp0Mem : p0 ∈ P.terms)
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g ∧ mpolyIsMonic g)
    (hhitLt : hit.toNat < ngens.toNat)
    (hSrchRes : (∃ hlt : hit.toNat < Gs.length,
        ∀ g0 gr, (Gs[hit.toNat]'hlt).terms = g0 :: gr → mpolyExpDivides p0.exp g0.exp = true) ∨
      (hit = ngens ∧ ∀ j (hj : j < Gs.length), ∀ g0 gr, (Gs[j]'hj).terms = g0 :: gr →
        mpolyExpDivides p0.exp g0.exp = false))
    (hflP : (cell64 pPtr cP ⋆ cell64 (pPtr + 8#64) eP ⋆
      cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (pPtr + 24#64) (BitVec.ofNat 64 alPL) ⋆
      cell64 (pPtr + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cP (hsP ++ cTailP) ⋆ array (t := i32) eP (mpolyEncodeExps P.terms ++ eTailP) ⋆
      (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
       WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆
       WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
       optExpArrayAt qexp F.nvars qexpWsL ⋆ FmpzMpolyArrAtCap stl qtmp qTmpL ⋆
       FmpzMpolyArrSlots qPtr qSlots ⋆ WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
       optFmpzMpolyRest stl rPtr fPtr F ⋆ FmpzMpolyArrayAt stl gensPtr Gs ⋆ R)) ml)
    (hml : (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
      WithDom (FmpzMpolyAtCap stl pPtr P alPL) dPL ⋆
      WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆
      WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
      optExpArrayAt qexp F.nvars qexpWsL ⋆ FmpzMpolyArrAtCap stl qtmp qTmpL ⋆
      FmpzMpolyArrSlots qPtr qSlots ⋆ WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
      optFmpzMpolyRest stl rPtr fPtr F ⋆ FmpzMpolyArrayAt stl gensPtr Gs ⋆ R) ml)
    (hJhm : ∀ mNext, Jmain (kOut, ()) mNext → Jhm () mNext)
    (hBackM : ∀ meas' xs' ml', meas' < meas →
      idealMainInv ctx pool arena qPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp qtmp
        st ar F Gs nvR alR qSlots dR dQexp R meas' xs' ml' → Jmain xs' ml')
    (hFailLoop : ∀ (stF : PoolState) (arF' : ArenaState)
      (dPF dRemF dProdF : BitVec 64 → Prop)
      (qTmpF : List (FmpzMpoly × Nat × (BitVec 64 → Prop)))
      (qexpWsF : List (BitVec 32)) (PP PRem PProd : Mem 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      qexpWsF.length = F.nvars →
      ar.clearRetired.Conserves arF' (fun _ => False)
        (fun k => arrCapDom qTmpF k ∨ dQexp k ∨ dProdF k ∨ dRemF k ∨ dPF k) →
      (FlintArenaAt arena arF' ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom PP dPF ⋆ WithDom PRem dRemF ⋆ WithDom PProd dProdF ⋆
       optExpArrayAt qexp F.nvars qexpWsF ⋆ FmpzMpolyArrAtCap stF qtmp qTmpF ⋆
       FmpzMpolyArrSlots qPtr qSlots ⋆
       WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
       optFmpzMpolyRest stF rPtr fPtr F ⋆ FmpzMpolyArrayAt stF gensPtr Gs ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (idealHitExpr ctx gensPtr (BitVec.ofNat 64 F.nvars) arena
      (BitVec.ofNat 64 ar.top) pPtr prodPtr qexp qtmp hit Jhm) ml := by
  dsimp only [idealHitExpr, idealPostSearch, idealMainLoopExpr, idealQtmpGroup, idealAfterVal,
    idealEThen, idealEElse, idealEGrp0Body, idealEGrp0Entry, idealEGrp1Body, idealEGrp2Body,
    idealECall64, idealELoad64, idealELet0, fmpz_mpoly_divrem_ideal_monic,
    fmpz_mpoly_divrem_ideal_monic_body, Blocks.get]
  have hhitLtN : hit.toNat < Gs.length := hGsLen.symm ▸ hhitLt
  have hhitQ : hit.toNat < Qs.length := hQsLen.symm ▸ hhitLtN
  have hdivHit : ∀ g0 gr, (Gs[hit.toNat]'hhitLtN).terms = g0 :: gr →
      mpolyExpDivides p0.exp g0.exp = true := by
    rcases hSrchRes with ⟨_, h⟩ | ⟨hEq, _⟩
    · exact h
    · exact absurd (hEq ▸ hhitLt) (Nat.lt_irrefl _)
  have hghOk := hGsOk (Gs[hit.toNat]'hhitLtN) (List.getElem_mem hhitLtN)
  have hghNe : (Gs[hit.toNat]'hhitLtN).terms ≠ [] := by
    have hmon := hghOk.2.2; cases ht : (Gs[hit.toNat]'hhitLtN).terms with
    | nil => rw [ht] at hmon; exact False.elim hmon
    | cons _ _ => simp
  rcases hGHead : (Gs[hit.toNat]'hhitLtN).terms with _ | ⟨g0, gRest⟩
  · exact absurd hGHead hghNe
  have hdiv : mpolyExpDivides p0.exp g0.exp = true := hdivHit g0 gRest hGHead
  have hldCP : loadVal ml i64 pPtr = some cP := loadVal_cell64 (fperm% hflP)
  have hldC0 : loadVal ml i64 (cP + 0#64 * 8#64) =
      some (hsP[0]'(by rw [hlenP, hPHead]; simp)) := by
    have h := array64_load_idx_mp (m := ml) (a := cP) (xs := hsP ++ cTailP) (i := 0#64)
      (by rw [List.length_append, hlenP, hPHead]; exact Nat.add_pos_left (Nat.succ_pos _) _)
      (fperm% hflP)
    simp only [BitVec.toNat_ofNat, Nat.zero_mod,
      List.getElem_append_left (by rw [hlenP, hPHead]; simp : 0 < hsP.length)] at h; exact h
  have hdC0 : BigInt.Denotes stl (hsP[0]'(by rw [hlenP, hPHead]; simp)) p0.coeff := by
    have h := BigIntListDenotes.getElem hdenP 0 (by rw [hlenP, hPHead]; simp)
      (by simp [hPHead])
    simpa [hPHead, List.getElem_map] using h
  refine ⟨cP, hldCP, hsP[0]'(by rw [hlenP, hPHead]; simp), hldC0, ?_⟩
  -- if (nv > 0) mpoly_exp_sub(qexp, p->exps, gens[hit].exps, nv)
  refine wp_join0 (fun ml1 =>
      ∃ qexpWs1 : List (BitVec 32),
        qexpWs1.length = F.nvars ∧
        qexpWs1.map BitVec.toNat = mpolyExpSub p0.exp g0.exp ∧
        (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
         WithDom (FmpzMpolyAtCap stl pPtr P alPL) dPL ⋆
         WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆
         WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
         optExpArrayAt qexp F.nvars qexpWs1 ⋆
         FmpzMpolyArrAtCap stl qtmp qTmpL ⋆
         FmpzMpolyArrSlots qPtr qSlots ⋆
         WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
         optFmpzMpolyRest stl rPtr fPtr F ⋆
         FmpzMpolyArrayAt stl gensPtr Gs ⋆ R) ml1)
    (fun _ ml1 ⟨qexpWs1, hqe1Len, hqe1Map, hml1⟩ => ?_) (fun Jsub hJsub => ?_)
  · fsteps_straight
    obtain ⟨hcanQhit', hcanQs', hInvEq', hOrderQ', hOrderR', hMeasStep⟩ :=
      mpolyIdeal_step_hit hQsLen hhitLtN hPNv hRemNv hcanF hcanP hcanRem
        hcanQs hcanGs hu32P hPHead hGHead hdiv rfl hInvEq hOrderQ hOrderR
    -- if (qtmp != 0) fmpz_mpoly_push_term(arena, &qtmp[hit], c, qexp)
    refine wp_join0 (fun ml2 =>
        ∃ (ar2 : ArenaState) (qTmp2 : List (FmpzMpoly × Nat × (BitVec 64 → Prop))),
          ar2.Wf ∧ ar.clearRetired.Extends ar2 ∧
          (qtmp = 0#64 → qTmp2 = []) ∧
          (qtmp ≠ 0#64 → qTmp2.map Prod.fst =
            Qs.set hit.toNat ⟨F.nvars, (Qs[hit.toNat]'hhitQ).terms ++
              [⟨p0.coeff, mpolyExpSub p0.exp g0.exp⟩]⟩) ∧
          ar.clearRetired.Conserves ar2 (fun _ => False)
            (fun k => arrCapDom qTmp2 k ∨ dQexp k ∨ dProdL k ∨ dRemL k ∨ dPL k) ∧
          (FlintArenaAt arena ar2 ⋆ MemDom ar.retired ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
           WithDom (FmpzMpolyAtCap stl pPtr P alPL) dPL ⋆
           WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆
           WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
           optExpArrayAt qexp F.nvars qexpWs1 ⋆
           FmpzMpolyArrAtCap stl qtmp qTmp2 ⋆
           FmpzMpolyArrSlots qPtr qSlots ⋆
           WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
           optFmpzMpolyRest stl rPtr fPtr F ⋆
           FmpzMpolyArrayAt stl gensPtr Gs ⋆ R) ml2)
      (fun _ ml2 hml2Inv => ?_)
      (fun Jpt hJpt => ?_)
    · rcases hml2Inv with ⟨ar2, qTmp2, hwfAr2, hExtAr2, hqt20, hqt21, hCons2, hml2⟩
      fsteps_straight
      -- mul_term(ctx, prod, &gens[hit], c, qexp) || sub(ctx, p, p, prod)
      refine wp_join0 (fun mFail =>
          ∃ (stF : PoolState) (arF' : ArenaState)
            (dPF dProdF : BitVec 64 → Prop) (PP PProd : Mem 64 → Prop),
            stF.Wf ∧ st.Extends stF ∧ arF'.Wf ∧ ar.clearRetired.Extends arF' ∧
            ar.clearRetired.Conserves arF' (fun _ => False)
              (fun k => arrCapDom qTmp2 k ∨ dQexp k ∨ dProdF k ∨ dRemL k ∨ dPF k) ∧
            (FlintArenaAt arena arF' ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
             WithDom PP dPF ⋆
             WithDom (FmpzMpolyAtCap stF remPtr Rem alRemL) dRemL ⋆
             WithDom PProd dProdF ⋆
             optExpArrayAt qexp F.nvars qexpWs1 ⋆
             FmpzMpolyArrAtCap stF qtmp qTmp2 ⋆
             FmpzMpolyArrSlots qPtr qSlots ⋆
             WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
             optFmpzMpolyRest stF rPtr fPtr F ⋆
             FmpzMpolyArrayAt stF gensPtr Gs ⋆ R) mFail)
        (fun _ mFail ⟨stF, arF', dPF, dProdF, PP, PProd, hwfF', hExtStF',
            hwfArF', hExtArF', hConsF', hmFail⟩ => by
          fsteps_straight
          obtain ⟨hsT, hQ0⟩ := hFailLoop stF arF' dPF dRemL dProdF qTmp2 qexpWs1 PP
            (FmpzMpolyAtCap stF remPtr Rem alRemL) PProd mFail
            hwfF' hExtStF' hwfArF' hExtArF' hqe1Len hConsF' hmFail
          refine ⟨hsT, ?_⟩; dsimp only [Arg.val]; fsteps_straight; exact hQ0)
        (fun Jms hJms => ?_)
      obtain ⟨Rg, hAtG, hRepG⟩ := fmpzMpolyArrayAt_focus_k_sep hhitLtN
        (fperm% hml2 : (FmpzMpolyArrayAt stl gensPtr Gs ⋆ _) ml2)
      obtain ⟨alG, dG, hCapG⟩ := fmpzMpolyAt_to_cap_withDom
        (by rw [hghOk.1]; exact hnvF)
        (fperm% hAtG : (FmpzMpolyAt stl (gensPtr + hit * 40#64) _ ⋆ _) ml2)
      have hCtx2 := mpolyCtxPtrs_pack (m := ml2) (fperm% hCapG)
      have hProdSl := sep_mono (P' := WithDom (FmpzMpolySlotCap prodPtr alProdL) dProdL)
        (fun _ hw => ⟨fmpzMpolySlotCapNv_to_slotCap hw.1, hw.2⟩)
        (fperm% hCtx2 : (WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
              _) ml2)
      fsteps_straight; refine wp_call_spec hMulTerm ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨pool, arena, stl, ar2, Gs[hit.toNat]'hhitLtN, p0.coeff, alProdL, alG,
        qexpWs1, dProdL, dG, _, hwfL, hwfAr2, hdC0, by rw [hghOk.1]; exact hqe1Len,
        by rw [hghOk.1]; fperm hProdSl, ?_⟩
      dsimp only; intro rcMT stM arM alProdM dProdM mM _ hwfM hExtLM
        hwfArM hExtAr2M hCons2M
      have hExt0M := PoolState.Extends.trans hExtL hExtLM
      have hExtAr0M := ArenaState.Extends.trans hExtAr2 hExtAr2M
      have hConsM : ar.clearRetired.Conserves arM (fun _ => False)
          (fun k => arrCapDom qTmp2 k ∨ dQexp k ∨ dProdM k ∨ dRemL k ∨ dPL k) :=
        arena_conserves_iff (fun _ => (or_reord5_3 _ _ _ _ _).symm)
          (arena_conserves_update_left hExtAr2 hExtAr2M hwfArM
            (arena_conserves_iff (fun _ => or_reord5_3 _ _ _ _ _) hCons2) hCons2M)
      refine ⟨fun h1 hmM => ?_, fun h0 hmM => ?_⟩
      · subst h1; fguard; fsteps_straight
        have hUnpM := mpolyCtxPtrs_unpack
          (fperm% hmM : (MpolyCtxPtrs ctx pool arena stM arM ⋆ _) mM)
        have hAtGM :=
          sep_mono (P' := FmpzMpolyAt stM (gensPtr + hit * 40#64) (Gs[hit.toNat]'hhitLtN))
          (fun _ hw => fmpzMpolyAtCap_to_at hw.1)
          (fperm% hUnpM :
            (WithDom (FmpzMpolyAtCap stM (gensPtr + hit * 40#64) (Gs[hit.toNat]'hhitLtN) alG) dG ⋆
              _) mM)
        have hRepGM := hRepG stM mM hExtLM (fperm% hAtGM)
        have hPM := sep_mono (P' := WithDom (FmpzMpolyAtCap stM pPtr P alPL) dPL)
          (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtLM hw.1, hw.2⟩)
          (fperm% hRepGM : (WithDom (FmpzMpolyAtCap stl pPtr P alPL) dPL ⋆ _) mM)
        have hRemM := sep_mono (P' := WithDom (FmpzMpolyAtCap stM remPtr Rem alRemL) dRemL)
          (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtLM hw.1, hw.2⟩)
          (fperm% hPM : (WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆ _) mM)
        have hQtmpM := sep_mono (P' := FmpzMpolyArrAtCap stM qtmp qTmp2)
          (fun _ h => fmpzMpolyArrAtCap_mono hExtLM h)
          (fperm% hRemM : (FmpzMpolyArrAtCap stl qtmp qTmp2 ⋆ _) mM)
        have hRestM := sep_mono (P' := optFmpzMpolyRest stM rPtr fPtr F)
          (fun _ h => optFmpzMpolyRest_mono hExtLM h)
          (fperm% hQtmpM : (optFmpzMpolyRest stl rPtr fPtr F ⋆ _) mM)
        let Prod := mpolyMulTermSpec (Gs[hit.toNat]'hhitLtN) p0.coeff (qexpWs1.map BitVec.toNat)
        have hu32Prod : mpolyExpsU32 Prod.terms := by
          obtain ⟨_, _, _, _, _, _, hu32, _, _, _, _, _, _, _, _, _⟩ :=
            fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
              (fperm% hRestM : (WithDom
                    (FmpzMpolyAtCap stM prodPtr Prod alProdM) dProdM ⋆ _) mM))
          exact hu32
        have hNePP : pPtr ≠ prodPtr :=
          fmpzMpolyAtCap_withDom_disj_ne (m := mM) (fperm% hRestM)
        have hCtxM := mpolyCtxPtrs_pack (m := mM) (fperm% hRestM)
        have hSubPre := fmpzMpolyBinCapPre_self_left hNePP (fperm% hCtxM :
          (WithDom (FmpzMpolyAtCap stM pPtr P alPL) dPL ⋆
           WithDom (FmpzMpolyAtCap stM prodPtr Prod alProdM) dProdM ⋆ _) mM)
        refine wp_call_spec hSubCap ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, arena, stM, arM, P, Prod, alPL, alPL, alProdM, dPL, dPL, dProdM, _,
          hwfM, hwfArM, by dsimp [Prod, mpolyMulTermSpec, mpolyCanon]; rw [hPNv, hghOk.1],
          fperm% hSubPre, ?_⟩
        dsimp only; intro rcS stS arS alPS dPS mS _ hwfS hExtMS hwfArS hExtArMS hConsMS
        have hExt0S := PoolState.Extends.trans hExt0M hExtMS
        have hExtAr0S := ArenaState.Extends.trans hExtAr0M hExtArMS
        have hConsS : ar.clearRetired.Conserves arS (fun _ => False)
            (fun k => arrCapDom qTmp2 k ∨ dQexp k ∨ dProdM k ∨ dRemL k ∨ dPS k) :=
          arena_conserves_iff (fun _ => (or_reord5_5 _ _ _ _ _).symm)
            (arena_conserves_update_left hExtAr0M hExtArMS hwfArS
              (arena_conserves_iff (fun _ => or_reord5_5 _ _ _ _ _) hConsM) hConsMS)
        refine ⟨fun h1 hmS => ?_, fun h0 hmS => ?_⟩
        · subst h1; fguard; fsteps_straight
          have hUnpS := mpolyCtxPtrs_unpack
            (fperm% hmS : (MpolyCtxPtrs ctx pool arena stS arS ⋆ _) mS)
          unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hUnpS
          simp only [hNePP, ↓reduceIte] at hUnpS
          have hProdSlS :=
            sep_mono (P' := WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdM) dProdM)
            (fun _ hw => ⟨by
              have h := fmpzMpolyAtCap_to_slotCapNv hw.1
              have hnv : Prod.nvars = F.nvars := by
                dsimp [Prod, mpolyMulTermSpec, mpolyCanon]; exact hghOk.1
              rwa [hnv] at h, hw.2⟩)
            (fperm% hUnpS : (WithDom (FmpzMpolyAtCap stS prodPtr Prod alProdM) dProdM ⋆
                  _) mS)
          have hRemS := sep_mono (P' := WithDom (FmpzMpolyAtCap stS remPtr Rem alRemL) dRemL)
            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtMS hw.1, hw.2⟩)
            (fperm% hProdSlS : (WithDom (FmpzMpolyAtCap stM remPtr Rem alRemL) dRemL ⋆
                  _) mS)
          have hQtmpS :=
            sep_mono (P' :=
                  FmpzMpolyArrAtCap stS qtmp qTmp2) (fun _ h => fmpzMpolyArrAtCap_mono hExtMS h)
            (fperm% hRemS : (FmpzMpolyArrAtCap stM qtmp qTmp2 ⋆ _) mS)
          have hRestS :=
            sep_mono (P' :=
                  optFmpzMpolyRest stS rPtr fPtr F) (fun _ h => optFmpzMpolyRest_mono hExtMS h)
            (fperm% hQtmpS : (optFmpzMpolyRest stM rPtr fPtr F ⋆ _) mS)
          have hGsS :=
            sep_mono (P' :=
                  FmpzMpolyArrayAt stS gensPtr Gs) (fun _ h => fmpzMpolyArrayAt_mono hExtMS h)
            (fperm% hRestS : (FmpzMpolyArrayAt stM gensPtr Gs ⋆ _) mS)
          have hProdEq : Prod = mpolyMulTermSpec (Gs[hit.toNat]'hhitLtN) p0.coeff
              (mpolyExpSub p0.exp g0.exp) := by dsimp [Prod]; rw [hqe1Map]
          have hMeasDec : mpolyLeadMeasure (mpolySub P Prod) < meas := by
            rw [← hMeas, hProdEq]; exact hMeasStep (hProdEq ▸ hu32Prod)
          exact hJhm mS (hBackM (mpolyLeadMeasure (mpolySub P Prod)) (kOut, ()) mS hMeasDec
            ⟨stS, arS, mpolySub P Prod, Rem,
             Qs.set hit.toNat ⟨F.nvars, (Qs[hit.toNat]'hhitQ).terms ++
               [⟨p0.coeff, mpolyExpSub p0.exp g0.exp⟩]⟩,
             qTmp2, alPS, alRemL, alProdM, dPS, dRemL, dProdM, qexpWs1,
             rfl, hwfS, hExt0S, hwfArS, hExtAr0S,
             by dsimp [mpolySub, mpolyCanon]; exact hPNv, hRemNv,
             by simp [hQsLen], hcanQs', hqt20, hqt21, hqe1Len, hIndivR,
             by rw [hProdEq]; exact hInvEq', by rw [hProdEq]; exact hOrderQ',
             by rw [hProdEq]; exact hOrderR',
             hConsS, by rw [hghOk.1] at hGsS; fperm hGsS⟩)
        · subst h0; fguard; fsteps_straight
          have hUnpS := mpolyCtxPtrs_unpack
            (fperm% hmS : (MpolyCtxPtrs ctx pool arena stS arS ⋆ _) mS)
          unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hUnpS
          simp only [hNePP, ↓reduceIte] at hUnpS
          have hRemS := sep_mono (P' := WithDom (FmpzMpolyAtCap stS remPtr Rem alRemL) dRemL)
            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtMS hw.1, hw.2⟩)
            (fperm% hUnpS : (WithDom (FmpzMpolyAtCap stM remPtr Rem alRemL) dRemL ⋆
                  _) mS)
          have hQtmpS :=
            sep_mono (P' :=
                  FmpzMpolyArrAtCap stS qtmp qTmp2) (fun _ h => fmpzMpolyArrAtCap_mono hExtMS h)
            (fperm% hRemS : (FmpzMpolyArrAtCap stM qtmp qTmp2 ⋆ _) mS)
          have hRestS :=
            sep_mono (P' :=
                  optFmpzMpolyRest stS rPtr fPtr F) (fun _ h => optFmpzMpolyRest_mono hExtMS h)
            (fperm% hQtmpS : (optFmpzMpolyRest stM rPtr fPtr F ⋆ _) mS)
          have hGsS :=
            sep_mono (P' :=
                  FmpzMpolyArrayAt stS gensPtr Gs) (fun _ h => fmpzMpolyArrayAt_mono hExtMS h)
            (fperm% hRestS : (FmpzMpolyArrayAt stM gensPtr Gs ⋆ _) mS)
          exact hJms mS ⟨stS, arS, dPS, dProdM, FmpzMpolySlotCap pPtr alPS,
            FmpzMpolyAtCap stS prodPtr Prod alProdM, hwfS, hExt0S, hwfArS,
            hExtAr0S, hConsS, by rw [hghOk.1] at hGsS; fperm hGsS⟩
      · subst h0; fguard; fsteps_straight
        have hUnpM := mpolyCtxPtrs_unpack
          (fperm% hmM : (MpolyCtxPtrs ctx pool arena stM arM ⋆ _) mM)
        have hAtGM :=
          sep_mono (P' := FmpzMpolyAt stM (gensPtr + hit * 40#64) (Gs[hit.toNat]'hhitLtN))
          (fun _ hw => fmpzMpolyAtCap_to_at hw.1)
          (fperm% hUnpM :
            (WithDom (FmpzMpolyAtCap stM (gensPtr + hit * 40#64) (Gs[hit.toNat]'hhitLtN) alG) dG ⋆
              _) mM)
        have hRepGM := hRepG stM mM hExtLM (fperm% hAtGM)
        have hRemM := sep_mono (P' := WithDom (FmpzMpolyAtCap stM remPtr Rem alRemL) dRemL)
          (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtLM hw.1, hw.2⟩)
          (fperm% hRepGM : (WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆
                _) mM)
        have hQtmpM :=
          sep_mono (P' :=
                FmpzMpolyArrAtCap stM qtmp qTmp2) (fun _ h => fmpzMpolyArrAtCap_mono hExtLM h)
          (fperm% hRemM : (FmpzMpolyArrAtCap stl qtmp qTmp2 ⋆ _) mM)
        have hRestM :=
          sep_mono (P' :=
                optFmpzMpolyRest stM rPtr fPtr F) (fun _ h => optFmpzMpolyRest_mono hExtLM h)
          (fperm% hQtmpM : (optFmpzMpolyRest stl rPtr fPtr F ⋆ _) mM)
        exact hJms mM ⟨stM, arM, dPL, dProdM, FmpzMpolyAtCap stl pPtr P alPL,
          FmpzMpolySlotCap prodPtr alProdM, hwfM, hExt0M, hwfArM,
          hExtAr0M, hConsM, by rw [hghOk.1] at hRestM; fperm hRestM⟩
    · -- Evaluate `if (qtmp != 0) push_term(arena, &qtmp[hit], c, qexp)`
      fbranch hqtNz hqtZ
      · have hqTmpLen : qTmpL.length = Gs.length := by
          have h := congrArg List.length (hqtL1 hqtNz); simp [hQsLen] at h; exact h
        have hhitQT : hit.toNat < qTmpL.length := hqTmpLen.symm ▸ hhitLtN
        obtain ⟨Rqt, hFocQT, hRepQT⟩ := fmpzMpolyArrAtCap_focus_k_sep hhitQT
          (fperm% hml1 : (FmpzMpolyArrAtCap stl qtmp qTmpL ⋆ _) ml1)
        have hqHitEq : (qTmpL[hit.toNat]'hhitQT).1 = Qs[hit.toNat]'hhitQ := by
          have h := hqtL1 hqtNz
          have h1 := congrArg (fun l => l[hit.toNat]?) h
          simp [hhitQT, hhitQ] at h1; exact h1
        have hqHitNv : (qTmpL[hit.toNat]'hhitQT).1.nvars = F.nvars := by
          rw [hqHitEq]; exact (hcanQs _ (List.getElem_mem _)).1
        have hRawQT := withDom_mono_pred (fun _ ha => ha.2)
          (fperm% hFocQT :
            (WithDom (FmpzMpolyAtCap stl (qtmp + hit * 40#64)
              (qTmpL[hit.toNat]'hhitQT).1 (qTmpL[hit.toNat]'hhitQT).2.1)
              (qTmpL[hit.toNat]'hhitQT).2.2 ⋆ _) ml1)
        fsteps_straight; refine wp_call_spec hPush ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨stl, arl, (qTmpL[hit.toNat]'hhitQT).1, p0.coeff,
          (qTmpL[hit.toNat]'hhitQT).2.1, qexpWs1, (qTmpL[hit.toNat]'hhitQT).2.2, _,
          hwfL, hwfArL, hdC0, by rw [hqHitNv]; exact hqe1Len,
          by rw [hqHitNv]; fperm hRawQT, ?_⟩
        dsimp only; intro rcP ar2 alQ2 dQ2 m2 _ hwfAr2 hExtL2 hConsL2
        have hExt02 := ArenaState.Extends.trans hExtArL hExtL2
        have hCons2 : ar.clearRetired.Conserves ar2 (fun _ => False)
            (fun k => (dQ2 k ∨ arrCapDom (qTmpL.take hit.toNat) k ∨
                arrCapDom (qTmpL.drop (hit.toNat + 1)) k) ∨
              dQexp k ∨ dProdL k ∨ dRemL k ∨ dPL k) := by
          have h1 : ar.clearRetired.Conserves arl (fun _ => False)
              (fun x => (qTmpL[hit.toNat]'hhitQT).2.2 x ∨
                (arrCapDom (qTmpL.take hit.toNat) x ∨ arrCapDom (qTmpL.drop (hit.toNat + 1)) x ∨
                 dQexp x ∨ dProdL x ∨ dRemL x ∨ dPL x)) :=
            arena_conserves_iff (fun x => by
              rw [arrCapDom_split hhitQT x]; simp only [or_assoc, or_left_comm]) hConsL
          have h2 := arena_conserves_update_left hExtArL hExtL2 hwfAr2 h1 hConsL2
          exact arena_conserves_iff (fun x => by simp only [or_assoc]) h2
        refine ⟨fun h1 hm2 => ?_, fun h0 hdEq hm2 => ?_⟩
        · subst h1; fguard; fsteps_straight
          let Qhit' : FmpzMpoly := ⟨F.nvars,
            (Qs[hit.toNat]'hhitQ).terms ++ [⟨p0.coeff, mpolyExpSub p0.exp g0.exp⟩]⟩
          have hRawEq : (⟨(qTmpL[hit.toNat]'hhitQT).1.nvars,
              (qTmpL[hit.toNat]'hhitQT).1.terms ++ [⟨p0.coeff, qexpWs1.map BitVec.toNat⟩]⟩ :
              FmpzMpoly) = Qhit' := by
            dsimp only [Qhit']; rw [hqHitNv, hqHitEq, hqe1Map]
          rw [hRawEq] at hm2
          have hAtQ2 := withDom_mono_pred (P' := FmpzMpolyAtCap stl (qtmp + hit * 40#64) Qhit' alQ2)
            (fun _ hr => ⟨hcanQhit', hr⟩)
            (fperm% hm2 : (WithDom (FmpzMpolyRawAtCap stl (qtmp +
              hit * 40#64) Qhit' alQ2) dQ2 ⋆ _) m2)
          have hRep2 := hRepQT Qhit' alQ2 dQ2 m2 (fperm% hAtQ2)
          let qTmp2 := qTmpL.set hit.toNat (Qhit', alQ2, dQ2)
          have hCons2' : ar.clearRetired.Conserves ar2 (fun _ => False)
              (fun k => arrCapDom qTmp2 k ∨ dQexp k ∨ dProdL k ∨ dRemL k ∨ dPL k) :=
            arena_conserves_iff (fun k => by
              rw [arrCapDom_set_iff hhitQT (Qhit', alQ2, dQ2) k]) hCons2
          exact hJpt m2 ⟨ar2, qTmp2, hwfAr2, hExt02, fun h => absurd h hqtNz,
            fun _ => by dsimp only [qTmp2]; rw [List.map_set, hqtL1 hqtNz],
            hCons2', by rw [hqHitNv] at hRep2; fperm hRep2⟩
        · subst h0; subst hdEq; fguard; fsteps_straight
          have hAtQ := withDom_mono_pred
            (P' := FmpzMpolyAtCap stl (qtmp +
                  hit * 40#64) (qTmpL[hit.toNat]'hhitQT).1 (qTmpL[hit.toNat]'hhitQT).2.1)
            (fun _ hr => ⟨by rw [hqHitEq]; exact (hcanQs _ (List.getElem_mem _)).2, hr⟩)
            (fperm% hm2 :
              (WithDom (FmpzMpolyRawAtCap stl (qtmp + hit * 40#64) (qTmpL[hit.toNat]'hhitQT).1
                (qTmpL[hit.toNat]'hhitQT).2.1) (qTmpL[hit.toNat]'hhitQT).2.2 ⋆ _) m2)
          have hRep2 := hRepQT (qTmpL[hit.toNat]'hhitQT).1
            (qTmpL[hit.toNat]'hhitQT).2.1 (qTmpL[hit.toNat]'hhitQT).2.2 m2 (by fperm hAtQ)
          rw [List.set_getElem_self] at hRep2
          have hCons2' : ar.clearRetired.Conserves ar2 (fun _ => False)
              (fun k => arrCapDom qTmpL k ∨ dQexp k ∨ dProdL k ∨ dRemL k ∨ dPL k) :=
            arena_conserves_iff (fun k => by rw [arrCapDom_split hhitQT k]) hCons2
          obtain ⟨hsT, hQ0⟩ := hFailLoop stl ar2 dPL dRemL dProdL qTmpL qexpWs1
            (FmpzMpolyAtCap stl pPtr P alPL) (FmpzMpolyAtCap stl remPtr Rem alRemL)
            (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) m2
            hwfL hExtL hwfAr2 hExt02 hqe1Len hCons2'
            (by rw [hqHitNv] at hRep2; fperm hRep2)
          refine ⟨hsT, ?_⟩; dsimp only [Arg.val]; fsteps_straight; exact hQ0
      · fsteps_straight
        exact hJpt ml1 ⟨arl, qTmpL, hwfArL, hExtArL, hqtL0,
          fun h => absurd hqtZ h, hConsL, hml1⟩
  · exact ideal_hit_exp_sub_wp hExpSub hnvF hFNvNat hPNv hqeLenL hcanP hu32P hnvPLt hlenP
      halP hltP hetP hdenP hDP hPHead hp0Mem hhitLtN hghOk hGHead hdiv hflP hml hJsub

set_option maxRecDepth 2048 in
theorem ideal_miss_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPush : Γ.Has "fmpz_mpoly_push_term" fmpzMpolyPushTermSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec)
    {ctx pool arena qPtr rPtr fPtr gensPtr ngens pPtr remPtr prodPtr qexp qtmp kOut hit : Val i64}
    {Jhm : Cont []} {Jmain : Cont [i64]}
    {st stl : PoolState} {ar arl : ArenaState} {F P Rem : FmpzMpoly}
    {Gs Qs : List FmpzMpoly} {p0 : MpolyTerm} {pRest : List MpolyTerm}
    {nvR alR alPL alRemL alProdL meas : Nat}
    {qSlots : List (Nat × Nat × (BitVec 64 → Prop))}
    {qTmpL : List (FmpzMpoly × Nat × (BitVec 64 → Prop))}
    {dR dQexp dPL dRemL dProdL : BitVec 64 → Prop}
    {cP eP : BitVec 64} {hsP cTailP : List (BitVec 64)} {eTailP qexpWsL : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hGsLen : Gs.length = ngens.toNat)
    (hcanF : mpolyIsCanonical F)
    (hFNvNat : (BitVec.ofNat 64 F.nvars).toNat = F.nvars)
    (hMeas : mpolyLeadMeasure P = meas) (hwfL : stl.Wf) (hExtL : st.Extends stl)
    (hwfArL : arl.Wf) (hExtArL : ar.clearRetired.Extends arl)
    (hPNv : P.nvars = F.nvars) (hRemNv : Rem.nvars = F.nvars) (hQsLen : Qs.length = Gs.length)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hqtL0 : qtmp = 0#64 → qTmpL = []) (hqtL1 : qtmp ≠ 0#64 → qTmpL.map Prod.fst = Qs)
    (hqeLenL : qexpWsL.length = F.nvars)
    (hIndivR : ∀ t ∈ Rem.terms, ∀ g ∈ Gs,
      match g.terms with | lt :: _ => mpolyExpDivides t.exp lt.exp = false | [] => True)
    (hInvEq : mpolyIdealSum Qs Gs (mpolyAdd Rem P) = F)
    (hOrderQ : ∀ (k : Nat) (hk : k < Gs.length), ∀ t ∈ (Qs[k]'(by rw [hQsLen]; exact hk)).terms,
      ∀ r ∈ P.terms, ∀ gl, (Gs[k]'hk).terms.head? = some gl →
        mpolyExpCmp (mpolyExpAdd t.exp gl.exp) r.exp = .gt)
    (hOrderR : ∀ t ∈ Rem.terms, ∀ r ∈ P.terms, mpolyExpCmp t.exp r.exp = .gt)
    (hcanP : mpolyIsCanonical P) (hcanRem : mpolyIsCanonical Rem)
    (hlenEP : ∀ t ∈ P.terms, t.exp.length = P.nvars) (hu32P : mpolyExpsU32 P.terms)
    (hnvPLt : P.nvars < 2 ^ 64) (hlenP : hsP.length = P.terms.length)
    (halP : hsP.length + cTailP.length = alPL) (hltP : alPL < 2 ^ 56)
    (hetP : eTailP.length = cTailP.length * P.nvars) (hbytesP : 4 * (alPL * P.nvars) < 2 ^ 64)
    (hdenP : BigIntListDenotes stl hsP (P.terms.map (·.coeff)))
    (hDP : ∀ k, dPL k ↔ inRange pPtr 40 k ∨ inRange cP (8 * alPL) k ∨
      inRange eP (4 * (alPL * P.nvars)) k)
    (hPLenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length)
    (hPHead : P.terms = p0 :: pRest)
    (hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g ∧ mpolyIsMonic g)
    (hhitGe : ngens.toNat ≤ hit.toNat)
    (hSrchRes : (∃ hlt : hit.toNat < Gs.length,
        ∀ g0 gr, (Gs[hit.toNat]'hlt).terms = g0 :: gr → mpolyExpDivides p0.exp g0.exp = true) ∨
      (hit = ngens ∧ ∀ j (hj : j < Gs.length), ∀ g0 gr, (Gs[j]'hj).terms = g0 :: gr →
        mpolyExpDivides p0.exp g0.exp = false))
    (hConsL : ar.clearRetired.Conserves arl (fun _ => False)
      (fun k => arrCapDom qTmpL k ∨ dQexp k ∨ dProdL k ∨ dRemL k ∨ dPL k))
    (hflP : (cell64 pPtr cP ⋆ cell64 (pPtr + 8#64) eP ⋆
      cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (pPtr + 24#64) (BitVec.ofNat 64 alPL) ⋆
      cell64 (pPtr + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cP (hsP ++ cTailP) ⋆ array (t := i32) eP (mpolyEncodeExps P.terms ++ eTailP) ⋆
      (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
       WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆
       WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
       optExpArrayAt qexp F.nvars qexpWsL ⋆ FmpzMpolyArrAtCap stl qtmp qTmpL ⋆
       FmpzMpolyArrSlots qPtr qSlots ⋆ WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
       optFmpzMpolyRest stl rPtr fPtr F ⋆ FmpzMpolyArrayAt stl gensPtr Gs ⋆ R)) ml)
    (hJhm : ∀ mNext, Jmain (kOut, ()) mNext → Jhm () mNext)
    (hBackM : ∀ meas' xs' ml', meas' < meas →
      idealMainInv ctx pool arena qPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp qtmp
        st ar F Gs nvR alR qSlots dR dQexp R meas' xs' ml' → Jmain xs' ml')
    (hFailLoop : ∀ (stF : PoolState) (arF' : ArenaState)
      (dPF dRemF dProdF : BitVec 64 → Prop)
      (qTmpF : List (FmpzMpoly × Nat × (BitVec 64 → Prop)))
      (qexpWsF : List (BitVec 32)) (PP PRem PProd : Mem 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      qexpWsF.length = F.nvars →
      ar.clearRetired.Conserves arF' (fun _ => False)
        (fun k => arrCapDom qTmpF k ∨ dQexp k ∨ dProdF k ∨ dRemF k ∨ dPF k) →
      (FlintArenaAt arena arF' ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom PP dPF ⋆ WithDom PRem dRemF ⋆ WithDom PProd dProdF ⋆
       optExpArrayAt qexp F.nvars qexpWsF ⋆ FmpzMpolyArrAtCap stF qtmp qTmpF ⋆
       FmpzMpolyArrSlots qPtr qSlots ⋆
       WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
       optFmpzMpolyRest stF rPtr fPtr F ⋆ FmpzMpolyArrayAt stF gensPtr Gs ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (idealMissExpr (BitVec.ofNat 64 F.nvars) arena (BitVec.ofNat 64 ar.top)
      pPtr remPtr Jhm) ml := by
  have hExpCopyDisj : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec := hExpCopy.of_le Spec.le_or_left
  dsimp only [idealMissExpr, idealPostSearch, idealMainLoopExpr, idealQtmpGroup, idealAfterVal,
    idealEThen, idealEElse, idealEGrp0Body, idealEGrp0Entry, idealEGrp1Body, idealEGrp2Body,
    idealECall64, idealELoad64, idealELet0, fmpz_mpoly_divrem_ideal_monic,
    fmpz_mpoly_divrem_ideal_monic_body, Blocks.get]
  have hIndivP0 : ∀ g ∈ Gs, match g.terms with
      | lt :: _ => mpolyExpDivides p0.exp lt.exp = false | [] => True := by
    rcases hSrchRes with ⟨hlt, _⟩ | ⟨_, hall⟩
    · exact absurd (Nat.lt_of_lt_of_le (hGsLen ▸ hlt) hhitGe) (Nat.lt_irrefl _)
    · intro g hg; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
      cases hgt : (Gs[j]'hj).terms with
      | nil => trivial
      | cons lt rest => exact hall j hj lt rest hgt
  obtain ⟨hcanRem', hcanP', hIndivR', hInvEq', hOrderQ', hOrderR', hMeasDec⟩ :=
    mpolyIdeal_step_miss hQsLen hPNv hRemNv hcanF hcanP hcanRem hcanQs hcanGs
      hu32P hPHead hIndivP0 hIndivR hInvEq hOrderQ hOrderR
  have hldCP : loadVal ml i64 pPtr = some cP := loadVal_cell64 (fperm% hflP)
  have hldC0 : loadVal ml i64 (cP + 0#64 * 8#64) =
      some (hsP[0]'(by rw [hlenP, hPHead]; simp)) := by
    have h := array64_load_idx_mp (m := ml) (a := cP) (xs := hsP ++ cTailP) (i := 0#64)
      (by rw [List.length_append, hlenP, hPHead]; exact Nat.add_pos_left (Nat.succ_pos _) _)
      (fperm% hflP)
    simp only [BitVec.toNat_ofNat, Nat.zero_mod,
      List.getElem_append_left (by rw [hlenP, hPHead]; simp : 0 < hsP.length)] at h; exact h
  have hdC0 : BigInt.Denotes stl (hsP[0]'(by rw [hlenP, hPHead]; simp)) p0.coeff := by
    have h := BigIntListDenotes.getElem hdenP 0 (by rw [hlenP, hPHead]; simp)
      (by simp [hPHead])
    simpa [hPHead, List.getElem_map] using h
  have hldEP : loadVal ml i64 (pPtr + 8#64) = some eP :=
    loadVal_cell64 (by fperm hflP)
  obtain ⟨_, hspP, hlenRP, hdecRP⟩ := array32_lead_row_focus (ePtr := eP)
    (eTail := eTailP) hcanP hu32P hPHead
  have hRawRem := withDom_mono_pred (fun _ ha => ha.2)
    (by fperm hflP : (WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆ _) ml)
  have hoptEPDef : optExpArrayAt eP Rem.nvars (p0.exp.map (BitVec.ofNat 32)) =
      if F.nvars = 0 then emp else array (t := i32) eP (p0.exp.map (BitVec.ofNat 32)) := by
    unfold optExpArrayAt; rw [hRemNv]
  have hFocEP : (optExpArrayAt eP Rem.nvars (p0.exp.map (BitVec.ofNat 32)) ⋆
      (if F.nvars = 0 then array (t := i32) eP (mpolyEncodeExps P.terms ++ eTailP)
       else array (t := i32) (eP + BitVec.ofNat 64 (4 * P.nvars))
         ((mpolyEncodeExps P.terms ++ eTailP).drop P.nvars)) ⋆
      WithDom (FmpzMpolyRawAtCap stl remPtr Rem alRemL) dRemL ⋆
      FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
      cell64 pPtr cP ⋆ cell64 (pPtr + 8#64) eP ⋆
      cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (pPtr + 24#64) (BitVec.ofNat 64 alPL) ⋆
      cell64 (pPtr + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cP (hsP ++ cTailP) ⋆
      WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
      optExpArrayAt qexp F.nvars qexpWsL ⋆
      FmpzMpolyArrAtCap stl qtmp qTmpL ⋆
      FmpzMpolyArrSlots qPtr qSlots ⋆
      WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
      optFmpzMpolyRest stl rPtr fPtr F ⋆ FmpzMpolyArrayAt stl gensPtr Gs ⋆ R) ml := by
    rw [hoptEPDef]
    by_cases h0 : F.nvars = 0
    · rw [show (if F.nvars = 0 then emp else _) = emp from by simp only [h0, ↓reduceIte], emp_sep,
        show (if F.nvars = 0 then array (t := i32) eP (mpolyEncodeExps P.terms ++ eTailP) else _) =
          array (t := i32) eP (mpolyEncodeExps P.terms ++ eTailP) from by
            simp only [h0, ↓reduceIte]]
      fperm hRawRem
    · simp only [h0, ↓reduceIte]
      have h1 := hRawRem; rw [hspP] at h1; fperm h1
  refine ⟨cP, hldCP, hsP[0]'(by rw [hlenP, hPHead]; simp), hldC0, eP, hldEP, ?_⟩
  refine wp_call_spec hPush ?_; dsimp only [vals, Arg.val]
  refine ⟨stl, arl, Rem, p0.coeff, alRemL, p0.exp.map (BitVec.ofNat 32), dRemL, _,
    hwfL, hwfArL, hdC0, by rw [hlenRP, hPNv, hRemNv],
    by fperm hFocEP, ?_⟩
  dsimp only; intro rcP ar2 alRem2 dRem2 m2 _ hwfAr2 hExtL2 hConsL2
  have hExt02 := ArenaState.Extends.trans hExtArL hExtL2
  have hCons2 : ar.clearRetired.Conserves ar2 (fun _ => False)
      (fun k => arrCapDom qTmpL k ∨ dQexp k ∨ dProdL k ∨ dRem2 k ∨ dPL k) :=
    arena_conserves_iff (fun _ => (or_reord5_4 _ _ _ _ _).symm)
      (arena_conserves_update_left hExtArL hExtL2 hwfAr2
        (arena_conserves_iff (fun _ => or_reord5_4 _ _ _ _ _) hConsL) hConsL2)
  have hUnfocEP : ∀ (X' : Mem 64 → Prop) (m' : Mem 64),
      (optExpArrayAt eP Rem.nvars (p0.exp.map (BitVec.ofNat 32)) ⋆
       (if F.nvars = 0 then array (t := i32) eP (mpolyEncodeExps P.terms ++ eTailP)
        else array (t := i32) (eP + BitVec.ofNat 64 (4 * P.nvars))
          ((mpolyEncodeExps P.terms ++ eTailP).drop P.nvars)) ⋆ X') m' →
      (array (t := i32) eP (mpolyEncodeExps P.terms ++ eTailP) ⋆ X') m' := by
    intro X' m' hm'
    unfold optExpArrayAt at hm'; rw [hRemNv] at hm'
    by_cases h0 : F.nvars = 0
    · simp only [h0, ↓reduceIte, emp_sep] at hm'; exact hm'
    · simp only [h0, ↓reduceIte] at hm'; rw [hspP]; fperm hm'
  refine ⟨fun h1 hm2 => ?_, fun h0 hdEq hm2 => ?_⟩
  · subst h1; fguard; fsteps_straight
    have hm2a := hUnfocEP _ m2 (fperm% hm2)
    let Rem' : FmpzMpoly := ⟨F.nvars, Rem.terms ++ [p0]⟩
    have hRemEq : (⟨Rem.nvars, Rem.terms ++
        [⟨p0.coeff, (p0.exp.map (BitVec.ofNat 32)).map BitVec.toNat⟩]⟩ : FmpzMpoly) = Rem' := by
      dsimp only [Rem']; rw [hRemNv, hdecRP]
    rw [hRemEq] at hm2a
    have hAtRem2 := withDom_mono_pred (P' := FmpzMpolyAtCap stl remPtr Rem' alRem2)
      (fun _ hr => ⟨hcanRem', hr⟩)
      (fperm% hm2a : (WithDom (FmpzMpolyRawAtCap stl remPtr Rem' alRem2) dRem2 ⋆ _) m2)
    have hPLenLeAl : P.terms.length ≤ alPL := hlenP ▸ halP ▸ Nat.le_add_right _ _
    have hPLenLt56 : P.terms.length < 2 ^ 56 := Nat.lt_of_le_of_lt hPLenLeAl hltP
    have hPLenLt64 : P.terms.length < 2 ^ 64 := Nat.lt_trans hPLenLt56 (by decide)
    -- Shift loop: i = 1..P.terms.length
    fwhile_vars (μ := fun i => P.terms.length - i.toNat)
      (inv := fun i mSh =>
        ∃ (cArr : List (BitVec 64)) (eArr : List (BitVec 32)),
          1 ≤ i.toNat ∧ i.toNat ≤ P.terms.length ∧
          cArr.length = alPL ∧ eArr.length = alPL * P.nvars ∧
          cArr.take (i.toNat - 1) = (hsP.drop 1).take (i.toNat - 1) ∧
          cArr.drop i.toNat = (hsP ++ cTailP).drop i.toNat ∧
          eArr.take ((i.toNat - 1) * P.nvars) =
            (mpolyEncodeExps pRest).take ((i.toNat - 1) * P.nvars) ∧
          eArr.drop (i.toNat * P.nvars) =
            (mpolyEncodeExps P.terms ++ eTailP).drop (i.toNat * P.nvars) ∧
          (FlintArenaAt arena ar2 ⋆ MemDom ar.retired ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
           cell64 pPtr cP ⋆ cell64 (pPtr + 8#64) eP ⋆
           cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
           cell64 (pPtr + 24#64) (BitVec.ofNat 64 alPL) ⋆
           cell64 (pPtr + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
           array64 cP cArr ⋆ array (t := i32) eP eArr ⋆
           WithDom (FmpzMpolyAtCap stl remPtr Rem' alRem2) dRem2 ⋆
           WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
           optExpArrayAt qexp F.nvars qexpWsL ⋆
           FmpzMpolyArrAtCap stl qtmp qTmpL ⋆
           FmpzMpolyArrSlots qPtr qSlots ⋆
           WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
           optFmpzMpolyRest stl rPtr fPtr F ⋆
           FmpzMpolyArrayAt stl gensPtr Gs ⋆ R) mSh)
    · rintro ⟨cArr, eArr, hiGe, hiLe, hcLen, heLen, hcPref, hcDrop, hePref, heDrop, hmSh⟩
      have hldLenSh : loadVal mSh i64 (pPtr + 16#64) =
          some (BitVec.ofNat 64 P.terms.length) := loadVal_cell64 (fperm% hmSh)
      fsteps_straight; refine ⟨BitVec.ofNat 64 P.terms.length, hldLenSh, ?_⟩
      fbranch hiLt hiGeEnd
      · rw [hPLenNat] at hiLt
        have him1 : (i - 1#64).toNat = i.toNat - 1 := ib_bv64_sub1 hiGe
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := ib_bv64_add1_of_lt hiLt hPLenLt64
        have hiHsP : i.toNat < hsP.length := hlenP.symm ▸ hiLt
        have hiAl : i.toNat < alPL := Nat.lt_of_lt_of_le hiLt hPLenLeAl
        have hiCArr : i.toNat < cArr.length := hcLen.symm ▸ hiAl
        have him1LtI : i.toNat - 1 < i.toNat :=
          Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hiGe) Nat.zero_lt_one
        have him1Al : i.toNat - 1 < alPL := Nat.lt_trans him1LtI hiAl
        have him1CArr : i.toNat - 1 < cArr.length := hcLen.symm ▸ him1Al
        have hldCPs : loadVal mSh i64 pPtr = some cP := loadVal_cell64 (fperm% hmSh)
        have hciEq : cArr[i.toNat]'hiCArr = hsP[i.toNat]'hiHsP := by
          have h1 := congrArg (·[0]?) hcDrop
          simp only [List.getElem?_drop, Nat.add_zero] at h1
          have hiApp : i.toNat < (hsP ++ cTailP).length := by
            rw [List.length_append]; exact Nat.lt_of_lt_of_le hiHsP (Nat.le_add_right _ _)
          rw [List.getElem?_eq_getElem hiCArr, List.getElem?_eq_getElem hiApp] at h1
          injection h1 with h2
          rwa [List.getElem_append_left hiHsP] at h2
        have hldCi : loadVal mSh i64 (cP + i * 8#64) = some (hsP[i.toNat]'hiHsP) := by
          rw [← hciEq]
          exact array64_load_idx_mp (m := mSh) (a := cP) (xs := cArr) (i := i) hiCArr (fperm% hmSh)
        obtain ⟨hstC, hmSh1⟩ := array64_store_idx_mp (i := i - 1#64)
          (v := hsP[i.toNat]'hiHsP) (him1.symm ▸ him1CArr)
          (fperm% hmSh : (array64 cP cArr ⋆ _) mSh)
        rw [him1] at hmSh1
        have hldCPs1 : loadVal mSh i64 pPtr = some cP := hldCPs
        fsteps_straight; refine ⟨cP, hldCPs, ?_⟩; fsteps_straight; refine ⟨cP, hldCPs1, ?_⟩
        fsteps_straight; refine ⟨hsP[i.toNat]'hiHsP, hldCi, ?_⟩
        fsteps_straight; refine ⟨hstC, ?_⟩; fsteps_straight
        let cArr' := cArr.set (i.toNat - 1) (hsP[i.toNat]'hiHsP)
        have hcPref' : cArr'.take i.toNat = (hsP.drop 1).take i.toNat := by
          have h1 : i.toNat = (i.toNat - 1) + 1 := (Nat.sub_add_cancel hiGe).symm
          have h2 : i.toNat - 1 < (hsP.drop 1).length := by
            rw [List.length_drop, hlenP]; exact Nat.sub_lt_sub_right hiGe hiLt
          rw [h1, List.take_succ_eq_append_getElem (by simp [cArr', hcLen, him1Al]),
            List.take_succ_eq_append_getElem h2]
          simp only [cArr', List.getElem_set_self, list_take_set_of_le (Nat.le_refl _),
            List.getElem_drop, hcPref]
          congr 2; congr 1; rw [Nat.add_comm]; exact h1
        have hcDrop' : cArr'.drop (i.toNat + 1) = (hsP ++ cTailP).drop (i.toNat + 1) := by
          have h1 : cArr'.drop (i.toNat + 1) = cArr.drop (i.toNat + 1) := by
            apply List.ext_getElem (by simp [cArr'])
            intro j _ _
            have hne : i.toNat - 1 ≠ i.toNat + 1 + j := Nat.ne_of_lt
              (Nat.lt_trans him1LtI
                (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)))
            simp [cArr', List.getElem_set_ne hne]
          rw [h1]
          have h2 := congrArg (List.drop 1) hcDrop
          simp only [List.drop_drop] at h2; exact h2
        refine wp_join0 (fun mSh2 =>
            ∃ eArr' : List (BitVec 32),
              eArr'.length = alPL * P.nvars ∧
              eArr'.take (i.toNat * P.nvars) = (mpolyEncodeExps pRest).take (i.toNat * P.nvars) ∧
              eArr'.drop ((i.toNat + 1) * P.nvars) =
                (mpolyEncodeExps P.terms ++ eTailP).drop ((i.toNat + 1) * P.nvars) ∧
              (FlintArenaAt arena ar2 ⋆ MemDom ar.retired ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
               cell64 pPtr cP ⋆ cell64 (pPtr + 8#64) eP ⋆
               cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
               cell64 (pPtr + 24#64) (BitVec.ofNat 64 alPL) ⋆
               cell64 (pPtr + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
               array64 cP cArr' ⋆ array (t := i32) eP eArr' ⋆
               WithDom (FmpzMpolyAtCap stl remPtr Rem' alRem2) dRem2 ⋆
               WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
               optExpArrayAt qexp F.nvars qexpWsL ⋆
               FmpzMpolyArrAtCap stl qtmp qTmpL ⋆
               FmpzMpolyArrSlots qPtr qSlots ⋆
               WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
               optFmpzMpolyRest stl rPtr fPtr F ⋆
               FmpzMpolyArrayAt stl gensPtr Gs ⋆ R) mSh2)
          (fun _ mSh2 ⟨eArr', heLen', hePref', heDrop', hmSh2⟩ => by
            fsteps_straight
            exact hBack (i + 1#64) mSh2 (by rw [hi1]; exact ib_sub_dec hiLt)
              ⟨cArr', eArr', hi1.symm ▸ Nat.le_trans hiGe (Nat.le_succ _), hi1.symm ▸ hiLt,
               by simp [cArr', hcLen], heLen',
               by rw [hi1]; simpa using hcPref', by rw [hi1]; exact hcDrop',
               by rw [hi1]; simpa using hePref', by rw [hi1]; exact heDrop', hmSh2⟩)
          (fun Jsh hJsh => ?_)
        fbranch hnvPos hnvZ
        · have hnvGt0 : 0 < P.nvars := by rw [hPNv, ← hFNvNat]; exact hnvPos
          have hldEPs : loadVal (storeMem mSh i64 (cP + (i - 1#64) * 8#64)
              (hsP[i.toNat]'hiHsP)) i64 (pPtr + 8#64) = some eP := loadVal_cell64 (fperm% hmSh1)
          have hsum1 : (i.toNat - 1) * P.nvars + P.nvars = i.toNat * P.nvars := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hiGe]
          have hptr1 : eP + (i - 1) * BitVec.ofNat 64 F.nvars * 4 =
              eP + BitVec.ofNat 64 (4 * ((i.toNat - 1) * P.nvars)) := by
            congr 1; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, BitVec.toNat_mul,
              show (i - 1).toNat = i.toNat - 1 from him1, hFNvNat, ← hPNv,
              show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (ib_row_lt64 him1Al hbytesP), Nat.mul_comm]
          have hptr2 : eP + i * BitVec.ofNat 64 F.nvars * 4 =
              eP + BitVec.ofNat 64 (4 * (i.toNat * P.nvars)) := by
            congr 1; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, BitVec.toNat_mul, hFNvNat, ← hPNv,
              show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (ib_row_lt64 hiAl hbytesP), Nat.mul_comm]
          have hFoc2 := array32_slice_focus2 (a := eP) (xs := eArr)
            (off1 := (i.toNat - 1) * P.nvars) (off2 := i.toNat * P.nvars)
            (len := P.nvars) (Nat.le_of_eq hsum1) (heLen.symm ▸ ib_row_le hiAl)
          have hmF := hmSh1; rw [hFoc2] at hmF
          fsteps_straight; refine ⟨eP, hldEPs, ?_⟩; fsteps_straight; refine ⟨eP, hldEPs, ?_⟩
          fsteps_straight; refine wp_call_spec hExpCopyDisj ?_; dsimp only [vals, Arg.val, lift2]
          rw [hptr1, hptr2]
          refine ⟨(eArr.drop ((i.toNat - 1) * P.nvars)).take P.nvars,
            (eArr.drop (i.toNat * P.nvars)).take P.nvars, _,
            by rw [ib_len_td heLen him1Al, hFNvNat, hPNv],
            by rw [ib_len_td heLen hiAl, hFNvNat, hPNv], fperm% hmF, ?_⟩
          intro mSh2 hmSh2; fsteps_straight
          obtain ⟨eArr', heLen', hePref', heDrop', hmArr'⟩ :=
            fmpzMpoly_shift_exp_repack (m := mSh2) (ePtr := eP) (eArr := eArr) (p0 := p0)
              (pRest := pRest) (eTail := eTailP) hnvGt0 hiGe hiLt hPLenLeAl
              heLen (by rw [hPHead]; simp) (by rw [← hPHead]; exact hlenEP)
              hePref (by rw [← hPHead]; exact heDrop) (fperm% hmSh2)
          rw [← hPHead] at heDrop'
          exact hJsh mSh2 ⟨eArr', heLen', hePref', heDrop', fperm% hmArr'⟩
        · have hnv0 : P.nvars = 0 := by
            have h0 : (BitVec.ofNat 64 F.nvars).toNat = 0 := by
              have h : BitVec.ofNat 64 F.nvars = 0#64 :=
                BitVec.eq_of_toNat_eq (by simpa using hnvZ)
              rw [h]; rfl
            rw [hFNvNat] at h0; exact hPNv.trans h0
          have he0 : eArr = [] := List.eq_nil_of_length_eq_zero (by rw [heLen, hnv0, Nat.mul_zero])
          have hEnc0 : mpolyEncodeExps P.terms ++ eTailP = [] :=
            List.eq_nil_of_length_eq_zero (by
              rw [List.length_append, mpolyEncodeExps_length hlenEP, hetP, hnv0]; simp)
          dsimp only [Arg.val, lift2]; fsteps_straight
          exact hJsh _ ⟨eArr, heLen, by simp [hnv0, he0], by simp [hnv0, he0, hEnc0], fperm% hmSh1⟩
      · -- Shift loop done: decrement p->length and back-edge to main loop!
        rw [hPLenNat] at hiGeEnd
        have hiEq : i.toNat = P.terms.length := Nat.le_antisymm hiLe hiGeEnd
        have hpRestLen : pRest.length = P.terms.length - 1 := by rw [hPHead]; simp
        have hlenM1 : BitVec.ofNat 64 P.terms.length - 1 = BitVec.ofNat 64 pRest.length := by
          apply BitVec.eq_of_toNat_eq
          have h1Le : 1 ≤ P.terms.length := by rw [hPHead]; exact Nat.succ_le_succ (Nat.zero_le _)
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPLenNat]; exact h1Le),
            hPLenNat, show (1 : BitVec 64).toNat = 1 from rfl, hpRestLen,
            ib_bv64_lt56 (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hPLenLt56)]
        obtain ⟨hstL, hmShEnd⟩ := store_cell64 (m := mSh) (BitVec.ofNat 64 pRest.length)
          (fperm% hmSh : (cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆ _) mSh)
        fsteps_straight; refine ⟨BitVec.ofNat 64 P.terms.length, hldLenSh, ?_⟩
        fsteps_straight; refine ⟨hstL, ?_⟩
        dsimp only [Arg.val, lift2]; rw [hlenM1]; fsteps_straight
        have hcPrefFull : cArr.take pRest.length = hsP.drop 1 := by
          rw [hpRestLen, ← hiEq, hcPref,
            List.take_of_length_le (by rw [List.length_drop, hlenP, hiEq]; exact Nat.le_refl _)]
        have hePrefFull : eArr.take (pRest.length * P.nvars) = mpolyEncodeExps pRest := by
          have hlR : (mpolyEncodeExps pRest).length = pRest.length * P.nvars :=
            mpolyEncodeExps_length (fun t ht =>
                  hlenEP t (by rw [hPHead]; exact List.mem_cons_of_mem p0 ht))
          rw [hpRestLen, ← hiEq, hePref,
              List.take_of_length_le (by rw [hlR, hpRestLen, hiEq]; exact Nat.le_refl _)]
        have hpackP' := fmpzMpoly_shift_tail_repack
          (m := storeMem mSh i64 (pPtr + 16#64) (BitVec.ofNat 64 pRest.length))
          hcanP hu32P hnvPLt hPHead hlenP
          halP hltP hdenP hcLen heLen hcPrefFull hePrefFull hDP
          (fperm% hmShEnd)
        rw [hPNv] at hpackP'
        exact hJhm _ (hBackM (mpolyLeadMeasure ⟨F.nvars, pRest⟩) (kOut,
          ()) _ (by rw [← hMeas]; exact hMeasDec)
          ⟨stl, ar2, ⟨F.nvars, pRest⟩, Rem', Qs, qTmpL, alPL, alRem2, alProdL,
           dPL, dRem2, dProdL, qexpWsL, rfl, hwfL, hExtL, hwfAr2, hExt02,
           rfl, rfl, hQsLen, hcanQs, hqtL0, hqtL1, hqeLenL, hIndivR', hInvEq',
           hOrderQ', hOrderR', hCons2, fperm% hpackP'⟩)
    · fsteps_straight
      exact hJ 1#64 m2 ⟨hsP ++ cTailP, mpolyEncodeExps P.terms ++ eTailP,
        by decide, by rw [hPHead]; simp, by rw [List.length_append, halP],
        by rw [List.length_append, mpolyEncodeExps_length hlenEP, hetP, ← Nat.add_mul, ← hlenP,
              halP],
        by simp, by simp, by simp, by simp, fperm% hAtRem2⟩
  · subst h0; subst hdEq; fguard; fsteps_straight
    have hm2a := hUnfocEP _ m2 (fperm% hm2)
    have hpackP := fmpzMpolyAtCap_withDom_pack (m := m2) (p := pPtr) (cPtr := cP) (ePtr := eP)
      (hs := hsP) (cTail := cTailP) (eTail := eTailP) (D := dPL)
      hcanP hu32P hnvPLt hlenP halP hltP hetP hdenP hDP (fperm% hm2a)
    obtain ⟨hsT, hQ0⟩ := hFailLoop stl ar2 dPL dRem2 dProdL qTmpL qexpWsL _ _ _ m2
      hwfL hExtL hwfAr2 hExt02 hqeLenL hCons2 (fperm% hpackP)
    refine ⟨hsT, ?_⟩; dsimp only [Arg.val]; fsteps_straight; exact hQ0

set_option maxRecDepth 2048 in
theorem ideal_wb_end_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx pool arena qPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp qtmp kept' : Val i64}
    {st stl : PoolState} {ar : ArenaState} {F Rem : FmpzMpoly} {Gs Qs : List FmpzMpoly}
    {dQ dR dQexp : BitVec 64 → Prop} {R : Mem 64 → Prop} {mWb' : Mem 64}
    (hwfAr : ar.Wf) (h4nvLt : 4 * F.nvars < 2 ^ 64)
    (hdQexpIff : ∀ k, dQexp k ↔ if F.nvars = 0 then False else inRange qexp (4 * F.nvars) k)
    (hqt0 : (qPtr = 0#64 ∨ Gs.length = 0) → qtmp = 0#64)
    (hwfL : stl.Wf) (hExtL : st.Extends stl) (hQsLen : Qs.length = Gs.length)
    (hRemSpec : mpolyDivremIdealSpec Qs Rem F Gs)
    (hWbEnd : IdealWbState arena ctx pool pPtr remPtr prodPtr qexp qPtr qtmp rPtr fPtr gensPtr
      st stl ar F Rem Qs dQ dR R Gs dQexp kept' (if qPtr = 0#64 then 0 else Gs.length) mWb')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (dQ' dR' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun k => dQ k ∨ dR k) (fun k => dQ' k ∨ dR' k) →
        (rc = 1#64 → ∀ (Qs' : List FmpzMpoly) (Rem' : FmpzMpoly) (alR' : Nat),
          mpolyDivremIdealSpec Qs' Rem' F Gs →
          (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (optFmpzMpolyArrayAt st' qPtr Qs') dQ' ⋆
           FmpzMpolyIdealOutRF st' rPtr fPtr F Rem' alR' dR' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (optFmpzMpolySlotsAt qPtr Gs.length) dQ' ⋆
           FmpzMpolyIdealFailRF st' rPtr fPtr F dR' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (idealWbEndExpr arena (BitVec.ofNat 64 ar.top) kept') mWb' := by
  dsimp only [idealWbEndExpr, idealWbRemExpr, idealMainLoopExpr, idealQtmpGroup, idealAfterVal,
    idealEThen, idealEElse, idealEGrp0Body, idealEGrp0Entry, idealEGrp1Body, idealEGrp2Body,
    idealECall64, idealELoad64, idealELet0, fmpz_mpoly_divrem_ideal_monic,
    fmpz_mpoly_divrem_ideal_monic_body, Blocks.get]
  refine wp_join0 (fun mEnd => Q (1#64, ()) mEnd)
    (fun _ _ h => by fsteps_straight; exact h) (fun _ hJEnd => ?_)
  fsteps_straight
  rcases hWbEnd with ⟨arCur, alR', dR', qDone, qTodo, hwfCur, hdoneLen,
    hqd0, hqd1, hCase0 | hCase1⟩
  · rcases hCase0 with ⟨rfl, alPF, alRemF, alProdF, dPF, dRemF, dProdF,
      qTmpAll, qexpWsF, _, _, hqeLenF, hExtCur, hdREq, hdQSp, hConsCur, hmCur⟩
    have htodoNil : qTodo = [] := by
      by_cases hq : qPtr = 0#64
      · exact (hqd0 hq).2
      · have h := (hqd1 hq).1; simp only [hq, ↓reduceIte] at hdoneLen
        exact List.eq_nil_of_length_eq_zero (Nat.add_left_cancel (n := qDone.length)
          (by rw [Nat.add_zero]; exact h.trans hdoneLen.symm))
    rw [htodoNil] at hmCur hdQSp; unfold FmpzMpolyArrSlots at hmCur
    fguard; fsteps_straight
    have h1 := withDom_sep_to_memDom (fperm% hmCur :
      (WithDom (FmpzMpolyAtCap stl pPtr (mpolyZero F.nvars) alPF) dPF ⋆ _) mWb')
    have h2 := withDom_sep_to_memDom (fperm% h1 :
      (WithDom (FmpzMpolyAtCap stl remPtr Rem alRemF) dRemF ⋆ _) mWb')
    have h3 := withDom_sep_to_memDom (fperm% h2 :
      (WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdF) dProdF ⋆ _) mWb')
    have h4 := optExpArrayAt_to_memDom_ideal hdQexpIff hqeLenF (Nat.le_of_lt h4nvLt)
      (fperm% h3 : (optExpArrayAt qexp F.nvars qexpWsF ⋆ _) mWb')
    have h5 := sep_mono (P' := MemDom (arrCapDom qTmpAll))
      (fun _ h => fmpzMpolyArrAtCap_to_memDom h)
      (fperm% h4 : (FmpzMpolyArrAtCap stl qtmp qTmpAll ⋆ _) mWb')
    have hmA := memDom_merge (fperm% h5 : (MemDom dRemF ⋆ MemDom dPF ⋆ _) mWb')
    have hmB := memDom_merge (fperm% hmA :
      (MemDom dProdF ⋆ MemDom (fun k => dRemF k ∨ dPF k) ⋆ _) mWb')
    have hmC := memDom_merge (fperm% hmB :
      (MemDom dQexp ⋆ MemDom (fun k => dProdF k ∨ dRemF k ∨ dPF k) ⋆ _) mWb')
    have hmD := memDom_merge (fperm% hmC :
      (MemDom (arrCapDom qTmpAll) ⋆
        MemDom (fun k => dQexp k ∨ dProdF k ∨ dRemF k ∨ dPF k) ⋆ _) mWb')
    have hcov : ∀ k, ((arrCapDom qTmpAll k ∨ dQexp k ∨ dProdF k ∨ dRemF k ∨ dPF k) ∨
        arCur.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arCur.top - ar.top) k := by
      intro k; have hc := hConsCur k
      dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
      simp only [false_or] at hc ⊢; exact hc
    obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar)
      (arF := arCur) (m := mWb') hwfCur hExtCur.1 hExtCur.2.1 hExtCur.2.2.1 hcov
      (fperm% hmD)
    have hCtx' := flintPolyCtx_pack_mem (ctx := ctx) (pool := pool) (arena := arena)
      (m := storeMem mWb' i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
      (fperm% hmRel)
    have hOutRF := sep_mono (P' := FmpzMpolyIdealOutRF stl rPtr fPtr F Rem alR' dR')
      (fun _ h => fmpzMpolyIdealOutRF_of_at_rest h)
      (fperm% hCtx' :
        ((WithDom (FmpzMpolyAtCap stl rPtr Rem alR') dR' ⋆
          optFmpzMpolyRest stl rPtr fPtr F) ⋆ _)
          (storeMem mWb' i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
    have hOutQ := optQArr_pack (Qs := Qs)
      (m := storeMem mWb' i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
      (fun h => (hqd0 h).1)
      (fun h => by
        have h1 := (hqd1 h).2; simp only [h, ↓reduceIte] at h1
        rwa [List.take_of_length_le (Nat.le_of_eq hQsLen)] at h1)
      (fperm% hOutRF :
        (FmpzMpolyArrAtCap stl qPtr qDone ⋆ _)
          (storeMem mWb' i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
    have hConsOut : ar.Conserves ar (fun k => dQ k ∨ dR k) (fun k => arrCapDom qDone k ∨ dR' k) :=
      arena_conserves_congr (fun _ => Iff.rfl)
        (fun k => by rw [hdQSp k, hdREq k]; simp [arrSlotsDom])
        (ArenaState.Conserves.refl ar _)
    refine ⟨hstTop, ?_⟩; dsimp only [Arg.val]; fsteps_straight
    exact hJEnd _ ((hQ 1#64 stl ar (arrCapDom qDone) dR' _ (Or.inr rfl) hwfL hExtL
      hwfAr (ArenaState.Extends.refl ar) hConsOut).1 rfl Qs Rem alR' hRemSpec
      (fperm% hOutQ))
  · rcases hCase1 with ⟨rfl, qTmpTodo, _, hqt1', hExtCur, hConsCur, hmCur⟩
    fguard; fsteps_straight
    have htodoNil : qTodo = [] := by
      by_cases hq : qPtr = 0#64
      · exact (hqd0 hq).2
      · have h := (hqd1 hq).1; simp only [hq, ↓reduceIte] at hdoneLen
        exact List.eq_nil_of_length_eq_zero (Nat.add_left_cancel (n := qDone.length)
          (by rw [Nat.add_zero]; exact h.trans hdoneLen.symm))
    have hqtmpNil : qTmpTodo = [] := by
      by_cases hq : qtmp = 0#64
      · exact ‹qtmp = 0#64 → qTmpTodo = []› hq
      · have hqNz : qPtr ≠ 0#64 := fun h => hq (hqt0 (Or.inl h))
        have h1 := hqt1' hq; simp only [hqNz, ↓reduceIte] at h1
        rw [List.drop_of_length_le (Nat.le_of_eq hQsLen)] at h1
        exact List.eq_nil_of_length_eq_zero (by
          have h2 := congrArg List.length h1; simpa using h2)
    rw [htodoNil, hqtmpNil] at hmCur hConsCur
    rw [show FmpzMpolyArrSlots (qPtr + BitVec.ofNat 64 (40 * (if qPtr =
          0#64 then 0 else Gs.length))) [] = emp from rfl,
        show FmpzMpolyArrAtCap stl (qtmp + BitVec.ofNat 64 (40 * (if qPtr =
          0#64 then 0 else Gs.length))) [] = emp from rfl] at hmCur
    have hCtx' := flintPolyCtx_pack_mem (ctx := ctx) (pool := pool) (arena := arena)
      (m := mWb') (fperm% hmCur)
    have hOutRF := sep_mono (P' := FmpzMpolyIdealOutRF stl rPtr fPtr F Rem alR' dR')
      (fun _ h => fmpzMpolyIdealOutRF_of_at_rest h)
      (fperm% hCtx' :
        ((WithDom (FmpzMpolyAtCap stl rPtr Rem alR') dR' ⋆
          optFmpzMpolyRest stl rPtr fPtr F) ⋆ _) mWb')
    have hOutQ := optQArr_pack (Qs := Qs) (m := mWb') (fun h => (hqd0 h).1)
      (fun h => by
        have h1 := (hqd1 h).2; simp only [h, ↓reduceIte] at h1
        rwa [List.take_of_length_le (Nat.le_of_eq hQsLen)] at h1)
      (fperm% hOutRF : (FmpzMpolyArrAtCap stl qPtr qDone ⋆ _) mWb')
    have hConsOut : ar.Conserves arCur (fun k => dQ k ∨ dR k)
        (fun k => arrCapDom qDone k ∨ dR' k) :=
      arena_conserves_congr (fun _ => Iff.rfl) (fun k => by
        simp only [arrSlotsDom, arrCapDom, List.not_mem_nil, false_and,
          exists_false, or_false]; exact or_comm) hConsCur
    exact hJEnd _ ((hQ 1#64 stl arCur (arrCapDom qDone) dR' _ (Or.inr rfl) hwfL hExtL
      hwfCur hExtCur hConsOut).1 rfl Qs Rem alR' hRemSpec (fperm% hOutQ))

set_option maxRecDepth 2048 in
theorem ideal_wb_q_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    {ctx pool arena qPtr rPtr fPtr gensPtr ngens pPtr remPtr prodPtr qexp qtmp kMain kept : Val i64}
    {JWb : Cont [i64, i64]}
    {st stl : PoolState} {ar : ArenaState} {F Rem : FmpzMpoly} {Gs Qs : List FmpzMpoly}
    {dQ dR dQexp : BitVec 64 → Prop} {R : Mem 64 → Prop} {mWb : Mem 64}
    (_hwfAr : ar.Wf) (hGsLen : Gs.length = ngens.toNat) (h4nvLt : 4 * F.nvars < 2 ^ 64)
    (hFNvNat : (BitVec.ofNat 64 F.nvars).toNat = F.nvars)
    (hdQexpIff : ∀ x, dQexp x ↔ if F.nvars = 0 then False else inRange qexp (4 * F.nvars) x)
    (hqt1 : (qPtr ≠ 0#64 ∧ 0 < Gs.length) → qtmp ≠ 0#64)
    (hwfL : stl.Wf) (_hExtL : st.Extends stl) (hQsLen : Qs.length = Gs.length)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hWb0 : IdealWbState arena ctx pool pPtr remPtr prodPtr qexp qPtr qtmp rPtr fPtr gensPtr
      st stl ar F Rem Qs dQ dR R Gs dQexp kept 0 mWb)
    (hJWb : ∀ kEnd kept' mWb',
      IdealWbState arena ctx pool pPtr remPtr prodPtr qexp qPtr qtmp rPtr fPtr gensPtr
        st stl ar F Rem Qs dQ dR R Gs dQexp kept' (if qPtr = 0#64 then 0 else Gs.length) mWb' →
      JWb (kEnd, kept', ()) mWb') :
    wp Γ Q X (idealWbQLoopExpr qPtr ngens (BitVec.ofNat 64 F.nvars) arena kMain
      (BitVec.ofNat 64 ar.top) qtmp kept JWb) mWb := by
  dsimp only [idealWbQLoopExpr, idealWbRemExpr, idealMainLoopExpr, idealQtmpGroup, idealAfterVal,
    idealEThen, idealEElse, idealEGrp0Body, idealEGrp0Entry, idealEGrp1Body, idealEGrp2Body,
    idealEGrp2Entry, idealECall64, idealELoad64, idealELet0, fmpz_mpoly_divrem_ideal_monic,
    fmpz_mpoly_divrem_ideal_monic_body, Blocks.get]
  fbranch hqNz hqZ
  · fwhile_vars (μ := fun k _ => Gs.length - k.toNat)
      (inv := fun k keptL mK =>
        k.toNat ≤ Gs.length ∧
        IdealWbState arena ctx pool pPtr remPtr prodPtr qexp qPtr qtmp rPtr fPtr gensPtr
          st stl ar F Rem Qs dQ dR R Gs dQexp keptL k.toNat mK)
    · rintro ⟨hkLe, hWbK⟩
      fbranch hkLt hkGe
      · have hkLtN : k.toNat < Gs.length := hGsLen.symm ▸ hkLt
        have hkQ : k.toNat < Qs.length := hQsLen.symm ▸ hkLtN
        have hk1 : (k + 1#64).toNat = k.toNat + 1 :=
          ib_bv64_add1_of_lt hkLtN (hGsLen ▸ ngens.isLt)
        have hqtNz : qtmp ≠ 0#64 := hqt1 ⟨hqNz, Nat.lt_of_le_of_lt (Nat.zero_le _) hkLtN⟩
        fjoin_vars (inv := fun keptNext mNext =>
          IdealWbState arena ctx pool pPtr remPtr prodPtr qexp qPtr qtmp rPtr fPtr gensPtr
            st stl ar F Rem Qs dQ dR R Gs dQexp keptNext (k.toNat + 1) mNext)
        · intro hWbNext; fsteps_straight
          exact hBack (k + 1#64) keptNext mNext (by rw [hk1]; exact ib_sub_dec hkLtN)
            ⟨hk1.symm ▸ hkLtN, by rw [hk1]; exact hWbNext⟩
        · have hJStep := hJ
          rcases hWbK with ⟨arCur, alR', dR', qDone, qTodo, hwfCur, hdoneLen,
            _, hqd1, hCase0 | hCase1⟩
          · -- keptL = 0#64 step!
            rcases hCase0 with ⟨rfl, alPF, alRemF, alProdF, dPF, dRemF, dProdF,
              qTmpAll, qexpWsF, _, hqt1All, hqeLenF, hExtCur, hdREq, hdQSp, hConsCur, hmCur⟩
            rcases htodo : qTodo with _ | ⟨⟨nvK, alK, dK⟩, todoRest⟩
            · have h := (hqd1 hqNz).1; rw [htodo, List.length_nil, Nat.add_zero, hdoneLen] at h
              exact absurd (h ▸ hkLtN) (Nat.lt_irrefl _)
            rw [htodo] at hmCur hdQSp; unfold FmpzMpolyArrSlots at hmCur
            have hptrQK : qPtr + BitVec.ofNat 64 (40 * k.toNat) = qPtr + k * 40#64 :=
              (bv64_ptr_add_mul40 qPtr k).symm
            have hptrQNext : qPtr + k * 40#64 + 40#64 =
                qPtr + BitVec.ofNat 64 (40 * (k.toNat + 1)) := by
              rw [← hk1, bv64_mul40_succ, bv64_ptr_add_mul40]
            rw [hptrQK, hptrQNext] at hmCur
            have hqTmpLen : qTmpAll.length = Gs.length := by
              have h := congrArg List.length (hqt1All hqtNz); simp [hQsLen] at h; exact h
            have hkQT : k.toNat < qTmpAll.length := hqTmpLen.symm ▸ hkLtN
            have hQKEq : (qTmpAll[k.toNat]'hkQT).1 = Qs[k.toNat]'hkQ := by
              have h := congrArg (fun l => l[k.toNat]?) (hqt1All hqtNz)
              simp [hkQT, hkQ] at h; exact h
            have hQKNv : (qTmpAll[k.toNat]'hkQT).1.nvars = F.nvars := by
              rw [hQKEq]; exact (hcanQs _ (List.getElem_mem _)).1
            obtain ⟨Rqt, hFocQT, hRepQT⟩ := fmpzMpolyArrAtCap_focus_k_sep hkQT
              (fperm% hmCur : (FmpzMpolyArrAtCap stl qtmp qTmpAll ⋆ _) mK)
            obtain ⟨hnvKNat, halKNat, hldNvK, hldAlK⟩ := ib_slot_read
              (fperm% hmCur : (WithDom (FmpzMpolySlotCapNv (qPtr + k * 40#64) nvK alK) dK ⋆ _) mK)
            obtain ⟨_, _, _, _, _, _, _, _, hlenQT, halQT, hltQT, _, _, _, _, hflQT⟩ :=
              fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
                (fperm% hFocQT :
                  (WithDom (FmpzMpolyAtCap stl (qtmp + k * 40#64)
                    (qTmpAll[k.toNat]'hkQT).1 (qTmpAll[k.toNat]'hkQT).2.1)
                    (qTmpAll[k.toNat]'hkQT).2.2 ⋆ _) mK))
            have hQTLenNat : (BitVec.ofNat 64 (qTmpAll[k.toNat]'hkQT).1.terms.length).toNat =
                (qTmpAll[k.toNat]'hkQT).1.terms.length :=
              ib_bv64_lt56 (Nat.lt_of_le_of_lt (hlenQT ▸ halQT ▸ Nat.le_add_right _ _) hltQT)
            have hldLenQT : loadVal mK i64 (qtmp + k * 40#64 + 16#64) =
                some (BitVec.ofNat 64 (qTmpAll[k.toNat]'hkQT).1.terms.length) :=
              loadVal_cell64 (fperm% hflQT)
            fsteps_straight
            refine wp_join0_same (nvK ≠ F.nvars ∨ alK < (qTmpAll[k.toNat]'hkQT).1.terms.length)
              (fun _ _ => by
                -- Steal branch from keptL = 0 -> transitions to keptL = 1!
                fsteps_straight
                have hspQT := fmpzMpolyArrAtCap_split (st := stl) qTmpAll qtmp k.toNat hkQT
                have hptrQT : qtmp + BitVec.ofNat 64 (40 * k.toNat) = qtmp + k * 40#64 :=
                  (bv64_ptr_add_mul40 qtmp k).symm
                have hmSp := hmCur; rw [hspQT, hptrQT] at hmSp
                -- Restore ar.retired and retire p, rem, prod, qexp, qTmpAll.take k
                obtain ⟨hwfFull, hExtFull, hConsFull, hmFull⟩ :=
                  arena_restore_retired (m := mK) hwfCur hExtCur hConsCur (fperm% hmSp)
                have h1 := withDom_sep_to_memDom (fperm% hmFull :
                  (WithDom (FmpzMpolyAtCap stl pPtr (mpolyZero F.nvars) alPF) dPF ⋆ _) mK)
                have h2 := withDom_sep_to_memDom (fperm% h1 :
                  (WithDom (FmpzMpolyAtCap stl remPtr Rem alRemF) dRemF ⋆ _) mK)
                have h3 := withDom_sep_to_memDom (fperm% h2 :
                  (WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdF) dProdF ⋆ _) mK)
                have h4 := optExpArrayAt_to_memDom_ideal hdQexpIff hqeLenF (Nat.le_of_lt h4nvLt)
                  (fperm% h3 : (optExpArrayAt qexp F.nvars qexpWsF ⋆ _) mK)
                have h5 := sep_mono (P' := MemDom (arrCapDom (qTmpAll.take k.toNat)))
                  (fun _ h => fmpzMpolyArrAtCap_to_memDom h)
                  (fperm% h4 : (FmpzMpolyArrAtCap stl qtmp (qTmpAll.take k.toNat) ⋆ _) mK)
                have hmA1 := arena_absorb_memDom (fperm% h5 :
                  (FlintArenaAt arena _ ⋆ MemDom dPF ⋆ _) mK)
                have hmA2 := arena_absorb_memDom (fperm% hmA1 :
                  (FlintArenaAt arena _ ⋆ MemDom dRemF ⋆ _) mK)
                have hmA3 := arena_absorb_memDom (fperm% hmA2 :
                  (FlintArenaAt arena _ ⋆ MemDom dProdF ⋆ _) mK)
                have hmA4 := arena_absorb_memDom (fperm% hmA3 :
                  (FlintArenaAt arena _ ⋆ MemDom dQexp ⋆ _) mK)
                have hmA5 := arena_absorb_memDom (fperm% hmA4 :
                  (FlintArenaAt arena _ ⋆ MemDom (arrCapDom (qTmpAll.take k.toNat)) ⋆ _) mK)
                let arRet :=
                  (((((arCur.retire ar.retired).retire dPF).retire dRemF).retire dProdF).retire
                    dQexp).retire
                  (arrCapDom (qTmpAll.take k.toNat))
                have hwfRet : arRet.Wf :=
                  ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire
                    (ArenaState.Wf.retire (ArenaState.Wf.retire hwfFull))))
                have hExtRet : ar.Extends arRet :=
                  ArenaState.Extends.trans hExtFull
                    (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                      (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                        (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                          (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                            (ArenaState.Extends.retire _ _)))))
                have hConsRet0 : ar.Conserves arRet (fun _ => False) (fun x =>
                    (qTmpAll[k.toNat]'hkQT).2.2 x ∨ arrCapDom (qTmpAll.drop (k.toNat + 1)) x) := by
                  have hc1 : ar.Conserves ((arCur.retire ar.retired).retire dPF) (fun _ => False)
                      (fun x => dRemF x ∨ dProdF x ∨ dQexp x ∨ arrCapDom qTmpAll x) :=
                    arena_conserves_retire_dom (arena_conserves_iff (fun x => by
                      simp only [or_assoc, or_left_comm, or_comm]) hConsFull)
                  have hc4 := arena_conserves_iff (fun x =>
                      (arrCapDom_split hkQT x).trans or_left_comm)
                    (arena_conserves_retire_dom (arena_conserves_retire_dom
                      (arena_conserves_retire_dom hc1)))
                  exact arena_conserves_retire_dom hc4
                obtain ⟨cT, eT, arSt, dK', h0, h1, h2, h3, h4, hs0, hs1, hs2, hs3, hs4,
                  hwfSt', hExtSt', hConsSt', hmSt⟩ :=
                  fmpzMpolySlotCapNv_steal_live (dstPtr := qPtr + k * 40#64)
                    (srcPtr := qtmp + k * 40#64) (m := mK) hwfRet (fperm% hmA5)
                rw [hQKNv] at hmSt
                have hConsAll : ar.Conserves arSt (fun x => dQ x ∨ dR x)
                    (fun x => dR' x ∨ arrCapDom (qDone ++ [((qTmpAll[k.toNat]'hkQT).1,
                          (qTmpAll[k.toNat]'hkQT).2.1, dK')]) x ∨
                      arrSlotsDom todoRest x ∨ arrCapDom (qTmpAll.drop (k.toNat + 1)) x) := by
                  have hPre1 := arena_conserves_add_orig (dAdd := fun x => dQ x ∨ dR x) hConsRet0
                  have hPre2 : ar.Conserves arRet (fun x => (dQ x ∨ dR x) ∨ False)
                      (fun x => (dK x ∨ (qTmpAll[k.toNat]'hkQT).2.2 x) ∨
                        (dR' x ∨ arrCapDom qDone x ∨ arrSlotsDom todoRest x ∨
                         arrCapDom (qTmpAll.drop (k.toNat + 1)) x)) :=
                    arena_conserves_congr (fun _ => Iff.rfl) (fun x => by
                      rw [hdQSp x, hdREq x, arrSlotsDom_cons]
                      simp only [or_assoc, or_left_comm, or_comm]) hPre1
                  have hPost := arena_conserves_update_any hExtRet hExtSt' hwfSt' hPre2 hConsSt'
                  exact arena_conserves_congr (fun x => by simp) (fun x => by
                    rw [arrCapDom_append_singleton]; dsimp only
                    exact or_reord_kept_done _ _ _ _ _) hPost
                have hApp := fmpzMpolyArrAtCap_append_singleton (p := qPtr)
                  (m := storeMem (storeMem (storeMem (storeMem (storeMem mK i64 (qPtr +
                    k * 40#64) cT)
                    i64 (qPtr + k * 40#64 + 8#64) eT)
                    i64 (qPtr + k * 40#64 +
                         16#64) (BitVec.ofNat 64 (qTmpAll[k.toNat]'hkQT).1.terms.length))
                    i64 (qPtr + k * 40#64 + 24#64) (BitVec.ofNat 64 (qTmpAll[k.toNat]'hkQT).2.1))
                    i64 (qPtr + k * 40#64 + 32#64) (BitVec.ofNat 64 F.nvars))
                  (by rw [hdoneLen, hptrQK]; fperm hmSt)
                refine ⟨cT, h0, ?_⟩; fsteps_straight; refine ⟨hs0, ?_⟩
                fsteps_straight; refine ⟨eT, h1, ?_⟩; fsteps_straight; refine ⟨hs1, ?_⟩
                fsteps_straight
                refine ⟨BitVec.ofNat 64 (qTmpAll[k.toNat]'hkQT).1.terms.length, h2, ?_⟩
                fsteps_straight; refine ⟨hs2, ?_⟩
                fsteps_straight; refine ⟨BitVec.ofNat 64 (qTmpAll[k.toNat]'hkQT).2.1, h3, ?_⟩
                fsteps_straight; refine ⟨hs3, ?_⟩; fsteps_straight; refine ⟨hs4, ?_⟩
                dsimp only [Arg.val]; fsteps_straight
                exact hJStep 1#64 _ ⟨
                  arSt, alR', dR',
                    qDone ++ [((qTmpAll[k.toNat]'hkQT).1, (qTmpAll[k.toNat]'hkQT).2.1, dK')],
                  todoRest, hwfSt', by simp [hdoneLen], fun h => absurd h hqNz,
                  fun _ => ⟨ib_len_step (htodo ▸ (hqd1 hqNz).1),
                    by rw [List.map_append, (hqd1 hqNz).2, List.take_succ_eq_append_getElem hkQ]
                       simp [hQKEq]⟩,
                  Or.inr ⟨rfl, qTmpAll.drop (k.toNat + 1), fun h => absurd h hqtNz,
                    fun _ => by rw [List.map_drop, hqt1All hqtNz],
                    ArenaState.Extends.trans hExtRet hExtSt', hConsAll, fperm% hApp⟩⟩)
              (fun JstK hJstK => ?_)
            fsteps_straight; refine ⟨BitVec.ofNat 64 nvK, hldNvK, ?_⟩
            fbranch hnvEq hnvNe
            · have hnvKEq : nvK = F.nvars := by
                have h := congrArg BitVec.toNat hnvEq; rw [hnvKNat, hFNvNat] at h; exact h
              fsteps_straight; refine ⟨BitVec.ofNat 64 alK, hldAlK, ?_⟩
              fsteps_straight
              refine ⟨BitVec.ofNat 64 (qTmpAll[k.toNat]'hkQT).1.terms.length, hldLenQT, ?_⟩
              fbranch halGe halLt
              · have halGeN : (qTmpAll[k.toNat]'hkQT).1.terms.length ≤ alK := by
                  rw [halKNat, hQTLenNat] at halGe; exact halGe
                have hNeQQ : qPtr + k * 40#64 ≠ qtmp + k * 40#64 :=
                  fmpzMpolySlotCapNv_atCap_ne (m := mK) (fperm% hFocQT)
                have hSetPreK := fmpzMpolyUnaryCapPre_disj_pub hNeQQ
                  (fperm% hFocQT :
                    (WithDom (FmpzMpolySlotCapNv (qPtr + k * 40#64) nvK alK) dK ⋆
                     WithDom (FmpzMpolyAtCap stl (qtmp + k * 40#64)
                       (qTmpAll[k.toNat]'hkQT).1 (qTmpAll[k.toNat]'hkQT).2.1)
                       (qTmpAll[k.toNat]'hkQT).2.2 ⋆ _) mK)
                fsteps_straight; refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val, lift2]
                refine ⟨stl, arCur, (qTmpAll[k.toNat]'hkQT).1, nvK, alK,
                  (qTmpAll[k.toNat]'hkQT).2.1, dK, (qTmpAll[k.toNat]'hkQT).2.2, _,
                  hwfL, hwfCur, by fperm hSetPreK, ?_⟩
                dsimp only; intro rcK arK alK' dK' mK' _ _ _ _ hNoRealloc
                have ⟨hrc1, harEq, hdEq,
                      halEq⟩ := hNoRealloc (Or.inr ⟨by rw [hQKNv, hnvKEq], halGeN⟩)
                refine ⟨fun _ hmK' => ?_, fun h0 _ => absurd (hrc1.symm.trans h0) (by decide)⟩
                subst arK; subst dK'; subst alK'; fguard; fsteps_straight
                have hmK'1 := fmpzMpolyUnaryCapPost_disj_pub hNeQQ
                  (fperm% hmK' :
                    (FmpzMpolyUnaryCapPost stl (qPtr + k * 40#64) (qtmp + k * 40#64)
                      (qTmpAll[k.toNat]'hkQT).1 (qTmpAll[k.toNat]'hkQT).1 alK
                      (qTmpAll[k.toNat]'hkQT).2.1 dK (qTmpAll[k.toNat]'hkQT).2.2 ⋆ _) mK')
                have hRepK := hRepQT (qTmpAll[k.toNat]'hkQT).1
                  (qTmpAll[k.toNat]'hkQT).2.1 (qTmpAll[k.toNat]'hkQT).2.2 mK' (by fperm hmK'1)
                rw [List.set_getElem_self] at hRepK
                have hApp := fmpzMpolyArrAtCap_append_singleton (p := qPtr) (m := mK')
                  (by rw [hdoneLen, hptrQK]; fperm hRepK)
                exact hJStep 0#64 mK' ⟨
                  arCur, alR', dR', qDone ++ [((qTmpAll[k.toNat]'hkQT).1, alK, dK)],
                  todoRest, hwfCur, by simp [hdoneLen], fun h => absurd h hqNz,
                  fun _ => ⟨ib_len_step (htodo ▸ (hqd1 hqNz).1),
                    by rw [List.map_append, (hqd1 hqNz).2, List.take_succ_eq_append_getElem hkQ]
                       simp [hQKEq]⟩,
                  Or.inl ⟨rfl, alPF, alRemF, alProdF, dPF, dRemF, dProdF,
                    qTmpAll, qexpWsF, fun h => absurd h hqtNz, hqt1All, hqeLenF,
                    hExtCur, hdREq, fun x => by
                      rw [hdQSp x, arrCapDom_append_singleton, arrSlotsDom_cons]
                      simp only [or_assoc, or_left_comm],
                    hConsCur, fperm% hApp⟩⟩
              · fsteps_straight
                exact hJstK (Or.inr (by rw [halKNat, hQTLenNat] at halLt; exact halLt))
            · fsteps_straight; exact hJstK (Or.inl (fun h => hnvNe (by rw [h])))
          · -- keptL = 1#64 step!
            rcases hCase1 with ⟨rfl, qTmpTodo, _, hqt1Todo, hExtCur, hConsCur, hmCur⟩
            rcases htodo : qTodo with _ | ⟨⟨nvK, alK, dK⟩, todoRest⟩
            · have h := (hqd1 hqNz).1; rw [htodo, List.length_nil, Nat.add_zero, hdoneLen] at h
              exact absurd (h ▸ hkLtN) (Nat.lt_irrefl _)
            rcases hqtt : qTmpTodo with _ | ⟨⟨QK, alQT, dQT⟩, qTmpRest⟩
            · have h := hqt1Todo hqtNz; rw [hqtt] at h
              have h2 := congrArg List.length h
              rw [List.length_map, List.length_nil, List.length_drop, hQsLen] at h2
              exact absurd h2.symm (Nat.ne_of_gt (Nat.sub_pos_of_lt hkLtN))
            rw [htodo, hqtt] at hmCur hConsCur
            rw [show FmpzMpolyArrSlots (qPtr + BitVec.ofNat 64 (40 * k.toNat)) ((nvK, alK,
              dK) :: todoRest) =
                WithDom (FmpzMpolySlotCapNv (qPtr + BitVec.ofNat 64 (40 * k.toNat)) nvK alK) dK ⋆
                FmpzMpolyArrSlots (qPtr + BitVec.ofNat 64 (40 * k.toNat) + 40#64) todoRest from rfl,
              show FmpzMpolyArrAtCap stl (qtmp + BitVec.ofNat 64 (40 * k.toNat)) ((QK, alQT,
                dQT) :: qTmpRest) =
                WithDom (FmpzMpolyAtCap stl (qtmp + BitVec.ofNat 64 (40 * k.toNat)) QK alQT) dQT ⋆
                FmpzMpolyArrAtCap stl (qtmp + BitVec.ofNat 64 (40 * k.toNat) +
                      40#64) qTmpRest from rfl] at hmCur
            have hptrQK : qPtr + BitVec.ofNat 64 (40 * k.toNat) = qPtr + k * 40#64 :=
              (bv64_ptr_add_mul40 qPtr k).symm
            have hptrQNext : qPtr + k * 40#64 + 40#64 =
                qPtr + BitVec.ofNat 64 (40 * (k.toNat + 1)) := by
              rw [← hk1, bv64_mul40_succ, bv64_ptr_add_mul40]
            have hptrQT : qtmp + BitVec.ofNat 64 (40 * k.toNat) = qtmp + k * 40#64 :=
              (bv64_ptr_add_mul40 qtmp k).symm
            have hptrQTNext : qtmp + k * 40#64 + 40#64 =
                qtmp + BitVec.ofNat 64 (40 * (k.toNat + 1)) := by
              rw [← hk1, bv64_mul40_succ, bv64_ptr_add_mul40]
            rw [hptrQK, hptrQNext, hptrQT, hptrQTNext] at hmCur
            have hQKEq : QK = Qs[k.toNat]'hkQ := by
              have h := hqt1Todo hqtNz
              rw [hqtt, List.map_cons, List.drop_eq_getElem_cons hkQ] at h
              exact (List.cons.inj h).1
            have hQKNv : QK.nvars = F.nvars := by
              rw [hQKEq]; exact (hcanQs _ (List.getElem_mem _)).1
            have hRestMap : qTmpRest.map Prod.fst = Qs.drop (k.toNat + 1) := by
              have h := hqt1Todo hqtNz
              rw [hqtt, List.map_cons, List.drop_eq_getElem_cons hkQ] at h
              exact (List.cons.inj h).2
            obtain ⟨hnvKNat, halKNat, hldNvK, hldAlK⟩ := ib_slot_read
              (fperm% hmCur : (WithDom (FmpzMpolySlotCapNv (qPtr + k * 40#64) nvK alK) dK ⋆ _) mK)
            obtain ⟨_, _, _, _, _, _, _, _, hlenQT, halQT, hltQT, _, _, _, _, hflQT⟩ :=
              fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
                (fperm% hmCur : (WithDom (FmpzMpolyAtCap stl (qtmp +
                  k * 40#64) QK alQT) dQT ⋆ _) mK))
            have hQTLenNat : (BitVec.ofNat 64 QK.terms.length).toNat = QK.terms.length :=
              ib_bv64_lt56 (Nat.lt_of_le_of_lt (hlenQT ▸ halQT ▸ Nat.le_add_right _ _) hltQT)
            have hldLenQT : loadVal mK i64 (qtmp + k * 40#64 + 16#64) =
                some (BitVec.ofNat 64 QK.terms.length) := loadVal_cell64 (fperm% hflQT)
            fsteps_straight
            refine wp_join0_same (nvK ≠ F.nvars ∨ alK < QK.terms.length)
              (fun _ _ => by
                fsteps_straight
                obtain ⟨cT, eT, arSt, dK', h0, h1, h2, h3, h4, hs0, hs1, hs2, hs3, hs4,
                  hwfSt', hExtSt', hConsSt', hmSt⟩ :=
                  fmpzMpolySlotCapNv_steal_live (dstPtr := qPtr + k * 40#64)
                    (srcPtr := qtmp + k * 40#64) (m := mK) hwfCur (fperm% hmCur)
                rw [hQKNv] at hmSt
                have hConsAll : ar.Conserves arSt (fun x => dQ x ∨ dR x)
                    (fun x => dR' x ∨ arrCapDom (qDone ++ [(QK, alQT, dK')]) x ∨
                      arrSlotsDom todoRest x ∨ arrCapDom qTmpRest x) := by
                  have hPre : ar.Conserves arCur (fun x => dQ x ∨ dR x)
                      (fun x => (dK x ∨ dQT x) ∨
                        (dR' x ∨ arrCapDom qDone x ∨ arrSlotsDom todoRest x ∨
                         arrCapDom qTmpRest x)) :=
                    arena_conserves_congr (fun _ => Iff.rfl) (fun x => by
                      rw [arrSlotsDom_cons, arrCapDom_cons]
                      simp only [or_assoc, or_left_comm, or_comm]) hConsCur
                  have hPost := arena_conserves_update_any hExtCur hExtSt' hwfSt' hPre hConsSt'
                  exact arena_conserves_congr (fun _ => Iff.rfl) (fun x => by
                    rw [arrCapDom_append_singleton]; simp only [or_assoc, or_left_comm]) hPost
                have hApp := fmpzMpolyArrAtCap_append_singleton (p := qPtr)
                  (m := storeMem (storeMem (storeMem (storeMem (storeMem mK i64 (qPtr +
                    k * 40#64) cT)
                    i64 (qPtr + k * 40#64 + 8#64) eT)
                    i64 (qPtr + k * 40#64 + 16#64) (BitVec.ofNat 64 QK.terms.length))
                    i64 (qPtr + k * 40#64 + 24#64) (BitVec.ofNat 64 alQT))
                    i64 (qPtr + k * 40#64 + 32#64) (BitVec.ofNat 64 F.nvars))
                  (by rw [hdoneLen, hptrQK]; fperm hmSt)
                refine ⟨cT, h0, ?_⟩; fsteps_straight; refine ⟨hs0, ?_⟩
                fsteps_straight; refine ⟨eT, h1, ?_⟩; fsteps_straight; refine ⟨hs1, ?_⟩
                fsteps_straight; refine ⟨BitVec.ofNat 64 QK.terms.length, h2, ?_⟩
                fsteps_straight; refine ⟨hs2, ?_⟩
                fsteps_straight; refine ⟨BitVec.ofNat 64 alQT, h3, ?_⟩
                fsteps_straight; refine ⟨hs3, ?_⟩; fsteps_straight; refine ⟨hs4, ?_⟩
                dsimp only [Arg.val]; fsteps_straight
                exact hJStep 1#64 _ ⟨
                  arSt, alR', dR', qDone ++ [(QK, alQT, dK')], todoRest, hwfSt',
                  by simp [hdoneLen], fun h => absurd h hqNz,
                  fun _ => ⟨ib_len_step (htodo ▸ (hqd1 hqNz).1),
                    by rw [List.map_append, (hqd1 hqNz).2, List.take_succ_eq_append_getElem hkQ]
                       simp [hQKEq]⟩,
                  Or.inr ⟨rfl, qTmpRest, fun h => absurd h hqtNz,
                    fun _ => hRestMap,
                    ArenaState.Extends.trans hExtCur hExtSt', hConsAll, fperm% hApp⟩⟩)
              (fun JstK hJstK => ?_)
            fsteps_straight; refine ⟨BitVec.ofNat 64 nvK, hldNvK, ?_⟩
            fbranch hnvEq hnvNe
            · have hnvKEq : nvK = F.nvars := by
                have h := congrArg BitVec.toNat hnvEq; rw [hnvKNat, hFNvNat] at h; exact h
              fsteps_straight; refine ⟨BitVec.ofNat 64 alK, hldAlK, ?_⟩
              fsteps_straight; refine ⟨BitVec.ofNat 64 QK.terms.length, hldLenQT, ?_⟩
              fbranch halGe halLt
              · have halGeN : QK.terms.length ≤ alK := by
                  rw [halKNat, hQTLenNat] at halGe; exact halGe
                have hNeQQ : qPtr + k * 40#64 ≠ qtmp + k * 40#64 :=
                  fmpzMpolySlotCapNv_atCap_ne (m := mK) (fperm% hmCur)
                have hSetPreK := fmpzMpolyUnaryCapPre_disj_pub hNeQQ
                  (fperm% hmCur :
                    (WithDom (FmpzMpolySlotCapNv (qPtr + k * 40#64) nvK alK) dK ⋆
                     WithDom (FmpzMpolyAtCap stl (qtmp + k * 40#64) QK alQT) dQT ⋆ _) mK)
                fsteps_straight; refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val, lift2]
                refine ⟨stl, arCur, QK, nvK, alK, alQT, dK, dQT, _,
                  hwfL, hwfCur, fperm% hSetPreK, ?_⟩
                dsimp only; intro rcK arK alK' dK' mK' _ _ _ _ hNoRealloc
                have ⟨hrc1, harEq, hdEq,
                      halEq⟩ := hNoRealloc (Or.inr ⟨by rw [hQKNv, hnvKEq], halGeN⟩)
                refine ⟨fun _ hmK' => ?_, fun h0 _ => absurd (hrc1.symm.trans h0) (by decide)⟩
                subst arK; subst dK'; subst alK'; fguard; fsteps_straight
                have hmK'1 := fmpzMpolyUnaryCapPost_disj_pub hNeQQ
                  (fperm% hmK' :
                    (FmpzMpolyUnaryCapPost stl (qPtr + k * 40#64) (qtmp + k * 40#64)
                      QK QK alK alQT dK dQT ⋆ _) mK')
                have hmRetQT := arena_absorb_memDom (m := mK') (by
                  have h0 := withDom_sep_to_memDom (fperm% hmK'1 :
                    (WithDom (FmpzMpolyAtCap stl (qtmp + k * 40#64) QK alQT) dQT ⋆ _) mK')
                  fperm h0)
                have hConsAll : ar.Conserves (arCur.retire dQT) (fun x => dQ x ∨ dR x)
                    (fun x => dR' x ∨ arrCapDom (qDone ++ [(QK, alK, dK)]) x ∨
                      arrSlotsDom todoRest x ∨ arrCapDom qTmpRest x) :=
                  arena_conserves_retire_dom (arena_conserves_congr (fun _ => Iff.rfl) (fun x => by
                    rw [arrSlotsDom_cons, arrCapDom_cons, arrCapDom_append_singleton]
                    simp only [or_assoc, or_left_comm, or_comm]) hConsCur)
                have hApp := fmpzMpolyArrAtCap_append_singleton (p := qPtr) (m := mK')
                  (by rw [hdoneLen, hptrQK]; fperm hmRetQT)
                exact hJStep 1#64 mK' ⟨
                  arCur.retire dQT, alR', dR', qDone ++ [(QK, alK, dK)], todoRest,
                  ArenaState.Wf.retire hwfCur, by simp [hdoneLen],
                  fun h => absurd h hqNz,
                  fun _ => ⟨ib_len_step (htodo ▸ (hqd1 hqNz).1),
                    by rw [List.map_append, (hqd1 hqNz).2, List.take_succ_eq_append_getElem hkQ]
                       simp [hQKEq]⟩,
                  Or.inr ⟨rfl, qTmpRest, fun h => absurd h hqtNz,
                    fun _ => hRestMap,
                    ArenaState.Extends.trans hExtCur (ArenaState.Extends.retire _ _),
                    hConsAll, fperm% hApp⟩⟩
              · fsteps_straight
                exact hJstK (Or.inr (by rw [halKNat, hQTLenNat] at halLt; exact halLt))
            · fsteps_straight; exact hJstK (Or.inl (fun h => hnvNe (by rw [h])))
      · have hkEq : k.toNat = Gs.length := Nat.le_antisymm hkLe (hGsLen.symm ▸ hkGe)
        fsteps_straight
        exact hJWb k keptL mK (by
          have hq' : qPtr ≠ 0#64 := hqNz
          simp only [hq', ↓reduceIte, ← hkEq]; exact hWbK)
    · fsteps_straight
      exact hJ 0#64 kept mWb ⟨Nat.zero_le _, hWb0⟩
  · fsteps_straight
    exact hJWb _ kept mWb (by
      have hq' : qPtr = 0#64 := hqZ
      simp only [hq', ↓reduceIte]; rwa [← hq'])

end

end LeanQbe.T.Examples.Flint.Proofs
