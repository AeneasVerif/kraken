/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCanonBody
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyIdealHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCore
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCanonHelpers
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly_q`: Canonicalisation WP Proof (`36`)

Weakest-precondition proof (`<= std3`, `0` `sorry`, `set_option framecalc.check true`) for:
* `36` `fmpz_mpoly_q_canonicalise` — dual-mode (`Spec/Poly.lean` ∨ `MpolyCtxPtrs`) full
  canonicalisation: sign normalization, content GCD cancellation, common monomial shift,
  exact polynomial divisibility cancellation (`pn/pd`, `pd/pn`), and univariate PRS GCD
  cancellation checked by exact `fmpz_mpoly_divexact`.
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

/-! ## 3. `fmpz_mpoly_q_canonicalise` (`36`) WP Proofs -/

private theorem q_canon_fail_now {ctx pool arena xPtr : BitVec 64}
    {st stF : PoolState} {ar arF : ArenaState} {alNF alDF : Nat}
    {dX dN dD dNF dDF : BitVec 64 → Prop} {R : Mem 64 → Prop} {mF : Mem 64} {Q : Post [i64]}
    (hdXSp : ∀ k, dX k ↔ dN k ∨ dD k)
    (_hwfF : stF.Wf) (_hExtF : st.Extends stF) (_hwfArF : arF.Wf) (_hExtArF : ar.Extends arF)
    (hConsF : ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k))
    (hmF : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
          FlintArenaAt arena arF ⋆
      WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
      WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF)
    (hQ0 : ∀ (dX' : BitVec 64 → Prop), ar.Conserves arF dX dX' →
      (MpolyCtxPtrs ctx pool arena stF arF ⋆ WithDom (FmpzMpolyQSlot xPtr) dX' ⋆ R) mF →
      Q (0#64, ()) mF) :
    Q (0#64, ()) mF := by
  have hCtxF := mpolyCtxPtrs_pack (m := mF) (by framecalc using hmF)
  have hSlF := fmpzMpolyQSlot_pack_caps (by framecalc using hCtxF :
    (WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆ WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆
      _) mF)
  have hConsX : ar.Conserves arF dX (fun k => dNF k ∨ dDF k) := by
    intro k; rw [hdXSp k]; exact hConsF k
  exact hQ0 (fun k => dNF k ∨ dDF k) hConsX (by framecalc using hSlF)

private theorem q_canon_ok_now {ctx pool arena xPtr : BitVec 64}
    {st stF : PoolState} {ar arF : ArenaState} {XF : FmpzMpolyQ} {alNF alDF : Nat}
    {dX dN dD dNF dDF : BitVec 64 → Prop} {R : Mem 64 → Prop} {mF : Mem 64} {Q : Post [i64]}
    (hdXSp : ∀ k, dX k ↔ dN k ∨ dD k)
    (_hwfF : stF.Wf) (_hExtF : st.Extends stF) (_hwfArF : arF.Wf) (_hExtArF : ar.Extends arF)
    (hCanF : mpolyQIsCanonical XF)
    (hConsF : ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k))
    (hmF : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
          FlintArenaAt arena arF ⋆
      WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
      WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF)
    (hQ1 : ∀ (dX' : BitVec 64 → Prop), ar.Conserves arF dX dX' →
      (MpolyCtxPtrs ctx pool arena stF arF ⋆ WithDom (FmpzMpolyQAt stF xPtr XF) dX' ⋆ R) mF →
      Q (1#64, ()) mF) :
    Q (1#64, ()) mF := by
  have hCtxF := mpolyCtxPtrs_pack (m := mF) (by framecalc using hmF)
  have hAtF := fmpzMpolyQRawAt_pack_at hCanF (by framecalc using hCtxF :
    (WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
     WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ _) mF)
  have hConsX : ar.Conserves arF dX (fun k => dNF k ∨ dDF k) := by
    intro k; rw [hdXSp k]; exact hConsF k
  exact hQ1 (fun k => dNF k ∨ dDF k) hConsX (by framecalc using hAtF)

private theorem q_canon_rew_ok_rel {Rel : FmpzMpolyQ → FmpzMpolyQ → Prop}
    {ctx pool arena xPtr : BitVec 64}
    {st stF : PoolState} {ar arF' : ArenaState} {X0 XF : FmpzMpolyQ} {alN alD : Nat}
    {dN dD dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {mF : Mem 64} {Q : Post [i64]}
    (hwfAr : ar.Wf) (hwfF : stF.Wf) (hExtF : st.Extends stF) (hwfArF : arF'.Wf)
    (hExtArF : ar.clearRetired.Extends arF')
    (hCanF : mpolyQIsCanonical XF) (hEqF : Rel XF X0)
    (hConsF : ar.clearRetired.Conserves arF' (fun _ => False) dDead)
    (hmF : (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
      WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
      WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF) :
    storeOk mF i64 (arena + 8#64) ∧
    Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hcov : ∀ k, (dDead k ∨ arF'.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF'.top - ar.top) k := by
    intro k; have hc := hConsF k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
    simp only [false_or] at hc ⊢; exact hc
  obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar)
    (arF := arF') (m := mF) hwfArF hExtArF.1 hExtArF.2.1 hExtArF.2.2.1 hcov (by framecalc using hmF)
  exact ⟨hstTop, hOkNow stF ar XF alN alD dN dD _ hwfF hExtF hwfAr
    (ArenaState.Extends.refl ar) hCanF hEqF (ArenaState.Conserves.refl ar _)
      (by framecalc using hmRel)⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem q_canon_branch5c_write_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Rel : FmpzMpolyQ → FmpzMpolyQ → Prop}
    (hRelTrans : ∀ X2 X1 X0, mpolyQIsCanonical X1 → mpolyQIsCanonical X2 →
      mpolyExpLenOk X0.num → mpolyExpLenOk X0.den → X0.num.nvars = X0.den.nvars →
      Rel X2 X1 → Rel X1 X0 → Rel X2 X0)
    (hRelNeg : ∀ N D, mpolyIsCanonical N → mpolyIsCanonical D → N.nvars = D.nvars →
      Rel ⟨mpolyNeg N, mpolyNeg D⟩ ⟨N, D⟩)
    (hRelTrans3 : ∀ X2 X1 X0, mpolyIsCanonical X2.num → mpolyIsCanonical X2.den →
      X2.num.nvars = X2.den.nvars → mpolyIsCanonical X1.num → mpolyIsCanonical X1.den →
      X1.num.nvars = X1.den.nvars → X1.den.terms ≠ [] →
      mpolyQIsCanonical X0 → Rel X2 X1 → Rel X1 X0 → Rel X2 X0)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    {ctx pool arena xPtr gPtr qnPtr qdPtr : Val i64}
    {st st12 : PoolState} {ar ar13 : ArenaState}
    {X0 X3 : FmpzMpolyQ} {G Qn Qd : FmpzMpoly}
    {alN alD alG11 alQn12 alQd13 : Nat}
    {dN dD dBase dG11 dQn12 dQd13 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m21 : Mem 64}
    (_hwfAr : ar.Wf) (hX0nv : X0.num.nvars = X0.den.nvars)
    (_hX3nv : X3.num.nvars = X0.num.nvars) (_hnvEq1 : X0.num.nvars = 1)
    (hX3can : mpolyQIsCanonical X3)
    (hX0NL : mpolyExpLenOk X0.num) (hX0DL : mpolyExpLenOk X0.den) (hX3eq : Rel X3 X0)
    (_hGnv : G.nvars = 1) (hQnnv : Qn.nvars = X3.num.nvars) (hQdnv : Qd.nvars = X3.den.nvars)
    (hcanQn : mpolyIsCanonical Qn) (hcanQd : mpolyIsCanonical Qd)
    (hQnNe : Qn.terms ≠ []) (hQdNe : Qd.terms ≠ []) (hEq5c : Rel ⟨Qn, Qd⟩ X3)
    (hwf12 : st12.Wf) (hExt012 : st.Extends st12) (hwf13a : ar13.Wf)
    (hExt013a : ar.clearRetired.Extends ar13)
    (hCons013a : ar.clearRetired.Conserves ar13 (fun _ => False)
      (fun k => dQd13 k ∨ dQn12 k ∨ dG11 k ∨ dBase k))
    (halNNat : (BitVec.ofNat 64 alN).toNat = alN)
    (halDNat : (BitVec.ofNat 64 alD).toNat = alD)
    (hQnLenNat : (BitVec.ofNat 64 Qn.terms.length).toNat = Qn.terms.length)
    (hQdLenNat : (BitVec.ofNat 64 Qd.terms.length).toNat = Qd.terms.length)
    (hldAlN : loadVal m21 i64 (xPtr + 24#64) = some (BitVec.ofNat 64 alN))
    (hldAlD : loadVal m21 i64 (xPtr + 64#64) = some (BitVec.ofNat 64 alD))
    (hldLQn : loadVal m21 i64 (qnPtr + 16#64) = some (BitVec.ofNat 64 Qn.terms.length))
    (hldLQd : loadVal m21 i64 (qdPtr + 16#64) = some (BitVec.ofNat 64 Qd.terms.length))
    (hNeQnN : qnPtr ≠ xPtr) (hNeQdD' : xPtr + 40#64 ≠ qdPtr)
    (hQn21 : (WithDom (FmpzMpolyAtCap st12 qnPtr Qn alQn12) dQn12 ⋆
      (WithDom (FmpzMpolyAtCap st12 xPtr X3.num alN) dN ⋆
       (FlintArenaAt arena ar13 ⋆ MemDom dBase ⋆ MemDom ar.retired ⋆
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st12 ⋆
        WithDom (FmpzMpolyAtCap st12 qdPtr Qd alQd13) dQd13 ⋆
        WithDom (FmpzMpolyAtCap st12 (xPtr + 40#64) X3.den alD) dD ⋆
        WithDom (FmpzMpolyAtCap st12 gPtr G alG11) dG11 ⋆ R))) m21)
    (hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF)
    (hRewOk : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (XF : FmpzMpolyQ) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (qcBranch5cWriteExpr ctx xPtr arena pool (BitVec.ofNat 64 ar.top) qnPtr qdPtr) m21 :=
      by
  have hNeQdD : qdPtr ≠ xPtr + 40#64 := hNeQdD'.symm
  dsimp only [qcBranch5cWriteExpr, qcBranch5cExpr, qcAtDiv1, qcPhase45Expr, qcAfterPhase2,
    qcEThen, qcEElse, qcEGrp0Body, qcEGrp0Entry, qcEGrp2Body, qcECall64,
    qcELoad64, qcELet0, fmpz_mpoly_q_canonicalise, fmpz_mpoly_q_canonicalise_body, Blocks.get]
  fjoin_vars (inv := fun hadRoom mR =>
    mR = m21 ∧ (hadRoom = 0#64 ∨ hadRoom = 1#64) ∧
    (hadRoom = 1#64 → Qn.terms.length ≤ alN ∧ Qd.terms.length ≤ alD))
  · rintro ⟨hmREq, hhr01, hhr1⟩; rcases hmREq.symm with rfl
    -- Copy qn -> num, qd -> den, neg if den lead < 0, rewind if had_room != 0, return 1!
    have h1d :=
      withDom_sep_to_memDom
        (by framecalc using hQn21 : (WithDom (FmpzMpolyAtCap st12 gPtr G alG11) dG11 ⋆ _) m21)
    have hmG := memDom_merge (by framecalc using h1d : (MemDom dG11 ⋆ MemDom dBase ⋆ _) m21)
    let dDead5c : BitVec 64 → Prop := fun k => dQd13 k ∨ dQn12 k ∨ dG11 k ∨ dBase k
    have hFail5c : ∀ (stF : PoolState) (arF' : ArenaState) (alNF alDF : Nat) (dNF dDF : BitVec 64 →
      Prop) (mF : Mem 64),
        stF.Wf → st.Extends stF → arF'.Wf → ar13.Extends arF' →
        ar13.Conserves arF' (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
        (FlintArenaAt arena arF' ⋆ MemDom (fun k => dG11 k ∨ dBase k) ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
         WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
         WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆
         WithDom (FmpzMpolyAtCap stF qnPtr Qn alQn12) dQn12 ⋆
         WithDom (FmpzMpolyAtCap stF qdPtr Qd alQd13) dQd13 ⋆ R) mF →
        Q (0#64, ()) mF :=
          fun stF arF' alNF alDF dNF dDF mF hwfF hExt0F hwfArF hExt13F hCons13F hmF => by
      have ha :=
        withDom_sep_to_memDom
          (by framecalc using hmF : (WithDom (FmpzMpolyAtCap stF qnPtr Qn alQn12) dQn12 ⋆ _) mF)
      have hb :=
        withDom_sep_to_memDom
          (by framecalc using ha : (WithDom (FmpzMpolyAtCap stF qdPtr Qd alQd13) dQd13 ⋆ _) mF)
      have hc :=
        memDom_merge (by framecalc using hb : (MemDom dQn12 ⋆ MemDom (fun k =>
          dG11 k ∨ dBase k) ⋆ _) mF)
      have hd :=
        memDom_merge (by framecalc using hc : (MemDom dQd13 ⋆ MemDom (fun k =>
          dQn12 k ∨ dG11 k ∨ dBase k) ⋆ _) mF)
      have hA1 :=
        arena_absorb_memDom (by framecalc using hd : (FlintArenaAt arena arF' ⋆ MemDom ar.retired ⋆
              _) mF)
      have hA2 :=
        arena_absorb_memDom (by framecalc using hA1 : (FlintArenaAt arena _ ⋆ MemDom dDead5c ⋆
              _) mF)
      have hExt0F' := ArenaState.Extends.trans hExt013a hExt13F
      exact hFailNow stF ((arF'.retire ar.retired).retire dDead5c) alNF alDF dNF dDF mF
        hwfF hExt0F (ArenaState.Wf.retire (ArenaState.Wf.retire hwfArF))
        ⟨hExt0F'.1, hExt0F'.2.1, hExt0F'.2.2.1, fun _ hr => Or.inl (Or.inr hr)⟩
        (arena_conserves_qcanon_step2 hExt013a hExt13F hwfArF hCons013a hCons13F)
        (by framecalc using hA2)
    have hXNSl := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
      (by framecalc using hmG : (WithDom (FmpzMpolyAtCap st12 xPtr X3.num alN) dN ⋆ _) m21)
    have hPreSN := fmpzMpolyUnaryCapPre_disj_q hNeQnN.symm (by framecalc using hXNSl :
      (WithDom (FmpzMpolySlotCapNv xPtr X3.num.nvars alN) dN ⋆
       WithDom (FmpzMpolyAtCap st12 qnPtr Qn alQn12) dQn12 ⋆ _) m21)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st12, ar13, Qn, X3.num.nvars, alN, alQn12, dN, dQn12, _, hwf12, hwf13a,
      by framecalc using hPreSN, ?_⟩
    dsimp only; intro rcSN ar14 alN14 dN14 m22 _ hwf14a hExt1314a hCons1314a hNoRN
    have hCons14 : ar13.Conserves ar14 (fun k => dN k ∨ dD k) (fun k => dN14 k ∨ dD k) :=
      arena_conserves_pair_left hCons1314a
    refine ⟨fun h1 hm22 => ?_, fun h0 hm22 => ?_⟩
    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hm22a := fmpzMpolyUnaryCapPost_disj_q (m := m22) hNeQnN.symm (by framecalc using hm22)
      have hXDSl := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
        (by framecalc using hm22a : (WithDom (FmpzMpolyAtCap st12 (xPtr + 40#64) X3.den alD) dD ⋆
              _) m22)
      have hPreSD := fmpzMpolyUnaryCapPre_disj_q hNeQdD.symm (by framecalc using hXDSl :
        (WithDom (FmpzMpolySlotCapNv (xPtr + 40#64) X3.den.nvars alD) dD ⋆
         WithDom (FmpzMpolyAtCap st12 qdPtr Qd alQd13) dQd13 ⋆ _) m22)
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨st12, ar14, Qd, X3.den.nvars, alD, alQd13, dD, dQd13, _, hwf12, hwf14a,
        by framecalc using hPreSD, ?_⟩
      dsimp only; intro rcSD ar15 alD15 dD15 m23 _ hwf15a hExt1415a hCons1415a hNoRD
      have hExt1315a := ArenaState.Extends.trans hExt1314a hExt1415a
      have hCons15 : ar13.Conserves ar15 (fun k => dN k ∨ dD k) (fun k => dN14 k ∨ dD15 k) :=
        arena_conserves_trans_dom hExt1314a hExt1415a hwf15a hCons14
          (arena_conserves_pair_right hCons1415a)
      have hNeDQd' : xPtr + 40 ≠ qdPtr := hNeQdD.symm
      refine ⟨fun h1 hm23 => ?_, fun h0 hm23 => ?_⟩
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        have hm23a := fmpzMpolyUnaryCapPost_disj_q (m := m23) hNeDQd' (by framecalc using hm23)
        have hHrEq : hadRoom = 1#64 → ar15 = ar13 ∧ dN14 = dN ∧ dD15 = dD ∧ alN14 = alN ∧
          alD15 = alD := by
          intro hhr; have ⟨hNr, hDr⟩ := hhr1 hhr
          have ⟨_, rfl, rfl, rfl⟩ := hNoRN (Or.inr ⟨hQnnv.symm, hNr⟩)
          have ⟨_, rfl, rfl, rfl⟩ := hNoRD (Or.inr ⟨hQdnv.symm, hDr⟩)
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        rcases hQdH : Qd.terms with _ | ⟨qd0, qdRest⟩
        · exact absurd hQdH hQdNe
        obtain ⟨cQd23, _, hsQd23, cTailQd23, _, _, _, _, hlenQd23, _, _, _, _, hdenQd23, _,
              hflQd23⟩ :=
          fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
            (by framecalc using hm23a : (WithDom (FmpzMpolyAtCap st12 (xPtr +
              40#64) Qd alD15) dD15 ⋆ _) m23))
        have hldCD23 : loadVal m23 i64 (xPtr + 40#64) = some cQd23 :=
          loadVal_cell64 (by framecalc using hflQd23)
        have hldC023 : loadVal m23 i64 (cQd23 + 0#64 * 8#64) =
          some (hsQd23[0]'(by rw [hlenQd23, hQdH]; simp)) := by
          have h :=
            array64_load_idx_mp (m := m23) (a := cQd23) (xs := hsQd23 ++ cTailQd23) (i := 0#64)
            (by rw [List.length_append, hlenQd23, hQdH]; simp; omega) (by framecalc using hflQd23)
          simp only [BitVec.toNat_ofNat, Nat.zero_mod,
            List.getElem_append_left
              (by rw [hlenQd23, hQdH]; simp : 0 < hsQd23.length)] at h; exact h
        have hdC023 : BigInt.Denotes st12 (hsQd23[0]'(by rw [hlenQd23, hQdH]; simp)) qd0.coeff := by
          have h :=
            BigIntListDenotes.getElem hdenQd23 0 (by rw [hlenQd23, hQdH]; simp) (by simp [hQdH])
          simpa [hQdH, List.getElem_map] using h
        refine wp_join0 (fun m24 =>
            ∃ (stF : PoolState) (XF : FmpzMpolyQ),
              stF.Wf ∧ st.Extends stF ∧ mpolyQIsCanonical XF ∧ Rel XF X0 ∧
              (FlintArenaAt arena ar15 ⋆ MemDom (fun k => dG11 k ∨ dBase k) ⋆ MemDom ar.retired ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
               WithDom (FmpzMpolyAtCap stF xPtr XF.num alN14) dN14 ⋆
               WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD15) dD15 ⋆
               WithDom (FmpzMpolyAtCap stF qnPtr Qn alQn12) dQn12 ⋆
               WithDom (FmpzMpolyAtCap stF qdPtr Qd alQd13) dQd13 ⋆ R) m24)
          (fun _ m24 ⟨stF, XF, hwfF, hExt0F, hCanF, hEqF, hm24⟩ => by
            wp_unfold
            have ha :=
              withDom_sep_to_memDom
                (by framecalc using hm24 : (WithDom (FmpzMpolyAtCap stF qnPtr Qn alQn12) dQn12 ⋆
                      _) m24)
            have hb :=
              withDom_sep_to_memDom
                (by framecalc using ha : (WithDom (FmpzMpolyAtCap stF qdPtr Qd alQd13) dQd13 ⋆
                      _) m24)
            have hc :=
              memDom_merge (by framecalc using hb : (MemDom dQn12 ⋆ MemDom (fun k =>
                dG11 k ∨ dBase k) ⋆ _) m24)
            have hd :=
              memDom_merge (by framecalc using hc : (MemDom dQd13 ⋆ MemDom (fun k =>
                dQn12 k ∨ dG11 k ∨ dBase k) ⋆ _) m24)
            refine wp_join0 (fun mRet => Q (1#64, ()) mRet)
              (fun _ _ h => by wp_unfold; exact h)
              (fun Jret hJret => ?_)
            fbranch hhrNz hhrZ
            · have hhrEq1 : hadRoom = 1#64 := hhr01.elim (fun h => absurd h hhrNz) id
              obtain ⟨har15Eq, hdN14Eq, hdD15Eq, halN14Eq, halD15Eq⟩ := hHrEq hhrEq1
              subst ar15; subst dN14; subst dD15; subst alN14; subst alD15
              obtain ⟨hstTop, hQOk⟩ := hRewOk stF ar13 dDead5c XF m24 hwfF hExt0F hwf13a hExt013a
                hCanF hEqF hCons013a (by framecalc using hd)
              exact ⟨hstTop, hJret _ hQOk⟩
            · have hA1 :=
                arena_absorb_memDom (by framecalc using hd : (FlintArenaAt arena ar15 ⋆
                      MemDom ar.retired ⋆ _) m24)
              have hA2 :=
                arena_absorb_memDom (by framecalc using hA1 : (FlintArenaAt arena _ ⋆
                      MemDom dDead5c ⋆ _) m24)
              have hExt015 := ArenaState.Extends.trans hExt013a hExt1315a
              exact hJret m24
                (hOkNow stF ((ar15.retire ar.retired).retire dDead5c) XF alN14 alD15 dN14 dD15 m24
                hwfF hExt0F (ArenaState.Wf.retire (ArenaState.Wf.retire hwf15a))
                ⟨hExt015.1, hExt015.2.1, hExt015.2.2.1, fun _ hr => Or.inl (Or.inr hr)⟩
                hCanF hEqF
                  (arena_conserves_qcanon_step2 hExt013a hExt1315a hwf15a hCons013a hCons15)
                (by framecalc using hA2)))
          (fun Jng hJng => ?_)
        wp_unfold
        refine ⟨cQd23, hldCD23, hsQd23[0]'(by rw [hlenQd23, hQdH]; simp), hldC023, ?_⟩
        refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨st12, qd0.coeff, _, hwf12, hdC023, by framecalc using hm23a, ?_⟩
        have hQnQdNv : Qn.nvars = Qd.nvars := by rw [hQnnv, hQdnv]; exact hX3can.1
        by_cases hnegQ : qd0.coeff < 0
        · simp only [hnegQ, ↓reduceIte]
          wp_unfold
          refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          have hCtx23 := mpolyCtxPtrs_pack (m := m23) (by framecalc using hm23a)
          have hPreN := fmpzMpolyUnaryCapPre_self_q (by framecalc using hCtx23 :
            (WithDom (FmpzMpolyAtCap st12 xPtr Qn alN14) dN14 ⋆ _) m23)
          refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, arena, st12, ar15, Qn, Qn.nvars, alN14, alN14, dN14, dN14, _,
            hwf12, hwf15a, by framecalc using hPreN, ?_⟩
          dsimp only; intro rc1 stN1 arN1 alN1 dN1 mN1 _ hwfN1 hExt12N1 _ _ _ hNoR1
          have ⟨harN1, hdN1, halN1⟩ := hNoR1 (Or.inl rfl)
          subst arN1; subst dN1; subst alN1
          have hExt0N1 := PoolState.Extends.trans hExt012 hExt12N1
          refine ⟨fun h1 hmN1 => ?_, fun h0 hmN1 => ?_⟩
          · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            have hmN1a := fmpzMpolyUnaryCapPost_self_q (m := mN1) (by framecalc using hmN1)
            have hDN1 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt12N1 ha)
              (by framecalc using hmN1a : (WithDom (FmpzMpolyAtCap st12 (xPtr +
                40#64) Qd alD15) dD15 ⋆ _) mN1)
            have hPreD := fmpzMpolyUnaryCapPre_self_q (by framecalc using hDN1 :
              (WithDom (FmpzMpolyAtCap stN1 (xPtr + 40#64) Qd alD15) dD15 ⋆ _) mN1)
            refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val, lift2]
            refine ⟨pool, arena, stN1, ar15, Qd, Qd.nvars, alD15, alD15, dD15, dD15, _,
              hwfN1, hwf15a, by framecalc using hPreD, ?_⟩
            dsimp only; intro rc2 stN2 arN2 alD2 dD2 mN2 _ hwfN2 hExtN12 _ _ _ hNoR2
            have ⟨harN2, hdD2, halD2⟩ := hNoR2 (Or.inl rfl)
            subst arN2; subst dD2; subst alD2
            have hExt0N2 := PoolState.Extends.trans hExt0N1 hExtN12
            have hExt12N2 := PoolState.Extends.trans hExt12N1 hExtN12
            refine ⟨fun h1 hmN2 => ?_, fun h0 hmN2 => ?_⟩
            · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              have hmN2p := fmpzMpolyUnaryCapPost_self_q (m := mN2) (by framecalc using hmN2)
              have hmN2a :=
                mpolyCtxPtrs_unpack
                  (by framecalc using hmN2p : (MpolyCtxPtrs ctx pool arena stN2 ar15 ⋆ _) mN2)
              have hN' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExtN12 ha)
                (by framecalc using hmN2a : (WithDom
                      (FmpzMpolyAtCap stN1 xPtr (mpolyNeg Qn) alN14) dN14 ⋆ _) mN2)
              have hQn' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt12N2 ha)
                (by framecalc using hN' : (WithDom (FmpzMpolyAtCap st12 qnPtr Qn alQn12) dQn12 ⋆
                      _) mN2)
              have hQd' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt12N2 ha)
                (by framecalc using hQn' : (WithDom (FmpzMpolyAtCap st12 qdPtr Qd alQd13) dQd13 ⋆
                      _) mN2)
              have hCanNeg := mpolyQIsCanonical_neg_of_neg_lead hQnQdNv
                hcanQn hcanQd hQnNe hQdNe (by rw [hQdH]; exact hnegQ)
              have hEqNeg := hRelNeg Qn Qd hcanQn hcanQd hQnQdNv
              have hEqAll := hRelTrans3 ⟨mpolyNeg Qn, mpolyNeg Qd⟩ ⟨Qn, Qd⟩ X3
                hCanNeg.2.1 hCanNeg.2.2.1 hCanNeg.1 hcanQn hcanQd hQnQdNv hQdNe
                hX3can hEqNeg hEq5c
              exact hJng mN2 ⟨stN2, ⟨mpolyNeg Qn, mpolyNeg Qd⟩, hwfN2, hExt0N2, hCanNeg,
                hRelTrans _ X3 X0 hX3can hCanNeg hX0NL hX0DL hX0nv hEqAll hX3eq,
                by framecalc using hQd'⟩
            · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              have hmN2p := fmpzMpolyUnaryCapFail_self_q (m := mN2) (by framecalc using hmN2)
              have hmN2a :=
                mpolyCtxPtrs_unpack
                  (by framecalc using hmN2p : (MpolyCtxPtrs ctx pool arena stN2 ar15 ⋆ _) mN2)
              have hN' :=
                fmpzMpolyAtCap_to_slotCap_wd
                  (by framecalc using hmN2a : (WithDom
                        (FmpzMpolyAtCap stN1 xPtr (mpolyNeg Qn) alN14) dN14 ⋆ _) mN2)
              have hQn' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt12N2 ha)
                (by framecalc using hN' : (WithDom (FmpzMpolyAtCap st12 qnPtr Qn alQn12) dQn12 ⋆
                      _) mN2)
              have hQd' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt12N2 ha)
                (by framecalc using hQn' : (WithDom (FmpzMpolyAtCap st12 qdPtr Qd alQd13) dQd13 ⋆
                      _) mN2)
              exact hFail5c stN2 ar15 alN14 alD15 dN14 dD15 mN2 hwfN2 hExt0N2 hwf15a hExt1315a
                hCons15 (by framecalc using hQd')
          · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have hmN1p := fmpzMpolyUnaryCapFail_self_q (m := mN1) (by framecalc using hmN1)
            have hmN1a :=
              mpolyCtxPtrs_unpack
                (by framecalc using hmN1p : (MpolyCtxPtrs ctx pool arena stN1 ar15 ⋆ _) mN1)
            have hD' :=
              fmpzMpolyAtCap_to_slotCap_wd
                (by framecalc using hmN1a : (WithDom (FmpzMpolyAtCap st12 (xPtr +
                  40#64) Qd alD15) dD15 ⋆ _) mN1)
            have hQn' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt12N1 ha)
              (by framecalc using hD' : (WithDom (FmpzMpolyAtCap st12 qnPtr Qn alQn12) dQn12 ⋆
                    _) mN1)
            have hQd' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt12N1 ha)
              (by framecalc using hQn' : (WithDom (FmpzMpolyAtCap st12 qdPtr Qd alQd13) dQd13 ⋆
                    _) mN1)
            exact hFail5c stN1 ar15 alN14 alD15 dN14 dD15 mN1 hwfN1 hExt0N1 hwf15a hExt1315a hCons15
              (by framecalc using hQd')
        · simp only [hnegQ, ↓reduceIte]
          wp_unfold
          refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
          have hposQ : 0 < qd0.coeff := by
            have hnz := (hcanQd.1 qd0 (by rw [hQdH]; exact List.mem_cons_self ..)).1; omega
          have hCanPos := mpolyQIsCanonical_of_pos_lead hQnQdNv hcanQn hcanQd
            hQnNe hQdNe (by rw [hQdH]; exact hposQ)
          exact hJng m23 ⟨st12, ⟨Qn, Qd⟩, hwf12, hExt012, hCanPos,
            hRelTrans _ X3 X0 hX3can hCanPos hX0NL hX0DL hX0nv hEq5c hX3eq,
              by framecalc using hm23a⟩
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have hm23a := fmpzMpolyUnaryCapFail_disj_q (m := m23) hNeDQd' (by framecalc using hm23)
        have hNSl :=
          fmpzMpolyAtCap_to_slotCap_wd
            (by framecalc using hm23a : (WithDom (FmpzMpolyAtCap st12 xPtr Qn alN14) dN14 ⋆ _) m23)
        exact hFail5c st12 ar15 alN14 alD15 dN14 dD15 m23 hwf12 hExt012 hwf15a hExt1315a hCons15
          (by framecalc using hNSl)
    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      have hm22a := fmpzMpolyUnaryCapFail_disj_q (m := m22) hNeQnN.symm (by framecalc using hm22)
      have hDSl :=
        fmpzMpolyAtCap_to_slotCap_wd
          (by framecalc using hm22a : (WithDom (FmpzMpolyAtCap st12 (xPtr + 40#64) X3.den alD) dD ⋆
                _) m22)
      exact hFail5c st12 ar14 alN14 alD dN14 dD m22 hwf12 hExt012 hwf14a hExt1314a hCons14
        (by framecalc using hDSl)
  · refine ⟨BitVec.ofNat 64 alN, hldAlN, BitVec.ofNat 64 Qn.terms.length, hldLQn, ?_⟩
    fbranch hgeN hltN
    · refine ⟨BitVec.ofNat 64 alD, hldAlD, BitVec.ofNat 64 Qd.terms.length, hldLQd, ?_⟩
      fbranch hgeD hltD
      · exact hJ 1#64 m21 ⟨rfl, Or.inr rfl, fun _ =>
          ⟨by rw [halNNat, hQnLenNat] at hgeN; omega,
           by rw [halDNat, hQdLenNat] at hgeD; omega⟩⟩
      · exact hJ 0#64 m21 ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
    · exact hJ 0#64 m21 ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem q_canon_branch5c_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Rel : FmpzMpolyQ → FmpzMpolyQ → Prop}
    (hRelTrans : ∀ X2 X1 X0, mpolyQIsCanonical X1 → mpolyQIsCanonical X2 →
      mpolyExpLenOk X0.num → mpolyExpLenOk X0.den → X0.num.nvars = X0.den.nvars →
      Rel X2 X1 → Rel X1 X0 → Rel X2 X0)
    (hRelNeg : ∀ N D, mpolyIsCanonical N → mpolyIsCanonical D → N.nvars = D.nvars →
      Rel ⟨mpolyNeg N, mpolyNeg D⟩ ⟨N, D⟩)
    (hRelTrans3 : ∀ X2 X1 X0, mpolyIsCanonical X2.num → mpolyIsCanonical X2.den →
      X2.num.nvars = X2.den.nvars → mpolyIsCanonical X1.num → mpolyIsCanonical X1.den →
      X1.num.nvars = X1.den.nvars → X1.den.terms ≠ [] →
      mpolyQIsCanonical X0 → Rel X2 X1 → Rel X1 X0 → Rel X2 X0)
    (hRelFactor : ∀ Qn Qd G X3, mpolyIsCanonical Qn → mpolyIsCanonical Qd → mpolyIsCanonical G →
      Qn.nvars = G.nvars → Qd.nvars = G.nvars →
      mpolyMul Qn G = X3.num → mpolyMul Qd G = X3.den → Rel ⟨Qn, Qd⟩ X3)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hGcdUnivar : Γ.Has "fmpz_mpoly_gcd_univar" fmpzMpolyGcdUnivarSpec)
    (hIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneSpec)
    (hDivexact : Γ.Has "fmpz_mpoly_divexact" fmpzMpolyDivexactSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    {ctx pool arena xPtr : Val i64} {Jft : Cont []}
    {st st9 : PoolState} {ar ar7 : ArenaState} {X0 X3 : FmpzMpolyQ}
    {alN alD : Nat} {dN dD dBase : BitVec 64 → Prop} {R : Mem 64 → Prop} {m15 : Mem 64}
    (hwfAr : ar.Wf) (hX0nv : X0.num.nvars = X0.den.nvars) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX3nv : X3.num.nvars = X0.num.nvars) (hX3can : mpolyQIsCanonical X3)
    (hX3ne : X3.num.terms ≠ []) (hX0NL : mpolyExpLenOk X0.num) (hX0DL : mpolyExpLenOk X0.den)
    (hX3eq : Rel X3 X0)
    (hwf9 : st9.Wf) (hExt09 : st.Extends st9) (hwf7a : ar7.Wf)
    (hExt07a : ar.clearRetired.Extends ar7)
    (hCons07a : ar.clearRetired.Conserves ar7 (fun _ => False) dBase)
    (hmBase : (MemDom dBase ⋆
      (FlintArenaAt arena ar7 ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st9 ⋆
       WithDom (FmpzMpolyAtCap st9 xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap st9 (xPtr + 40#64) X3.den alD) dD ⋆ R)) m15)
    (hJft : ∀ mFall,
      (∃ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop),
        stF.Wf ∧ st.Extends stF ∧ arF'.Wf ∧ ar.clearRetired.Extends arF' ∧
        ar.clearRetired.Conserves arF' (fun _ => False) dDead ∧
        (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
         WithDom (FmpzMpolyAtCap stF xPtr X3.num alN) dN ⋆
         WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) X3.den alD) dD ⋆ R) mFall) → Jft () mFall)
    (hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF)
    (hRewOk : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (XF : FmpzMpolyQ) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (qcBranch5cExpr ctx xPtr arena pool (BitVec.ofNat 64 X0.num.nvars)
      (BitVec.ofNat 64 ar.top) Jft) m15 := by
  have hnvNat : (BitVec.ofNat 64 X0.num.nvars).toNat = X0.num.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hp56 : xPtr + 40#64 + 16#64 = xPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hp64 : xPtr + 40#64 + 24#64 = xPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [qcBranch5cExpr, qcAtDiv1, qcPhase45Expr, qcAfterPhase2,
    qcEThen, qcEElse, qcEGrp0Body, qcEGrp0Entry, qcEGrp2Body, qcECall64,
    qcELoad64, qcELet0, fmpz_mpoly_q_canonicalise, fmpz_mpoly_q_canonicalise_body, Blocks.get]
  fbranch hnv1 hnvNe1
  · have hnvEq1 : X0.num.nvars = 1 := by
      have h := congrArg BitVec.toNat hnv1; rw [hnvNat] at h; exact h
    have hldLD15 : loadVal m15 i64 (xPtr + 56#64) = some (BitVec.ofNat 64 X3.den.terms.length) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfl⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by framecalc using hmBase : (WithDom (FmpzMpolyAtCap st9 (xPtr + 40#64) X3.den alD) dD ⋆
                _) m15))
      rw [← hp56]; exact loadVal_cell64 (by framecalc using hfl)
    refine ⟨BitVec.ofNat 64 X3.den.terms.length, hldLD15, ?_⟩
    refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
    refine fmpzMpolyAllocTempSpec_opt hwf7a (by framecalc using hmBase)
      fun gPtr ar8 dG alG m16 hwf8a hExt78a hCons78a hm16 => ?_
    have hExt08a := ArenaState.Extends.trans hExt07a hExt78a
    have hCons08a : ar.clearRetired.Conserves ar8 (fun _ => False) (fun k => dG k ∨ dBase k) :=
      arena_conserves_add_temp hExt07a hExt78a hwf8a hCons07a hCons78a
    have hldLN16 : loadVal m16 i64 (xPtr + 16#64) = some (BitVec.ofNat 64 X3.num.terms.length) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfl⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by framecalc using hm16 : (WithDom (FmpzMpolyAtCap st9 xPtr X3.num alN) dN ⋆ _) m16))
      exact loadVal_cell64 (by framecalc using hfl)
    refine ⟨BitVec.ofNat 64 X3.num.terms.length, hldLN16, ?_⟩
    refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
    refine fmpzMpolyAllocTempSpec_opt hwf8a (by framecalc using hm16)
      fun qnPtr ar9 dQn alQn m17 hwf9a hExt89a hCons89a hm17 => ?_
    have hExt09a := ArenaState.Extends.trans hExt08a hExt89a
    have hCons09a : ar.clearRetired.Conserves ar9 (fun _ => False) (fun k =>
      dQn k ∨ dG k ∨ dBase k) :=
      arena_conserves_add_temp hExt08a hExt89a hwf9a hCons08a hCons89a
    have hldLD17 : loadVal m17 i64 (xPtr + 56#64) = some (BitVec.ofNat 64 X3.den.terms.length) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfl⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by framecalc using hm17 : (WithDom (FmpzMpolyAtCap st9 (xPtr + 40#64) X3.den alD) dD ⋆
                _) m17))
      rw [← hp56]; exact loadVal_cell64 (by framecalc using hfl)
    refine ⟨BitVec.ofNat 64 X3.den.terms.length, hldLD17, ?_⟩
    refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
    refine fmpzMpolyAllocTempSpec_opt hwf9a (by framecalc using hm17)
      fun qdPtr ar10 dQd alQd m18 hwf10a hExt910a hCons910a hm18 => ?_
    have hExt010a := ArenaState.Extends.trans hExt09a hExt910a
    have hCons010a : ar.clearRetired.Conserves ar10 (fun _ => False) (fun k =>
      dQd k ∨ dQn k ∨ dG k ∨ dBase k) :=
      arena_conserves_add_temp hExt09a hExt910a hwf10a hCons09a hCons910a
    refine wp_join0 (fun mF => Jft () mF) (fun _ _ h => by wp_unfold; exact h) (fun J5c1 hJ5c1 =>
      ?_)
    have hToJft18 : (FlintArenaAt arena ar10 ⋆ MemDom dBase ⋆ MemDom ar.retired ⋆
        OptDom gPtr (FmpzMpolySlotCapNv gPtr 1 alG) dG ⋆
        OptDom qnPtr (FmpzMpolySlotCapNv qnPtr 1 alQn) dQn ⋆
        OptDom qdPtr (FmpzMpolySlotCapNv qdPtr 1 alQd) dQd ⋆
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st9 ⋆
        WithDom (FmpzMpolyAtCap st9 xPtr X3.num alN) dN ⋆
        WithDom (FmpzMpolyAtCap st9 (xPtr + 40#64) X3.den alD) dD ⋆ R) m18 →
        J5c1 () m18 := fun h => by
      have h1 :=
        optDom_sep_to_memDom
          (by framecalc using h : (OptDom gPtr (FmpzMpolySlotCapNv gPtr 1 alG) dG ⋆ _) m18)
      have h2 :=
        optDom_sep_to_memDom
          (by framecalc using h1 : (OptDom qnPtr (FmpzMpolySlotCapNv qnPtr 1 alQn) dQn ⋆ _) m18)
      have h3 :=
        optDom_sep_to_memDom
          (by framecalc using h2 : (OptDom qdPtr (FmpzMpolySlotCapNv qdPtr 1 alQd) dQd ⋆ _) m18)
      have h4 := memDom_merge (by framecalc using h3 : (MemDom dG ⋆ MemDom dBase ⋆ _) m18)
      have h5 :=
        memDom_merge (by framecalc using h4 : (MemDom dQn ⋆ MemDom (fun k =>
          dG k ∨ dBase k) ⋆ _) m18)
      have h6 :=
        memDom_merge (by framecalc using h5 : (MemDom dQd ⋆ MemDom (fun k =>
          dQn k ∨ dG k ∨ dBase k) ⋆ _) m18)
      exact hJ5c1 m18 (hJft m18 ⟨st9, ar10, _, hwf9, hExt09, hwf10a, hExt010a, hCons010a,
            by framecalc using h6⟩)
    fbranch hgNz hgZ
    · fbranch hqnNz hqnZ
      · fbranch hqdNz hqdZ
        · have hm18L : (FlintArenaAt arena ar10 ⋆ MemDom dBase ⋆ MemDom ar.retired ⋆
              WithDom (FmpzMpolySlotCap gPtr alG) dG ⋆
              WithDom (FmpzMpolySlotCap qnPtr alQn) dQn ⋆
              WithDom (FmpzMpolySlotCap qdPtr alQd) dQd ⋆
              cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st9 ⋆
              WithDom (FmpzMpolyAtCap st9 xPtr X3.num alN) dN ⋆
              WithDom (FmpzMpolyAtCap st9 (xPtr + 40#64) X3.den alD) dD ⋆ R) m18 := by
            have h1 := withDom_mono_pred (fun _ hs => fmpzMpolySlotCapNv_to_slotCap hs)
              (optDom_unwrap hgNz
                (by framecalc using hm18 : (OptDom gPtr (FmpzMpolySlotCapNv gPtr 1 alG) dG ⋆
                      _) m18))
            have h2 := withDom_mono_pred (fun _ hs => fmpzMpolySlotCapNv_to_slotCap hs)
              (optDom_unwrap hqnNz
                (by framecalc using h1 : (OptDom qnPtr (FmpzMpolySlotCapNv qnPtr 1 alQn) dQn ⋆
                      _) m18))
            have h3 := withDom_mono_pred (fun _ hs => fmpzMpolySlotCapNv_to_slotCap hs)
              (optDom_unwrap hqdNz
                (by framecalc using h2 : (OptDom qdPtr (FmpzMpolySlotCapNv qdPtr 1 alQd) dQd ⋆
                      _) m18))
            framecalc using h3
          have hCtx18 := mpolyCtxPtrs_pack (m := m18) (by framecalc using hm18L)
          refine wp_call_spec hGcdUnivar ?_; dsimp only [vals, Arg.val, lift2]
          refine ⟨pool, arena, st9, ar10, X3.num, X3.den, alG, alN, alD, dG, dN, dD, _,
            hwf9, hwf10a, by framecalc using hCtx18, ?_⟩
          dsimp only; intro rcG st10 ar11 alG11 dG11 m19 _ hwf10 hExt910 hwf11a hExt1011a hCons1011a
          have hExt010 := PoolState.Extends.trans hExt09 hExt910
          have hExt011a := ArenaState.Extends.trans hExt010a hExt1011a
          have hCons011a : ar.clearRetired.Conserves ar11 (fun _ => False) (fun k =>
            dQd k ∨ dQn k ∨ dG11 k ∨ dBase k) := by
            have h1 : ar.clearRetired.Conserves ar10 (fun _ => False) (fun k =>
              dG k ∨ (dQd k ∨ dQn k ∨ dBase k)) :=
              arena_conserves_iff (fun _ => by grind) hCons010a
            exact arena_conserves_iff (fun _ => by grind)
              (arena_conserves_update_left hExt010a hExt1011a hwf11a h1 hCons1011a)
          refine ⟨fun h1 G hGnv hGne _ hm19 => ?_, fun h0 hm19 => ?_⟩
          · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            refine wp_join0 (fun mF => J5c1 () mF) (fun _ _ h =>
                  by wp_unfold; exact h) (fun J5c2 hJ5c2 => ?_)
            have hm19a :=
              mpolyCtxPtrs_unpack
                (by framecalc using hm19 : (MpolyCtxPtrs ctx pool arena st10 ar11 ⋆ _) m19)
            have hAtG := sep_mono (M := m19) (P := WithDom (FmpzMpolyAtCap st10 gPtr G alG11) dG11)
              (P' := FmpzMpolyAt st10 gPtr G) (fun _ hw => fmpzMpolyAtCap_to_at hw.1)
              (by framecalc using hm19a)
            refine wp_call_spec hIsOne ?_; dsimp only [vals, Arg.val]
            refine ⟨st10, G, _, hwf10, by framecalc using hAtG, ?_⟩
            fbranch hgNot1 hgIs1
            · -- `g` is not 1 -> try divexact(qn, num, g) && divexact(qd, den, g)
              have hNeQnN : qnPtr ≠ xPtr := by
                obtain ⟨nvQn, hmQn⟩ :=
                  fmpzMpolySlotCap_withDom_to_nv
                    (by framecalc using hm19a : (WithDom (FmpzMpolySlotCap qnPtr alQn) dQn ⋆ _) m19)
                exact fmpzMpolySlotCapNv_atCap_ne (m := m19) (by framecalc using hmQn)
              have hNeQnG : qnPtr ≠ gPtr := by
                obtain ⟨nvQn, hmQn⟩ :=
                  fmpzMpolySlotCap_withDom_to_nv
                    (by framecalc using hm19a : (WithDom (FmpzMpolySlotCap qnPtr alQn) dQn ⋆ _) m19)
                exact fmpzMpolySlotCapNv_atCap_ne (m := m19) (by framecalc using hmQn)
              have hNeNG : xPtr ≠ gPtr :=
                fmpzMpolyAtCap_withDom_disj_ne (m := m19) (by framecalc using hm19a)
              have hCtx19 := mpolyCtxPtrs_pack (m := m19) (by framecalc using hm19a)
              have hDivPreN :=
                fmpzMpolyBinCapPre_disj_q hNeQnN hNeQnG hNeNG (by framecalc using hCtx19 :
                (WithDom (FmpzMpolySlotCap qnPtr alQn) dQn ⋆
                  WithDom (FmpzMpolyAtCap st10 xPtr X3.num alN) dN ⋆
                 WithDom (FmpzMpolyAtCap st10 gPtr G alG11) dG11 ⋆ _) m19)
              refine wp_call_spec hDivexact ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, arena, st10, ar11, X3.num, G, alQn, alN, alG11, dQn, dN, dG11, _,
                hwf10, hwf11a, by rw [hX3nv, hnvEq1, hGnv], by framecalc using hDivPreN, ?_⟩
              dsimp only;
              intro rcDn st11 ar12 alQn12 dQn12 m20 _ hwf11 hExt1011 hwf12a hExt1112a hCons1112a
              have hExt011 := PoolState.Extends.trans hExt010 hExt1011
              have hExt012a := ArenaState.Extends.trans hExt011a hExt1112a
              have hCons012a : ar.clearRetired.Conserves ar12 (fun _ => False) (fun k =>
                dQd k ∨ dQn12 k ∨ dG11 k ∨ dBase k) := by
                have h1 : ar.clearRetired.Conserves ar11 (fun _ => False) (fun k =>
                  dQn k ∨ (dQd k ∨ dG11 k ∨ dBase k)) :=
                  arena_conserves_iff (fun _ => by grind) hCons011a
                exact arena_conserves_iff (fun _ => by grind)
                  (arena_conserves_update_left hExt011a hExt1112a hwf12a h1 hCons1112a)
              refine ⟨fun h1 Qn _ hQnnv hMulN hm20 => ?_, fun h0 hm20 => ?_⟩
              · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                have hm20p :=
                  fmpzMpolyBinCapPost_disj_q (m :=
                        m20) hNeQnN hNeQnG hNeNG (by framecalc using hm20)
                have hm20a :=
                  mpolyCtxPtrs_unpack
                    (by framecalc using hm20p : (MpolyCtxPtrs ctx pool arena st11 ar12 ⋆ _) m20)
                have hD20 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt1011 ha)
                  (by framecalc using hm20a : (WithDom (FmpzMpolyAtCap st10 (xPtr +
                    40#64) X3.den alD) dD ⋆ _) m20)
                have hNeQdD : qdPtr ≠ xPtr + 40#64 := by
                  obtain ⟨nvQd, hmQd⟩ :=
                    fmpzMpolySlotCap_withDom_to_nv
                      (by framecalc using hD20 : (WithDom (FmpzMpolySlotCap qdPtr alQd) dQd ⋆
                            _) m20)
                  exact fmpzMpolySlotCapNv_atCap_ne (m := m20) (by framecalc using hmQd)
                have hNeQdG : qdPtr ≠ gPtr := by
                  obtain ⟨nvQd, hmQd⟩ :=
                    fmpzMpolySlotCap_withDom_to_nv
                      (by framecalc using hD20 : (WithDom (FmpzMpolySlotCap qdPtr alQd) dQd ⋆
                            _) m20)
                  exact fmpzMpolySlotCapNv_atCap_ne (m := m20) (by framecalc using hmQd)
                have hNeDG : xPtr + 40#64 ≠ gPtr :=
                  fmpzMpolyAtCap_withDom_disj_ne (m := m20) (by framecalc using hD20)
                have hCtx20 := mpolyCtxPtrs_pack (m := m20) (by framecalc using hD20)
                have hDivPreD :=
                  fmpzMpolyBinCapPre_disj_q hNeQdD hNeQdG hNeDG (by framecalc using hCtx20 :
                  (WithDom (FmpzMpolySlotCap qdPtr alQd) dQd ⋆
                    WithDom (FmpzMpolyAtCap st11 (xPtr + 40#64) X3.den alD) dD ⋆
                   WithDom (FmpzMpolyAtCap st11 gPtr G alG11) dG11 ⋆ _) m20)
                refine wp_call_spec hDivexact ?_; dsimp only [vals, Arg.val, lift2]
                refine ⟨pool, arena, st11, ar12, X3.den, G, alQd, alD, alG11, dQd, dD, dG11, _,
                  hwf11, hwf12a, by rw [← hX3can.1, hX3nv, hnvEq1, hGnv],
                    by framecalc using hDivPreD, ?_⟩
                dsimp only;
                intro rcDd st12 ar13 alQd13 dQd13 m21 _ hwf12 hExt1112 hwf13a hExt1213a hCons1213a
                have hExt012 := PoolState.Extends.trans hExt011 hExt1112
                have hExt013a := ArenaState.Extends.trans hExt012a hExt1213a
                have hCons013a : ar.clearRetired.Conserves ar13 (fun _ => False) (fun k =>
                  dQd13 k ∨ dQn12 k ∨ dG11 k ∨ dBase k) :=
                  arena_conserves_update_left hExt012a hExt1213a hwf13a hCons012a hCons1213a
                have hNeQdD' : qdPtr ≠ xPtr + 40 := hNeQdD
                have hNeDG' : xPtr + 40 ≠ gPtr := hNeDG
                refine ⟨fun h1 Qd _ hQdnv hMulD hm21 => ?_, fun h0 hm21 => ?_⟩
                · -- Both divexacts succeeded (`Qn * G = X3.num`, `Qd * G = X3.den`)!
                  subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                  have hm21p :=
                    fmpzMpolyBinCapPost_disj_q (m :=
                          m21) hNeQdD' hNeQdG hNeDG' (by framecalc using hm21)
                  have hm21a :=
                    mpolyCtxPtrs_unpack
                      (by framecalc using hm21p : (MpolyCtxPtrs ctx pool arena st12 ar13 ⋆ _) m21)
                  have hN21 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt1112 ha)
                    (by framecalc using hm21a : (WithDom (FmpzMpolyAtCap st11 xPtr X3.num alN) dN ⋆
                          _) m21)
                  have hQn21 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt1112 ha)
                    (by framecalc using hN21 : (WithDom
                          (FmpzMpolyAtCap st11 qnPtr Qn alQn12) dQn12 ⋆ _) m21)
                  have hcanQn : mpolyIsCanonical Qn := by
                    rcases sep_iff.mp
                      (by framecalc using hQn21 : (WithDom
                            (FmpzMpolyAtCap st12 qnPtr Qn alQn12) dQn12 ⋆ _) m21)
                      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
                  have hcanQd : mpolyIsCanonical Qd := by
                    rcases sep_iff.mp
                      (by framecalc using hQn21 : (WithDom
                            (FmpzMpolyAtCap st12 qdPtr Qd alQd13) dQd13 ⋆ _) m21)
                      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
                  have hcanG : mpolyIsCanonical G := by
                    rcases sep_iff.mp
                      (by framecalc using hQn21 : (WithDom (FmpzMpolyAtCap st12 gPtr G alG11) dG11 ⋆
                            _) m21)
                      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
                  have hQnNe : Qn.terms ≠ [] := fun h0 => by
                    have hQz : Qn = mpolyZero G.nvars := by
                      cases h : Qn; simp [h] at h0 hQnnv; subst h0; rw [hQnnv, hX3nv, hnvEq1, hGnv];
                      rfl
                    rw [hQz, mpolyZero_mul (fun t ht => (hcanG.1 t ht).2)] at hMulN
                    exact hX3ne (by rw [← hMulN]; rfl)
                  have hQdNe : Qd.terms ≠ [] := fun h0 => by
                    have hQz : Qd = mpolyZero G.nvars := by
                      cases h : Qd; simp [h] at h0 hQdnv; subst h0;
                      rw [hQdnv, ← hX3can.1, hX3nv, hnvEq1, hGnv]; rfl
                    rw [hQz, mpolyZero_mul (fun t ht => (hcanG.1 t ht).2)] at hMulD
                    exact hX3can.2.2.2.1 (by rw [← hMulD]; rfl)
                  have hEq5c : Rel ⟨Qn, Qd⟩ X3 :=
                    hRelFactor Qn Qd G X3 hcanQn hcanQd hcanG
                      (by rw [hQnnv, hX3nv, hnvEq1, hGnv])
                      (by rw [hQdnv, ← hX3can.1, hX3nv, hnvEq1, hGnv]) hMulN hMulD
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, hltN_, _, _, _, _, hflN21⟩ :=
                    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
                      (by framecalc using hQn21 : (WithDom
                            (FmpzMpolyAtCap st12 xPtr X3.num alN) dN ⋆ _) m21))
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, hltD_, _, _, _, _, hflD21⟩ :=
                    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
                      (by framecalc using hQn21 : (WithDom (FmpzMpolyAtCap st12 (xPtr +
                        40#64) X3.den alD) dD ⋆ _) m21))
                  obtain ⟨_, _, _, _, _, _, _, _, hlenQn21, halQn21, hltQn21, _, _, _, _,
                        hflQn21⟩ :=
                    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
                      (by framecalc using hQn21 : (WithDom
                            (FmpzMpolyAtCap st12 qnPtr Qn alQn12) dQn12 ⋆ _) m21))
                  obtain ⟨_, _, _, _, _, _, _, _, hlenQd21, halQd21, hltQd21, _, _, _, _,
                        hflQd21⟩ :=
                    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
                      (by framecalc using hQn21 : (WithDom
                            (FmpzMpolyAtCap st12 qdPtr Qd alQd13) dQd13 ⋆ _) m21))
                  have halNNat : (BitVec.ofNat 64 alN).toNat = alN := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have halDNat : (BitVec.ofNat 64 alD).toNat = alD := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hQnLenNat : (BitVec.ofNat 64 Qn.terms.length).toNat = Qn.terms.length := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hQdLenNat : (BitVec.ofNat 64 Qd.terms.length).toNat = Qd.terms.length := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hldAlN : loadVal m21 i64 (xPtr + 24#64) = some (BitVec.ofNat 64 alN) :=
                    loadVal_cell64 (by framecalc using hflN21)
                  have hldAlD : loadVal m21 i64 (xPtr + 64#64) = some (BitVec.ofNat 64 alD) := by
                    rw [← hp64]; exact loadVal_cell64 (by framecalc using hflD21)
                  have hldLQn : loadVal m21 i64 (qnPtr + 16#64) =
                    some (BitVec.ofNat 64 Qn.terms.length) :=
                      loadVal_cell64 (by framecalc using hflQn21)
                  have hldLQd : loadVal m21 i64 (qdPtr + 16#64) =
                    some (BitVec.ofNat 64 Qd.terms.length) :=
                      loadVal_cell64 (by framecalc using hflQd21)
                  exact q_canon_branch5c_write_wp hRelTrans hRelNeg hRelTrans3 hSet hIsNeg hNeg
                    hwfAr hX0nv hX3nv hnvEq1 hX3can hX0NL hX0DL hX3eq hGnv hQnnv hQdnv hcanQn
                    hcanQd hQnNe hQdNe hEq5c hwf12 hExt012 hwf13a hExt013a hCons013a halNNat
                    halDNat hQnLenNat hQdLenNat hldAlN hldAlD hldLQn hldLQd hNeQnN hNeQdD'.symm
                    (by framecalc using hQn21) hFailNow hOkNow hRewOk
                · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                  have hm21p :=
                    fmpzMpolyBinCapFail_disj_q (m :=
                          m21) hNeQdD' hNeQdG hNeDG' (by framecalc using hm21)
                  have hm21a :=
                    mpolyCtxPtrs_unpack
                      (by framecalc using hm21p : (MpolyCtxPtrs ctx pool arena st12 ar13 ⋆ _) m21)
                  have hN21 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt1112 ha)
                    (by framecalc using hm21a : (WithDom (FmpzMpolyAtCap st11 xPtr X3.num alN) dN ⋆
                          _) m21)
                  have h6 :=
                    memDom_merge3_with_base
                      (by framecalc using hN21 : (WithDom (FmpzMpolySlotCap qdPtr alQd13) dQd13 ⋆
                            WithDom (FmpzMpolyAtCap st11 qnPtr Qn alQn12) dQn12 ⋆
                              WithDom (FmpzMpolyAtCap st12 gPtr G alG11) dG11 ⋆ MemDom dBase ⋆
                                _) m21)
                  exact hJ5c2 m21 (hJ5c1 m21 (hJft m21 ⟨st12, ar13, _, hwf12, hExt012, hwf13a,
                        hExt013a, hCons013a, by framecalc using h6⟩))
              · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                have hm20p :=
                  fmpzMpolyBinCapFail_disj_q (m :=
                        m20) hNeQnN hNeQnG hNeNG (by framecalc using hm20)
                have hm20a :=
                  mpolyCtxPtrs_unpack
                    (by framecalc using hm20p : (MpolyCtxPtrs ctx pool arena st11 ar12 ⋆ _) m20)
                have hD20 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt1011 ha)
                  (by framecalc using hm20a : (WithDom (FmpzMpolyAtCap st10 (xPtr +
                    40#64) X3.den alD) dD ⋆ _) m20)
                have h6 :=
                  memDom_merge3_with_base
                    (by framecalc using hD20 : (WithDom (FmpzMpolySlotCap qdPtr alQd) dQd ⋆
                          WithDom (FmpzMpolySlotCap qnPtr alQn12) dQn12 ⋆
                            WithDom (FmpzMpolyAtCap st11 gPtr G alG11) dG11 ⋆ MemDom dBase ⋆ _) m20)
                exact hJ5c2 m20 (hJ5c1 m20 (hJft m20 ⟨st11, ar12, _, hwf11, hExt011, hwf12a,
                      hExt012a, hCons012a, by framecalc using h6⟩))
            · have h6 :=
                memDom_merge3_with_base
                  (by framecalc using hm19a : (WithDom (FmpzMpolySlotCap qdPtr alQd) dQd ⋆
                        WithDom (FmpzMpolySlotCap qnPtr alQn) dQn ⋆
                          WithDom (FmpzMpolyAtCap st10 gPtr G alG11) dG11 ⋆ MemDom dBase ⋆ _) m19)
              exact hJ5c2 m19 (hJ5c1 m19 (hJft m19 ⟨st10, ar11, _, hwf10, hExt010, hwf11a, hExt011a,
                    hCons011a, by framecalc using h6⟩))
          · subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            have hm19a :=
              mpolyCtxPtrs_unpack
                (by framecalc using hm19 : (MpolyCtxPtrs ctx pool arena st10 ar11 ⋆ _) m19)
            have h6 :=
              memDom_merge3_with_base
                (by framecalc using hm19a : (WithDom (FmpzMpolySlotCap qdPtr alQd) dQd ⋆
                      WithDom (FmpzMpolySlotCap qnPtr alQn) dQn ⋆
                        WithDom (FmpzMpolySlotCap gPtr alG11) dG11 ⋆ MemDom dBase ⋆ _) m19)
            exact hJ5c1 m19 (hJft m19 ⟨st10, ar11, _, hwf10, hExt010, hwf11a, hExt011a, hCons011a,
                  by framecalc using h6⟩)
        · exact hToJft18 (by framecalc using hm18)
      · exact hToJft18 (by framecalc using hm18)
    · exact hToJft18 (by framecalc using hm18)
  · exact hJft m15 ⟨st9, ar7, dBase, hwf9, hExt09, hwf7a, hExt07a, hCons07a,
        by framecalc using hmBase⟩


private theorem q_canon_load_mpoly_len {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {al : Nat} {d : BitVec 64 → Prop} {R' : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyAtCap st p P al) d ⋆ R') m) :
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfl⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hm)
  exact loadVal_cell64 (by framecalc using hfl)

private theorem q_canon_caps_to_slots {st : PoolState} {xPtr : BitVec 64} {P Q : FmpzMpoly}
    {alN alD : Nat} {dN dD : BitVec 64 → Prop} {R' : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyAtCap st xPtr P alN) dN ⋆
      WithDom (FmpzMpolyAtCap st (xPtr + 40#64) Q alD) dD ⋆ R') m) :
    (WithDom (FmpzMpolySlotCap xPtr alN) dN ⋆
      WithDom (FmpzMpolySlotCap (xPtr + 40#64) alD) dD ⋆ R') m := by
  have h1 := fmpzMpolyAtCap_to_slotCap_wd
    (by framecalc using hm : (WithDom (FmpzMpolyAtCap st xPtr P alN) dN ⋆ _) m)
  have h2 := fmpzMpolyAtCap_to_slotCap_wd
    (by framecalc using h1 : (WithDom (FmpzMpolyAtCap st (xPtr + 40#64) Q alD) dD ⋆ _) m)
  framecalc using h2

private theorem q_canon_caps_to_slots_ctx {ctx pool arena xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {P Q : FmpzMpoly} {alN alD : Nat}
    {dN dD : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ WithDom (FmpzMpolyAtCap st xPtr P alN) dN ⋆
      WithDom (FmpzMpolyAtCap st (xPtr + 40#64) Q alD) dD ⋆ R) m) :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCap xPtr alN) dN ⋆
      WithDom (FmpzMpolySlotCap (xPtr + 40#64) alD) dD ⋆ R) m := by
  have h1 := q_canon_caps_to_slots (m := m) (st := st) (xPtr := xPtr) (P := P) (Q := Q)
    (alN := alN) (alD := alD) (dN := dN) (dD := dD) (by framecalc using hm)
  framecalc using h1

private theorem q_canon_p45_retire3_fail {P1 P2 P3 : Mem 64 → Prop}
    {d1 d2 d3 dN dD : BitVec 64 → Prop} {st5 : PoolState} {xPtr : BitVec 64}
    {N D : FmpzMpoly} {alN alD : Nat} {R' : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ WithDom P3 d3 ⋆
      WithDom (FmpzMpolyAtCap st5 xPtr N alN) dN ⋆
      WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) D alD) dD ⋆ R') m) :
    (MemDom (fun k => d1 k ∨ d2 k ∨ d3 k) ⋆
      WithDom (FmpzMpolySlotCap xPtr alN) dN ⋆
      WithDom (FmpzMpolySlotCap (xPtr + 40#64) alD) dD ⋆ R') m := by
  have h5 := memDom_merge3_wd (by framecalc using hm :
    (WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ WithDom P3 d3 ⋆ _) m)
  have h6 := q_canon_caps_to_slots (m := m) (st := st5) (xPtr := xPtr) (P := N) (Q := D)
    (alN := alN) (alD := alD) (dN := dN) (dD := dD) (by framecalc using h5)
  framecalc using h6

private theorem q_canon_ediv_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (hd : (b : Int) ∣ (a : Int)) : 0 < (a : Int).ediv b := by
  rcases hd with ⟨q, hq⟩
  have hdiv : ((b : Int) * q).ediv b = q := Int.mul_ediv_cancel_left q (by omega)
  rw [hq, hdiv]
  by_cases h : 0 < q
  · exact h
  · have : (b : Int) * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega

private theorem q_canon_p45_opt3_retire {p1 p2 p3 : BitVec 64} {P1 P2 P3 : Mem 64 → Prop}
    {d1 d2 d3 dN dD : BitVec 64 → Prop} {st5 : PoolState} {xPtr : BitVec 64}
    {N D : FmpzMpoly} {alN alD : Nat} {R' : Mem 64 → Prop} {m : Mem 64}
    (hm : (OptDom p1 P1 d1 ⋆ OptDom p2 P2 d2 ⋆ OptDom p3 P3 d3 ⋆
      WithDom (FmpzMpolyAtCap st5 xPtr N alN) dN ⋆
      WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) D alD) dD ⋆ R') m) :
    (MemDom (fun k => d3 k ∨ d2 k ∨ d1 k) ⋆ WithDom (FmpzMpolySlotCap xPtr alN) dN ⋆
      WithDom (FmpzMpolySlotCap (xPtr + 40#64) alD) dD ⋆ R') m := by
  have h1 := optDom_sep_to_memDom (by framecalc using hm : (OptDom p1 P1 d1 ⋆ _) m)
  have h2 := optDom_sep_to_memDom (by framecalc using h1 : (OptDom p2 P2 d2 ⋆ _) m)
  have h3 := optDom_sep_to_memDom (by framecalc using h2 : (OptDom p3 P3 d3 ⋆ _) m)
  have h4 := memDom_merge (by framecalc using h3 : (MemDom d2 ⋆ MemDom d1 ⋆ _) m)
  have h5 := memDom_merge (by framecalc using h4 :
    (MemDom d3 ⋆ MemDom (fun k => d2 k ∨ d1 k) ⋆ _) m)
  have h6 := q_canon_caps_to_slots (m := m) (st := st5) (xPtr := xPtr) (P := N) (Q := D)
    (alN := alN) (alD := alD) (dN := dN) (dD := dD) (by framecalc using h5)
  framecalc using h6

private theorem q_canon_p45_opt3_unwrap {p1 p2 p3 : BitVec 64} {P1 P2 P3 : Mem 64 → Prop}
    {d1 d2 d3 : BitVec 64 → Prop} {R' : Mem 64 → Prop} {m : Mem 64}
    (h1 : p1 ≠ 0#64) (h2 : p2 ≠ 0#64) (h3 : p3 ≠ 0#64)
    (hm : (OptDom p1 P1 d1 ⋆ OptDom p2 P2 d2 ⋆ OptDom p3 P3 d3 ⋆ R') m) :
    (WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ WithDom P3 d3 ⋆ R') m := by
  have ha := optDom_unwrap h1 (by framecalc using hm : (OptDom p1 P1 d1 ⋆ _) m)
  have hb := optDom_unwrap h2 (by framecalc using ha : (OptDom p2 P2 d2 ⋆ _) m)
  have hc := optDom_unwrap h3 (by framecalc using hb : (OptDom p3 P3 d3 ⋆ _) m)
  framecalc using hc

/-- Relation & sub-phase WP bundle parameterizing `fmpz_mpoly_q_canonicalise_rel_wp`. -/
structure QCanonRelHooks (Γ : Env) (Rel : FmpzMpolyQ → FmpzMpolyQ → Prop) : Prop where
  refl : ∀ X, Rel X X
  trans : ∀ X2 X1 X0, mpolyQIsCanonical X1 → mpolyQIsCanonical X2 →
    mpolyExpLenOk X0.num → mpolyExpLenOk X0.den → X0.num.nvars = X0.den.nvars →
    Rel X2 X1 → Rel X1 X0 → Rel X2 X0
  zero : ∀ X, X.num.nvars = X.den.nvars → mpolyIsCanonical X.den → X.num.terms = [] →
    Rel ⟨mpolyZero X.num.nvars, mpolyOne X.num.nvars⟩ X
  neg : ∀ N D, mpolyIsCanonical N → mpolyIsCanonical D → N.nvars = D.nvars →
    Rel ⟨mpolyNeg N, mpolyNeg D⟩ ⟨N, D⟩
  trans3 : ∀ X2 X1 X0, mpolyIsCanonical X2.num → mpolyIsCanonical X2.den →
    X2.num.nvars = X2.den.nvars → mpolyIsCanonical X1.num → mpolyIsCanonical X1.den →
    X1.num.nvars = X1.den.nvars → X1.den.terms ≠ [] →
    mpolyQIsCanonical X0 → Rel X2 X1 → Rel X1 X0 → Rel X2 X0
  div : ∀ X cg, mpolyQIsCanonical X → X.num.terms ≠ [] → 0 < cg →
    (∀ t ∈ X.num.terms, cg ∣ t.coeff) → (∀ t ∈ X.den.terms, cg ∣ t.coeff) →
    cg ∣ (mpolyContentSpec X.num : Int) → cg ∣ (mpolyContentSpec X.den : Int) →
    Rel ⟨mpolyScalarDivSpec X.num cg, mpolyScalarDivSpec X.den cg⟩ X
  factor : ∀ Qn Qd G X3, mpolyIsCanonical Qn → mpolyIsCanonical Qd → mpolyIsCanonical G →
    Qn.nvars = G.nvars → Qd.nvars = G.nvars →
    mpolyMul Qn G = X3.num → mpolyMul Qd G = X3.den → Rel ⟨Qn, Qd⟩ X3
  phase3 : ∀ {Q : Post [i64]} {X : XPost} {ctx pool arena xPtr : Val i64} {Jsh : Cont []}
    {st5 : PoolState} {ar : ArenaState} {X0 X2 : FmpzMpolyQ}
    {rnVal rdVal : Int} {alN alD : Nat} {dN dD : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m5 : Mem 64},
    X0.num.nvars = X0.den.nvars → X0.num.nvars < 2 ^ 64 →
    mpolyExpLenOk X0.num → mpolyExpLenOk X0.den →
    X2.num.nvars = X0.num.nvars → mpolyQIsCanonical X2 →
    X2.num.terms ≠ [] → Rel X2 X0 →
    (∀ t ∈ X2.num.terms, rnVal ∣ t.coeff) → (∀ t ∈ X2.den.terms, rdVal ∣ t.coeff) →
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆
      FlintArenaAt arena ar ⋆
      WithDom (FmpzMpolyAtCap st5 xPtr X2.num alN) dN ⋆
      WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) X2.den alD) dD ⋆ R) m5 →
    (∀ m6, (∃ X3 : FmpzMpolyQ,
      X3.num.nvars = X0.num.nvars ∧ mpolyQIsCanonical X3 ∧ X3.num.terms ≠ [] ∧ Rel X3 X0 ∧
      (∀ t ∈ X3.num.terms, rnVal ∣ t.coeff) ∧ (∀ t ∈ X3.den.terms, rdVal ∣ t.coeff) ∧
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆ FlintArenaAt arena ar ⋆
       WithDom (FmpzMpolyAtCap st5 xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) X3.den alD) dD ⋆ R) m6) → Jsh () m6) →
    wp Γ Q X (qcPhase3Expr xPtr (BitVec.ofNat 64 X0.num.nvars) Jsh) m5
  branch5a : ∀ {Q : Post [i64]} {X : XPost} {ctx pool arena xPtr pn pd qPtr rn rd : Val i64}
    {st st5 st7 st8 : PoolState} {ar ar6 : ArenaState}
    {X0 X3 : FmpzMpolyQ} {PN PD Q1 : FmpzMpoly}
    {rnVal rdVal : Int} {alN alD alPn4 alPd5 alQ6 : Nat}
    {dN dD dPn4 dPd5 dQ6 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m14 : Mem 64},
    st.Wf → ar.Wf → X0.num.nvars = X0.den.nvars → X0.den.terms ≠ [] → X0.num.nvars < 2 ^ 64 →
    X3.num.nvars = X0.num.nvars → mpolyQIsCanonical X3 → X3.num.terms ≠ [] →
    0 < rnVal → 0 < rdVal → BigInt.Denotes st5 rn rnVal → BigInt.Denotes st5 rd rdVal →
    mpolyIsCanonical PN → mpolyIsCanonical PD →
    PN.nvars = X3.num.nvars → PD.nvars = X3.den.nvars →
    mpolyScaleSpec rnVal PN = X3.num → mpolyScaleSpec rdVal PD = X3.den →
    Q1.nvars = PN.nvars → mpolyMul Q1 PD = PN →
    mpolyExpLenOk X0.num → mpolyExpLenOk X0.den → Rel X3 X0 →
    st8.Wf → st5.Extends st7 → st7.Extends st8 → st.Extends st8 →
    ar6.Wf → ar.clearRetired.Extends ar6 →
    ar.clearRetired.Conserves ar6 (fun _ => False) (fun k => dQ6 k ∨ dPd5 k ∨ dPn4 k) →
    qPtr ≠ pn → qPtr ≠ pd → pn ≠ pd →
    (MpolyCtxPtrs ctx pool arena st8 ar6 ⋆
      FmpzMpolyBinCapPost st8 qPtr pn pd PN PD Q1 alQ6 alPn4 alPd5 dQ6 dPn4 dPd5 ⋆
      (MemDom ar.retired ⋆ WithDom (FmpzMpolyAtCap st7 xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap st7 (xPtr + 40#64) X3.den alD) dD ⋆ R)) m14 →
    (∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF) →
    (∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF) →
    (∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (alNF alDF : Nat) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dN ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) →
    (∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (XF : FmpzMpolyQ) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) →
    wp Γ Q X (qcBranch5aExpr xPtr arena pool (BitVec.ofNat 64 X0.num.nvars) rn rd
      (BitVec.ofNat 64 ar.top) qPtr) m14
  branch5b : ∀ {Q : Post [i64]} {X : XPost} {ctx pool arena xPtr pn pd qPtr rn rd : Val i64}
    {st st5 st7 st8 st9 : PoolState} {ar ar7 : ArenaState}
    {X0 X3 : FmpzMpolyQ} {PN PD Q2 : FmpzMpoly}
    {rnVal rdVal : Int} {alN alD alPn4 alPd5 alQ7 : Nat}
    {dN dD dPn4 dPd5 dQ7 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m15 : Mem 64},
    st.Wf → ar.Wf → X0.num.nvars = X0.den.nvars → X0.den.terms ≠ [] → X0.num.nvars < 2 ^ 64 →
    X3.num.nvars = X0.num.nvars → mpolyQIsCanonical X3 → X3.num.terms ≠ [] →
    0 < rnVal → 0 < rdVal → BigInt.Denotes st5 rn rnVal → BigInt.Denotes st5 rd rdVal →
    mpolyIsCanonical PN → mpolyIsCanonical PD →
    PN.nvars = X3.num.nvars → PD.nvars = X3.den.nvars →
    mpolyScaleSpec rnVal PN = X3.num → mpolyScaleSpec rdVal PD = X3.den →
    Q2.nvars = PD.nvars → mpolyMul Q2 PN = PD →
    mpolyExpLenOk X0.num → mpolyExpLenOk X0.den → Rel X3 X0 →
    st9.Wf → st5.Extends st7 → st7.Extends st8 → st8.Extends st9 → st.Extends st9 →
    ar7.Wf → ar.clearRetired.Extends ar7 →
    ar.clearRetired.Conserves ar7 (fun _ => False) (fun k => dQ7 k ∨ dPd5 k ∨ dPn4 k) →
    qPtr ≠ pn → qPtr ≠ pd → pn ≠ pd →
    (MpolyCtxPtrs ctx pool arena st9 ar7 ⋆
      FmpzMpolyBinCapPost st9 qPtr pd pn PD PN Q2 alQ7 alPd5 alPn4 dQ7 dPd5 dPn4 ⋆
      (MemDom ar.retired ⋆ WithDom (FmpzMpolyAtCap st8 xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap st8 (xPtr + 40#64) X3.den alD) dD ⋆ R)) m15 →
    (∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF) →
    (∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF) →
    (∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (alNF alDF : Nat) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dN ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) →
    (∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (XF : FmpzMpolyQ) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) →
    wp Γ Q X (qcBranch5bExpr ctx xPtr arena pool (BitVec.ofNat 64 X0.num.nvars) rn rd
      (BitVec.ofNat 64 ar.top) qPtr) m15

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2048 in
private theorem q_canon_phase45_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Rel : FmpzMpolyQ → FmpzMpolyQ → Prop} (hHooks : QCanonRelHooks Γ Rel)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    (hScDiv : Γ.Has "fmpz_mpoly_scalar_divexact_fmpz" fmpzMpolyScalarDivexactFmpzSpec)
    (hIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneSpec)
    (hExpZeroQ : Γ.Has "mpoly_exp_is_zero" mpolyExpIsZeroSpec)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hDivexact : Γ.Has "fmpz_mpoly_divexact" fmpzMpolyDivexactSpec)
    (hGcdUnivar : Γ.Has "fmpz_mpoly_gcd_univar" fmpzMpolyGcdUnivarSpec)
    {ctx pool arena xPtr rn rd : Val i64}
    {st st5 : PoolState} {ar : ArenaState} {X0 : FmpzMpolyQ}
    {rnVal rdVal : Int} {alN alD : Nat} {dN dD : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m6 : Mem 64}
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hX0nv : X0.num.nvars = X0.den.nvars)
    (hX0Dne : X0.den.terms ≠ []) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX0NL : mpolyExpLenOk X0.num) (hX0DL : mpolyExpLenOk X0.den)
    (hwf5 : st5.Wf) (hExt05 : st.Extends st5) (hrnPos : 0 < rnVal) (hrdPos : 0 < rdVal)
    (hdrn : BigInt.Denotes st5 rn rnVal) (hdrd : BigInt.Denotes st5 rd rdVal)
    (h3Inv : ∃ X3 : FmpzMpolyQ,
      X3.num.nvars = X0.num.nvars ∧ mpolyQIsCanonical X3 ∧ X3.num.terms ≠ [] ∧
      Rel X3 X0 ∧
      (∀ t ∈ X3.num.terms, rnVal ∣ t.coeff) ∧ (∀ t ∈ X3.den.terms, rdVal ∣ t.coeff) ∧
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆ FlintArenaAt arena ar ⋆
       WithDom (FmpzMpolyAtCap st5 xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) X3.den alD) dD ⋆ R) m6)
    (hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF) :
    wp Γ Q X (qcPhase45Expr ctx xPtr arena pool (BitVec.ofNat 64 X0.num.nvars) rn rd) m6 := by
  have hnvNat : (BitVec.ofNat 64 X0.num.nvars).toNat = X0.num.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hp48 : xPtr + 40#64 + 8#64 = xPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
  have hp56 : xPtr + 40#64 + 16#64 = xPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hp64 : xPtr + 40#64 + 24#64 = xPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [qcPhase45Expr, qcAfterPhase2, qcEThen, qcEElse, qcEGrp0Body, qcEGrp0Entry,
    qcEGrp2Body, qcECall64, qcELoad64, qcELet0, fmpz_mpoly_q_canonicalise,
    fmpz_mpoly_q_canonicalise_body, Blocks.get]
  rcases h3Inv with ⟨X3, hX3nv, hX3can, hX3ne, hX3eq, hdvdN3, hdvdD3, hm6⟩
  wp_unfold
  have hX3AtD := sep_mono (M := m6) (P := WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) X3.den alD) dD)
    (P' := FmpzMpolyAt st5 (xPtr + 40#64) X3.den) (fun _ hw => fmpzMpolyAtCap_to_at hw.1)
    (by framecalc using hm6)
  -- `if (fmpz_mpoly_is_one(pool, &x->den) != 0ULL) return 1ULL;`
  refine wp_call_spec hIsOne ?_; dsimp only [vals, Arg.val, lift2]
  refine ⟨st5, X3.den, _, hwf5, by framecalc using hX3AtD, ?_⟩
  fbranch hdenOne hdenNotOne
  · exact hOkNow st5 ar X3 alN alD dN dD m6 hwf5 hExt05 hwfAr (ArenaState.Extends.refl ar)
      hX3can hX3eq (ArenaState.Conserves.refl ar _) hm6
  -- `if (x->den.length == 1ULL && (nv == 0ULL || mpoly_exp_is_zero(x->den.exps, nv) != 0ULL))
  -- return 1ULL;`
  ·
    obtain ⟨_, eD3, _, _, eTailD3, _, hu32D3, _, hlenD3, halD3, hltD3, _, _, _, _, hflD3⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
        (by framecalc using hm6 : (WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) X3.den alD) dD ⋆
              _) m6))
    have hldLenD3 : loadVal m6 i64 (xPtr + 56#64) =
        some (BitVec.ofNat 64 X3.den.terms.length) := by
      rw [← hp56]; exact loadVal_cell64 (by framecalc using hflD3)
    refine wp_join0 (fun m7 => m7 = m6)
      (fun _ m7 hm7 => ?_) (fun Jce hJce => ?_)
    · rcases hm7.symm with rfl; wp_unfold
      -- Phase 5: Scratch mark/release frame (`saved_top = arena->top`)
      have hldTop : loadVal m6 i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
        loadVal_cell64 (by unfold FlintArenaAt at hm6; framecalc using hm6)
      have hmFrm := arena_enter_frame (by framecalc using hm6 : (FlintArenaAt arena ar ⋆ _) m6)
      have hwfClr : ar.clearRetired.Wf := ArenaState.Wf.clearRetired hwfAr
      obtain ⟨_, _, _, _, _, _, _, _, hlenN3, halN3, hltN3, _, _, _, _, hflN3⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by framecalc using hm6 : (WithDom (FmpzMpolyAtCap st5 xPtr X3.num alN) dN ⋆ _) m6))
      have hN3LenNat : (BitVec.ofNat 64 X3.num.terms.length).toNat = X3.num.terms.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hD3LenNat : (BitVec.ofNat 64 X3.den.terms.length).toNat = X3.den.terms.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hldLenN3 : loadVal m6 i64 (xPtr + 16#64) = some (BitVec.ofNat 64 X3.num.terms.length) :=
        loadVal_cell64 (by framecalc using hflN3)
      have hSumLen :
        (BitVec.ofNat 64 X3.num.terms.length + BitVec.ofNat 64 X3.den.terms.length).toNat =
          X3.num.terms.length + X3.den.terms.length := by
        rw [BitVec.toNat_add, hN3LenNat, hD3LenNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨BitVec.ofNat 64 ar.top, hldTop, BitVec.ofNat 64 X3.num.terms.length, hldLenN3, ?_⟩
      refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
      refine fmpzMpolyAllocTempSpec_opt hwfClr (by framecalc using hmFrm)
        fun pn ar1 dPn alPn m7 hwf1 hExt01 hCons01 hm7a => ?_
      rw [hnvNat] at hm7a
      have hldLenD7 : loadVal m7 i64 (xPtr + 56#64) =
          some (BitVec.ofNat 64 X3.den.terms.length) := by
        rw [← hp56]; exact q_canon_load_mpoly_len (by framecalc using hm7a)
      refine ⟨BitVec.ofNat 64 X3.den.terms.length, hldLenD7, ?_⟩
      refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
      refine fmpzMpolyAllocTempSpec_opt hwf1 (by framecalc using hm7a)
        fun pd ar2 dPd alPd m8 hwf2 hExt12 hCons12 hm8 => ?_
      rw [hnvNat] at hm8
      have hExt02 := ArenaState.Extends.trans hExt01 hExt12
      have hCons02 : ar.clearRetired.Conserves ar2 (fun _ => False) (fun k => dPd k ∨ dPn k) :=
        arena_conserves_add_temp hExt01 hExt12 hwf2 hCons01 hCons12
      have hldLenN8 : loadVal m8 i64 (xPtr + 16#64) =
          some (BitVec.ofNat 64 X3.num.terms.length) :=
        q_canon_load_mpoly_len (by framecalc using hm8)
      have hldLenD8 : loadVal m8 i64 (xPtr + 56#64) =
          some (BitVec.ofNat 64 X3.den.terms.length) := by
        rw [← hp56]; exact q_canon_load_mpoly_len (by framecalc using hm8)
      refine ⟨BitVec.ofNat 64 X3.num.terms.length, hldLenN8,
        BitVec.ofNat 64 X3.den.terms.length, hldLenD8, ?_⟩
      refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
      refine fmpzMpolyAllocTempSpec_opt hwf2 (by framecalc using hm8)
        fun qPtr ar3 dQ alQ m9 hwf3 hExt23 hCons23 hm9 => ?_
      rw [hnvNat] at hm9
      have hExt03 := ArenaState.Extends.trans hExt02 hExt23
      have hCons03 : ar.clearRetired.Conserves ar3 (fun _ => False) (fun k =>
        dQ k ∨ dPd k ∨ dPn k) :=
        arena_conserves_add_temp hExt02 hExt23 hwf3 hCons02 hCons23
      have hRewFail := fun stF arF' dDead alNF alDF mF h1 h2 h3 h4 h5 h6 =>
        q_canon_rew_fail (Q := Q) (ctx := ctx) (pool := pool) (arena := arena) (xPtr := xPtr)
          (st := st) (stF := stF) (ar := ar) (arF' := arF') (dDead := dDead) (alNF := alNF)
          (alDF := alDF) (dN := dN) (dD := dD) (R := R) (mF := mF) hwfAr h1 h2 h3 h4 h5 h6 hFailNow
      have hRewOk := fun stF arF' dDead XF mF h1 h2 h3 h4 h5 h6 h7 h8 =>
        q_canon_rew_ok_rel (Rel := Rel) (Q := Q) (ctx := ctx) (pool := pool) (arena := arena)
          (xPtr := xPtr) (st := st) (stF := stF) (ar := ar) (arF' := arF') (dDead := dDead)
          (X0 := X0) (XF := XF) (alN := alN) (alD := alD) (dN := dN) (dD := dD) (R := R)
          (mF := mF) hwfAr h1 h2 h3 h4 h5 h6 h7 h8 hOkNow
      -- Join for init failures (L1202-1208)
      refine wp_join0 (fun mF =>
          ∃ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop),
            stF.Wf ∧ st.Extends stF ∧ arF'.Wf ∧ ar.clearRetired.Extends arF' ∧
            ar.clearRetired.Conserves arF' (fun _ => False) dDead ∧
            (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
             WithDom (FmpzMpolySlotCap xPtr alN) dN ⋆
             WithDom (FmpzMpolySlotCap (xPtr + 40#64) alD) dD ⋆ R) mF)
        (fun _ mF ⟨stF, arF', dDead, h1, h2, h3, h4, h5, hmF⟩ => by
          wp_unfold; exact hRewFail stF arF' dDead alN alD mF h1 h2 h3 h4 h5 hmF)
        (fun Jif hJif => ?_)
      have hToJif9 : Jif () m9 := by
        have h6 := q_canon_p45_opt3_retire (m := m9) (p1 := pn) (p2 := pd) (p3 := qPtr)
          (P1 := FmpzMpolySlotCapNv pn X0.num.nvars alPn)
          (P2 := FmpzMpolySlotCapNv pd X0.num.nvars alPd)
          (P3 := FmpzMpolySlotCapNv qPtr X0.num.nvars alQ)
          (d1 := dPn) (d2 := dPd) (d3 := dQ) (st5 := st5) (xPtr := xPtr) (N := X3.num)
          (D := X3.den) (alN := alN) (alD := alD) (dN := dN) (dD := dD) (by framecalc using hm9)
        exact hJif m9 ⟨st5, ar3, _, hwf5, hExt05, hwf3, hExt03, hCons03, by framecalc using h6⟩
      fbranch hpnZ hpnNz
      · exact hToJif9
      fbranch hpdZ hpdNz
      · exact hToJif9
      fbranch hqZ hqNz
      · exact hToJif9
      have hm9Live := q_canon_p45_opt3_unwrap (m := m9)
        (P1 := FmpzMpolySlotCapNv pn X0.num.nvars alPn)
        (P2 := FmpzMpolySlotCapNv pd X0.num.nvars alPd)
        (P3 := FmpzMpolySlotCapNv qPtr X0.num.nvars alQ)
        (d1 := dPn) (d2 := dPd) (d3 := dQ) hpnNz hpdNz hqNz (by framecalc using hm9)
      -- Copy x->num -> pn, x->den -> pd, divide by rn, rd
      have hNePnN : pn ≠ xPtr := fmpzMpolySlotCapNv_atCap_ne (m := m9) (by framecalc using hm9Live)
      have hPrePn := fmpzMpolyUnaryCapPre_disj_q hNePnN (by framecalc using hm9Live :
        (WithDom (FmpzMpolySlotCapNv pn X0.num.nvars alPn) dPn ⋆
          WithDom (FmpzMpolyAtCap st5 xPtr X3.num alN) dN ⋆ _) m9)
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st5, ar3, X3.num, X0.num.nvars, alPn, alN, dPn, dN, _, hwf5, hwf3,
            by framecalc using hPrePn, ?_⟩
      dsimp only; intro rcS1 ar4 alPn4 dPn4 m10 _ hwf4 hExt34 hCons34 _
      have hExt04 := ArenaState.Extends.trans hExt03 hExt34
      have hCons04 : ar.clearRetired.Conserves ar4 (fun _ => False) (fun k =>
        dQ k ∨ dPd k ∨ dPn4 k) := by
        have h1 : ar.clearRetired.Conserves ar3 (fun _ => False) (fun k =>
          dPn k ∨ (dQ k ∨ dPd k)) :=
          arena_conserves_iff (fun _ => by grind) hCons03
        exact arena_conserves_iff (fun _ => by grind)
          (arena_conserves_update_left hExt03 hExt34 hwf4 h1 hCons34)
      refine ⟨fun h1 hm10 => ?_, fun h0 hm10 => ?_⟩
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        have hm10a := fmpzMpolyUnaryCapPost_disj_q (m := m10) hNePnN (by framecalc using hm10)
        have hNePdD : pd ≠ xPtr + 40#64 :=
          fmpzMpolySlotCapNv_atCap_ne (m := m10) (by framecalc using hm10a)
        have hPrePd := fmpzMpolyUnaryCapPre_disj_q hNePdD (by framecalc using hm10a :
          (WithDom (FmpzMpolySlotCapNv pd X0.num.nvars alPd) dPd ⋆
            WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) X3.den alD) dD ⋆ _) m10)
        refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨st5, ar4, X3.den, X0.num.nvars, alPd, alD, dPd, dD, _, hwf5, hwf4,
              by framecalc using hPrePd, ?_⟩
        dsimp only; intro rcS2 ar5 alPd5 dPd5 m11 _ hwf5a hExt45 hCons45 _
        have hExt05a := ArenaState.Extends.trans hExt04 hExt45
        have hCons05a : ar.clearRetired.Conserves ar5 (fun _ => False) (fun k =>
          dQ k ∨ dPd5 k ∨ dPn4 k) := by
          have h1 : ar.clearRetired.Conserves ar4 (fun _ => False) (fun k =>
            dPd k ∨ (dQ k ∨ dPn4 k)) :=
            arena_conserves_iff (fun _ => by grind) hCons04
          exact arena_conserves_iff (fun _ => by grind)
            (arena_conserves_update_left hExt04 hExt45 hwf5a h1 hCons45)
        refine ⟨fun h1 hm11 => ?_, fun h0 hm11 => ?_⟩
        · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have hNePdD' : pd ≠ xPtr + 40 := hNePdD
          have hm11a := fmpzMpolyUnaryCapPost_disj_q (m := m11) hNePdD' (by framecalc using hm11)
          refine wp_call_spec hScDiv ?_; dsimp only [vals, Arg.val]
          refine ⟨st5, X3.num, rnVal, alPn4, dPn4, _, hwf5, hdrn, fun _ => hdvdN3,
            by framecalc using hm11a, ?_⟩
          dsimp only; intro rcD1 st6 m12 _ hwf6 hExt56
          have hExt06 := PoolState.Extends.trans hExt05 hExt56
          refine ⟨fun h1 _ hm12 => ?_, fun h0 hm12 => ?_⟩
          · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            have hPd12 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt56 ha)
              (by framecalc using hm12 : (WithDom (FmpzMpolyAtCap st5 pd X3.den alPd5) dPd5 ⋆
                    _) m12)
            refine wp_call_spec hScDiv ?_; dsimp only [vals, Arg.val]
            refine ⟨st6, X3.den, rdVal, alPd5, dPd5, _, hwf6, BigInt.Denotes.mono hExt56 hdrd,
              fun _ => hdvdD3, by framecalc using hPd12, ?_⟩
            dsimp only; intro rcD2 st7 m13 _ hwf7 hExt67
            have hExt07 := PoolState.Extends.trans hExt06 hExt67
            refine ⟨fun h1 _ hm13 => ?_, fun h0 hm13 => ?_⟩
            · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              have hExt57 := PoolState.Extends.trans hExt56 hExt67
              let PN := mpolyScalarDivSpec X3.num rnVal
              let PD := mpolyScalarDivSpec X3.den rdVal
              have hcanPN : mpolyIsCanonical PN :=
                mpolyScalarDiv_isCanonical hX3can.2.1 (by omega) hdvdN3
              have hcanPD : mpolyIsCanonical PD :=
                mpolyScalarDiv_isCanonical hX3can.2.2.1 (by omega) hdvdD3
              have hScN : mpolyScaleSpec rnVal PN = X3.num :=
                mpolyScale_scalarDiv_cancel hX3can.2.1 (by omega) hdvdN3
              have hScD : mpolyScaleSpec rdVal PD = X3.den :=
                mpolyScale_scalarDiv_cancel hX3can.2.2.1 (by omega) hdvdD3
              have hPN13 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt67 ha)
                (by framecalc using hm13 : (WithDom (FmpzMpolyAtCap st6 pn PN alPn4) dPn4 ⋆ _) m13)
              have hN13 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt57 ha)
                (by framecalc using hPN13 : (WithDom (FmpzMpolyAtCap st5 xPtr X3.num alN) dN ⋆
                      _) m13)
              have hD13 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt57 ha)
                (by framecalc using hN13 : (WithDom (FmpzMpolyAtCap st5 (xPtr +
                  40#64) X3.den alD) dD ⋆ _) m13)
              have hCtx13 := mpolyCtxPtrs_pack (m := m13) (by framecalc using hD13)
              have hQSl13 := withDom_mono_pred (fun _ hs => fmpzMpolySlotCapNv_to_slotCap hs)
                (by framecalc using hCtx13 : (WithDom
                      (FmpzMpolySlotCapNv qPtr X0.num.nvars alQ) dQ ⋆ _) m13)
              have hNeQPn : qPtr ≠ pn :=
                fmpzMpolySlotCapNv_atCap_ne (m := m13) (by framecalc using hD13)
              have hNeQPd : qPtr ≠ pd :=
                fmpzMpolySlotCapNv_atCap_ne (m := m13) (by framecalc using hD13)
              have hNePnPd : pn ≠ pd :=
                fmpzMpolyAtCap_withDom_disj_ne (m := m13) (by framecalc using hD13)
              -- Branch 5a: `if (fmpz_mpoly_divexact(ctx, q, pn, pd) != 0ULL)`
              have hDivPre1 :=
                fmpzMpolyBinCapPre_disj_q hNeQPn hNeQPd hNePnPd (by framecalc using hQSl13 :
                (WithDom (FmpzMpolySlotCap qPtr alQ) dQ ⋆
                  WithDom (FmpzMpolyAtCap st7 pn PN alPn4) dPn4 ⋆
                 WithDom (FmpzMpolyAtCap st7 pd PD alPd5) dPd5 ⋆ _) m13)
              refine wp_call_spec hDivexact ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, arena, st7, ar5, PN, PD, alQ, alPn4, alPd5, dQ, dPn4, dPd5, _,
                hwf7, hwf5a, by dsimp [PN, PD, mpolyScalarDivSpec]; exact hX3can.1,
                by framecalc using hDivPre1, ?_⟩
              dsimp only; intro rcDiv1 st8 ar6 alQ6 dQ6 m14 _ hwf8 hExt78 hwf6a hExt56a hCons56a
              have hExt08 := PoolState.Extends.trans hExt07 hExt78
              have hExt06a := ArenaState.Extends.trans hExt05a hExt56a
              have hCons06a : ar.clearRetired.Conserves ar6 (fun _ => False) (fun k =>
                dQ6 k ∨ dPd5 k ∨ dPn4 k) :=
                arena_conserves_update_left hExt05a hExt56a hwf6a hCons05a hCons56a
              refine ⟨fun h1 Q1 _ hQ1nv hMul1 hm14 => ?_, fun h0 hm14 => ?_⟩
              · -- Branch 5a succeeded (`Q1 * PD = PN`)!
                subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                exact hHooks.branch5a hwfSt hwfAr hX0nv hX0Dne hnvLt hX3nv hX3can hX3ne hrnPos
                  hrdPos hdrn hdrd hcanPN hcanPD rfl rfl hScN hScD hQ1nv hMul1 hX0NL hX0DL hX3eq
                  hwf8 hExt57 hExt78 hExt08 hwf6a hExt06a hCons06a hNeQPn hNeQPd hNePnPd
                  (by framecalc using hm14) hFailNow hOkNow hRewFail hRewOk
              -- Branch 5a returned 0 -> try Branch 5b: `if (fmpz_mpoly_divexact(ctx, q, pd, pn) !=
              -- 0ULL)`
              ·
                subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                have hm14p :=
                  fmpzMpolyBinCapFail_disj_q (m :=
                        m14) hNeQPn hNeQPd hNePnPd (by framecalc using hm14)
                have hm14a :=
                  mpolyCtxPtrs_unpack
                    (by framecalc using hm14p : (MpolyCtxPtrs ctx pool arena st8 ar6 ⋆ _) m14)
                have hN14 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt78 ha)
                  (by framecalc using hm14a : (WithDom (FmpzMpolyAtCap st7 xPtr X3.num alN) dN ⋆
                        _) m14)
                have hD14 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt78 ha)
                  (by framecalc using hN14 : (WithDom (FmpzMpolyAtCap st7 (xPtr +
                    40#64) X3.den alD) dD ⋆ _) m14)
                have hCtx14 := mpolyCtxPtrs_pack (m := m14) (by framecalc using hD14)
                have hDivPre2 :=
                  fmpzMpolyBinCapPre_disj_q hNeQPd hNeQPn hNePnPd.symm (by framecalc using hCtx14 :
                  (WithDom (FmpzMpolySlotCap qPtr alQ6) dQ6 ⋆
                    WithDom (FmpzMpolyAtCap st8 pd PD alPd5) dPd5 ⋆
                   WithDom (FmpzMpolyAtCap st8 pn PN alPn4) dPn4 ⋆ _) m14)
                refine wp_call_spec hDivexact ?_; dsimp only [vals, Arg.val]
                refine ⟨pool, arena, st8, ar6, PD, PN, alQ6, alPd5, alPn4, dQ6, dPd5, dPn4, _,
                  hwf8, hwf6a, by dsimp [PN, PD, mpolyScalarDivSpec]; exact hX3can.1.symm,
                  by framecalc using hDivPre2, ?_⟩
                dsimp only; intro rcDiv2 st9 ar7 alQ7 dQ7 m15 _ hwf9 hExt89 hwf7a hExt67a hCons67a
                have hExt09 := PoolState.Extends.trans hExt08 hExt89
                have hExt07a := ArenaState.Extends.trans hExt06a hExt67a
                have hCons07a : ar.clearRetired.Conserves ar7 (fun _ => False) (fun k =>
                  dQ7 k ∨ dPd5 k ∨ dPn4 k) :=
                  arena_conserves_update_left hExt06a hExt67a hwf7a hCons06a hCons67a
                refine ⟨fun h1 Q2 _ hQ2nv hMul2 hm15 => ?_, fun h0 hm15 => ?_⟩
                · -- Branch 5b succeeded (`Q2 * PN = PD`)!
                  subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                  exact hHooks.branch5b hwfSt hwfAr hX0nv hX0Dne hnvLt hX3nv hX3can hX3ne hrnPos
                    hrdPos hdrn hdrd hcanPN hcanPD rfl rfl hScN hScD hQ2nv hMul2 hX0NL hX0DL hX3eq
                    hwf9 hExt57 hExt78 hExt89 hExt09 hwf7a hExt07a hCons07a hNeQPn hNeQPd hNePnPd
                    (by framecalc using hm15) hFailNow hOkNow hRewFail hRewOk
                -- Branch 5b returned 0 -> try Branch 5c (`if (nv == 1ULL)`) then fall-through
                -- rewind!
                ·
                  subst h0; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                  have hm15p :=
                    fmpzMpolyBinCapFail_disj_q (m :=
                          m15) hNeQPd hNeQPn hNePnPd.symm (by framecalc using hm15)
                  have hm15a :=
                    mpolyCtxPtrs_unpack
                      (by framecalc using hm15p : (MpolyCtxPtrs ctx pool arena st9 ar7 ⋆ _) m15)
                  have hN15 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt89 ha)
                    (by framecalc using hm15a : (WithDom (FmpzMpolyAtCap st8 xPtr X3.num alN) dN ⋆
                          _) m15)
                  have hD15 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt89 ha)
                    (by framecalc using hN15 : (WithDom (FmpzMpolyAtCap st8 (xPtr +
                      40#64) X3.den alD) dD ⋆ _) m15)
                  -- Retire pn, pd, q into dBase := dQ7 ∨ dPd5 ∨ dPn4 so both nv=1 and nv≠1 share
                  -- fall-through join!
                  have hmBase :=
                    memDom_merge3_wd
                      (by framecalc using hD15 : (WithDom (FmpzMpolySlotCap qPtr alQ7) dQ7 ⋆
                            WithDom (FmpzMpolyAtCap st9 pd PD alPd5) dPd5 ⋆
                              WithDom (FmpzMpolyAtCap st9 pn PN alPn4) dPn4 ⋆ _) m15)
                  let dBase : BitVec 64 → Prop := fun k => dQ7 k ∨ dPd5 k ∨ dPn4 k
                  -- Join for L1298 fall-through (`arena->top = saved_top; return 1ULL;`)
                  refine wp_join0 (fun mFall =>
                      ∃ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop),
                        stF.Wf ∧ st.Extends stF ∧ arF'.Wf ∧ ar.clearRetired.Extends arF' ∧
                        ar.clearRetired.Conserves arF' (fun _ => False) dDead ∧
                        (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
                         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
                         WithDom (FmpzMpolyAtCap stF xPtr X3.num alN) dN ⋆
                         WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) X3.den alD) dD ⋆ R) mFall)
                    (fun _ mFall ⟨stF, arF', dDead, h1, h2, h3, h4, h5, hmF⟩ => by
                      wp_unfold;
                      exact hRewOk stF arF' dDead X3 mFall h1 h2 h3 h4 hX3can hX3eq h5 hmF)
                    (fun Jft hJft => ?_)
                  exact q_canon_branch5c_wp hHooks.trans hHooks.neg hHooks.trans3 hHooks.factor
                    hAllocTemp hGcdUnivar hIsOne hDivexact hSet hIsNeg hNeg (ctx := ctx)
                    (pool := pool) (arena := arena) (xPtr := xPtr) (alN := alN) (alD := alD)
                    (dN := dN) (dD := dD) (R := R) (m15 := m15) hwfAr hX0nv hnvLt hX3nv hX3can
                    hX3ne hX0NL hX0DL hX3eq hwf9 hExt09 hwf7a hExt07a hCons07a
                    (by framecalc using hmBase) hJft hFailNow hOkNow hRewOk
            · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              have h7 := q_canon_p45_retire3_fail (m := m13) (st5 := st5) (xPtr := xPtr)
                (N := X3.num) (D := X3.den) (alN := alN) (alD := alD) (dN := dN) (dD := dD)
                (P1 := FmpzMpolySlotCapNv qPtr X0.num.nvars alQ)
                (P2 := FmpzMpolySlotCapNv pd X3.den.nvars alPd5)
                (P3 := FmpzMpolyAtCap st6 pn _ alPn4) (d1 := dQ) (d2 := dPd5) (d3 := dPn4)
                (by framecalc using hm13)
              exact hJif m13 ⟨st7, ar5, _, hwf7, hExt07, hwf5a, hExt05a, hCons05a,
                by framecalc using h7⟩
          · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have h7 := q_canon_p45_retire3_fail (m := m12) (st5 := st5) (xPtr := xPtr)
              (N := X3.num) (D := X3.den) (alN := alN) (alD := alD) (dN := dN) (dD := dD)
              (P1 := FmpzMpolySlotCapNv qPtr X0.num.nvars alQ)
              (P2 := FmpzMpolyAtCap st5 pd X3.den alPd5)
              (P3 := FmpzMpolySlotCapNv pn X3.num.nvars alPn4) (d1 := dQ) (d2 := dPd5) (d3 := dPn4)
              (by framecalc using hm12)
            exact hJif m12 ⟨st6, ar5, _, hwf6, hExt06, hwf5a, hExt05a, hCons05a,
              by framecalc using h7⟩
        · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hNePdD' : pd ≠ xPtr + 40 := hNePdD
          have hm11a := fmpzMpolyUnaryCapFail_disj_q (m := m11) hNePdD' (by framecalc using hm11)
          have h7 := q_canon_p45_retire3_fail (m := m11) (st5 := st5) (xPtr := xPtr)
            (N := X3.num) (D := X3.den) (alN := alN) (alD := alD) (dN := dN) (dD := dD)
            (P1 := FmpzMpolySlotCapNv qPtr X0.num.nvars alQ)
            (P2 := FmpzMpolySlotCap pd alPd5) (P3 := FmpzMpolyAtCap st5 pn X3.num alPn4)
            (d1 := dQ) (d2 := dPd5) (d3 := dPn4) (by framecalc using hm11a)
          exact hJif m11 ⟨st5, ar5, _, hwf5, hExt05, hwf5a, hExt05a, hCons05a,
            by framecalc using h7⟩
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have hm10a := fmpzMpolyUnaryCapFail_disj_q (m := m10) hNePnN (by framecalc using hm10)
        have h7 := q_canon_p45_retire3_fail (m := m10) (st5 := st5) (xPtr := xPtr)
          (N := X3.num) (D := X3.den) (alN := alN) (alD := alD) (dN := dN) (dD := dD)
          (P1 := FmpzMpolySlotCapNv qPtr X0.num.nvars alQ)
          (P2 := FmpzMpolySlotCapNv pd X0.num.nvars alPd) (P3 := FmpzMpolySlotCap pn alPn4)
          (d1 := dQ) (d2 := dPd) (d3 := dPn4) (by framecalc using hm10a)
        exact hJif m10 ⟨st5, ar4, _, hwf5, hExt05, hwf4, hExt04, hCons04,
          by framecalc using h7⟩
    · refine ⟨BitVec.ofNat 64 X3.den.terms.length, hldLenD3, ?_⟩
      fbranch hdLen1 hdLenNe1
      · fbranch hnvZ hnvNz
        · exact hOkNow st5 ar X3 alN alD dN dD m6 hwf5 hExt05 hwfAr
            (ArenaState.Extends.refl ar) hX3can hX3eq (ArenaState.Conserves.refl ar _) hm6
        · have hldED3 : loadVal m6 i64 (xPtr + 48#64) = some eD3 := by
            rw [← hp48]; exact loadVal_cell64 (by framecalc using hflD3)
          rcases hD3H : X3.den.terms with _ | ⟨d30, d3Rest⟩
          · exact absurd hD3H hX3can.2.2.2.1
          have hd30Len : d30.exp.length = X0.num.nvars :=
            (hX3can.2.2.1.1 d30 (by rw [hD3H]; exact List.mem_cons_self ..)).2.trans
              (hX3can.1.symm.trans hX3nv)
          have hEncD3 : mpolyEncodeExps X3.den.terms =
              d30.exp.map (BitVec.ofNat 32) ++ mpolyEncodeExps d3Rest := by
            rw [hD3H]; simp [mpolyEncodeExps]
          have hspD3 := array32_slice_focus (a := eD3)
            (xs := mpolyEncodeExps X3.den.terms ++ eTailD3) (off := 0) (len := X0.num.nvars)
            (by
              rw [List.length_append, hEncD3, List.length_append, List.length_map, hd30Len]
              omega)
          simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, List.take_zero,
                List.drop_zero] at hspD3
          rw [array_nil (t := i32), emp_sep] at hspD3
          have hmD3F := hflD3; rw [hspD3] at hmD3F
          refine ⟨eD3, hldED3, ?_⟩
          refine wp_call_spec hExpZeroQ ?_; dsimp only [vals, Arg.val]
          refine ⟨(mpolyEncodeExps X3.den.terms ++ eTailD3).take X0.num.nvars, _,
            by rw [List.length_take_of_le (by
                rw [List.length_append, hEncD3, List.length_append, List.length_map, hd30Len];
                omega), hnvNat],
            by framecalc using hmD3F, ?_⟩
          fbranch hezNz hezZ
          · exact hOkNow st5 ar X3 alN alD dN dD m6 hwf5 hExt05 hwfAr
              (ArenaState.Extends.refl ar) hX3can hX3eq (ArenaState.Conserves.refl ar _) hm6
          · exact hJce m6 rfl
      · exact hJce m6 rfl

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 4096 in
/-- Relation-parametric `MpolyCtxPtrs` WP proof for `fmpz_mpoly_q_canonicalise(ctx, x) -> {0, 1}`
supporting both `mpolyQEquiv` and pole-preserving `CComplex` evaluation relations. -/
theorem fmpz_mpoly_q_canonicalise_rel_wp (Γ : Env)
    (Rel : FmpzMpolyQ → FmpzMpolyQ → Prop) (hHooks : QCanonRelHooks Γ Rel)
    (hOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    (hContent : Γ.Has "fmpz_mpoly_content" fmpzMpolyContentSpec)
    (hGcdBi : Γ.Has "bi_gcd" biGcdOomSpec)
    (hScDiv : Γ.Has "fmpz_mpoly_scalar_divexact_fmpz" fmpzMpolyScalarDivexactFmpzSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneSpec)
    (hExpZeroQ : Γ.Has "mpoly_exp_is_zero" mpolyExpIsZeroSpec)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hDivexact : Γ.Has "fmpz_mpoly_divexact" fmpzMpolyDivexactSpec)
    (hGcdUnivar : Γ.Has "fmpz_mpoly_gcd_univar" fmpzMpolyGcdUnivarSpec) :
    ∀ (ctx xPtr : Val i64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
      (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (X0 : FmpzMpolyQ)
      (dX : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf → ar.Wf →
      (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolyQRawAt st xPtr X0) dX ⋆ R) m →
      (∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dX' : BitVec 64 → Prop)
        (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        ar'.Wf → ar.Extends ar' → ar.Conserves ar' dX dX' →
        (rc = 1#64 → ∀ X' : FmpzMpolyQ, Rel X' X0 →
          (MpolyCtxPtrs ctx pool arena st' ar' ⋆
           WithDom (FmpzMpolyQAt st' xPtr X') dX' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctx pool arena st' ar' ⋆
           WithDom (FmpzMpolyQSlot xPtr) dX' ⋆ R) m' → Q (0#64, ()) m')) →
      Func.wp Γ fmpz_mpoly_q_canonicalise.body (ctx, xPtr, ()) m Q X := by
  intro ctx xPtr m Q X pool arena st ar X0 dX R hwfSt hwfAr hm hQ
  have hUnpCtx :=
    mpolyCtxPtrs_unpack (by framecalc using hm : (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  obtain ⟨hX0nv, hX0Dne, hnvLt, _h4nvLt, alN, alD, dN, dD, hdXSp, hm0⟩ :=
    fmpzMpolyQRawAt_to_caps (by framecalc using hUnpCtx : (WithDom (FmpzMpolyQRawAt st xPtr X0) dX ⋆
          _) m)
  have hcanN0 : mpolyIsCanonical X0.num := by
    rcases sep_iff.mp (by framecalc using hm0 : (WithDom (FmpzMpolyAtCap st xPtr X0.num alN) dN ⋆
          _) m)
      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  have hcanD0 : mpolyIsCanonical X0.den := by
    rcases sep_iff.mp (by framecalc using hm0 : (WithDom (FmpzMpolyAtCap st (xPtr +
      40#64) X0.den alD) dD ⋆ _) m)
      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  have hX0NL : mpolyExpLenOk X0.num := fun t ht => (hcanN0.1 t ht).2
  have hX0DL : mpolyExpLenOk X0.den := fun t ht => (hcanD0.1 t ht).2
  have hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF :=
    fun stF arF alNF alDF dNF dDF mF h1 h2 h3 h4 h5 h6 =>
      q_canon_fail_now hdXSp h1 h2 h3 h4 h5 h6
        (fun dX' hCons => (hQ 0#64 stF arF dX' mF (Or.inl rfl) h1 h2 h3 h4 hCons).2 rfl)
  have hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → Rel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF :=
    fun stF arF XF alNF alDF dNF dDF mF h1 h2 h3 h4 h5 h6 h7 h8 =>
      q_canon_ok_now hdXSp h1 h2 h3 h4 h5 h7 h8
        (fun dX' hCons => (hQ 1#64 stF arF dX' mF (Or.inr rfl) h1 h2 h3 h4 hCons).1 rfl XF h6)
  obtain ⟨_, _, _, _, _, _, _, _, hlenN0, halN0, hltN0, _, _, _, _, hflN0⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (by framecalc using hm0 : (WithDom (FmpzMpolyAtCap st xPtr X0.num alN) dN ⋆ _) m))
  obtain ⟨cD0, _, hsD0, cTailD0, _, _, _, _, hlenD0, halD0, hltD0, _, _, hdenD0, _, hflD0⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (by framecalc using hm0 : (WithDom (FmpzMpolyAtCap st (xPtr + 40#64) X0.den alD) dD ⋆ _) m))
  have hnvNat : (BitVec.ofNat 64 X0.num.nvars).toNat = X0.num.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hN0LenNat : (BitVec.ofNat 64 X0.num.terms.length).toNat = X0.num.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hD0LenNz : BitVec.ofNat 64 X0.den.terms.length ≠ 0#64 := by
    intro h; have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
    exact hX0Dne (List.eq_nil_of_length_eq_zero h1)
  have hp48 : xPtr + 40#64 + 8#64 = xPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
  have hp56 : xPtr + 40#64 + 16#64 = xPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hp64 : xPtr + 40#64 + 24#64 = xPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hp72 : xPtr + 40#64 + 32#64 = xPtr + 72#64 := by rw [BitVec.add_assoc]; rfl
  have hldLenD0 : loadVal m i64 (xPtr + 56#64) = some (BitVec.ofNat 64 X0.den.terms.length) := by
    rw [← hp56]; exact loadVal_cell64 (by framecalc using hflD0)
  have hldNvN0 : loadVal m i64 (xPtr + 32#64) = some (BitVec.ofNat 64 X0.num.nvars) :=
    loadVal_cell64 (by framecalc using hflN0)
  have hldNvD0 : loadVal m i64 (xPtr + 72#64) = some (BitVec.ofNat 64 X0.num.nvars) := by
    rw [← hp72]; rw [← hX0nv] at hflD0; exact loadVal_cell64 (by framecalc using hflD0)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (by framecalc using hm0)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hm0)
  have hldLenN0 : loadVal m i64 (xPtr + 16#64) = some (BitVec.ofNat 64 X0.num.terms.length) :=
    loadVal_cell64 (by framecalc using hflN0)
  dsimp only [Func.wp, fmpz_mpoly_q_canonicalise, fmpz_mpoly_q_canonicalise_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 X0.den.terms.length, hldLenD0, fun h => absurd h hD0LenNz, fun _ =>
    ⟨BitVec.ofNat 64 X0.num.nvars, hldNvN0, BitVec.ofNat 64 X0.num.nvars, hldNvD0,
     fun h => absurd rfl h, fun _ =>
    ⟨arena, hldAr, pool, hldPool, BitVec.ofNat 64 X0.num.nvars, hldNvN0,
     BitVec.ofNat 64 X0.num.terms.length, hldLenN0, ?_⟩⟩⟩
  -- Phase 0: if (x->num.length == 0ULL) return fmpz_mpoly_one(arena, &x->den)
  fbranch hnumZ hnumNz
  · have hN0Nil : X0.num.terms = [] := List.eq_nil_of_length_eq_zero (by
      have h1 := congrArg BitVec.toNat hnumZ; rw [hN0LenNat] at h1; exact h1)
    have hN0Eq : X0.num = mpolyZero X0.num.nvars := by
      cases h : X0.num; simp only [h] at hN0Nil; subst hN0Nil; rfl
    have hDSl := withDom_mono_pred (fun _ ha => by
        have h := fmpzMpolyAtCap_to_slotCapNv ha; rwa [← hX0nv] at h)
      (by framecalc using hm0 : (WithDom (FmpzMpolyAtCap st (xPtr + 40#64) X0.den alD) dD ⋆ _) m)
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, X0.num.nvars, alD, dD, _, hwfSt, hwfAr, by framecalc using hDSl, ?_⟩
    dsimp only; intro rcO arO alDO dDO mO _ hwfArO hExtArO hConsO _
    have hConsPair : ar.Conserves arO (fun k => dN k ∨ dD k) (fun k => dN k ∨ dDO k) :=
      arena_conserves_pair_right hConsO
    refine ⟨fun h1 hmO => ?_, fun h0 hmO => ?_⟩
    · subst h1
      exact hOkNow st arO ⟨mpolyZero X0.num.nvars, mpolyOne X0.num.nvars⟩ alN alDO dN dDO mO
        hwfSt (PoolState.Extends.refl st) hwfArO hExtArO (mpolyQIsCanonical_zero X0.num.nvars)
        (hHooks.zero X0 hX0nv hcanD0 hN0Nil) hConsPair
          (by rw [hN0Eq] at hmO; framecalc using hmO)
    · subst h0
      have hN1 :=
        fmpzMpolyAtCap_to_slotCap_wd
          (by framecalc using hmO : (WithDom (FmpzMpolyAtCap st xPtr X0.num alN) dN ⋆ _) mO)
      have hD1 := withDom_mono_pred (fun _ hs => fmpzMpolySlotCapNv_to_slotCap hs)
        (by framecalc using hN1 : (WithDom (FmpzMpolySlotCapNv (xPtr +
              40#64) X0.num.nvars alDO) dDO ⋆ _) mO)
      exact hFailNow st arO alN alDO dN dDO mO hwfSt (PoolState.Extends.refl st)
        hwfArO hExtArO hConsPair (by framecalc using hD1)
  · -- Phase 1: Sign normalization (`if (bi_is_neg(pool, x->den.coeffs[0ULL]) != 0ULL)`)
    have hX0Nne : X0.num.terms ≠ [] := fun h => hnumNz (by rw [h]; rfl)
    rcases hD0Head : X0.den.terms with _ | ⟨d0, dRest⟩
    · exact absurd hD0Head hX0Dne
    have hldCD0 : loadVal m i64 (xPtr + 40#64) = some cD0 :=
      loadVal_cell64 (by framecalc using hflD0)
    have hldD00 : loadVal m i64 (cD0 + 0#64 * 8#64) =
      some (hsD0[0]'(by rw [hlenD0, hD0Head]; simp)) := by
      have h := array64_load_idx_mp (m := m) (a := cD0) (xs := hsD0 ++ cTailD0) (i := 0#64)
        (by rw [List.length_append, hlenD0, hD0Head]; simp; omega) (by framecalc using hflD0)
      simp only [BitVec.toNat_ofNat, Nat.zero_mod,
        List.getElem_append_left (by rw [hlenD0, hD0Head]; simp : 0 < hsD0.length)] at h; exact h
    have hdD00 : BigInt.Denotes st (hsD0[0]'(by rw [hlenD0, hD0Head]; simp)) d0.coeff := by
      have h :=
        BigIntListDenotes.getElem hdenD0 0 (by rw [hlenD0, hD0Head]; simp) (by simp [hD0Head])
      simpa [hD0Head, List.getElem_map] using h
    refine wp_join0 (fun m1 =>
        ∃ (st1 : PoolState) (X1 : FmpzMpolyQ),
          st1.Wf ∧ st.Extends st1 ∧ X1.num.nvars = X0.num.nvars ∧
          mpolyQIsCanonical X1 ∧ X1.num.terms ≠ [] ∧ Rel X1 X0 ∧
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
            FlintArenaAt arena ar ⋆
           WithDom (FmpzMpolyAtCap st1 xPtr X1.num alN) dN ⋆
           WithDom (FmpzMpolyAtCap st1 (xPtr + 40#64) X1.den alD) dD ⋆ R) m1)
      (fun _ m1 h1Inv => ?_)
      (fun J1 hJ1 => ?_)
    · -- Phase 2: Content GCD cancellation (cn, cd, cg, rn, rd)
      rcases h1Inv with ⟨st1, X1, hwf1, hExt1, hX1nv, hX1can, hX1ne, hX1eq, hm1⟩
      wp_unfold
      refine wp_call_spec hContent ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, X1.num, alN, dN, _, hwf1, by framecalc using hm1, ?_⟩
      dsimp only; intro cn st2 m2 hwf2 hExt12 hcnRes hm2
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      have hD2 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt12 ha)
        (by framecalc using hm2 : (WithDom (FmpzMpolyAtCap st1 (xPtr + 40#64) X1.den alD) dD ⋆
              _) m2)
      refine wp_call_spec hContent ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨st2, X1.den, alD, dD, _, hwf2, by framecalc using hD2, ?_⟩
      dsimp only; intro cd st3 m3 hwf3 hExt23 hcdRes hm3
      have hExt03 := PoolState.Extends.trans hExt02 hExt23
      have hN3 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt23 ha)
        (by framecalc using hm3 : (WithDom (FmpzMpolyAtCap st2 xPtr X1.num alN) dN ⋆ _) m3)
      have hFailCo : Q (0#64, ()) m3 :=
        hFailNow st3 ar alN alD dN dD m3 hwf3 hExt03 hwfAr (ArenaState.Extends.refl ar)
          (ArenaState.Conserves.refl ar _)
          (q_canon_caps_to_slots_ctx (P := X1.num) (Q := X1.den) (by framecalc using hN3))
      fbranch hcn0 hcnNz
      · exact hFailCo
      fbranch hcd0 hcdNz
      · exact hFailCo
      have hdcn : BigInt.Denotes st3 cn (mpolyContentSpec X1.num : Int) :=
        BigInt.Denotes.mono hExt23 (hcnRes.elim (fun h => absurd h hcnNz) id)
      have hdcd : BigInt.Denotes st3 cd (mpolyContentSpec X1.den : Int) :=
        hcdRes.elim (fun h => absurd h hcdNz) id
      have hcnPos : 0 < mpolyContentSpec X1.num := mpolyContent_pos_of_ne_nil hX1can.2.1 hX1ne
      have hcdPos : 0 < mpolyContentSpec X1.den :=
        mpolyContent_pos_of_ne_nil hX1can.2.2.1 hX1can.2.2.2.1
      refine wp_call_spec hGcdBi ?_; dsimp only [vals, Arg.val]
      refine ⟨st3, (mpolyContentSpec X1.num : Int), (mpolyContentSpec X1.den : Int), _,
        hwf3, hdcn, hdcd, by framecalc using hN3, ?_⟩
      dsimp only; intro cg st4 m4 hwf4 hExt34 hcgRes hm4
      have hExt04 := PoolState.Extends.trans hExt03 hExt34
      have hN4 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt34 ha)
        (by framecalc using hm4 : (WithDom (FmpzMpolyAtCap st3 xPtr X1.num alN) dN ⋆ _) m4)
      have hD4 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt34 ha)
        (by framecalc using hN4 : (WithDom (FmpzMpolyAtCap st3 (xPtr + 40#64) X1.den alD) dD ⋆
              _) m4)
      fbranch hcg0 hcgNz
      · exact hFailNow st4 ar alN alD dN dD m4 hwf4 hExt04 hwfAr (ArenaState.Extends.refl ar)
          (ArenaState.Conserves.refl ar _)
          (q_canon_caps_to_slots_ctx (P := X1.num) (Q := X1.den) (by framecalc using hD4))
      · let cgNat := Nat.gcd (mpolyContentSpec X1.num) (mpolyContentSpec X1.den)
        have hdcg : BigInt.Denotes st4 cg (cgNat : Int) := by
          have h := hcgRes.elim (fun h => absurd h hcgNz) id
          simpa [cgNat] using h
        have hcgPos : 0 < cgNat := Nat.gcd_pos_of_pos_left _ hcnPos
        -- Join after `if (cg != BI_ONE)`
        fjoin_vars (inv := fun rn rd m5 =>
          ∃ (st5 : PoolState) (X2 : FmpzMpolyQ) (rnVal rdVal : Int),
            st5.Wf ∧ st.Extends st5 ∧ X2.num.nvars = X0.num.nvars ∧
            mpolyQIsCanonical X2 ∧ X2.num.terms ≠ [] ∧ Rel X2 X0 ∧
            0 < rnVal ∧ 0 < rdVal ∧ BigInt.Denotes st5 rn rnVal ∧ BigInt.Denotes st5 rd rdVal ∧
            (∀ t ∈ X2.num.terms, rnVal ∣ t.coeff) ∧ (∀ t ∈ X2.den.terms, rdVal ∣ t.coeff) ∧
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆
              FlintArenaAt arena ar ⋆
             WithDom (FmpzMpolyAtCap st5 xPtr X2.num alN) dN ⋆
             WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) X2.den alD) dD ⋆ R) m5)
        · rintro ⟨st5, X2, rnVal, rdVal, hwf5, hExt05, hX2nv, hX2can, hX2ne, hX2eq,
            hrnPos, hrdPos, hdrn, hdrd, hdvdN2, hdvdD2, hm5⟩
          -- Phase 3: Common monomial shift (`if (nv > 0ULL) { ... }`)
          refine wp_join0 (fun m6 =>
              ∃ X3 : FmpzMpolyQ,
                X3.num.nvars = X0.num.nvars ∧ mpolyQIsCanonical X3 ∧ X3.num.terms ≠ [] ∧
                Rel X3 X0 ∧
                (∀ t ∈ X3.num.terms, rnVal ∣ t.coeff) ∧ (∀ t ∈ X3.den.terms, rdVal ∣ t.coeff) ∧
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆
                  FlintArenaAt arena ar ⋆
                 WithDom (FmpzMpolyAtCap st5 xPtr X3.num alN) dN ⋆
                 WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) X3.den alD) dD ⋆ R) m6)
            (fun _ m6 h3Inv => ?_)
            (fun Jsh hJsh => ?_)
          · simp only [Blocks.get]
            exact q_canon_phase45_wp hHooks hIsNeg hNeg hScDiv hIsOne hExpZeroQ hAllocTemp hSet
              hDivexact hGcdUnivar hwfSt hwfAr hX0nv hX0Dne hnvLt hX0NL hX0DL hwf5 hExt05 hrnPos
              hrdPos hdrn hdrd h3Inv hFailNow hOkNow
          · exact hHooks.phase3 hX0nv hnvLt hX0NL hX0DL hX2nv hX2can hX2ne hX2eq
              hdvdN2 hdvdD2 hm5 hJsh
        · -- Evaluate `if (cg != BI_ONE)`
          fbranch hcgNe1 hcgEq1
          · have hdvdCN : (cgNat : Int) ∣ (mpolyContentSpec X1.num : Int) :=
              Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
            have hdvdCD : (cgNat : Int) ∣ (mpolyContentSpec X1.den : Int) :=
              Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
            have hdvdN1 : ∀ t ∈ X1.num.terms, (cgNat : Int) ∣ t.coeff :=
              fun t ht => Int.dvd_trans hdvdCN (mpolyContent_dvd ht)
            have hdvdD1 : ∀ t ∈ X1.den.terms, (cgNat : Int) ∣ t.coeff :=
              fun t ht => Int.dvd_trans hdvdCD (mpolyContent_dvd ht)
            obtain ⟨hCan2, hNe2, _hEq21, hdvdN2, hdvdD2⟩ := mpolyQCanon_div_step hX1can hX1ne
              (by omega) hdvdN1 hdvdD1 hdvdCN hdvdCD
            refine wp_call_spec hScDiv ?_; dsimp only [vals, Arg.val]
            refine ⟨st4, X1.num, (cgNat : Int), alN, dN, _, hwf4, hdcg, fun _ => hdvdN1,
              by framecalc using hD4, ?_⟩
            dsimp only; intro rc1 st5 m5 _ hwf5 hExt45
            have hExt05 := PoolState.Extends.trans hExt04 hExt45
            refine ⟨fun h1 _ hm5 => ?_, fun h0 hm5 => ?_⟩
            · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              have hD5 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt45 ha)
                (by framecalc using hm5 : (WithDom (FmpzMpolyAtCap st4 (xPtr +
                  40#64) X1.den alD) dD ⋆ _) m5)
              refine wp_call_spec hScDiv ?_; dsimp only [vals, Arg.val, lift2]
              refine ⟨st5, X1.den, (cgNat : Int), alD, dD, _, hwf5, BigInt.Denotes.mono hExt45 hdcg,
                fun _ => hdvdD1, by framecalc using hD5, ?_⟩
              dsimp only; intro rc2 st6 m6 _ hwf6 hExt56
              have hExt06 := PoolState.Extends.trans hExt05 hExt56
              refine ⟨fun h1 _ hm6 => ?_, fun h0 hm6 => ?_⟩
              · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                have hN6 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt56 ha)
                  (by framecalc using hm6 : (WithDom
                        (FmpzMpolyAtCap st5 xPtr (mpolyScalarDivSpec X1.num cgNat) alN) dN ⋆ _) m6)
                have hOpt0 := sep_mono (P' := optCell64 0#64 0#64)
                  (fun _ h =>
                    by unfold optCell64; simp only [↓reduceIte]; exact h) (sep_emp_intro_qc hN6)
                refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
                refine ⟨st6, (mpolyContentSpec X1.num : Int), (cgNat : Int), 0#64, _, hwf6,
                  BigInt.Denotes.mono
                    (PoolState.Extends.trans hExt34 (PoolState.Extends.trans hExt45 hExt56)) hdcn,
                  BigInt.Denotes.mono (PoolState.Extends.trans hExt45 hExt56) hdcg,
                  by framecalc using hOpt0, ?_⟩
                dsimp only; intro rn rh st7 m7 hwf7 hExt67 hrnRes hm7
                have hExt07 := PoolState.Extends.trans hExt06 hExt67
                have hN7 := withDom_mono_pred
                  (P' := FmpzMpolyAtCap st7 xPtr (mpolyScalarDivSpec X1.num cgNat) alN)
                  (fun _ ha => FmpzMpolyAtCap.mono hExt67 ha)
                  (by framecalc using hm7 : (WithDom
                        (FmpzMpolyAtCap st6 xPtr (mpolyScalarDivSpec X1.num cgNat) alN) dN ⋆ _) m7)
                have hD7 := withDom_mono_pred
                  (P' := FmpzMpolyAtCap st7 (xPtr + 40#64) (mpolyScalarDivSpec X1.den cgNat) alD)
                  (fun _ ha => FmpzMpolyAtCap.mono hExt67 ha)
                  (by framecalc using hN7 : (WithDom (FmpzMpolyAtCap st6 (xPtr +
                    40#64) (mpolyScalarDivSpec X1.den cgNat) alD) dD ⋆ _) m7)
                refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
                refine ⟨st7, (mpolyContentSpec X1.den : Int), (cgNat : Int), rh, _, hwf7,
                  BigInt.Denotes.mono
                    (PoolState.Extends.trans hExt34
                      (PoolState.Extends.trans hExt45
                        (PoolState.Extends.trans hExt56 hExt67))) hdcd,
                  BigInt.Denotes.mono
                    (PoolState.Extends.trans hExt45 (PoolState.Extends.trans hExt56 hExt67)) hdcg,
                  by framecalc using hD7, ?_⟩
                dsimp only; intro rd _ st8 m8 hwf8 hExt78 hrdRes hm8
                have hExt08 := PoolState.Extends.trans hExt07 hExt78
                have hN8 := withDom_mono_pred
                  (P' := FmpzMpolyAtCap st8 xPtr (mpolyScalarDivSpec X1.num cgNat) alN)
                  (fun _ ha => FmpzMpolyAtCap.mono hExt78 ha)
                  (by framecalc using hm8 : (WithDom
                        (FmpzMpolyAtCap st7 xPtr (mpolyScalarDivSpec X1.num cgNat) alN) dN ⋆ _) m8)
                have hD8 := withDom_mono_pred
                  (P' := FmpzMpolyAtCap st8 (xPtr + 40#64) (mpolyScalarDivSpec X1.den cgNat) alD)
                  (fun _ ha => FmpzMpolyAtCap.mono hExt78 ha)
                  (by framecalc using hN8 : (WithDom (FmpzMpolyAtCap st7 (xPtr +
                    40#64) (mpolyScalarDivSpec X1.den cgNat) alD) dD ⋆ _) m8)
                unfold optCell64 at hD8
                simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hD8
                have hFailRo : Q (0#64, ()) m8 :=
                  hFailNow st8 ar alN alD dN dD m8 hwf8 hExt08 hwfAr (ArenaState.Extends.refl ar)
                    (ArenaState.Conserves.refl ar _)
                    (q_canon_caps_to_slots_ctx (P := mpolyScalarDivSpec X1.num cgNat)
                      (Q := mpolyScalarDivSpec X1.den cgNat) (by framecalc using hD8))
                fbranch hrn0 hrnNz
                · exact hFailRo
                fbranch hrd0 hrdNz
                · exact hFailRo
                have hdrn8 : BigInt.Denotes st8 rn ((mpolyContentSpec X1.num : Int).ediv cgNat) :=
                  BigInt.Denotes.mono hExt78 (hrnRes.elim (fun h => absurd h hrnNz) (fun h =>
                    h.2.1))
                have hdrd8 : BigInt.Denotes st8 rd ((mpolyContentSpec X1.den : Int).ediv cgNat) :=
                  hrdRes.elim (fun h => absurd h hrdNz) (fun h => h.2.1)
                have hrnPos := q_canon_ediv_pos hcnPos hcgPos hdvdCN
                have hrdPos := q_canon_ediv_pos hcdPos hcgPos hdvdCD
                exact hJ rn rd m8 ⟨st8,
                      ⟨mpolyScalarDivSpec X1.num cgNat, mpolyScalarDivSpec X1.den cgNat⟩,
                  _, _, hwf8, hExt08, hX1nv, hCan2, hNe2,
                  hHooks.trans _ X1 X0 hX1can hCan2 hX0NL hX0DL hX0nv
                    (hHooks.div X1 cgNat hX1can hX1ne (by omega) hdvdN1 hdvdD1 hdvdCN hdvdCD) hX1eq,
                  hrnPos, hrdPos, hdrn8, hdrd8, hdvdN2, hdvdD2, by framecalc using hD8⟩
              · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                have hN6 :=
                  fmpzMpolyAtCap_to_slotCap_wd
                    (by framecalc using hm6 : (WithDom (FmpzMpolyAtCap st5 xPtr _ alN) dN ⋆ _) m6)
                have hD6 := withDom_mono_pred (fun _ hs => fmpzMpolySlotCapNv_to_slotCap hs)
                  (by framecalc using hN6 : (WithDom (FmpzMpolySlotCapNv (xPtr +
                    40#64) X1.den.nvars alD) dD ⋆ _) m6)
                exact hFailNow st6 ar alN alD dN dD m6 hwf6 hExt06 hwfAr
                  (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)
                    (by framecalc using hD6)
            · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              have hN5 := withDom_mono_pred (fun _ hs => fmpzMpolySlotCapNv_to_slotCap hs)
                (by framecalc using hm5 : (WithDom (FmpzMpolySlotCapNv xPtr X1.num.nvars alN) dN ⋆
                      _) m5)
              have hD5 :=
                fmpzMpolyAtCap_to_slotCap_wd
                  (by framecalc using hN5 : (WithDom (FmpzMpolyAtCap st4 (xPtr +
                    40#64) X1.den alD) dD ⋆ _) m5)
              exact hFailNow st5 ar alN alD dN dD m5 hwf5 hExt05 hwfAr
                (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)
                  (by framecalc using hD5)
          · exact hJ cn cd m4 ⟨st4, X1, (mpolyContentSpec X1.num : Int),
                (mpolyContentSpec X1.den : Int),
              hwf4, hExt04, hX1nv, hX1can, hX1ne, hX1eq, by omega, by omega,
              BigInt.Denotes.mono hExt34 hdcn, BigInt.Denotes.mono hExt34 hdcd,
              fun t ht => mpolyContent_dvd ht, fun t ht => mpolyContent_dvd ht,
                by framecalc using hD4⟩
    · -- Evaluate Phase 1 (`if (bi_is_neg(pool, x->den.coeffs[0ULL]) != 0ULL)`)
      wp_unfold
      refine ⟨cD0, hldCD0, hsD0[0]'(by rw [hlenD0, hD0Head]; simp), hldD00, ?_⟩
      refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, d0.coeff, _, hwfSt, hdD00, by framecalc using hm0, ?_⟩
      by_cases hneg : d0.coeff < 0
      · simp only [hneg, ↓reduceIte]
        wp_unfold
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        have hCtx0 := mpolyCtxPtrs_pack (m := m) (by framecalc using hm0)
        have hPreN := fmpzMpolyUnaryCapPre_self_q (by framecalc using hCtx0 :
          (WithDom (FmpzMpolyAtCap st xPtr X0.num alN) dN ⋆ _) m)
        refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, arena, st, ar, X0.num, X0.num.nvars, alN, alN, dN, dN, _,
          hwfSt, hwfAr, by framecalc using hPreN, ?_⟩
        dsimp only; intro rc1 st1 ar1 alN1 dN1 m1 _ hwf1 hExt1 _ _ _ hNoR1
        have ⟨har1, hdN1, halN1⟩ := hNoR1 (Or.inl rfl)
        subst ar1; subst dN1; subst alN1
        refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
        · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have hm1a := fmpzMpolyUnaryCapPost_self_q (m := m1) (by framecalc using hm1)
          have hD1 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt1 ha)
            (by framecalc using hm1a : (WithDom (FmpzMpolyAtCap st (xPtr + 40#64) X0.den alD) dD ⋆
                  _) m1)
          have hPreD := fmpzMpolyUnaryCapPre_self_q (by framecalc using hD1 :
            (WithDom (FmpzMpolyAtCap st1 (xPtr + 40#64) X0.den alD) dD ⋆ _) m1)
          refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val, lift2]
          refine ⟨pool, arena, st1, ar, X0.den, X0.den.nvars, alD, alD, dD, dD, _,
            hwf1, hwfAr, by framecalc using hPreD, ?_⟩
          dsimp only; intro rc2 st2 ar2 alD2 dD2 m2 _ hwf2 hExt12 _ _ _ hNoR2
          have ⟨har2, hdD2, halD2⟩ := hNoR2 (Or.inl rfl)
          subst ar2; subst dD2; subst alD2
          have hExt02 := PoolState.Extends.trans hExt1 hExt12
          refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
          · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            have hm2p := fmpzMpolyUnaryCapPost_self_q (m := m2) (by framecalc using hm2)
            have hm2a :=
              mpolyCtxPtrs_unpack (by framecalc using hm2p : (MpolyCtxPtrs ctx pool arena st2 ar ⋆
                    _) m2)
            have hN2 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt12 ha)
              (by framecalc using hm2a : (WithDom
                    (FmpzMpolyAtCap st1 xPtr (mpolyNeg X0.num) alN) dN ⋆ _) m2)
            have hCan1 := mpolyQIsCanonical_neg_of_neg_lead hX0nv hcanN0 hcanD0 hX0Nne hX0Dne
              (by rw [hD0Head]; exact hneg)
            have hNe1 : (mpolyNeg X0.num).terms ≠ [] := by
              rw [mpolyNeg_direct hcanN0]; simpa using hX0Nne
            exact hJ1 m2 ⟨st2, ⟨mpolyNeg X0.num, mpolyNeg X0.den⟩, hwf2, hExt02,
              by dsimp [mpolyNeg, mpolyCanon], hCan1, hNe1,
              hHooks.neg X0.num X0.den hcanN0 hcanD0 hX0nv, by framecalc using hN2⟩
          · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have hm2p := fmpzMpolyUnaryCapFail_self_q (m := m2) (by framecalc using hm2)
            have hm2a :=
              mpolyCtxPtrs_unpack (by framecalc using hm2p : (MpolyCtxPtrs ctx pool arena st2 ar ⋆
                    _) m2)
            have hN2 := fmpzMpolyAtCap_to_slotCap_wd (by framecalc using hm2a :
              (WithDom (FmpzMpolyAtCap st1 xPtr (mpolyNeg X0.num) alN) dN ⋆ _) m2)
            exact hFailNow st2 ar alN alD dN dD m2 hwf2 hExt02 hwfAr
              (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _) (by framecalc using hN2)
        · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hm1p := fmpzMpolyUnaryCapFail_self_q (m := m1) (by framecalc using hm1)
          have hm1a :=
            mpolyCtxPtrs_unpack (by framecalc using hm1p : (MpolyCtxPtrs ctx pool arena st1 ar ⋆
                  _) m1)
          have hD1 := fmpzMpolyAtCap_to_slotCap_wd (by framecalc using hm1a :
            (WithDom (FmpzMpolyAtCap st (xPtr + 40#64) X0.den alD) dD ⋆ _) m1)
          exact hFailNow st1 ar alN alD dN dD m1 hwf1 hExt1 hwfAr
            (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _) (by framecalc using hD1)
      · simp only [hneg, ↓reduceIte]
        wp_unfold
        refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
        have hd0Pos : 0 < d0.coeff := by
          have hnz := (hcanD0.1 d0 (by rw [hD0Head]; exact List.mem_cons_self ..)).1; omega
        exact hJ1 m ⟨st, X0, hwfSt, PoolState.Extends.refl st, rfl,
          mpolyQIsCanonical_of_pos_lead hX0nv hcanN0 hcanD0 hX0Nne hX0Dne
            (by rw [hD0Head]; exact hd0Pos),
          hX0Nne, hHooks.refl X0, by framecalc using hm0⟩

/-- `MpolyCtxPtrs` mode WP proof for `fmpz_mpoly_q_canonicalise(ctx, x) -> {0, 1}`. -/
theorem fmpz_mpoly_q_canonicalise_ptrs_wp (Γ : Env)
    (hOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    (hContent : Γ.Has "fmpz_mpoly_content" fmpzMpolyContentSpec)
    (hGcdBi : Γ.Has "bi_gcd" biGcdOomSpec)
    (hScDiv : Γ.Has "fmpz_mpoly_scalar_divexact_fmpz" fmpzMpolyScalarDivexactFmpzSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneSpec)
    (hExpZeroQ : Γ.Has "mpoly_exp_is_zero" mpolyExpIsZeroSpec)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hDivexact : Γ.Has "fmpz_mpoly_divexact" fmpzMpolyDivexactSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    (hGcdUnivar : Γ.Has "fmpz_mpoly_gcd_univar" fmpzMpolyGcdUnivarSpec) :
    ∀ xs m Q X, fmpzMpolyQCanonicalisePtrsSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_canonicalise.body xs m Q X := by
  rintro ⟨ctx, xPtr, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, X0, dX, R, hwfSt, hwfAr, hm, hQ⟩
  have hHooks : QCanonRelHooks Γ mpolyQEquiv := {
    refl := mpolyQEquiv_refl
    trans := fun _ _ _ h1 h2 h0N h0D h0nv h21 h10 =>
      mpolyQCanon_equiv_step h1 h2 h0N h0D h0nv h21 h10
    zero := fun _ hnv hcanD hnil => mpolyQEquiv_zero_of_nil hnv hcanD hnil
    neg := fun _ _ hN hD hnv =>
      mpolyQEquiv_neg_both (fun t ht => (hN.1 t ht).2) (fun t ht => (hD.1 t ht).2) hnv
    trans3 := fun _ _ _ h2N h2D h2nv h1N h1D h1nv h1Dne h0can h21 h10 =>
      mpolyQEquiv_trans (fun t ht => (h2N.1 t ht).2) (fun t ht => (h2D.1 t ht).2) h2nv
        (fun t ht => (h1N.1 t ht).2) h1D h1nv h1Dne
        (fun t ht => (h0can.2.1.1 t ht).2) (fun t ht => (h0can.2.2.1.1 t ht).2) h0can.1 h21 h10
    div := fun _ _ hX hXne hcg hdN hdD hdCN hdCD =>
      (mpolyQCanon_div_step hX hXne hcg hdN hdD hdCN hdCD).2.2.1
    factor := fun _ _ _ _ hQn hQd hG hn1 hn2 hMN hMD =>
      mpolyQEquiv_cancel_factor (fun t ht => (hQn.1 t ht).2) (fun t ht => (hQd.1 t ht).2)
        (fun t ht => (hG.1 t ht).2) hn1 hn2 hMN hMD
    phase3 := @q_canon_phase3_wp Γ
    branch5a := fun {Q X} => @q_canon_branch5a_wp Γ Q X hMulOom hSet hFit hExpZero
    branch5b := fun {Q X} => @q_canon_branch5b_wp Γ Q X hMulOom hFit hExpZero hSet hIsNeg hNeg
  }
  exact fmpz_mpoly_q_canonicalise_rel_wp Γ mpolyQEquiv hHooks
    hOne hIsNeg hNeg hContent hGcdBi hScDiv hDivMod hIsOne hExpZeroQ hAllocTemp hSet hDivexact
    hGcdUnivar ctx xPtr m Q X pool arena st ar X0 dX R hwfSt hwfAr hm hQ

/-- Dual-mode `fmpz_mpoly_q_canonicalise(ctx, x) -> {0, 1}` WP proof
(`Spec/Poly.lean` ∨ `MpolyCtxPtrs`). -/
theorem fmpz_mpoly_q_canonicalise_wp (Γ : Env)
    (hOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    (hContent : Γ.Has "fmpz_mpoly_content" fmpzMpolyContentSpec)
    (hGcdBi : Γ.Has "bi_gcd" biGcdOomSpec)
    (hScDiv : Γ.Has "fmpz_mpoly_scalar_divexact_fmpz" fmpzMpolyScalarDivexactFmpzSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneSpec)
    (hExpZeroQ : Γ.Has "mpoly_exp_is_zero" mpolyExpIsZeroSpec)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hDivexact : Γ.Has "fmpz_mpoly_divexact" fmpzMpolyDivexactSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    (hGcdUnivar : Γ.Has "fmpz_mpoly_gcd_univar" fmpzMpolyGcdUnivarSpec) :
    ∀ xs m Q X, fmpzMpolyQCanonicaliseFullSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_canonicalise.body xs m Q X := by
  rintro ⟨ctx, xPtr, ⟨⟩⟩ m Q X (hPoly | hPtrs)
  · rcases hPoly with ⟨st, ar, X0, dX, R, hwfSt, hwfAr, hm, hQ⟩
    rcases sep_iff.mp (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
      with ⟨m1, m2, hu, hd, ⟨pool, arena, hctx⟩, hr⟩
    have hmPtrs :=
      mpolyCtxPtrs_pack (m :=
            m) (by have h := sep_iff.mpr ⟨m1, m2, hu, hd, hctx, hr⟩; framecalc using h)
    have hPack : ∀ (st' : PoolState) (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (MpolyCtxPtrs ctx pool arena st' ar' ⋆ R') m' → (FlintPolyCtxAt ctx st' ar' ⋆ R') m' := by
      intro st' ar' R' m' hm'
      have h0 := mpolyCtxPtrs_unpack hm'
      exact sep_mono (P' := FlintPolyCtxAt ctx st' ar') (fun _ h => ⟨pool, arena, h⟩)
        (by framecalc using h0 : ((cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
          BiPool.At pool st' ⋆ FlintArenaAt arena ar') ⋆ _) m')
    refine fmpz_mpoly_q_canonicalise_ptrs_wp Γ hOne hIsNeg hNeg hContent hGcdBi hScDiv
      hDivMod hIsOne hExpZeroQ hAllocTemp hSet hDivexact hMulOom hFit hExpZero hGcdUnivar
      (ctx, xPtr, ()) m Q X ⟨pool, arena, st, ar, X0, dX, R, hwfSt, hwfAr,
        by framecalc using hmPtrs, fun rc st' ar' dX' m' hrc hwf' hExt' hwfAr' hExtAr' hCons' =>
          ⟨fun h1 X' hEq hm' => (hQ rc st' ar' dX' m' hrc hwf' hExt' hwfAr' hExtAr' hCons').1
              h1 X' hEq
                (by have h := hPack st' ar' _ m' (by framecalc using hm'); framecalc using h),
           fun h0 hm' => (hQ rc st' ar' dX' m' hrc hwf' hExt' hwfAr' hExtAr' hCons').2
              h0 (by have h := hPack st' ar' _ m' (by framecalc using hm'); framecalc using h)⟩⟩
  · exact fmpz_mpoly_q_canonicalise_ptrs_wp Γ hOne hIsNeg hNeg hContent hGcdBi hScDiv
      hDivMod hIsOne hExpZeroQ hAllocTemp hSet hDivexact hMulOom hFit hExpZero hGcdUnivar
      (ctx, xPtr, ()) m Q X hPtrs

end

end LeanQbe.T.Examples.Flint.Proofs
