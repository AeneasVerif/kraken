module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound3a
import LeanQbe.T.LeanLCNF.Sem.NoSplitTactic

/-!
# Extended Primitive Return-Width Refinement (`LowerSound3aExt`)

Companion to `LowerSound3a.lean` extending `hPrim_wp_retTy` cleanly across all Phase-1 non-float
primitives in `LowerSound0.isPhase1Prim`:
* `Char.*` (`hCharPrimWp_retTy`)
* `Int.*` (`hIntPrimWp_retTy`)
* `Int64.*` (`hInt64PrimWp_retTy`)
* Extended `ByteArray.*` (`hByteArrayPrimExtWp_retTy`)
* Extended `String.*` & `String.Pos.Raw.*` (`hStringPrimExtWp_retTy`)
* Extended `Array.*` (`hArrayPrimExtWp_retTy`)
* `UIntN.repr` (`hUintReprWp_retTy`) and unified `hPrim_wp_retTy`
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Rt Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers Runtime.Spec.Strings

private theorem hNatBitsSlowWp_mono_ext {rt : BitVec 64} {op : Nat} {a b : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HNatBitsSlowWp rt op a b resW K₁ σ) : HNatBitsSlowWp rt op a b resW K₂ σ := by
  rcases h with ⟨aVal, ha, hok, hk⟩
  exact ⟨aVal, ha, hok, fun res st' scr' objs' h1 h2 h3 h4 =>
    hK _ _ (hk res st' scr' objs' h1 h2 h3 h4)⟩

private theorem hUintToNatWp_mono_ext {rt : BitVec 64} {w : Nat} {wa : Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HUintPrimWp rt w "toNat" [wa] K₁ σ) :
    HUintPrimWp rt w "toNat" [wa] K₂ σ := by
  have hup : uintPure? w "toNat" [wa] = none := rfl
  unfold HUintPrimWp at h ⊢
  rw [hup] at h ⊢
  change (match wa.toBits? w with
    | none => False
    | some av =>
      let x := av.setWidth 64
      if w < 64 || (x >>> 63) == 0#64 then K₁ (Word.i64 ((x <<< 1) ||| 1#64)) σ
      else HNatBitsSlowWp rt 14 x 0#64 64 K₁ σ) at h
  change (match wa.toBits? w with
    | none => False
    | some av =>
      let x := av.setWidth 64
      if w < 64 || (x >>> 63) == 0#64 then K₂ (Word.i64 ((x <<< 1) ||| 1#64)) σ
      else HNatBitsSlowWp rt 14 x 0#64 64 K₂ σ)
  cases ha : wa.toBits? w with
  | none => rw [ha] at h; cases h
  | some av =>
    rw [ha] at h; dsimp only at h ⊢
    by_cases hc : (w < 64 || (av.setWidth 64 >>> 63) == 0#64) = true
    · rw [ite_eq_left hc] at h ⊢; exact hK _ _ h
    · rw [ite_eq_right hc] at h ⊢; exact hNatBitsSlowWp_mono_ext hK h

/-! ## 1. `Char.*`, `Int64.*`, `Int.*` Return-Width Refinement -/

private theorem hCharOfNatAux_retTy {rt : BitVec 64} {wn : Word} {retTy : LcTy}
    (hw32 : retTy.width = 32) {K : HPost} {σ : HState}
    (hwp : HUintOfNatWp rt 64 wn false
      (fun r σ' => match r.toWidth 32 with | some r' => K r' σ' | none => False) σ) :
    HUintOfNatWp rt 64 wn false
      (fun r σ' =>
        match r.toWidth 32 with | some r' => r'.1 = retTy.toTTy ∧ K r' σ' | none => False)
      σ := by
  unfold HUintOfNatWp at hwp ⊢
  cases hn : wn.toBV64? with
  | none => rw [hn] at hwp; ns_reduce_opt at hwp; cases hwp
  | some a =>
    rw [hn] at hwp; ns_reduce_opt at hwp ⊢
    by_cases hsc : ((a &&& 1#64) != 0#64) = true
    · rw [ite_eq_left hsc] at hwp ⊢
      exact ⟨congrArg Ty.bits hw32.symm, hwp⟩
    · rw [ite_eq_right hsc] at hwp ⊢
      rcases hwp with ⟨aVal, ha, hok, hk⟩
      exact ⟨aVal, ha, hok, fun res st' scr' objs' h1 h2 h3 h4 =>
        ⟨congrArg Ty.bits hw32.symm, hk res st' scr' objs' h1 h2 h3 h4⟩⟩

public theorem hCharPrimWp_retTy {rt : BitVec 64} {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {σ : HState}
    (hp : isPhase1CharPrim op ws.length retTy = true)
    (hwp : HCharPrimWp rt op ws K σ) :
    HCharPrimWp rt op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  unfold isPhase1CharPrim at hp; unfold HCharPrimWp at hwp ⊢
  cases ht : parseCharOp? op with
  | none => rw [ht] at hwp; exact False.elim hwp
  | some tag =>
    rw [ht] at hp hwp; try dsimp only at hp hwp ⊢
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> (cases tag <;> try exact False.elim hwp)
    · have hw := beq_iff_eq.mp hp
      unfold HCharPrimOpWp at hwp ⊢; dsimp only at hwp ⊢; ns_ret_ty
    · have hw := beq_iff_eq.mp hp
      unfold HCharPrimOpWp at hwp ⊢; dsimp only at hwp ⊢; ns_ret_ty
    · exact hCharOfNatAux_retTy (beq_iff_eq.mp hp) hwp

private theorem forall5_const_ret {α β γ δ : Type}
    {P1 P2 P3 P4 P5 : α → β → γ → δ → Prop} {A : Prop} (ha : A)
    {K : α → β → γ → δ → Prop}
    (h : ∀ a b c d, P1 a b c d → P2 a b c d → P3 a b c d → P4 a b c d → P5 a b c d → K a b c d) :
    ∀ a b c d, P1 a b c d → P2 a b c d → P3 a b c d → P4 a b c d → P5 a b c d →
      A ∧ K a b c d :=
  fun a b c d p1 p2 p3 p4 p5 => ⟨ha, h a b c d p1 p2 p3 p4 p5⟩

private theorem hIntConvWp_retTy {rt : BitVec 64} {code : Nat} {a : BitVec 64} {resW : Nat}
    {retTy : LcTy} (hw : retTy.width = resW) {K : HPost} {σ : HState}
    (hwp : HIntConvWp rt code a resW K σ) :
    HIntConvWp rt code a resW (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  have heq : Ty.bits resW = retTy.toTTy := congrArg Ty.bits hw.symm
  unfold HIntConvWp at hwp ⊢
  by_cases h1 : code = 1
  · subst h1; rcases hwp with ⟨aVal, ha, hc, hk⟩
    refine ⟨aVal, ha, hc, ?_⟩; with_reducible exact forall5_const_ret heq hk
  by_cases h2 : code = 2
  · subst h2; rcases hwp with ⟨aVal, ha, htn, hbig, hsm, hk⟩
    refine ⟨aVal, ha, htn, hbig, hsm, ?_⟩; with_reducible exact forall5_const_ret heq hk
  by_cases h3 : code = 3
  · subst h3; rcases hwp with ⟨z, hz, hnz, hk⟩
    refine ⟨z, hz, hnz, ?_⟩; with_reducible exact forall5_const_ret heq hk
  by_cases h9 : code = 9
  · subst h9; rcases hwp with ⟨z, hz, hnz, hk⟩
    refine ⟨z, hz, hnz, ?_⟩; with_reducible exact forall5_const_ret heq hk
  by_cases h13 : code = 13
  · subst h13; rcases hwp with ⟨hc, hk⟩
    refine ⟨hc, ?_⟩; with_reducible exact forall5_const_ret heq hk
  by_cases h16 : code = 16
  · subst h16; rcases hwp with ⟨z, hz, hk⟩; exact ⟨z, hz, heq, hk⟩
  delta HIntConvWp.match_1 at hwp
  exfalso; revert hwp
  repeat first
    | exact False.elim
    | (refine dite_true_false
        (fun hc _ => by
          first
            | exact h1 hc | exact h2 hc | exact h3 hc
            | exact h9 hc | exact h13 hc | exact h16 hc)
        (fun _ => ?_))

private theorem hIntAddSubCmpWp_retTy {rt : BitVec 64} {code : Nat} {a b : BitVec 64}
    {resW : Nat} {retTy : LcTy} (hw : retTy.width = resW) {K : HPost} {σ : HState}
    (hwp : HIntAddSubCmpWp rt code a b resW K σ) :
    HIntAddSubCmpWp rt code a b resW (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ns_ret_ty

private theorem hIntMulDivWp_retTy {rt : BitVec 64} {code : Nat} {a b : BitVec 64}
    {resW : Nat} {retTy : LcTy} (hw : retTy.width = resW) {K : HPost} {σ : HState}
    (hwp : HIntMulDivWp rt code a b resW K σ) :
    HIntMulDivWp rt code a b resW (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ns_ret_ty

private theorem hInt64Cmp_retTy {wa wb : Word} {retTy : LcTy} (hw8 : retTy.width = 8)
    {res : BitVec 64 → BitVec 64 → BitVec 8} {K : HPost} {σ : HState}
    (hwp : match wa.toBits? 64, wb.toBits? 64 with
      | some a, some b => K (Word.i8 (res a b)) σ
      | _, _ => False) :
    match wa.toBits? 64, wb.toBits? 64 with
      | some a, some b =>
        (Word.i8 (res a b)).1 = retTy.toTTy ∧ K (Word.i8 (res a b)) σ
      | _, _ => False := by
  cases ha : wa.toBits? 64 with
  | none => rw [ha] at hwp; cases hwp
  | some a =>
    rw [ha] at hwp
    cases hb : wb.toBits? 64 with
    | none => rw [hb] at hwp; cases hwp
    | some b =>
      rw [hb] at hwp; dsimp only at hwp ⊢; exact ⟨congrArg Ty.bits hw8.symm, hwp⟩

public theorem hInt64PrimWp_retTy {rt : BitVec 64} {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {σ : HState}
    (hp : isPhase1Int64Prim op ws.length retTy = true)
    (hwp : HInt64PrimWp rt op ws K σ) :
    HInt64PrimWp rt op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  unfold isPhase1Int64Prim at hp; unfold HInt64PrimWp at hwp ⊢
  cases ht : parseInt64Op? op with
  | none => rw [ht] at hwp; exact False.elim hwp
  | some tag =>
    rw [ht] at hp hwp; try dsimp only at hp hwp ⊢
    rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> (cases tag <;> try exact False.elim hwp)
    · exact hUintOfNatWp_retTy (beq_iff_eq.mp hp) hwp
    · have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
      unfold HInt64PrimOpWp at hwp ⊢; dsimp only at hwp ⊢
      cases hopt : wa.toBits? 64 with
      | none => rw [hopt] at hwp; ns_reduce_opt at hwp; exact False.elim hwp
      | some x =>
        rw [hopt] at hwp; ns_reduce_opt at hwp ⊢
        with_reducible refine ite_mono_imp (fun _ h => ⟨?_, h⟩) (fun _ h => ?_) hwp
        · exact congrArg Ty.bits hw64.symm
        · exact hIntConvWp_retTy hw64 h
    · have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
      unfold HInt64PrimOpWp at hwp ⊢
      dsimp only [Int64PrimOp.toUintOp?, Option.bind, uintPureOp?] at hwp ⊢
      cases ha : wa.toBits? 64 with
      | none => rw [ha] at hwp; cases hwp
      | some _ => rw [ha] at hwp; exact ⟨congrArg Ty.bits hw64.symm, hwp⟩
    · have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
      unfold HInt64PrimOpWp at hwp ⊢
      dsimp only [Int64PrimOp.toUintOp?, Option.bind, uintPureOp?] at hwp ⊢
      cases ha : wa.toBits? 64 with
      | none => rw [ha] at hwp; cases hwp
      | some _ => rw [ha] at hwp; exact ⟨congrArg Ty.bits hw64.symm, hwp⟩
    · exact hInt64Cmp_retTy (beq_iff_eq.mp hp) hwp
    · exact hInt64Cmp_retTy (beq_iff_eq.mp hp) hwp
    · exact hInt64Cmp_retTy (beq_iff_eq.mp hp) hwp
    all_goals
      have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
      unfold HInt64PrimOpWp at hwp ⊢
      dsimp only [Int64PrimOp.toUintOp?, Option.bind, uintPureOp?] at hwp ⊢
      cases ha : wa.toBits? 64 <;> cases hb : wb.toBits? 64 <;> rw [ha, hb] at hwp <;>
        first | exact False.elim hwp | exact ⟨congrArg Ty.bits hw64.symm, hwp⟩

public theorem hIntPrimWp_retTy {rt : BitVec 64} {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {σ : HState}
    (hp : isPhase1IntPrim op ws.length retTy = true)
    (hwp : HIntPrimWp rt op ws K σ) :
    HIntPrimWp rt op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  unfold isPhase1IntPrim at hp; unfold HIntPrimWp at hwp ⊢
  cases ht : parseIntOp? op with
  | none => rw [ht] at hwp; exact False.elim hwp
  | some tag =>
    rw [ht] at hp hwp; try dsimp only at hp hwp ⊢
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;>
      (cases tag <;> try exact False.elim hwp)
    all_goals
      have hw := beq_iff_eq.mp hp
      unfold HIntPrimOpWp at hwp ⊢; dsimp only [IntPrimOp.opCode] at hwp ⊢
      first
        | (cases ha : w0.toBV64? with
           | none => rw [ha] at hwp; exact False.elim hwp
           | some _ =>
             rw [ha] at hwp; dsimp only at hwp ⊢
             first
               | exact hIntConvWp_retTy hw hwp
               | exact ite_mono_imp (fun _ h => ⟨congrArg Ty.bits hw.symm, h⟩)
                   (fun _ h => hIntConvWp_retTy hw h) hwp)
        | (cases ha : w0.toBV64? <;> cases hb : w1.toBV64? <;> rw [ha, hb] at hwp <;>
             (try exact False.elim hwp) <;> dsimp only at hwp ⊢ <;>
             first
               | exact hIntMulDivWp_retTy hw hwp
               | exact ite_mono_imp (fun _ h => ⟨congrArg Ty.bits hw.symm, h⟩)
                   (fun _ h => hIntAddSubCmpWp_retTy hw h) hwp)

/-! ## 2. Extended `ByteArray.*`, `Array.*`, `String.*` Return-Width Refinement -/

private theorem hBaMkBody_retTy {wa : Word} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {σ : HState} (hwp : hBaMkBody wa K σ) :
    hBaMkBody wa (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ns_ret_ty

private theorem hBaDataBody_retTy {wba : Word} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {X : HXPost} {σ : HState} (hwp : hBaDataBody wba K X σ) :
    hBaDataBody wba (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

private theorem hBaSetBody_retTy {ub : BitVec 64} {wba wi wb : Word} {retTy : LcTy}
    (hw64 : retTy.width = 64) {K : HPost} {σ : HState} (hwp : hBaSetBody ub wba wi wb K σ) :
    hBaSetBody ub wba wi wb (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ns_ret_ty

public theorem hByteArrayPrimExtWp_retTy {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1ByteArrayPrim op ws.length retTy = true)
    (hwp : HByteArrayPrimExtWp op ws K X σ) :
    HByteArrayPrimExtWp op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  unfold isPhase1ByteArrayPrim at hp; unfold HByteArrayPrimExtWp at hwp ⊢
  cases ht : parseByteArrayOp? op with
  | none => rw [ht] at hwp; exact False.elim hwp
  | some tag =>
    rw [ht] at hp hwp; try dsimp only at hp hwp ⊢
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;>
      (cases tag <;> try exact False.elim hwp)
    · have hw := beq_iff_eq.mp hp
      unfold HByteArrayPrimExtOpWp at hwp ⊢; dsimp only at hwp ⊢; ns_ret_ty
    · have hw := beq_iff_eq.mp hp
      unfold HByteArrayPrimExtOpWp at hwp ⊢; dsimp only at hwp ⊢; ns_ret_ty
    · exact hBaMkBody_retTy (beq_iff_eq.mp hp) hwp
    · exact hBaDataBody_retTy (beq_iff_eq.mp hp) hwp
    · have hw := beq_iff_eq.mp hp
      unfold HByteArrayPrimExtOpWp at hwp ⊢; dsimp only at hwp ⊢; ns_ret_ty
    · have hw := beq_iff_eq.mp hp
      unfold HByteArrayPrimExtOpWp at hwp ⊢; dsimp only at hwp ⊢; ns_ret_ty
    · have hw := beq_iff_eq.mp hp
      unfold HByteArrayPrimExtOpWp at hwp ⊢; dsimp only at hwp ⊢; ns_ret_ty
    · have hw := beq_iff_eq.mp hp
      unfold HByteArrayPrimExtOpWp at hwp ⊢; dsimp only at hwp ⊢; ns_ret_ty
    · exact hBaSetBody_retTy (beq_iff_eq.mp hp) hwp
    · exact hBaSetBody_retTy (beq_iff_eq.mp hp) hwp
    · exact hBaSetBody_retTy (beq_iff_eq.mp hp) hwp

private theorem hArrayUsetWp_retTy {arr idx v : BitVec 64} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {σ : HState} (hwp : HArrayUsetWp arr idx v K σ) :
    HArrayUsetWp arr idx v (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ns_ret_ty

private theorem hArrMkBody_retTy {wlist : Word} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {X : HXPost} {σ : HState} (hwp : hArrMkBody wlist K X σ) :
    hArrMkBody wlist (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

private theorem hArrToListBody_retTy {wa : Word} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {σ : HState} (hwp : hArrToListBody wa K σ) :
    hArrToListBody wa (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ns_ret_ty

private theorem hArrReplicateBody_retTy {wn wv : Word} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {X : HXPost} {σ : HState} (hwp : hArrReplicateBody wn wv K X σ) :
    hArrReplicateBody wn wv (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

private theorem hArrPopBody_retTy {wa : Word} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {σ : HState} (hwp : hArrPopBody wa K σ) :
    hArrPopBody wa (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ns_ret_ty

private theorem hArrSwapBody_retTy {cb : Bool} {wa wi wj : Word} {retTy : LcTy}
    (hw64 : retTy.width = 64) {K : HPost} {X : HXPost} {σ : HState}
    (hwp : hArrSwapBody cb wa wi wj K X σ) :
    hArrSwapBody cb wa wi wj (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

public theorem hArrayPrimExtWp_retTy {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1ArrayPrim op ws.length retTy = true)
    (hwp : HArrayPrimExtWp op ws K X σ) :
    HArrayPrimExtWp op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  have hw64 : retTy.width = 64 := isPhase1ArrayPrim_ret64 hp
  unfold HArrayPrimExtWp at hwp ⊢
  cases ht : parseArrayOp? op with
  | none => rw [ht] at hwp; exact False.elim hwp
  | some tag =>
    rw [ht] at hwp; try dsimp only at hwp ⊢
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | _⟩⟩⟩⟩⟩⟩ <;>
      (cases tag <;> try exact False.elim hwp)
    · exact hArrMkBody_retTy hw64 hwp
    · exact hArrToListBody_retTy hw64 hwp
    · exact hArrPopBody_retTy hw64 hwp
    · exact hArrReplicateBody_retTy hw64 hwp
    · exact hArrayPrimWp_retTy (op := "get!Internal") (ws := [Word.i64 1#64, Word.i64 1#64, w1, w2])
        (beq_iff_eq.mpr hw64) hwp
    · exact hArrayPrimWp_retTy (op := "get!InternalBorrowed")
        (ws := [Word.i64 1#64, Word.i64 1#64, w1, w2]) (beq_iff_eq.mpr hw64) hwp
    · unfold HArrayPrimExtOpWp at hwp ⊢; dsimp only at hwp ⊢; ns_ret_ty
    · unfold HArrayPrimExtOpWp at hwp ⊢; dsimp only at hwp ⊢; ns_ret_ty
    · exact hArrSwapBody_retTy hw64 hwp
    · unfold HArrayPrimExtOpWp at hwp ⊢; dsimp only at hwp ⊢
      cases h1 : w1.toBV64? <;> cases h2 : w2.toBV64? <;> cases h3 : w3.toBV64? <;>
        rw [h1, h2, h3] at hwp <;> first | exact False.elim hwp | exact hArrayUsetWp_retTy hw64 hwp
    · exact hArrSwapBody_retTy hw64 hwp

private theorem hStringPosOpRet {op : BitVec 64} {rw : Nat} {ws wi we : Word}
    {retTy : LcTy} (hw : retTy.width = rw) {K : HPost} {X : HXPost} {σ : HState}
    (hwp : hStrPosOpBody op rw ws wi we K X σ) :
    hStrPosOpBody op rw ws wi we (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

private theorem hStrToList_retTy {w0 : Word} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {σ : HState} (hwp : hStrToListBody w0 K σ) :
    hStrToListBody w0 (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ns_ret_ty

private theorem hStrOfList_retTy {w0 : Word} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {X : HXPost} {σ : HState} (hwp : hStrOfListBody w0 K X σ) :
    hStrOfListBody w0 (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

private theorem hStrPush_retTy {w0 w1 : Word} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {X : HXPost} {σ : HState} (hwp : hStrPushBody w0 w1 K X σ) :
    hStrPushBody w0 w1 (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

private theorem hStrCompare_retTy {w0 w1 : Word} {retTy : LcTy} (hw8 : retTy.width = 8)
    {K : HPost} {σ : HState} (hwp : hStrCompareBody w0 w1 K σ) :
    hStrCompareBody w0 w1 (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ns_ret_ty

private def HStrExtKind.toPrimOp : HStrExtKind → StringPrimOp
  | .toList => .toList | .ofList => .ofList | .push => .push | .compare => .compare
  | .posGet2 => .posGet2 | .posGet3 => .posGet3 | .posNext2 => .posNext2 | .posNext3 => .posNext3
  | .posAtEnd => .posAtEnd | .posIsValid => .posIsValid | .posExtract => .posExtract
  | .posUtf8Byte => .posUtf8Byte

private theorem parseStringOp?_of_hStrExtKind? {parts : List String} {k : HStrExtKind}
    (hk : hStrExtKind? parts = some k) : parseStringOp? parts = some k.toPrimOp := by
  have step : ∀ {c : Bool} {inst : Decidable (c = true)} {v : HStrExtKind} {r : Option HStrExtKind},
      (r = some k → parseStringOp? parts = some k.toPrimOp) →
      (c = true → parseStringOp? parts = some v.toPrimOp) →
      @ite _ (c = true) inst (some v) r = some k → parseStringOp? parts = some k.toPrimOp := by
    intro _ inst _ _ hr hv h; cases inst with
    | isFalse _ => exact hr h
    | isTrue hc => injection h with e; subst e; exact hv hc
  unfold hStrExtKind? at hk; revert hk
  repeat apply step
  · intro hk; cases hk
  all_goals
    intro hc
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    repeat (rcases hc with hc | hc)
    all_goals ((try subst hc); rfl)

public theorem hStringPrimExtWp_retTy {parts : List String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1StringPrim parts ws.length retTy = true)
    (hwp : HStringPrimExtWp parts ws K X σ) :
    HStringPrimExtWp parts ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  unfold isPhase1StringPrim at hp; unfold HStringPrimExtWp at hwp ⊢
  cases hk : hStrExtKind? parts with
  | none => rw [hk] at hwp; exact False.elim hwp
  | some k =>
    rw [hk] at hwp; try dsimp only at hwp ⊢
    rw [parseStringOp?_of_hStrExtKind? hk] at hp; try dsimp only at hp
    cases k <;> rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim hwp
    · exact hStrToList_retTy (beq_iff_eq.mp hp) hwp
    · exact hStrOfList_retTy (beq_iff_eq.mp hp) hwp
    · exact hStrPush_retTy (beq_iff_eq.mp hp) hwp
    · exact hStrCompare_retTy (beq_iff_eq.mp hp) hwp
    all_goals exact hStringPosOpRet (beq_iff_eq.mp hp) hwp

/-! ## 3. Unified `hPrim_wp_retTy` -/

private theorem hPrim_getObjTagNat_ret {a : Word} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {σ : HState}
    (hwp : match a.toBV64? with
      | some x =>
        if (x &&& 1#64) ≠ 0#64 then K (Word.i64 x) σ
        else ∃ o ∈ σ.objs, o.addr = x ∧ o.Wf ∧
          K (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)) σ
      | none => False) :
    match a.toBV64? with
      | some x =>
        if (x &&& 1#64) ≠ 0#64 then
          (Word.i64 x).1 = retTy.toTTy ∧ K (Word.i64 x) σ
        else ∃ o ∈ σ.objs, o.addr = x ∧ o.Wf ∧
          (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)).1 = retTy.toTTy ∧
            K (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)) σ
      | none => False := by
  cases ha : a.toBV64? with
  | none => rw [ha] at hwp; cases hwp
  | some x =>
    rw [ha] at hwp; dsimp only at hwp ⊢
    by_cases hsc : (x &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hsc] at hwp ⊢; exact ⟨congrArg Ty.bits hw64.symm, hwp⟩
    · rw [ite_eq_right hsc] at hwp ⊢
      rcases hwp with ⟨o, hm, ha', hwf, hk⟩
      exact ⟨o, hm, ha', hwf, congrArg Ty.bits hw64.symm, hk⟩

public theorem hPrim_wp_retTy {rt : BitVec 64} {name : String} {ws : List Word} {retTy : LcTy}
    {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1Prim name ws.length retTy = true)
    (hwp : HPrim.wp rt name ws K X σ) :
    HPrim.wp rt name ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  unfold isPhase1Prim classifyPrim at hp; unfold HPrim.wp at hwp ⊢
  cases hfam : classifyPrimParts (splitDot name) with
  | none => rw [hfam] at hwp; exact False.elim hwp
  | some fam =>
    rw [hfam] at hp hwp
    cases fam with
    | float _ => exact False.elim hwp
    | nat _ => exact hNatPrimWp_retTy hp hwp
    | array _ => exact Or.imp (hArrayPrimWp_retTy hp) (hArrayPrimExtWp_retTy hp) hwp
    | string _ => exact Or.imp (hStringPrimWp_retTy hp) (hStringPrimExtWp_retTy hp) hwp
    | byteArray _ => exact Or.imp (hByteArrayPrimWp_retTy hp) (hByteArrayPrimExtWp_retTy hp) hwp
    | char _ => exact hCharPrimWp_retTy hp hwp
    | int _ => exact hIntPrimWp_retTy hp hwp
    | int64 _ => exact hInt64PrimWp_retTy hp hwp
    | getNumBits =>
      try dsimp only at hp hwp ⊢
      exact ⟨congrArg Ty.bits (beq_iff_eq.mp hp).symm, hwp⟩
    | getObjTagNat =>
      try dsimp only at hp hwp ⊢
      have hw64 : retTy.width = 64 := beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hp).2
      rcases ws with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try exact False.elim hwp
      · exact hPrim_getObjTagNat_ret hw64 hwp
      · exact hPrim_getObjTagNat_ret hw64 hwp
    | outOfBounds =>
      try dsimp only at hp hwp ⊢
      have hw64 : retTy.width = 64 := beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hp).2
      rcases ws with _ | ⟨w0, _ | _⟩ <;> try exact False.elim hwp
      dsimp only at hwp ⊢
      cases hbv : w0.toBV64? with
      | none => rw [hbv] at hwp; exact False.elim hwp
      | some v =>
        rw [hbv] at hwp; dsimp only at hwp ⊢
        refine ⟨hwp.1, ?_, hwp.2⟩
        rcases w0 with ⟨t, val⟩
        cases t with
        | bits m =>
          by_cases hm64 : m = 64
          · subst hm64; exact congrArg Ty.bits hw64.symm
          · unfold Word.toBV64? Word.toBV64?.match_1 at hbv
            dsimp only [Word.toBV64?._sparseCasesOn_1] at hbv
            rw [dite_eq_right hm64] at hbv; cases hbv
        | _ => cases hbv
    | uint w op =>
      try dsimp only at hp hwp ⊢
      by_cases hrepr : (op == "repr") = true
      · rw [ite_eq_left hrepr] at hwp ⊢
        rcases ws with _ | ⟨wa, _ | _⟩ <;> try exact False.elim hwp
        have hop : op = "repr" := beq_iff_eq.mp hrepr
        subst hop
        unfold isPhase1UintPrim at hp
        have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
        refine hUintToNatWp_mono_ext (fun nw σ1 hnat => ?_) hwp
        cases hn : nw.toBV64? with
        | none => rw [hn] at hnat; exact False.elim hnat
        | some _ => rw [hn] at hnat; exact hNatReprFastWp_retTy hw64 hnat
      · rw [ite_eq_right hrepr] at hwp ⊢
        exact hUintPrimWp_retTy hp hwp

end LeanQbe.T.LeanLCNF.Sem
