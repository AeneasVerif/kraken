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
  by_cases h2 : op = "ofNatAux"
  · subst h2
    rcases ws with _ | ⟨wn, _ | ⟨w1, _ | _⟩⟩
    · unfold HCharPrimWp at hwp
      ns_reduce_opt at hwp
      rw [dite_eq_right (by decide)] at hwp; rw [dite_eq_left rfl] at hwp; cases hwp
    · unfold HCharPrimWp at hwp
      ns_reduce_opt at hwp
      rw [dite_eq_right (by decide)] at hwp; rw [dite_eq_left rfl] at hwp; cases hwp
    · exact hCharOfNatAux_retTy (beq_iff_eq.mp hp) hwp
    · unfold HCharPrimWp at hwp
      ns_reduce_opt at hwp
      rw [dite_eq_right (by decide)] at hwp; rw [dite_eq_left rfl] at hwp; cases hwp
  · ns_ret_ty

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

private theorem hInt64PrimWp_false_of_ne {rt : BitVec 64} {op : String} {ws : List Word}
    {K : HPost} {σ : HState}
    (h1 : op ≠ "ofNat") (h2a : op ≠ "decEq") (h2b : op ≠ "decLt") (h2c : op ≠ "decLe")
    (h3a : op ≠ "add") (h3b : op ≠ "sub") (h3c : op ≠ "mul") (h3d : op ≠ "land")
    (h3e : op ≠ "lor") (h3f : op ≠ "xor") (h3g : op ≠ "neg") (h3h : op ≠ "complement")
    (h4 : op ≠ "toInt") (hwp : HInt64PrimWp rt op ws K σ) : False := by
  unfold HInt64PrimWp HInt64PrimWp.match_1 at hwp
  dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
  revert hwp
  repeat first
    | exact False.elim
    | (refine dite_true_false
        (fun hc h => by
          first
            | exact h1 hc | exact h2a hc | exact h2b hc | exact h2c hc
            | exact h3a hc | exact h3b hc | exact h3c hc | exact h3d hc
            | exact h3e hc | exact h3f hc | exact h3g hc | exact h3h hc
            | exact h4 hc | (subst hc; cases h))
        (fun _ => ?_))

public theorem hInt64PrimWp_retTy {rt : BitVec 64} {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {σ : HState}
    (hp : isPhase1Int64Prim op ws.length retTy = true)
    (hwp : HInt64PrimWp rt op ws K σ) :
    HInt64PrimWp rt op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  by_cases h1 : op = "ofNat"
  · subst h1
    rcases ws with _ | ⟨wa, _ | _⟩ <;> try exact False.elim hwp
    unfold isPhase1Int64Prim at hp
    exact hUintOfNatWp_retTy (beq_iff_eq.mp hp) hwp
  by_cases h2 : op = "decEq" ∨ op = "decLt" ∨ op = "decLe"
  · rcases h2 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim hwp
      unfold isPhase1Int64Prim at hp
      exact hInt64Cmp_retTy (beq_iff_eq.mp hp) hwp)
  by_cases h3 : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "land" ∨
      op = "lor" ∨ op = "xor" ∨ op = "neg" ∨ op = "complement"
  · rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine hUintPrimWp_retTy (rt := rt) (w := 64) ?_ hwp
      rcases ws with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> exact hp
  by_cases h4 : op = "toInt"
  · subst h4
    rcases ws with _ | ⟨wa, _ | _⟩ <;> try exact False.elim hwp
    unfold isPhase1Int64Prim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    change (match wa.toBits? 64 with
      | some x =>
        if (x + BitVec.ofNat 64 (2 ^ 62)) < BitVec.ofNat 64 (2 ^ 63) then
          K (Word.i64 ((x <<< 1) ||| 1#64)) σ
        else HIntConvWp rt 13 x 64 K σ
      | none => False) at hwp
    change (match wa.toBits? 64 with
      | some x =>
        if (x + BitVec.ofNat 64 (2 ^ 62)) < BitVec.ofNat 64 (2 ^ 63) then
          (Word.i64 ((x <<< 1) ||| 1#64)).1 = retTy.toTTy ∧
            K (Word.i64 ((x <<< 1) ||| 1#64)) σ
        else HIntConvWp rt 13 x 64 (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ
      | none => False)
    match hopt : wa.toBits? 64 with
    | none => rw [hopt] at hwp; cases hwp
    | some x =>
      rw [hopt] at hwp; dsimp only at hwp ⊢
      with_reducible refine ite_mono_imp (fun _ h => ⟨?_, h⟩) (fun _ h => ?_) hwp
      · exact congrArg Ty.bits hw64.symm
      · exact hIntConvWp_retTy hw64 h
  rcases not_or.mp h2 with ⟨h2a, h2bc⟩; rcases not_or.mp h2bc with ⟨h2b, h2c⟩
  rcases not_or.mp h3 with ⟨h3a, h3r1⟩; rcases not_or.mp h3r1 with ⟨h3b, h3r2⟩
  rcases not_or.mp h3r2 with ⟨h3c, h3r3⟩; rcases not_or.mp h3r3 with ⟨h3d, h3r4⟩
  rcases not_or.mp h3r4 with ⟨h3e, h3r5⟩; rcases not_or.mp h3r5 with ⟨h3f, h3r6⟩
  rcases not_or.mp h3r6 with ⟨h3g, h3h⟩
  exact False.elim (hInt64PrimWp_false_of_ne h1 h2a h2b h2c
    h3a h3b h3c h3d h3e h3f h3g h3h h4 hwp)

public theorem hIntPrimWp_retTy {rt : BitVec 64} {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {σ : HState}
    (hp : isPhase1IntPrim op ws.length retTy = true)
    (hwp : HIntPrimWp rt op ws K σ) :
    HIntPrimWp rt op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ns_ret_ty

/-! ## 2. Extended `ByteArray.*`, `Array.*`, `String.*` Return-Width Refinement -/

public theorem hByteArrayPrimExtWp_retTy {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1ByteArrayPrim op ws.length retTy = true)
    (hwp : HByteArrayPrimExtWp op ws K X σ) :
    HByteArrayPrimExtWp op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

private theorem hArrayUsetWp_retTy {arr idx v : BitVec 64} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {σ : HState} (hwp : HArrayUsetWp arr idx v K σ) :
    HArrayUsetWp arr idx v (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ns_ret_ty

public theorem hArrayPrimExtWp_retTy {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1ArrayPrim op ws.length retTy = true)
    (hwp : HArrayPrimExtWp op ws K X σ) :
    HArrayPrimExtWp op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

private theorem hStringPosOpRet {op : BitVec 64} {rw : Nat} {ws wi we : Word}
    {retTy : LcTy} (hw : retTy.width = rw) {K : HPost} {X : HXPost} {σ : HState}
    (hwp : hStrPosOpBody op rw ws wi we K X σ) :
    hStrPosOpBody op rw ws wi we (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

private theorem hStrToList_retTy {w0 : Word} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {σ : HState}
    (hwp : match w0.toBV64? with
      | none => False
      | some s =>
        ∃ sObj ∈ σ.objs, sObj.addr = s ∧ StrCanon sObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
          (sObj.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧ lcnfHeapClosed σ.objs ∧
            RcSound s σ.objs) ∧
          let cps := utf8DecodeFrom (strPayload sObj) 0
          24 * cps.length ≤ σ.st.rem ∧
          ∀ res st' resObjs objs',
            st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
            ExclListMem res cps resObjs → DecObjRel s σ.objs objs' →
            K (Word.i64 res) { σ with st := st', objs := resObjs ++ objs' }) :
    match w0.toBV64? with
      | none => False
      | some s =>
        ∃ sObj ∈ σ.objs, sObj.addr = s ∧ StrCanon sObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
          (sObj.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧ lcnfHeapClosed σ.objs ∧
            RcSound s σ.objs) ∧
          let cps := utf8DecodeFrom (strPayload sObj) 0
          24 * cps.length ≤ σ.st.rem ∧
          ∀ res st' resObjs objs',
            st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
            ExclListMem res cps resObjs → DecObjRel s σ.objs objs' →
            (Word.i64 res).1 = retTy.toTTy ∧
              K (Word.i64 res) { σ with st := st', objs := resObjs ++ objs' } := by
  have heq : Ty.bits 64 = retTy.toTTy := congrArg Ty.bits hw64.symm
  cases hw0 : w0.toBV64? with
  | none => rw [hw0] at hwp; cases hwp
  | some _ =>
    rw [hw0] at hwp; dsimp only at hwp ⊢
    rcases hwp with ⟨sObj, hso, hsa, hsc, hwf, hrc, hmem, hk⟩
    exact ⟨sObj, hso, hsa, hsc, hwf, hrc, hmem,
      fun res st' resObjs objs' h1 h2 h3 h4 =>
        ⟨heq, hk res st' resObjs objs' h1 h2 h3 h4⟩⟩

private theorem hStrOfList_retTy {w0 : Word} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {X : HXPost} {σ : HState}
    (hwp : match w0.toBV64? with
      | none => False
      | some cs =>
        ∃ cps, IsListInHeap σ.objs cs cps ∧ (∀ o ∈ σ.objs, o.Wf) ∧
          (cs ≠ 1#64 → ∃ o ∈ σ.objs, o.addr = cs ∧
            (o.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧
              lcnfHeapClosed σ.objs ∧ RcSound cs σ.objs)) ∧
          let bs := utf8EncodeList cps
          if strMaxCap ≤ bs.length then X panicCapCode σ
          else
            canAllocBytes σ.st (strAllocBytes (bs.length + 1)) ∧
            ∀ r st' objs',
              r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
              let rObj := mkStrObj r 1#32 (bs.length + 1) bs (cps.length % 2 ^ 64)
              StrCanon rObj → DecObjRel cs σ.objs objs' →
              K (Word.i64 r) { σ with st := st', objs := rObj :: objs' }) :
    match w0.toBV64? with
      | none => False
      | some cs =>
        ∃ cps, IsListInHeap σ.objs cs cps ∧ (∀ o ∈ σ.objs, o.Wf) ∧
          (cs ≠ 1#64 → ∃ o ∈ σ.objs, o.addr = cs ∧
            (o.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧
              lcnfHeapClosed σ.objs ∧ RcSound cs σ.objs)) ∧
          let bs := utf8EncodeList cps
          if strMaxCap ≤ bs.length then X panicCapCode σ
          else
            canAllocBytes σ.st (strAllocBytes (bs.length + 1)) ∧
            ∀ r st' objs',
              r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
              let rObj := mkStrObj r 1#32 (bs.length + 1) bs (cps.length % 2 ^ 64)
              StrCanon rObj → DecObjRel cs σ.objs objs' →
              (Word.i64 r).1 = retTy.toTTy ∧
                K (Word.i64 r) { σ with st := st', objs := rObj :: objs' } := by
  have heq : Ty.bits 64 = retTy.toTTy := congrArg Ty.bits hw64.symm
  cases hw0 : w0.toBV64? with
  | none => rw [hw0] at hwp; cases hwp
  | some _ =>
    rw [hw0] at hwp; dsimp only at hwp ⊢
    rcases hwp with ⟨cps, hl, hwf, hrc, hrest⟩
    refine ⟨cps, hl, hwf, hrc, ?_⟩
    try dsimp only at hrest ⊢
    by_cases hcap : strMaxCap ≤ (utf8EncodeList cps).length
    · rw [ite_eq_left hcap] at hrest ⊢; exact hrest
    · rw [ite_eq_right hcap] at hrest ⊢
      exact ⟨hrest.1, fun r st' objs' h1 h2 h3 h4 h5 h6 =>
        ⟨heq, hrest.2 r st' objs' h1 h2 h3 h4 h5 h6⟩⟩

private theorem hStrPush_retTy {w0 w1 : Word} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {X : HXPost} {σ : HState}
    (hwp : match w0.toBV64?, w1.toBits? 32 with
      | some s, some c =>
        ∃ (k : Nat) (hk : k < σ.objs.length),
          let sObj := σ.objs[k]'hk
          sObj.addr = s ∧ StrCanon sObj ∧
          let bs := strPayload sObj ++ utf8EncodeBytes c.toNat
          if strMaxCap ≤ bs.length then X panicCapCode σ
          else
            let inPlace := sObj.rc = 1#32 ∧ bs.length + 1 ≤ sObj.cap
            let newCap := if inPlace then sObj.cap
              else strGrowCap sObj.rc sObj.cap (bs.length + 1)
            (¬ inPlace → canAllocBytes σ.st (strAllocBytes newCap) ∧
              (sObj.rc = 1#32 → 1 ≤ σ.st.workCap)) ∧
            ∀ r st',
              r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
              (inPlace → r = s ∧ st' = σ.st) →
              let rObj := mkStrObj r 1#32 newCap bs ((sObj.strLen + 1) % 2 ^ 64)
              StrCanon rObj →
              let objs' :=
                if sObj.rc = 1#32 then σ.objs.set k rObj
                else rObj :: σ.objs.set k (sObj.withRc (decNonExclRc sObj.rc))
              K (Word.i64 r) { σ with st := st', objs := objs' }
      | _, _ => False) :
    match w0.toBV64?, w1.toBits? 32 with
      | some s, some c =>
        ∃ (k : Nat) (hk : k < σ.objs.length),
          let sObj := σ.objs[k]'hk
          sObj.addr = s ∧ StrCanon sObj ∧
          let bs := strPayload sObj ++ utf8EncodeBytes c.toNat
          if strMaxCap ≤ bs.length then X panicCapCode σ
          else
            let inPlace := sObj.rc = 1#32 ∧ bs.length + 1 ≤ sObj.cap
            let newCap := if inPlace then sObj.cap
              else strGrowCap sObj.rc sObj.cap (bs.length + 1)
            (¬ inPlace → canAllocBytes σ.st (strAllocBytes newCap) ∧
              (sObj.rc = 1#32 → 1 ≤ σ.st.workCap)) ∧
            ∀ r st',
              r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
              (inPlace → r = s ∧ st' = σ.st) →
              let rObj := mkStrObj r 1#32 newCap bs ((sObj.strLen + 1) % 2 ^ 64)
              StrCanon rObj →
              let objs' :=
                if sObj.rc = 1#32 then σ.objs.set k rObj
                else rObj :: σ.objs.set k (sObj.withRc (decNonExclRc sObj.rc))
              (Word.i64 r).1 = retTy.toTTy ∧
                K (Word.i64 r) { σ with st := st', objs := objs' }
      | _, _ => False := by
  have heq : Ty.bits 64 = retTy.toTTy := congrArg Ty.bits hw64.symm
  cases hw0 : w0.toBV64? with
  | none => rw [hw0] at hwp; cases hwp
  | some _ =>
    rw [hw0] at hwp
    cases hw1 : w1.toBits? 32 with
    | none => rw [hw1] at hwp; cases hwp
    | some c =>
      rw [hw1] at hwp; dsimp only at hwp ⊢
      rcases hwp with ⟨k, hk, ha, hc, hrest⟩
      refine ⟨k, hk, ha, hc, ?_⟩
      try dsimp only at hrest ⊢
      by_cases hcap : strMaxCap ≤ (strPayload σ.objs[k] ++ utf8EncodeBytes c.toNat).length
      · rw [ite_eq_left hcap] at hrest ⊢; exact hrest
      · rw [ite_eq_right hcap] at hrest ⊢
        exact ⟨hrest.1, fun r st' h1 h2 h3 h4 h5 h6 =>
          ⟨heq, hrest.2 r st' h1 h2 h3 h4 h5 h6⟩⟩

private theorem hStrCompare_retTy {w0 w1 : Word} {retTy : LcTy} (hw8 : retTy.width = 8)
    {K : HPost} {σ : HState}
    (hwp : match w0.toBV64?, w1.toBV64? with
      | some s1, some s2 =>
        if s1 = s2 then K (Word.i8 ((strCmpOpVal 2#64 [] []).setWidth 8)) σ
        else ∃ s1Obj ∈ σ.objs, s1Obj.addr = s1 ∧ StrCanon s1Obj ∧
          ∃ s2Obj ∈ σ.objs, s2Obj.addr = s2 ∧ StrCanon s2Obj ∧
            K (Word.i8 ((strCmpOpVal 2#64 (strPayload s1Obj) (strPayload s2Obj)).setWidth 8)) σ
      | _, _ => False) :
    match w0.toBV64?, w1.toBV64? with
      | some s1, some s2 =>
        if s1 = s2 then
          (Word.i8 ((strCmpOpVal 2#64 [] []).setWidth 8)).1 = retTy.toTTy ∧
            K (Word.i8 ((strCmpOpVal 2#64 [] []).setWidth 8)) σ
        else ∃ s1Obj ∈ σ.objs, s1Obj.addr = s1 ∧ StrCanon s1Obj ∧
          ∃ s2Obj ∈ σ.objs, s2Obj.addr = s2 ∧ StrCanon s2Obj ∧
            (Word.i8 ((strCmpOpVal 2#64 (strPayload s1Obj) (strPayload s2Obj)).setWidth 8)).1 =
              retTy.toTTy ∧
            K (Word.i8 ((strCmpOpVal 2#64 (strPayload s1Obj) (strPayload s2Obj)).setWidth 8)) σ
      | _, _ => False := by
  have heq : Ty.bits 8 = retTy.toTTy := congrArg Ty.bits hw8.symm
  cases hw0 : w0.toBV64? with
  | none => rw [hw0] at hwp; cases hwp
  | some bv0 =>
    rw [hw0] at hwp
    cases hw1 : w1.toBV64? with
    | none => rw [hw1] at hwp; cases hwp
    | some bv1 =>
      rw [hw1] at hwp; dsimp only at hwp ⊢
      by_cases hsq : bv0 = bv1
      · rw [ite_eq_left hsq] at hwp ⊢; exact ⟨heq, hwp⟩
      · rw [ite_eq_right hsq] at hwp ⊢
        rcases hwp with ⟨s1, hs1, ha1, hc1, s2, hs2, ha2, hc2, hk⟩
        exact ⟨s1, hs1, ha1, hc1, s2, hs2, ha2, hc2, ⟨heq, hk⟩⟩

public theorem hStringPrimExtWp_retTy {parts : List String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1StringPrim parts ws.length retTy = true)
    (hwp : HStringPrimExtWp parts ws K X σ) :
    HStringPrimExtWp parts ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  by_cases h1 : parts = ["toListImpl"] ∨ parts = ["data"]
  · rcases h1 with rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | _⟩ <;> try exact False.elim hwp
      exact hStrToList_retTy (beq_iff_eq.mp hp) hwp)
  by_cases h2 : parts = ["ofList"] ∨ parts = ["mk"]
  · rcases h2 with rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | _⟩ <;> try exact False.elim hwp
      exact hStrOfList_retTy (beq_iff_eq.mp hp) hwp)
  by_cases h3 : parts = ["push"]
  · subst h3
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim hwp
    exact hStrPush_retTy (beq_iff_eq.mp hp) hwp
  by_cases h4 : parts = ["compare"]
  · subst h4
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim hwp
    exact hStrCompare_retTy (beq_iff_eq.mp hp) hwp
  by_cases h5 : parts = ["Pos", "Raw", "get"] ∨ parts = ["Pos", "Raw", "get!"] ∨
      parts = ["get"] ∨ parts = ["get!"] ∨ parts = ["Internal", "get"]
  · rcases h5 with rfl | rfl | rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim hwp
      exact hStringPosOpRet (beq_iff_eq.mp hp) hwp)
  by_cases h6 :
      parts = ["Pos", "Raw", "get'"] ∨ parts = ["get'"] ∨ parts = ["decodeChar"]
  · rcases h6 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim hwp
      exact hStringPosOpRet (beq_iff_eq.mp hp) hwp)
  by_cases h7 : parts = ["Pos", "Raw", "next"] ∨ parts = ["next"] ∨ parts = ["Internal", "next"]
  · rcases h7 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim hwp
      exact hStringPosOpRet (beq_iff_eq.mp hp) hwp)
  by_cases h8 : parts = ["Pos", "Raw", "next'"] ∨ parts = ["Pos", "next"]
  · rcases h8 with rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim hwp
      exact hStringPosOpRet (beq_iff_eq.mp hp) hwp)
  by_cases h9 :
      parts = ["Pos", "Raw", "atEnd"] ∨ parts = ["atEnd"] ∨ parts = ["Internal", "atEnd"]
  · rcases h9 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim hwp
      exact hStringPosOpRet (beq_iff_eq.mp hp) hwp)
  by_cases h10 : parts = ["Pos", "Raw", "isValid"]
  · subst h10
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim hwp
    exact hStringPosOpRet (beq_iff_eq.mp hp) hwp
  by_cases h11 :
      parts = ["Pos", "Raw", "extract"] ∨ parts = ["extract"] ∨ parts = ["Internal", "extract"]
  · rcases h11 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim hwp
      exact hStringPosOpRet (beq_iff_eq.mp hp) hwp)
  by_cases h12 : parts = ["getUTF8Byte"] ∨ parts = ["getUtf8Byte"] ∨
      parts = ["Internal", "getUTF8Byte"]
  · rcases h12 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim hwp
      exact hStringPosOpRet (beq_iff_eq.mp hp) hwp)
  unfold HStringPrimExtWp HStringPrimExtWp.match_3 at hwp
  dsimp only at hwp
  rcases parts with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩
  · dsimp only [isPhase1StringPrim] at hp; cases hp
  · simp only [List.cons.injEq, and_true, not_or] at h1 h2 h3 h4 h5 h6 h7 h9 h11 h12
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
    exfalso; revert hwp
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            first
              | exact h1.1 hc | exact h1.2 hc | exact h2.1 hc | exact h2.2 hc
              | exact h3 hc | exact h4 hc | exact h5.2.2.1 hc | exact h5.2.2.2.1 hc
              | exact h6.2.1 hc | exact h6.2.2 hc | exact h7.2.1 hc | exact h9.2.1 hc
              | exact h11.2.1 hc | exact h12.1 hc | exact h12.2.1 hc
              | (subst hc; cases h))
          (fun _ => ?_))
  · simp only [List.cons.injEq, and_true, not_or, not_and] at h5 h7 h8 h9 h11 h12
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
    exfalso; revert hwp
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            subst hc; revert h
            repeat first
              | exact False.elim
              | (refine dite_true_false
                  (fun hc2 h2 => by
                    first
                      | exact h5.2.2.2.2 rfl hc2 | exact h7.2.2 rfl hc2 | exact h9.2.2 rfl hc2
                      | exact h11.2.2 rfl hc2 | exact h12.2.2 rfl hc2 | exact h8.2 rfl hc2
                      | (subst hc2; cases h2))
                  (fun _ => ?_)))
          (fun _ => ?_))
  · simp only [List.cons.injEq, and_true, not_or, not_and] at h5 h6 h7 h8 h9 h10 h11
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
    exfalso; revert hwp
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            subst hc; revert h
            repeat first
              | exact False.elim
              | (refine dite_true_false
                  (fun hc2 h2 => by
                    subst hc2; revert h2
                    repeat first
                      | exact False.elim
                      | (refine dite_true_false
                          (fun hc3 h3 => by
                            first
                              | exact h5.1 rfl rfl hc3 | exact h5.2.1 rfl rfl hc3
                              | exact h6.1 rfl rfl hc3 | exact h7.1 rfl rfl hc3
                              | exact h8.1 rfl rfl hc3 | exact h9.1 rfl rfl hc3
                              | exact h10 rfl rfl hc3 | exact h11.1 rfl rfl hc3
                              | (subst hc3; cases h3))
                          (fun _ => ?_)))
                  (fun _ => ?_)))
          (fun _ => ?_))
  · dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
    exfalso; revert hwp
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            subst hc; revert h
            repeat first
              | exact False.elim
              | (refine dite_true_false
                  (fun hc2 h2 => by
                    subst hc2; revert h2
                    repeat first
                      | exact False.elim
                      | (refine dite_true_false
                          (fun hc3 h3 => by subst hc3; cases h3)
                          (fun _ => ?_)))
                  (fun _ => ?_)))
          (fun _ => ?_))

/-! ## 3. Unified `hPrim_wp_retTy` -/

private theorem hPrim_wp_uint_eq {rt : BitVec 64} {name ty op : String} {ws : List Word}
    {K : HPost} {X : HXPost} {σ : HState} {w : Nat}
    (hsp : splitDot name = [ty, op]) (hu : uintWidth? ty = some w) :
    HPrim.wp rt name ws K X σ ↔
      (if op = "repr" then
        match ws with
        | [wa] =>
          HUintPrimWp rt w "toNat" [wa]
            (fun nw σ1 =>
              match nw.toBV64? with | some n => HNatReprFastWp n K X σ1 | none => False) σ
        | _ => False
      else HUintPrimWp rt w op ws K σ) := by
  rcases uintWidth?_tags hu with rfl | rfl | rfl | rfl | rfl
  all_goals
    (dsimp only [uintWidth?] at hu; cases hu
     unfold HPrim.wp; rw [hsp]
     by_cases hrepr : op = "repr"
     · subst hrepr
       rcases ws with _ | ⟨wa, _ | _⟩ <;> rfl
     · have hne : (op == "repr") = false := beq_false_of_ne hrepr
       change (if (op == "repr") = true then _ else HUintPrimWp rt _ op ws K σ) ↔ _
       rw [hne, ite_eq_right Bool.false_ne_true, ite_eq_right hrepr])

private theorem hPrim_uint_case_ext {rt : BitVec 64} {name ty op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hsp : splitDot name = [ty, op])
    (hp : (match uintWidth? ty with
      | some w => isPhase1UintPrim w op ws.length retTy
      | none => false) = true)
    (hwp : HPrim.wp rt name ws K X σ) :
    HPrim.wp rt name ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  cases hu : uintWidth? ty with
  | none => rw [hu] at hp; cases hp
  | some w =>
    rw [hPrim_wp_uint_eq hsp hu] at hwp ⊢
    rw [hu] at hp
    dsimp only at hp
    by_cases hrepr : op = "repr"
    · subst hrepr
      rw [ite_eq_left rfl] at hwp ⊢
      rcases ws with _ | ⟨wa, _ | _⟩ <;> try exact False.elim hwp
      unfold isPhase1UintPrim at hp
      have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
      refine hUintToNatWp_mono_ext (fun nw σ1 hnat => ?_) hwp
      cases hn : nw.toBV64? with
      | none => rw [hn] at hnat; ns_reduce_opt at hnat; cases hnat
      | some _ =>
        rw [hn] at hnat; ns_reduce_opt at hnat ⊢; exact hNatReprFastWp_retTy hw64 hnat
    · rw [ite_eq_right hrepr] at hwp ⊢
      exact hUintPrimWp_retTy hp hwp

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
  by_cases hsplit : ∃ rest, splitDot name = "String" :: rest
  · rcases hsplit with ⟨rest, hsp⟩
    unfold isPhase1Prim at hp
    unfold HPrim.wp at hwp ⊢
    rw [hsp] at hp hwp ⊢
    try dsimp only at hp hwp ⊢
    exact Or.imp (hStringPrimWp_retTy hp) (hStringPrimExtWp_retTy hp) hwp
  · have hnoStr : ∀ rest, splitDot name ≠ "String" :: rest := fun rest h => hsplit ⟨rest, h⟩
    cases hsp : splitDot name with
    | nil =>
      unfold isPhase1Prim at hp; rw [hsp] at hp; cases hp
    | cons p0 rest =>
      have hstr : p0 ≠ "String" := fun he => hnoStr rest (by rw [hsp, he])
      rcases rest with _ | ⟨p1, rest2⟩
      · by_cases hg : p0 = "getObjTagNat"
        · subst hg
          unfold isPhase1Prim at hp; rw [hsp] at hp
          have hw64 : retTy.width = 64 := by
            change ((ws.length == 1 || ws.length == 2) && retTy.width == 64) = true at hp
            exact beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hp).2
          unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
          rcases ws with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try exact False.elim hwp
          · exact hPrim_getObjTagNat_ret hw64 hwp
          · exact hPrim_getObjTagNat_ret hw64 hwp
        · unfold isPhase1Prim at hp; rw [hsp] at hp
          unfold isPhase1Prim.match_3 at hp
          dsimp only [isPhase1StringPrim._sparseCasesOn_1,
            isPhase1StringPrim._sparseCasesOn_2] at hp
          exfalso; revert hp
          repeat first
            | (intro hp; cases hp)
            | (refine dite_bool_true_false
                (fun hc h => by
                  first
                    | exact hstr hc | exact hg hc
                    | (subst hc; cases h))
                (fun _ => ?_))
      · rcases rest2 with _ | ⟨p2, rest3⟩
        · by_cases hnat : p0 = "Nat"
          · subst hnat
            unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
            rw [hsp] at hp hwp ⊢; try dsimp only at hp hwp ⊢
            exact hNatPrimWp_retTy hp hwp
          by_cases harr : p0 = "Array"
          · subst harr
            unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
            rw [hsp] at hp hwp ⊢; try dsimp only at hp hwp ⊢
            exact Or.imp (hArrayPrimWp_retTy hp) (hArrayPrimExtWp_retTy hp) hwp
          by_cases hba : p0 = "ByteArray"
          · subst hba
            unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
            rw [hsp] at hp hwp ⊢; try dsimp only at hp hwp ⊢
            exact Or.imp (hByteArrayPrimWp_retTy hp) (hByteArrayPrimExtWp_retTy hp) hwp
          by_cases hch : p0 = "Char"
          · subst hch
            unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
            rw [hsp] at hp hwp ⊢; try dsimp only at hp hwp ⊢
            exact hCharPrimWp_retTy hp hwp
          by_cases hi : p0 = "Int"
          · subst hi
            unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
            rw [hsp] at hp hwp ⊢; try dsimp only at hp hwp ⊢
            exact hIntPrimWp_retTy hp hwp
          by_cases hi64 : p0 = "Int64"
          · subst hi64
            unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
            rw [hsp] at hp hwp ⊢; try dsimp only at hp hwp ⊢
            exact hInt64PrimWp_retTy hp hwp
          by_cases hoob : p0 = "outOfBounds" ∧ p1 = "_redArg"
          · rcases hoob with ⟨rfl, rfl⟩
            unfold isPhase1Prim at hp; rw [hsp] at hp
            have hw64 : retTy.width = 64 := by
              change (ws.length == 1 && retTy.width == 64) = true at hp
              exact beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hp).2
            unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
            rcases ws with _ | ⟨w0, _ | _⟩ <;> try exact False.elim hwp
            change (match w0.toBV64? with
              | none => False
              | some v =>
                (v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ σ.objs, o.addr = v ∧ o.Wf) ∧
                K w0 { σ with objs := if v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 then σ.objs
                  else σ.objs.map fun o =>
                    if o.addr = v then o.withRc (incRcVal o.rc) else o }) at hwp
            change (match w0.toBV64? with
              | none => False
              | some v =>
                (v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ σ.objs, o.addr = v ∧ o.Wf) ∧
                w0.1 = retTy.toTTy ∧
                K w0 { σ with objs := if v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 then σ.objs
                  else σ.objs.map fun o =>
                    if o.addr = v then o.withRc (incRcVal o.rc) else o })
            cases hbv : w0.toBV64? with
            | none => rw [hbv] at hwp; cases hwp
            | some v =>
              rw [hbv] at hwp; dsimp only at hwp ⊢
              rcases hwp with ⟨hv, hk⟩
              refine ⟨hv, ?_, hk⟩
              rcases w0 with ⟨t, val⟩
              cases t with
              | bits m =>
                by_cases hm64 : m = 64
                · subst hm64; exact congrArg Ty.bits hw64.symm
                · exfalso; revert hbv
                  unfold Word.toBV64? Word.toBV64?.match_1
                  dsimp only [Word.toBV64?._sparseCasesOn_1]
                  rw [dite_eq_right hm64]
                  intro hbv; cases hbv
              | _ => cases hbv
          cases hu : uintWidth? p0 with
          | none =>
            unfold isPhase1Prim at hp; rw [hsp] at hp
            unfold isPhase1Prim.match_3 at hp
            dsimp only [isPhase1StringPrim._sparseCasesOn_1,
              isPhase1StringPrim._sparseCasesOn_2] at hp
            exfalso; revert hp
            repeat first
              | (intro hp; cases hp)
              | (intro hp; rw [hu] at hp; ns_reduce_opt at hp; cases hp)
              | (refine dite_bool_true_false
                  (fun hc h => by
                    first
                      | exact hnat hc | exact harr hc | exact hstr hc | exact hba hc
                      | exact hch hc | exact hi hc | exact hi64 hc
                      | (subst hc
                         revert h
                         repeat first
                           | (intro h; cases h)
                           | (refine dite_bool_true_false
                               (fun hc2 h2 => by
                                 first
                                   | exact hoob ⟨rfl, hc2⟩
                                   | (subst hc2; cases h2))
                               (fun _ => ?_)))
                      | (subst hc; rw [hu] at h; cases h))
                  (fun _ => ?_))
          | some w =>
            have hp' : (match uintWidth? p0 with
              | some w => isPhase1UintPrim w p1 ws.length retTy
              | none => false) = true := by
              rcases uintWidth?_tags hu with rfl | rfl | rfl | rfl | rfl
              all_goals
                unfold isPhase1Prim at hp; rw [hsp] at hp; exact hp
            exact hPrim_uint_case_ext hsp hp' hwp
        · rcases rest3 with _ | ⟨p3, rest4⟩
          · by_cases hsys : p0 = "System" ∧ p1 = "Platform" ∧ p2 = "getNumBits"
            · rcases hsys with ⟨rfl, rfl, rfl⟩
              unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
              rw [hsp] at hp hwp ⊢; try dsimp only at hp hwp ⊢
              exact ⟨congrArg Ty.bits (beq_iff_eq.mp hp).symm, hwp⟩
            · unfold isPhase1Prim at hp; rw [hsp] at hp
              unfold isPhase1Prim.match_3 at hp
              dsimp only [isPhase1StringPrim._sparseCasesOn_1,
                isPhase1StringPrim._sparseCasesOn_2] at hp
              exfalso; revert hp
              repeat first
                | (intro hp; cases hp)
                | (refine dite_bool_true_false
                    (fun hc h => by
                      first
                        | exact hstr hc
                        | (subst hc; revert h
                           repeat first
                             | (intro h; cases h)
                             | (refine dite_bool_true_false
                                 (fun hc2 h2 => by
                                   subst hc2; revert h2
                                   repeat first
                                     | (intro h2; cases h2)
                                     | (refine dite_bool_true_false
                                         (fun hc3 h3 => by
                                           first
                                             | exact hsys ⟨rfl, rfl, hc3⟩
                                             | (subst hc3; cases h3))
                                         (fun _ => ?_)))
                                 (fun _ => ?_))))
                    (fun _ => ?_))
          · unfold isPhase1Prim at hp; rw [hsp] at hp
            unfold isPhase1Prim.match_3 at hp
            dsimp only [isPhase1StringPrim._sparseCasesOn_1,
              isPhase1StringPrim._sparseCasesOn_2] at hp
            exfalso; revert hp
            repeat first
              | (intro hp; cases hp)
              | (refine dite_bool_true_false
                  (fun hc h => by
                    first
                      | exact hstr hc
                      | (subst hc; revert h
                         repeat first
                           | (intro h; cases h)
                           | (refine dite_bool_true_false
                               (fun hc2 h2 => by
                                 subst hc2; revert h2
                                 repeat first
                                   | (intro h2; cases h2)
                                   | (refine dite_bool_true_false
                                       (fun hc3 h3 => by subst hc3; cases h3)
                                       (fun _ => ?_)))
                               (fun _ => ?_))))
                  (fun _ => ?_))

end LeanQbe.T.LeanLCNF.Sem
