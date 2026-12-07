module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound3a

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
  unfold HUintPrimWp uintPure? at h ⊢
  dsimp only at h ⊢
  cases ha : wa.toBits? w with
  | none => simp [ha] at h
  | some av =>
    simp only [ha] at h ⊢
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
  | none => simp [hn] at hwp
  | some a =>
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at hwp ⊢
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
    · simp [HCharPrimWp] at hwp
    · simp [HCharPrimWp] at hwp
    · exact hCharOfNatAux_retTy (beq_iff_eq.mp hp) hwp
    · simp [HCharPrimWp] at hwp
  · ret_ty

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
  split at hwp <;> first
    | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
    | exact absurd rfl h9 | exact absurd rfl h13 | exact absurd rfl h16 | exact False.elim hwp

private theorem hIntAddSubCmpWp_retTy {rt : BitVec 64} {code : Nat} {a b : BitVec 64}
    {resW : Nat} {retTy : LcTy} (hw : retTy.width = resW) {K : HPost} {σ : HState}
    (hwp : HIntAddSubCmpWp rt code a b resW K σ) :
    HIntAddSubCmpWp rt code a b resW (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ret_ty

private theorem hIntMulDivWp_retTy {rt : BitVec 64} {code : Nat} {a b : BitVec 64}
    {resW : Nat} {retTy : LcTy} (hw : retTy.width = resW) {K : HPost} {σ : HState}
    (hwp : HIntMulDivWp rt code a b resW K σ) :
    HIntMulDivWp rt code a b resW (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ret_ty

public theorem hInt64PrimWp_retTy {rt : BitVec 64} {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {σ : HState}
    (hp : isPhase1Int64Prim op ws.length retTy = true)
    (hwp : HInt64PrimWp rt op ws K σ) :
    HInt64PrimWp rt op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  unfold HInt64PrimWp at hwp ⊢
  by_cases h1 : op = "ofNat"
  · subst h1
    rcases ws with _ | ⟨wa, _ | _⟩ <;> try exact False.elim hwp
    unfold isPhase1Int64Prim at hp
    exact hUintOfNatWp_retTy (beq_iff_eq.mp hp) hwp
  by_cases h2 : op = "decEq" ∨ op = "decLt" ∨ op = "decLe"
  · rcases h2 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim hwp
      unfold isPhase1Int64Prim at hp
      have hw8 : retTy.width = 8 := beq_iff_eq.mp hp
      cases ha : wa.toBits? 64 with
      | none => simp [ha] at hwp
      | some a => cases hb : wb.toBits? 64 with
        | none => simp [ha, hb] at hwp
        | some b => simp only [ha, hb] at hwp ⊢; exact ⟨congrArg Ty.bits hw8.symm, hwp⟩)
  by_cases h3 : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "land" ∨
      op = "lor" ∨ op = "xor" ∨ op = "neg" ∨ op = "complement"
  · rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine hUintPrimWp_retTy ?_ hwp
      unfold isPhase1Int64Prim at hp
      unfold isPhase1UintPrim
      rcases ws with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hp ⊢ <;> exact hp
  by_cases h4 : op = "toInt"
  · subst h4
    rcases ws with _ | ⟨wa, _ | _⟩ <;> try exact False.elim hwp
    unfold isPhase1Int64Prim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases ha : wa.toBits? 64 with
    | none => simp [ha] at hwp
    | some x =>
      simp only [ha] at hwp ⊢
      split at hwp
      · next hsm => rw [ite_eq_left hsm]; exact ⟨congrArg Ty.bits hw64.symm, hwp⟩
      · next hsm => rw [ite_eq_right hsm]; exact hIntConvWp_retTy hw64 hwp
  have hne : op ≠ "ofNat" ∧ op ≠ "decEq" ∧ op ≠ "decLt" ∧ op ≠ "decLe" ∧ op ≠ "add" ∧
      op ≠ "sub" ∧ op ≠ "mul" ∧ op ≠ "land" ∧ op ≠ "lor" ∧ op ≠ "xor" ∧ op ≠ "neg" ∧
      op ≠ "complement" ∧ op ≠ "toInt" := by
    clear hwp hp K σ; simp_all
  simp [hne] at hwp

public theorem hIntPrimWp_retTy {rt : BitVec 64} {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {σ : HState}
    (hp : isPhase1IntPrim op ws.length retTy = true)
    (hwp : HIntPrimWp rt op ws K σ) :
    HIntPrimWp rt op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ret_ty

/-! ## 2. Extended `ByteArray.*`, `Array.*`, `String.*` Return-Width Refinement -/

public theorem hByteArrayPrimExtWp_retTy {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1ByteArrayPrim op ws.length retTy = true)
    (hwp : HByteArrayPrimExtWp op ws K X σ) :
    HByteArrayPrimExtWp op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ret_ty

private theorem hArrayUsetWp_retTy {arr idx v : BitVec 64} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {σ : HState} (hwp : HArrayUsetWp arr idx v K σ) :
    HArrayUsetWp arr idx v (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ret_ty

public theorem hArrayPrimExtWp_retTy {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1ArrayPrim op ws.length retTy = true)
    (hwp : HArrayPrimExtWp op ws K X σ) :
    HArrayPrimExtWp op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ret_ty

public theorem hStringPrimExtWp_retTy {parts : List String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1StringPrim parts ws.length retTy = true)
    (hwp : HStringPrimExtWp parts ws K X σ) :
    HStringPrimExtWp parts ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ret_ty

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
  rcases uintWidth?_tags hu with rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [uintWidth?] at hu; cases hu; by_cases hrepr : op = "repr" <;>
      (simp [HPrim.wp, hsp, uintWidth?, hrepr]; try (rcases ws with _ | ⟨wa, _ | _⟩ <;> rfl)))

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
      | none => simp [hn] at hnat
      | some _ => simp only [hn] at hnat ⊢; exact hNatReprFastWp_retTy hw64 hnat
    · rw [ite_eq_right hrepr] at hwp ⊢
      exact hUintPrimWp_retTy hp hwp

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
          unfold isPhase1Prim at hp
          rw [hsp] at hp
          unfold HPrim.wp at hwp ⊢
          rw [hsp] at hwp ⊢
          dsimp only [Option.bind] at hwp ⊢
          have hw64 : retTy.width = 64 := by
            simp only [Bool.and_eq_true] at hp
            exact beq_iff_eq.mp hp.2
          rcases ws with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try exact False.elim hwp
          · cases ha : a.toBV64? with
            | none => simp [ha] at hwp
            | some x =>
              simp only [ha] at hwp ⊢
              by_cases hsc : (x &&& 1#64) ≠ 0#64
              · rw [ite_eq_left hsc] at hwp ⊢; exact ⟨congrArg Ty.bits hw64.symm, hwp⟩
              · rw [ite_eq_right hsc] at hwp ⊢
                rcases hwp with ⟨o, hm, ha', hwf, hk⟩
                exact ⟨o, hm, ha', hwf, congrArg Ty.bits hw64.symm, hk⟩
          · cases hb : b.toBV64? with
            | none => simp [hb] at hwp
            | some x =>
              simp only [hb] at hwp ⊢
              by_cases hsc : (x &&& 1#64) ≠ 0#64
              · rw [ite_eq_left hsc] at hwp ⊢; exact ⟨congrArg Ty.bits hw64.symm, hwp⟩
              · rw [ite_eq_right hsc] at hwp ⊢
                rcases hwp with ⟨o, hm, ha', hwf, hk⟩
                exact ⟨o, hm, ha', hwf, congrArg Ty.bits hw64.symm, hk⟩
        · unfold isPhase1Prim at hp; rw [hsp] at hp
          simp [hstr, hg] at hp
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
          cases hu : uintWidth? p0 with
          | none =>
            unfold isPhase1Prim at hp; rw [hsp] at hp
            simp [hu] at hp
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
              by_cases h1 : p0 = "System"
              · subst h1
                by_cases h2 : p1 = "Platform"
                · subst h2
                  have h3 : p2 ≠ "getNumBits" := fun he => hsys ⟨rfl, rfl, he⟩
                  simp [h3] at hp
                · simp [h2] at hp
              · simp [hstr, h1] at hp
          · unfold isPhase1Prim at hp; rw [hsp] at hp
            simp [hstr] at hp

end LeanQbe.T.LeanLCNF.Sem
