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

private theorem hUintOfNatWp_mono_ext {rt : BitVec 64} {w : Nat} {wa : Word} {decAfter : Bool}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HUintOfNatWp rt w wa decAfter K₁ σ) : HUintOfNatWp rt w wa decAfter K₂ σ := by
  unfold HUintOfNatWp at h ⊢
  cases ha : wa.toBV64? with
  | none => simp [ha] at h
  | some a =>
    simp only [ha] at h ⊢
    cases decAfter
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hsc : ((a &&& 1#64) != 0#64) = true
      · rw [ite_eq_left hsc] at h ⊢; exact hK _ _ h
      · rw [ite_eq_right hsc] at h ⊢; exact hNatBitsSlowWp_mono_ext hK h
    · simp only [↓reduceIte] at h ⊢
      have hcont : ∀ r σ', HDecN a .tobject true 1 (K₁ r) σ' →
          HDecN a .tobject true 1 (K₂ r) σ' :=
        fun r σ' hc => HDecN_mono (hK r) 1 σ' hc
      by_cases hsc : ((a &&& 1#64) != 0#64) = true
      · rw [ite_eq_left hsc] at h ⊢; exact hcont _ _ h
      · rw [ite_eq_right hsc] at h ⊢; exact hNatBitsSlowWp_mono_ext hcont h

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

private theorem word_toWidth_ty {w : Nat} {r r' : Word} (h : r.toWidth w = some r') :
    r'.1 = .bits w := by
  rcases r with ⟨t, v⟩
  cases t with
  | bits m => simp [Word.toWidth] at h; rw [← h]
  | bool | float _ | pair _ _ => simp [Word.toWidth] at h

/-! ## 1. `Char.*`, `Int64.*`, `Int.*` Return-Width Refinement -/

public theorem hCharPrimWp_retTy {rt : BitVec 64} {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {σ : HState}
    (hp : isPhase1CharPrim op ws.length retTy = true)
    (hwp : HCharPrimWp rt op ws K σ) :
    HCharPrimWp rt op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  unfold HCharPrimWp at hwp ⊢
  by_cases h1 : op = "ofNat"
  · subst h1
    rcases ws with _ | ⟨wn, _ | _⟩ <;> try exact False.elim hwp
    unfold isPhase1CharPrim at hp
    have hw32 : retTy.width = 32 := beq_iff_eq.mp hp
    cases hn : wn.toBV64? with
    | none => simp [hn] at hwp
    | some n => simp only [hn] at hwp ⊢; exact ⟨congrArg Ty.bits hw32.symm, hwp⟩
  by_cases h2 : op = "ofNatAux"
  · subst h2
    rcases ws with _ | ⟨wn, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1CharPrim at hp
    have hw32 : retTy.width = 32 := beq_iff_eq.mp hp
    refine hUintOfNatWp_mono_ext (fun r σ' hr => ?_) hwp
    cases htw : r.toWidth 32 with
    | none => simp [htw] at hr
    | some r' =>
      simp only [htw] at hr ⊢
      exact ⟨(word_toWidth_ty htw).trans (congrArg Ty.bits hw32.symm), hr⟩
  by_cases h3 : op = "utf8Size"
  · subst h3
    rcases ws with _ | ⟨wc, _ | _⟩ <;> try exact False.elim hwp
    unfold isPhase1CharPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases hc : wc.toBits? 32 with
    | none => simp [hc] at hwp
    | some c => simp only [hc] at hwp ⊢; exact ⟨congrArg Ty.bits hw64.symm, hwp⟩
  simp [h1, h2, h3] at hwp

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
  · subst h1
    rcases hwp with ⟨aVal, ha, hc, hk⟩
    refine ⟨aVal, ha, hc, ?_⟩
    with_reducible exact forall5_const_ret heq hk
  by_cases h2 : code = 2
  · subst h2
    rcases hwp with ⟨aVal, ha, htn, hbig, hsm, hk⟩
    refine ⟨aVal, ha, htn, hbig, hsm, ?_⟩
    with_reducible exact forall5_const_ret heq hk
  by_cases h3 : code = 3
  · subst h3
    rcases hwp with ⟨z, hz, hnz, hk⟩
    refine ⟨z, hz, hnz, ?_⟩
    with_reducible exact forall5_const_ret heq hk
  by_cases h9 : code = 9
  · subst h9
    rcases hwp with ⟨z, hz, hnz, hk⟩
    refine ⟨z, hz, hnz, ?_⟩
    with_reducible exact forall5_const_ret heq hk
  by_cases h13 : code = 13
  · subst h13
    rcases hwp with ⟨hc, hk⟩
    refine ⟨hc, ?_⟩
    with_reducible exact forall5_const_ret heq hk
  by_cases h16 : code = 16
  · subst h16
    rcases hwp with ⟨z, hz, hk⟩
    exact ⟨z, hz, heq, hk⟩
  split at hwp <;>
    first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd rfl h3
    | exact absurd rfl h9
    | exact absurd rfl h13
    | exact absurd rfl h16
    | exact False.elim hwp

private theorem hIntAddSubCmpWp_retTy {rt : BitVec 64} {code : Nat} {a b : BitVec 64}
    {resW : Nat} {retTy : LcTy} (hw : retTy.width = resW) {K : HPost} {σ : HState}
    (hwp : HIntAddSubCmpWp rt code a b resW K σ) :
    HIntAddSubCmpWp rt code a b resW (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  rcases hwp with ⟨aVal, bVal, ha, hb, hscr, hmem, hlin, hk⟩
  exact ⟨aVal, bVal, ha, hb, hscr, hmem, hlin, fun res st' scr' objs' c1 c2 c3 c4 =>
    ⟨congrArg Ty.bits hw.symm, hk res st' scr' objs' c1 c2 c3 c4⟩⟩

private theorem hIntMulDivWp_retTy {rt : BitVec 64} {code : Nat} {a b : BitVec 64}
    {resW : Nat} {retTy : LcTy} (hw : retTy.width = resW) {K : HPost} {σ : HState}
    (hwp : HIntMulDivWp rt code a b resW K σ) :
    HIntMulDivWp rt code a b resW (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  rcases hwp with ⟨aVal, bVal, ha, hb, hmem, hscr, htn, hcan, hk⟩
  exact ⟨aVal, bVal, ha, hb, hmem, hscr, htn, hcan, fun res st' scr' objs' c1 c2 c3 c4 c5 =>
    ⟨congrArg Ty.bits hw.symm, hk res st' scr' objs' c1 c2 c3 c4 c5⟩⟩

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
  unfold HIntPrimWp at hwp ⊢
  by_cases h1 : op = "ofNat" ∨ op = "natAbs"
  · rcases h1 with rfl | rfl <;> (
      rcases ws with _ | ⟨wa, _ | _⟩ <;> try exact False.elim hwp
      unfold isPhase1IntPrim at hp
      have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
      cases ha : wa.toBV64? with
      | none => simp [ha] at hwp
      | some a =>
        simp only [ha] at hwp ⊢
        by_cases hsc : (a &&& 1#64) ≠ 0#64 ∧ (a >>> 63) = 0#64
        · rw [ite_eq_left hsc] at hwp ⊢; exact ⟨congrArg Ty.bits hw64.symm, hwp⟩
        · rw [ite_eq_right hsc] at hwp ⊢; exact hIntConvWp_retTy hw64 hwp)
  by_cases h2 : op = "add"
  · subst h2
    rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1IntPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases ha : wa.toBV64? with | none => simp [ha] at hwp | some a =>
    cases hb : wb.toBV64? with | none => simp [ha, hb] at hwp | some b =>
    simp only [ha, hb, ite_true] at hwp ⊢
    by_cases hsm : ((a &&& b) &&& 1#64) ≠ 0#64 ∧
        (a.sshiftRight 1 + b.sshiftRight 1 + BitVec.ofNat 64 (2 ^ 62)) <
          BitVec.ofNat 64 (2 ^ 63)
    · rw [ite_eq_left hsm] at hwp ⊢; exact ⟨congrArg Ty.bits hw64.symm, hwp⟩
    · rw [ite_eq_right hsm] at hwp ⊢; exact hIntAddSubCmpWp_retTy hw64 hwp
  by_cases h2b : op = "sub"
  · subst h2b
    rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1IntPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases ha : wa.toBV64? with | none => simp [ha] at hwp | some a =>
    cases hb : wb.toBV64? with | none => simp [ha, hb] at hwp | some b =>
    simp only [ha, hb, show ("sub" = "add") = False from by decide, ite_false] at hwp ⊢
    by_cases hsm : ((a &&& b) &&& 1#64) ≠ 0#64 ∧
        (a.sshiftRight 1 - b.sshiftRight 1 + BitVec.ofNat 64 (2 ^ 62)) <
          BitVec.ofNat 64 (2 ^ 63)
    · rw [ite_eq_left hsm] at hwp ⊢; exact ⟨congrArg Ty.bits hw64.symm, hwp⟩
    · rw [ite_eq_right hsm] at hwp ⊢; exact hIntAddSubCmpWp_retTy hw64 hwp
  by_cases h3 : op = "decEq" ∨ op = "decLt" ∨ op = "decLe"
  · rcases h3 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim hwp
      unfold isPhase1IntPrim at hp
      have hw8 : retTy.width = 8 := beq_iff_eq.mp hp
      cases ha : wa.toBV64? with
      | none => simp [ha] at hwp
      | some a => cases hb : wb.toBV64? with
        | none => simp [ha, hb] at hwp
        | some b =>
          simp only [ha, hb] at hwp ⊢
          by_cases hboth : ((a &&& b) &&& 1#64) ≠ 0#64
          · rw [ite_eq_left hboth] at hwp ⊢; exact ⟨congrArg Ty.bits hw8.symm, hwp⟩
          · rw [ite_eq_right hboth] at hwp ⊢; exact hIntAddSubCmpWp_retTy hw8 hwp)
  by_cases h4 : op = "negSucc" ∨ op = "neg"
  · rcases h4 with rfl | rfl <;> (
      rcases ws with _ | ⟨wa, _ | _⟩ <;> try exact False.elim hwp
      unfold isPhase1IntPrim at hp
      have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
      cases ha : wa.toBV64? with
      | none => simp [ha] at hwp
      | some a => simp only [ha] at hwp ⊢; exact hIntConvWp_retTy hw64 hwp)
  by_cases h5 : op = "decNonneg"
  · subst h5
    rcases ws with _ | ⟨wa, _ | _⟩ <;> try exact False.elim hwp
    unfold isPhase1IntPrim at hp
    have hw8 : retTy.width = 8 := beq_iff_eq.mp hp
    cases ha : wa.toBV64? with
    | none => simp [ha] at hwp
    | some a => simp only [ha] at hwp ⊢; exact hIntConvWp_retTy hw8 hwp
  by_cases h6 : op = "mul" ∨ op = "ediv" ∨ op = "emod" ∨ op = "tdiv" ∨ op = "tmod"
  · rcases h6 with rfl | rfl | rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim hwp
      unfold isPhase1IntPrim at hp
      have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
      cases ha : wa.toBV64? with
      | none => simp [ha] at hwp
      | some a => cases hb : wb.toBV64? with
        | none => simp [ha, hb] at hwp
        | some b => simp only [ha, hb] at hwp ⊢; exact hIntMulDivWp_retTy hw64 hwp)
  by_cases h7 : op = "divExact"
  · subst h7
    rcases ws with _ | ⟨wa, _ | ⟨wb, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1IntPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases ha : wa.toBV64? with
    | none => simp [ha] at hwp
    | some a => cases hb : wb.toBV64? with
      | none => simp [ha, hb] at hwp
      | some b => simp only [ha, hb] at hwp ⊢; exact hIntMulDivWp_retTy hw64 hwp
  have hne : op ≠ "ofNat" ∧ op ≠ "natAbs" ∧ op ≠ "add" ∧ op ≠ "sub" ∧
      op ≠ "decEq" ∧ op ≠ "decLt" ∧ op ≠ "decLe" ∧ op ≠ "negSucc" ∧
      op ≠ "neg" ∧ op ≠ "decNonneg" ∧ op ≠ "mul" ∧ op ≠ "ediv" ∧
      op ≠ "emod" ∧ op ≠ "tdiv" ∧ op ≠ "tmod" ∧ op ≠ "divExact" := by
    clear hwp hp K σ; simp_all
  simp [hne] at hwp

/-! ## 2. Extended `ByteArray.*`, `Array.*`, `String.*` Return-Width Refinement -/

public theorem hByteArrayPrimExtWp_retTy {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1ByteArrayPrim op ws.length retTy = true)
    (hwp : HByteArrayPrimExtWp op ws K X σ) :
    HByteArrayPrimExtWp op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  unfold HByteArrayPrimExtWp at hwp ⊢
  have hset : ∀ (unboxed : BitVec 64) (wba wi wb : Word), retTy.width = 64 →
      (match wba.toBV64?, wi.toBV64?, wb.toBits? 8 with
       | some ba, some idx, some b =>
         ∃ (k : Nat) (hk : k < σ.objs.length),
           let baObj := σ.objs[k]'hk
           baObj.addr = ba ∧ BaCanon baObj ∧
           let iNat :=
             if unboxed ≠ 0#64 then idx.toNat
             else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
             else baObj.arrSize
           if iNat ≥ baObj.arrSize then K (Word.i64 ba) σ
           else
             (baObj.rc ≠ 1#32 → canAllocBytes σ.st (baAllocBytes baObj.cap)) ∧
             ∀ r st',
               r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
               (baObj.rc = 1#32 → r = ba ∧ st' = σ.st) →
               let rObj := mkBaObj r 1#32 baObj.cap
                 (baObj.scalarData.set iNat (UInt8.ofNat b.toNat))
               BaCanon rObj →
               let objs' :=
                 if baObj.rc = 1#32 then σ.objs.set k rObj
                 else rObj :: σ.objs.set k (baObj.withRc (decNonExclRc baObj.rc))
               K (Word.i64 r) { σ with st := st', objs := objs' }
       | _, _, _ => False) →
      (match wba.toBV64?, wi.toBV64?, wb.toBits? 8 with
       | some ba, some idx, some b =>
         ∃ (k : Nat) (hk : k < σ.objs.length),
           let baObj := σ.objs[k]'hk
           baObj.addr = ba ∧ BaCanon baObj ∧
           let iNat :=
             if unboxed ≠ 0#64 then idx.toNat
             else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
             else baObj.arrSize
           if iNat ≥ baObj.arrSize then (Word.i64 ba).1 = retTy.toTTy ∧ K (Word.i64 ba) σ
           else
             (baObj.rc ≠ 1#32 → canAllocBytes σ.st (baAllocBytes baObj.cap)) ∧
             ∀ r st',
               r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
               (baObj.rc = 1#32 → r = ba ∧ st' = σ.st) →
               let rObj := mkBaObj r 1#32 baObj.cap
                 (baObj.scalarData.set iNat (UInt8.ofNat b.toNat))
               BaCanon rObj →
               let objs' :=
                 if baObj.rc = 1#32 then σ.objs.set k rObj
                 else rObj :: σ.objs.set k (baObj.withRc (decNonExclRc baObj.rc))
               (Word.i64 r).1 = retTy.toTTy ∧ K (Word.i64 r) { σ with st := st', objs := objs' }
       | _, _, _ => False) := by
    intro unboxed wba wi wb hw64 hp'
    cases hba : wba.toBV64? with | none => simp [hba] at hp' | some _ =>
    cases hi : wi.toBV64? with | none => simp [hba, hi] at hp' | some idx =>
    cases hb : wb.toBits? 8 with | none => simp [hba, hi, hb] at hp' | some _ =>
    simp only [hba, hi, hb] at hp' ⊢
    rcases hp' with ⟨k, hk, hba', hcan, hif⟩
    refine ⟨k, hk, hba', hcan, ?_⟩
    by_cases hge :
        (if unboxed ≠ 0#64 then idx.toNat
         else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
         else (σ.objs[k]'hk).arrSize) ≥ (σ.objs[k]'hk).arrSize
    · rw [ite_eq_left hge] at hif ⊢; exact ⟨congrArg Ty.bits hw64.symm, hif⟩
    · rw [ite_eq_right hge] at hif ⊢
      exact ⟨hif.1, fun r st' c1 c2 c3 c4 c5 c6 =>
        ⟨congrArg Ty.bits hw64.symm, hif.2 r st' c1 c2 c3 c4 c5 c6⟩⟩
  by_cases h1 : op = "empty"
  · subst h1
    rcases ws with _ | _ <;> try exact False.elim hwp
    unfold isPhase1ByteArrayPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    by_cases hne : σ.st.hdr.s_ba_empty ≠ 0#64
    · rw [ite_eq_left hne] at hwp ⊢; exact ⟨congrArg Ty.bits hw64.symm, hwp⟩
    · rw [ite_eq_right hne] at hwp ⊢
      exact ⟨hwp.1, hwp.2.1, fun p st' c1 c2 c3 c4 c5 =>
        ⟨congrArg Ty.bits hw64.symm, hwp.2.2 p st' c1 c2 c3 c4 c5⟩⟩
  by_cases h2 : op = "emptyWithCapacity"
  · subst h2
    rcases ws with _ | ⟨wc, _ | _⟩ <;> try exact False.elim hwp
    unfold isPhase1ByteArrayPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases hc : wc.toBV64? with
    | none => simp [hc] at hwp
    | some cap =>
      simp only [hc] at hwp ⊢
      by_cases hle : (if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0) ≤ baMaxCap
      · rw [ite_eq_left hle] at hwp ⊢
        exact ⟨hwp.1, fun p st' c1 c2 c3 c4 c5 =>
          ⟨congrArg Ty.bits hw64.symm, hwp.2 p st' c1 c2 c3 c4 c5⟩⟩
      · rw [ite_eq_right hle] at hwp ⊢; exact hwp
  by_cases h3 : op = "mk"
  · subst h3
    rcases ws with _ | ⟨wa, _ | _⟩ <;> try exact False.elim hwp
    unfold isPhase1ByteArrayPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases ha : wa.toBV64? with
    | none => simp [ha] at hwp
    | some _ =>
      simp only [ha] at hwp ⊢
      rcases hwp with ⟨arrObj, hm, ha', hc, hsc, hwf, hrc, hcan, hk⟩
      exact ⟨arrObj, hm, ha', hc, hsc, hwf, hrc, hcan, fun ba st' objs' c1 c2 c3 c4 c5 c6 =>
        ⟨congrArg Ty.bits hw64.symm, hk ba st' objs' c1 c2 c3 c4 c5 c6⟩⟩
  by_cases h4 : op = "data"
  · subst h4
    rcases ws with _ | ⟨wba, _ | _⟩ <;> try exact False.elim hwp
    unfold isPhase1ByteArrayPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases hba : wba.toBV64? with
    | none => simp [hba] at hwp
    | some _ =>
      simp only [hba] at hwp ⊢
      rcases hwp with ⟨baObj, hm, ha, hc, hwf, hrc, hif⟩
      refine ⟨baObj, hm, ha, hc, hwf, hrc, ?_⟩
      by_cases hcap : arrMaxCap < baObj.scalarData.length
      · rw [ite_eq_left hcap] at hif ⊢; exact hif
      · rw [ite_eq_right hcap] at hif ⊢
        exact ⟨hif.1, fun arr st' objs' c1 c2 c3 c4 c5 c6 =>
          ⟨congrArg Ty.bits hw64.symm, hif.2 arr st' objs' c1 c2 c3 c4 c5 c6⟩⟩
  by_cases h5 : op = "uget"
  · subst h5
    rcases ws with _ | ⟨wba, _ | ⟨wi, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1ByteArrayPrim at hp
    have hw8 : retTy.width = 8 := beq_iff_eq.mp hp
    cases hba : wba.toBV64? with | none => simp [hba] at hwp | some _ =>
    cases hi : wi.toBV64? with | none => simp [hba, hi] at hwp | some _ =>
    simp only [hba, hi] at hwp ⊢
    rcases hwp with ⟨baObj, hm, ha, hc, hk⟩
    exact ⟨baObj, hm, ha, hc, congrArg Ty.bits hw8.symm, hk⟩
  by_cases h6 : op = "set!"
  · subst h6
    rcases ws with _ | ⟨wba, _ | ⟨wi, _ | ⟨wb, _ | _⟩⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1ByteArrayPrim at hp
    exact hset 0#64 wba wi wb (beq_iff_eq.mp hp) hwp
  by_cases h7 : op = "set" ∨ op = "uset"
  · rcases h7 with rfl | rfl <;> (
      rcases ws with _ | ⟨wba, _ | ⟨wi, _ | ⟨wb, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> try exact False.elim hwp
      unfold isPhase1ByteArrayPrim at hp
      exact hset _ wba wi wb (beq_iff_eq.mp hp) hwp)
  by_cases h8 : op = "beq" ∨ op = "decEq" ∨ op = "decidableLT" ∨ op = "compare"
  · rcases h8 with rfl | rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim hwp
      unfold isPhase1ByteArrayPrim at hp
      have hw8 : retTy.width = 8 := beq_iff_eq.mp hp
      cases ha : wa.toBV64? with | none => simp [ha] at hwp | some _ =>
      cases hb : wb.toBV64? with | none => simp [ha, hb] at hwp | some _ =>
      simp only [ha, hb] at hwp ⊢
      rcases hwp with ⟨aObj, haM, bObj, hbM, ha', hb', hca, hcb, hk⟩
      exact ⟨aObj, haM, bObj, hbM, ha', hb', hca, hcb, congrArg Ty.bits hw8.symm, hk⟩)
  rcases not_or.mp h7 with ⟨h7a, h7b⟩
  rcases not_or.mp h8 with ⟨h8a, h8r1⟩; rcases not_or.mp h8r1 with ⟨h8b, h8r2⟩
  rcases not_or.mp h8r2 with ⟨h8c, h8d⟩
  simp [h1, h2, h3, h4, h5, h6, h7a, h7b, h8a, h8b, h8c, h8d] at hwp

public theorem hArrayPrimExtWp_retTy {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1ArrayPrim op ws.length retTy = true)
    (hwp : HArrayPrimExtWp op ws K X σ) :
    HArrayPrimExtWp op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  unfold HArrayPrimExtWp at hwp ⊢
  have hswap : ∀ (checkBounds : Bool) (wa wi wj : Word), retTy.width = 64 →
      (match wa.toBV64?, wi.toBV64?, wj.toBV64? with
       | some arr, some i, some j =>
         ∃ (k : Nat) (hk : k < σ.objs.length),
           let arrObj := σ.objs[k]'hk
           let childObjs := σ.objs.eraseIdx k
           arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ y ∈ childObjs, y.Wf) ∧
           let ui := (i >>> 1).toNat
           let uj := (j >>> 1).toNat
           if hi : (i &&& 1#64) ≠ 0#64 ∧ (j &&& 1#64) ≠ 0#64 ∧
               ui < arrObj.fields.length ∧ uj < arrObj.fields.length then
             (arrObj.rc ≠ 1#32 →
               canAllocBytes σ.st (arrAllocBytes arrObj.cap) ∧
               (∀ f ∈ arrObj.fields, (f &&& 1#64) = 0#64 → ∃ y ∈ childObjs, y.addr = f) ∧
               (∀ y ∈ childObjs, 0 < y.rc.toInt →
                 y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
             ∀ r st' childObjs',
               r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
               (arrObj.rc = 1#32 → r = arr ∧ st' = σ.st) →
               let vi := arrObj.fields[ui]'hi.2.2.1
               let vj := arrObj.fields[uj]'hi.2.2.2
               let rObj := mkArrObj r 1#32 arrObj.cap ((arrObj.fields.set ui vj).set uj vi)
               ArrCanon rObj →
               (arrObj.rc = 1#32 → childObjs' = childObjs) →
               (arrObj.rc ≠ 1#32 → childObjs' = incChildrenObjs arrObj.fields childObjs) →
               let objs' :=
                 if arrObj.rc = 1#32 then rObj :: childObjs'
                 else rObj :: arrObj.withRc (decNonExclRc arrObj.rc) :: childObjs'
               K (Word.i64 r) { σ with st := st', objs := objs' }
           else if checkBounds then K (Word.i64 arr) σ
           else X panicOobCode σ
       | _, _, _ => False) →
      (match wa.toBV64?, wi.toBV64?, wj.toBV64? with
       | some arr, some i, some j =>
         ∃ (k : Nat) (hk : k < σ.objs.length),
           let arrObj := σ.objs[k]'hk
           let childObjs := σ.objs.eraseIdx k
           arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ y ∈ childObjs, y.Wf) ∧
           let ui := (i >>> 1).toNat
           let uj := (j >>> 1).toNat
           if hi : (i &&& 1#64) ≠ 0#64 ∧ (j &&& 1#64) ≠ 0#64 ∧
               ui < arrObj.fields.length ∧ uj < arrObj.fields.length then
             (arrObj.rc ≠ 1#32 →
               canAllocBytes σ.st (arrAllocBytes arrObj.cap) ∧
               (∀ f ∈ arrObj.fields, (f &&& 1#64) = 0#64 → ∃ y ∈ childObjs, y.addr = f) ∧
               (∀ y ∈ childObjs, 0 < y.rc.toInt →
                 y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
             ∀ r st' childObjs',
               r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
               (arrObj.rc = 1#32 → r = arr ∧ st' = σ.st) →
               let vi := arrObj.fields[ui]'hi.2.2.1
               let vj := arrObj.fields[uj]'hi.2.2.2
               let rObj := mkArrObj r 1#32 arrObj.cap ((arrObj.fields.set ui vj).set uj vi)
               ArrCanon rObj →
               (arrObj.rc = 1#32 → childObjs' = childObjs) →
               (arrObj.rc ≠ 1#32 → childObjs' = incChildrenObjs arrObj.fields childObjs) →
               let objs' :=
                 if arrObj.rc = 1#32 then rObj :: childObjs'
                 else rObj :: arrObj.withRc (decNonExclRc arrObj.rc) :: childObjs'
               (Word.i64 r).1 = retTy.toTTy ∧ K (Word.i64 r) { σ with st := st', objs := objs' }
           else if checkBounds then (Word.i64 arr).1 = retTy.toTTy ∧ K (Word.i64 arr) σ
           else X panicOobCode σ
       | _, _, _ => False) := by
    intro cb wa wi wj hw64 hp'
    cases ha : wa.toBV64? with | none => simp [ha] at hp' | some _ =>
    cases hi : wi.toBV64? with | none => simp [ha, hi] at hp' | some idxI =>
    cases hj : wj.toBV64? with | none => simp [ha, hi, hj] at hp' | some idxJ =>
    simp only [ha, hi, hj] at hp' ⊢
    rcases hp' with ⟨k, hk, harr, hcan, hwf, hif⟩
    refine ⟨k, hk, harr, hcan, hwf, ?_⟩
    by_cases hbounds : (idxI &&& 1#64) ≠ 0#64 ∧ (idxJ &&& 1#64) ≠ 0#64 ∧
        (idxI >>> 1).toNat < (σ.objs[k]'hk).fields.length ∧
        (idxJ >>> 1).toNat < (σ.objs[k]'hk).fields.length
    · rw [dite_eq_left hbounds] at hif ⊢
      exact ⟨hif.1, fun r st' ch' c1 c2 c3 c4 c5 c6 c7 c8 =>
        ⟨congrArg Ty.bits hw64.symm, hif.2 r st' ch' c1 c2 c3 c4 c5 c6 c7 c8⟩⟩
    · rw [dite_eq_right hbounds] at hif ⊢
      cases cb
      · exact hif
      · exact ⟨congrArg Ty.bits hw64.symm, hif⟩
  have hus : ∀ {arr idx v : BitVec 64}, retTy.width = 64 →
      HArrayUsetWp arr idx v K σ →
      HArrayUsetWp arr idx v (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
    intro arr idx v hw64 hp'
    rcases hp' with ⟨k, hk, a1, a2, a3, hwf, hcl, hif⟩
    refine ⟨k, hk, a1, a2, a3, hwf, hcl, ?_⟩
    dsimp only at hif ⊢
    by_cases hlt : idx.toNat < (σ.objs[k]'hk).fields.length
    · rw [dite_eq_left hlt] at hif ⊢
      rcases hif with ⟨b1, b2, b3, hcont⟩
      exact ⟨b1, b2, b3, fun r st' objs' c1 c2 c3 c4 c5 rObj m1 m2 d1 d2 d3 d4 d5 =>
        ⟨congrArg Ty.bits hw64.symm, hcont r st' objs' c1 c2 c3 c4 c5 rObj m1 m2 d1 d2 d3 d4 d5⟩⟩
    · rw [dite_eq_right hlt] at hif ⊢
      exact ⟨hif.1, fun st' objs' c1 c2 c3 =>
        ⟨congrArg Ty.bits hw64.symm, hif.2 st' objs' c1 c2 c3⟩⟩
  by_cases h1 : op = "mk"
  · subst h1
    rcases ws with _ | ⟨_, _ | ⟨wlist, _ | _⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1ArrayPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases hl : wlist.toBV64? with
    | none => simp [hl] at hwp
    | some _ =>
      simp only [hl] at hwp ⊢
      rcases hwp with ⟨elems, hlist, hwf, hel, hif⟩
      refine ⟨elems, hlist, hwf, hel, ?_⟩
      by_cases hcap : arrMaxCap < elems.length
      · rw [ite_eq_left hcap] at hif ⊢; exact hif
      · rw [ite_eq_right hcap] at hif ⊢
        exact ⟨hif.1, hif.2.1, fun arr st' objs' c1 c2 c3 c4 c5 c6 =>
          ⟨congrArg Ty.bits hw64.symm, hif.2.2 arr st' objs' c1 c2 c3 c4 c5 c6⟩⟩
  by_cases h2 : op = "toList"
  · subst h2
    rcases ws with _ | ⟨_, _ | ⟨wa, _ | _⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1ArrayPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases ha : wa.toBV64? with
    | none => simp [ha] at hwp
    | some _ =>
      simp only [ha] at hwp ⊢
      rcases hwp with ⟨arrObj, hm, ha', hc, hwf, hmem, h1', hrem, hk⟩
      exact ⟨arrObj, hm, ha', hc, hwf, hmem, h1', hrem, fun res st' rO objs' c1 c2 c3 c4 =>
        ⟨congrArg Ty.bits hw64.symm, hk res st' rO objs' c1 c2 c3 c4⟩⟩
  by_cases h3 : op = "replicate"
  · subst h3
    rcases ws with _ | ⟨_, _ | ⟨wn, _ | ⟨wv, _ | _⟩⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1ArrayPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases hn : wn.toBV64? with
    | none => simp [hn] at hwp
    | some n => cases hv : wv.toBV64? with
      | none => simp [hn, hv] at hwp
      | some v =>
        simp only [hn, hv] at hwp ⊢
        by_cases hbad : (n &&& 1#64) = 0#64 ∨ arrMaxCap < (n >>> 1).toNat
        · rw [ite_eq_left hbad] at hwp ⊢; exact hwp
        · rw [ite_eq_right hbad] at hwp ⊢
          exact ⟨hwp.1, hwp.2.1, hwp.2.2.1, hwp.2.2.2.1,
            fun arr st' objs' c1 c2 c3 c4 c5 c6 c7 c8 =>
              ⟨congrArg Ty.bits hw64.symm, hwp.2.2.2.2 arr st' objs' c1 c2 c3 c4 c5 c6 c7 c8⟩⟩
  by_cases h4 : op = "getInternal"
  · subst h4
    rcases ws with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1ArrayPrim at hp
    have hp' : isPhase1ArrayPrim "get!Internal" 4 retTy = true := hp
    exact hArrayPrimWp_retTy (ws := [Word.i64 1#64, Word.i64 1#64, wa, wi]) hp' hwp
  by_cases h5 : op = "getInternalBorrowed"
  · subst h5
    rcases ws with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1ArrayPrim at hp
    have hp' : isPhase1ArrayPrim "get!InternalBorrowed" 4 retTy = true := hp
    exact hArrayPrimWp_retTy (ws := [Word.i64 1#64, Word.i64 1#64, wa, wi]) hp' hwp
  by_cases h6 : op = "uget"
  · subst h6
    rcases ws with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1ArrayPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases ha : wa.toBV64? with | none => simp [ha] at hwp | some _ =>
    cases hi : wi.toBV64? with | none => simp [ha, hi] at hwp | some idx =>
    simp only [ha, hi] at hwp ⊢
    rcases hwp with ⟨arrObj, hm, ha', hc, hwf, hif⟩
    refine ⟨arrObj, hm, ha', hc, hwf, ?_⟩
    by_cases hlt : idx.toNat < arrObj.fields.length
    · rw [dite_eq_left hlt] at hif ⊢; exact ⟨hif.1, congrArg Ty.bits hw64.symm, hif.2⟩
    · rw [dite_eq_right hlt] at hif ⊢; exact hif
  by_cases h7 : op = "ugetBorrowed"
  · subst h7
    rcases ws with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1ArrayPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases ha : wa.toBV64? with | none => simp [ha] at hwp | some _ =>
    cases hi : wi.toBV64? with | none => simp [ha, hi] at hwp | some idx =>
    simp only [ha, hi] at hwp ⊢
    rcases hwp with ⟨arrObj, hm, ha', hc, hwf, hif⟩
    refine ⟨arrObj, hm, ha', hc, hwf, ?_⟩
    by_cases hlt : idx.toNat < arrObj.fields.length
    · rw [dite_eq_left hlt] at hif ⊢; exact ⟨congrArg Ty.bits hw64.symm, hif⟩
    · rw [dite_eq_right hlt] at hif ⊢; exact hif
  by_cases h8 : op = "uset"
  · subst h8
    rcases ws with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨wv, _ | ⟨_, _ | _⟩⟩⟩⟩⟩
      <;> try exact False.elim hwp
    unfold isPhase1ArrayPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases ha : wa.toBV64? with | none => simp [ha] at hwp | some _ =>
    cases hi : wi.toBV64? with | none => simp [ha, hi] at hwp | some _ =>
    cases hv : wv.toBV64? with | none => simp [ha, hi, hv] at hwp | some _ =>
    simp only [ha, hi, hv] at hwp ⊢
    exact hus hw64 hwp
  by_cases h9 : op = "pop"
  · subst h9
    rcases ws with _ | ⟨_, _ | ⟨wa, _ | _⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1ArrayPrim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    cases ha : wa.toBV64? with
    | none => simp [ha] at hwp
    | some _ =>
      simp only [ha] at hwp ⊢
      rcases hwp with ⟨k, hk, a1, a2, a3, hwf, hcl, b1, b2, hk'⟩
      exact ⟨k, hk, a1, a2, a3, hwf, hcl, b1, b2,
        fun r st' objs' c1 c2 c3 c4 c5 rObj m1 m2 d1 d2 d3 d4 d5 =>
          ⟨congrArg Ty.bits hw64.symm, hk' r st' objs' c1 c2 c3 c4 c5 rObj m1 m2 d1 d2 d3 d4 d5⟩⟩
  by_cases h10 : op = "swap"
  · subst h10
    rcases ws with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨wj, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩ <;>
      try exact False.elim hwp
    unfold isPhase1ArrayPrim at hp
    exact hswap false wa wi wj (beq_iff_eq.mp hp) hwp
  by_cases h11 : op = "swapIfInBounds"
  · subst h11
    rcases ws with _ | ⟨_, _ | ⟨wa, _ | ⟨wi, _ | ⟨wj, _ | _⟩⟩⟩⟩ <;> try exact False.elim hwp
    unfold isPhase1ArrayPrim at hp
    exact hswap true wa wi wj (beq_iff_eq.mp hp) hwp
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at hwp

public theorem hStringPrimExtWp_retTy {parts : List String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1StringPrim parts ws.length retTy = true)
    (hwp : HStringPrimExtWp parts ws K X σ) :
    HStringPrimExtWp parts ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  unfold HStringPrimExtWp at hwp ⊢
  have hpos : ∀ (op : BitVec 64) (rw : Nat) (ws0 wi we : Word), retTy.width = rw →
      (match ws0.toBV64?, wi.toBV64?, we.toBV64? with
       | some s, some idxV, some endV =>
         ∃ (k : Nat) (hk : k < σ.objs.length),
           let sObj := σ.objs[k]'hk
           let objs := σ.objs.eraseIdx k
           sObj.addr = s ∧ StrCanon sObj ∧
           (op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 →
             ∃ iObj ∈ objs, iObj.addr = idxV ∧ iObj.Wf) ∧
           (∀ o ∈ objs, o.Wf) ∧
           let bs := strPayload sObj
           if op = 3#64 then
             let b := strPosClamp idxV bs.length
             let e := strPosClamp endV bs.length
             let sub := if b < e then (bs.take e).drop b else []
             let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
             canAllocBytes σ.st (strAllocBytes (sub.length + 1)) ∧
             ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
               let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
               StrCanon rObj →
               K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
           else
             let σ' :=
               if op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 then
                 { σ with objs := sObj :: incObjList idxV objs }
               else σ
             K ⟨.bits rw, (strPosOpVal op bs idxV endV).setWidth rw⟩ σ'
       | _, _, _ => False) →
      (match ws0.toBV64?, wi.toBV64?, we.toBV64? with
       | some s, some idxV, some endV =>
         ∃ (k : Nat) (hk : k < σ.objs.length),
           let sObj := σ.objs[k]'hk
           let objs := σ.objs.eraseIdx k
           sObj.addr = s ∧ StrCanon sObj ∧
           (op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 →
             ∃ iObj ∈ objs, iObj.addr = idxV ∧ iObj.Wf) ∧
           (∀ o ∈ objs, o.Wf) ∧
           let bs := strPayload sObj
           if op = 3#64 then
             let b := strPosClamp idxV bs.length
             let e := strPosClamp endV bs.length
             let sub := if b < e then (bs.take e).drop b else []
             let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
             canAllocBytes σ.st (strAllocBytes (sub.length + 1)) ∧
             ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
               let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
               StrCanon rObj →
               (Word.bits (r.setWidth rw)).1 = retTy.toTTy ∧
                 K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
           else
             let σ' :=
               if op = 1#64 ∧ (idxV &&& 1#64) = 0#64 ∧ idxV ≠ 0#64 then
                 { σ with objs := sObj :: incObjList idxV objs }
               else σ
             (Word.bits ((strPosOpVal op bs idxV endV).setWidth rw)).1 = retTy.toTTy ∧
               K ⟨.bits rw, (strPosOpVal op bs idxV endV).setWidth rw⟩ σ'
       | _, _, _ => False) := by
    intro op rw ws0 wi we hrw hp'
    cases h1 : ws0.toBV64? with | none => simp [h1] at hp' | some _ =>
    cases h2 : wi.toBV64? with | none => simp [h1, h2] at hp' | some _ =>
    cases h3 : we.toBV64? with | none => simp [h1, h2, h3] at hp' | some _ =>
    simp only [h1, h2, h3] at hp' ⊢
    rcases hp' with ⟨k, hk, ha, hc, hi, hwf, hif⟩
    refine ⟨k, hk, ha, hc, hi, hwf, ?_⟩
    by_cases h3' : op = 3#64
    · rw [ite_eq_left h3'] at hif ⊢
      exact ⟨hif.1, fun r st' c1 c2 c3 c4 c5 =>
        ⟨congrArg Ty.bits hrw.symm, hif.2 r st' c1 c2 c3 c4 c5⟩⟩
    · rw [ite_eq_right h3'] at hif ⊢
      exact ⟨congrArg Ty.bits hrw.symm, hif⟩
  cases parts with
  | nil => simp at hwp
  | cons p1 ps1 => cases ps1 with
    | nil =>
      by_cases h1 : p1 = "toListImpl" ∨ p1 = "data"
      · rcases h1 with rfl | rfl <;> (
          rcases ws with _ | ⟨ws0, _ | _⟩ <;> try exact False.elim hwp
          unfold isPhase1StringPrim at hp
          have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
          cases hs : ws0.toBV64? with
          | none => simp [hs] at hwp
          | some _ =>
            simp only [hs] at hwp ⊢
            rcases hwp with ⟨sObj, hm, ha, hc, hwf, hrc, hrem, hk⟩
            exact ⟨sObj, hm, ha, hc, hwf, hrc, hrem, fun res st' rO objs' c1 c2 c3 c4 =>
              ⟨congrArg Ty.bits hw64.symm, hk res st' rO objs' c1 c2 c3 c4⟩⟩)
      by_cases h2 : p1 = "ofList" ∨ p1 = "mk"
      · rcases h2 with rfl | rfl <;> (
          rcases ws with _ | ⟨wcs, _ | _⟩ <;> try exact False.elim hwp
          unfold isPhase1StringPrim at hp
          have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
          cases hcs : wcs.toBV64? with
          | none => simp [hcs] at hwp
          | some _ =>
            simp only [hcs] at hwp ⊢
            rcases hwp with ⟨cps, hl, hwf, hc, hif⟩
            refine ⟨cps, hl, hwf, hc, ?_⟩
            by_cases hcap : strMaxCap ≤ (utf8EncodeList cps).length
            · rw [ite_eq_left hcap] at hif ⊢; exact hif
            · rw [ite_eq_right hcap] at hif ⊢
              exact ⟨hif.1, fun r st' objs' c1 c2 c3 c4 c5 c6 =>
                ⟨congrArg Ty.bits hw64.symm, hif.2 r st' objs' c1 c2 c3 c4 c5 c6⟩⟩)
      by_cases h3 : p1 = "push"
      · subst h3
        rcases ws with _ | ⟨ws0, _ | ⟨wc, _ | _⟩⟩ <;> try exact False.elim hwp
        unfold isPhase1StringPrim at hp
        have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
        cases hs : ws0.toBV64? with | none => simp [hs] at hwp | some _ =>
        cases hc : wc.toBits? 32 with | none => simp [hs, hc] at hwp | some c =>
        simp only [hs, hc] at hwp ⊢
        rcases hwp with ⟨k, hk, ha, hcan, hif⟩
        refine ⟨k, hk, ha, hcan, ?_⟩
        by_cases hcap :
            strMaxCap ≤ (strPayload (σ.objs[k]'hk) ++ utf8EncodeBytes c.toNat).length
        · rw [ite_eq_left hcap] at hif ⊢; exact hif
        · rw [ite_eq_right hcap] at hif ⊢
          exact ⟨hif.1, fun r st' c1 c2 c3 c4 c5 c6 =>
            ⟨congrArg Ty.bits hw64.symm, hif.2 r st' c1 c2 c3 c4 c5 c6⟩⟩
      by_cases h4 : p1 = "compare"
      · subst h4
        rcases ws with _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩ <;> try exact False.elim hwp
        unfold isPhase1StringPrim at hp
        have hw8 : retTy.width = 8 := beq_iff_eq.mp hp
        cases h1' : w1.toBV64? with | none => simp [h1'] at hwp | some s1 =>
        cases h2' : w2.toBV64? with | none => simp [h1', h2'] at hwp | some s2 =>
        simp only [h1', h2'] at hwp ⊢
        by_cases heq : s1 = s2
        · rw [ite_eq_left heq] at hwp ⊢; exact ⟨congrArg Ty.bits hw8.symm, hwp⟩
        · rw [ite_eq_right heq] at hwp ⊢
          rcases hwp with ⟨o1, hm1, ha1, hc1, o2, hm2, ha2, hc2, hk⟩
          exact ⟨o1, hm1, ha1, hc1, o2, hm2, ha2, hc2, congrArg Ty.bits hw8.symm, hk⟩
      by_cases h5 : p1 = "get" ∨ p1 = "get!"
      · rcases h5 with rfl | rfl <;> (
          rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim hwp
          unfold isPhase1StringPrim at hp
          exact hpos 0#64 32 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp)
      by_cases h6 : p1 = "get'" ∨ p1 = "decodeChar"
      · rcases h6 with rfl | rfl <;> (
          rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact False.elim hwp
          unfold isPhase1StringPrim at hp
          exact hpos 0#64 32 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp)
      by_cases h7 : p1 = "next"
      · subst h7
        rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim hwp
        unfold isPhase1StringPrim at hp
        exact hpos 1#64 64 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp
      by_cases h8 : p1 = "atEnd"
      · subst h8
        rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim hwp
        unfold isPhase1StringPrim at hp
        exact hpos 2#64 8 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp
      by_cases h9 : p1 = "extract"
      · subst h9
        rcases ws with _ | ⟨ws0, _ | ⟨wb, _ | ⟨we, _ | _⟩⟩⟩ <;> try exact False.elim hwp
        unfold isPhase1StringPrim at hp
        exact hpos 3#64 64 ws0 wb we (beq_iff_eq.mp hp) hwp
      by_cases h10 : p1 = "getUTF8Byte" ∨ p1 = "getUtf8Byte"
      · rcases h10 with rfl | rfl <;> (
          rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact False.elim hwp
          unfold isPhase1StringPrim at hp
          exact hpos 4#64 8 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp)
      have hne : p1 ≠ "toListImpl" ∧ p1 ≠ "data" ∧ p1 ≠ "ofList" ∧
            p1 ≠ "mk" ∧ p1 ≠ "push" ∧ p1 ≠ "compare" ∧ p1 ≠ "get" ∧
            p1 ≠ "get!" ∧ p1 ≠ "get'" ∧ p1 ≠ "decodeChar" ∧ p1 ≠ "next" ∧
            p1 ≠ "atEnd" ∧ p1 ≠ "extract" ∧ p1 ≠ "getUTF8Byte" ∧
            p1 ≠ "getUtf8Byte" := by
        clear hwp hp K X hpos; simp_all
      simp [hne] at hwp
    | cons p2 ps2 => cases ps2 with
      | nil =>
        by_cases hi : p1 = "Internal"
        · subst hi
          by_cases h1 : p2 = "get"
          · subst h1
            rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim hwp
            unfold isPhase1StringPrim at hp
            exact hpos 0#64 32 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp
          by_cases h2 : p2 = "next"
          · subst h2
            rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim hwp
            unfold isPhase1StringPrim at hp
            exact hpos 1#64 64 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp
          by_cases h3 : p2 = "atEnd"
          · subst h3
            rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim hwp
            unfold isPhase1StringPrim at hp
            exact hpos 2#64 8 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp
          by_cases h4 : p2 = "extract"
          · subst h4
            rcases ws with _ | ⟨ws0, _ | ⟨wb, _ | ⟨we, _ | _⟩⟩⟩ <;> try exact False.elim hwp
            unfold isPhase1StringPrim at hp
            exact hpos 3#64 64 ws0 wb we (beq_iff_eq.mp hp) hwp
          by_cases h5 : p2 = "getUTF8Byte"
          · subst h5
            rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact False.elim hwp
            unfold isPhase1StringPrim at hp
            exact hpos 4#64 8 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp
          have hne : p2 ≠ "get" ∧ p2 ≠ "next" ∧ p2 ≠ "atEnd" ∧
              p2 ≠ "extract" ∧ p2 ≠ "getUTF8Byte" := ⟨h1, h2, h3, h4, h5⟩
          simp [hne] at hwp
        by_cases hpn : p1 = "Pos" ∧ p2 = "next"
        · rcases hpn with ⟨rfl, rfl⟩
          rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact False.elim hwp
          unfold isPhase1StringPrim at hp
          exact hpos 1#64 64 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp
        by_cases hp1 : p1 = "Pos"
        · subst hp1
          have h2 : p2 ≠ "next" := fun he => hpn ⟨rfl, he⟩
          simp [h2] at hwp
        · simp [hi, hp1] at hwp
      | cons p3 ps3 => cases ps3 with
        | cons _ _ => simp at hwp
        | nil =>
          by_cases hpr : p1 = "Pos" ∧ p2 = "Raw"
          · rcases hpr with ⟨rfl, rfl⟩
            by_cases h1 : p3 = "get" ∨ p3 = "get!"
            · rcases h1 with rfl | rfl <;> (
                rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim hwp
                unfold isPhase1StringPrim at hp
                exact hpos 0#64 32 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp)
            by_cases h2 : p3 = "get'"
            · subst h2
              rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact False.elim hwp
              unfold isPhase1StringPrim at hp
              exact hpos 0#64 32 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp
            by_cases h3 : p3 = "next"
            · subst h3
              rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim hwp
              unfold isPhase1StringPrim at hp
              exact hpos 1#64 64 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp
            by_cases h4 : p3 = "next'"
            · subst h4
              rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact False.elim hwp
              unfold isPhase1StringPrim at hp
              exact hpos 1#64 64 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp
            by_cases h5 : p3 = "atEnd"
            · subst h5
              rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim hwp
              unfold isPhase1StringPrim at hp
              exact hpos 2#64 8 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp
            by_cases h6 : p3 = "isValid"
            · subst h6
              rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim hwp
              unfold isPhase1StringPrim at hp
              exact hpos 5#64 8 ws0 wi (Word.i64 0#64) (beq_iff_eq.mp hp) hwp
            by_cases h7 : p3 = "extract"
            · subst h7
              rcases ws with _ | ⟨ws0, _ | ⟨wb, _ | ⟨we, _ | _⟩⟩⟩ <;> try exact False.elim hwp
              unfold isPhase1StringPrim at hp
              exact hpos 3#64 64 ws0 wb we (beq_iff_eq.mp hp) hwp
            have hne : p3 ≠ "get" ∧ p3 ≠ "get!" ∧ p3 ≠ "get'" ∧
                p3 ≠ "next" ∧ p3 ≠ "next'" ∧ p3 ≠ "atEnd" ∧
                p3 ≠ "isValid" ∧ p3 ≠ "extract" := by
              clear hwp hp K X hpos; simp_all
            simp [hne] at hwp
          · by_cases hp1 : p1 = "Pos"
            · subst hp1
              have h2 : p2 ≠ "Raw" := fun he => hpr ⟨rfl, he⟩
              simp [h2] at hwp
            · simp [hp1] at hwp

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
