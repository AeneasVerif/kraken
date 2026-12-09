module

public import LeanQbe.T.LeanLCNF.Sem.PerceusPrims1
public import LeanQbe.T.LeanLCNF.Sem.Perceus3

/-!
# Perceus Tier-P → Tier-H Soundness: Read-Only & Unified Primitives (`PerceusPrims`)

Completes safe primitive simulation for read-only container/string/tag primitives,
`outOfBounds._redArg`, and unified `primP_sim`:
- `primReadOnly_sim`
- `outOfBounds_sim`
- `primP_sim`
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

private def argNonScFlag (ctx : RcCtx) : LcArg → Bool
  | .erased => true
  | .var x => match ctx.get? x with | some v => !v.ty.isScalar | none => false

private theorem dite_opt_some' {α : Type} {c : Prop} [Decidable c]
    {t : c → Option α} {e : ¬c → Option α} {v : α} {P : Prop}
    (ht : ∀ hc : c, t hc = some v → P) (he : ∀ hnc : ¬c, e hnc = some v → P)
    (h : dite c t e = some v) : P := by
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

private theorem dite_bool_true' {c : Prop} [Decidable c] {t : c → Bool} {e : ¬c → Bool}
    {P : Prop} (ht : ∀ hc : c, t hc = true → P) (he : ∀ hnc : ¬c, e hnc = true → P)
    (h : dite c t e = true) : P := by
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

private theorem dite_eq_nat' {n k : Nat} {t : n = k → Bool}
    (h : dite (n = k) t (fun _ => false) = true) : n = k :=
  dite_bool_true' (fun hn _ => hn) (fun _ hf => by cases hf) h

private theorem dite_ne_step {op s : String} {t : op = s → Bool} {e : ¬op = s → Bool}
    (hne : op ≠ s) (h : dite (op = s) t e = true) : e hne = true := by
  rw [dite_eq_right hne] at h; exact h

private theorem perceusPrimWf_args_none {ty : String} {k : Nat → Bool} {b : Bool}
    (hu : uintWidth? ty = none)
    (h : perceusPrimWf.match_13 (fun _ => Bool) (uintWidth? ty) k (fun _ => b) = true) :
    b = true := by
  rw [hu] at h; exact h

private theorem perceusPrimWf_repr_false {n : Nat}
    (h : perceusPrimWf.match_11 (fun _ _ => Bool) "repr" n
      (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
      (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
      (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
      (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
      (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
      (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
      (fun _ _ => false) = true) : False := by
  unfold perceusPrimWf.match_11 at h
  have h := dite_ne_step (by decide) h; have h := dite_ne_step (by decide) h
  have h := dite_ne_step (by decide) h; have h := dite_ne_step (by decide) h
  have h := dite_ne_step (by decide) h; have h := dite_ne_step (by decide) h
  have h := dite_ne_step (by decide) h; have h := dite_ne_step (by decide) h
  have h := dite_ne_step (by decide) h; have h := dite_ne_step (by decide) h
  have h := dite_ne_step (by decide) h; have h := dite_ne_step (by decide) h
  have h := dite_ne_step (by decide) h; have h := dite_ne_step (by decide) h
  have h := dite_ne_step (by decide) h; have h := dite_ne_step (by decide) h
  have h := dite_ne_step (by decide) h; have h := dite_ne_step (by decide) h
  have h := dite_ne_step (by decide) h; have h := dite_ne_step (by decide) h
  have h := dite_ne_step (by decide) h; have h := dite_ne_step (by decide) h
  have h := dite_ne_step (by decide) h; have h := dite_ne_step (by decide) h
  have h := dite_ne_step (by decide) h; have h := dite_ne_step (by decide) h
  have h := dite_ne_step (by decide) h; have h := dite_ne_step (by decide) h
  cases h

private theorem uintWidth_cases {s : String} {w : Nat} (hw : uintWidth? s = some w) :
    (s = "UInt8" ∧ w = 8) ∨ (s = "UInt16" ∧ w = 16) ∨ (s = "UInt32" ∧ w = 32) ∨
    (s = "UInt64" ∧ w = 64) ∨ (s = "USize" ∧ w = 64) := by
  unfold uintWidth? uintWidth?.match_1 at hw
  revert hw
  exact dite_opt_some' (fun h hw => by subst h; cases hw; exact Or.inl ⟨rfl, rfl⟩) (fun _ =>
    dite_opt_some' (fun h hw => by subst h; cases hw; exact Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun _ =>
    dite_opt_some' (fun h hw => by
      subst h; cases hw; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (fun _ =>
    dite_opt_some' (fun h hw => by
      subst h; cases hw; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (fun _ =>
    dite_opt_some' (fun h hw => by
      subst h; cases hw; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      (fun _ hw => by cases hw)))))

private theorem propagateMark_valRep {rf : RcFrame} {σ : HState}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    {as : List LcArg} {aLast : LcArg} {pvLast : PVal} {wLast : Word} {retTy : LcTy}
    (hlast : as.getLast? = some aLast)
    (ha_ns : argNonScFlag rf.ctx aLast = true)
    (hlive : aLast = .erased ∨ ∃ z v, aLast = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hep : rf.envP.evalArg aLast = some pvLast) (heh : rf.envH.evalArgOwn aLast = some wLast)
    (hrt_rc : retTy.needsRc = true)
    (hpm : retTy = LcTy.tobject ∨
      ∃ y vy, as.getLast? = some (LcArg.var y) ∧ rf.ctx.get? y = some vy ∧ vy.ty = LcTy.object) :
    ValRep retTy pvLast wLast σ.objs := by
  have hrt_ns : retTy.isScalar = false := by revert hrt_rc; cases retTy <;> decide
  have hrt_w : retTy.width = 64 := by revert hrt_rc; cases retTy <;> decide
  have hrt_nt : retTy ≠ LcTy.tagged := fun h => by rw [h] at hrt_rc; revert hrt_rc; decide
  rcases argNonSc_info_of hvar ha_ns hlive hep heh with
    ⟨rfl, rfl, rfl, hrep⟩ | ⟨z, vz, rfl, hgz, hns, _, hrep⟩
  · rcases hpm with rfl | ⟨_, _, hq, _⟩
    · exact hrep
    · rw [hlast] at hq; cases hq
  · have hns_z : vz.ty.isScalar = false := Bool.eq_false_iff.mpr hns
    have hw_z : vz.ty.width = 64 := by revert hns_z; cases vz.ty <;> decide
    rcases hpm with rfl | ⟨y, vy, hq, hgy, hvy⟩
    · exact valRep_cast hrep (hns_z.trans hrt_ns.symm) (hw_z.trans hrt_w.symm)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · rw [hlast] at hq; cases hq; rw [hgz] at hgy; cases hgy
      exact valRep_cast hrep (hns_z.trans hrt_ns.symm) (hw_z.trans hrt_w.symm)
        (fun _ => hvy) (fun h => absurd h hrt_nt)

private theorem valRep_needsRc_word_ty {ty : LcTy} {pv : PVal} {w : Word}
    {objs : List LcnfObj} (hrc : ty.needsRc = true) (hrep : ValRep ty pv w objs) :
    w.1 = i64 := by
  have hns : ty.isScalar = false := by revert hrc; cases ty <;> decide
  unfold ValRep at hrep
  simp only [hns, Bool.false_eq_true, ↓reduceIte] at hrep
  rcases hrep with ⟨bv, rfl, _⟩
  rfl

private def tagNatSafe : PVal → Prop
  | .nat n => n < 2 ^ 63
  | .bits bw _ => bw < 64
  | .ctor c _ _ => c < 2 ^ 63
  | .erased => True
  | _ => False

private theorem getObjTagNat_step {σ : HState} {v : PVal} {w : Word} {tyv retTy : LcTy}
    (hns : ¬tyv.isScalar) (hrep : ValRep tyv v w σ.objs)
    (hrt : (retTy == LcTy.tobject || retTy == LcTy.tagged) = true)
    (hsafe : tagNatSafe v)
    {nv : Nat} (htag : v.tag? = some nv)
    {K : HPost}
    (hk : ∀ {rw : Word}, ValRep retTy (PVal.nat nv) rw σ.objs →
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) → K rw σ) :
    match w.toBV64? with
    | some x =>
      if x &&& 1#64 ≠ 0#64 then K (Word.i64 x) σ
      else ∃ o, o ∈ σ.objs ∧ o.addr = x ∧ o.Wf ∧
        K (Word.i64 (BitVec.ofNat 64 o.tag <<< 1 ||| 1#64)) σ
    | none => False := by
  unfold ValRep at hrep
  simp only [Bool.eq_false_iff.mpr hns, Bool.false_eq_true, ↓reduceIte] at hrep
  rcases hrep with ⟨bv, hw, hobj, _, _⟩
  rw [hw]
  change (if bv &&& 1#64 ≠ 0#64 then K (Word.i64 bv) σ
    else ∃ o, o ∈ σ.objs ∧ o.addr = bv ∧ o.Wf ∧
      K (Word.i64 (BitVec.ofNat 64 o.tag <<< 1 ||| 1#64)) σ)
  cases v with
  | nat n =>
    change n < 2 ^ 63 at hsafe
    rw [(Option.some.inj htag).symm] at hk
    change natRep bv n σ.objs at hobj; rw [natRep_small hsafe] at hobj; rw [hobj]
    rw [ite_eq_left (boxNat_and1_ne_zero n)]
    have hrv := retValRep_small_nat hrt hsafe (objs := σ.objs)
    exact hk hrv.1 hrv.2
  | bits m b =>
    change m < 64 at hsafe
    rw [(Option.some.inj htag).symm] at hk
    rcases hobj with ⟨_, hbv⟩ | ⟨hm64, _⟩
    · have hb_lt : b.toNat < 2 ^ 63 :=
        Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hbv, bv64_tagged_bits_eq_ofNat hsafe]
      rw [ite_eq_left (boxNat_and1_ne_zero b.toNat)]
      have hrv := retValRep_small_nat hrt hb_lt (objs := σ.objs)
      exact hk hrv.1 hrv.2
    · omega
  | erased =>
    rw [(Option.some.inj htag).symm] at hk
    change bv = 1#64 at hobj; rw [hobj]
    rw [ite_eq_left (by decide)]
    have hrv := retValRep_small_nat hrt (show 0 < 2 ^ 63 by decide) (objs := σ.objs)
    exact hk hrv.1 hrv.2
  | ctor c fields scal =>
    change c < 2 ^ 63 at hsafe
    rw [(Option.some.inj htag).symm] at hk
    rcases hobj with ⟨_, _, _, hbv⟩ | ⟨_, o, ho, hoa, howf, hotag, _, _, _⟩
    · rw [hbv]
      rw [ite_eq_left (boxNat_and1_ne_zero c)]
      have hrv := retValRep_small_nat hrt hsafe (objs := σ.objs)
      exact hk hrv.1 hrv.2
    · have hev : ¬(bv &&& 1#64 ≠ 0#64) := fun h => h (hoa ▸ obj_addr_and1_zero howf)
      simp only [hev, ↓reduceIte]
      refine ⟨o, ho, hoa, howf, ?_⟩
      have htag_eq : BitVec.ofNat 64 o.tag <<< 1 ||| 1#64 = BitVec.ofNat 64 (2 * c + 1) := by
        rw [hotag, bv64_tagged_ofNat64]
        simp [BitVec.toNat_ofNat]
      rw [htag_eq]
      have hrv := retValRep_small_nat hrt hsafe (objs := σ.objs)
      exact hk hrv.1 hrv.2
  | str _ | arr _ | barr _ | int _ | clo _ _ _ => cases htag

private theorem baGet_word_eq (bs : List UInt8) {idx : Nat} (hi : idx < 2 ^ 63) :
    BitVec.setWidth 8 (baGetVal bs (BitVec.ofNat 64 (2 * idx + 1)) 0#64) =
      BitVec.ofNat 8 (bs.getD idx 0).toNat := by
  dsimp only [baGetVal]
  rw [ite_eq_right (by decide), ite_eq_left (boxNat_and1_ne_zero idx), boxNat_rshift1_toNat hi]
  by_cases h : idx < bs.length
  · rw [dite_eq_left h, List.getD, List.getElem?_eq_getElem h, Option.getD_some]
    apply BitVec.eq_of_toNat_eq
    simp
  · rw [dite_eq_right h, List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h),
      Option.getD_none, UInt8.toNat_zero]
    rfl

private theorem argNonSc_objRep_of {rf : RcFrame} {σ : HState}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    {a : LcArg} {p : PVal} {w : Word}
    (ha_ns : argNonScFlag rf.ctx a = true)
    (hlive : a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hep : rf.envP.evalArg a = some p) (heh : rf.envH.evalArgOwn a = some w)
    (hne : p ≠ PVal.erased) :
    ∃ bv, w = Word.i64 bv ∧ ObjRep p bv σ.objs := by
  rcases argNonSc_info_of hvar ha_ns hlive hep heh with
    ⟨_, hp_er, _, _⟩ | ⟨_, _, _, _, hns, _, hrep⟩
  · exact absurd hp_er hne
  · unfold ValRep at hrep
    simp only [Bool.eq_false_iff.mpr hns, Bool.false_eq_true, ↓reduceIte] at hrep
    rcases hrep with ⟨bv, rfl, hobj, _, _⟩
    exact ⟨bv, rfl, hobj⟩

private theorem propagateMark_close {rf : RcFrame} {σ : HState}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    {name : String} {as : List LcArg} {ws : List Word} {retTy : LcTy} {pv_res : PVal}
    {aLast : LcArg} {wLast : Word}
    (hname_pm : (name == "Array.propagateMark" || name == "ByteArray.propagateMark" ||
      name == "String.propagateMark") = true)
    (hlast : as.getLast? = some aLast) (ha_mem : aLast ∈ as)
    (has_all : as.all (argNonScFlag rf.ctx) = true)
    (hlive : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hp_last : rf.envP.evalArg aLast = some pv_res)
    (hw_last : rf.envH.evalArgOwn aLast = some wLast)
    (hws_last : ws.getLast? = some wLast)
    (hretwf : retTy.needsRc = true)
    (hpm : (name == "Array.propagateMark" || name == "ByteArray.propagateMark" ||
        name == "String.propagateMark") = true →
      retTy = LcTy.tobject ∨
        ∃ y vy, as.getLast? = some (LcArg.var y) ∧ rf.ctx.get? y = some vy ∧ vy.ty = LcTy.object)
    {K : HPost}
    (hk : ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (if name == "Array.get!InternalBorrowed" then
         ∃ o_src bv, as[2]? = some (LcArg.var o_src) ∧ rw = Word.i64 bv ∧
           ∃ arrObj pv_arr w_arr, rf.envH o_src = some (pv_arr, w_arr) ∧
             w_arr = Word.i64 arrObj.addr ∧ arrObj ∈ σ.objs ∧
             (bv &&& 1#64 = 0#64 → bv ∈ arrObj.childFields)
       else if (name == "Array.propagateMark" || name == "ByteArray.propagateMark" ||
           name == "String.propagateMark") = true then ws.getLast? = some rw
       else (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64)) →
      K rw σ) :
    wLast.1 = i64 ∧ K wLast σ := by
  have hrep_r := propagateMark_valRep hvar hlast ((List.all_eq_true.mp has_all) aLast ha_mem)
    (hlive aLast ha_mem) hp_last hw_last hretwf (hpm hname_pm)
  have hne : (name == "Array.get!InternalBorrowed") = false := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hname_pm
    rcases hname_pm with (rfl | rfl) | rfl <;> decide
  exact ⟨valRep_needsRc_word_ty hretwf hrep_r, hk hrep_r (by simpa [hne, hname_pm] using hws_last)⟩

private theorem byteArrayGet_core {rf : RcFrame} {σ : HState}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    {name : String} {as : List LcArg} {bs : List UInt8} {idx : Nat}
    {a0 a1 : LcArg} {w0 w1 : Word} {retTy : LcTy} {pv_res : PVal}
    (ha0 : a0 ∈ as) (ha1 : a1 ∈ as)
    (has_all : as.all (argNonScFlag rf.ctx) = true)
    (hlive : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (h0p : rf.envP.evalArg a0 = some (.barr bs)) (h1p : rf.envP.evalArg a1 = some (.nat idx))
    (h0h : rf.envH.evalArgOwn a0 = some w0) (h1h : rf.envH.evalArgOwn a1 = some w1)
    (hsafe : idx < 2 ^ 63) (hretwf : (retTy == LcTy.uint8) = true)
    (hres : pv_res = .bits 8 (BitVec.ofNat 8 (bs.getD idx 0).toNat))
    {s_eq : List String} (hsp : splitDot name = s_eq) {K : HPost}
    (hk_plain : ∀ {s_eq : List String}, splitDot name = s_eq →
      s_eq ≠ ["Array", "get!InternalBorrowed"] →
      s_eq ≠ ["Array", "propagateMark"] ∧ s_eq ≠ ["ByteArray", "propagateMark"] ∧
        s_eq ≠ ["String", "propagateMark"] →
      ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) → K rw σ)
    (hnp : s_eq ≠ ["Array", "get!InternalBorrowed"])
    (hnpm : s_eq ≠ ["Array", "propagateMark"] ∧ s_eq ≠ ["ByteArray", "propagateMark"] ∧
      s_eq ≠ ["String", "propagateMark"]) :
    ∃ ba, w0 = Word.i64 ba ∧ w1 = Word.i64 (BitVec.ofNat 64 (2 * idx + 1)) ∧
      ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧
        K (Word.i8 ((baGetVal baObj.scalarData
          (BitVec.ofNat 64 (2 * idx + 1)) 0#64).setWidth 8)) σ := by
  obtain ⟨ba, rfl, hobj⟩ := argNonSc_objRep_of hvar ((List.all_eq_true.mp has_all) a0 ha0)
    (hlive a0 ha0) h0p h0h (fun h => by cases h)
  obtain ⟨ty1, hns1, hrep1⟩ := argNonSc_rep_of hvar ((List.all_eq_true.mp has_all) a1 ha1)
    (hlive a1 ha1) h1p h1h
  refine ⟨ba, rfl, valRep_nat_small_word hns1 hsafe hrep1, ?_⟩
  rcases hobj with ⟨baObj, hba, haddr, _, hcan, hsc⟩
  refine ⟨baObj, hba, haddr, hcan, ?_⟩
  rw [hsc, baGet_word_eq bs hsafe]
  have hrt : retTy = LcTy.uint8 := (lcTy_beq_iff _ _).mp hretwf
  subst hrt; subst hres
  have hrv := retValRep_bits (retTy := .uint8) (w := 8) ⟨rfl, rfl⟩
    (BitVec.ofNat 8 (bs.getD idx 0).toNat) σ.objs
  exact hk_plain hsp hnp hnpm hrv.1 hrv.2

private theorem taggedNat_hk_plain {σ : HState} {name : String}
    {retTy : LcTy} {pv_res : PVal} {n len : Nat}
    (hret : (retTy == LcTy.tobject || retTy == LcTy.tagged) = true)
    (hlt : n < 2 ^ 63) (hlen : len = n) (hres : pv_res = PVal.nat n)
    {s_eq : List String} (hsp : splitDot name = s_eq)
    (hnp : s_eq ≠ ["Array", "get!InternalBorrowed"])
    (hnpm : s_eq ≠ ["Array", "propagateMark"] ∧ s_eq ≠ ["ByteArray", "propagateMark"] ∧
      s_eq ≠ ["String", "propagateMark"])
    {K : HPost}
    (hk_plain : ∀ {s_eq : List String}, splitDot name = s_eq →
      s_eq ≠ ["Array", "get!InternalBorrowed"] →
      s_eq ≠ ["Array", "propagateMark"] ∧ s_eq ≠ ["ByteArray", "propagateMark"] ∧
        s_eq ≠ ["String", "propagateMark"] →
      ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) → K rw σ) :
    K (Word.i64 ((BitVec.ofNat 64 len <<< 1) ||| 1#64)) σ := by
  have htag : BitVec.ofNat 64 len <<< 1 ||| 1#64 = BitVec.ofNat 64 (2 * n + 1) := by
    rw [bv64_tagged_ofNat64, hlen]; simp [BitVec.toNat_ofNat]
  rw [htag]; subst hres
  have hrv := retValRep_small_nat hret hlt (objs := σ.objs)
  exact hk_plain hsp hnp hnpm hrv.1 hrv.2

private theorem usize_hk_plain {σ : HState} {name : String}
    {retTy : LcTy} {pv_res : PVal} {n len : Nat}
    (hret : (retTy == LcTy.usize || retTy == LcTy.uint64) = true)
    (hlen : len = n) (hres : pv_res = PVal.bits 64 (BitVec.ofNat 64 n))
    {s_eq : List String} (hsp : splitDot name = s_eq)
    (hnp : s_eq ≠ ["Array", "get!InternalBorrowed"])
    (hnpm : s_eq ≠ ["Array", "propagateMark"] ∧ s_eq ≠ ["ByteArray", "propagateMark"] ∧
      s_eq ≠ ["String", "propagateMark"])
    {K : HPost}
    (hk_plain : ∀ {s_eq : List String}, splitDot name = s_eq →
      s_eq ≠ ["Array", "get!InternalBorrowed"] →
      s_eq ≠ ["Array", "propagateMark"] ∧ s_eq ≠ ["ByteArray", "propagateMark"] ∧
        s_eq ≠ ["String", "propagateMark"] →
      ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) → K rw σ) :
    K (Word.i64 (BitVec.ofNat 64 len)) σ := by
  have hrt_sc : retTy.isScalar = true ∧ retTy.width = 64 := by
    simp only [Bool.or_eq_true, lcTy_beq_iff] at hret
    rcases hret with rfl | rfl <;> exact ⟨rfl, rfl⟩
  rw [hlen]; subst hres
  have hrv := retValRep_bits hrt_sc (BitVec.ofNat 64 n) σ.objs
  exact hk_plain hsp hnp hnpm hrv.1 hrv.2

private theorem primByteArrayReadOnly_sim {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    {name op : String} {as : List LcArg} {pvs : List PVal} {ws : List Word} {retTy : LcTy}
    (hsp : splitDot name = ["ByteArray", op])
    (hop : (op = "size" ∧ as.length = 1) ∨ (op = "usize" ∧ as.length = 1) ∨
      (op = "get!" ∧ as.length = 2) ∨ (op = "get" ∧ as.length = 3) ∨
      (op = "propagateMark" ∧ as.length = 2))
    (hretwf : perceusPrimRetWf name retTy = true)
    (has_all : as.all (argNonScFlag rf.ctx) = true)
    (hlive : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hpvs : rf.envP.evalArgs as = some pvs) (hws : rf.envH.evalArgsOwn as = some ws)
    (hsafe : primResSafe name pvs) {pv_res : PVal} (hprim : primP name pvs = some pv_res)
    (hpm : (name == "Array.propagateMark" || name == "ByteArray.propagateMark" ||
        name == "String.propagateMark") = true →
      retTy = LcTy.tobject ∨
        ∃ y vy, as.getLast? = some (LcArg.var y) ∧ rf.ctx.get? y = some vy ∧ vy.ty = LcTy.object)
    {K : HPost} {X : HXPost}
    (hk : ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (if name == "Array.get!InternalBorrowed" then
         ∃ o_src bv, as[2]? = some (LcArg.var o_src) ∧ rw = Word.i64 bv ∧
           ∃ arrObj pv_arr w_arr, rf.envH o_src = some (pv_arr, w_arr) ∧
             w_arr = Word.i64 arrObj.addr ∧ arrObj ∈ σ.objs ∧
             (bv &&& 1#64 = 0#64 → bv ∈ arrObj.childFields)
       else if (name == "Array.propagateMark" || name == "ByteArray.propagateMark" ||
           name == "String.propagateMark") = true then ws.getLast? = some rw
       else (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64)) →
      K rw σ)
    (hk_plain : ∀ {s_eq : List String}, splitDot name = s_eq →
      s_eq ≠ ["Array", "get!InternalBorrowed"] →
      s_eq ≠ ["Array", "propagateMark"] ∧ s_eq ≠ ["ByteArray", "propagateMark"] ∧
        s_eq ≠ ["String", "propagateMark"] →
      ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) → K rw σ) :
    HPrim.wp rt name ws K X σ := by
  rcases hop with ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩
  · have hname : name = "ByteArray.size" := splitDot_inj hsp
    subst hname
    rcases as with _ | ⟨a0, _ | _⟩ <;> simp at hlen
    obtain ⟨p0, w0, rfl, rfl, h0p, h0h⟩ := evalArgs_len_one hpvs hws
    cases p0 with
    | barr bs =>
      cases hprim
      obtain ⟨ba, rfl, hobj⟩ := argNonSc_objRep_of hvar
        ((List.all_eq_true.mp has_all) a0 (by simp)) (hlive a0 (by simp)) h0p h0h
        (fun h => by cases h)
      rcases hobj with ⟨baObj, hba, haddr, _, hcan, hsc⟩
      have hlen_ba : baObj.arrSize = bs.length := hsc ▸ hcan.2.2.2.2.2.2.1
      have hlt63 : bs.length < 2 ^ 63 := by
        have h1 := hcan.2.2.2.2.2.2.2.1; have h2 := hcan.2.2.2.2.2.2.2.2
        simp only [baMaxCap] at h1 h2; omega
      unfold HPrim.wp; rw [hsp]; left
      exact ⟨baObj, hba, haddr, hcan, taggedNat_hk_plain hretwf hlt63 hlen_ba rfl hsp
        (by decide) ⟨by decide, by decide, by decide⟩ hk_plain⟩
    | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | arr _ | int _ | clo _ _ _ =>
      cases hprim
  · have hname : name = "ByteArray.usize" := splitDot_inj hsp
    subst hname
    rcases as with _ | ⟨a0, _ | _⟩ <;> simp at hlen
    obtain ⟨p0, w0, rfl, rfl, h0p, h0h⟩ := evalArgs_len_one hpvs hws
    cases p0 with
    | barr bs =>
      cases hprim
      obtain ⟨ba, rfl, hobj⟩ := argNonSc_objRep_of hvar
        ((List.all_eq_true.mp has_all) a0 (by simp)) (hlive a0 (by simp)) h0p h0h
        (fun h => by cases h)
      rcases hobj with ⟨baObj, hba, haddr, _, hcan, hsc⟩
      unfold HPrim.wp; rw [hsp]; left
      exact ⟨baObj, hba, haddr, hcan, usize_hk_plain hretwf
        (hsc ▸ hcan.2.2.2.2.2.2.1) rfl hsp (by decide) ⟨by decide, by decide, by decide⟩ hk_plain⟩
    | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | arr _ | int _ | clo _ _ _ =>
      cases hprim
  · have hname : name = "ByteArray.get!" := splitDot_inj hsp
    subst hname
    rcases as with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
    obtain ⟨p0, p1, w0, w1, rfl, rfl, h0p, h1p, h0h, h1h⟩ := evalArgs_len_two hpvs hws
    cases p0 with
    | barr bs => cases p1 with
      | nat idx =>
        cases hprim
        obtain ⟨ba, rfl, rfl, rest⟩ := byteArrayGet_core hvar (by simp) (by simp) has_all hlive
          h0p h1p h0h h1h hsafe hretwf rfl hsp hk_plain (by decide)
          ⟨by decide, by decide, by decide⟩
        unfold HPrim.wp; rw [hsp]; left; exact rest
      | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ =>
        cases hprim
    | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | arr _ | int _ | clo _ _ _ =>
      cases hprim
  · have hname : name = "ByteArray.get" := splitDot_inj hsp
    subst hname
    rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hlen
    obtain ⟨p0, p1, p2, w0, w1, w2, rfl, rfl, h0p, h1p, _, h0h, h1h, _⟩ :=
      evalArgs_len_three hpvs hws
    cases p0 with
    | barr bs => cases p1 with
      | nat idx =>
        cases hprim
        obtain ⟨ba, rfl, rfl, rest⟩ := byteArrayGet_core hvar (by simp) (by simp) has_all hlive
          h0p h1p h0h h1h hsafe hretwf rfl hsp hk_plain (by decide)
          ⟨by decide, by decide, by decide⟩
        unfold HPrim.wp; rw [hsp]; left; exact rest
      | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ =>
        cases hprim
    | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | arr _ | int _ | clo _ _ _ =>
      cases hprim
  · have hname : name = "ByteArray.propagateMark" := splitDot_inj hsp
    subst hname
    rcases as with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
    obtain ⟨p0, p1, w0, w1, rfl, rfl, _, h1p, _, h1h⟩ := evalArgs_len_two hpvs hws
    cases hprim
    unfold HPrim.wp; rw [hsp]; left
    exact propagateMark_close hvar (by decide) rfl (by simp) has_all hlive h1p h1h rfl hretwf
      hpm hk

private theorem primStringReadOnly_sim {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    {name : String} {rest : List String} {as : List LcArg}
    {pvs : List PVal} {ws : List Word} {retTy : LcTy}
    (hsp : splitDot name = "String" :: rest)
    (hrest : (rest = ["length"] ∧ as.length = 1) ∨
      (rest = ["Internal", "length"] ∧ as.length = 1) ∨
      (rest = ["utf8ByteSize"] ∧ as.length = 1) ∨
      (rest = ["propagateMark"] ∧ as.length = 2))
    (hretwf : perceusPrimRetWf name retTy = true)
    (has_all : as.all (argNonScFlag rf.ctx) = true)
    (hlive : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hpvs : rf.envP.evalArgs as = some pvs) (hws : rf.envH.evalArgsOwn as = some ws)
    (hsafe : primResSafe name pvs) {pv_res : PVal} (hprim : primP name pvs = some pv_res)
    (hpm : (name == "Array.propagateMark" || name == "ByteArray.propagateMark" ||
        name == "String.propagateMark") = true →
      retTy = LcTy.tobject ∨
        ∃ y vy, as.getLast? = some (LcArg.var y) ∧ rf.ctx.get? y = some vy ∧ vy.ty = LcTy.object)
    {K : HPost} {X : HXPost}
    (hk : ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (if name == "Array.get!InternalBorrowed" then
         ∃ o_src bv, as[2]? = some (LcArg.var o_src) ∧ rw = Word.i64 bv ∧
           ∃ arrObj pv_arr w_arr, rf.envH o_src = some (pv_arr, w_arr) ∧
             w_arr = Word.i64 arrObj.addr ∧ arrObj ∈ σ.objs ∧
             (bv &&& 1#64 = 0#64 → bv ∈ arrObj.childFields)
       else if (name == "Array.propagateMark" || name == "ByteArray.propagateMark" ||
           name == "String.propagateMark") = true then ws.getLast? = some rw
       else (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64)) →
      K rw σ)
    (hk_plain : ∀ {s_eq : List String}, splitDot name = s_eq →
      s_eq ≠ ["Array", "get!InternalBorrowed"] →
      s_eq ≠ ["Array", "propagateMark"] ∧ s_eq ≠ ["ByteArray", "propagateMark"] ∧
        s_eq ≠ ["String", "propagateMark"] →
      ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) → K rw σ) :
    HPrim.wp rt name ws K X σ := by
  have hstrLen : ∀ {rest_eq : List String},
      (rest_eq = ["length"] ∨ rest_eq = ["Internal", "length"]) →
      as.length = 1 →
      splitDot name = "String" :: rest_eq → HPrim.wp rt name ws K X σ := by
    intro rest_eq hreq hlen hsp'
    have hname : name = "String.length" ∨ name = "String.Internal.length" := by
      rcases hreq with rfl | rfl
      · exact Or.inl (splitDot_inj hsp')
      · exact Or.inr (splitDot_inj hsp')
    rcases as with _ | ⟨a0, _ | _⟩ <;> simp at hlen
    obtain ⟨p0, w0, rfl, rfl, h0p, h0h⟩ := evalArgs_len_one hpvs hws
    cases p0 with
    | str s =>
      have hres : pv_res = .nat s.length := by
        rcases hname with rfl | rfl <;> cases hprim <;> rfl
      have hsf : s.length < 2 ^ 63 := by rcases hname with rfl | rfl <;> exact hsafe
      have hrt : (retTy == LcTy.tobject || retTy == LcTy.tagged) = true := by
        rcases hname with rfl | rfl <;> exact hretwf
      obtain ⟨sp, rfl, hobj⟩ := argNonSc_objRep_of hvar
        ((List.all_eq_true.mp has_all) a0 (by simp)) (hlive a0 (by simp)) h0p h0h
        (fun h => by cases h)
      rcases hobj with ⟨sObj, hs_m, haddr, _, hcan, _, hsl⟩
      have hpost := taggedNat_hk_plain hrt hsf hsl hres hsp'
        (by rcases hreq with rfl | rfl <;> decide)
        ⟨by rcases hreq with rfl | rfl <;> decide,
         by rcases hreq with rfl | rfl <;> decide,
         by rcases hreq with rfl | rfl <;> decide⟩ hk_plain
      rcases hreq with rfl | rfl <;>
        (unfold HPrim.wp; rw [hsp']; left; exact ⟨sObj, hs_m, haddr, hcan, hpost⟩)
    | erased | nat _ | bits _ _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ =>
      rcases hname with rfl | rfl <;> cases hprim
  rcases hrest with ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩
  · exact hstrLen (Or.inl rfl) hlen hsp
  · exact hstrLen (Or.inr rfl) hlen hsp
  · have hname : name = "String.utf8ByteSize" := splitDot_inj hsp
    subst hname
    rcases as with _ | ⟨a0, _ | _⟩ <;> simp at hlen
    obtain ⟨p0, w0, rfl, rfl, h0p, h0h⟩ := evalArgs_len_one hpvs hws
    cases p0 with
    | str s =>
      cases hprim
      obtain ⟨sp, rfl, hobj⟩ := argNonSc_objRep_of hvar
        ((List.all_eq_true.mp has_all) a0 (by simp)) (hlive a0 (by simp)) h0p h0h
        (fun h => by cases h)
      rcases hobj with ⟨sObj, hs_m, haddr, _, hcan, hpay, _⟩
      have hsz : sObj.arrSize - 1 = s.utf8ByteSize := by
        have h1 : (strPayload sObj).length = sObj.arrSize - 1 := by
          simp [strPayload, List.length_dropLast, hcan.2.2.2.2.2.2.2.2.2.1]
        rw [← h1, hpay, string_toUTF8_toList_length]
      unfold HPrim.wp; rw [hsp]; left
      exact ⟨sObj, hs_m, haddr, hcan, taggedNat_hk_plain hretwf hsafe hsz rfl hsp
        (by decide) ⟨by decide, by decide, by decide⟩ hk_plain⟩
    | erased | nat _ | bits _ _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ =>
      cases hprim
  · have hname : name = "String.propagateMark" := splitDot_inj hsp
    subst hname
    rcases as with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
    obtain ⟨p0, p1, w0, w1, rfl, rfl, _, h1p, _, h1h⟩ := evalArgs_len_two hpvs hws
    cases hprim
    unfold HPrim.wp; rw [hsp]; left
    exact propagateMark_close hvar (by decide) rfl (by simp) has_all hlive h1p h1h rfl hretwf
      hpm hk

private theorem perceusPrimWf_readOnly_cases {name : String} {n : Nat}
    {pvs : List PVal} {pv_res : PVal}
    (hwf : perceusPrimWf name n = true)
    (hprim : primP name pvs = some pv_res)
    (hnot_nat_uint :
      (∀ op, splitDot name ≠ ["Nat", op]) ∧
      (∀ ty op, splitDot name = [ty, op] → uintWidth? ty = none)) :
    (∃ op, splitDot name = ["Array", op] ∧
      ((op = "size" ∧ n = 2) ∨ (op = "usize" ∧ n = 2) ∨
       (op = "get!InternalBorrowed" ∧ n = 4) ∨ (op = "propagateMark" ∧ n = 4))) ∨
    (∃ op, splitDot name = ["ByteArray", op] ∧
      ((op = "size" ∧ n = 1) ∨ (op = "usize" ∧ n = 1) ∨ (op = "get!" ∧ n = 2) ∨
       (op = "get" ∧ n = 3) ∨ (op = "propagateMark" ∧ n = 2))) ∨
    (∃ rest, splitDot name = "String" :: rest ∧
      ((rest = ["length"] ∧ n = 1) ∨ (rest = ["Internal", "length"] ∧ n = 1) ∨
       (rest = ["utf8ByteSize"] ∧ n = 1) ∨ (rest = ["propagateMark"] ∧ n = 2))) ∨
    splitDot name = ["System", "Platform", "getNumBits"] ∨
    splitDot name = ["getObjTagNat"] := by
  have h1 := hnot_nat_uint.1
  have h2 := hnot_nat_uint.2
  have huint_none : ∀ {ty : String} {k : Nat → Bool},
      uintWidth? ty = none →
      perceusPrimWf.match_13 (fun _ => Bool) (uintWidth? ty) k (fun _ => false) = true →
      False := fun hu h => by have := perceusPrimWf_args_none hu h; cases this
  have hw := hwf; unfold perceusPrimWf perceusPrimWf.match_15 at hw
  cases hsp : splitDot name with
  | nil => rw [hsp] at hw; cases hw
  | cons s0 rs0 =>
    rw [hsp] at hw
    revert hw
    exact dite_bool_true' (fun h => by
      subst h
      cases rs0 with
      | nil => intro hw; cases hw
      | cons op tl =>
        cases tl with
        | nil => intro _; exact absurd hsp (h1 op)
        | cons _ _ => intro hw; cases hw) (fun _ =>
      dite_bool_true' (fun h => by
        subst h
        cases rs0 with
        | nil => intro hw; cases hw
        | cons op tl =>
          cases tl with
          | nil =>
            intro hw
            unfold perceusPrimWf.match_3 at hw
            revert hw
            exact dite_bool_true' (fun ho h' => by
              subst ho; exact Or.inl ⟨"size", rfl, Or.inl ⟨rfl, dite_eq_nat' h'⟩⟩) (fun _ =>
              dite_bool_true' (fun ho h' => by
                subst ho; exact Or.inl ⟨"usize", rfl, Or.inr (Or.inl ⟨rfl, dite_eq_nat' h'⟩)⟩)
                (fun _ =>
              dite_bool_true' (fun ho h' => by
                subst ho
                exact Or.inl ⟨"get!InternalBorrowed", rfl,
                  Or.inr (Or.inr (Or.inl ⟨rfl, dite_eq_nat' h'⟩))⟩) (fun _ =>
              dite_bool_true' (fun ho h' => by
                subst ho
                exact Or.inl ⟨"propagateMark", rfl,
                  Or.inr (Or.inr (Or.inr ⟨rfl, dite_eq_nat' h'⟩))⟩)
                (fun _ hf => by cases hf))))
          | cons _ _ => intro hw; cases hw) (fun _ =>
      dite_bool_true' (fun h => by
        subst h
        cases rs0 with
        | nil => intro hw; cases hw
        | cons op tl =>
          cases tl with
          | nil =>
            intro hw
            unfold perceusPrimWf.match_5 at hw
            revert hw
            exact dite_bool_true' (fun ho h' => by
              subst ho; exact Or.inr (Or.inl ⟨"size", rfl, Or.inl ⟨rfl, dite_eq_nat' h'⟩⟩))
              (fun _ =>
              dite_bool_true' (fun ho h' => by
                subst ho
                exact Or.inr (Or.inl ⟨"usize", rfl, Or.inr (Or.inl ⟨rfl, dite_eq_nat' h'⟩)⟩))
                (fun _ =>
              dite_bool_true' (fun ho h' => by
                subst ho
                exact Or.inr (Or.inl ⟨"get!", rfl,
                  Or.inr (Or.inr (Or.inl ⟨rfl, dite_eq_nat' h'⟩))⟩))
                (fun _ =>
              dite_bool_true' (fun ho h' => by
                subst ho
                exact Or.inr (Or.inl ⟨"get", rfl,
                  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, dite_eq_nat' h'⟩)))⟩)) (fun _ =>
              dite_bool_true' (fun ho h' => by
                subst ho
                exact Or.inr (Or.inl ⟨"propagateMark", rfl,
                  Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, dite_eq_nat' h'⟩)))⟩))
                (fun _ hf => by cases hf)))))
          | cons _ _ => intro hw; cases hw) (fun _ =>
      dite_bool_true' (fun h => by
        subst h; intro hw
        unfold perceusPrimWf.match_7 at hw
        cases rs0 with
        | nil => cases hw
        | cons r0 rs1 =>
          revert hw
          exact dite_bool_true' (fun hr hw => by
            subst hr; cases rs1 with
            | nil =>
              exact Or.inr (Or.inr (Or.inl ⟨["length"], rfl, Or.inl ⟨rfl, dite_eq_nat' hw⟩⟩))
            | cons _ _ => cases hw) (fun _ =>
            dite_bool_true' (fun hr hw => by
              subst hr; cases rs1 with
              | nil => cases hw
              | cons r1 rs2 =>
                revert hw
                exact dite_bool_true' (fun hr1 hw => by
                  subst hr1; cases rs2 with
                  | nil =>
                    exact Or.inr (Or.inr (Or.inl ⟨["Internal", "length"], rfl,
                      Or.inr (Or.inl ⟨rfl, dite_eq_nat' hw⟩)⟩))
                  | cons _ _ => cases hw) (fun _ hf => by cases hf)) (fun _ =>
            dite_bool_true' (fun hr hw => by
              subst hr; cases rs1 with
              | nil =>
                exact Or.inr (Or.inr (Or.inl ⟨["utf8ByteSize"], rfl,
                  Or.inr (Or.inr (Or.inl ⟨rfl, dite_eq_nat' hw⟩))⟩))
              | cons _ _ => cases hw) (fun _ =>
            dite_bool_true' (fun hr hw => by
              subst hr; cases rs1 with
              | nil =>
                exact Or.inr (Or.inr (Or.inl ⟨["propagateMark"], rfl,
                  Or.inr (Or.inr (Or.inr ⟨rfl, dite_eq_nat' hw⟩))⟩))
              | cons _ _ => cases hw) (fun _ hf => by cases hf))))) (fun _ =>
      dite_bool_true' (fun h => by
        subst h
        cases rs0 with
        | nil => intro hw; cases hw
        | cons r1 rs1 =>
          intro hw; revert hw
          exact dite_bool_true' (fun hr1 hw => by
            subst hr1; cases rs1 with
            | nil => cases hw
            | cons r2 rs2 =>
              revert hw
              exact dite_bool_true' (fun hr2 hw => by
                subst hr2; cases rs2 with
                | nil => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                | cons _ _ => cases hw) (fun _ hf => by cases hf))
            (fun _ hw => by
              cases rs1 with
              | nil => cases hw
              | cons _ _ => cases hw)) (fun _ =>
      dite_bool_true' (fun h => by
        subst h
        cases rs0 with
        | nil => intro _; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        | cons r1 rs1 =>
          cases rs1 with
          | nil => intro hw; cases hw
          | cons _ _ => intro hw; cases hw) (fun _ =>
      dite_bool_true' (fun h => by
        subst h
        cases rs0 with
        | nil => intro hw; cases hw
        | cons r1 rs1 =>
          intro hw; revert hw
          exact dite_bool_true' (fun hr1 hw => by
            subst hr1; cases rs1 with
            | nil =>
              have hn : name = "outOfBounds._redArg" := splitDot_inj hsp
              subst hn; cases hprim
            | cons _ _ => cases hw)
            (fun _ hw => by
              cases rs1 with
              | nil => cases hw
              | cons _ _ => cases hw))
        (fun _ hw => by
          cases rs0 with
          | nil => cases hw
          | cons r1 rs1 =>
            cases rs1 with
            | nil => exact False.elim (huint_none (h2 s0 r1 hsp) hw)
            | cons _ _ => cases hw)))))))

public theorem primReadOnly_sim {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    (hwf_objs : ∀ o ∈ σ.objs, o.Wf)
    {name : String} {as : List LcArg} {pvs : List PVal} {ws : List Word} {retTy : LcTy}
    (hwf : perceusPrimWf name as.length = true)
    (hretwf : perceusPrimRetWf name retTy = true)
    (hargswf : perceusPrimArgsWf rf.ctx name as = true)
    (hlive : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hpvs : rf.envP.evalArgs as = some pvs) (hws : rf.envH.evalArgsOwn as = some ws)
    (hsafe : primResSafe name pvs) {pv_res : PVal} (hprim : primP name pvs = some pv_res)
    (hpm : (name == "Array.propagateMark" || name == "ByteArray.propagateMark" ||
        name == "String.propagateMark") = true →
      retTy = LcTy.tobject ∨
        ∃ y vy, as.getLast? = some (LcArg.var y) ∧ rf.ctx.get? y = some vy ∧ vy.ty = LcTy.object)
    (hnot_nat_uint :
      (∀ op, splitDot name ≠ ["Nat", op]) ∧
      (∀ ty op, splitDot name = [ty, op] → uintWidth? ty = none))
    {K : HPost} {X : HXPost}
    (hk : ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (if name == "Array.get!InternalBorrowed" then
         ∃ o_src bv, as[2]? = some (LcArg.var o_src) ∧ rw = Word.i64 bv ∧
           ∃ arrObj pv_arr w_arr, rf.envH o_src = some (pv_arr, w_arr) ∧
             w_arr = Word.i64 arrObj.addr ∧ arrObj ∈ σ.objs ∧
             (bv &&& 1#64 = 0#64 → bv ∈ arrObj.childFields)
       else if (name == "Array.propagateMark" || name == "ByteArray.propagateMark" ||
           name == "String.propagateMark") = true then ws.getLast? = some rw
       else (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64)) →
      K rw σ) :
    HPrim.wp rt name ws K X σ := by
  have has_all : as.all (fun a => match a with
      | .erased => true
      | .var x => match rf.ctx.get? x with | some v => !v.ty.isScalar | none => false) = true := by
    have h := hargswf; unfold perceusPrimArgsWf at h
    cases hsp : splitDot name with
    | nil => rw [hsp] at h; exact h
    | cons s0 rs0 =>
      cases rs0 with
      | nil => rw [hsp] at h; exact h
      | cons s1 rs1 =>
        cases rs1 with
        | nil =>
          rw [hsp] at h
          rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
          · exact h
          · exact perceusPrimWf_args_none (hnot_nat_uint.2 s0 s1 hsp) h
          · exact perceusPrimWf_args_none (hnot_nat_uint.2 s0 s1 hsp) h
          · exact h
        | cons _ _ => rw [hsp] at h; exact h
  have hro := perceusPrimWf_readOnly_cases hwf hprim hnot_nat_uint
  have hk_plain : ∀ {s_eq : List String} (hsp : splitDot name = s_eq)
      (hnp : s_eq ≠ ["Array", "get!InternalBorrowed"])
      (hnpm : s_eq ≠ ["Array", "propagateMark"] ∧ s_eq ≠ ["ByteArray", "propagateMark"] ∧
        s_eq ≠ ["String", "propagateMark"])
      {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) → K rw σ := by
    intro s_eq hsp hnp hnpm rw hr hodd
    have h1 : (name == "Array.get!InternalBorrowed") = false := beq_false_of_ne fun h => by
      have : splitDot name = splitDot "Array.get!InternalBorrowed" := by rw [h]
      rw [hsp] at this; exact hnp (by simpa [splitDot, splitDot.go] using this)
    have h2 : (name == "Array.propagateMark" || name == "ByteArray.propagateMark" ||
        name == "String.propagateMark") = false := by
      rw [Bool.eq_false_iff]; intro hm
      simp only [Bool.or_eq_true, beq_iff_eq] at hm
      rcases hm with (rfl | rfl) | rfl
      · exact hnpm.1 (by simpa [splitDot, splitDot.go] using hsp.symm)
      · exact hnpm.2.1 (by simpa [splitDot, splitDot.go] using hsp.symm)
      · exact hnpm.2.2 (by simpa [splitDot, splitDot.go] using hsp.symm)
    exact hk hr (by
      simp only [h1, h2]
      exact fun hs => hodd hs)
  rcases hro with ⟨op, hsp, hop⟩ | ⟨op, hsp, hop⟩ | ⟨rest, hsp, hrest⟩ | hsp | hsp
  · rcases hop with ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩
    · have hname : name = "Array.size" := splitDot_inj hsp
      subst hname
      rcases as with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
      obtain ⟨p0, p1, w0, w1, rfl, rfl, _, h1p, _, h1h⟩ := evalArgs_len_two hpvs hws
      cases p1 with
      | arr xs =>
        cases hprim
        obtain ⟨arr, rfl, hobj⟩ := argNonSc_objRep_of hvar
          ((List.all_eq_true.mp has_all) a1 (by simp)) (hlive a1 (by simp)) h1p h1h
          (fun h => by cases h)
        rcases hobj with ⟨arrObj, harr, haddr, _, hcan, hfrep⟩
        have hfl := objFieldsRep_length hfrep
        have hlt63 : xs.length < 2 ^ 63 := by
          have h1 := hcan.2.2.2.2.2.2.1; have h2 := hcan.2.2.2.2.2.2.2
          simp only [arrMaxCap] at h1 h2; omega
        unfold HPrim.wp; rw [hsp]; left
        exact ⟨arrObj, harr, haddr, hcan, taggedNat_hk_plain hretwf hlt63
          hfl.symm rfl hsp (by decide) ⟨by decide, by decide, by decide⟩ hk_plain⟩
      | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | barr _ | int _ | clo _ _ _ =>
        cases hprim
    · have hname : name = "Array.usize" := splitDot_inj hsp
      subst hname
      rcases as with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
      obtain ⟨p0, p1, w0, w1, rfl, rfl, _, h1p, _, h1h⟩ := evalArgs_len_two hpvs hws
      cases p1 with
      | arr xs =>
        cases hprim
        obtain ⟨arr, rfl, hobj⟩ := argNonSc_objRep_of hvar
          ((List.all_eq_true.mp has_all) a1 (by simp)) (hlive a1 (by simp)) h1p h1h
          (fun h => by cases h)
        rcases hobj with ⟨arrObj, harr, haddr, _, hcan, hfrep⟩
        unfold HPrim.wp; rw [hsp]; left
        exact ⟨arrObj, harr, haddr, hcan, usize_hk_plain hretwf
          (objFieldsRep_length hfrep).symm rfl hsp (by decide)
          ⟨by decide, by decide, by decide⟩ hk_plain⟩
      | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | barr _ | int _ | clo _ _ _ =>
        cases hprim
    · have hname : name = "Array.get!InternalBorrowed" := splitDot_inj hsp
      subst hname
      rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hlen
      obtain ⟨p0, pdv, p2, p3, w0, wdv, w2, w3, rfl, rfl, _, h1p, h2p, h3p, _, h1h, h2h, h3h⟩ :=
        evalArgs_len_four hpvs hws
      cases p2 with
      | arr xs =>
        cases p3 with
        | nat idx =>
          cases hprim
          change idx < 2 ^ 63 ∧ idx < xs.length at hsafe
          rcases argNonSc_info_of hvar ((List.all_eq_true.mp has_all) a2 (by simp))
              (hlive a2 (by simp)) h2p h2h with ⟨_, hc, _, _⟩ | ⟨z, vz, rfl, _, hns2, henh2, hrep2⟩
          · cases hc
          · obtain ⟨ty3, hns3, hrep3⟩ := argNonSc_rep_of hvar
              ((List.all_eq_true.mp has_all) a3 (by simp)) (hlive a3 (by simp)) h3p h3h
            rw [valRep_nat_small_word hns3 hsafe.1 hrep3]
            unfold ValRep at hrep2
            simp only [Bool.eq_false_iff.mpr hns2, Bool.false_eq_true, ↓reduceIte] at hrep2
            rcases hrep2 with ⟨arr, rfl, hobj, _, _⟩
            rcases hobj with ⟨arrObj, harr, haddr, _, hcan, hfrep⟩
            have hfl := objFieldsRep_length hfrep
            have hidx_f : idx < arrObj.fields.length := by omega
            have hodd := boxNat_and1_ne_zero idx
            have hrs := boxNat_rshift1_toNat hsafe.1
            obtain ⟨ty1, hns1, hrep1⟩ := argNonSc_rep_of hvar
              ((List.all_eq_true.mp has_all) a1 (by simp)) (hlive a1 (by simp)) h1p h1h
            unfold ValRep at hrep1
            simp only [Bool.eq_false_iff.mpr hns1, Bool.false_eq_true, ↓reduceIte] at hrep1
            rcases hrep1 with ⟨bvd, rfl, _⟩
            unfold HPrim.wp; rw [hsp]; left
            change (∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
                (∀ o ∈ σ.objs, o.Wf) ∧
                let ret :=
                  if (BitVec.ofNat 64 (2 * idx + 1) &&& 1#64) ≠ 0#64 then
                    if h : (BitVec.ofNat 64 (2 * idx + 1) >>> 1).toNat < arrObj.fields.length then
                      arrObj.fields[(BitVec.ofNat 64 (2 * idx + 1) >>> 1).toNat]
                    else bvd
                  else bvd
                K (Word.i64 ret) σ)
            refine ⟨arrObj, harr, haddr, hcan, hwf_objs, ?_⟩
            rw [ite_eq_left hodd, hrs, dite_eq_left hidx_f]
            have hrt : retTy = LcTy.tobject := by
              change (retTy == LcTy.tobject) = true at hretwf
              exact (lcTy_beq_iff _ _).mp hretwf
            subst hrt
            have hgetd : xs.getD idx pdv = xs[idx] := by
              simp [List.getD, List.getElem?_eq_getElem hsafe.2]
            rw [hgetd] at hk
            have hrep_res : ValRep LcTy.tobject xs[idx] (Word.i64 arrObj.fields[idx]) σ.objs := by
              unfold ValRep; simp only [LcTy.isScalar, Bool.false_eq_true, ↓reduceIte]
              exact ⟨arrObj.fields[idx], rfl, objFieldsRep_getElem hfrep hsafe.2 hidx_f,
                (fun h => by cases h), (fun h => by cases h)⟩
            have hch : arrObj.fields[idx] ∈ arrObj.childFields := by
              simp only [LcnfObj.childFields, hcan.2.2.2.2.2.1, or_true, ↓reduceIte]
              exact List.getElem_mem hidx_f
            exact hk hrep_res (by
              simp only [beq_self_eq_true, ↓reduceIte]
              exact ⟨z, arrObj.fields[idx], rfl, rfl, arrObj, vz.ty, Word.i64 arr,
                henh2, congrArg Word.i64 haddr.symm, harr, fun _ => hch⟩)
        | erased | bits _ _ | str _ | ctor _ _ _ | arr _ | barr _ | int _ | clo _ _ _ =>
          cases hprim
      | erased | nat _ | bits _ _ | str _ | ctor _ _ _ | barr _ | int _ | clo _ _ _ =>
        cases hprim
    · have hname : name = "Array.propagateMark" := splitDot_inj hsp
      subst hname
      rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hlen
      obtain ⟨p0, p1, p2, p3, w0, w1, w2, w3, rfl, rfl, _, _, _, h3p, _, _, _, h3h⟩ :=
        evalArgs_len_four hpvs hws
      cases hprim
      unfold HPrim.wp; rw [hsp]; left
      exact propagateMark_close hvar (by decide) rfl (by simp) has_all hlive h3p h3h rfl hretwf
        hpm hk
  · exact primByteArrayReadOnly_sim hvar hsp hop hretwf has_all hlive hpvs hws hsafe hprim hpm
      hk hk_plain
  · exact primStringReadOnly_sim hvar hsp hrest hretwf has_all hlive hpvs hws hsafe hprim hpm
      hk hk_plain
  · have hname : name = "System.Platform.getNumBits" := splitDot_inj hsp
    subst hname
    have hlen : as.length = 0 := by
      change (as.length == 0) = true at hwf
      rcases as with _ | _ <;> simp at hwf ⊢
    rcases as with _ | _ <;> simp at hlen
    cases hpvs; cases hws
    cases hprim
    change K (Word.i64 (BitVec.ofNat 64 (2 * 64 + 1))) σ
    change (retTy == LcTy.tobject || retTy == LcTy.tagged) = true at hretwf
    have hrv := retValRep_small_nat hretwf (show 64 < 2 ^ 63 by decide) (objs := σ.objs)
    exact hk_plain hsp (by decide) ⟨by decide, by decide, by decide⟩ hrv.1 hrv.2
  · have hname : name = "getObjTagNat" := splitDot_inj hsp
    subst hname
    have hlen12 : as.length = 1 ∨ as.length = 2 := by
      change (as.length == 1 || as.length == 2) = true at hwf
      rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at hwf ⊢
    change (retTy == LcTy.tobject || retTy == LcTy.tagged) = true at hretwf
    have hrun_get : ∀ {a_t : LcArg} {p_t : PVal} {w_t : Word},
        a_t ∈ as → rf.envP.evalArg a_t = some p_t → rf.envH.evalArgOwn a_t = some w_t →
        Option.map PVal.nat p_t.tag? = some pv_res → tagNatSafe p_t →
        (match w_t.toBV64? with
          | some x =>
            if x &&& 1#64 ≠ 0#64 then K (Word.i64 x) σ
            else ∃ o ∈ σ.objs, o.addr = x ∧ o.Wf ∧
              K (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)) σ
          | none => False) := by
      intro a_t p_t w_t ha_m htp hth hp_m hts
      simp only [Option.map_eq_some_iff] at hp_m
      rcases hp_m with ⟨nv, htag, rfl⟩
      obtain ⟨ty_t, hns_t, hrep_t⟩ := argNonSc_rep_of hvar
        ((List.all_eq_true.mp has_all) a_t ha_m) (hlive a_t ha_m) htp hth
      exact getObjTagNat_step hns_t hrep_t hretwf hts htag fun hr ho =>
        hk_plain hsp (by decide) ⟨by decide, by decide, by decide⟩ hr ho
    rcases hlen12 with hlen | hlen
    · rcases as with _ | ⟨a0, _ | _⟩ <;> simp at hlen
      obtain ⟨p0, w0, rfl, rfl, h0p, h0h⟩ := evalArgs_len_one hpvs hws
      exact hrun_get (by simp) h0p h0h hprim (by cases p0 <;> exact hsafe)
    · rcases as with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
      obtain ⟨p0, p1, w0, w1, rfl, rfl, _, h1p, _, h1h⟩ := evalArgs_len_two hpvs hws
      exact hrun_get (by simp) h1p h1h hprim (by cases p1 <;> exact hsafe)

public theorem outOfBounds_sim {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    (hwf_objs : ∀ o ∈ σ.objs, o.Wf)
    {as : List LcArg} {pvs : List PVal} {ws : List Word}
    (hwf : perceusPrimWf "outOfBounds._redArg" as.length = true)
    (hargswf : perceusPrimArgsWf rf.ctx "outOfBounds._redArg" as = true)
    (hlive : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (_hpvs : rf.envP.evalArgs as = some pvs) (hws : rf.envH.evalArgsOwn as = some ws)
    {K : HPost} {X : HXPost}
    (hk : match ws with
      | [w] =>
        match w.toBV64? with
        | some v =>
          let objs' :=
            if v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 then σ.objs
            else σ.objs.map fun o => if o.addr = v then o.withRc (incRcVal o.rc) else o
          K w { σ with objs := objs' }
        | none => False
      | _ => False) :
    HPrim.wp rt "outOfBounds._redArg" ws K X σ := by
  have hsp_oob : splitDot "outOfBounds._redArg" = ["outOfBounds", "_redArg"] := rfl
  have hlen : as.length = 1 := by
    have h := hwf; unfold perceusPrimWf perceusPrimWf.match_15 at h
    rw [hsp_oob] at h
    repeat (first | rw [dite_eq_left rfl] at h | rw [dite_eq_right (by decide)] at h)
    exact beq_iff_eq.mp h
  rcases as with _ | ⟨a, _ | _⟩ <;> simp at hlen
  obtain ⟨_, wa, rfl, rfl, _, h1h⟩ := evalArgs_len_one _hpvs hws
  have hobj : ∃ bv, wa = Word.i64 bv ∧
      (bv = 0#64 ∨ (bv &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ σ.objs, o.addr = bv ∧ o.Wf) := by
    cases a with
    | erased =>
      cases h1h
      exact ⟨1#64, rfl, Or.inr (Or.inl (by decide))⟩
    | var z =>
      have ha := hargswf
      change ((match rf.ctx.get? z with
        | some v => !v.ty.isScalar | none => false) && true) = true at ha
      cases hgz : rf.ctx.get? z with
      | none => rw [hgz] at ha; cases ha
      | some vz =>
        rw [hgz] at ha
        change (!vz.ty.isScalar && true) = true at ha
        have hnsf : vz.ty.isScalar = false := by
          cases hsc : vz.ty.isScalar
          · rfl
          · rw [hsc] at ha; cases ha
        have hzl : vz.isLive = true := by
          rcases hlive (.var z) List.mem_cons_self with h | ⟨z', v', hq, hg', hl'⟩
          · cases h
          · cases hq; rw [hgz] at hg'; cases hg'; exact hl'
        obtain ⟨pv, w', _, heh', hrep', _⟩ := hvar vz (RcCtx.get?_mem hgz).1 hzl
        rw [(RcCtx.get?_mem hgz).2] at heh'
        change (rf.envH z).map Prod.snd = some wa at h1h; rw [heh'] at h1h; cases h1h
        unfold ValRep at hrep'
        simp only [hnsf, Bool.false_eq_true, ↓reduceIte] at hrep'
        rcases hrep' with ⟨bv, rfl, hobjRep, _⟩
        refine ⟨bv, rfl, ?_⟩
        by_cases hev : (bv &&& 1#64) = 0#64
        · obtain ⟨o, ho, hoa⟩ := objRep_even_mem hobjRep hev
          exact Or.inr (Or.inr ⟨o, ho, hoa, hwf_objs o ho⟩)
        · exact Or.inr (Or.inl hev)
  rcases hobj with ⟨bv, rfl, hbv_ok⟩
  unfold HPrim.wp HPrim.wp.match_5; rw [hsp_oob]
  repeat (first | rw [dite_eq_left rfl] | rw [dite_eq_right (by decide)])
  exact ⟨hbv_ok, hk⟩

public theorem primP_sim {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hvar : ∀ v ∈ rf.ctx.vars, VarInv v rf σ.objs)
    (hwf_objs : ∀ o ∈ σ.objs, o.Wf)
    {name : String} {as : List LcArg} {pvs : List PVal} {ws : List Word} {retTy : LcTy}
    (hwf : perceusPrimWf name as.length = true)
    (hretwf : perceusPrimRetWf name retTy = true)
    (hargswf : perceusPrimArgsWf rf.ctx name as = true)
    (hlive : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hpvs : rf.envP.evalArgs as = some pvs) (hws : rf.envH.evalArgsOwn as = some ws)
    (hsafe : primResSafe name pvs) {pv_res : PVal} (hprim : primP name pvs = some pv_res)
    (hpm : (name == "Array.propagateMark" || name == "ByteArray.propagateMark" ||
        name == "String.propagateMark") = true →
      retTy = LcTy.tobject ∨
        ∃ y vy, as.getLast? = some (LcArg.var y) ∧ rf.ctx.get? y = some vy ∧ vy.ty = LcTy.object)
    {K : HPost} {X : HXPost}
    (hk : ∀ {rw : Word}, ValRep retTy pv_res rw σ.objs →
      (if name == "Array.get!InternalBorrowed" then
         ∃ o_src bv, as[2]? = some (LcArg.var o_src) ∧ rw = Word.i64 bv ∧
           ∃ arrObj pv_arr w_arr, rf.envH o_src = some (pv_arr, w_arr) ∧
             w_arr = Word.i64 arrObj.addr ∧ arrObj ∈ σ.objs ∧
             (bv &&& 1#64 = 0#64 → bv ∈ arrObj.childFields)
       else if (name == "Array.propagateMark" || name == "ByteArray.propagateMark" ||
           name == "String.propagateMark") = true then ws.getLast? = some rw
       else (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64)) →
      K rw σ) :
    HPrim.wp rt name ws K X σ := by
  have hk_plain : ∀ (hnp : name ≠ "Array.get!InternalBorrowed")
      (hnpm : ¬(name == "Array.propagateMark" || name == "ByteArray.propagateMark" ||
        name == "String.propagateMark") = true) {rw : Word},
      ValRep retTy pv_res rw σ.objs →
      (¬retTy.isScalar → ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) → K rw σ := by
    intro hnp hnpm rw hr hodd
    exact hk hr (by
      simp only [beq_false_of_ne hnp, Bool.eq_false_iff.mpr hnpm]
      exact fun hs => hodd hs)
  cases hsp : splitDot name with
  | nil =>
    have h := hwf; unfold perceusPrimWf at h; rw [hsp] at h; cases h
  | cons s0 rs0 =>
    cases rs0 with
    | nil =>
      exact primReadOnly_sim hvar hwf_objs hwf hretwf hargswf hlive hpvs hws hsafe hprim hpm
        ⟨(fun op heq => by rw [hsp] at heq; cases heq),
         (fun ty op heq => by rw [hsp] at heq; cases heq)⟩ hk
    | cons r1 rs1 =>
      cases rs1 with
      | nil =>
        by_cases hnat : s0 = "Nat"
        · subst hnat
          have hprim_n : primNatP r1 pvs = some pv_res := by
            have h := hprim; unfold primP at h; rw [hsp] at h; exact h
          have hnat_wp : HNatPrimWp rt r1 ws K X σ → HPrim.wp rt name ws K X σ := by
            intro h; unfold HPrim.wp; rw [hsp]; exact h
          refine hnat_wp
            (primNatP_sim_fast hvar hsp hwf hretwf hargswf hlive hpvs hws hsafe hprim_n ?_)
          exact hk_plain (fun h => by rw [h] at hsp; simp [splitDot, splitDot.go] at hsp)
            (fun h => by
              simp only [Bool.or_eq_true, beq_iff_eq] at h
              rcases h with (rfl | rfl) | rfl <;> simp [splitDot, splitDot.go] at hsp)
        · cases hw : uintWidth? s0 with
          | some w =>
            have hs0_cases := uintWidth_cases hw
            have hprim_u : primUintP w r1 pvs = some pv_res := by
              have hp := hprim; unfold primP at hp; rw [hsp] at hp
              rcases hs0_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              all_goals exact hp
            have hne_repr : (r1 == "repr") = false := by
              by_cases hr : r1 = "repr"
              · subst hr
                have hwf' := hwf; unfold perceusPrimWf at hwf'; rw [hsp] at hwf'
                rcases hs0_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                all_goals exact False.elim (perceusPrimWf_repr_false (n := as.length) hwf')
              · exact beq_false_of_ne hr
            have huwp : HUintPrimWp rt w r1 ws K σ → HPrim.wp rt name ws K X σ := by
              intro h; unfold HPrim.wp; rw [hsp]
              rcases hs0_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              all_goals
                change (if (r1 == "repr") = true then _ else HUintPrimWp rt _ r1 ws K σ)
                rw [ite_eq_right (by rw [hne_repr]; decide)]
                exact h
            have hnot_c : s0 ≠ "Array" ∧ s0 ≠ "String" ∧ s0 ≠ "ByteArray" := by
              rcases hs0_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
            refine huwp
              (primUintP_sim hvar hsp hw hwf hretwf hargswf hlive hpvs hws hsafe hprim_u ?_)
            exact hk_plain
              (fun h => by
                rw [h] at hsp; cases (by simpa [splitDot, splitDot.go] using hsp :
                  ["Array", "get!InternalBorrowed"] = [s0, r1])
                exact hnot_c.1 rfl)
              (fun h => by
                simp only [Bool.or_eq_true, beq_iff_eq] at h
                rcases h with (rfl | rfl) | rfl
                · cases (by simpa [splitDot, splitDot.go] using hsp :
                    ["Array", "propagateMark"] = [s0, r1]); exact hnot_c.1 rfl
                · cases (by simpa [splitDot, splitDot.go] using hsp :
                    ["ByteArray", "propagateMark"] = [s0, r1]); exact hnot_c.2.2 rfl
                · cases (by simpa [splitDot, splitDot.go] using hsp :
                    ["String", "propagateMark"] = [s0, r1]); exact hnot_c.2.1 rfl)
          | none =>
            exact primReadOnly_sim hvar hwf_objs hwf hretwf hargswf hlive hpvs hws hsafe hprim hpm
              ⟨(fun op heq => by rw [hsp] at heq; cases heq; exact hnat rfl),
               (fun ty op heq => by rw [hsp] at heq; cases heq; exact hw)⟩ hk
      | cons r2 rs2 =>
        exact primReadOnly_sim hvar hwf_objs hwf hretwf hargswf hlive hpvs hws hsafe hprim hpm
          ⟨(fun op heq => by rw [hsp] at heq; cases heq),
           (fun ty op heq => by rw [hsp] at heq; cases heq)⟩ hk

end LeanQbe.T.LeanLCNF.Sem
