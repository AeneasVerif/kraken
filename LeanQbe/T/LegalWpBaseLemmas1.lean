module

public import LeanQbe.T.LegalWfBaseLemmas

/-!
# Legalization semantic preservation base and tree lemmas (Part 1)
-/

set_option autoImplicit false

namespace LeanQbe.T

/-! ## Section 4: Semantic preservation (`Func.legal_wp` / `Func.legal_spec`) -/

section LegalWp

public theorem envRefines_legalEnv (target : LegalTarget) (Γ : Env) :
  EnvRefines target Γ (legalEnv target Γ) :=
  fun _ as bs xs _ P E h =>
    ⟨as, bs, rfl, rfl, xs, P, E, rfl, fun _ _ hp => hp, fun _ _ _ _ hx => hx, h⟩

public theorem valsTup_eq_vals : ∀ {ts : List Ty} (xs : Tup (Arg Val) ts), valsTup xs = vals xs
  | [], () => rfl
  | _ :: _, (a, as) => congrArg (a.val, ·) (valsTup_eq_vals as)

@[simp] public theorem valsTup_single {t : Ty} (a : Arg Val t) :
    valsTup (ts := [t]) (a, ()) = (a.val, ()) := rfl

@[simp] public theorem val_castArgBits {m n : Nat} (h : m = n) (x : Arg Val (.bits m)) :
    (castArgBits h x).val = h ▸ x.val := by
  subst h; rfl

@[simp] public theorem setWidth_cast_bits {m n k : Nat} (h : m = n) (x : BitVec m) :
    (h ▸ x : BitVec n).setWidth k = x.setWidth k := by
  subst h; rfl

public theorem cast_eq_setWidth {m n : Nat} (h : m = n) (x : BitVec m) :
    (h ▸ x : BitVec n) = x.setWidth n := by
  subst h; simp [BitVec.setWidth_eq]

public theorem setWidth_eq_cast {m n : Nat} (h : m = n) (x : BitVec m) :
    (x.setWidth n, ()) = cast (by rw [h]) (x, ()) := by
  subst h; simp [BitVec.setWidth_eq]

public theorem cast_cast_eq {α β : Type} (h₁ : α = β) (h₂ : β = α) (x : α) :
    cast h₂ (cast h₁ x) = x := by
  subst h₁; rfl

private theorem cast_inj {α β : Type} (h : α = β) {x y : α} (heq : cast h x = cast h y) :
    x = y := by
  subst h; exact heq

@[simp] public theorem leafVals_pair (target : LegalTarget) (a b : Ty) (p : Val (.pair a b)) :
    leafVals target (.pair a b) p = tupAppend (leafVals target a p.1) (leafVals target b p.2) := rfl

public theorem tupSplit_valsTup {as bs : List Ty} (fx : Tup (Arg Val) (as ++ bs)) :
    tupSplit (valsTup fx) = (valsTup (tupSplit (as := as) (bs := bs) fx).1,
      valsTup (tupSplit (as := as) (bs := bs) fx).2) := by
  have h := congrArg valsTup (tupAppend_tupSplit fx)
  rw [valsTup_tupAppend] at h
  rw [← h, tupSplit_tupAppend]

public theorem encodeVal_pair_packed (target : LegalTarget) {a b : Ty}
    (h : target.keepsPacked (.pair a b) = true) (p : Val (.pair a b)) :
    encodeVal target (.pair a b) p =
      cast (by simp [LegalTarget.legalTys, h]) (show Tup Val [.pair a b] from (p, ())) := by
  dsimp only [encodeVal]; rw [dite_eq_left h]

private theorem encodeVal_pair_split (target : LegalTarget) {a b : Ty}
    (h : target.keepsPacked (.pair a b) = false) (p : Val (.pair a b)) :
    encodeVal target (.pair a b) p =
      cast (by simp [LegalTarget.legalTys, h])
        (tupAppend (encodeVal target a p.1) (encodeVal target b p.2)) := by
  dsimp only [encodeVal]; rw [dite_eq_right (by rw [h]; exact Bool.false_ne_true)]

public theorem valsTup_packedToTup_encode (target : LegalTarget) {a b : Ty}
    (h : target.keepsPacked (.pair a b) = true)
    {xs : Tup (Arg Val) (target.legalTys (.pair a b))} {p : Val (.pair a b)}
    (hxs : valsTup xs = encodeVal target (.pair a b) p) :
    valsTup (packedToTup h xs) = (p, ()) := by
  rw [valsTup_packedToTup h, hxs, encodeVal_pair_packed target h, cast_cast_eq]

public theorem valsTup_splitToTup_encode (target : LegalTarget) {a b : Ty}
    (h : target.keepsPacked (.pair a b) = false)
    {xs : Tup (Arg Val) (target.legalTys (.pair a b))} {p : Val (.pair a b)}
    (hxs : valsTup xs = encodeVal target (.pair a b) p) :
    valsTup (splitToTup h xs) = tupAppend (encodeVal target a p.1) (encodeVal target b p.2) := by
  rw [valsTup_splitToTup h, hxs, encodeVal_pair_split target h, cast_cast_eq]

public theorem valsTup_tupToPacked_encode (target : LegalTarget) {a b : Ty}
    (h : target.keepsPacked (.pair a b) = true)
    {xs : Tup (Arg Val) [.pair a b]} {p : Val (.pair a b)} (hxs : valsTup xs = (p, ())) :
    valsTup (tupToPacked h xs) = encodeVal target (.pair a b) p := by
  rw [valsTup_tupToPacked h, hxs, encodeVal_pair_packed target h]

public theorem valsTup_tupToSplit_encode (target : LegalTarget) {a b : Ty}
    (h : target.keepsPacked (.pair a b) = false)
    {xs : Tup (Arg Val) (target.legalTys a ++ target.legalTys b)} {p : Val (.pair a b)}
    (hxs : valsTup xs = tupAppend (encodeVal target a p.1) (encodeVal target b p.2)) :
    valsTup (tupToSplit h xs) = encodeVal target (.pair a b) p := by
  rw [valsTup_tupToSplit h, hxs, encodeVal_pair_split target h]

public theorem legalTys_eq_singleton_of_isLegalTy (target : LegalTarget) :
    ∀ {t : Ty}, target.isLegalTy t = true → target.legalTys t = [t]
  | .bool, _ => rfl
  | .bits n, ht => by
    have hmem : n ∈ target.bitWidths := by simpa [LegalTarget.isLegalTy] using ht
    dsimp only [LegalTarget.legalTys]; rw [widenWidth_eq_self_of_mem target hmem]
  | .float _, _ => rfl
  | .pair a b, ht => by
    have hp : target.keepsPacked (.pair a b) = true := by simpa [LegalTarget.isLegalTy] using ht
    dsimp only [LegalTarget.legalTys]; rw [ite_eq_left hp]

public theorem encodeVal_self (target : LegalTarget) :
    ∀ {t : Ty} (ht : target.isLegalTy t = true) (v : Val t),
      encodeVal target t v =
        cast (congrArg (Tup Val) (legalTys_eq_singleton_of_isLegalTy target ht).symm)
          (show Tup Val [t] from (v, ()))
  | .bool, _, _ => rfl
  | .bits n, ht, v => by
    have hmem : n ∈ target.bitWidths := by simpa [LegalTarget.isLegalTy] using ht
    have hw : target.widenWidth n = n := widenWidth_eq_self_of_mem target hmem
    dsimp only [encodeVal, LegalTarget.legalTys]
    exact setWidth_eq_cast hw.symm v
  | .float _, _, _ => rfl
  | .pair a b, ht, v => by
    have hp : target.keepsPacked (.pair a b) = true := by simpa [LegalTarget.isLegalTy] using ht
    exact encodeVal_pair_packed target hp v

private theorem encodeVal_inj (target : LegalTarget) :
    ∀ {t : Ty}, target.supportsTy t = true → Function.Injective (encodeVal target t)
  | .bool, _, a, b, h => congrArg Prod.fst h
  | .bits n, ht, a, b, h => by
    have hle := le_widenWidth_of_supports ht
    have h1 : a.setWidth (target.widenWidth n) = b.setWidth (target.widenWidth n) :=
      congrArg Prod.fst h
    have h' := congrArg (BitVec.setWidth n) h1
    simpa [BitVec.setWidth_setWidth_of_le _ hle, BitVec.setWidth_eq] using h'
  | .float _, _, a, b, h => congrArg Prod.fst h
  | .pair a b, ht, p₁, p₂, h => by
    simp only [LegalTarget.supportsTy, Bool.and_eq_true] at ht
    by_cases hp : target.keepsPacked (.pair a b) = true
    · rw [encodeVal_pair_packed target hp p₁, encodeVal_pair_packed target hp p₂] at h
      exact congrArg Prod.fst (cast_inj (congrArg (Tup Val) (by simp [LegalTarget.legalTys, hp])) h)
    · have hf := Bool.eq_false_iff.mpr hp
      rw [encodeVal_pair_split target hf p₁, encodeVal_pair_split target hf p₂] at h
      have h' := cast_inj (congrArg (Tup Val) (by simp [LegalTarget.legalTys, hf])) h
      have hsp := congrArg tupSplit h'
      simp only [tupSplit_tupAppend, Prod.mk.injEq] at hsp
      exact Prod.ext (encodeVal_inj target ht.1 hsp.1) (encodeVal_inj target ht.2 hsp.2)

private theorem tupAppend_inj {α : Type} {f : α → Type} :
    {as bs : List α} → {x₁ x₂ : Tup f as} → {y₁ y₂ : Tup f bs} →
    tupAppend x₁ y₁ = tupAppend x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂
  | [], _, (), (), _, _, h => ⟨rfl, h⟩
  | _ :: _, _, (_, _), (_, _), _, _, h => by
    have h1 : _ = _ := congrArg Prod.fst h
    have ih := tupAppend_inj (congrArg Prod.snd h)
    exact ⟨Prod.ext h1 ih.1, ih.2⟩

private theorem encodeTup_inj (target : LegalTarget) :
    ∀ {ts : List Ty}, ts.all target.supportsTy = true → Function.Injective (encodeTup target ts)
  | [], _, (), (), _ => rfl
  | _ :: _, ht, (_, _), (_, _), h => by
    simp only [List.all_cons, Bool.and_eq_true] at ht
    dsimp only [encodeTup] at h
    obtain ⟨h1, h2⟩ := tupAppend_inj h
    exact Prod.ext (encodeVal_inj target ht.1 h1) (encodeTup_inj target ht.2 h2)

private theorem encodeTup_one_of_eq {t : Ty} {l : List Ty} (hl : l = [t])
    (heq : l ++ [] = [t]) (v : Val t) (z : Tup Val l)
    (hz : z = cast (congrArg (Tup Val) hl.symm) (show Tup Val [t] from (v, ()))) :
    tupAppend z () = cast (congrArg (Tup Val) heq.symm) (show Tup Val [t] from (v, ())) := by
  subst hl; rw [hz]; rfl

private theorem encodeTup_singleton_eq_cast (target : LegalTarget) {t : Ty}
    (ht : target.isLegalTy t = true)
    (heq : target.legalSig [t] = [t]) (v : Val t) :
    encodeTup target [t] (v, ()) = cast (congrArg (Tup Val) heq.symm)
      (show Tup Val [t] from (v, ())) :=
  encodeTup_one_of_eq (legalTys_eq_singleton_of_isLegalTy target ht) heq v (encodeVal target t v)
    (encodeVal_self target ht v)

private theorem legalPost_of_isLegal (target : LegalTarget) {t : Ty}
    (ht : target.isLegalTy t = true) (Q : Post [t]) (y : Val t) (m : Mem 64)
    (heq : target.legalSig [t] = [t] := by
      simp [LegalTarget.legalSig, legalTys_eq_singleton_of_isLegalTy target ht]) :
    legalPost target Q (cast (congrArg (Tup Val) heq.symm) (show Tup Val [t] from (y, ()))) m ↔
      Q (y, ()) m := by
  have h1 := encodeTup_singleton_eq_cast target ht heq
  constructor
  · rintro ⟨⟨x, ⟨⟩⟩, hx, hq⟩
    rw [h1 x] at hx
    have hx' := cast_inj (congrArg (Tup Val) heq.symm) hx
    have hxy : x = y := congrArg Prod.fst hx'
    subst hxy; exact hq
  · intro hq
    exact ⟨(y, ()), h1 y, hq⟩

/-! ### Value and label relations for `legalExpr_wp` -/

/-- Value context invariant during `legalExpr_wp`. -/
@[expose]
public def CGoodWp (target : LegalTarget) (G : Ctx Val (LVar target Val)) : Prop :=
  ∀ t v lv, ⟨t, v, lv⟩ ∈ G → valsTup lv = encodeVal target t v

/-- Label context invariant during `legalExpr_wp`. -/
@[expose]
public def DGoodWp (target : LegalTarget) (D : Ctx Cont (LLab target Cont)) : Prop :=
  ∀ ts j₁ j₂, ⟨ts, j₁, j₂⟩ ∈ D → ∀ xs m, j₁ xs m → j₂ (encodeTup target ts xs) m

public theorem CGoodWp.weaken {target : LegalTarget} {G G' : Ctx Val (LVar target Val)}
    (hG : ∀ p ∈ G', p ∈ G) (hc : CGoodWp target G) : CGoodWp target G' :=
  fun t v lv hm => hc t v lv (hG _ hm)

public theorem valsTup_legalArg (target : LegalTarget) {G : Ctx Val (LVar target Val)}
  (hc : CGoodWp target G)
    {t : Ty} {a : Arg Val t} {la : Arg (LVar target Val) t} (ha : ArgRel G t a la) :
    valsTup (legalArg target la) = encodeVal target t a.val := by
  cases ha with
  | var hm => exact hc _ _ _ hm
  | imm c => simp [legalArg, Arg.val]

public theorem valsTup_joinArgs (target : LegalTarget) {G : Ctx Val (LVar target Val)}
  (hc : CGoodWp target G) :
    {ts : List Ty} → {as : Tup (Arg Val) ts} → {las : Tup (Arg (LVar target Val)) ts} →
    TRel (ArgRel G) as las → valsTup (joinArgs target las) = encodeTup target ts (valsTup as)
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons ha has => by
    dsimp only [joinArgs, encodeTup, LegalTarget.legalSig]
    rw [valsTup_tupAppend, valsTup_legalArg target hc ha, valsTup_joinArgs target hc has,
      valsTup_cons]

public theorem CGoodWp.pushTRel (target : LegalTarget) {G : Ctx Val (LVar target Val)}
  (hc : CGoodWp target G) :
    {ts : List Ty} → {xs : Tup Val ts} → {lxs : Tup (LVar target Val) ts} →
    TRel (fun t x lv => valsTup lv = encodeVal target t x) xs lxs →
    CGoodWp target (Tup.zip xs lxs ++ G)
  | [], (), (), .nil, _, _, _, hm => hc _ _ _ hm
  | _ :: _, (_, _), (_, _), .cons hx hxs, t, v, lv, hm => by
    dsimp only [Tup.zip, List.cons_append] at hm
    rcases List.mem_cons.1 hm with hhead | htail
    · cases hhead; exact hx
    · exact CGoodWp.pushTRel target hc hxs t v lv htail

public theorem CGoodWp.pushSplit (target : LegalTarget) {G : Ctx Val (LVar target Val)}
  (hc : CGoodWp target G) :
    (ts : List Ty) → (xs : Tup Val ts) →
    CGoodWp target (Tup.zip xs (splitParams target ts (encodeTup target ts xs)) ++ G)
  | [], (), _, _, _, hm => hc _ _ _ hm
  | _ :: us, (x, xs), _, _, _, hm => by
    dsimp only [encodeTup, splitParams, Tup.zip, List.cons_append] at hm
    rw [tupSplit_tupAppend] at hm
    rcases List.mem_cons.1 hm with hhead | htail
    · cases hhead; simp [varsTup_valsTup]
    · exact CGoodWp.pushSplit target hc us xs _ _ _ htail

/-- Lift target continuations into source continuations via `encodeTup`. -/
@[expose]
public def unlegalTupCont (target : LegalTarget) :
    {sig : List (List Ty)} → Tup Cont (sig.map target.legalSig) → Tup Cont sig
  | [], () => ()
  | ts :: _, (j, js) => (fun xs m => j (encodeTup target ts xs) m, unlegalTupCont target js)

public theorem unlegalTupCont_get (target : LegalTarget) :
    {sig : List (List Ty)} → (Js : Tup Cont (sig.map target.legalSig)) →
    {ts : List Ty} → (i : Member ts sig) → (xs : Tup Val ts) → (m : Mem 64) →
    (unlegalTupCont target Js).get i xs m = (Js.get (Member.map target.legalSig i))
      (encodeTup target ts xs) m
  | _ :: _, (_, _), _, .here, _, _ => rfl
  | _ :: _, (_, Js), _, .there i, xs, m => unlegalTupCont_get target Js i xs m

public theorem DGoodWp.pushUnlegal (target : LegalTarget) {D : Ctx Cont (LLab target Cont)}
  (hd : DGoodWp target D) :
    {sig : List (List Ty)} → (Js : Tup Cont (sig.map target.legalSig)) →
    DGoodWp target (Tup.zip (unlegalTupCont target Js) (tupLiftMap target.legalSig Cont Js) ++ D)
  | [], (), _, _, _, hm, xs, m, hj => hd _ _ _ hm xs m hj
  | _ :: _, (_, js), _, _, _, hm, xs, m, hj => by
    dsimp only [unlegalTupCont, tupLiftMap, Tup.zip, List.cons_append] at hm
    rcases List.mem_cons.1 hm with hhead | htail
    · cases hhead; exact hj
    · exact DGoodWp.pushUnlegal target hd js _ _ _ htail xs m hj

/-! ### Bridge helper `_wp` theorems (`unpack*` / `pack*` / `splitLegalToLeaves`) -/

private theorem unpackToLeaves_wp (target : LegalTarget) {Γ : Env} {rs : List Ty} {Q : Post rs}
  {X : XPost} :
    ∀ (t : Ty), target.supportsTy t = true → (a : Arg Val t) →
      {k : Tup (Arg Val) (target.leafTys t) → Expr Val Cont rs} → {m : Mem 64} →
      (∀ fx, valsTup fx = leafVals target t a.val → wp Γ Q X (k fx) m) →
      wp Γ Q X (unpackToLeaves target t a k) m
  | .bool, _, a, k, _, hk => hk (a, ()) rfl
  | .bits n, ht, a, k, _, hk => by
    have hnw : n ≤ target.widenWidth n := le_widenWidth_of_supports ht
    dsimp only [unpackToLeaves]
    split
    · next heq =>
      refine hk _ ?_
      dsimp only [LegalTarget.leafTys, leafVals]
      rw [valsTup_single, val_castArgBits, cast_eq_setWidth heq]
    · dsimp only [wp, Op.wp, OpCode.wp]
      exact hk _ rfl
  | .float _, _, a, k, _, hk => hk (a, ()) rfl
  | .pair a b, ht, p, k, m, hk => by
    simp only [LegalTarget.supportsTy, Bool.and_eq_true] at ht
    cases p with
    | imm c =>
      dsimp only [unpackToLeaves]
      exact hk (leafImm target (.pair a b) c) (by rw [valsTup_leafImm]; rfl)
    | var v =>
      dsimp only [unpackToLeaves, wp, Op.wp, OpCode.wp]
      exact unpackToLeaves_wp target a ht.1 (.var v.1) (fun fx1 h1 =>
        unpackToLeaves_wp target b ht.2 (.var v.2) (fun fx2 h2 =>
          hk (tupAppend fx1 fx2) (by
            dsimp only [LegalTarget.leafTys]
            rw [valsTup_tupAppend, h1, h2]
            rfl)))

public theorem unpackToLegal_wp (target : LegalTarget) {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} :
    ∀ (t : Ty), target.supportsTy t = true → (a : Arg Val t) →
      {k : Tup (Arg Val) (target.legalTys t) → Expr Val Cont rs} → {m : Mem 64} →
      (∀ fx, valsTup fx = encodeVal target t a.val → wp Γ Q X (k fx) m) →
      wp Γ Q X (unpackToLegal target t a k) m
  | .bool, _, a, k, _, hk => hk (a, ()) rfl
  | .bits n, ht, a, k, _, hk => by
    have hnw : n ≤ target.widenWidth n := le_widenWidth_of_supports ht
    dsimp only [unpackToLegal]
    split
    · next heq =>
      refine hk _ ?_
      dsimp only [LegalTarget.legalTys, encodeVal]
      rw [valsTup_single, val_castArgBits, cast_eq_setWidth heq]
    · dsimp only [wp, Op.wp, OpCode.wp]
      exact hk _ rfl
  | .float _, _, a, k, _, hk => hk (a, ()) rfl
  | .pair a b, ht, p, k, m, hk => by
    dsimp only [unpackToLegal]
    by_cases hp : target.keepsPacked (.pair a b) = true
    · rw [dite_eq_left hp]
      exact hk (tupToPacked hp (p, ())) (valsTup_tupToPacked_encode target hp rfl)
    · rw [dite_eq_right hp]
      have hf := Bool.eq_false_iff.mpr hp
      simp only [LegalTarget.supportsTy, Bool.and_eq_true] at ht
      cases p with
      | imm c => exact hk (encodeImm target (.pair a b) c) (by rw [valsTup_encodeImm]; rfl)
      | var v =>
        dsimp only [wp, Op.wp, OpCode.wp]
        exact unpackToLegal_wp target a ht.1 (.var v.1) (fun fx1 h1 =>
          unpackToLegal_wp target b ht.2 (.var v.2) (fun fx2 h2 =>
            hk (tupToSplit hf (tupAppend fx1 fx2))
              (valsTup_tupToSplit_encode target hf (by rw [valsTup_tupAppend, h1, h2]; rfl))))

public theorem packFromLegal_wp (target : LegalTarget) {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} :
    ∀ (t : Ty), target.supportsTy t = true → (la : Tup (Arg Val) (target.legalTys t)) →
      (x : Val t) → valsTup la = encodeVal target t x →
      {k : Arg Val t → Expr Val Cont rs} → {m : Mem 64} →
      (∀ r, r.val = x → wp Γ Q X (k r) m) →
      wp Γ Q X (packFromLegal target t la k) m
  | .bool, _, (a, ()), x, hla, k, _, hk => hk a (congrArg Prod.fst hla)
  | .bits n, ht, (a, ()), x, hla, k, _, hk => by
    have hnw : n ≤ target.widenWidth n := le_widenWidth_of_supports ht
    have ha : a.val = x.setWidth (target.widenWidth n) := congrArg Prod.fst hla
    dsimp only [packFromLegal]
    split
    · next heq =>
      refine hk _ ?_
      rw [val_castArgBits, ha, cast_eq_setWidth heq.symm, BitVec.setWidth_setWidth_of_le _ hnw,
        BitVec.setWidth_eq]
    · dsimp only [wp, Op.wp, OpCode.wp]
      refine hk _ ?_
      change (a.val).setWidth n = x
      rw [ha, BitVec.setWidth_setWidth_of_le _ hnw, BitVec.setWidth_eq]
  | .float _, _, (a, ()), x, hla, k, _, hk => hk a (congrArg Prod.fst hla)
  | .pair a b, ht, xs, p, hxs, k, m, hk => by
    dsimp only [packFromLegal]
    split
    · next hp =>
      exact hk _ (congrArg Prod.fst (valsTup_packedToTup_encode target hp hxs))
    · next hp =>
      have hf := Bool.eq_false_iff.mpr hp
      simp only [LegalTarget.supportsTy, Bool.and_eq_true] at ht
      have hsp := valsTup_splitToTup_encode target hf hxs
      have h12 := congrArg tupSplit hsp
      simp only [tupSplit_valsTup, tupSplit_tupAppend] at h12
      exact packFromLegal_wp target a ht.1 (tupSplit (splitToTup hf xs)).1 p.1
        (congrArg Prod.fst h12)
        (fun va hva => packFromLegal_wp target b ht.2 (tupSplit (splitToTup hf xs)).2 p.2
          (congrArg Prod.snd h12) (fun vb hvb =>
            by
              dsimp only [wp, Op.wp, OpCode.wp]
              exact hk _ (Prod.ext hva hvb)))

public theorem splitLegalToLeaves_wp (target : LegalTarget) {Γ : Env} {rs : List Ty} {Q : Post rs}
  {X : XPost} :
    ∀ (t : Ty), target.supportsTy t = true → (xs : Tup (Arg Val) (target.legalTys t)) →
      (x : Val t) → valsTup xs = encodeVal target t x →
      {k : Tup (Arg Val) (target.leafTys t) → Expr Val Cont rs} → {m : Mem 64} →
      (∀ fx, valsTup fx = leafVals target t x → wp Γ Q X (k fx) m) →
      wp Γ Q X (splitLegalToLeaves target t xs k) m
  | .bool, _, xs, _, hxs, k, _, hk => hk xs hxs
  | .bits _, _, xs, _, hxs, k, _, hk => hk xs hxs
  | .float _, _, xs, _, hxs, k, _, hk => hk xs hxs
  | .pair a b, ht, xs, p, hxs, k, m, hk => by
    simp only [LegalTarget.supportsTy, Bool.and_eq_true] at ht
    dsimp only [splitLegalToLeaves]
    split
    · next hp =>
      have h' : (packedToTup hp xs).1.val = p :=
        congrArg Prod.fst (valsTup_packedToTup_encode target hp hxs)
      exact unpackToLeaves_wp target (.pair a b) (by simp [LegalTarget.supportsTy, ht]) _
        (fun fx hfx => hk fx (by rw [hfx, h']))
    · next hp =>
      have hf := Bool.eq_false_iff.mpr hp
      have hsp := valsTup_splitToTup_encode target hf hxs
      have h12 := congrArg tupSplit hsp
      simp only [tupSplit_valsTup, tupSplit_tupAppend] at h12
      exact splitLegalToLeaves_wp target a ht.1 _ p.1 (congrArg Prod.fst h12) (fun fa hfa =>
        splitLegalToLeaves_wp target b ht.2 _ p.2 (congrArg Prod.snd h12) (fun fb hfb =>
          hk (tupAppend fa fb) (by
            dsimp only [LegalTarget.leafTys]
            rw [valsTup_tupAppend, hfa, hfb]
            rfl)))

public theorem packLeavesToLegal_wp (target : LegalTarget) {Γ : Env} {rs : List Ty} {Q : Post rs}
  {X : XPost} :
    ∀ (t : Ty), target.supportsTy t = true → (fx : Tup (Arg Val) (target.leafTys t)) →
      (x : Val t) → valsTup fx = leafVals target t x →
      {k : Tup (Arg Val) (target.legalTys t) → Expr Val Cont rs} → {m : Mem 64} →
      (∀ res, valsTup res = encodeVal target t x → wp Γ Q X (k res) m) →
      wp Γ Q X (packLeavesToLegal target t fx k) m
  | .bool, _, fx, _, hfx, k, _, hk => hk fx hfx
  | .bits _, _, fx, _, hfx, k, _, hk => hk fx hfx
  | .float _, _, fx, _, hfx, k, _, hk => hk fx hfx
  | .pair a b, ht, fx, p, hfx, k, m, hk => by
    simp only [LegalTarget.supportsTy, Bool.and_eq_true] at ht
    dsimp only [LegalTarget.leafTys] at fx hfx
    dsimp only [packLeavesToLegal]
    have h12 := congrArg (tupSplit (as := target.leafTys a) (bs := target.leafTys b)) hfx
    rw [leafVals_pair, tupSplit_tupAppend, tupSplit_valsTup] at h12
    have h1 : valsTup (tupSplit (as := target.leafTys a) (bs := target.leafTys b) fx).1 = leafVals
      target a p.1 :=
      congrArg Prod.fst h12
    have h2 : valsTup (tupSplit (as := target.leafTys a) (bs := target.leafTys b) fx).2 = leafVals
      target b p.2 :=
      congrArg Prod.snd h12
    split
    · next hp =>
      exact packLeavesToLegal_wp target a ht.1 _ p.1 h1 (fun la hla =>
        packLeavesToLegal_wp target b ht.2 _ p.2 h2 (fun lb hlb =>
          packFromLegal_wp target a ht.1 la p.1 hla (fun va hva =>
            packFromLegal_wp target b ht.2 lb p.2 hlb (fun vb hvb =>
              by
                dsimp only [wp, Op.wp, OpCode.wp]
                exact hk _ (valsTup_tupToPacked_encode target hp
                  (by rw [valsTup_single]; exact congrArg (·, ()) (Prod.ext hva hvb)))))))
    · next hp =>
      have hf := Bool.eq_false_iff.mpr hp
      exact packLeavesToLegal_wp target a ht.1 _ p.1 h1 (fun la hla =>
        packLeavesToLegal_wp target b ht.2 _ p.2 h2 (fun lb hlb =>
          hk _ (valsTup_tupToSplit_encode target hf
            (by rw [valsTup_tupAppend, hla, hlb]))))

/-! ### Scalar BitVec widening, masking, sign-extension, ternary logic, and bool-op `_wp` helpers -/

public theorem emitMaskToN_wp {target_Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {n w : Nat} (hnw : n ≤ w) {x : Arg Val (.bits w)} {v : BitVec w} (hx : x.val = v)
    {k : Arg Val (.bits w) → Expr Val Cont rs} {m : Mem 64}
    (hk : ∀ r, r.val = (v.setWidth n).setWidth w → wp target_Γ Q X (k r) m) :
    wp target_Γ Q X (emitMaskToN n w x k) m :=
  (maskToNEmit_bundle (.withWidth w) List.mem_cons_self hnw).wp_eq (x, ())
    (fun r hr => hk r (hx ▸ hr)) (maskToNEmit_eq_emitMaskToN n w x k)

public theorem emitSextToW_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {n w : Nat} (hn0 : 0 < n) (hnw : n ≤ w) {x : Arg Val (.bits w)} {a : BitVec n}
    (hx : x.val = a.setWidth w) {k : Arg Val (.bits w) → Expr Val Cont rs} {m : Mem 64}
    (hk : ∀ r, r.val = a.signExtend w → wp Γ Q X (k r) m) :
    wp Γ Q X (emitSextToW n w x k) m :=
  (sextToWEmit_bundle (.withWidth w) List.mem_cons_self hn0 hnw).wp_eq (x, ()) ⟨a, hx, hk⟩
    (sextToWEmit_eq_emitSextToW n w x k)

private theorem pow2_of_land_pred_eq_zero {n : Nat} (hn2 : 2 ≤ n) (h : n &&& (n - 1) = 0) :
    1 ≤ n.log2 ∧ n = 2 ^ n.log2 := by
  let k := n.log2
  have hk1 : 1 ≤ k := (Nat.le_log2 (by omega)).mpr (by omega)
  have hle : 2 ^ k ≤ n := Nat.log2_self_le (by omega)
  have hlt : n < 2 ^ (k + 1) := Nat.lt_log2_self
  refine ⟨hk1, ?_⟩
  by_cases hne : n = 2 ^ k
  · exact hne
  · have hlt_n : 2 ^ k ≤ n - 1 := by omega
    have hlt_n1 : n - 1 < 2 ^ (k + 1) := by omega
    have hbit_of : ∀ x : Nat, 2 ^ k ≤ x → x < 2 ^ (k + 1) → x.testBit k = true := fun x h1 h2 => by
      have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv : x / 2 ^ k = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      decide
    have hb1 : n.testBit k = true := hbit_of n hle hlt
    have hb2 : (n - 1).testBit k = true := hbit_of (n - 1) hlt_n hlt_n1
    have hb_and : (n &&& (n - 1)).testBit k = true := by
      rw [Nat.testBit_and, hb1, hb2]; rfl
    rw [h] at hb_and
    simp at hb_and

private theorem umagic_nat_eq {W D M S X : Nat} (hD : 0 < D) (hX : X ≤ W - 1)
    (hlo : S ≤ M * D) (hhi : (W - 1) * (M * D - S) < S) :
    (X * M) / S = X / D := by
  let q := X / D; let r := X % D; let e := M * D - S
  have hdiv : D * q + r = X := Nat.div_add_mod X D
  have hr : r < D := Nat.mod_lt X hD
  have hlo' : q * S ≤ X * M := by
    calc q * S ≤ q * (M * D) := Nat.mul_le_mul_left q hlo
      _ = (D * q) * M := by ac_rfl
      _ ≤ (D * q + r) * M := Nat.mul_le_mul_right M (Nat.le_add_right _ r)
      _ = X * M := by rw [hdiv]
  have hmul_lt : (X * M) * D < ((q + 1) * S) * D := by
    have hXe : X * e < S := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e hX) hhi
    have hDr : S ≤ (D - r) * S := Nat.le_mul_of_pos_left S (by omega)
    have hXDr : (q + 1) * D = X + (D - r) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q D, ← hdiv]; omega
    calc (X * M) * D = X * (S + e) := by rw [Nat.mul_assoc, (Nat.add_sub_of_le hlo).symm]
      _ = X * S + X * e := Nat.mul_add X S e
      _ < X * S + (D - r) * S := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hXe _) (by omega)
      _ = ((q + 1) * S) * D := by rw [← Nat.add_mul, ← hXDr]; ac_rfl
  exact Nat.div_eq_of_lt_le hlo' (Nat.lt_of_mul_lt_mul_right hmul_lt)

private theorem nat_add_half_diff_mod {a b : Nat} (h : a ≤ b) :
    a + (b - a) / 2 = (a + b) / 2 := by
  rw [show a + b = (b - a) + 2 * a by omega, Nat.add_mul_div_left (b - a) a (by decide)]
  omega

private theorem nat_add_half_diff_le {a b : Nat} (h : a ≤ b) : a + (b - a) / 2 ≤ b := by omega

private theorem countModMul_val_eq {W n : Nat} (hn3 : 3 ≤ n) (hnW : n < W)
    (hnot : n &&& (n - 1) ≠ 0) (v : BitVec W) :
    let s := Nat.log2 n
    let M := 2 ^ (W + (s + 1)) / n + 1
    let mulImm : BitVec W := BitVec.ofNat W (M - 2 ^ W)
    let hi : BitVec W := BitVec.ofNat W (v.toNat * mulImm.toNat / 2 ^ W)
    let t1 : BitVec W := v - hi
    let t2 : BitVec W := t1 >>> ((1#W : BitVec W).toNat % W)
    let t3 : BitVec W := hi + t2
    let q : BitVec W := t3 >>> ((BitVec.ofNat W s).toNat % W)
    v - q * BitVec.ofNat W n = BitVec.ofNat W (v.toNat % n) := by
  dsimp only
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn3
  have hpowW : W < 2 ^ W := @Nat.lt_pow_self W 2 (by decide)
  have hs1 : 1 ≤ Nat.log2 n := (Nat.le_log2 (Nat.ne_of_gt hn0)).mpr (Nat.le_trans (by decide) hn3)
  have hs_le : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (Nat.ne_of_gt hn0)
  have hs_lt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hs_ne : n ≠ 2 ^ Nat.log2 n := fun he => hnot (by
    rw [he, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self])
  have h2s_lt : 2 ^ Nat.log2 n < n := Nat.lt_of_le_of_ne hs_le hs_ne.symm
  have hs_pow : Nat.log2 n < 2 ^ Nat.log2 n := @Nat.lt_pow_self (Nat.log2 n) 2 (by decide)
  have hsW : Nat.log2 n < W := Nat.lt_trans (Nat.lt_of_lt_of_le hs_pow hs_le) hnW
  have hs2W : Nat.log2 n + 1 ≤ W := hsW
  generalize hs_def : Nat.log2 n = s at hs1 hs_le hs_lt h2s_lt hsW hs2W ⊢
  clear hs_ne hs_pow hnot hs_def
  have hB_split : 2 ^ (W + (s + 1)) = 2 ^ W * 2 ^ (s + 1) := Nat.pow_add 2 W (s + 1)
  have hB_split1 : 2 ^ (W + (s + 1)) = 2 ^ (W + 1) * 2 ^ s := by
    rw [show W + (s + 1) = (W + 1) + s by clear v; omega, Nat.pow_add]
  have hMge : 2 ^ W ≤ 2 ^ (W + (s + 1)) / n + 1 :=
    Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hn0).mpr (Nat.le_of_lt (by
      rw [hB_split]; exact Nat.mul_lt_mul_of_pos_left hs_lt (Nat.two_pow_pos W))))
  have hMlt : 2 ^ (W + (s + 1)) / n + 1 < 2 ^ (W + 1) := by
    have h2s_powW : 2 ^ s + 1 ≤ 2 ^ W := by
      have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs2W
      have h2 := Nat.two_pow_pos s
      rw [Nat.pow_succ] at h1; clear v hMge; omega
    have hmul_lt : 2 ^ (W + (s + 1)) < (2 ^ (W + 1) - 1) * n := by
      have hsub_mul : (2 ^ (W + 1) - 1) * (2 ^ s + 1) ≤ (2 ^ (W + 1) - 1) * n :=
        Nat.mul_le_mul_left _ h2s_lt
      have hpow2W1 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, ← hB_split1] at hsub_mul
      clear v hMge; omega
    have hdiv_lt : 2 ^ (W + (s + 1)) / n < 2 ^ (W + 1) - 1 :=
      (Nat.div_lt_iff_lt_mul hn0).mpr hmul_lt
    have hpos : 1 ≤ 2 ^ (W + 1) := Nat.one_le_two_pow
    clear v hmul_lt h2s_powW hMge; omega
  have hdivB : n * (2 ^ (W + (s + 1)) / n) + 2 ^ (W + (s + 1)) % n = 2 ^ (W + (s + 1)) :=
    Nat.div_add_mod _ _
  have hmodB : 2 ^ (W + (s + 1)) % n < n := Nat.mod_lt _ hn0
  generalize hqM : 2 ^ (W + (s + 1)) / n + 1 = M at hMge hMlt ⊢
  have hlo : 2 ^ (W + (s + 1)) ≤ M * n := by
    generalize 2 ^ (W + (s + 1)) / n = qB at hdivB hqM
    generalize 2 ^ (W + (s + 1)) % n = rB at hdivB hmodB
    subst hqM; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm qB n, ← hdivB]
    exact Nat.add_le_add_left (Nat.le_of_lt hmodB) _
  have hhi : (2 ^ W - 1) * (M * n - 2 ^ (W + (s + 1))) < 2 ^ (W + (s + 1)) := by
    have herr : M * n - 2 ^ (W + (s + 1)) ≤ n := by
      generalize 2 ^ (W + (s + 1)) / n = qB at hdivB hqM
      generalize 2 ^ (W + (s + 1)) % n = rB at hdivB hmodB
      subst hqM; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm qB n, ← hdivB]
      clear v hMge hMlt hlo; omega
    calc (2 ^ W - 1) * (M * n - 2 ^ (W + (s + 1))) ≤ (2 ^ W - 1) * n := Nat.mul_le_mul_left _ herr
      _ < 2 ^ W * n := Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos W) (by decide)) hn0
      _ < 2 ^ W * 2 ^ (s + 1) := Nat.mul_lt_mul_of_pos_left hs_lt (Nat.two_pow_pos W)
      _ = 2 ^ (W + (s + 1)) := hB_split.symm
  clear hdivB hmodB hqM
  have hmlt : M - 2 ^ W < 2 ^ W := by rw [Nat.pow_succ] at hMlt; clear v hlo hhi; omega
  have hm_eq : M - 2 ^ W + 2 ^ W = M := Nat.sub_add_cancel hMge
  have hm_toNat : (BitVec.ofNat W (M - 2 ^ W)).toNat = M - 2 ^ W := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmlt]
  let hi : BitVec W := BitVec.ofNat W (v.toNat * (BitVec.ofNat W (M - 2 ^ W)).toNat / 2 ^ W)
  have hhi_toNat : hi.toNat = v.toNat * (M - 2 ^ W) / 2 ^ W := by
    dsimp only [hi]
    rw [hm_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt v.isLt hmlt))]
  have hhi_le_x : hi.toNat ≤ v.toNat := by
    rw [hhi_toNat]
    exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm (2 ^ W) v.toNat]
      exact Nat.mul_le_mul_left v.toNat (Nat.le_of_lt hmlt))
  have h4W : 4 ≤ W := Nat.lt_of_le_of_lt hn3 hnW
  have h2_le_2W : 2 ≤ 2 ^ W :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h4W)
  have h1_mod : (1#W : BitVec W).toNat % W = 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) h2_le_2W),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) h4W)]
  have hs_mod : (BitVec.ofNat W s).toNat % W = s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hsW hpowW), Nat.mod_eq_of_lt hsW]
  have ht1 : (v - hi).toNat = v.toNat - hi.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hhi_le_x)
  have ht2 : ((v - hi) >>> ((1#W : BitVec W).toNat % W)).toNat = (v.toNat - hi.toNat) / 2 := by
    rw [h1_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ht1, Nat.pow_one]
  let t3 : BitVec W := hi + ((v - hi) >>> ((1#W : BitVec W).toNat % W))
  have ht3 : t3.toNat = (v.toNat * M) / 2 ^ (W + 1) := by
    have ht3_half : t3.toNat = (hi.toNat + v.toNat) / 2 := by
      dsimp only [t3]
      rw [BitVec.toNat_add, ht2,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (nat_add_half_diff_le hhi_le_x) v.isLt)]
      exact nat_add_half_diff_mod hhi_le_x
    have hhi_plus_x : hi.toNat + v.toNat = (v.toNat * M) / 2 ^ W := by
      rw [hhi_toNat,
        ← Nat.add_mul_div_left (v.toNat * (M - 2 ^ W)) v.toNat (Nat.two_pow_pos W),
        Nat.mul_comm (2 ^ W) v.toNat, ← Nat.mul_add, hm_eq]
    rw [ht3_half, hhi_plus_x, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  let q : BitVec W := t3 >>> ((BitVec.ofNat W s).toNat % W)
  have hq : q.toNat = v.toNat / n := by
    dsimp only [q]
    rw [hs_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ht3,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_right_comm W 1 s]
    exact umagic_nat_eq hn0 (Nat.le_pred_of_lt v.isLt) hlo hhi
  have hn_toNat : (BitVec.ofNat W n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hnW hpowW)]
  have hqn_le : q.toNat * n ≤ v.toNat := hq ▸ Nat.div_mul_le_self _ _
  have hqn : (q * BitVec.ofNat W n).toNat = q.toNat * n := by
    rw [BitVec.toNat_mul, hn_toNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hqn_le v.isLt)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hqn ▸ hqn_le)), hqn, hq,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hn0) (Nat.lt_trans hnW hpowW)),
    Nat.mul_comm, ← Nat.mod_def]

private theorem emitCountModMul_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {W n : Nat} (hn3 : 3 ≤ n) (hnW : n < W) (hnot : n &&& (n - 1) ≠ 0)
    {x : Arg Val (.bits W)} {k : Arg Val (.bits W) → Expr Val Cont rs} {m : Mem 64}
    (hk : ∀ r, r.val = BitVec.ofNat W (x.val.toNat % n) → wp Γ Q X (k r) m) :
    wp Γ Q X (emitCountModMul W n x k) m :=
  (emitCountModMul_bundle .aarch64 W n).wp (x, ()) fun r hr =>
    hk r (hr.trans (countModMul_val_eq hn3 hnW hnot x.val))

public theorem emitCountMod_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {n w : Nat} (hn0 : 0 < n) (hnw : n < w) {c : Arg Val (.bits w)} {b : BitVec n}
    (hc : c.val = b.setWidth w) {k : Arg Val (.bits w) → Expr Val Cont rs} {m : Mem 64}
    (hk : ∀ r, r.val = BitVec.ofNat w (b.toNat % n) → wp Γ Q X (k r) m) :
    wp Γ Q X (emitCountMod n w c k) m := by
  have h2nw : 2 ^ n < 2 ^ w := Nat.pow_lt_pow_right (by omega) hnw
  have hcn : c.val.toNat = b.toNat := by
    rw [hc, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt h2nw)]
  cases c with
  | imm cb =>
    dsimp only [emitCountMod]
    exact hk _ (by dsimp only [Arg.val] at hcn ⊢; rw [hcn])
  | var v =>
    dsimp only [emitCountMod]
    split
    · next hn1 =>
      have hne1 : n = 1 := by omega
      exact hk (.imm 0#w) (by
        apply BitVec.eq_of_toNat_eq
        dsimp only [Arg.val_imm]
        have hmod0 : b.toNat % n = 0 := by
          rw [congrArg (b.toNat % ·) hne1, Nat.mod_one]
        rw [BitVec.toNat_zero, BitVec.toNat_ofNat, hmod0, Nat.zero_mod])
    · next hn1 =>
      split
      · next hwn => exact absurd hnw (by omega)
      · next hwn =>
        split
        · next hpow2 =>
          dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val]
          refine hk (.var _) ?_
          have ⟨_, hnp⟩ := pow2_of_land_pred_eq_zero (n := n) (by omega) (by simpa using hpow2)
          have hpow : w < 2 ^ w := @Nat.lt_pow_self w 2 (by decide)
          have hn_lt : n < 2 ^ w := Nat.lt_trans hnw hpow
          have hm_toNat : (BitVec.ofNat w (n - 1)).toNat = 2 ^ n.log2 - 1 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact congrArg (· - 1) hnp
          apply BitVec.eq_of_toNat_eq
          dsimp only [Arg.val, lift2] at hcn ⊢
          rw [BitVec.toNat_and, hm_toNat, hcn, Nat.and_two_pow_sub_one_eq_mod, ← hnp,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hn0) hn_lt)]
        · next hpow2 =>
          have hnot : n &&& (n - 1) ≠ 0 := by simpa using hpow2
          have hn3 : 3 ≤ n := by
            by_cases hn2 : n = 2
            · exact absurd (by rw [hn2]; decide) hnot
            · omega
          split
          · exact emitCountModMul_wp hn3 hnw hnot fun r hr => hk r (by
              dsimp only [Arg.val] at hcn hr ⊢; rw [hr, hcn])
          · next hwide =>
            have hwlt64 : w < 64 := by
              by_cases hge : 64 ≤ w
              · exact absurd (by simp [hge]) hwide
              · omega
            have hzext : ∀ (a : Arg Val (.bits w)) (k' : Tup Val [.bits 64] → Expr Val Cont rs),
                wp Γ Q X (.let_ (op1 (.zext w 64) a) k') m =
                wp Γ Q X (k' (a.val.setWidth 64, ())) m := fun _ _ => rfl
            have htrunc : ∀ (a : Arg Val (.bits 64)) (k' : Tup Val [.bits w] → Expr Val Cont rs),
                wp Γ Q X (.let_ (op1 (.trunc 64 w) a) k') m =
                wp Γ Q X (k' (a.val.setWidth w, ())) m := fun _ _ => rfl
            rw [hzext]
            refine emitCountModMul_wp hn3 (by omega) hnot fun rem hrem => ?_
            rw [htrunc]
            refine hk (.var _) ?_
            have hpoww : w < 2 ^ w := @Nat.lt_pow_self w 2 (by decide)
            have hpow64 : w < 2 ^ 64 := Nat.lt_trans hwlt64 (Nat.lt_pow_self (by decide))
            have hxw_toNat : (v.setWidth 64).toNat = b.toNat := by
              dsimp only [Arg.val] at hcn
              rw [BitVec.toNat_setWidth, hcn,
                Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans b.isLt h2nw)
                  (Nat.pow_lt_pow_right (by omega) hwlt64))]
            change (rem.val : BitVec 64) = BitVec.ofNat 64 ((v.setWidth 64).toNat % n) at hrem
            change rem.val.setWidth w = BitVec.ofNat w (b.toNat % n)
            rw [hrem, hxw_toNat]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hn0) (Nat.lt_trans hnw hpow64)),
              Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hn0) (Nat.lt_trans hnw hpoww))]

public theorem emitBoolCmp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (o : CmpOp) (a b : Arg Val .bool) {k : Arg Val .bool → Expr Val Cont rs} {m : Mem 64}
    (hk : ∀ r, r.val = o.evalBool a.val b.val → wp Γ Q X (k r) m) :
    wp Γ Q X (emitBoolCmp o a b k) m :=
  (boolCmpEmit_bundle .aarch64 o).wp_eq (a, b, ()) hk (boolCmpEmit_eq_emitBoolCmp o a b k)

public theorem emitBoolSelect_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (c a b : Arg Val .bool) {k : Arg Val .bool → Expr Val Cont rs} {m : Mem 64}
    (hk : ∀ r, r.val = (if c.val then a.val else b.val) → wp Γ Q X (k r) m) :
    wp Γ Q X (emitBoolSelect c a b k) m :=
  (boolSelectEmit_bundle .aarch64).wp_eq (c, a, b, ()) hk rfl

public theorem emitTernlogBits_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {w : Nat}
    (a b c : Arg Val (.bits w)) (imm : BitVec 8)
    {k : Arg Val (.bits w) → Expr Val Cont rs} {m : Mem 64}
    (hk : ∀ r, r.val = ternaryLogic a.val b.val c.val imm → wp Γ Q X (k r) m) :
    wp Γ Q X (emitTernlogBits w a b c imm k) m :=
  (ternlogBitsEmit_bundle (.withWidth w) List.mem_cons_self imm).wp_eq (a, b, c, ()) hk
    (ternlogBitsEmit_eq_emitTernlogBits w imm a b c k)

public theorem emitTernlogBool_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (a b c : Arg Val .bool) (imm : BitVec 8)
    {k : Arg Val .bool → Expr Val Cont rs} {m : Mem 64}
    (hk : ∀ r, r.val = ternaryLogicBool a.val b.val c.val imm → wp Γ Q X (k r) m) :
    wp Γ Q X (emitTernlogBool a b c imm k) m :=
  (ternlogBoolEmit_bundle .aarch64 imm).wp_eq (a, b, c, ()) hk
    (ternlogBoolEmit_eq_emitTernlogBool imm a b c k)


end LegalWp

end LeanQbe.T
