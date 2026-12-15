module

public import LeanQbe.T.LegalCheck3a

/-!
# Target legality proofs for `LeanQbe.T.Legal` (Part 3a-ii: `legalOp_isLegal`)
-/

set_option autoImplicit false

namespace LeanQbe.T

section LegalIsLegal

private theorem ite_isLegal {target : LegalTarget} {Γ : List (Ty × VarKind)} {Δ : List (List Ty)}
    {rs : List Ty} {p : Prop} [Decidable p] {t e : Expr K KL rs}
    (ht : p → (toTFlat t Γ.length Δ.length).isLegal target Γ Δ = true)
    (he : ¬p → (toTFlat e Γ.length Δ.length).isLegal target Γ Δ = true) :
    (toTFlat (if p then t else e) Γ.length Δ.length).isLegal target Γ Δ = true := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ht h
  · rw [ite_eq_right h]; exact he h

private theorem dite_isLegal {target : LegalTarget} {Γ : List (Ty × VarKind)} {Δ : List (List Ty)}
    {rs : List Ty} {p : Prop} [Decidable p] {t : p → Expr K KL rs} {e : ¬p → Expr K KL rs}
    (ht : ∀ h, (toTFlat (t h) Γ.length Δ.length).isLegal target Γ Δ = true)
    (he : ∀ h, (toTFlat (e h) Γ.length Δ.length).isLegal target Γ Δ = true) :
    (toTFlat (dite p t e) Γ.length Δ.length).isLegal target Γ Δ = true := by
  by_cases h : p
  · rw [dite_eq_left h]; exact ht h
  · rw [dite_eq_right h]; exact he h

private theorem isLegalTy_bits {target : LegalTarget} {w : Nat} (hw : w ∈ target.bitWidths) :
    target.isLegalTy (.bits w) = true := decide_eq_true hw

private theorem isLegalTy_float {target : LegalTarget} {f : Fmt} (hf : f ∈ target.floatFmts) :
    target.isLegalTy (.float f) = true := decide_eq_true hf

private theorem supportsTy_pair {target : LegalTarget} {a b : Ty}
    (h : target.supportsTy (.pair a b) = true) :
    target.supportsTy a = true ∧ target.supportsTy b = true := (Bool.and_eq_true _ _).mp h

private theorem supportsTy_float {target : LegalTarget} {f : Fmt}
    (h : target.supportsTy (.float f) = true) : f ∈ target.floatFmts :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1

private theorem isLegalSig_bits2 {target : LegalTarget} {w : Nat}
    (hleg : target.isLegalTy (.bits w) = true) :
    target.isLegalSig [.bits w, .bits w] = true := by
  change (target.isLegalTy (.bits w) && (target.isLegalTy (.bits w) && true)) = true
  rw [hleg]; rfl

private theorem isLegalSig_bitsBool {target : LegalTarget} {w : Nat}
    (hleg : target.isLegalTy (.bits w) = true) :
    target.isLegalSig [.bits w, .bool] = true := by
  change (target.isLegalTy (.bits w) && true) = true; rw [hleg]; rfl

private theorem isLegalOp_of_bool {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u a : Bool} (ha : a = true) (h : target.isLegalOp op u = a) :
    target.isLegalOp op u = true := h.trans ha

private theorem isLegalOp_of_and2 {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u a b : Bool} (ha : a = true) (hb : b = true)
    (h : target.isLegalOp op u = (a && b)) :
    target.isLegalOp op u = true := by rw [h, ha, hb]; rfl

private theorem isLegalOp_of_and3 {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u a b c : Bool} (ha : a = true) (hb : b = true) (hc : c = true)
    (h : target.isLegalOp op u = (a && b && c)) :
    target.isLegalOp op u = true := by rw [h, ha, hb, hc]; rfl

private def LegalOpGoal (target : LegalTarget) (Δ : List (List Ty)) (rs : List Ty)
    (Γ : List (Ty × VarKind)) (LG : Ctx K (LVar target K)) (nv₁ : Nat)
    {as ts : List Ty} (code : OpCode as ts) : Prop :=
  ∀ {args₁ : Tup (Arg K) as} {args₂ : Tup (Arg (LVar target K)) as},
    TRel (ArgRel LG) args₁ args₂ → target.supportsOpCode code = true →
    ∀ {k : Tup (LVar target K) ts → Expr K KL rs},
      IsLegalCont target Γ Δ
        (fun Γ' res =>
          ∀ t v₂, (∃ v₁, ⟨t, v₁, v₂⟩ ∈ Tup.zip (Tup.levels ts nv₁) res) →
            ArgsNormal target Γ' v₂) k →
      (toTFlat (legalOp target (Op.mk code args₂) k) Γ.length Δ.length).isLegal target Γ Δ = true

private theorem legalOp_binArith_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (hv : target.valid = true) {Γ : List (Ty × VarKind)} (t : Ty)
    (hsupp : target.supportsTy t = true) (op : (u : Ty) → OpCode [u, u] [u])
    (hnp : ∀ u, (op u).isPackBridge = false)
    (hvec : ∀ a b unif, target.isLegalTy (.pair a b) = true →
      target.vecIntOpSupported (op (.pair a b)) (.pair a b) unif = true →
      target.isLegalOp (op (.pair a b)) unif = true)
    (hbits : ∀ w u, w ∈ target.bitWidths → target.isLegalOp (op (.bits w)) u = true)
    (boolOp : OpCode [.bool, .bool] [.bool])
    (hnpB : boolOp.isPackBridge = false) (hlegB : ∀ u, target.isLegalOp boolOp u = true)
    (la lb : LVar target K t) (ha : ArgsNormal target Γ la) (hb : ArgsNormal target Γ lb)
    (k : LVar target K t → Expr K KL rs)
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k) :
    (toTFlat (legalBinTree target op (fun u unif => target.vecIntOpSupported (op u) u unif)
        (fun x y cont => .let_ (op2 boolOp x y) fun r => cont (.var r.1))
        (fun n x y cont => legalBitsArith target n (op (.bits n)) x y cont)
        (legalFloatBits2 fun w => op (.bits w)) (fun _ _ => false)
        t la lb none k) Γ.length Δ.length).isLegal target Γ Δ = true :=
  legalBinTree_isLegal target (fun u => target.supportsTy u = true)
    (fun _ _ h => supportsTy_pair h) op _ hnp
    (fun a b unif _ hp hvs => hvec a b unif hp hvs) _ _ _ _
    (fun _ Γ' x y _ hx hy hc' =>
      isLegal_let_op2_normal target boolOp x y _ hnpB (hlegB _) hx hy rfl
        (hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' rfl)))
    (fun _ hP _ x y _ hx hy hc' => legalBitsArith_isLegal target hv hP _ x y hx hy hc')
    (fun f hP _ x y _ hx hy hc' =>
      legalFloatBits2_isLegal target hv (fun w => op (.bits w)) hbits
        (fun w => hnp (.bits w)) f (supportsTy_float hP) x y hx hy hc')
    t hsupp la lb none ha hb hk

private theorem legalOp_binBit_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (hv : target.valid = true) {Γ : List (Ty × VarKind)} (t : Ty)
    (hsupp : target.supportsTy t = true) (op : (u : Ty) → OpCode [u, u] [u])
    (hnp : ∀ u, (op u).isPackBridge = false)
    (hvec : ∀ a b unif, target.isLegalTy (.pair a b) = true →
      target.vecIntOpSupported (op (.pair a b)) (.pair a b) unif = true →
      target.isLegalOp (op (.pair a b)) unif = true)
    (hbits : ∀ w u, w ∈ target.bitWidths → target.isLegalOp (op (.bits w)) u = true)
    (hflt : ∀ f u, target.scalarFloatBitwise = true → f ∈ target.floatFmts →
      target.isLegalOp (op (.float f)) u = true)
    (hlegB : ∀ u, target.isLegalOp (op .bool) u = true)
    (la lb : LVar target K t) (ha : ArgsNormal target Γ la) (hb : ArgsNormal target Γ lb)
    (k : LVar target K t → Expr K KL rs)
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k) :
    (toTFlat (legalBinTree target op (fun u unif => target.vecIntOpSupported (op u) u unif)
        (fun x y cont => .let_ (op2 (op .bool) x y) fun r => cont (.var r.1))
        (fun n x y cont => legalBitsArith target n (op (.bits n)) x y cont)
        (legalFloatBit2 target (fun w => op (.bits w)) (fun f => op (.float f))) (fun _ _ => false)
        t la lb none k) Γ.length Δ.length).isLegal target Γ Δ = true :=
  legalBinTree_isLegal target (fun u => target.supportsTy u = true)
    (fun _ _ h => supportsTy_pair h) op _ hnp
    (fun a b unif _ hp hvs => hvec a b unif hp hvs) _ _ _ _
    (fun _ Γ' x y _ hx hy hc' =>
      isLegal_let_op2_normal target (op .bool) x y _ (hnp .bool) (hlegB _) hx hy rfl
        (hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' rfl)))
    (fun _ hP _ x y _ hx hy hc' => legalBitsArith_isLegal target hv hP _ x y hx hy hc')
    (fun f hP _ x y _ hx hy hc' =>
      legalFloatBit2_isLegal target hv (fun w => op (.bits w)) (fun f' => op (.float f'))
        hbits hflt (fun w => hnp (.bits w)) (fun f' => hnp (.float f'))
        f (supportsTy_float hP) x y hx hy hc')
    t hsupp la lb none ha hb hk

private theorem legalOp_binShift_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (hv : target.valid = true) {Γ : List (Ty × VarKind)} (t : Ty)
    (hsupp : target.supportsTy t = true) (op : (u : Ty) → OpCode [u, u] [u])
    (hnp : ∀ u, (op u).isPackBridge = false)
    (hvec : ∀ a b unif, target.isLegalTy (.pair a b) = true →
      target.vecIntOpSupported (op (.pair a b)) (.pair a b) unif = true →
      target.isLegalOp (op (.pair a b)) unif = true)
    (hbits : ∀ w u, w ∈ target.bitWidths → target.isLegalOp (op (.bits w)) u = true)
    (fUnif : (u : Ty) → Arg (LVar target K) u → Bool)
    (la lb : LVar target K t) (rhsOrig : Arg (LVar target K) t)
    (ha : ArgsNormal target Γ la) (hb : ArgsNormal target Γ lb)
    (k : LVar target K t → Expr K KL rs)
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k) :
    (toTFlat (legalBinTree target op (fun u unif => target.vecIntOpSupported (op u) u unif)
        (fun x _ cont => cont x)
        (fun n x y cont => legalBitsArith target n (op (.bits n)) x y cont)
        (legalFloatBits2 fun w => op (.bits w)) fUnif
        t la lb (some rhsOrig) k) Γ.length Δ.length).isLegal target Γ Δ = true :=
  legalBinTree_isLegal target (fun u => target.supportsTy u = true)
    (fun _ _ h => supportsTy_pair h) op _ hnp
    (fun a b unif _ hp hvs => hvec a b unif hp hvs) _ _ _ _
    (fun _ Γ' x _ _ hx _ hc' => hc' Γ' x (CtxExtends.refl Γ') hx)
    (fun _ hP _ x y _ hx hy hc' => legalBitsArith_isLegal target hv hP _ x y hx hy hc')
    (fun f hP _ x y _ hx hy hc' =>
      legalFloatBits2_isLegal target hv (fun w => op (.bits w)) hbits
        (fun w => hnp (.bits w)) f (supportsTy_float hP) x y hx hy hc')
    t hsupp la lb (some rhsOrig) ha hb hk

private theorem legalOp_ternlog_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (hv : target.valid = true) {Γ : List (Ty × VarKind)}
    {LG : Ctx K (LVar target K)} (hc : CLegal target Γ LG) (t : Ty) (imm : BitVec 8)
    (nv₁ : Nat) : LegalOpGoal target Δ rs Γ LG nv₁ (.ternlog t imm) := by
  intro args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, b, c, ⟨⟩⟩
  have ha := legalArg_isNormal hc hsupp (ArgRel_triple hargs).1
  have hb := legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.1
  have hc' := legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.2
  dsimp only [legalOp]
  exact legalTernaryTree_isLegal target (fun u => target.supportsTy u = true)
    (fun _ _ h => supportsTy_pair h) (fun u => .ternlog u imm) _ (fun _ => rfl)
    (fun _ _ _ hp hvs => isLegalOp_of_and2 hp hvs rfl) _ _ _
    (fun _ _ x y z _ hx hy hz hcont => emitTernlogBool_isLegal target x y z imm hx hy hz hcont)
    (fun n hP Γ' x y z _ hx hy hz hcont => by
      have hw := widenWidth_mem_of_supports hP
      have hlegW := isLegalTy_bits hw
      refine ite_isLegal (fun _ => hcont Γ' (.imm _) (CtxExtends.refl Γ') hlegW) (fun _ => ?_)
      refine ite_isLegal (fun hst => ?_) (fun _ => ?_)
      · refine isLegal_let_op3_normal target (.ternlog (.bits (target.widenWidth n)) imm) x y z
          _ rfl (isLegalOp_of_and2 hst (decide_eq_true hw) rfl) hx hy hz hlegW ?_
        exact emitMaskToN_isLegal target hw (.var Γ'.length) (ArgNormal.head target Γ' hlegW)
          fun Γ'' r hExt'' hr => hcont Γ'' r ((CtxExtends.cons _ _).trans hExt'') hr
      · refine emitTernlogBits_isLegal target hw x y z imm hx hy hz fun Γ1 r hExt1 hr => ?_
        exact emitMaskToN_isLegal target hw r hr fun Γ2 r' hExt2 hr' =>
          hcont Γ2 r' (hExt1.trans hExt2) hr')
    (fun f hP Γ' x y z cont hx hy hz hcont => by
      have hf := supportsTy_float hP
      have hfw := (valid_float_spec hv hf).1
      have hlegF := isLegalTy_float hf; have hlegFw := isLegalTy_bits hfw
      refine ite_isLegal (fun hboth => ?_) (fun _ => ?_)
      · have hboth' := (Bool.and_eq_true _ _).mp hboth
        exact isLegal_let_op3_normal target (.ternlog (.float f) imm) x y z _ rfl
          (isLegalOp_of_and3 hboth'.2 hboth'.1 (decide_eq_true hf) rfl) hx hy hz hlegF
          (hcont _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' hlegF))
      · refine isLegal_let_op1_normal target (.bitcast (.float f) (.bits f.width) rfl) x _ rfl
          (isLegalOp_of_and3 hlegF hlegFw rfl rfl) hx hlegFw ?_
        let Γ1 := (.bits f.width, VarKind.normal) :: Γ'
        have h1 : CtxExtends Γ' Γ1 := CtxExtends.cons _ _
        refine isLegal_let_op1_normal target (.bitcast (.float f) (.bits f.width) rfl) y _ rfl
          (isLegalOp_of_and3 hlegF hlegFw rfl rfl) (hy.mono h1) hlegFw ?_
        let Γ2 := (.bits f.width, VarKind.normal) :: Γ1
        have h2 : CtxExtends Γ1 Γ2 := CtxExtends.cons _ _
        refine isLegal_let_op1_normal target (.bitcast (.float f) (.bits f.width) rfl) z _ rfl
          (isLegalOp_of_and3 hlegF hlegFw rfl rfl) (hz.mono (h1.trans h2)) hlegFw ?_
        let Γ3 := (.bits f.width, VarKind.normal) :: Γ2
        have h13 : CtxExtends Γ' Γ3 := h1.trans (h2.trans (CtxExtends.cons _ _))
        have hx3 : ArgNormal target Γ3 (.bits f.width) (.var Γ'.length) :=
          (ArgNormal.head target Γ' hlegFw).mono (h2.trans (CtxExtends.cons _ Γ2))
        have hy3 : ArgNormal target Γ3 (.bits f.width) (.var Γ1.length) :=
          (ArgNormal.head target Γ1 hlegFw).mono (CtxExtends.cons _ Γ2)
        have hz3 := ArgNormal.head target Γ2 hlegFw
        have hstep :
          IsLegalCont target Γ3 Δ (fun Γ'' br => ArgNormal target Γ'' (.bits f.width) br)
          fun br => .let_ (op1 (.bitcast (.bits f.width) (.float f) rfl) br) fun r =>
              cont (.var r.1) := fun Γ4 br hExt4 hbr =>
          isLegal_let_op1_normal target (.bitcast (.bits f.width) (.float f) rfl) br _ rfl
            (isLegalOp_of_and3 hlegFw hlegF rfl rfl) hbr hlegF
            (hcont _ (.var Γ4.length) ((h13.trans hExt4).trans (CtxExtends.cons _ _))
              (ArgNormal.head target Γ4 hlegF))
        dsimp only
        by_cases hst : target.scalarTernlog = true
        · rw [ite_eq_left hst]
          exact isLegal_let_op3_normal target (.ternlog (.bits f.width) imm) (.var Γ'.length)
            (.var Γ1.length) (.var Γ2.length) _ rfl
            (isLegalOp_of_and2 hst (decide_eq_true hfw) rfl) hx3 hy3 hz3 hlegFw
            (hstep _ (.var Γ3.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ3 hlegFw))
        · rw [ite_eq_right hst]
          exact emitTernlogBits_isLegal target hfw (.var Γ'.length) (.var Γ1.length)
            (.var Γ2.length) imm hx3 hy3 hz3 hstep)
    t hsupp (legalArg target a) (legalArg target b) (legalArg target c) ha hb hc'
    (legalOp_isLegal_cont1 target nv₁ k hk)

private theorem legalOp_fsh_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (hv : target.valid = true) {Γ : List (Ty × VarKind)} {n : Nat}
    (hsupp : target.supportsTy (.bits n) = true)
    (oc0 : OpCode [.bits (target.widenWidth n), .bits (target.widenWidth n),
      .bits (target.widenWidth n)] [.bits (target.widenWidth n)])
    (hnp0 : oc0.isPackBridge = false)
    (hop0 : ∀ w u, w ∈ target.bitWidths → 0 < w →
      w = target.widenWidth n → target.isLegalOp oc0 u = true)
    (oc1 oc2 : OpCode [.bits (target.widenWidth n), .bits (target.widenWidth n)]
      [.bits (target.widenWidth n)])
    (hnp1 : oc1.isPackBridge = false) (hnp2 : oc2.isPackBridge = false)
    (hop1 : ∀ u, target.widenWidth n ∈ target.bitWidths → target.isLegalOp oc1 u = true)
    (hop2 : ∀ u, target.widenWidth n ∈ target.bitWidths → target.isLegalOp oc2 u = true)
    (a' b' c' x1 x2 : Arg K (.bits (target.widenWidth n)))
    (ha' : ArgNormal target Γ (.bits (target.widenWidth n)) a')
    (hb' : ArgNormal target Γ (.bits (target.widenWidth n)) b')
    (hc' : ArgNormal target Γ (.bits (target.widenWidth n)) c')
    (hx1 : ArgNormal target Γ (.bits (target.widenWidth n)) x1)
    (hx2 : ArgNormal target Γ (.bits (target.widenWidth n)) x2)
    (k : LVar target K (.bits n) → Expr K KL rs)
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k)
    (rTy : LVar target K (.bits n) = (Arg K (.bits (target.widenWidth n)) × Unit) := rfl) :
    (toTFlat (if n == 0 then k (rTy ▸ (.imm 0#(target.widenWidth n), ()))
        else if n == target.widenWidth n then
          .let_ (op3 oc0 a' b' c') fun r => k (rTy ▸ (.var r.1, ()))
        else
          emitCountMod n (target.widenWidth n) c' fun cm =>
          .let_ (op2 (.sub (.bits (target.widenWidth n))) (.imm (BitVec.ofNat _ n)) cm) fun sub =>
          .let_ (op2 oc1 x1 cm) fun hi =>
          .let_ (op2 oc2 x2 (.var sub.1)) fun lo =>
          .let_ (op2 (.or (.bits (target.widenWidth n))) (.var hi.1) (.var lo.1)) fun o =>
          emitMaskToN n (target.widenWidth n) (.var o.1) fun r => k (rTy ▸ (r, ())))
      Γ.length Δ.length).isLegal target Γ Δ = true := by
  cases rTy
  have hw := widenWidth_mem_of_supports hsupp
  have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
  have hlegW := isLegalTy_bits hw
  refine ite_isLegal (fun _ => hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegW, trivial⟩) (fun _ => ?_)
  refine ite_isLegal (fun _ => ?_) (fun _ => ?_)
  · exact isLegal_let_op3_normal target oc0 a' b' c' _ hnp0 (hop0 _ _ hw hwpos rfl) ha' hb' hc'
      hlegW (hk _ (.var Γ.length, ()) (CtxExtends.cons _ _)
        ⟨ArgNormal.head target Γ hlegW, trivial⟩)
  · refine emitCountMod_isLegal target hv hw c' hc' fun Γ1 cm hExt1 hcm => ?_
    refine isLegal_let_op2_normal target (.sub (.bits (target.widenWidth n))) (.imm _) cm _ rfl
      (isLegalOp_of_bool (decide_eq_true hw) rfl) hlegW hcm hlegW ?_
    let Γ2 := (.bits (target.widenWidth n), VarKind.normal) :: Γ1
    have h12 : CtxExtends Γ Γ2 := hExt1.trans (CtxExtends.cons _ _)
    refine isLegal_let_op2_normal target oc1 x1 cm _ hnp1 (hop1 _ hw)
      (hx1.mono h12) (hcm.mono (CtxExtends.cons _ _)) hlegW ?_
    let Γ3 := (.bits (target.widenWidth n), VarKind.normal) :: Γ2
    have h13 : CtxExtends Γ Γ3 := h12.trans (CtxExtends.cons _ _)
    refine isLegal_let_op2_normal target oc2 x2 (.var Γ1.length) _ hnp2 (hop2 _ hw)
      (hx2.mono h13) ((ArgNormal.head target Γ1 hlegW).mono (CtxExtends.cons _ _)) hlegW ?_
    let Γ4 := (.bits (target.widenWidth n), VarKind.normal) :: Γ3
    refine isLegal_let_op2_normal target (.or (.bits (target.widenWidth n))) (.var Γ2.length)
      (.var Γ3.length) _ rfl (isLegalOp_of_bool (decide_eq_true hw) rfl)
      ((ArgNormal.head target Γ2 hlegW).mono (CtxExtends.cons _ _))
      (ArgNormal.head target Γ3 hlegW) hlegW ?_
    let Γ5 := (.bits (target.widenWidth n), VarKind.normal) :: Γ4
    have h15 : CtxExtends Γ Γ5 := h13.trans ((CtxExtends.cons _ _).trans (CtxExtends.cons _ _))
    exact emitMaskToN_isLegal target hw (.var Γ4.length) (ArgNormal.head target Γ4 hlegW)
      fun Γ6 r hExt6 hr => hk Γ6 (r, ()) (h15.trans hExt6) ⟨hr, trivial⟩

private theorem legalOp_mulw_tail_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} {Γ Γ0 : List (Ty × VarKind)} (hPre : CtxExtends Γ Γ0) {n : Nat}
    (hw : target.widenWidth n ∈ target.bitWidths)
    (hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true)
    (code : OpCode [.bits (target.widenWidth n), .bits (target.widenWidth n)]
      [.bits (target.widenWidth n), .bits (target.widenWidth n)])
    (hnp : code.isPackBridge = false) (hcode : target.isLegalOp code false = true)
    (a' b' : Arg K (.bits (target.widenWidth n)))
    (ha : ArgNormal target Γ0 (.bits (target.widenWidth n)) a')
    (hb : ArgNormal target Γ0 (.bits (target.widenWidth n)) b')
    (k : LVar target K (.bits n) → LVar target K (.bits n) → Expr K KL rs)
    (hk : ∀ (Γ' : List (Ty × VarKind)) (r₁ r₂ : LVar target K (.bits n)),
      CtxExtends Γ Γ' → ArgsNormal target Γ' r₁ → ArgsNormal target Γ' r₂ →
      (toTFlat (k r₁ r₂) Γ'.length Δ.length).isLegal target Γ' Δ = true)
    (rTy : LVar target K (.bits n) = (Arg K (.bits (target.widenWidth n)) × Unit) := rfl) :
    (toTFlat (.let_ (op2 code a' b') fun lh =>
        emitMaskToN n (target.widenWidth n) (.var lh.1) fun lo' =>
        .let_ (op2 (.lshr (.bits (target.widenWidth n))) (.var lh.1) (.imm (BitVec.ofNat _ n)))
          fun loHi =>
        .let_ (op2 (.shl (.bits (target.widenWidth n))) (.var lh.2.1)
            (.imm (BitVec.ofNat _ (target.widenWidth n - n)))) fun hiSh =>
        .let_ (op2 (.or (.bits (target.widenWidth n))) (.var loHi.1) (.var hiSh.1)) fun hi' =>
        emitMaskToN n (target.widenWidth n) (.var hi'.1) fun hi'' =>
        k (rTy ▸ (lo', ())) (rTy ▸ (hi'', ())))
      Γ0.length Δ.length).isLegal target Γ0 Δ = true := by
  cases rTy
  refine isLegal_let_op2_2res target code a' b' _ hnp hcode ha hb hlegW hlegW ?_
  let Γ1 := pushNormal [.bits (target.widenWidth n), .bits (target.widenWidth n)] Γ0
  have h1 : CtxExtends Γ Γ1 := hPre.trans (CtxExtends.pushNormal _ _)
  have hvt := ArgsNormal_varsTup_levels target
    [.bits (target.widenWidth n), .bits (target.widenWidth n)] Γ0 (isLegalSig_bits2 hlegW)
  refine emitMaskToN_isLegal target hw (.var Γ0.length) hvt.1 fun Γ2 lo hExt2 hlo => ?_
  refine isLegal_let_op2_normal target (.lshr (.bits (target.widenWidth n))) (.var Γ0.length)
    (.imm _) _ rfl (isLegalOp_of_bool (decide_eq_true hw) rfl) (hvt.1.mono hExt2) hlegW hlegW ?_
  let Γ3 := (.bits (target.widenWidth n), VarKind.normal) :: Γ2
  refine isLegal_let_op2_normal target (.shl (.bits (target.widenWidth n)))
    (.var (Γ0.length + 1)) (.imm _) _ rfl
    (isLegalOp_of_bool (decide_eq_true hw) rfl) (hvt.2.1.mono (hExt2.trans (CtxExtends.cons _ _)))
    hlegW hlegW ?_
  let Γ4 := (.bits (target.widenWidth n), VarKind.normal) :: Γ3
  refine isLegal_let_op2_normal target (.or (.bits (target.widenWidth n))) (.var Γ2.length)
    (.var Γ3.length) _ rfl (isLegalOp_of_bool (decide_eq_true hw) rfl)
    ((ArgNormal.head target Γ2 hlegW).mono (CtxExtends.cons _ _))
    (ArgNormal.head target Γ3 hlegW) hlegW ?_
  let Γ5 := (.bits (target.widenWidth n), VarKind.normal) :: Γ4
  have h15 : CtxExtends Γ Γ5 :=
    h1.trans (hExt2.trans
      ((CtxExtends.cons _ _).trans ((CtxExtends.cons _ _).trans (CtxExtends.cons _ _))))
  refine emitMaskToN_isLegal target hw (.var Γ4.length) (ArgNormal.head target Γ4 hlegW)
    fun Γ6 hi hExt6 hhi => ?_
  have hlo' := hlo.mono
    ((CtxExtends.cons _ _).trans ((CtxExtends.cons _ _).trans ((CtxExtends.cons _ _).trans hExt6)))
  exact hk Γ6 (lo, ()) (hi, ()) (h15.trans hExt6) ⟨hlo', trivial⟩ ⟨hhi, trivial⟩

private theorem legalOp_mulw_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (hv : target.valid = true) {Γ : List (Ty × VarKind)} {n : Nat}
    (hsupp : target.supportsTy (.bits n) = true)
    (oc : OpCode [.bits (target.widenWidth n), .bits (target.widenWidth n)]
      [.bits (target.widenWidth n), .bits (target.widenWidth n)])
    (hnp : oc.isPackBridge = false)
    (hoc : target.widenWidth n ∈ target.bitWidths → 0 < target.widenWidth n →
      target.isLegalOp oc false = true)
    (a' b' : Arg K (.bits (target.widenWidth n)))
    (ha : ArgNormal target Γ (.bits (target.widenWidth n)) a')
    (hb : ArgNormal target Γ (.bits (target.widenWidth n)) b')
    (k : LVar target K (.bits n) → LVar target K (.bits n) → Expr K KL rs)
    (hk : ∀ (Γ' : List (Ty × VarKind)) (r₁ r₂ : LVar target K (.bits n)),
      CtxExtends Γ Γ' → ArgsNormal target Γ' r₁ → ArgsNormal target Γ' r₂ →
      (toTFlat (k r₁ r₂) Γ'.length Δ.length).isLegal target Γ' Δ = true)
    (wide : Expr K KL rs)
    (hwide : target.widenWidth n ∈ target.bitWidths →
      target.isLegalTy (.bits (target.widenWidth n)) = true →
      target.isLegalOp oc false = true →
      (toTFlat wide Γ.length Δ.length).isLegal target Γ Δ = true)
    (rTy : LVar target K (.bits n) = (Arg K (.bits (target.widenWidth n)) × Unit) := rfl) :
    (toTFlat (if n == 0 then
          k (rTy ▸ (.imm 0#(target.widenWidth n), ())) (rTy ▸ (.imm 0#(target.widenWidth n), ()))
        else if n == target.widenWidth n then
          .let_ (op2 oc a' b') fun lh => k (rTy ▸ (.var lh.1, ())) (rTy ▸ (.var lh.2.1, ()))
        else wide) Γ.length Δ.length).isLegal target Γ Δ = true := by
  cases rTy
  have hw := widenWidth_mem_of_supports hsupp
  have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
  have hlegW := isLegalTy_bits hw
  have hoc' := hoc hw hwpos
  refine ite_isLegal (fun _ => hk Γ (.imm _, ()) (.imm _, ()) (CtxExtends.refl Γ)
      ⟨hlegW, trivial⟩ ⟨hlegW, trivial⟩) (fun _ => ?_)
  refine ite_isLegal (fun _ => ?_) (fun _ => hwide hw hlegW hoc')
  refine isLegal_let_op2_2res target oc a' b' _ hnp hoc' ha hb hlegW hlegW ?_
  have hvt := ArgsNormal_varsTup_levels target
    [.bits (target.widenWidth n), .bits (target.widenWidth n)] Γ (isLegalSig_bits2 hlegW)
  exact hk _ (.var Γ.length, ()) (.var (Γ.length + 1), ()) (CtxExtends.pushNormal _ _)
    ⟨hvt.1, trivial⟩ ⟨hvt.2.1, trivial⟩

private theorem legalOp_bit1_same_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} {Γ Γ0 : List (Ty × VarKind)} (hPre : CtxExtends Γ Γ0) {n : Nat}
    (hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true)
    (oc : OpCode [.bits (target.widenWidth n)] [.bits (target.widenWidth n)])
    (hnp : oc.isPackBridge = false) (hoc : ∀ u, target.isLegalOp oc u = true)
    (x : Arg K (.bits (target.widenWidth n)))
    (hx : ArgNormal target Γ0 (.bits (target.widenWidth n)) x)
    (k : LVar target K (.bits n) → Expr K KL rs)
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k)
    (rTy : LVar target K (.bits n) = (Arg K (.bits (target.widenWidth n)) × Unit) := rfl) :
    (toTFlat (.let_ (op1 oc x) fun r => k (rTy ▸ (.var r.1, ())))
      Γ0.length Δ.length).isLegal target Γ0 Δ = true := by
  cases rTy
  exact isLegal_let_op1_normal target oc x _ hnp (hoc _) hx hlegW
    (hk _ (.var Γ0.length, ()) (hPre.trans (CtxExtends.cons _ _))
      ⟨ArgNormal.head target Γ0 hlegW, trivial⟩)

private theorem legalOp_bit1_post_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} {Γ Γ0 : List (Ty × VarKind)} (hPre : CtxExtends Γ Γ0) {n : Nat}
    (hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true)
    (oc1 : OpCode [.bits (target.widenWidth n)] [.bits (target.widenWidth n)])
    (hnp1 : oc1.isPackBridge = false) (hoc1 : ∀ u, target.isLegalOp oc1 u = true)
    (oc2 : OpCode [.bits (target.widenWidth n), .bits (target.widenWidth n)]
      [.bits (target.widenWidth n)])
    (hnp2 : oc2.isPackBridge = false) (hoc2 : ∀ u, target.isLegalOp oc2 u = true)
    (x : Arg K (.bits (target.widenWidth n)))
    (hx : ArgNormal target Γ0 (.bits (target.widenWidth n)) x)
    (imm : BitVec (target.widenWidth n))
    (k : LVar target K (.bits n) → Expr K KL rs)
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k)
    (rTy : LVar target K (.bits n) = (Arg K (.bits (target.widenWidth n)) × Unit) := rfl) :
    (toTFlat (.let_ (op1 oc1 x) fun r =>
        .let_ (op2 oc2 (.var r.1) (.imm imm)) fun r2 => k (rTy ▸ (.var r2.1, ())))
      Γ0.length Δ.length).isLegal target Γ0 Δ = true := by
  cases rTy
  refine isLegal_let_op1_normal target oc1 x _ hnp1 (hoc1 _) hx hlegW ?_
  let Γ1 := (.bits (target.widenWidth n), VarKind.normal) :: Γ0
  exact isLegal_let_op2_normal target oc2 (.var Γ0.length) (.imm _) _ hnp2 (hoc2 _)
    (ArgNormal.head target Γ0 hlegW) hlegW hlegW
    (hk _ (.var Γ1.length, ())
      (hPre.trans ((CtxExtends.cons _ _).trans (CtxExtends.cons _ _)))
      ⟨ArgNormal.head target Γ1 hlegW, trivial⟩)

private theorem legalOp_bit1_wrap_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (hv : target.valid = true) {Γ : List (Ty × VarKind)} {n : Nat}
    (hsupp : target.supportsTy (.bits n) = true)
    (oc : OpCode [.bits (target.widenWidth n)] [.bits (target.widenWidth n)])
    (hnp : oc.isPackBridge = false)
    (hoc : ∀ u, target.widenWidth n ∈ target.bitWidths → 0 < target.widenWidth n →
      target.isLegalOp oc u = true)
    (a' : Arg K (.bits (target.widenWidth n)))
    (ha : ArgNormal target Γ (.bits (target.widenWidth n)) a')
    (k : LVar target K (.bits n) → Expr K KL rs)
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k)
    (wide : Expr K KL rs)
    (hwide : target.widenWidth n ∈ target.bitWidths →
      target.isLegalTy (.bits (target.widenWidth n)) = true →
      (∀ u, target.isLegalOp oc u = true) →
      (toTFlat wide Γ.length Δ.length).isLegal target Γ Δ = true)
    (rTy : LVar target K (.bits n) = (Arg K (.bits (target.widenWidth n)) × Unit) := rfl) :
    (toTFlat (if n == 0 then k (rTy ▸ (.imm 0#(target.widenWidth n), ()))
        else if n == target.widenWidth n then
          .let_ (op1 oc a') fun r => k (rTy ▸ (.var r.1, ()))
        else wide) Γ.length Δ.length).isLegal target Γ Δ = true := by
  cases rTy
  have hw := widenWidth_mem_of_supports hsupp
  have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
  have hlegW := isLegalTy_bits hw
  have hoc' : ∀ u, target.isLegalOp oc u = true := fun u => hoc u hw hwpos
  refine ite_isLegal (fun _ => hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegW, trivial⟩) (fun _ => ?_)
  exact ite_isLegal
    (fun _ => legalOp_bit1_same_isLegal target (CtxExtends.refl Γ) hlegW oc hnp hoc' a' ha k hk)
    (fun _ => hwide hw hlegW hoc')

private theorem legalZextBits_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    {Γ : List (Ty × VarKind)} {m n : Nat}
    (hwm : target.widenWidth m ∈ target.bitWidths)
    (hwn : target.widenWidth n ∈ target.bitWidths)
    (a' : Arg K (.bits (target.widenWidth m)))
    (ha : ArgNormal target Γ (.bits (target.widenWidth m)) a')
    {k : Tup (LVar target K) [.bits n] → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) (fun r => k (r, ()))) :
    (toTFlat (legalZextBits target m n a' k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  have hlegWn := isLegalTy_bits hwn
  dsimp only [legalZextBits]
  refine ite_isLegal (fun _ => hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegWn, trivial⟩)
    (fun _ => ?_)
  refine dite_isLegal
    (fun heq => hk Γ (castArgBits heq a', ()) (CtxExtends.refl Γ) ⟨ArgNormal.cast heq ha, trivial⟩)
    (fun _ => ?_)
  exact ite_isLegal (fun hlt =>
    isLegal_let_op1_normal target (.zext (target.widenWidth m) (target.widenWidth n)) a' _ rfl
      (isLegalOp_of_and3 (decide_eq_true hwm) (decide_eq_true hwn) (decide_eq_true hlt) rfl)
      ha hlegWn
      (hk _ (.var Γ.length, ()) (CtxExtends.cons _ _) ⟨ArgNormal.head target Γ hlegWn, trivial⟩))
    (fun _ => TFlat.isLegal_hlt target Γ Δ)

private theorem legalTruncBits_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    {Γ : List (Ty × VarKind)} {m n : Nat}
    (hwm : target.widenWidth m ∈ target.bitWidths)
    (hwn : target.widenWidth n ∈ target.bitWidths)
    (a' : Arg K (.bits (target.widenWidth m)))
    (ha : ArgNormal target Γ (.bits (target.widenWidth m)) a')
    {k : Tup (LVar target K) [.bits n] → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) (fun r => k (r, ()))) :
    (toTFlat (legalTruncBits target m n a' k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  have hlegWn := isLegalTy_bits hwn
  dsimp only [legalTruncBits]
  refine ite_isLegal (fun _ => hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegWn, trivial⟩)
    (fun _ => ?_)
  have hstep2 :
    IsLegalCont target Γ Δ (fun Γ' r => ArgNormal target Γ' (.bits (target.widenWidth n)) r)
      fun r => emitMaskToN n (target.widenWidth n) r fun rm => k ((rm, ()), ()) :=
    fun Γ1 r hExt1 hr => emitMaskToN_isLegal target hwn r hr fun Γ2 rm hExt2 hrm =>
      hk Γ2 (rm, ()) (hExt1.trans hExt2) ⟨hrm, trivial⟩
  refine dite_isLegal
    (fun heq => hstep2 Γ (castArgBits heq.symm a') (CtxExtends.refl Γ) (ArgNormal.cast heq.symm ha))
    (fun _ => ?_)
  exact ite_isLegal (fun hlt =>
    isLegal_let_op1_normal target (.trunc (target.widenWidth m) (target.widenWidth n)) a' _ rfl
      (isLegalOp_of_and3 (decide_eq_true hwm) (decide_eq_true hwn) (decide_eq_true hlt) rfl)
      ha hlegWn
      (hstep2 _ (.var Γ.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ hlegWn)))
    (fun _ => TFlat.isLegal_hlt target Γ Δ)

private theorem legalOp_sext_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    {Γ : List (Ty × VarKind)} {LG : Ctx K (LVar target K)} (hc : CLegal target Γ LG) (m n : Nat)
    (nv₁ : Nat) : LegalOpGoal target Δ rs Γ LG nv₁ (.sext m n) := by
  intro args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, ⟨⟩⟩
  have hk1 := legalOp_isLegal_cont1 target nv₁ k hk
  have hs := (Bool.and_eq_true _ _).mp hsupp
  rcases hpa : legalArg target a with ⟨a', ⟨⟩⟩
  have ha' := legalArg_isNormal hc hs.1 (ArgRel_single hargs)
  dsimp only at ha'; rw [hpa] at ha'
  have ha := ha'.1; have hwm := widenWidth_mem_of_supports hs.1
  have hwn := widenWidth_mem_of_supports hs.2; have hlegWn := isLegalTy_bits hwn
  dsimp only [legalOp]; rw [hpa]
  refine ite_isLegal (fun _ => legalTruncBits_isLegal target hwm hwn a' ha hk1) (fun _ => ?_)
  refine ite_isLegal (fun _ => hk1 Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegWn, trivial⟩)
    (fun _ => ?_)
  refine emitSextToW_isLegal target hwm a' ha fun Γ1 sx hExt1 hsx => ?_
  have hstep2 :
    IsLegalCont target Γ1 Δ (fun Γ' r => ArgNormal target Γ' (.bits (target.widenWidth n)) r)
      fun r => emitMaskToN n (target.widenWidth n) r fun rm => k ((rm, ()), ()) :=
    fun Γ2 r hExt2 hr => emitMaskToN_isLegal target hwn r hr fun Γ3 rm hExt3 hrm =>
      hk1 Γ3 (rm, ()) ((hExt1.trans hExt2).trans hExt3) ⟨hrm, trivial⟩
  refine dite_isLegal
    (fun heq => hstep2 Γ1 (castArgBits heq sx) (CtxExtends.refl Γ1) (ArgNormal.cast heq hsx))
    (fun _ => ?_)
  exact ite_isLegal (fun hlt =>
    isLegal_let_op1_normal target (.sext (target.widenWidth m) (target.widenWidth n)) sx _ rfl
      (isLegalOp_of_and3 (decide_eq_true hwm) (decide_eq_true hwn) (decide_eq_true hlt) rfl)
      hsx hlegWn
      (hstep2 _ (.var Γ1.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ1 hlegWn)))
    (fun _ => TFlat.isLegal_hlt target Γ1 Δ)

private theorem legalOp_addc_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (hv : target.valid = true) {Γ : List (Ty × VarKind)} {LG : Ctx K (LVar target K)}
    (hc : CLegal target Γ LG) (n : Nat) (nv₁ : Nat) :
    LegalOpGoal target Δ rs Γ LG nv₁ (.addc n) := by
  intro args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, b, c, ⟨⟩⟩
  have ha := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).1).1
  have hb := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.1).1
  have hc' := (legalArg_isNormal hc rfl (ArgRel_triple hargs).2.2).1
  have hw := widenWidth_mem_of_supports hsupp
  have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
  have hlegW := isLegalTy_bits hw
  have hk2 := legalOp_isLegal_cont2 target nv₁ k hk
  dsimp only [legalOp]
  refine ite_isLegal (fun _ => hk2 Γ (.imm _, ()) ((legalArg target c).1, ()) (CtxExtends.refl Γ)
      ⟨hlegW, trivial⟩ ⟨hc', trivial⟩) (fun _ => ?_)
  refine ite_isLegal (fun _ => ?_) (fun _ => ?_)
  · refine isLegal_let_op3_2res target (.addc (target.widenWidth n)) (legalArg target a).1
      (legalArg target b).1 (legalArg target c).1 _ rfl
      (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl) ha hb hc' hlegW rfl ?_
    have hvt := ArgsNormal_varsTup_levels target [.bits (target.widenWidth n), .bool] Γ
      (isLegalSig_bitsBool hlegW)
    exact hk2 _ (.var Γ.length, ()) (.var (Γ.length + 1), ()) (CtxExtends.pushNormal _ _)
      ⟨hvt.1, trivial⟩ ⟨hvt.2.1, trivial⟩
  · refine isLegal_let_op1_normal target (.ofBool (target.widenWidth n)) (legalArg target c).1 _
      rfl (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl) hc' hlegW ?_
    let Γ1 := (.bits (target.widenWidth n), VarKind.normal) :: Γ
    have h1 : CtxExtends Γ Γ1 := CtxExtends.cons _ _
    refine isLegal_let_op2_normal target (.add (.bits (target.widenWidth n))) (legalArg target a).1
      (legalArg target b).1 _ rfl
      (isLegalOp_of_bool (decide_eq_true hw) rfl) (ha.mono h1) (hb.mono h1) hlegW ?_
    let Γ2 := (.bits (target.widenWidth n), VarKind.normal) :: Γ1
    have h2 : CtxExtends Γ1 Γ2 := CtxExtends.cons _ _
    refine isLegal_let_op2_normal target (.add (.bits (target.widenWidth n))) (.var Γ1.length)
      (.var Γ.length) _ rfl (isLegalOp_of_bool (decide_eq_true hw) rfl)
      (ArgNormal.head target Γ1 hlegW) ((ArgNormal.head target Γ hlegW).mono h2) hlegW ?_
    let Γ3 := (.bits (target.widenWidth n), VarKind.normal) :: Γ2
    have h13 : CtxExtends Γ Γ3 := h1.trans (h2.trans (CtxExtends.cons _ _))
    refine emitMaskToN_isLegal target hw (.var Γ2.length) (ArgNormal.head target Γ2 hlegW)
      fun Γ4 s hExt4 hs => ?_
    refine isLegal_let_op2_normal target (.ule (.bits (target.widenWidth n))) (.imm _)
      (.var Γ2.length) _ rfl (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
      hlegW ((ArgNormal.head target Γ2 hlegW).mono hExt4) rfl ?_
    exact hk2 _ (s, ()) (.var Γ4.length, ()) ((h13.trans hExt4).trans (CtxExtends.cons _ _))
      ⟨hs.mono (CtxExtends.cons _ _), trivial⟩ ⟨ArgNormal.head target Γ4 rfl, trivial⟩

private theorem legalOp_declassify_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} {Γ : List (Ty × VarKind)} {LG : Ctx K (LVar target K)}
    (hc : CLegal target Γ LG) (t : Ty) (nv₁ : Nat) :
    LegalOpGoal target Δ rs Γ LG nv₁ (.declassify t) := by
  intro args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, ⟨⟩⟩
  have ha := legalArg_isNormal hc hsupp (ArgRel_single hargs)
  dsimp only [legalOp, legalOpDeclassify]
  exact legalUnaryTree_isLegal target (fun u => target.supportsTy u = true)
    (fun _ _ h => supportsTy_pair h) .declassify (fun _ => true) (fun _ => rfl)
    (fun _ _ _ hp _ => isLegalOp_of_bool hp rfl) _ _ _
    (fun _ Γ' x _ hx hc' =>
      isLegal_let_op1_normal target (.declassify .bool) x _ rfl rfl hx rfl
        (hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' rfl)))
    (fun n hP Γ' x _ hx hc' => by
      have hw := widenWidth_mem_of_supports hP; have hlegW := isLegalTy_bits hw
      exact isLegal_let_op1_normal target (.declassify (.bits (target.widenWidth n))) x _ rfl
        (isLegalOp_of_bool (decide_eq_true hw) rfl) hx hlegW
        (hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' hlegW)))
    (fun f hP Γ' x _ hx hc' => by
      have hf := supportsTy_float hP; have hlegF := isLegalTy_float hf
      exact isLegal_let_op1_normal target (.declassify (.float f)) x _ rfl
        (isLegalOp_of_bool (decide_eq_true hf) rfl) hx hlegF
        (hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' hlegF)))
    t hsupp (legalArg target a) ha (@legalOp_isLegal_cont1 target Γ Δ rs nv₁ _ k hk)

private theorem legalOp_isLegal_core (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (hv : target.valid = true) {Γ : List (Ty × VarKind)} {LG : Ctx K (LVar target K)}
    (hc : CLegal target Γ LG) (nv₁ : Nat) {as ts : List Ty} (code : OpCode as ts) :
    ¬ isLegalOpPart2 code = true → LegalOpGoal target Δ rs Γ LG nv₁ code := by
  cases code with
  | copy t =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, ⟨⟩⟩
    exact legalOp_isLegal_cont1 target nv₁ k hk Γ (legalArg target a) (CtxExtends.refl Γ)
      (legalArg_isNormal hc hsupp (ArgRel_single hargs))
  | declassify t => exact fun _ => legalOp_declassify_isLegal target hc t nv₁
  | add t | sub t =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, b, ⟨⟩⟩
    exact legalOp_binArith_isLegal target hv t hsupp _ (fun _ => rfl)
      (fun _ _ _ hp hvs => isLegalOp_of_and2 hp hvs rfl)
      (fun _ _ hw => isLegalOp_of_bool (decide_eq_true hw) rfl) (.xor .bool) rfl (fun _ => rfl)
      (legalArg target a) (legalArg target b) (legalArg_isNormal hc hsupp (ArgRel_pair hargs).1)
      (legalArg_isNormal hc hsupp (ArgRel_pair hargs).2) _ (legalOp_isLegal_cont1 target nv₁ k hk)
  | mul t =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, b, ⟨⟩⟩
    exact legalOp_binArith_isLegal target hv t hsupp .mul (fun _ => rfl)
      (fun _ _ _ hp hvs => isLegalOp_of_and2 hp hvs rfl)
      (fun _ _ hw => isLegalOp_of_bool (decide_eq_true hw) rfl) (.and .bool) rfl (fun _ => rfl)
      (legalArg target a) (legalArg target b) (legalArg_isNormal hc hsupp (ArgRel_pair hargs).1)
      (legalArg_isNormal hc hsupp (ArgRel_pair hargs).2) _ (legalOp_isLegal_cont1 target nv₁ k hk)
  | neg t =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, ⟨⟩⟩
    exact legalUnaryTree_isLegal target (fun u => target.supportsTy u = true)
      (fun _ _ h => supportsTy_pair h) .neg _ (fun _ => rfl)
      (fun _ _ _ hp hvs => isLegalOp_of_and2 hp hvs rfl) _ _ _
      (fun _ Γ' x _ hx hc' => hc' Γ' x (CtxExtends.refl Γ') hx)
      (fun n hP Γ' x _ hx hc' => by
        have hw := widenWidth_mem_of_supports hP; have hlegW := isLegalTy_bits hw
        refine ite_isLegal (fun _ => hc' Γ' (.imm _) (CtxExtends.refl Γ') hlegW) (fun _ => ?_)
        refine isLegal_let_op1_normal target (.neg (.bits (target.widenWidth n))) x _ rfl
          (isLegalOp_of_bool (decide_eq_true hw) rfl) hx hlegW ?_
        exact emitMaskToN_isLegal target hw (.var Γ'.length) (ArgNormal.head target Γ' hlegW)
          fun Γ'' r hExt'' hr => hc' Γ'' r ((CtxExtends.cons _ _).trans hExt'') hr)
      (fun f hP _ x _ hx hc' =>
        legalFloatBits1_isLegal target hv _
          (fun _ _ hw => isLegalOp_of_bool (decide_eq_true hw) rfl)
          (fun _ => rfl) f (supportsTy_float hP) x hx hc')
      t hsupp (legalArg target a) (legalArg_isNormal hc hsupp (ArgRel_single hargs))
      (legalOp_isLegal_cont1 target nv₁ k hk)
  | and t | or t | xor t =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, b, ⟨⟩⟩
    exact legalOp_binBit_isLegal target hv t hsupp _ (fun _ => rfl)
      (fun _ _ _ hp hvs => isLegalOp_of_and2 hp hvs rfl)
      (fun _ _ hw => isLegalOp_of_bool (decide_eq_true hw) rfl)
      (fun _ _ hsb hf => isLegalOp_of_and2 hsb (decide_eq_true hf) rfl) (fun _ => rfl)
      (legalArg target a) (legalArg target b) (legalArg_isNormal hc hsupp (ArgRel_pair hargs).1)
      (legalArg_isNormal hc hsupp (ArgRel_pair hargs).2) _ (legalOp_isLegal_cont1 target nv₁ k hk)
  | not t =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, ⟨⟩⟩
    exact legalUnaryTree_isLegal target (fun u => target.supportsTy u = true)
      (fun _ _ h => supportsTy_pair h) .not _ (fun _ => rfl)
      (fun _ _ _ hp hvs => isLegalOp_of_and2 hp hvs rfl) _ _ _
      (fun _ Γ' x _ hx hc' =>
        isLegal_let_op1_normal target (.not .bool) x _ rfl rfl hx rfl
          (hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' rfl)))
      (fun n hP Γ' x _ hx hc' => by
        have hw := widenWidth_mem_of_supports hP; have hlegW := isLegalTy_bits hw
        refine ite_isLegal (fun _ => hc' Γ' (.imm _) (CtxExtends.refl Γ') hlegW) (fun _ => ?_)
        refine ite_isLegal (fun _ => ?_) (fun _ => ?_)
        · exact isLegal_let_op1_normal target (.not (.bits (target.widenWidth n))) x _ rfl
            (isLegalOp_of_bool (decide_eq_true hw) rfl) hx hlegW
            (hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' hlegW))
        · refine isLegal_let_op1_normal target (.not (.bits (target.widenWidth n))) x _ rfl
            (isLegalOp_of_bool (decide_eq_true hw) rfl) hx hlegW ?_
          exact emitMaskToN_isLegal target hw (.var Γ'.length) (ArgNormal.head target Γ' hlegW)
            fun Γ'' r hExt'' hr => hc' Γ'' r ((CtxExtends.cons _ _).trans hExt'') hr)
      (fun f hP Γ' x _ hx hc' => by
        have hf := supportsTy_float hP; have hfw := (valid_float_spec hv hf).1
        have hlegF := isLegalTy_float hf; have hlegFw := isLegalTy_bits hfw
        refine ite_isLegal (fun hsb => ?_) (fun _ => ?_)
        · exact isLegal_let_op1_normal target (.not (.float f)) x _ rfl
            (isLegalOp_of_and2 hsb (decide_eq_true hf) rfl) hx hlegF
            (hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' hlegF))
        · refine isLegal_let_op1_normal target (.bitcast (.float f) (.bits f.width) rfl) x _ rfl
            (isLegalOp_of_and3 hlegF hlegFw rfl rfl) hx hlegFw ?_
          let Γ1 := (.bits f.width, VarKind.normal) :: Γ'
          refine isLegal_let_op1_normal target (.not (.bits f.width)) (.var Γ'.length) _ rfl
            (isLegalOp_of_bool (decide_eq_true hfw) rfl) (ArgNormal.head target Γ' hlegFw) hlegFw ?_
          let Γ2 := (.bits f.width, VarKind.normal) :: Γ1
          exact isLegal_let_op1_normal target (.bitcast (.bits f.width) (.float f) rfl)
            (.var Γ1.length) _ rfl (isLegalOp_of_and3 hlegFw hlegF rfl rfl)
            (ArgNormal.head target Γ1 hlegFw) hlegF
            (hc' _ (.var Γ2.length)
              ((CtxExtends.cons _ _).trans ((CtxExtends.cons _ _).trans (CtxExtends.cons _ _)))
              (ArgNormal.head target Γ2 hlegF)))
      t hsupp (legalArg target a) (legalArg_isNormal hc hsupp (ArgRel_single hargs))
      (legalOp_isLegal_cont1 target nv₁ k hk)
  | ternlog t imm => exact fun _ => legalOp_ternlog_isLegal target hv hc t imm nv₁
  | shl t | lshr t | ashr t | rotl t | rotr t =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, b, ⟨⟩⟩
    exact legalOp_binShift_isLegal target hv t hsupp _ (fun _ => rfl)
      (fun _ _ _ hp hvs => isLegalOp_of_and2 hp hvs rfl)
      (fun _ _ hw => isLegalOp_of_bool (decide_eq_true hw) rfl) _
      (legalArg target a) (legalArg target b) b (legalArg_isNormal hc hsupp (ArgRel_pair hargs).1)
      (legalArg_isNormal hc hsupp (ArgRel_pair hargs).2) _ (legalOp_isLegal_cont1 target nv₁ k hk)
  | fshl n =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, b, c, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).1).1
    have hb := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.1).1
    have hc' := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.2).1
    exact legalOp_fsh_isLegal target hv hsupp (.fshl _) rfl
      (fun _ _ hw hp h => h ▸ isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hp) rfl)
      (.shl _) (.lshr _) rfl rfl (fun _ hw => isLegalOp_of_bool (decide_eq_true hw) rfl)
      (fun _ hw => isLegalOp_of_bool (decide_eq_true hw) rfl)
      (legalArg target a).1 (legalArg target b).1 (legalArg target c).1
      (legalArg target a).1 (legalArg target b).1 ha hb hc' ha hb _
      (legalOp_isLegal_cont1 target nv₁ k hk)
  | fshr n =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, b, c, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).1).1
    have hb := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.1).1
    have hc' := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.2).1
    exact legalOp_fsh_isLegal target hv hsupp (.fshr _) rfl
      (fun _ _ hw hp h => h ▸ isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hp) rfl)
      (.lshr _) (.shl _) rfl rfl (fun _ hw => isLegalOp_of_bool (decide_eq_true hw) rfl)
      (fun _ hw => isLegalOp_of_bool (decide_eq_true hw) rfl)
      (legalArg target a).1 (legalArg target b).1 (legalArg target c).1
      (legalArg target b).1 (legalArg target a).1 ha hb hc' hb ha _
      (legalOp_isLegal_cont1 target nv₁ k hk)
  | bswap t =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, ⟨⟩⟩
    exact legalBswapTree_isLegal target hv t hsupp (legalArg target a)
      (legalArg_isNormal hc hsupp (ArgRel_single hargs)) (legalOp_isLegal_cont1 target nv₁ k hk)
  | clz n =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_single hargs)).1
    exact legalOp_bit1_wrap_isLegal target hv hsupp (.clz _) rfl
      (fun _ hw hp => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hp) rfl)
      (legalArg target a).1 ha _ (legalOp_isLegal_cont1 target nv₁ k hk) _
      (fun hw hlegW hoc => legalOp_bit1_post_isLegal target (CtxExtends.refl Γ) hlegW
        (.clz _) rfl hoc (.sub _) rfl (fun _ => isLegalOp_of_bool (decide_eq_true hw) rfl)
        (legalArg target a).1 ha _ _ (legalOp_isLegal_cont1 target nv₁ k hk))
  | rbit n =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_single hargs)).1
    exact legalOp_bit1_wrap_isLegal target hv hsupp (.rbit _) rfl
      (fun _ hw hp => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hp) rfl)
      (legalArg target a).1 ha _ (legalOp_isLegal_cont1 target nv₁ k hk) _
      (fun hw hlegW hoc => legalOp_bit1_post_isLegal target (CtxExtends.refl Γ) hlegW
        (.rbit _) rfl hoc (.lshr _) rfl (fun _ => isLegalOp_of_bool (decide_eq_true hw) rfl)
        (legalArg target a).1 ha _ _ (legalOp_isLegal_cont1 target nv₁ k hk))
  | cls n =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_single hargs)).1
    exact legalOp_bit1_wrap_isLegal target hv hsupp (.cls _) rfl
      (fun _ hw hp => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hp) rfl)
      (legalArg target a).1 ha _ (legalOp_isLegal_cont1 target nv₁ k hk) _
      (fun hw hlegW hoc => emitSextToW_isLegal target hw (legalArg target a).1 ha
        fun _ sa hExt1 hsa => legalOp_bit1_post_isLegal target hExt1 hlegW (.cls _) rfl hoc
          (.sub _) rfl (fun _ => isLegalOp_of_bool (decide_eq_true hw) rfl)
          sa hsa _ _ (legalOp_isLegal_cont1 target nv₁ k hk))
  | ctz n =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_single hargs)).1
    exact legalOp_bit1_wrap_isLegal target hv hsupp (.ctz _) rfl
      (fun _ hw hp => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hp) rfl)
      (legalArg target a).1 ha _ (legalOp_isLegal_cont1 target nv₁ k hk) _
      (fun hw hlegW hoc => isLegal_let_op2_normal target (.or _) (legalArg target a).1 (.imm _) _
        rfl (isLegalOp_of_bool (decide_eq_true hw) rfl) ha hlegW hlegW
        (legalOp_bit1_same_isLegal target (CtxExtends.cons _ _) hlegW (.ctz _) rfl hoc
          (.var Γ.length) (ArgNormal.head target Γ hlegW) _
          (legalOp_isLegal_cont1 target nv₁ k hk)))
  | popcnt n =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_single hargs)).1
    have hw := widenWidth_mem_of_supports hsupp; have hwpos := (valid_bitWidth_spec hv hw).1
    have hlegW := isLegalTy_bits hw; dsimp only [legalOp]
    exact ite_isLegal
      (fun _ => legalOp_isLegal_cont1 target nv₁ k hk Γ (.imm _, ()) (CtxExtends.refl Γ)
        ⟨hlegW, trivial⟩)
      (fun _ => legalOp_bit1_same_isLegal target (CtxExtends.refl Γ) hlegW (.popcnt _) rfl
        (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
        (legalArg target a).1 ha _ (legalOp_isLegal_cont1 target nv₁ k hk))
  | cmp o t m h =>
    intro _ args₁ args₂ hargs hsupp k hk; subst h; rcases args₂ with ⟨a, b, ⟨⟩⟩
    exact legalCmpTree_isLegal target hv o t hsupp (legalArg target a) (legalArg target b)
      (legalArg_isNormal hc hsupp (ArgRel_pair hargs).1)
      (legalArg_isNormal hc hsupp (ArgRel_pair hargs).2) (legalOp_isLegal_cont1 target nv₁ k hk)
  | select t =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨c, a, b, ⟨⟩⟩
    exact legalSelectTree_isLegal target (legalArg target c).1
      (legalArg_isNormal hc rfl (ArgRel_triple hargs).1).1 t hsupp (legalArg target a)
      (legalArg target b) (legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.1)
      (legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.2) (legalOp_isLegal_cont1 target nv₁ k hk)
  | blend t m h =>
    intro _ args₁ args₂ hargs hsupp k hk; subst h; rcases args₂ with ⟨c, a, b, ⟨⟩⟩
    exact legalBlendTree_isLegal target t hsupp (legalArg target c) (legalArg target a)
      (legalArg target b) (legalArg_isNormal hc (supportsTy_mask target t) (ArgRel_triple hargs).1)
      (legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.1)
      (legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.2) (legalOp_isLegal_cont1 target nv₁ k hk)
  | zext m n =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, ⟨⟩⟩
    have hs := (Bool.and_eq_true _ _).mp hsupp
    rcases hpa : legalArg target a with ⟨a', ⟨⟩⟩
    have ha' := legalArg_isNormal hc hs.1 (ArgRel_single hargs); dsimp only at ha'; rw [hpa] at ha'
    have hwm := widenWidth_mem_of_supports hs.1; have hwn := widenWidth_mem_of_supports hs.2
    dsimp only [legalOp]; rw [hpa]
    exact ite_isLegal
      (fun _ => legalTruncBits_isLegal target hwm hwn a' ha'.1
        (legalOp_isLegal_cont1 target nv₁ k hk))
      (fun _ => legalZextBits_isLegal target hwm hwn a' ha'.1
        (legalOp_isLegal_cont1 target nv₁ k hk))
  | sext m n => exact fun _ => legalOp_sext_isLegal target hc m n nv₁
  | trunc m n =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, ⟨⟩⟩
    have hs := (Bool.and_eq_true _ _).mp hsupp
    rcases hpa : legalArg target a with ⟨a', ⟨⟩⟩
    have ha' := legalArg_isNormal hc hs.1 (ArgRel_single hargs); dsimp only at ha'; rw [hpa] at ha'
    have hwm := widenWidth_mem_of_supports hs.1; have hwn := widenWidth_mem_of_supports hs.2
    dsimp only [legalOp]; rw [hpa]
    exact ite_isLegal
      (fun _ => legalZextBits_isLegal target hwm hwn a' ha'.1
        (legalOp_isLegal_cont1 target nv₁ k hk))
      (fun _ => legalTruncBits_isLegal target hwm hwn a' ha'.1
        (legalOp_isLegal_cont1 target nv₁ k hk))
  | ofBool n =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨c, ⟨⟩⟩
    have hc' := (legalArg_isNormal hc rfl (ArgRel_single hargs)).1
    have hw := widenWidth_mem_of_supports hsupp; have hwpos := (valid_bitWidth_spec hv hw).1
    have hlegW := isLegalTy_bits hw; dsimp only [legalOp]
    exact ite_isLegal
      (fun _ => legalOp_isLegal_cont1 target nv₁ k hk Γ (.imm _, ()) (CtxExtends.refl Γ)
        ⟨hlegW, trivial⟩)
      (fun _ => isLegal_let_op1_normal target (.ofBool _) (legalArg target c).1 _ rfl
        (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl) hc' hlegW
        (legalOp_isLegal_cont1 target nv₁ k hk _ (.var Γ.length, ()) (CtxExtends.cons _ _)
          ⟨ArgNormal.head target Γ hlegW, trivial⟩))
  | addc n => exact fun _ => legalOp_addc_isLegal target hv hc n nv₁
  | subb n =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, b, c, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).1).1
    have hb := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.1).1
    have hc' := (legalArg_isNormal hc rfl (ArgRel_triple hargs).2.2).1
    have hw := widenWidth_mem_of_supports hsupp; have hwpos := (valid_bitWidth_spec hv hw).1
    have hlegW := isLegalTy_bits hw
    have hvt := ArgsNormal_varsTup_levels target [.bits (target.widenWidth n), .bool] Γ
      (isLegalSig_bitsBool hlegW)
    dsimp only [legalOp]
    refine ite_isLegal (fun _ => legalOp_isLegal_cont2 target nv₁ k hk Γ (.imm _, ())
      ((legalArg target c).1, ()) (CtxExtends.refl Γ) ⟨hlegW, trivial⟩ ⟨hc', trivial⟩) (fun _ => ?_)
    refine ite_isLegal (fun _ => ?_) (fun _ => ?_)
    · exact isLegal_let_op3_2res target (.subb _) (legalArg target a).1 (legalArg target b).1
        (legalArg target c).1 _ rfl
        (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
        ha hb hc' hlegW rfl (legalOp_isLegal_cont2 target nv₁ k hk _ (.var Γ.length, ())
          (.var (Γ.length + 1), ()) (CtxExtends.pushNormal _ _) ⟨hvt.1, trivial⟩ ⟨hvt.2.1, trivial⟩)
    · refine isLegal_let_op3_2res target (.subb _) (legalArg target a).1 (legalArg target b).1
        (legalArg target c).1 _ rfl
        (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
        ha hb hc' hlegW rfl ?_
      exact emitMaskToN_isLegal target hw (.var Γ.length) hvt.1 fun Γ2 d hExt2 hd =>
        legalOp_isLegal_cont2 target nv₁ k hk Γ2 (d, ()) (.var (Γ.length + 1), ())
          ((CtxExtends.pushNormal _ _).trans hExt2) ⟨hd, trivial⟩ ⟨hvt.2.1.mono hExt2, trivial⟩
  | umulw n =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, b, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_pair hargs).1).1
    have hb := (legalArg_isNormal hc hsupp (ArgRel_pair hargs).2).1
    exact legalOp_mulw_isLegal target hv hsupp (.umulw _) rfl
      (fun hw hp => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hp) rfl)
      (legalArg target a).1 (legalArg target b).1 ha hb _ (legalOp_isLegal_cont2 target nv₁ k hk) _
      (fun hw hlegW hoc => legalOp_mulw_tail_isLegal target (CtxExtends.refl Γ) hw hlegW
        (.umulw _) rfl hoc (legalArg target a).1 (legalArg target b).1 ha hb _
        (legalOp_isLegal_cont2 target nv₁ k hk))
  | smulw n =>
    intro _ args₁ args₂ hargs hsupp k hk; rcases args₂ with ⟨a, b, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_pair hargs).1).1
    have hb := (legalArg_isNormal hc hsupp (ArgRel_pair hargs).2).1
    exact legalOp_mulw_isLegal target hv hsupp (.smulw _) rfl
      (fun hw hp => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hp) rfl)
      (legalArg target a).1 (legalArg target b).1 ha hb _ (legalOp_isLegal_cont2 target nv₁ k hk) _
      (fun hw hlegW hoc => emitSextToW_isLegal target hw (legalArg target a).1 ha
        fun _ sa hExta hsa => emitSextToW_isLegal target hw (legalArg target b).1 (hb.mono hExta)
          fun _ sb hExtb hsb => legalOp_mulw_tail_isLegal target (hExta.trans hExtb) hw hlegW
            (.smulw _) rfl hoc sa sb (hsa.mono hExtb) hsb _ (legalOp_isLegal_cont2 target nv₁ k hk))
  | _ => exact fun hpart => absurd rfl hpart

public theorem legalOp_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (hv : target.valid = true) {Γ : List (Ty × VarKind)} {LG : Ctx K (LVar target K)}
    (hc : CLegal target Γ LG) {ts : List Ty} {op₁ : Op K ts} {op₂ : Op (LVar target K) ts}
    (hop : OpRel LG op₁ op₂) (hsupp : target.supportsOpCode op₁.code = true) (nv₁ : Nat := 0)
    {k : Tup (LVar target K) ts → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ
      (fun Γ' res =>
      ∀ t v₂, (∃ v₁, ⟨t, v₁, v₂⟩ ∈ Tup.zip (Tup.levels ts nv₁) res) → ArgsNormal target Γ' v₂) k) :
    (toTFlat (legalOp target op₂ k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  if hpart : isLegalOpPart2 op₁.code = true then
    exact legalOp_isLegal_part2 target hv hc hop hsupp hpart nv₁ hk
  else
    rcases hop with @⟨_, _, code, args₁, args₂, hargs⟩
    exact legalOp_isLegal_core target hv hc nv₁ code hpart hargs hsupp hk

end LegalIsLegal

end LeanQbe.T
