module

public import LeanQbe.T.LegalCheck3a

/-!
# Target legality proofs for `LeanQbe.T.Legal` (Part 3a-ii: `legalOp_isLegal`)
-/

set_option autoImplicit false

namespace LeanQbe.T

section LegalIsLegal

private theorem isLegalTy_bits {target : LegalTarget} {w : Nat} (hw : w ∈ target.bitWidths) :
    target.isLegalTy (.bits w) = true :=
  decide_eq_true hw

private theorem isLegalTy_float {target : LegalTarget} {f : Fmt} (hf : f ∈ target.floatFmts) :
    target.isLegalTy (.float f) = true :=
  decide_eq_true hf

private theorem isLegalOp_of_bool {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u a : Bool} (ha : a = true) (h : target.isLegalOp op u = a) :
    target.isLegalOp op u = true :=
  h.trans ha

private theorem isLegalOp_of_and2 {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u a b : Bool} (ha : a = true) (hb : b = true)
    (h : target.isLegalOp op u = (a && b)) :
    target.isLegalOp op u = true := by
  rw [h, ha, hb]; rfl

private theorem isLegalOp_of_and3 {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u a b c : Bool} (ha : a = true) (hb : b = true) (hc : c = true)
    (h : target.isLegalOp op u = (a && b && c)) :
    target.isLegalOp op u = true := by
  rw [h, ha, hb, hc]; rfl

private theorem legalOp_fsh_widened_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (hv : target.valid = true) {Γ : List (Ty × VarKind)} {n : Nat}
    (hw : target.widenWidth n ∈ target.bitWidths)
    (hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true)
    (oc1 oc2 : OpCode [.bits (target.widenWidth n), .bits (target.widenWidth n)]
      [.bits (target.widenWidth n)])
    (hnp1 : oc1.isPackBridge = false) (hnp2 : oc2.isPackBridge = false)
    (hop1 : ∀ u, target.isLegalOp oc1 u = true) (hop2 : ∀ u, target.isLegalOp oc2 u = true)
    (c' x1 x2 : Arg K (.bits (target.widenWidth n)))
    (hc' : ArgNormal target Γ (.bits (target.widenWidth n)) c')
    (hx1 : ArgNormal target Γ (.bits (target.widenWidth n)) x1)
    (hx2 : ArgNormal target Γ (.bits (target.widenWidth n)) x2)
    (k : LVar target K (.bits n) → Expr K KL rs)
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k)
    (rTy : LVar target K (.bits n) = (Arg K (.bits (target.widenWidth n)) × Unit) := rfl) :
    (toTFlat (emitCountMod n (target.widenWidth n) c' fun cm =>
        .let_ (op2 (.sub (.bits (target.widenWidth n))) (.imm (BitVec.ofNat _ n)) cm)
          fun (sub, _) =>
        .let_ (op2 oc1 x1 cm) fun (hi, _) =>
        .let_ (op2 oc2 x2 (.var sub)) fun (lo, _) =>
        .let_ (op2 (.or (.bits (target.widenWidth n))) (.var hi) (.var lo)) fun (o, _) =>
        emitMaskToN n (target.widenWidth n) (.var o) fun r => k (rTy ▸ (r, ())))
      Γ.length Δ.length).isLegal target Γ Δ = true := by
  cases rTy
  refine emitCountMod_isLegal target hv hw c' hc' fun Γ1 cm hExt1 hcm => ?_
  refine isLegal_let_op2_normal target (.sub (.bits (target.widenWidth n))) (.imm _) cm _ rfl
    (isLegalOp_of_bool (decide_eq_true hw) rfl) hlegW hcm hlegW ?_
  let Γ2 := (.bits (target.widenWidth n), VarKind.normal) :: Γ1
  have h12 : CtxExtends Γ Γ2 := hExt1.trans (CtxExtends.cons _ _)
  refine isLegal_let_op2_normal target oc1 x1 cm _ hnp1 (hop1 _)
    (hx1.mono h12) (hcm.mono (CtxExtends.cons _ _)) hlegW ?_
  let Γ3 := (.bits (target.widenWidth n), VarKind.normal) :: Γ2
  have h13 : CtxExtends Γ Γ3 := h12.trans (CtxExtends.cons _ _)
  refine isLegal_let_op2_normal target oc2 x2 (.var Γ1.length) _ hnp2 (hop2 _)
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
    (toTFlat (.let_ (op2 code a' b') fun (lo, hi, _) =>
        emitMaskToN n (target.widenWidth n) (.var lo) fun lo' =>
        .let_ (op2 (.lshr (.bits (target.widenWidth n))) (.var lo) (.imm (BitVec.ofNat _ n)))
          fun (loHi, _) =>
        .let_ (op2 (.shl (.bits (target.widenWidth n))) (.var hi)
            (.imm (BitVec.ofNat _ (target.widenWidth n - n)))) fun (hiSh, _) =>
        .let_ (op2 (.or (.bits (target.widenWidth n))) (.var loHi) (.var hiSh)) fun (hi', _) =>
        emitMaskToN n (target.widenWidth n) (.var hi') fun hi'' =>
        k (rTy ▸ (lo', ())) (rTy ▸ (hi'', ())))
      Γ0.length Δ.length).isLegal target Γ0 Δ = true := by
  cases rTy
  refine isLegal_let_op2_2res target code a' b' _ hnp hcode ha hb hlegW hlegW ?_
  let Γ1 := pushNormal [.bits (target.widenWidth n), .bits (target.widenWidth n)] Γ0
  have h1 : CtxExtends Γ Γ1 := hPre.trans (CtxExtends.pushNormal _ _)
  have hvt := ArgsNormal_varsTup_levels target
    [.bits (target.widenWidth n), .bits (target.widenWidth n)] Γ0
    (by simp [LegalTarget.isLegalSig, hlegW])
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
    (toTFlat (.let_ (op1 oc x) fun (r, _) => k (rTy ▸ (.var r, ())))
      Γ0.length Δ.length).isLegal target Γ0 Δ = true := by
  cases rTy
  refine isLegal_let_op1_normal target oc x _ hnp (hoc _) hx hlegW ?_
  exact hk _ (.var Γ0.length, ()) (hPre.trans (CtxExtends.cons _ _))
    ⟨ArgNormal.head target Γ0 hlegW, trivial⟩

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
    (toTFlat (.let_ (op1 oc1 x) fun (r, _) =>
        .let_ (op2 oc2 (.var r) (.imm imm)) fun (r2, _) => k (rTy ▸ (.var r2, ())))
      Γ0.length Δ.length).isLegal target Γ0 Δ = true := by
  cases rTy
  refine isLegal_let_op1_normal target oc1 x _ hnp1 (hoc1 _) hx hlegW ?_
  let Γ1 := (.bits (target.widenWidth n), VarKind.normal) :: Γ0
  refine isLegal_let_op2_normal target oc2 (.var Γ0.length) (.imm _) _ hnp2 (hoc2 _)
    (ArgNormal.head target Γ0 hlegW) hlegW hlegW ?_
  exact hk _ (.var Γ1.length, ())
    (hPre.trans ((CtxExtends.cons _ _).trans (CtxExtends.cons _ _)))
    ⟨ArgNormal.head target Γ1 hlegW, trivial⟩

private theorem legalZextBits_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    {Γ : List (Ty × VarKind)} {m n : Nat}
    (hwm : target.widenWidth m ∈ target.bitWidths)
    (hwn : target.widenWidth n ∈ target.bitWidths)
    (a' : Arg K (.bits (target.widenWidth m)))
    (ha : ArgNormal target Γ (.bits (target.widenWidth m)) a')
    {k : Tup (LVar target K) [.bits n] → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) (fun r => k (r, ()))) :
    (toTFlat (legalZextBits target m n a' k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  have hlegWn : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hwn
  dsimp only [legalZextBits]
  by_cases hm0 : (m == 0) = true
  · simp only [hm0, ↓reduceIte]; exact hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegWn, trivial⟩
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : target.widenWidth m = target.widenWidth n
    · simp only [heq, ↓reduceDIte]
      exact hk Γ (castArgBits heq a', ()) (CtxExtends.refl Γ) ⟨ArgNormal.cast heq ha, trivial⟩
    · simp only [heq, ↓reduceDIte]
      by_cases hlt : target.widenWidth m < target.widenWidth n
      · simp only [hlt, ↓reduceIte]
        refine isLegal_let_op1_normal target (.zext (target.widenWidth m) (target.widenWidth n))
          a' _ rfl
          (isLegalOp_of_and3 (decide_eq_true hwm) (decide_eq_true hwn) (decide_eq_true hlt) rfl)
          ha hlegWn ?_
        exact hk _ (.var Γ.length, ()) (CtxExtends.cons _ _)
          ⟨ArgNormal.head target Γ hlegWn, trivial⟩
      · simp only [hlt, ↓reduceIte]; exact TFlat.isLegal_hlt target Γ Δ

private theorem legalTruncBits_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    {Γ : List (Ty × VarKind)} {m n : Nat}
    (hwm : target.widenWidth m ∈ target.bitWidths)
    (hwn : target.widenWidth n ∈ target.bitWidths)
    (a' : Arg K (.bits (target.widenWidth m)))
    (ha : ArgNormal target Γ (.bits (target.widenWidth m)) a')
    {k : Tup (LVar target K) [.bits n] → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) (fun r => k (r, ()))) :
    (toTFlat (legalTruncBits target m n a' k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  have hlegWn : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hwn
  dsimp only [legalTruncBits]
  by_cases hn0 : (n == 0) = true
  · simp only [hn0, ↓reduceIte]; exact hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegWn, trivial⟩
  · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    have hstep2 :
      IsLegalCont target Γ Δ (fun Γ' r => ArgNormal target Γ' (.bits (target.widenWidth n)) r)
        fun r => emitMaskToN n (target.widenWidth n) r fun rm => k ((rm, ()), ()) := by
      intro Γ1 r hExt1 hr
      exact emitMaskToN_isLegal target hwn r hr fun Γ2 rm hExt2 hrm =>
        hk Γ2 (rm, ()) (hExt1.trans hExt2) ⟨hrm, trivial⟩
    by_cases heq : target.widenWidth n = target.widenWidth m
    · simp only [heq, ↓reduceDIte]
      exact hstep2 Γ (castArgBits heq.symm a') (CtxExtends.refl Γ) (ArgNormal.cast heq.symm ha)
    · simp only [heq, ↓reduceDIte]
      by_cases hlt : target.widenWidth n < target.widenWidth m
      · simp only [hlt, ↓reduceIte]
        refine isLegal_let_op1_normal target
          (.trunc (target.widenWidth m) (target.widenWidth n)) a' _ rfl
          (isLegalOp_of_and3 (decide_eq_true hwm) (decide_eq_true hwn) (decide_eq_true hlt) rfl)
          ha hlegWn ?_
        exact hstep2 _ (.var Γ.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ hlegWn)
      · simp only [hlt, ↓reduceIte]; exact TFlat.isLegal_hlt target Γ Δ

private theorem legalOp_declassify_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} {Γ : List (Ty × VarKind)} {LG : Ctx K (LVar target K)}
    (hc : CLegal target Γ LG) (t : Ty)
    {args₁ : Tup (Arg K) [t]} {args₂ : Tup (Arg (LVar target K)) [t]}
    (hargs : TRel (ArgRel LG) args₁ args₂) (hsupp : target.supportsTy t = true) (nv₁ : Nat)
    (k : Tup (LVar target K) [t] → Expr K KL rs)
    (hk : IsLegalCont target Γ Δ
      (fun Γ' res =>
      ∀ t' v₂, (∃ v₁, ⟨t', v₁, v₂⟩ ∈ Tup.zip (Tup.levels [t] nv₁) res) →
        ArgsNormal target Γ' v₂) k) :
    (toTFlat (legalOp target (Op.mk (.declassify t) args₂) k) Γ.length Δ.length).isLegal
      target Γ Δ = true := by
  rcases args₂ with ⟨a, ⟨⟩⟩
  have ha := legalArg_isNormal hc hsupp (ArgRel_single hargs)
  dsimp only [legalOp, legalOpDeclassify]
  refine legalUnaryTree_isLegal target (fun u => target.supportsTy u = true)
    (fun a b h => by simpa [LegalTarget.supportsTy, Bool.and_eq_true] using h)
    .declassify (fun _ => true) (fun _ => rfl)
    (fun a b _ hp _ => isLegalOp_of_bool hp rfl)
    _ _ _
    (fun _ Γ' x cont hx hc' => by
      refine isLegal_let_op1_normal target (.declassify .bool) x _ rfl rfl hx rfl ?_
      exact hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' rfl))
    (fun n hP Γ' x cont hx hc' => by
      have hw := widenWidth_mem_of_supports hP
      have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
      refine isLegal_let_op1_normal target (.declassify (.bits (target.widenWidth n))) x _ rfl
        (isLegalOp_of_bool (decide_eq_true hw) rfl) hx hlegW ?_
      exact hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' hlegW))
    (fun f hP Γ' x cont hx hc' => by
      have hf : f ∈ target.floatFmts :=
        (by simpa [LegalTarget.supportsTy] using hP : f ∈ target.floatFmts ∧ f.width ≤ 64).1
      have hlegF : target.isLegalTy (.float f) = true := isLegalTy_float hf
      refine isLegal_let_op1_normal target (.declassify (.float f)) x _ rfl
        (isLegalOp_of_bool (decide_eq_true hf) rfl) hx hlegF ?_
      exact hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' hlegF))
    t hsupp (legalArg target a) ha (@legalOp_isLegal_cont1 target Γ Δ rs nv₁ _ k hk)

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
  have hcont1 := @legalOp_isLegal_cont1 target Γ Δ rs nv₁
  have hcont2 := @legalOp_isLegal_cont2 target Γ Δ rs nv₁
  have h64 := valid_mem64 hv
  rcases hop with @⟨_, _, code, args₁, args₂, hargs⟩
  dsimp only [Op.code] at hpart; dsimp only [Op.code, LegalTarget.supportsOpCode] at hsupp
  cases code with
  | copy t =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    exact hcont1 k hk Γ (legalArg target a) (CtxExtends.refl Γ)
      (legalArg_isNormal hc hsupp (ArgRel_single hargs))
  | declassify t => exact legalOp_declassify_isLegal target hc t hargs hsupp nv₁ k hk
  | add t | sub t | mul t =>
    rcases args₂ with ⟨a, b, ⟨⟩⟩
    have ha := legalArg_isNormal hc hsupp (ArgRel_pair hargs).1
    have hb := legalArg_isNormal hc hsupp (ArgRel_pair hargs).2
    dsimp only [legalOp]
    refine legalBinTree_isLegal target (fun u => target.supportsTy u = true)
      (fun a b h => by simpa [LegalTarget.supportsTy, Bool.and_eq_true] using h)
      _ _ (fun _ => rfl)
      (fun a b unif _ hp hvs => isLegalOp_of_and2 hp hvs rfl)
      _ _ _ _
      (fun _ Γ' x y cont hx hy hc' => by
        refine isLegal_let_op2_normal target _ x y _ rfl (by rfl) hx hy rfl ?_
        exact hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' rfl))
      (fun n hP Γ' x y cont hx hy hc' =>
        legalBitsArith_isLegal target hv hP _ x y hx hy hc')
      (fun f hP Γ' x y cont hx hy hc' => by
        have hf : f ∈ target.floatFmts :=
          (by simpa [LegalTarget.supportsTy] using hP : f ∈ target.floatFmts ∧ f.width ≤ 64).1
        exact legalFloatBits2_isLegal target hv _
          (fun w _ hw => isLegalOp_of_bool (decide_eq_true hw) rfl)
          (fun _ => rfl) f hf x y hx hy hc')
      t hsupp (legalArg target a) (legalArg target b) none ha hb (hcont1 k hk)
  | neg t =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    have ha := legalArg_isNormal hc hsupp (ArgRel_single hargs)
    dsimp only [legalOp]
    refine legalUnaryTree_isLegal target (fun u => target.supportsTy u = true)
      (fun a b h => by simpa [LegalTarget.supportsTy, Bool.and_eq_true] using h)
      .neg (fun u => target.vecIntOpSupported (.neg u) u false) (fun _ => rfl)
      (fun a b _ hp hvs => isLegalOp_of_and2 hp hvs rfl)
      _ _ _
      (fun _ Γ' x cont hx hc' => hc' Γ' x (CtxExtends.refl Γ') hx)
      (fun n hP Γ' x cont hx hc' => by
        have hw := widenWidth_mem_of_supports hP
        have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
        by_cases hn0 : (n == 0) = true
        · simp only [hn0, ↓reduceIte]; exact hc' Γ' (.imm _) (CtxExtends.refl Γ') hlegW
        · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
          refine isLegal_let_op1_normal target (.neg (.bits (target.widenWidth n))) x _ rfl
            (isLegalOp_of_bool (decide_eq_true hw) rfl) hx hlegW ?_
          exact emitMaskToN_isLegal target hw (.var Γ'.length) (ArgNormal.head target Γ' hlegW)
            fun Γ'' r hExt'' hr => hc' Γ'' r ((CtxExtends.cons _ _).trans hExt'') hr)
      (fun f hP Γ' x cont hx hc' => by
        have hf : f ∈ target.floatFmts :=
          (by simpa [LegalTarget.supportsTy] using hP : f ∈ target.floatFmts ∧ f.width ≤ 64).1
        exact legalFloatBits1_isLegal target hv _
          (fun w _ hw => isLegalOp_of_bool (decide_eq_true hw) rfl) (fun _ => rfl) f hf x hx hc')
      t hsupp (legalArg target a) ha (hcont1 k hk)
  | and t | or t | xor t =>
    rcases args₂ with ⟨a, b, ⟨⟩⟩
    have ha := legalArg_isNormal hc hsupp (ArgRel_pair hargs).1
    have hb := legalArg_isNormal hc hsupp (ArgRel_pair hargs).2
    dsimp only [legalOp]
    refine legalBinTree_isLegal target (fun u => target.supportsTy u = true)
      (fun a b h => by simpa [LegalTarget.supportsTy, Bool.and_eq_true] using h)
      _ _ (fun _ => rfl)
      (fun a b unif _ hp hvs => isLegalOp_of_and2 hp hvs rfl)
      _ _ _ _
      (fun _ Γ' x y cont hx hy hc' => by
        refine isLegal_let_op2_normal target _ x y _ rfl (by rfl) hx hy rfl ?_
        exact hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' rfl))
      (fun n hP Γ' x y cont hx hy hc' =>
        legalBitsArith_isLegal target hv hP _ x y hx hy hc')
      (fun f hP Γ' x y cont hx hy hc' => by
        have hf : f ∈ target.floatFmts :=
          (by simpa [LegalTarget.supportsTy] using hP : f ∈ target.floatFmts ∧ f.width ≤ 64).1
        exact legalFloatBit2_isLegal target hv _ _
          (fun w _ hw => isLegalOp_of_bool (decide_eq_true hw) rfl)
          (fun f' _ hsb hf' => isLegalOp_of_and2 hsb (decide_eq_true hf') rfl)
          (fun _ => rfl) (fun _ => rfl) f hf x y hx hy hc')
      t hsupp (legalArg target a) (legalArg target b) none ha hb (hcont1 k hk)
  | not t =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    have ha := legalArg_isNormal hc hsupp (ArgRel_single hargs)
    dsimp only [legalOp]
    refine legalUnaryTree_isLegal target (fun u => target.supportsTy u = true)
      (fun a b h => by simpa [LegalTarget.supportsTy, Bool.and_eq_true] using h)
      .not (fun u => target.vecIntOpSupported (.not u) u false) (fun _ => rfl)
      (fun a b _ hp hvs => isLegalOp_of_and2 hp hvs rfl)
      _ _ _
      (fun _ Γ' x cont hx hc' => by
        refine isLegal_let_op1_normal target (.not .bool) x _ rfl rfl hx rfl ?_
        exact hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' rfl))
      (fun n hP Γ' x cont hx hc' => by
        have hw := widenWidth_mem_of_supports hP
        have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
        by_cases hn0 : (n == 0) = true
        · simp only [hn0, ↓reduceIte]; exact hc' Γ' (.imm _) (CtxExtends.refl Γ') hlegW
        · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
          by_cases hnw : (n == target.widenWidth n) = true
          · simp only [hnw, ↓reduceIte]
            refine isLegal_let_op1_normal target (.not (.bits (target.widenWidth n))) x _ rfl
              (isLegalOp_of_bool (decide_eq_true hw) rfl) hx hlegW ?_
            exact hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' hlegW)
          · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
            refine isLegal_let_op1_normal target (.not (.bits (target.widenWidth n))) x _ rfl
              (isLegalOp_of_bool (decide_eq_true hw) rfl) hx hlegW ?_
            exact emitMaskToN_isLegal target hw (.var Γ'.length) (ArgNormal.head target Γ' hlegW)
              fun Γ'' r hExt'' hr => hc' Γ'' r ((CtxExtends.cons _ _).trans hExt'') hr)
      (fun f hP Γ' x cont hx hc' => by
        have hf : f ∈ target.floatFmts :=
          (by simpa [LegalTarget.supportsTy] using hP : f ∈ target.floatFmts ∧ f.width ≤ 64).1
        have ⟨hfw, _⟩ := valid_float_spec hv hf
        have hlegF : target.isLegalTy (.float f) = true := isLegalTy_float hf
        have hlegFw : target.isLegalTy (.bits f.width) = true := isLegalTy_bits hfw
        by_cases hsb : target.scalarFloatBitwise = true
        · simp only [hsb, ↓reduceIte]
          refine isLegal_let_op1_normal target (.not (.float f)) x _ rfl
            (isLegalOp_of_and2 hsb (decide_eq_true hf) rfl) hx hlegF ?_
          exact hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' hlegF)
        · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
          refine isLegal_let_op1_normal target (.bitcast (.float f) (.bits f.width) rfl) x _ rfl
            (isLegalOp_of_and3 hlegF hlegFw rfl rfl) hx hlegFw ?_
          let Γ1 := (.bits f.width, VarKind.normal) :: Γ'
          refine isLegal_let_op1_normal target (.not (.bits f.width)) (.var Γ'.length) _ rfl
            (isLegalOp_of_bool (decide_eq_true hfw) rfl) (ArgNormal.head target Γ' hlegFw)
            hlegFw ?_
          let Γ2 := (.bits f.width, VarKind.normal) :: Γ1
          refine isLegal_let_op1_normal target (.bitcast (.bits f.width) (.float f) rfl)
            (.var Γ1.length) _ rfl (isLegalOp_of_and3 hlegFw hlegF rfl rfl)
            (ArgNormal.head target Γ1 hlegFw) hlegF ?_
          exact hc' _ (.var Γ2.length)
            ((CtxExtends.cons _ _).trans ((CtxExtends.cons _ _).trans (CtxExtends.cons _ _)))
            (ArgNormal.head target Γ2 hlegF))
      t hsupp (legalArg target a) ha (hcont1 k hk)
  | ternlog t imm =>
    rcases args₂ with ⟨a, b, c, ⟨⟩⟩
    have ha := legalArg_isNormal hc hsupp (ArgRel_triple hargs).1
    have hb := legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.1
    have hc' := legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.2
    dsimp only [legalOp]
    refine legalTernaryTree_isLegal target (fun u => target.supportsTy u = true)
      (fun a b h => by simpa [LegalTarget.supportsTy, Bool.and_eq_true] using h)
      (fun u => .ternlog u imm) (fun u => target.vecIntOpSupported (.ternlog u imm) u false)
      (fun _ => rfl) (fun a b _ hp hvs => isLegalOp_of_and2 hp hvs rfl)
      _ _ _
      (fun _ Γ' x y z cont hx hy hz hcont =>
        emitTernlogBool_isLegal target x y z imm hx hy hz hcont)
      (fun n hP Γ' x y z cont hx hy hz hcont => by
        have hw := widenWidth_mem_of_supports hP
        have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
        by_cases hn0 : (n == 0) = true
        · simp only [hn0, ↓reduceIte]; exact hcont Γ' (.imm _) (CtxExtends.refl Γ') hlegW
        · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
          by_cases hst : target.scalarTernlog = true
          · simp only [hst, ↓reduceIte]
            refine isLegal_let_op3_normal target (.ternlog (.bits (target.widenWidth n)) imm) x y z
              _ rfl (isLegalOp_of_and2 hst (decide_eq_true hw) rfl) hx hy hz hlegW ?_
            exact emitMaskToN_isLegal target hw (.var Γ'.length) (ArgNormal.head target Γ' hlegW)
              fun Γ'' r hExt'' hr => hcont Γ'' r ((CtxExtends.cons _ _).trans hExt'') hr
          · simp only [hst, Bool.false_eq_true, ↓reduceIte]
            refine emitTernlogBits_isLegal target hw x y z imm hx hy hz fun Γ1 r hExt1 hr => ?_
            exact emitMaskToN_isLegal target hw r hr fun Γ2 r' hExt2 hr' =>
              hcont Γ2 r' (hExt1.trans hExt2) hr')
      (fun f hP Γ' x y z cont hx hy hz hcont => by
        have hf : f ∈ target.floatFmts :=
          (by simpa [LegalTarget.supportsTy] using hP : f ∈ target.floatFmts ∧ f.width ≤ 64).1
        have ⟨hfw, _⟩ := valid_float_spec hv hf
        have hlegF : target.isLegalTy (.float f) = true := isLegalTy_float hf
        have hlegFw : target.isLegalTy (.bits f.width) = true := isLegalTy_bits hfw
        by_cases hboth : (target.scalarFloatBitwise && target.scalarTernlog) = true
        · simp only [hboth, ↓reduceIte]
          have hboth' := (Bool.and_eq_true _ _).mp hboth
          refine isLegal_let_op3_normal target (.ternlog (.float f) imm) x y z _ rfl
            (isLegalOp_of_and3 hboth'.2 hboth'.1 (decide_eq_true hf) rfl) hx hy hz hlegF ?_
          exact hcont _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' hlegF)
        · simp only [hboth, Bool.false_eq_true, ↓reduceIte]
          refine isLegal_let_op1_normal target (.bitcast (.float f) (.bits f.width) rfl) x _ rfl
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
            (ArgNormal.head target Γ' hlegFw).mono
              (h2.trans (CtxExtends.cons (.bits f.width, VarKind.normal) Γ2))
          have hy3 : ArgNormal target Γ3 (.bits f.width) (.var Γ1.length) :=
            (ArgNormal.head target Γ1 hlegFw).mono
              (CtxExtends.cons (.bits f.width, VarKind.normal) Γ2)
          have hz3 := ArgNormal.head target Γ2 hlegFw
          have hstep :
            IsLegalCont target Γ3 Δ (fun Γ'' br => ArgNormal target Γ'' (.bits f.width) br)
            fun br =>
              .let_ (op1 (.bitcast (.bits f.width) (.float f) rfl) br) fun (r, ()) =>
                cont (.var r) := by
            intro Γ4 br hExt4 hbr
            refine isLegal_let_op1_normal target (.bitcast (.bits f.width) (.float f) rfl) br _ rfl
              (isLegalOp_of_and3 hlegFw hlegF rfl rfl) hbr hlegF ?_
            exact hcont _ (.var Γ4.length) ((h13.trans hExt4).trans (CtxExtends.cons _ _))
              (ArgNormal.head target Γ4 hlegF)
          by_cases hst : target.scalarTernlog = true
          · simp only [hst, ↓reduceIte]
            refine isLegal_let_op3_normal target (.ternlog (.bits f.width) imm) (.var Γ'.length)
              (.var Γ1.length) (.var Γ2.length) _ rfl
              (isLegalOp_of_and2 hst (decide_eq_true hfw) rfl) hx3 hy3 hz3 hlegFw ?_
            exact hstep _ (.var Γ3.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ3 hlegFw)
          · simp only [hst, Bool.false_eq_true, ↓reduceIte]
            exact emitTernlogBits_isLegal target hfw (.var Γ'.length) (.var Γ1.length)
              (.var Γ2.length) imm hx3 hy3 hz3 hstep)
      t hsupp (legalArg target a) (legalArg target b) (legalArg target c) ha hb hc' (hcont1 k hk)
  | shl t | lshr t | ashr t | rotl t | rotr t =>
    rcases args₂ with ⟨a, b, ⟨⟩⟩
    have ha := legalArg_isNormal hc hsupp (ArgRel_pair hargs).1
    have hb := legalArg_isNormal hc hsupp (ArgRel_pair hargs).2
    dsimp only [legalOp]
    refine legalBinTree_isLegal target (fun u => target.supportsTy u = true)
      (fun a b h => by simpa [LegalTarget.supportsTy, Bool.and_eq_true] using h)
      _ _ (fun _ => rfl)
      (fun a b unif _ hp hvs => isLegalOp_of_and2 hp hvs rfl)
      _ _ _ _
      (fun _ Γ' x _ cont hx _ hc' => hc' Γ' x (CtxExtends.refl Γ') hx)
      (fun n hP Γ' x y cont hx hy hc' =>
        legalBitsArith_isLegal target hv hP _ x y hx hy hc')
      (fun f hP Γ' x y cont hx hy hc' => by
        have hf : f ∈ target.floatFmts :=
          (by simpa [LegalTarget.supportsTy] using hP : f ∈ target.floatFmts ∧ f.width ≤ 64).1
        exact legalFloatBits2_isLegal target hv _
          (fun w _ hw => isLegalOp_of_bool (decide_eq_true hw) rfl)
          (fun _ => rfl) f hf x y hx hy hc')
      t hsupp (legalArg target a) (legalArg target b) (some b) ha hb
      (hcont1 k hk)
  | fshl n | fshr n =>
    rcases args₂ with ⟨a, b, c, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).1).1
    have hb := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.1).1
    have hc' := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.2).1
    have hw := widenWidth_mem_of_supports hsupp
    have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    dsimp only [legalOp]
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]
      exact hcont1 k hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegW, trivial⟩
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hnw : (n == target.widenWidth n) = true
      · simp only [hnw, ↓reduceIte]
        refine isLegal_let_op3_normal target _ (legalArg target a).1
          (legalArg target b).1 (legalArg target c).1 _ rfl
          (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl) ha hb hc' hlegW ?_
        exact hcont1 k hk _ (.var Γ.length, ()) (CtxExtends.cons _ _)
          ⟨ArgNormal.head target Γ hlegW, trivial⟩
      · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
        first
        | exact legalOp_fsh_widened_isLegal target hv hw hlegW
            (.shl (.bits (target.widenWidth n))) (.lshr (.bits (target.widenWidth n))) rfl rfl
            (fun _ => isLegalOp_of_bool (decide_eq_true hw) rfl)
            (fun _ => isLegalOp_of_bool (decide_eq_true hw) rfl)
            (legalArg target c).1 (legalArg target a).1 (legalArg target b).1
            hc' ha hb _ (hcont1 k hk)
        | exact legalOp_fsh_widened_isLegal target hv hw hlegW
            (.lshr (.bits (target.widenWidth n))) (.shl (.bits (target.widenWidth n))) rfl rfl
            (fun _ => isLegalOp_of_bool (decide_eq_true hw) rfl)
            (fun _ => isLegalOp_of_bool (decide_eq_true hw) rfl)
            (legalArg target c).1 (legalArg target b).1 (legalArg target a).1
            hc' hb ha _ (hcont1 k hk)
  | bswap t =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    exact legalBswapTree_isLegal target hv t hsupp (legalArg target a)
      (legalArg_isNormal hc hsupp (ArgRel_single hargs)) (hcont1 k hk)
  | clz n | rbit n =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_single hargs)).1
    have hw := widenWidth_mem_of_supports hsupp
    have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    dsimp only [legalOp]
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]
      exact hcont1 k hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegW, trivial⟩
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hnw : (n == target.widenWidth n) = true
      · simp only [hnw, ↓reduceIte]
        exact legalOp_bit1_same_isLegal target (CtxExtends.refl Γ) hlegW _ (by rfl)
          (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
          (legalArg target a).1 ha _ (hcont1 k hk)
      · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
        first
        | exact legalOp_bit1_post_isLegal target (CtxExtends.refl Γ) hlegW
            (.clz (target.widenWidth n)) rfl
            (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
            (.sub (.bits (target.widenWidth n))) rfl
            (fun _ => isLegalOp_of_bool (decide_eq_true hw) rfl)
            (legalArg target a).1 ha _ _ (hcont1 k hk)
        | exact legalOp_bit1_post_isLegal target (CtxExtends.refl Γ) hlegW
            (.rbit (target.widenWidth n)) rfl
            (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
            (.lshr (.bits (target.widenWidth n))) rfl
            (fun _ => isLegalOp_of_bool (decide_eq_true hw) rfl)
            (legalArg target a).1 ha _ _ (hcont1 k hk)
  | cls n =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_single hargs)).1
    have hw := widenWidth_mem_of_supports hsupp
    have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    dsimp only [legalOp]
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]
      exact hcont1 k hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegW, trivial⟩
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hnw : (n == target.widenWidth n) = true
      · simp only [hnw, ↓reduceIte]
        exact legalOp_bit1_same_isLegal target (CtxExtends.refl Γ) hlegW
          (.cls (target.widenWidth n)) rfl
          (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
          (legalArg target a).1 ha _ (hcont1 k hk)
      · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
        refine emitSextToW_isLegal target hw (legalArg target a).1 ha fun Γ1 sa hExt1 hsa => ?_
        exact legalOp_bit1_post_isLegal target hExt1 hlegW
          (.cls (target.widenWidth n)) rfl
          (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
          (.sub (.bits (target.widenWidth n))) rfl
          (fun _ => isLegalOp_of_bool (decide_eq_true hw) rfl)
          sa hsa _ _ (hcont1 k hk)
  | ctz n =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_single hargs)).1
    have hw := widenWidth_mem_of_supports hsupp
    have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    dsimp only [legalOp]
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]
      exact hcont1 k hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegW, trivial⟩
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hnw : (n == target.widenWidth n) = true
      · simp only [hnw, ↓reduceIte]
        exact legalOp_bit1_same_isLegal target (CtxExtends.refl Γ) hlegW
          (.ctz (target.widenWidth n)) rfl
          (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
          (legalArg target a).1 ha _ (hcont1 k hk)
      · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
        refine isLegal_let_op2_normal target (.or (.bits (target.widenWidth n)))
          (legalArg target a).1 (.imm _) _ rfl
          (isLegalOp_of_bool (decide_eq_true hw) rfl) ha hlegW hlegW ?_
        let Γ1 := (.bits (target.widenWidth n), VarKind.normal) :: Γ
        exact legalOp_bit1_same_isLegal target (CtxExtends.cons _ _) hlegW
          (.ctz (target.widenWidth n)) rfl
          (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
          (.var Γ.length) (ArgNormal.head target Γ hlegW) _ (hcont1 k hk)
  | popcnt n =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_single hargs)).1
    have hw := widenWidth_mem_of_supports hsupp
    have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    dsimp only [legalOp]
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]
      exact hcont1 k hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegW, trivial⟩
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      exact legalOp_bit1_same_isLegal target (CtxExtends.refl Γ) hlegW
        (.popcnt (target.widenWidth n)) rfl
        (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
        (legalArg target a).1 ha _ (hcont1 k hk)
  | cmp o t m h =>
    subst h
    rcases args₂ with ⟨a, b, ⟨⟩⟩
    have ha := legalArg_isNormal hc hsupp (ArgRel_pair hargs).1
    have hb := legalArg_isNormal hc hsupp (ArgRel_pair hargs).2
    dsimp only [legalOp]
    exact legalCmpTree_isLegal target hv o t hsupp (legalArg target a) (legalArg target b) ha hb
      (hcont1 k hk)
  | select t =>
    rcases args₂ with ⟨c, a, b, ⟨⟩⟩
    have hcs := (legalArg_isNormal hc rfl (ArgRel_triple hargs).1).1
    have ha := legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.1
    have hb := legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.2
    dsimp only [legalOp]
    exact legalSelectTree_isLegal target (legalArg target c).1 hcs t hsupp (legalArg target a)
      (legalArg target b) ha hb (hcont1 k hk)
  | blend t m h =>
    subst h
    dsimp only [LegalTarget.supportsOpCode] at hsupp
    rcases args₂ with ⟨c, a, b, ⟨⟩⟩
    have hc' := legalArg_isNormal hc (supportsTy_mask target t) (ArgRel_triple hargs).1
    have ha := legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.1
    have hb := legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.2
    dsimp only [legalOp]
    exact legalBlendTree_isLegal target t hsupp (legalArg target c) (legalArg target a)
      (legalArg target b) hc' ha hb (hcont1 k hk)
  | zext m n =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    simp only [Bool.and_eq_true] at hsupp
    rcases hpa : legalArg target a with ⟨a', ⟨⟩⟩
    have ha' := legalArg_isNormal hc hsupp.1 (ArgRel_single hargs)
    dsimp only at ha'; rw [hpa] at ha'
    have ha := ha'.1
    have hwm := widenWidth_mem_of_supports hsupp.1
    have hwn := widenWidth_mem_of_supports hsupp.2
    dsimp only [legalOp]; rw [hpa]
    by_cases hmn : m > n
    · simp only [hmn, ↓reduceIte]; exact legalTruncBits_isLegal target hwm hwn a' ha (hcont1 k hk)
    · simp only [hmn, ↓reduceIte]; exact legalZextBits_isLegal target hwm hwn a' ha (hcont1 k hk)
  | sext m n =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    simp only [Bool.and_eq_true] at hsupp
    rcases hpa : legalArg target a with ⟨a', ⟨⟩⟩
    have ha' := legalArg_isNormal hc hsupp.1 (ArgRel_single hargs)
    dsimp only at ha'; rw [hpa] at ha'
    have ha := ha'.1
    have hwm := widenWidth_mem_of_supports hsupp.1
    have hwn := widenWidth_mem_of_supports hsupp.2
    have hlegWn : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hwn
    dsimp only [legalOp]; rw [hpa]
    by_cases hmn : m > n
    · simp only [hmn, ↓reduceIte]; exact legalTruncBits_isLegal target hwm hwn a' ha (hcont1 k hk)
    · simp only [hmn, ↓reduceIte]
      by_cases hm0 : (m == 0) = true
      · simp only [hm0, ↓reduceIte]
        exact hcont1 k hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegWn, trivial⟩
      · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
        refine emitSextToW_isLegal target hwm a' ha fun Γ1 sx hExt1 hsx => ?_
        have hstep2 :
          IsLegalCont target Γ1 Δ (fun Γ' r => ArgNormal target Γ' (.bits (target.widenWidth n)) r)
            fun r => emitMaskToN n (target.widenWidth n) r fun rm => k ((rm, ()), ()) := by
          intro Γ2 r hExt2 hr
          exact emitMaskToN_isLegal target hwn r hr fun Γ3 rm hExt3 hrm =>
            hcont1 k hk Γ3 (rm, ()) ((hExt1.trans hExt2).trans hExt3) ⟨hrm, trivial⟩
        by_cases heq : target.widenWidth m = target.widenWidth n
        · simp only [heq, ↓reduceDIte]
          exact hstep2 Γ1 (castArgBits heq sx) (CtxExtends.refl Γ1) (ArgNormal.cast heq hsx)
        · simp only [heq, ↓reduceDIte]
          by_cases hlt : target.widenWidth m < target.widenWidth n
          · simp only [hlt, ↓reduceIte]
            refine isLegal_let_op1_normal target (.sext (target.widenWidth m) (target.widenWidth n))
              sx _ rfl
              (isLegalOp_of_and3 (decide_eq_true hwm) (decide_eq_true hwn)
                (decide_eq_true hlt) rfl) hsx hlegWn ?_
            exact hstep2 _ (.var Γ1.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ1 hlegWn)
          · simp only [hlt, ↓reduceIte]; exact TFlat.isLegal_hlt target Γ1 Δ
  | trunc m n =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    simp only [Bool.and_eq_true] at hsupp
    rcases hpa : legalArg target a with ⟨a', ⟨⟩⟩
    have ha' := legalArg_isNormal hc hsupp.1 (ArgRel_single hargs)
    dsimp only at ha'; rw [hpa] at ha'
    have ha := ha'.1
    have hwm := widenWidth_mem_of_supports hsupp.1
    have hwn := widenWidth_mem_of_supports hsupp.2
    dsimp only [legalOp]; rw [hpa]
    by_cases hnm : n > m
    · simp only [hnm, ↓reduceIte]; exact legalZextBits_isLegal target hwm hwn a' ha (hcont1 k hk)
    · simp only [hnm, ↓reduceIte]; exact legalTruncBits_isLegal target hwm hwn a' ha (hcont1 k hk)
  | ofBool n =>
    rcases args₂ with ⟨c, ⟨⟩⟩
    have hc' := (legalArg_isNormal hc rfl (ArgRel_single hargs)).1
    have hw := widenWidth_mem_of_supports hsupp
    have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    dsimp only [legalOp]
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]
      exact hcont1 k hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegW, trivial⟩
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      refine isLegal_let_op1_normal target (.ofBool (target.widenWidth n)) (legalArg target c).1 _
        rfl (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl) hc' hlegW ?_
      exact hcont1 k hk _ (.var Γ.length, ()) (CtxExtends.cons _ _)
        ⟨ArgNormal.head target Γ hlegW, trivial⟩
  | addc n =>
    rcases args₂ with ⟨a, b, c, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).1).1
    have hb := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.1).1
    have hc' := (legalArg_isNormal hc rfl (ArgRel_triple hargs).2.2).1
    have hw := widenWidth_mem_of_supports hsupp
    have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    dsimp only [legalOp]
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]
      exact hcont2 k hk Γ (.imm _, ()) ((legalArg target c).1, ()) (CtxExtends.refl Γ)
        ⟨hlegW, trivial⟩ ⟨hc', trivial⟩
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hnw : (n == target.widenWidth n) = true
      · simp only [hnw, ↓reduceIte]
        refine isLegal_let_op3_2res target (.addc (target.widenWidth n)) (legalArg target a).1
          (legalArg target b).1 (legalArg target c).1 _ rfl
          (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl) ha hb hc' hlegW rfl ?_
        have hvt := ArgsNormal_varsTup_levels target [.bits (target.widenWidth n), .bool] Γ
          (by change (target.isLegalTy _ && true) = true; rw [hlegW]; rfl)
        exact hcont2 k hk _ (.var Γ.length, ()) (.var (Γ.length + 1), ())
          (CtxExtends.pushNormal _ _)
          ⟨hvt.1, trivial⟩ ⟨hvt.2.1, trivial⟩
      · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
        refine isLegal_let_op1_normal target (.ofBool (target.widenWidth n)) (legalArg target c).1 _
          rfl (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl) hc' hlegW ?_
        let Γ1 := (.bits (target.widenWidth n), VarKind.normal) :: Γ
        have h1 : CtxExtends Γ Γ1 := CtxExtends.cons _ _
        refine isLegal_let_op2_normal target (.add (.bits (target.widenWidth n)))
          (legalArg target a).1 (legalArg target b).1 _ rfl
          (isLegalOp_of_bool (decide_eq_true hw) rfl) (ha.mono h1) (hb.mono h1) hlegW ?_
        let Γ2 := (.bits (target.widenWidth n), VarKind.normal) :: Γ1
        have h2 : CtxExtends Γ1 Γ2 := CtxExtends.cons _ _
        refine isLegal_let_op2_normal target (.add (.bits (target.widenWidth n))) (.var Γ1.length)
          (.var Γ.length) _ rfl
          (isLegalOp_of_bool (decide_eq_true hw) rfl) (ArgNormal.head target Γ1 hlegW)
          ((ArgNormal.head target Γ hlegW).mono h2) hlegW ?_
        let Γ3 := (.bits (target.widenWidth n), VarKind.normal) :: Γ2
        have h13 : CtxExtends Γ Γ3 := h1.trans (h2.trans (CtxExtends.cons _ _))
        refine emitMaskToN_isLegal target hw (.var Γ2.length) (ArgNormal.head target Γ2 hlegW)
          fun Γ4 s hExt4 hs => ?_
        have hsw : ArgNormal target Γ4 (.bits (target.widenWidth n)) (.var Γ2.length) :=
          (ArgNormal.head target Γ2 hlegW).mono hExt4
        refine isLegal_let_op2_normal target (.ule (.bits (target.widenWidth n))) (.imm _)
          (.var Γ2.length) _ rfl
          (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl) hlegW hsw rfl ?_
        let Γ5 := (.bool, VarKind.normal) :: Γ4
        exact hcont2 k hk Γ5 (s, ()) (.var Γ4.length, ())
          ((h13.trans hExt4).trans (CtxExtends.cons _ _))
          ⟨hs.mono (CtxExtends.cons _ _), trivial⟩ ⟨ArgNormal.head target Γ4 rfl, trivial⟩
  | subb n =>
    rcases args₂ with ⟨a, b, c, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).1).1
    have hb := (legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.1).1
    have hc' := (legalArg_isNormal hc rfl (ArgRel_triple hargs).2.2).1
    have hw := widenWidth_mem_of_supports hsupp
    have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    dsimp only [legalOp]
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]
      exact hcont2 k hk Γ (.imm _, ()) ((legalArg target c).1, ()) (CtxExtends.refl Γ)
        ⟨hlegW, trivial⟩ ⟨hc', trivial⟩
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hnw : (n == target.widenWidth n) = true
      · simp only [hnw, ↓reduceIte]
        refine isLegal_let_op3_2res target (.subb (target.widenWidth n)) (legalArg target a).1
          (legalArg target b).1 (legalArg target c).1 _ rfl
          (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl) ha hb hc' hlegW rfl ?_
        have hvt := ArgsNormal_varsTup_levels target [.bits (target.widenWidth n), .bool] Γ
          (by change (target.isLegalTy _ && true) = true; rw [hlegW]; rfl)
        exact hcont2 k hk _ (.var Γ.length, ()) (.var (Γ.length + 1), ())
          (CtxExtends.pushNormal _ _)
          ⟨hvt.1, trivial⟩ ⟨hvt.2.1, trivial⟩
      · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
        refine isLegal_let_op3_2res target (.subb (target.widenWidth n)) (legalArg target a).1
          (legalArg target b).1 (legalArg target c).1 _ rfl
          (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl) ha hb hc' hlegW rfl ?_
        let Γ1 := pushNormal [.bits (target.widenWidth n), .bool] Γ
        have hvt := ArgsNormal_varsTup_levels target [.bits (target.widenWidth n), .bool] Γ
          (by change (target.isLegalTy _ && true) = true; rw [hlegW]; rfl)
        refine emitMaskToN_isLegal target hw (.var Γ.length) hvt.1 fun Γ2 d hExt2 hd => ?_
        exact hcont2 k hk Γ2 (d, ()) (.var (Γ.length + 1), ())
          ((CtxExtends.pushNormal _ _).trans hExt2)
          ⟨hd, trivial⟩ ⟨hvt.2.1.mono hExt2, trivial⟩
  | umulw n | smulw n =>
    rcases args₂ with ⟨a, b, ⟨⟩⟩
    have ha := (legalArg_isNormal hc hsupp (ArgRel_pair hargs).1).1
    have hb := (legalArg_isNormal hc hsupp (ArgRel_pair hargs).2).1
    have hw := widenWidth_mem_of_supports hsupp
    have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    dsimp only [legalOp]
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]
      exact hcont2 k hk Γ (.imm _, ()) (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegW, trivial⟩
        ⟨hlegW, trivial⟩
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hnw : (n == target.widenWidth n) = true
      · simp only [hnw, ↓reduceIte]
        refine isLegal_let_op2_2res target _ (legalArg target a).1 (legalArg target b).1 _ (by rfl)
          (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl) ha hb hlegW hlegW ?_
        have hvt := ArgsNormal_varsTup_levels target
          [.bits (target.widenWidth n), .bits (target.widenWidth n)] Γ
          (by simp [LegalTarget.isLegalSig, hlegW])
        exact hcont2 k hk _ (.var Γ.length, ()) (.var (Γ.length + 1), ())
          (CtxExtends.pushNormal _ _) ⟨hvt.1, trivial⟩ ⟨hvt.2.1, trivial⟩
      · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
        first
        | exact legalOp_mulw_tail_isLegal target (CtxExtends.refl Γ) hw hlegW
            (.umulw (target.widenWidth n)) rfl
            (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
            (legalArg target a).1 (legalArg target b).1 ha hb _ (hcont2 k hk)
        | (refine emitSextToW_isLegal target hw (legalArg target a).1 ha fun Γa sa hExta hsa => ?_
           refine emitSextToW_isLegal target hw (legalArg target b).1 (hb.mono hExta)
             fun Γb sb hExtb hsb => ?_
           exact legalOp_mulw_tail_isLegal target (hExta.trans hExtb) hw hlegW
             (.smulw (target.widenWidth n)) rfl
             (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
             sa sb (hsa.mono hExtb) hsb _ (hcont2 k hk))
  | udiv _ | sdiv _ | urem _ | srem _ | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _ | mkpair _ _
  | unpair _ _ | bitcast _ _ _ | shufd _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256rnds2
  | sha256msg1 | sha256msg2 | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _
  | fneg _ | fabs _ | fcmp _ _ _ _ | fptoui _ _ | fptosi _ _ | uitofp _ _
  | sitofp _ _ | fcvt _ _ | prefetch _ => exact absurd (by rfl) hpart

end LegalIsLegal

end LeanQbe.T
