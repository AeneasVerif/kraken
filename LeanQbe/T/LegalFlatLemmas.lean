module

public import LeanQbe.T.LegalFlat
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.MainLemmas
import LeanQbe.T.LegalFlatLemmas0

/-!
# Target-Neutral Fast-Path Legalization Simulation Proof (`legalFlat_eq`)

Proves `legalFlat_eq`: exact kernel equality
`legalFlat lt tf = reifyFunc (Func.legal lt (denoteFunc tf))` under
`tf.wfCheck (pushTypes as []) [] = true` (`std3` axioms only).
-/

set_option autoImplicit false

namespace LeanQbe.T

private theorem legalOp_addcSubb_direct_heq (lt : LegalTarget)
    {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) (isAdd : Bool) (n : Nat)
    (hcode : isDirectLegalOp lt (if isAdd then .addc n else .subb n) = true)
    (args₁ : Tup (Arg (LVar lt V)) [.bits n, .bits n, .bool])
    (args₂ : Tup (Arg V) [.bits n, .bits n, .bool])
    (hargs : ∀ (_ : lt.legalSig [.bits n, .bits n, .bool] = [.bits n, .bits n, .bool]),
      HEq (joinArgs lt args₁) args₂)
    {k₁ : Tup (LVar lt V) [.bits n, .bool] → Expr V L rs₁}
    {k₂ : Tup V [.bits n, .bool] → Expr V L rs₂}
    (hk : ∀ (xs₁ : Tup (LVar lt V) [.bits n, .bool]) (xs₂ : Tup V [.bits n, .bool]),
      DirectTupRel lt V xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (legalOp lt ⟨if isAdd then .addc n else .subb n, args₁⟩ k₁)
      (Expr.let_ ⟨if isAdd then .addc n else .subb n, args₂⟩ k₂) := by
  cases isAdd <;> simp only [eq_self, Bool.false_eq_true, ↓reduceIte] at hcode ⊢ <;>
    dsimp only [isDirectLegalOp] at hcode <;>
    obtain ⟨hn, _, hw⟩ := directBits_parts hcode <;>
    have ht := directScalarTy_spec hcode <;>
    obtain ⟨ha, hb, hc⟩ := ternary_args_heq ht ht rfl hargs <;>
    rcases args₁ with ⟨a₁, b₁, c₁, ⟨⟩⟩ <;> rcases args₂ with ⟨a₂, b₂, c₂, ⟨⟩⟩ <;>
    dsimp only at ha hb hc <;> dsimp only [legalOp] <;>
    have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn) <;>
    have hnw : (n == lt.widenWidth n) = true := beq_iff_eq.mpr hw.symm <;>
    simp only [hn0, Bool.false_eq_true, ↓reduceIte, hnw] <;>
    (refine expr_let_gen_heq hrs (by simp [hw]) (by simp [hw])
      (by first | exact heq_of_eq1 OpCode.addc hw | exact heq_of_eq1 OpCode.subb hw)
      (triple_tup_heq (congrArg Ty.bits hw) (congrArg Ty.bits hw) rfl
        (tup1_list_heq ht ha) (tup1_list_heq ht hb) (tup1_heq rfl hc))
      fun xs₁ xs₂ hxs => ?_
     rcases xs₁ with ⟨s₁, co₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, co₂, ⟨⟩⟩
     have hsc : HEq s₁ s₂ ∧ co₁ = co₂ := by
       have hs : HEq (show Tup V [.bits (lt.widenWidth n), .bool] from (s₁, co₁, ()))
           (show Tup V [.bits n, .bool] from (s₂, co₂, ())) := hxs
       have h1 : ∀ {a b : Nat} (h : a = b) {u₁ : V (.bits a)} {u₂ : V (.bits b)}
           {v₁ v₂ : V .bool},
           HEq (show Tup V [.bits a, .bool] from (u₁, v₁, ()))
               (show Tup V [.bits b, .bool] from (u₂, v₂, ())) →
           HEq u₁ u₂ ∧ v₁ = v₂ := by
         intro a b hab _ _ _ _ heq; subst hab; cases eq_of_heq heq; exact ⟨HEq.rfl, rfl⟩
       exact h1 hw hs
     exact hk _ _ (directTupRel_bitsBool hw hsc.1 hsc.2))

private theorem legalOp_mulw_direct_heq (lt : LegalTarget)
    {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) (isSigned : Bool) (n : Nat)
    (hcode : isDirectLegalOp lt (if isSigned then .smulw n else .umulw n) = true)
    (args₁ : Tup (Arg (LVar lt V)) [.bits n, .bits n])
    (args₂ : Tup (Arg V) [.bits n, .bits n])
    (hargs : ∀ (_ : lt.legalSig [.bits n, .bits n] = [.bits n, .bits n]),
      HEq (joinArgs lt args₁) args₂)
    {k₁ : Tup (LVar lt V) [.bits n, .bits n] → Expr V L rs₁}
    {k₂ : Tup V [.bits n, .bits n] → Expr V L rs₂}
    (hk : ∀ (xs₁ : Tup (LVar lt V) [.bits n, .bits n]) (xs₂ : Tup V [.bits n, .bits n]),
      DirectTupRel lt V xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (legalOp lt ⟨if isSigned then .smulw n else .umulw n, args₁⟩ k₁)
      (Expr.let_ ⟨if isSigned then .smulw n else .umulw n, args₂⟩ k₂) := by
  cases isSigned <;> simp only [eq_self, Bool.false_eq_true, ↓reduceIte] at hcode ⊢ <;>
    dsimp only [isDirectLegalOp] at hcode <;>
    obtain ⟨hn, _, hw⟩ := directBits_parts hcode <;>
    have ht := directScalarTy_spec hcode <;>
    obtain ⟨ha, hb⟩ := binary_args_heq ht ht hargs <;>
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩ <;> rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩ <;>
    dsimp only at ha hb <;> dsimp only [legalOp] <;>
    have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn) <;>
    have hnw : (n == lt.widenWidth n) = true := beq_iff_eq.mpr hw.symm <;>
    simp only [hn0, Bool.false_eq_true, ↓reduceIte, hnw] <;>
    (refine expr_let_gen_heq hrs (by simp [hw]) (by simp [hw])
      (by first | exact heq_of_eq1 OpCode.umulw hw | exact heq_of_eq1 OpCode.smulw hw)
      (pair_tup_heq (congrArg Ty.bits hw) (congrArg Ty.bits hw)
        (tup1_list_heq ht ha) (tup1_list_heq ht hb))
      fun xs₁ xs₂ hxs => ?_
     rcases xs₁ with ⟨lo₁, hi₁, ⟨⟩⟩; rcases xs₂ with ⟨lo₂, hi₂, ⟨⟩⟩
     have hlh : HEq lo₁ lo₂ ∧ HEq hi₁ hi₂ := by
       have h1 : ∀ {a b : Nat} (h : a = b)
           {u₁ v₁ : V (.bits a)} {u₂ v₂ : V (.bits b)},
           HEq (show Tup V [.bits a, .bits a] from (u₁, v₁, ()))
               (show Tup V [.bits b, .bits b] from (u₂, v₂, ())) →
           HEq u₁ u₂ ∧ HEq v₁ v₂ := by
         intro a b hab _ _ _ _ heq; subst hab; cases eq_of_heq heq; exact ⟨HEq.rfl, HEq.rfl⟩
       exact h1 hw hxs
     exact hk _ _ (directTupRel_bits2 hw hlh.1 hlh.2))

private theorem legalOp_zext_direct_heq (lt : LegalTarget)
    {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) (m n : Nat)
    (hcode : isDirectLegalOp lt (.zext m n) = true)
    (args₁ : Tup (Arg (LVar lt V)) [.bits m]) (args₂ : Tup (Arg V) [.bits m])
    (hargs : ∀ (_ : lt.legalSig [.bits m] = [.bits m]), HEq (joinArgs lt args₁) args₂)
    {k₁ : Tup (LVar lt V) [.bits n] → Expr V L rs₁} {k₂ : Tup V [.bits n] → Expr V L rs₂}
    (hk : ∀ (xs₁ : Tup (LVar lt V) [.bits n]) (xs₂ : Tup V [.bits n]),
      DirectTupRel lt V xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (legalOp lt ⟨.zext m n, args₁⟩ k₁) (Expr.let_ ⟨.zext m n, args₂⟩ k₂) := by
  dsimp only [isDirectLegalOp] at hcode; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcode
  obtain ⟨hm, _, hwm⟩ := directBits_parts hcode.1.2
  obtain ⟨hn, _, hwn⟩ := directBits_parts hcode.2
  have htm := directScalarTy_spec hcode.1.2
  have ha := unary_args_heq htm hargs
  rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
  dsimp only [legalOp, legalZextBits]
  have hgt : ¬(m > n) := Nat.not_lt.mpr (Nat.le_of_lt hcode.1.1)
  have hm0 : (m == 0) = false := beq_false_ne (Nat.ne_of_gt hm)
  have hne : lt.widenWidth m ≠ lt.widenWidth n := by omega
  have hlt : lt.widenWidth m < lt.widenWidth n := by omega
  simp only [hgt, ↓reduceIte, hm0, Bool.false_eq_true, hne, ↓reduceDIte, hlt]
  refine expr_let_gen_heq hrs (by simp [hwm]) (by simp [hwn])
    (heq_of_eq2 OpCode.zext hwm hwn)
    (single_tup_heq (congrArg Ty.bits hwm) (tup1_list_heq htm ha))
    fun xs₁ xs₂ hxs => ?_
  rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
  exact hk _ _ (directTupRel_bits1 hwn (tup1_heq (congrArg Ty.bits hwn) hxs))

private theorem legalOp_sext_direct_heq (lt : LegalTarget)
    {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) (m n : Nat)
    (hcode : isDirectLegalOp lt (.sext m n) = true)
    (args₁ : Tup (Arg (LVar lt V)) [.bits m]) (args₂ : Tup (Arg V) [.bits m])
    (hargs : ∀ (_ : lt.legalSig [.bits m] = [.bits m]), HEq (joinArgs lt args₁) args₂)
    {k₁ : Tup (LVar lt V) [.bits n] → Expr V L rs₁} {k₂ : Tup V [.bits n] → Expr V L rs₂}
    (hk : ∀ (xs₁ : Tup (LVar lt V) [.bits n]) (xs₂ : Tup V [.bits n]),
      DirectTupRel lt V xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (legalOp lt ⟨.sext m n, args₁⟩ k₁) (Expr.let_ ⟨.sext m n, args₂⟩ k₂) := by
  dsimp only [isDirectLegalOp] at hcode; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcode
  obtain ⟨hm, _, hwm⟩ := directBits_parts hcode.1.2
  obtain ⟨hn, _, hwn⟩ := directBits_parts hcode.2
  have htm := directScalarTy_spec hcode.1.2
  have ha := unary_args_heq htm hargs
  rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
  dsimp only [legalOp, emitSextToW, emitMaskToN]
  have hgt : ¬(m > n) := Nat.not_lt.mpr (Nat.le_of_lt hcode.1.1)
  have hm0 : (m == 0) = false := beq_false_ne (Nat.ne_of_gt hm)
  have hwm_le : lt.widenWidth m ≤ m := Nat.le_of_eq hwm
  have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn)
  have hwn_le : lt.widenWidth n ≤ n := Nat.le_of_eq hwn
  have hne : lt.widenWidth m ≠ lt.widenWidth n := by omega
  have hlt : lt.widenWidth m < lt.widenWidth n := by omega
  simp only [hgt, ↓reduceIte, hm0, Bool.false_eq_true, hwm_le, Bool.false_or,
    hne, ↓reduceDIte, hlt, hn0, hwn_le]
  refine expr_let_gen_heq hrs (by simp [hwm]) (by simp [hwn])
    (heq_of_eq2 OpCode.sext hwm hwn)
    (single_tup_heq (congrArg Ty.bits hwm) (tup1_list_heq htm ha))
    fun xs₁ xs₂ hxs => ?_
  rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
  exact hk _ _ (directTupRel_bits1 hwn (tup1_heq (congrArg Ty.bits hwn) hxs))

private theorem legalOp_trunc_direct_heq (lt : LegalTarget)
    {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) (m n : Nat)
    (hcode : isDirectLegalOp lt (.trunc m n) = true)
    (args₁ : Tup (Arg (LVar lt V)) [.bits m]) (args₂ : Tup (Arg V) [.bits m])
    (hargs : ∀ (_ : lt.legalSig [.bits m] = [.bits m]), HEq (joinArgs lt args₁) args₂)
    {k₁ : Tup (LVar lt V) [.bits n] → Expr V L rs₁} {k₂ : Tup V [.bits n] → Expr V L rs₂}
    (hk : ∀ (xs₁ : Tup (LVar lt V) [.bits n]) (xs₂ : Tup V [.bits n]),
      DirectTupRel lt V xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (legalOp lt ⟨.trunc m n, args₁⟩ k₁) (Expr.let_ ⟨.trunc m n, args₂⟩ k₂) := by
  dsimp only [isDirectLegalOp] at hcode; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcode
  obtain ⟨hm, _, hwm⟩ := directBits_parts hcode.1.2
  obtain ⟨hn, _, hwn⟩ := directBits_parts hcode.2
  have htm := directScalarTy_spec hcode.1.2
  have ha := unary_args_heq htm hargs
  rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
  dsimp only [legalOp, legalTruncBits, emitMaskToN]
  have hgt : ¬(n > m) := Nat.not_lt.mpr (Nat.le_of_lt hcode.1.1)
  have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn)
  have hne : lt.widenWidth n ≠ lt.widenWidth m := by omega
  have hlt : lt.widenWidth n < lt.widenWidth m := by omega
  have hwn_le : lt.widenWidth n ≤ n := Nat.le_of_eq hwn
  simp only [hgt, ↓reduceIte, hn0, Bool.false_eq_true, hne, ↓reduceDIte, hlt, hwn_le]
  refine expr_let_gen_heq hrs (by simp [hwm]) (by simp [hwn])
    (heq_of_eq2 OpCode.trunc hwm hwn)
    (single_tup_heq (congrArg Ty.bits hwm) (tup1_list_heq htm ha))
    fun xs₁ xs₂ hxs => ?_
  rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
  exact hk _ _ (directTupRel_bits1 hwn (tup1_heq (congrArg Ty.bits hwn) hxs))

private theorem legalOp_fptoi_direct_heq (lt : LegalTarget)
    {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) (isSigned : Bool) (f : Fmt) (n : Nat)
    (hcode : isDirectLegalOp lt (if isSigned then .fptosi f n else .fptoui f n) = true)
    (args₁ : Tup (Arg (LVar lt V)) [.float f]) (args₂ : Tup (Arg V) [.float f])
    (hargs : ∀ (_ : lt.legalSig [.float f] = [.float f]), HEq (joinArgs lt args₁) args₂)
    {k₁ : Tup (LVar lt V) [.bits n] → Expr V L rs₁} {k₂ : Tup V [.bits n] → Expr V L rs₂}
    (hk : ∀ (xs₁ : Tup (LVar lt V) [.bits n]) (xs₂ : Tup V [.bits n]),
      DirectTupRel lt V xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (legalOp lt ⟨if isSigned then .fptosi f n else .fptoui f n, args₁⟩ k₁)
      (Expr.let_ ⟨if isSigned then .fptosi f n else .fptoui f n, args₂⟩ k₂) := by
  cases isSigned <;> simp only [eq_self, Bool.false_eq_true, ↓reduceIte] at hcode ⊢ <;>
    dsimp only [isDirectLegalOp] at hcode <;> simp only [Bool.and_eq_true] at hcode <;>
    obtain ⟨hn, _, hw⟩ := directBits_parts hcode.2 <;>
    have ha := unary_args_heq rfl hargs <;>
    rcases args₁ with ⟨a₁, ⟨⟩⟩ <;> rcases args₂ with ⟨a₂, ⟨⟩⟩ <;>
    dsimp only [legalOp] <;>
    have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn) <;>
    have hnw : (n == lt.widenWidth n) = true := beq_iff_eq.mpr hw.symm <;>
    (simp only [hn0, Bool.false_eq_true, ↓reduceIte]; try simp only [hnw, ↓reduceIte]) <;>
    (refine expr_let_gen_heq hrs rfl (by simp [hw])
      (by first | exact heq_of_eq1 (OpCode.fptoui f) hw | exact heq_of_eq1 (OpCode.fptosi f) hw)
      (single_tup_heq rfl (tup1_heq rfl ha)) fun xs₁ xs₂ hxs => ?_
     rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
     exact hk _ _ (directTupRel_bits1 hw (tup1_heq (congrArg Ty.bits hw) hxs)))

private theorem legalOp_itofp_direct_heq (lt : LegalTarget)
    {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) (isSigned : Bool) (n : Nat) (f : Fmt)
    (hcode : isDirectLegalOp lt (if isSigned then .sitofp n f else .uitofp n f) = true)
    (args₁ : Tup (Arg (LVar lt V)) [.bits n]) (args₂ : Tup (Arg V) [.bits n])
    (hargs : ∀ (_ : lt.legalSig [.bits n] = [.bits n]), HEq (joinArgs lt args₁) args₂)
    {k₁ : Tup (LVar lt V) [.float f] → Expr V L rs₁} {k₂ : Tup V [.float f] → Expr V L rs₂}
    (hk : ∀ (xs₁ : Tup (LVar lt V) [.float f]) (xs₂ : Tup V [.float f]),
      DirectTupRel lt V xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (legalOp lt ⟨if isSigned then .sitofp n f else .uitofp n f, args₁⟩ k₁)
      (Expr.let_ ⟨if isSigned then .sitofp n f else .uitofp n f, args₂⟩ k₂) := by
  cases isSigned <;> simp only [eq_self, Bool.false_eq_true, ↓reduceIte] at hcode ⊢ <;>
    dsimp only [isDirectLegalOp] at hcode <;> simp only [Bool.and_eq_true] at hcode <;>
    obtain ⟨hn, _, hw⟩ := directBits_parts hcode.2 <;>
    have ht := directScalarTy_spec hcode.2 <;>
    have ha := unary_args_heq ht hargs <;>
    rcases args₁ with ⟨a₁, ⟨⟩⟩ <;> rcases args₂ with ⟨a₂, ⟨⟩⟩ <;>
    dsimp only [legalOp, emitSextToW] <;>
    have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn) <;>
    have hwn : lt.widenWidth n ≤ n := Nat.le_of_eq hw <;>
    (simp only [hn0, Bool.false_eq_true, ↓reduceIte]; try simp only [hwn, Bool.false_or]) <;>
    (refine expr_let_gen_heq hrs (by simp [hw]) rfl
      (by first
        | exact heq_of_eq1 (fun w => OpCode.uitofp w f) hw
        | exact heq_of_eq1 (fun w => OpCode.sitofp w f) hw)
      (single_tup_heq (congrArg Ty.bits hw) (tup1_list_heq ht ha)) fun xs₁ xs₂ hxs => ?_
     rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
     have hreq : r₁ = r₂ := (Prod.mk.inj (eq_of_heq hxs)).1
     subst hreq
     exact hk ((.var r₁, ()), ()) (r₁, ()) (DirectTupRel.single (t := .float f) fun _ => HEq.rfl))

private theorem emitMaskToN_direct_eq {V L rs} {n w : Nat} (hn0 : ¬(n == 0) = true)
    (hwn : w ≤ n) (x : Arg V (.bits w)) (k : Arg V (.bits w) → Expr V L rs) :
    emitMaskToN n w x k = k x := by
  dsimp only [emitMaskToN]
  rw [ite_eq_right hn0, ite_eq_left hwn]

private theorem legalBitsArith_add_direct_eq (lt : LegalTarget) {V L rs} {n : Nat}
    (hn0 : ¬(n == 0) = true) (hwn : lt.widenWidth n ≤ n)
    (a b : Arg V (.bits (lt.widenWidth n))) (k : Arg V (.bits (lt.widenWidth n)) → Expr V L rs) :
    legalBitsArith lt n (.add (.bits n)) a b k =
      .let_ (op2 (.add (.bits (lt.widenWidth n))) a b) fun x => k (.var x.1) := by
  change (if (n == 0) = true then _ else Expr.let_ (op2 (.add (.bits (lt.widenWidth n))) a b)
    fun (r, ()) => emitMaskToN n (lt.widenWidth n) (.var r) k) = _
  rw [ite_eq_right hn0]
  exact congrArg _ (funext fun ⟨r, ⟨⟩⟩ => emitMaskToN_direct_eq hn0 hwn (.var r) k)

private theorem legalBitsArith_sub_direct_eq (lt : LegalTarget) {V L rs} {n : Nat}
    (hn0 : ¬(n == 0) = true) (hwn : lt.widenWidth n ≤ n)
    (a b : Arg V (.bits (lt.widenWidth n))) (k : Arg V (.bits (lt.widenWidth n)) → Expr V L rs) :
    legalBitsArith lt n (.sub (.bits n)) a b k =
      .let_ (op2 (.sub (.bits (lt.widenWidth n))) a b) fun x => k (.var x.1) := by
  change (if (n == 0) = true then _ else Expr.let_ (op2 (.sub (.bits (lt.widenWidth n))) a b)
    fun (r, ()) => emitMaskToN n (lt.widenWidth n) (.var r) k) = _
  rw [ite_eq_right hn0]
  exact congrArg _ (funext fun ⟨r, ⟨⟩⟩ => emitMaskToN_direct_eq hn0 hwn (.var r) k)

private theorem legalBitsArith_mul_direct_eq (lt : LegalTarget) {V L rs} {n : Nat}
    (hn0 : ¬(n == 0) = true) (hwn : lt.widenWidth n ≤ n)
    (a b : Arg V (.bits (lt.widenWidth n))) (k : Arg V (.bits (lt.widenWidth n)) → Expr V L rs) :
    legalBitsArith lt n (.mul (.bits n)) a b k =
      .let_ (op2 (.mul (.bits (lt.widenWidth n))) a b) fun x => k (.var x.1) := by
  change (if (n == 0) = true then _ else Expr.let_ (op2 (.mul (.bits (lt.widenWidth n))) a b)
    fun (r, ()) => emitMaskToN n (lt.widenWidth n) (.var r) k) = _
  rw [ite_eq_right hn0]
  exact congrArg _ (funext fun ⟨r, ⟨⟩⟩ => emitMaskToN_direct_eq hn0 hwn (.var r) k)

private theorem legalBitsArith_and_direct_eq (lt : LegalTarget) {V L rs} {n : Nat}
    (hn0 : ¬(n == 0) = true)
    (a b : Arg V (.bits (lt.widenWidth n))) (k : Arg V (.bits (lt.widenWidth n)) → Expr V L rs) :
    legalBitsArith lt n (.and (.bits n)) a b k =
      .let_ (op2 (.and (.bits (lt.widenWidth n))) a b) fun x => k (.var x.1) := by
  change (if (n == 0) = true then _ else
    Expr.let_ (op2 (.and (.bits (lt.widenWidth n))) a b) fun (r, ()) => k (.var r)) = _
  rw [ite_eq_right hn0]

private theorem legalBitsArith_or_direct_eq (lt : LegalTarget) {V L rs} {n : Nat}
    (hn0 : ¬(n == 0) = true)
    (a b : Arg V (.bits (lt.widenWidth n))) (k : Arg V (.bits (lt.widenWidth n)) → Expr V L rs) :
    legalBitsArith lt n (.or (.bits n)) a b k =
      .let_ (op2 (.or (.bits (lt.widenWidth n))) a b) fun x => k (.var x.1) := by
  change (if (n == 0) = true then _ else
    Expr.let_ (op2 (.or (.bits (lt.widenWidth n))) a b) fun (r, ()) => k (.var r)) = _
  rw [ite_eq_right hn0]

private theorem legalBitsArith_xor_direct_eq (lt : LegalTarget) {V L rs} {n : Nat}
    (hn0 : ¬(n == 0) = true)
    (a b : Arg V (.bits (lt.widenWidth n))) (k : Arg V (.bits (lt.widenWidth n)) → Expr V L rs) :
    legalBitsArith lt n (.xor (.bits n)) a b k =
      .let_ (op2 (.xor (.bits (lt.widenWidth n))) a b) fun x => k (.var x.1) := by
  change (if (n == 0) = true then _ else
    Expr.let_ (op2 (.xor (.bits (lt.widenWidth n))) a b) fun (r, ()) => k (.var r)) = _
  rw [ite_eq_right hn0]

private theorem legalBitsArith_shl_direct_eq (lt : LegalTarget) {V L rs} {n : Nat}
    (hn0 : ¬(n == 0) = true) (hnw : (n == lt.widenWidth n) = true)
    (a b : Arg V (.bits (lt.widenWidth n))) (k : Arg V (.bits (lt.widenWidth n)) → Expr V L rs) :
    legalBitsArith lt n (.shl (.bits n)) a b k =
      .let_ (op2 (.shl (.bits (lt.widenWidth n))) a b) fun x => k (.var x.1) := by
  change (if (n == 0) = true then _ else if (n == lt.widenWidth n) = true then _ else _) = _
  rw [ite_eq_right hn0, ite_eq_left hnw]

private theorem legalBitsArith_lshr_direct_eq (lt : LegalTarget) {V L rs} {n : Nat}
    (hn0 : ¬(n == 0) = true) (hnw : (n == lt.widenWidth n) = true)
    (a b : Arg V (.bits (lt.widenWidth n))) (k : Arg V (.bits (lt.widenWidth n)) → Expr V L rs) :
    legalBitsArith lt n (.lshr (.bits n)) a b k =
      .let_ (op2 (.lshr (.bits (lt.widenWidth n))) a b) fun x => k (.var x.1) := by
  change (if (n == 0) = true then _ else if (n == lt.widenWidth n) = true then _ else _) = _
  rw [ite_eq_right hn0, ite_eq_left hnw]

private theorem legalBitsArith_ashr_direct_eq (lt : LegalTarget) {V L rs} {n : Nat}
    (hn0 : ¬(n == 0) = true) (hnw : (n == lt.widenWidth n) = true)
    (a b : Arg V (.bits (lt.widenWidth n))) (k : Arg V (.bits (lt.widenWidth n)) → Expr V L rs) :
    legalBitsArith lt n (.ashr (.bits n)) a b k =
      .let_ (op2 (.ashr (.bits (lt.widenWidth n))) a b) fun x => k (.var x.1) := by
  change (if (n == 0) = true then _ else if (n == lt.widenWidth n) = true then _ else _) = _
  rw [ite_eq_right hn0, ite_eq_left hnw]

private theorem legalBitsArith_rotl_direct_eq (lt : LegalTarget) {V L rs} {n : Nat}
    (hn0 : ¬(n == 0) = true) (hnw : (n == lt.widenWidth n) = true)
    (a b : Arg V (.bits (lt.widenWidth n))) (k : Arg V (.bits (lt.widenWidth n)) → Expr V L rs) :
    legalBitsArith lt n (.rotl (.bits n)) a b k =
      .let_ (op2 (.rotl (.bits (lt.widenWidth n))) a b) fun x => k (.var x.1) := by
  change (if (n == 0) = true then _ else if (n == lt.widenWidth n) = true then _ else _) = _
  rw [ite_eq_right hn0, ite_eq_left hnw]

private theorem legalBitsArith_rotr_direct_eq (lt : LegalTarget) {V L rs} {n : Nat}
    (hn0 : ¬(n == 0) = true) (hnw : (n == lt.widenWidth n) = true)
    (a b : Arg V (.bits (lt.widenWidth n))) (k : Arg V (.bits (lt.widenWidth n)) → Expr V L rs) :
    legalBitsArith lt n (.rotr (.bits n)) a b k =
      .let_ (op2 (.rotr (.bits (lt.widenWidth n))) a b) fun x => k (.var x.1) := by
  change (if (n == 0) = true then _ else if (n == lt.widenWidth n) = true then _ else _) = _
  rw [ite_eq_right hn0, ite_eq_left hnw]

private theorem castArgBits_heq {V : Ty → Type} {m n : Nat} (h : m = n) (x : Arg V (.bits m)) :
    HEq (castArgBits h x) x := by
  subst h; exact HEq.rfl

private theorem legalOp_direct_heq (lt : LegalTarget) {V : Ty → Type} {L : List Ty → Type}
    {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂) {sig ts : List Ty}
    (code : OpCode sig ts) (hcode : isDirectLegalOp lt code = true)
    (args₁ : Tup (Arg (LVar lt V)) sig) (args₂ : Tup (Arg V) sig)
    (hargs : ∀ (_ : lt.legalSig sig = sig), HEq (joinArgs lt args₁) args₂)
    {k₁ : Tup (LVar lt V) ts → Expr V L rs₁} {k₂ : Tup V ts → Expr V L rs₂}
    (hk : ∀ (xs₁ : Tup (LVar lt V) ts) (xs₂ : Tup V ts),
      DirectTupRel lt V xs₁ xs₂ → HEq (k₁ xs₁) (k₂ xs₂)) :
    HEq (legalOp lt ⟨code, args₁⟩ k₁) (Expr.let_ ⟨code, args₂⟩ k₂) := by
  cases code with
  | copy _ => cases hcode
  | add t | sub t | mul t | shl t | lshr t | ashr t | rotl t | rotr t =>
    cases t with
    | bool | float _ | pair _ _ => cases hcode
    | bits n =>
      dsimp only [isDirectLegalOp] at hcode
      obtain ⟨hn, _, hw⟩ := directBits_parts hcode
      have ht := directScalarTy_spec hcode
      obtain ⟨ha, hb⟩ := binary_args_heq ht ht hargs
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      dsimp only at ha hb
      dsimp only [legalOp]
      erw [legalBinTree_bits]
      have hn0ne : ¬(n == 0) = true := by
        rw [beq_false_ne (Nat.ne_of_gt hn)]; exact Bool.false_ne_true
      have hnw : (n == lt.widenWidth n) = true := beq_iff_eq.mpr hw.symm
      have hwn : lt.widenWidth n ≤ n := Nat.le_of_eq hw
      let go := fun mk => bits2_let_heq lt hrs mk hw
        (tup1_list_heq ht ha) (tup1_list_heq ht hb) hk
      first
      | (erw [legalBitsArith_add_direct_eq lt hn0ne hwn]; exact go (fun w => .add (.bits w)))
      | (erw [legalBitsArith_sub_direct_eq lt hn0ne hwn]; exact go (fun w => .sub (.bits w)))
      | (erw [legalBitsArith_mul_direct_eq lt hn0ne hwn]; exact go (fun w => .mul (.bits w)))
      | (erw [legalBitsArith_shl_direct_eq lt hn0ne hnw]; exact go (fun w => .shl (.bits w)))
      | (erw [legalBitsArith_lshr_direct_eq lt hn0ne hnw]; exact go (fun w => .lshr (.bits w)))
      | (erw [legalBitsArith_ashr_direct_eq lt hn0ne hnw]; exact go (fun w => .ashr (.bits w)))
      | (erw [legalBitsArith_rotl_direct_eq lt hn0ne hnw]; exact go (fun w => .rotl (.bits w)))
      | (erw [legalBitsArith_rotr_direct_eq lt hn0ne hnw]; exact go (fun w => .rotr (.bits w)))
  | neg t =>
    cases t with
    | bool | float _ | pair _ _ => cases hcode
    | bits n =>
      dsimp only [isDirectLegalOp] at hcode
      obtain ⟨hn, _, hw⟩ := directBits_parts hcode
      have ht := directScalarTy_spec hcode
      have ha := unary_args_heq ht hargs
      rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
      dsimp only at ha
      dsimp only [legalOp]
      erw [legalUnaryTree_bits]
      dsimp only [emitMaskToN]
      have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn)
      have hwn : lt.widenWidth n ≤ n := Nat.le_of_eq hw
      simp only [hn0, Bool.false_eq_true, ↓reduceIte, hwn]
      exact bits1_let_heq lt hrs (fun w => OpCode.neg (.bits w)) hw (tup1_list_heq ht ha) hk
  | and t | or t | xor t =>
    cases t with
    | pair _ _ => cases hcode
    | bool =>
      have ha := binary_args_heq rfl rfl hargs
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      dsimp only at ha
      dsimp only [legalOp]; erw [legalBinTree_bool]
      exact single_direct_let_heq hrs (t := .bool) rfl _
        (eq_of_heq (pair_tup_heq rfl rfl (tup1_heq rfl ha.1) (tup1_heq rfl ha.2))) hk
    | bits n =>
      dsimp only [isDirectLegalOp] at hcode
      obtain ⟨hn, _, hw⟩ := directBits_parts hcode
      have ht := directScalarTy_spec hcode
      obtain ⟨ha, hb⟩ := binary_args_heq ht ht hargs
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      dsimp only at ha hb
      dsimp only [legalOp]; erw [legalBinTree_bits]
      have hn0 : ¬(n == 0) = true := by
        rw [beq_false_ne (Nat.ne_of_gt hn)]; exact Bool.false_ne_true
      let go := fun mk => bits2_let_heq lt hrs mk hw
        (tup1_list_heq ht ha) (tup1_list_heq ht hb) hk
      first
      | (erw [legalBitsArith_and_direct_eq lt hn0]; exact go (fun w => .and (.bits w)))
      | (erw [legalBitsArith_or_direct_eq lt hn0]; exact go (fun w => .or (.bits w)))
      | (erw [legalBitsArith_xor_direct_eq lt hn0]; exact go (fun w => .xor (.bits w)))
    | float f =>
      dsimp only [isDirectLegalOp] at hcode; simp only [Bool.and_eq_true] at hcode
      have ha := binary_args_heq rfl rfl hargs
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      dsimp only at ha
      dsimp only [legalOp]; erw [legalBinTree_float]
      dsimp only [legalFloatBit2]
      simp only [hcode.1, ↓reduceIte]
      exact single_direct_let_heq hrs (t := .float f) rfl _
        (eq_of_heq (pair_tup_heq rfl rfl (tup1_heq rfl ha.1) (tup1_heq rfl ha.2))) hk
  | not t =>
    cases t with
    | pair _ _ => cases hcode
    | bool =>
      have ha := unary_args_heq rfl hargs
      rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
      dsimp only at ha
      dsimp only [legalOp]; erw [legalUnaryTree_bool]
      exact single_direct_let_heq hrs (t := .bool) rfl _
        (eq_of_heq (single_tup_heq rfl (tup1_heq rfl ha))) hk
    | bits n =>
      dsimp only [isDirectLegalOp] at hcode
      obtain ⟨hn, _, hw⟩ := directBits_parts hcode
      have ht := directScalarTy_spec hcode
      have ha := unary_args_heq ht hargs
      rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
      dsimp only at ha
      dsimp only [legalOp]; erw [legalUnaryTree_bits]
      have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn)
      have hnw : (n == lt.widenWidth n) = true := beq_iff_eq.mpr hw.symm
      simp only [hn0, Bool.false_eq_true, ↓reduceIte, hnw]
      exact bits1_let_heq lt hrs (fun w => OpCode.not (.bits w)) hw (tup1_list_heq ht ha) hk
    | float f =>
      dsimp only [isDirectLegalOp] at hcode; simp only [Bool.and_eq_true] at hcode
      have ha := unary_args_heq rfl hargs
      rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
      dsimp only at ha
      dsimp only [legalOp]; erw [legalUnaryTree_float]
      simp only [hcode.1, ↓reduceIte]
      exact single_direct_let_heq hrs (t := .float f) rfl _
        (eq_of_heq (single_tup_heq rfl (tup1_heq rfl ha))) hk
  | declassify t =>
    cases t with
    | pair _ _ => cases hcode
    | bool =>
      have ha := unary_args_heq rfl hargs
      rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
      dsimp only at ha; dsimp only [legalOp, legalOpDeclassify]; erw [legalUnaryTree_bool]
      exact single_direct_let_heq hrs (t := .bool) rfl _
        (eq_of_heq (single_tup_heq rfl (tup1_heq rfl ha))) hk
    | bits n =>
      dsimp only [isDirectLegalOp] at hcode
      obtain ⟨_, _, hw⟩ := directBits_parts hcode
      have ht := directScalarTy_spec hcode
      have ha := unary_args_heq ht hargs
      rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
      dsimp only at ha; dsimp only [legalOp, legalOpDeclassify]; erw [legalUnaryTree_bits]
      exact bits1_let_heq lt hrs (fun w => OpCode.declassify (.bits w)) hw (tup1_list_heq ht ha) hk
    | float f =>
      have ha := unary_args_heq rfl hargs
      rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
      dsimp only at ha; dsimp only [legalOp, legalOpDeclassify]; erw [legalUnaryTree_float]
      exact single_direct_let_heq hrs (t := .float f) rfl _
        (eq_of_heq (single_tup_heq rfl (tup1_heq rfl ha))) hk
  | ternlog t imm =>
    cases t with
    | bool | pair _ _ => cases hcode
    | bits n =>
      dsimp only [isDirectLegalOp] at hcode; simp only [Bool.and_eq_true] at hcode
      obtain ⟨hn, _, hw⟩ := directBits_parts hcode.2
      have ht := directScalarTy_spec hcode.2
      obtain ⟨ha, hb, hc⟩ := ternary_args_heq ht ht ht hargs
      rcases args₁ with ⟨a₁, b₁, c₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, c₂, ⟨⟩⟩
      dsimp only at ha hb hc
      dsimp only [legalOp]; erw [legalTernaryTree_bits]
      dsimp only [emitMaskToN]
      have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn)
      have hwn : lt.widenWidth n ≤ n := Nat.le_of_eq hw
      simp only [hn0, Bool.false_eq_true, ↓reduceIte, hcode.1, hwn]
      exact bits3_let_heq lt hrs (fun w => OpCode.ternlog (.bits w) imm) hw
        (tup1_list_heq ht ha) (tup1_list_heq ht hb) (tup1_list_heq ht hc) hk
    | float f =>
      dsimp only [isDirectLegalOp] at hcode; simp only [Bool.and_eq_true] at hcode
      obtain ⟨ha, hb, hc⟩ := ternary_args_heq rfl rfl rfl hargs
      rcases args₁ with ⟨a₁, b₁, c₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, c₂, ⟨⟩⟩
      dsimp only at ha hb hc
      dsimp only [legalOp]; erw [legalTernaryTree_float]
      simp only [hcode.1.1, hcode.1.2, Bool.and_self, ↓reduceIte]
      exact single_direct_let_heq hrs (t := .float f) rfl _
        (eq_of_heq (triple_tup_heq rfl rfl rfl (tup1_heq rfl ha) (tup1_heq rfl hb)
          (tup1_heq rfl hc))) hk
  | fshl n | fshr n =>
    dsimp only [isDirectLegalOp] at hcode
    obtain ⟨hn, _, hw⟩ := directBits_parts hcode
    have ht := directScalarTy_spec hcode
    obtain ⟨ha, hb, hc⟩ := ternary_args_heq ht ht ht hargs
    rcases args₁ with ⟨a₁, b₁, c₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, c₂, ⟨⟩⟩
    dsimp only at ha hb hc
    dsimp only [legalOp]
    have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn)
    have hnw : (n == lt.widenWidth n) = true := beq_iff_eq.mpr hw.symm
    simp only [hn0, Bool.false_eq_true, ↓reduceIte, hnw]
    exact bits3_let_heq lt hrs _ hw
      (tup1_list_heq ht ha) (tup1_list_heq ht hb) (tup1_list_heq ht hc) hk
  | bswap t =>
    cases t with
    | bool | float _ | pair _ _ => cases hcode
    | bits n =>
      dsimp only [isDirectLegalOp] at hcode; simp only [Bool.and_eq_true] at hcode
      obtain ⟨hn, _, hw⟩ := directBits_parts hcode.2
      have ht := directScalarTy_spec hcode.2
      have ha := unary_args_heq ht hargs
      rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
      dsimp only at ha
      dsimp only [legalOp, legalBswapTree]
      erw [legalUnaryTree_bits]
      have hn8_mod : n % 8 = 0 := by simpa [Ty.bswapOk] using hcode.1.2
      have hnb_eq : 8 * (n / 8) = n := by omega
      have hnb0 : (8 * (n / 8) == 0) = false := beq_false_ne (by omega)
      have hnb8 : (8 * (n / 8) == 8) = false := by
        have := hcode.1.1; rw [hnb_eq]; simpa [bne_iff_ne, ne_eq, beq_iff_eq] using this
      have hnw : (n == lt.widenWidth n) = true := beq_iff_eq.mpr hw.symm
      simp only [hnb0, hnb8, Bool.false_eq_true, ↓reduceIte, hnw]
      exact bits1_let_heq lt hrs (fun w => OpCode.bswap (.bits w)) hw (tup1_list_heq ht ha) hk
  | clz n | cls n | rbit n | ctz n =>
    dsimp only [isDirectLegalOp] at hcode
    obtain ⟨hn, _, hw⟩ := directBits_parts hcode
    have ht := directScalarTy_spec hcode
    have ha := unary_args_heq ht hargs
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
    dsimp only at ha
    dsimp only [legalOp]
    have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn)
    have hnw : (n == lt.widenWidth n) = true := beq_iff_eq.mpr hw.symm
    simp only [hn0, Bool.false_eq_true, ↓reduceIte, hnw]
    exact bits1_let_heq lt hrs _ hw (tup1_list_heq ht ha) hk
  | popcnt n =>
    dsimp only [isDirectLegalOp] at hcode
    obtain ⟨hn, _, hw⟩ := directBits_parts hcode
    have ht := directScalarTy_spec hcode
    have ha := unary_args_heq ht hargs
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
    dsimp only at ha
    dsimp only [legalOp]
    have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn)
    simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    exact bits1_let_heq lt hrs _ hw (tup1_list_heq ht ha) hk
  | ofBool n =>
    dsimp only [isDirectLegalOp] at hcode
    obtain ⟨hn, _, hw⟩ := directBits_parts hcode
    have ha := unary_args_heq rfl hargs
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
    dsimp only [legalOp]
    have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn)
    simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    refine expr_let_gen_heq hrs rfl (by simp [hw])
      (heq_of_eq1 OpCode.ofBool hw) (single_tup_heq rfl (tup1_heq rfl ha)) fun xs₁ xs₂ hxs => ?_
    rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
    exact hk _ _ (directTupRel_bits1 hw (tup1_heq (congrArg Ty.bits hw) hxs))
  | addc n => exact legalOp_addcSubb_direct_heq lt hrs true n hcode args₁ args₂ hargs hk
  | subb n => exact legalOp_addcSubb_direct_heq lt hrs false n hcode args₁ args₂ hargs hk
  | umulw n => exact legalOp_mulw_direct_heq lt hrs false n hcode args₁ args₂ hargs hk
  | smulw n => exact legalOp_mulw_direct_heq lt hrs true n hcode args₁ args₂ hargs hk
  | udiv n | sdiv n | urem n | srem n | udiv0 n | sdiv0 n | urem0 n | srem0 n =>
    dsimp only [isDirectLegalOp] at hcode
    obtain ⟨hn, _, hw⟩ := directBits_parts hcode
    have ht := directScalarTy_spec hcode
    obtain ⟨ha, hb⟩ := binary_args_heq ht ht hargs
    rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    dsimp only at ha hb
    dsimp only [legalOp, legalOpUDiv0Rem0, legalOpSDiv0Rem0]
    have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn)
    have hnw : (n == lt.widenWidth n) = true := beq_iff_eq.mpr hw.symm
    simp only [hn0, Bool.false_eq_true, ↓reduceIte, hnw]
    exact bits2_let_heq lt hrs _ hw (tup1_list_heq ht ha) (tup1_list_heq ht hb) hk
  | cmp o t m h =>
    subst h
    cases t with
    | float _ | pair _ _ => cases hcode
    | bool =>
      have hbc : lt.boolCmp = true := hcode
      obtain ⟨ha, hb⟩ := binary_args_heq rfl rfl hargs
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      dsimp only [legalOp]
      erw [legalCmpTree_bool]
      simp only [hbc, ↓reduceIte]
      exact single_direct_let_heq hrs (t := .bool) rfl _
        (eq_of_heq (pair_tup_heq rfl rfl (tup1_heq rfl ha) (tup1_heq rfl hb))) hk
    | bits n =>
      dsimp only [isDirectLegalOp] at hcode
      obtain ⟨hn, _, hw⟩ := directBits_parts hcode
      have ht := directScalarTy_spec hcode
      obtain ⟨ha, hb⟩ := binary_args_heq ht ht hargs
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      dsimp only [legalOp]
      erw [legalCmpTree_bits]
      have hn0 : (n == 0) = false := beq_false_ne (Nat.ne_of_gt hn)
      have hnw : (n == lt.widenWidth n) = true := beq_iff_eq.mpr hw.symm
      simp only [hn0, Bool.false_eq_true, ↓reduceIte, hnw]
      refine expr_let_gen_heq hrs (by simp [hw]) rfl
        (heq_of_eq1 (fun w => OpCode.cmp o (.bits w) .bool rfl) hw)
        (pair_tup_heq (congrArg Ty.bits hw) (congrArg Ty.bits hw)
          (tup1_list_heq ht ha) (tup1_list_heq ht hb))
        fun xs₁ xs₂ hxs => ?_
      rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
      have hreq : r₁ = r₂ := (Prod.mk.inj (eq_of_heq hxs)).1
      subst hreq
      exact hk ((.var r₁, ()), ()) (r₁, ()) (DirectTupRel.single (t := .bool) fun _ => HEq.rfl)
  | select t =>
    cases t with
    | pair _ _ => cases hcode
    | bool =>
      have hbs : lt.boolSelect = true := hcode
      obtain ⟨hc, ha, hb⟩ := ternary_args_heq rfl rfl rfl hargs
      rcases args₁ with ⟨c₁, a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨c₂, a₂, b₂, ⟨⟩⟩
      obtain ⟨c₁', hc1⟩ : ∃ x : Arg V .bool, legalArg lt c₁ = (x, ()) := ⟨_, rfl⟩
      dsimp only [legalOp]; rw [hc1] at hc ⊢; dsimp only; erw [legalSelectTree_bool]
      simp only [hbs, ↓reduceIte]
      exact single_direct_let_heq hrs (t := .bool) rfl _
        (eq_of_heq (triple_tup_heq rfl rfl rfl (tup1_heq rfl hc) (tup1_heq rfl ha)
          (tup1_heq rfl hb))) hk
    | bits n =>
      dsimp only [isDirectLegalOp] at hcode
      obtain ⟨_, _, hw⟩ := directBits_parts hcode
      have ht := directScalarTy_spec hcode
      obtain ⟨hc, ha, hb⟩ := ternary_args_heq rfl ht ht hargs
      rcases args₁ with ⟨c₁, a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨c₂, a₂, b₂, ⟨⟩⟩
      obtain ⟨c₁', hc1⟩ : ∃ x : Arg V .bool, legalArg lt c₁ = (x, ()) := ⟨_, rfl⟩
      dsimp only [legalOp]; rw [hc1] at hc ⊢; dsimp only; erw [legalSelectTree_bits]
      refine expr_let_gen_heq hrs (by simp [hw]) (by simp [hw])
        (heq_of_eq1 (fun w => OpCode.select (.bits w)) hw)
        (triple_tup_heq rfl (congrArg Ty.bits hw) (congrArg Ty.bits hw)
          (tup1_heq rfl hc) (tup1_list_heq ht ha) (tup1_list_heq ht hb))
        fun xs₁ xs₂ hxs => ?_
      rcases xs₁ with ⟨r₁, ⟨⟩⟩; rcases xs₂ with ⟨r₂, ⟨⟩⟩
      exact hk _ _ (directTupRel_bits1 hw (tup1_heq (congrArg Ty.bits hw) hxs))
    | float f =>
      obtain ⟨hc, ha, hb⟩ := ternary_args_heq rfl rfl rfl hargs
      rcases args₁ with ⟨c₁, a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨c₂, a₂, b₂, ⟨⟩⟩
      obtain ⟨c₁', hc1⟩ : ∃ x : Arg V .bool, legalArg lt c₁ = (x, ()) := ⟨_, rfl⟩
      dsimp only [legalOp]; rw [hc1] at hc ⊢; dsimp only; erw [legalSelectTree_float]
      exact single_direct_let_heq hrs (t := .float f) rfl _
        (eq_of_heq (triple_tup_heq rfl rfl rfl (tup1_heq rfl hc) (tup1_heq rfl ha)
          (tup1_heq rfl hb))) hk
  | zext m n => exact legalOp_zext_direct_heq lt hrs m n hcode args₁ args₂ hargs hk
  | sext m n => exact legalOp_sext_direct_heq lt hrs m n hcode args₁ args₂ hargs hk
  | trunc m n => exact legalOp_trunc_direct_heq lt hrs m n hcode args₁ args₂ hargs hk
  | bitcast t u h =>
    dsimp only [isDirectLegalOp] at hcode; simp only [Bool.and_eq_true] at hcode
    have hne : t ≠ u := by
      cases hdec : tyDecEq t u with
      | isTrue _ => simp [hdec] at hcode
      | isFalse hne => exact hne
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
    have ha' : ∀ (_ : lt.legalSig [t] = [t]),
        HEq (legalArg lt a₁) (show Tup (Arg V) [t] from (a₂, ())) := fun hsig =>
      (tupAppend_nil_heq (legalArg lt a₁)).symm.trans (hargs hsig)
    exact legalOp_bitcast_direct_heq lt hrs h hne hcode.1.2 hcode.2 a₁ a₂ ha' hk
  | fadd t | fsub t | fmul t | fdiv t =>
    cases t with
    | bool | bits _ | pair _ _ => cases hcode
    | float f =>
      have ha := binary_args_heq rfl rfl hargs
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      dsimp only [legalOp]
      erw [legalBinTree_float]
      exact single_direct_let_heq hrs (t := .float f) rfl _
        (eq_of_heq (pair_tup_heq rfl rfl (tup1_heq rfl ha.1) (tup1_heq rfl ha.2))) hk
  | ffma t =>
    cases t with
    | bool | bits _ | pair _ _ => cases hcode
    | float f =>
      obtain ⟨ha, hb, hc⟩ := ternary_args_heq rfl rfl rfl hargs
      rcases args₁ with ⟨a₁, b₁, c₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, c₂, ⟨⟩⟩
      dsimp only [legalOp]
      erw [legalTernaryTree_float]
      exact single_direct_let_heq hrs (t := .float f) rfl _
        (eq_of_heq (triple_tup_heq rfl rfl rfl (tup1_heq rfl ha) (tup1_heq rfl hb)
          (tup1_heq rfl hc))) hk
  | fsqrt t | fneg t | fabs t =>
    cases t with
    | bool | bits _ | pair _ _ => cases hcode
    | float f =>
      have ha := unary_args_heq rfl hargs
      rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
      dsimp only [legalOp]
      erw [legalUnaryTree_float]
      exact single_direct_let_heq hrs (t := .float f) rfl _
        (eq_of_heq (single_tup_heq rfl (tup1_heq rfl ha))) hk
  | fcmp o t m h =>
    subst h
    cases t with
    | bool | bits _ | pair _ _ => cases hcode
    | float f =>
      obtain ⟨ha, hb⟩ := binary_args_heq rfl rfl hargs
      rcases args₁ with ⟨a₁, b₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
      dsimp only [legalOp]
      erw [legalFCmpTree_float]
      exact single_direct_let_heq hrs (t := .bool) rfl _
        (eq_of_heq (pair_tup_heq rfl rfl (tup1_heq rfl ha) (tup1_heq rfl hb))) hk
  | fptoui f n => exact legalOp_fptoi_direct_heq lt hrs false f n hcode args₁ args₂ hargs hk
  | fptosi f n => exact legalOp_fptoi_direct_heq lt hrs true f n hcode args₁ args₂ hargs hk
  | uitofp n f => exact legalOp_itofp_direct_heq lt hrs false n f hcode args₁ args₂ hargs hk
  | sitofp n f => exact legalOp_itofp_direct_heq lt hrs true n f hcode args₁ args₂ hargs hk
  | fcvt f g =>
    have ha := unary_args_heq rfl hargs
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
    dsimp only [legalOp]
    exact single_direct_let_heq hrs (t := .float g) rfl _
      (eq_of_heq (single_tup_heq rfl (tup1_heq rfl ha))) hk
  | prefetch h =>
    have h64 : lt.widenWidth 64 = 64 := by dsimp only [isDirectLegalOp] at hcode; simpa using hcode
    have ha := unary_args_heq (by simp [LegalTarget.legalTys, h64]) hargs
    rcases args₁ with ⟨a₁, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
    dsimp only [legalOp, legalOpPrefetch]
    rw [dite_eq_left h64]
    have harg : (castArgBits h64 (legalArg lt a₁).1, ()) = (a₂, ()) := by
      have h1 : HEq (castArgBits h64 (legalArg lt a₁).1) a₂ :=
        (castArgBits_heq h64 _).trans (tup1_heq (by simp [h64]) ha)
      exact congrArg (fun x => (x, ())) (eq_of_heq h1)
    rw [harg]
    have hk' := hk () () DirectTupRel.nil
    cases hrs
    exact heq_of_eq (congrArg (Expr.let_ (Op.mk (.prefetch h) (a₂, ())))
      (funext fun () => eq_of_heq hk'))
  | mkpair _ _ | unpair _ _ | blend _ _ _ | shufd _ _ | shufb _ | alignr _ _ | blendw _ _
  | sha256rnds2 | sha256msg1 | sha256msg2
  | pcmpMask _ _ | vmovemask _ | splat _ _ | insertLane _ _ _
  | extractLane _ _ _ | perm128 _ _ | permd _ _ | vfcvt _ _ => cases hcode

mutual
private theorem legalExpr_denote_heq (lt : LegalTarget) (V : Ty → Type) (L : List Ty → Type)
    (allowTables allowCallInd : Bool) {rs : List Ty} (hrs : lt.legalSig rs = rs) :
    (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs₁ : List ((t : Ty) × LVar lt V t)} → {vs₂ : List ((t : Ty) × V t)} →
    {ls₁ : List ((ts : List Ty) × LLab lt L ts)} → {ls₂ : List ((ts : List Ty) × L ts)} →
    DirectValCtx lt V Γ vs₁ vs₂ → DirectLabCtx lt L Δ ls₁ ls₂ →
    tf.wfCheck Γ Δ = true → tf.isLegalDirect lt allowTables allowCallInd = true →
    HEq (legalExpr lt (denote (LVar lt V) (LLab lt L) tf vs₁ ls₁) allowTables allowCallInd)
        (denote V L tf vs₂ ls₂)
  | .let_ (ts := ts) ⟨code, args⟩ k, Γ, Δ, vs₁, vs₂, ls₁, ls₂, hvs, hls, hwf, hdir => by
    dsimp only [TFlat.wfCheck, TFlat.isLegalDirect] at hwf hdir
    simp only [Bool.and_eq_true] at hwf hdir
    obtain ⟨args₁, args₂, ha1, ha2, hargs⟩ := directValCtx_denoteArgs hvs args hwf.1
    dsimp only [denote]; rw [ha1, ha2]; dsimp only [legalExpr]
    exact legalOp_direct_heq lt hrs code hdir.1 args₁ args₂ hargs fun xs₁ xs₂ hxs =>
      legalExpr_denote_heq lt V L allowTables allowCallInd hrs k (hvs.push hxs) hls hwf.2 hdir.2
  | .roAddr sym k, Γ, Δ, vs₁, vs₂, ls₁, ls₂, hvs, hls, hwf, hdir => by
    dsimp only [TFlat.wfCheck, TFlat.isLegalDirect] at hwf hdir
    simp only [Bool.and_eq_true, beq_iff_eq] at hdir
    dsimp only [denote, legalExpr]
    have h64 : lt.widenWidth 64 = 64 := hdir.1
    simp only [h64, ↓reduceDIte]
    refine expr_roAddr_heq hrs sym fun p₁ p₂ hp => ?_
    subst hp
    refine legalExpr_denote_heq lt V L allowTables allowCallInd hrs k
      (.cons (fun _ => ?_) hvs) hls hwf hdir.2
    exact single_tup_heq (congrArg Ty.bits h64) (castArgBits_heq h64.symm (.var p₁))
  | .fnAddr sym k, Γ, Δ, vs₁, vs₂, ls₁, ls₂, hvs, hls, hwf, hdir => by
    dsimp only [TFlat.wfCheck, TFlat.isLegalDirect] at hwf hdir
    simp only [Bool.and_eq_true, beq_iff_eq] at hdir
    have hall : allowCallInd = true := hdir.1.1
    subst hall
    have h64 : lt.widenWidth 64 = 64 := hdir.1.2
    dsimp only [denote, legalExpr]
    simp only [h64, ↓reduceIte, ↓reduceDIte]
    refine expr_fnAddr_heq hrs sym fun p₁ p₂ hp => ?_
    subst hp
    refine legalExpr_denote_heq lt V L allowTables true hrs k
      (.cons (fun _ => ?_) hvs) hls hwf hdir.2
    exact single_tup_heq (congrArg Ty.bits h64) (castArgBits_heq h64.symm (.var p₁))
  | .load t a k, Γ, Δ, vs₁, vs₂, ls₁, ls₂, hvs, hls, hwf, hdir => by
    dsimp only [TFlat.wfCheck, TFlat.isLegalDirect] at hwf hdir
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf hdir
    obtain ⟨a₁, a₂, ha1, ha2, ha⟩ := directValCtx_denoteArg hvs a hwf.1
    dsimp only [denote]; rw [ha1, ha2]; dsimp only [legalExpr]
    have h64 : lt.widenWidth 64 = 64 := hdir.1.1
    simp only [h64, ↓reduceDIte]
    have hptr : HEq (castArgBits h64 (legalArg lt a₁).1) a₂ := by
      have ht64 : lt.legalTys i64 = [i64] := by simp [LegalTarget.legalTys, h64]
      exact (castArgBits_heq h64 _).trans (tup1_list_heq ht64 (ha ht64))
    have hptr_eq : castArgBits h64 (legalArg lt a₁).1 = a₂ := eq_of_heq hptr
    rw [hptr_eq]
    cases t with
    | pair _ _ => cases hdir.1.2
    | bool =>
      dsimp only [legalLoad]
      refine expr_load_heq hrs rfl rfl fun v₁ v₂ hv => ?_
      cases eq_of_heq hv
      exact legalExpr_denote_heq lt V L allowTables allowCallInd hrs k
        (.cons (fun _ => HEq.rfl) hvs) hls hwf.2 hdir.2
    | float f =>
      dsimp only [legalLoad]
      refine expr_load_heq hrs rfl rfl fun v₁ v₂ hv => ?_
      cases eq_of_heq hv
      exact legalExpr_denote_heq lt V L allowTables allowCallInd hrs k
        (.cons (fun _ => HEq.rfl) hvs) hls hwf.2 hdir.2
    | bits n =>
      obtain ⟨_, _, hw⟩ := directBits_parts hdir.1.2
      have hnw : (n == lt.widenWidth n) = true := beq_iff_eq.mpr hw.symm
      erw [legalLoad_bits]
      simp only [hnw, ↓reduceIte]
      refine expr_load_heq hrs (congrArg Ty.bits hw) rfl fun v₁ v₂ hv => ?_
      refine legalExpr_denote_heq lt V L allowTables allowCallInd hrs k
        (.cons (fun ht' => ?_) hvs) hls hwf.2 hdir.2
      exact single_tup_heq (congrArg Ty.bits hw) (var_bits_heq hw hv)
  | .store (t := t) v a k, Γ, Δ, vs₁, vs₂, ls₁, ls₂, hvs, hls, hwf, hdir => by
    dsimp only [TFlat.wfCheck, TFlat.isLegalDirect] at hwf hdir
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf hdir
    obtain ⟨v₁, v₂, hv1, hv2, hv⟩ := directValCtx_denoteArg hvs v hwf.1.1
    obtain ⟨a₁, a₂, ha1, ha2, ha⟩ := directValCtx_denoteArg hvs a hwf.1.2
    dsimp only [denote]; rw [hv1, ha1, hv2, ha2]; dsimp only [legalExpr]
    have h64 : lt.widenWidth 64 = 64 := hdir.1.1
    simp only [h64, ↓reduceDIte]
    have hptr : castArgBits h64 (legalArg lt a₁).1 = a₂ := by
      have ht64 : lt.legalTys i64 = [i64] := by simp [LegalTarget.legalTys, h64]
      exact eq_of_heq ((castArgBits_heq h64 _).trans (tup1_list_heq ht64 (ha ht64)))
    rw [hptr]
    have hk := legalExpr_denote_heq lt V L allowTables allowCallInd hrs k hvs hls hwf.2 hdir.2
    cases t with
    | pair _ _ => cases hdir.1.2
    | bool =>
      erw [legalStore_bool]
      have hv_heq : (legalArg lt v₁).1 = v₂ := eq_of_heq (tup1_heq rfl (hv rfl))
      rw [hv_heq]; exact expr_store_heq hrs rfl HEq.rfl rfl hk
    | float f =>
      erw [legalStore_float]
      have hv_heq : (legalArg lt v₁).1 = v₂ := eq_of_heq (tup1_heq rfl (hv rfl))
      rw [hv_heq]; exact expr_store_heq hrs rfl HEq.rfl rfl hk
    | bits n =>
      obtain ⟨_, _, hw⟩ := directBits_parts hdir.1.2
      have hnw : (n == lt.widenWidth n) = true := beq_iff_eq.mpr hw.symm
      erw [legalStore_bits]
      simp only [hnw, ↓reduceIte]
      have hlt : lt.legalTys (.bits n) = [.bits n] := directScalarTy_spec hdir.1.2
      have hv_heq : HEq (legalArg lt v₁).1 v₂ := tup1_list_heq hlt (hv hlt)
      exact expr_store_heq hrs (congrArg Ty.bits hw) hv_heq rfl hk
  | .call f (as := as) bs args k _, Γ, Δ, vs₁, vs₂, ls₁, ls₂, hvs, hls, hwf, hdir => by
    dsimp only [TFlat.wfCheck, TFlat.isLegalDirect] at hwf hdir
    simp only [Bool.and_eq_true] at hwf hdir
    obtain ⟨args₁, args₂, ha1, ha2, hargs⟩ := directValCtx_denoteArgs hvs args hwf.1
    have has := directScalarTy_sig_spec hdir.1.1
    have hbs := directScalarTy_sig_spec hdir.1.2
    dsimp only [denote]; rw [ha1, ha2]; dsimp only [legalExpr]
    refine expr_call_heq hrs f has hbs (hargs has) fun xs₁ xs₂ hxs => ?_
    exact legalExpr_denote_heq lt V L allowTables allowCallInd hrs k
      (DirectValCtx.push_splitParams hbs hxs hvs) hls hwf.2 hdir.2
  | .callTable tbl (as := as) bs idx args k, Γ, Δ, vs₁, vs₂, ls₁, ls₂, hvs, hls, hwf, hdir => by
    dsimp only [TFlat.wfCheck, TFlat.isLegalDirect] at hwf hdir
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf hdir
    obtain ⟨idx₁, idx₂, hi1, hi2, hi⟩ := directValCtx_denoteArg hvs idx hwf.1.1
    obtain ⟨args₁, args₂, ha1, ha2, hargs⟩ := directValCtx_denoteArgs hvs args hwf.1.2
    have hall : allowTables = true := hdir.1.1.1.1
    subst hall
    have h32 : lt.widenWidth 32 = 32 := hdir.1.1.1.2
    have has := directScalarTy_sig_spec hdir.1.1.2
    have hbs := directScalarTy_sig_spec hdir.1.2
    dsimp only [denote]; rw [hi1, ha1, hi2, ha2]; dsimp only [legalExpr]
    simp only [h32, ↓reduceIte, ↓reduceDIte]
    have hidx : castArgBits h32 (legalArg lt idx₁).1 = idx₂ := by
      have ht32 : lt.legalTys i32 = [i32] := by simp [LegalTarget.legalTys, h32]
      exact eq_of_heq ((castArgBits_heq h32 _).trans (tup1_list_heq ht32 (hi ht32)))
    refine expr_callTable_heq hrs tbl has hbs hidx (hargs has) fun xs₁ xs₂ hxs => ?_
    exact legalExpr_denote_heq lt V L true allowCallInd hrs k
      (DirectValCtx.push_splitParams hbs hxs hvs) hls hwf.2 hdir.2
  | .callInd fn (as := as) bs args k, Γ, Δ, vs₁, vs₂, ls₁, ls₂, hvs, hls, hwf, hdir => by
    dsimp only [TFlat.wfCheck, TFlat.isLegalDirect] at hwf hdir
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf hdir
    obtain ⟨fn₁, fn₂, hf1, hf2, hfn⟩ := directValCtx_denoteArg hvs fn hwf.1.1
    obtain ⟨args₁, args₂, ha1, ha2, hargs⟩ := directValCtx_denoteArgs hvs args hwf.1.2
    have hall : allowCallInd = true := hdir.1.1.1.1
    subst hall
    have h64 : lt.widenWidth 64 = 64 := hdir.1.1.1.2
    have has := directScalarTy_sig_spec hdir.1.1.2
    have hbs := directScalarTy_sig_spec hdir.1.2
    dsimp only [denote]; rw [hf1, ha1, hf2, ha2]; dsimp only [legalExpr]
    simp only [h64, ↓reduceIte, ↓reduceDIte]
    have hfn' : castArgBits h64 (legalArg lt fn₁).1 = fn₂ := by
      have ht64 : lt.legalTys i64 = [i64] := by simp [LegalTarget.legalTys, h64]
      exact eq_of_heq ((castArgBits_heq h64 _).trans (tup1_list_heq ht64 (hfn ht64)))
    refine expr_callInd_heq hrs has hbs hfn' (hargs has) fun xs₁ xs₂ hxs => ?_
    exact legalExpr_denote_heq lt V L allowTables true hrs k
      (DirectValCtx.push_splitParams hbs hxs hvs) hls hwf.2 hdir.2
  | .stackalloc size align ts body k, Γ, Δ, vs₁, vs₂, ls₁, ls₂, hvs, hls, hwf, hdir => by
    dsimp only [TFlat.wfCheck, TFlat.isLegalDirect] at hwf hdir
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf hdir
    have h64 : lt.widenWidth 64 = 64 := hdir.1.1.1
    have hts := directScalarTy_sig_spec hdir.1.1.2
    dsimp only [denote, legalExpr]
    rw [dite_eq_left h64]
    refine expr_stackalloc_heq hrs size align hts (fun p d₁ d₂ hd => ?_) (fun xs₁ xs₂ hxs => ?_)
    · have hvs' : DirectValCtx lt V (i64 :: Γ)
          (⟨i64, (castArgBits h64.symm (.var p), ())⟩ :: vs₁) (⟨i64, p⟩ :: vs₂) :=
        .cons (fun _ => single_tup_heq (congrArg Ty.bits h64) (castArgBits_heq h64.symm (.var p)))
          hvs
      have hls' : DirectLabCtx lt L [ts] [⟨ts, d₁⟩] [⟨ts, d₂⟩] :=
        .cons (fun _ => hd) .nil
      exact legalExpr_denote_heq lt V L allowTables allowCallInd hrs body hvs' hls' hwf.1 hdir.1.2
    · exact legalExpr_denote_heq lt V L allowTables allowCallInd hrs k
        (DirectValCtx.push_splitParams hts hxs hvs) hls hwf.2 hdir.2
  | .jnz c t e, Γ, Δ, vs₁, vs₂, ls₁, ls₂, hvs, hls, hwf, hdir => by
    dsimp only [TFlat.wfCheck, TFlat.isLegalDirect] at hwf hdir
    simp only [Bool.and_eq_true] at hwf hdir
    obtain ⟨c₁, c₂, hc1, hc2, hc⟩ := directValCtx_denoteArg hvs c hwf.1.1
    dsimp only [denote]; rw [hc1, hc2]; dsimp only [legalExpr]
    have hc_eq : (legalArg lt c₁).1 = c₂ := eq_of_heq (tup1_heq rfl (hc rfl))
    rw [hc_eq]
    exact expr_jnz_heq hrs rfl
      (legalExpr_denote_heq lt V L allowTables allowCallInd hrs t hvs hls hwf.1.2 hdir.1)
      (legalExpr_denote_heq lt V L allowTables allowCallInd hrs e hvs hls hwf.2 hdir.2)
  | .jump (ts := ts) j args, Γ, Δ, vs₁, vs₂, ls₁, ls₂, hvs, hls, hwf, hdir => by
    dsimp only [TFlat.wfCheck, TFlat.isLegalDirect] at hwf hdir
    simp only [Bool.and_eq_true] at hwf
    obtain ⟨l₁, l₂, hl1, hl2, hl⟩ := directLabCtx_lookupL hls j hwf.1
    obtain ⟨args₁, args₂, ha1, ha2, hargs⟩ := directValCtx_denoteArgs hvs args hwf.2
    have hts := directScalarTy_sig_spec hdir
    dsimp only [denote]; rw [hl1, ha1, hl2, ha2]; dsimp only [legalExpr]
    exact expr_jump_heq hrs hts (hl hts) (hargs hts)
  | .ret vs', Γ, _, vs₁, vs₂, _, _, hvs, _, hwf, _ => by
    obtain ⟨args₁, args₂, ha1, ha2, hargs⟩ := directValCtx_denoteArgs hvs vs' hwf
    dsimp only [denote]; rw [ha1, ha2]; dsimp only [legalExpr]
    exact expr_ret_heq hrs (hargs hrs)
  | .exit f (as := as) args, Γ, _, vs₁, vs₂, _, _, hvs, _, hwf, hdir => by
    obtain ⟨args₁, args₂, ha1, ha2, hargs⟩ := directValCtx_denoteArgs hvs args hwf
    have has := directScalarTy_sig_spec hdir
    dsimp only [denote]; rw [ha1, ha2]; dsimp only [legalExpr]
    exact expr_exit_heq hrs f has (hargs has)
  | .hlt, _, _, _, _, _, _, _, _, _, _ => expr_hlt_heq hrs
  | .group (sig := sig) bodies k, Γ, Δ, vs₁, vs₂, ls₁, ls₂, hvs, hls, hwf, hdir => by
    dsimp only [TFlat.wfCheck, TFlat.isLegalDirect] at hwf hdir
    simp only [Bool.and_eq_true] at hwf hdir
    have hsig := directScalarTy_sig_map_spec hdir.1.1
    dsimp only [denote, legalExpr]
    refine expr_group_heq hrs hsig (fun Js₁ Js₂ hJs => ?_) (fun Js₁ Js₂ hJs => ?_)
    · exact legalBlocks_denoteB_heq lt V L allowTables allowCallInd hrs bodies hsig hvs
        (DirectLabCtx.push_tupLiftMap hsig hJs hls) hwf.1 hdir.1.2
    · exact legalExpr_denote_heq lt V L allowTables allowCallInd hrs k hvs
        (DirectLabCtx.push_tupLiftMap hsig hJs hls) hwf.2 hdir.2

private theorem legalBlocks_denoteB_heq (lt : LegalTarget) (V : Ty → Type) (L : List Ty → Type)
    (allowTables allowCallInd : Bool) {rs : List Ty} (hrs : lt.legalSig rs = rs) :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → (hsig : sig.map lt.legalSig = sig) →
    {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs₁ : List ((t : Ty) × LVar lt V t)} → {vs₂ : List ((t : Ty) × V t)} →
    {ls₁ : List ((ts : List Ty) × LLab lt L ts)} → {ls₂ : List ((ts : List Ty) × L ts)} →
    DirectValCtx lt V Γ vs₁ vs₂ → DirectLabCtx lt L Δ ls₁ ls₂ →
    tb.wfCheck Γ Δ = true → tb.isLegalDirect lt allowTables allowCallInd = true →
    HEq (legalBlocks lt (denoteB (LVar lt V) (LLab lt L) tb vs₁ ls₁) allowTables allowCallInd)
        (denoteB V L tb vs₂ ls₂)
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _ => blocks_nil_heq hrs
  | _, .cons (ts := ts) b bs, hsig, Γ, Δ, vs₁, vs₂, ls₁, ls₂, hvs, hls, hwf, hdir => by
    simp only [List.map_cons, List.cons.injEq] at hsig
    dsimp only [TBlocks.wfCheck, TBlocks.isLegalDirect] at hwf hdir
    simp only [Bool.and_eq_true] at hwf hdir
    have hts := hsig.1
    dsimp only [denoteB, legalBlocks]
    refine blocks_cons_heq hrs hts hsig.2 (fun xs₁ xs₂ hxs => ?_) ?_
    · exact legalExpr_denote_heq lt V L allowTables allowCallInd hrs b
        (DirectValCtx.push_splitParams hts hxs hvs) hls hwf.1 hdir.1.2
    · exact legalBlocks_denoteB_heq lt V L allowTables allowCallInd hrs bs hsig.2
        hvs hls hwf.2 hdir.2
end

private theorem levels_heq {α : Type} {a b : List α} (h : a = b) (n : Nat) :
    HEq (Tup.levels a n) (Tup.levels b n) := by
  subst h; exact HEq.rfl

private theorem toTFlat_heq {rs₁ rs₂ : List Ty} (hrs : rs₁ = rs₂)
    {e₁ : Expr K KL rs₁} {e₂ : Expr K KL rs₂} (he : HEq e₁ e₂)
    {nv₁ nv₂ nl₁ nl₂ : Nat} (hnv : nv₁ = nv₂) (hnl : nl₁ = nl₂) :
    HEq (toTFlat e₁ nv₁ nl₁) (toTFlat e₂ nv₂ nl₂) := by
  subst hrs; subst hnv; subst hnl; cases eq_of_heq he; exact HEq.rfl

mutual
private theorem legalTFlatExpr_eq_denote (lt : LegalTarget) (allowTables allowCallInd : Bool)
    {rs : List Ty} :
    (tf : TFlat rs) →
    (vs : List ((t : Ty) × LVar lt K t)) → (ls : List ((ts : List Ty) × LLab lt KL ts)) →
    legalTFlatExpr lt tf vs ls allowTables allowCallInd =
      legalExpr lt (denote (LVar lt K) (LLab lt KL) tf vs ls) allowTables allowCallInd
  | .let_ op k, vs, ls => by
    dsimp only [legalTFlatExpr, denote]
    cases denoteArgs vs op.args with
    | none => rfl
    | some args' =>
      dsimp only [legalExpr]
      exact congrArg (legalOp lt ⟨op.code, args'⟩)
        (funext fun res =>
          legalTFlatExpr_eq_denote lt allowTables allowCallInd k (pushTup res vs) ls)
  | .roAddr sym k, vs, ls => by
    dsimp only [legalTFlatExpr, denote, legalExpr]
    by_cases h64 : lt.widenWidth 64 = 64
    · simp only [h64, ↓reduceDIte]
      exact congrArg (Expr.roAddr sym)
        (funext fun p =>
          legalTFlatExpr_eq_denote lt allowTables allowCallInd k
            (⟨i64, (castArgBits h64.symm (.var p), ())⟩ :: vs) ls)
    · simp only [h64, ↓reduceDIte]
  | .fnAddr sym k, vs, ls => by
    dsimp only [legalTFlatExpr, denote, legalExpr]
    cases allowCallInd with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      by_cases h64 : lt.widenWidth 64 = 64
      · simp only [h64, ↓reduceDIte]
        exact congrArg (Expr.fnAddr sym)
          (funext fun p =>
            legalTFlatExpr_eq_denote lt allowTables true k
              (⟨i64, (castArgBits h64.symm (.var p), ())⟩ :: vs) ls)
      · simp only [h64, ↓reduceDIte]
  | .load t a k, vs, ls => by
    dsimp only [legalTFlatExpr, denote]
    cases denoteArg vs a with
    | none => rfl
    | some a' =>
      dsimp only [legalExpr]
      by_cases h64 : lt.widenWidth 64 = 64
      · simp only [h64, ↓reduceDIte]
        exact congrArg (legalLoad lt t (castArgBits h64 (legalArg lt a').1))
          (funext fun res =>
            legalTFlatExpr_eq_denote lt allowTables allowCallInd k (⟨t, res⟩ :: vs) ls)
      · simp only [h64, ↓reduceDIte]
  | .store v a k, vs, ls => by
    dsimp only [legalTFlatExpr, denote]
    cases denoteArg vs v <;> cases denoteArg vs a <;> try rfl
    dsimp only [legalExpr]
    by_cases h64 : lt.widenWidth 64 = 64
    · simp only [h64, ↓reduceDIte]
      exact congrArg _ (legalTFlatExpr_eq_denote lt allowTables allowCallInd k vs ls)
    · simp only [h64, ↓reduceDIte]
  | .call f bs (hint := h) args k, vs, ls => by
    dsimp only [legalTFlatExpr, denote]
    cases denoteArgs vs args with
    | none => rfl
    | some args' =>
      dsimp only [legalExpr]
      exact congrArg (Expr.call f (joinArgs lt args') · h)
        (funext fun res =>
          legalTFlatExpr_eq_denote lt allowTables allowCallInd k
            (pushTup (splitParams lt bs res) vs) ls)
  | .callTable tbl bs idx args k, vs, ls => by
    dsimp only [legalTFlatExpr, denote]
    cases denoteArg vs idx <;> cases denoteArgs vs args <;> try rfl
    dsimp only [legalExpr]
    cases allowTables with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      by_cases h32 : lt.widenWidth 32 = 32
      · simp only [h32, ↓reduceDIte]
        exact congrArg (Expr.callTable tbl _ _)
          (funext fun res =>
            legalTFlatExpr_eq_denote lt true allowCallInd k
              (pushTup (splitParams lt bs res) vs) ls)
      · simp only [h32, ↓reduceDIte]
  | .callInd fn bs args k, vs, ls => by
    dsimp only [legalTFlatExpr, denote]
    cases denoteArg vs fn <;> cases denoteArgs vs args <;> try rfl
    dsimp only [legalExpr]
    cases allowCallInd with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      by_cases h64 : lt.widenWidth 64 = 64
      · simp only [h64, ↓reduceDIte]
        exact congrArg (Expr.callInd _ _)
          (funext fun res =>
            legalTFlatExpr_eq_denote lt allowTables true k
              (pushTup (splitParams lt bs res) vs) ls)
      · simp only [h64, ↓reduceDIte]
  | .stackalloc size align ts body k, vs, ls => by
    dsimp only [legalTFlatExpr, denote, legalExpr]
    by_cases h64 : lt.widenWidth 64 = 64
    · simp only [h64, ↓reduceDIte]
      congr 1
      · funext p d
        exact legalTFlatExpr_eq_denote lt allowTables allowCallInd body
          (⟨i64, (castArgBits h64.symm (.var p), ())⟩ :: vs) [⟨ts, d⟩]
      · funext res
        exact legalTFlatExpr_eq_denote lt allowTables allowCallInd k
          (pushTup (splitParams lt ts res) vs) ls
    · simp only [h64, ↓reduceDIte]
  | .jnz c t e, vs, ls => by
    dsimp only [legalTFlatExpr, denote]
    cases denoteArg vs c with
    | none => rfl
    | some c' =>
      dsimp only [legalExpr]
      rw [legalTFlatExpr_eq_denote lt allowTables allowCallInd t vs ls,
        legalTFlatExpr_eq_denote lt allowTables allowCallInd e vs ls]
  | .jump (ts := ts) j args, vs, ls => by
    dsimp only [legalTFlatExpr, denote]
    cases lookupL ls ts j <;> cases denoteArgs vs args <;> rfl
  | .ret vs', vs, _ => by
    dsimp only [legalTFlatExpr, denote]
    cases denoteArgs vs vs' <;> rfl
  | .exit _ args, vs, _ => by
    dsimp only [legalTFlatExpr, denote]
    cases denoteArgs vs args <;> rfl
  | .hlt, _, _ => rfl
  | .group (sig := sig) bodies k, vs, ls => by
    dsimp only [legalTFlatExpr, denote, legalExpr]
    exact congr
      (congrArg Expr.group (funext fun Js =>
        legalTFlatBlocks_eq_denoteB lt allowTables allowCallInd bodies vs
          (pushTup (tupLiftMap lt.legalSig KL Js) ls)))
      (funext fun Js =>
        legalTFlatExpr_eq_denote lt allowTables allowCallInd k vs
          (pushTup (tupLiftMap lt.legalSig KL Js) ls))

private theorem legalTFlatBlocks_eq_denoteB (lt : LegalTarget) (allowTables allowCallInd : Bool)
    {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    (vs : List ((t : Ty) × LVar lt K t)) → (ls : List ((ts : List Ty) × LLab lt KL ts)) →
    legalTFlatBlocks lt tb vs ls allowTables allowCallInd =
      legalBlocks lt (denoteB (LVar lt K) (LLab lt KL) tb vs ls) allowTables allowCallInd
  | _, .nil, _, _ => rfl
  | _, .cons (ts := ts) b bs, vs, ls => by
    dsimp only [legalTFlatBlocks, denoteB, legalBlocks]
    exact congr
      (congrArg Blocks.cons (funext fun xs =>
        legalTFlatExpr_eq_denote lt allowTables allowCallInd b
          (pushTup (splitParams lt ts xs) vs) ls))
      (legalTFlatBlocks_eq_denoteB lt allowTables allowCallInd bs vs ls)
end

/-- `legalFlatGeneral` coincides identically with `reifyFunc (Func.legal lt (denoteFunc tf))`. -/
private theorem legalFlatGeneral_eq (lt : LegalTarget) {as rs : List Ty} (tf : TFlat rs)
    (allowTables : Bool := false) (allowCallInd : Bool := false) :
    legalFlatGeneral lt (as := as) tf allowTables allowCallInd =
      reifyFunc (Func.legal lt (denoteFunc (as := as) tf) allowTables allowCallInd) := by
  dsimp only [legalFlatGeneral, reifyFunc, Func.legal, denoteFunc]
  rw [legalTFlatExpr_eq_denote]

/-- Table-aware kernel simulation: `legalFlatTables lt tf =
reifyFunc (Func.legal lt (denoteFunc tf) true)` whenever `tf` passes `wfCheck`. -/
public theorem legalFlatTables_eq (lt : LegalTarget) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    legalFlatTables lt (as := as) tf =
      reifyFunc (Func.legal lt (denoteFunc (as := as) tf) true) := by
  dsimp only [legalFlatTables]
  cases ha : listTyDecEq (lt.legalSig as) as with
  | isFalse _ => exact legalFlatGeneral_eq lt tf true false
  | isTrue has =>
    cases hr : listTyDecEq (lt.legalSig rs) rs with
    | isFalse _ => exact legalFlatGeneral_eq lt tf true false
    | isTrue hrs =>
      cases hd : tf.isLegalDirect lt true false with
      | false => exact legalFlatGeneral_eq lt tf true false
      | true =>
        have hBody := legalExpr_denote_heq lt K KL true false hrs tf
          (DirectValCtx.push_splitParams has (levels_heq has 0) .nil) .nil hwf hd
        have hFlat : HEq (reifyFunc (Func.legal lt (denoteFunc (as := as) tf) true))
            (reifyFunc (denoteFunc (as := as) tf)) :=
          toTFlat_heq hrs hBody (congrArg List.length has) rfl
        rw [reifyFunc_denoteFunc_eq (as := as) tf hwf] at hFlat
        exact eq_of_heq ((cast_heq (congrArg TFlat hrs.symm) tf).trans hFlat.symm)

/-- Exact kernel simulation: `legalFlat lt tf = reifyFunc (Func.legal lt (denoteFunc tf))`
whenever `tf` passes `wfCheck` (`std3` axioms only). -/
public theorem legalFlat_eq (lt : LegalTarget) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    legalFlat lt (as := as) tf = reifyFunc (Func.legal lt (denoteFunc (as := as) tf)) := by
  dsimp only [legalFlat]
  cases ha : listTyDecEq (lt.legalSig as) as with
  | isFalse _ => exact legalFlatGeneral_eq lt tf false false
  | isTrue has =>
    cases hr : listTyDecEq (lt.legalSig rs) rs with
    | isFalse _ => exact legalFlatGeneral_eq lt tf false false
    | isTrue hrs =>
      cases hd : tf.isLegalDirect lt false false with
      | false => exact legalFlatGeneral_eq lt tf false false
      | true =>
        have hBody := legalExpr_denote_heq lt K KL false false hrs tf
          (DirectValCtx.push_splitParams has (levels_heq has 0) .nil) .nil hwf hd
        have hFlat : HEq (reifyFunc (Func.legal lt (denoteFunc (as := as) tf)))
            (reifyFunc (denoteFunc (as := as) tf)) :=
          toTFlat_heq hrs hBody (congrArg List.length has) rfl
        rw [reifyFunc_denoteFunc_eq (as := as) tf hwf] at hFlat
        exact eq_of_heq ((cast_heq (congrArg TFlat hrs.symm) tf).trans hFlat.symm)

end LeanQbe.T
