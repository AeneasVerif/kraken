/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.DerHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `asym_check_der_name`

Proves `asym_check_der_name_wp` against `asymCheckDerNameSpec ro` (exact X.509 `Name` =
`SEQUENCE OF RelativeDistinguishedName` validation matching `checkDerName`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem bv8_and1f_eq_iff (b : UInt8) :
    (BitVec.setWidth 32 b.toBitVec &&& 31#32 == 31#32) = ((b &&& 0x1f) == 0x1f) := by
  have hall : ∀ x : BitVec 8, (BitVec.setWidth 32 x &&& 31#32 == 31#32) = ((x &&& 31#8) == 31#8) :=
    by decide
  exact hall b.toBitVec

private theorem checkRdnAux_unfold_ne_nil {bs : List UInt8} (hne : bs ≠ []) :
    checkRdnAux bs.length bs =
      match derGetTlv bs 0x30 with
      | none => false
      | some (atv, rest) =>
        match derGetTlv atv 0x06 with
        | none => false
        | some (oid, atv1) =>
          if oid.isEmpty || decide (atv1.length < 2) then false
          else
            let vtag := atv1.getD 0 0
            if (vtag &&& 0x1f) == 0x1f then false
            else match derGetTlv atv1 vtag with
            | some (_, []) => checkRdnAux rest.length rest
            | _ => false := by
  rcases bs with _ | ⟨b0, tl⟩
  · exact absurd rfl hne
  · simp only [List.length_cons, checkRdnAux, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    cases h1 : derGetTlv (b0 :: tl) 0x30 with
    | none => rfl
    | some p1 =>
      rcases p1 with ⟨atv, rest⟩
      obtain ⟨hhdr, hsum, _, _⟩ := derGetTlv_some_slice h1
      dsimp only
      cases derGetTlv atv 0x06 with
      | none => rfl
      | some p2 =>
        rcases p2 with ⟨oid, atv1⟩; dsimp only; split
        · rfl
        · split
          · rfl
          · cases derGetTlv atv1 (atv1.getD 0 0) with
            | none => rfl
            | some p3 =>
              rcases p3 with ⟨_, r3⟩; cases r3 with
              | cons _ _ => rfl
              | nil =>
                exact checkRdnAux_fuel_indep tl.length rest.length rest
                  (by have hbl : (b0 :: tl).length = tl.length + 1 := rfl; omega) (Nat.le_refl _)

private theorem checkDerNameAux_unfold_ne_nil {bs : List UInt8} (hne : bs ≠ []) :
    checkDerNameAux bs.length bs =
      match derGetTlv bs 0x31 with
      | none => false
      | some (rdn, rest) =>
        if rdn.isEmpty || !checkRdnAux rdn.length rdn then false
        else checkDerNameAux rest.length rest := by
  rcases bs with _ | ⟨b0, tl⟩
  · exact absurd rfl hne
  · simp only [List.length_cons, checkDerNameAux, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    cases h1 : derGetTlv (b0 :: tl) 0x31 with
    | none => rfl
    | some p1 =>
      rcases p1 with ⟨rdn, rest⟩
      obtain ⟨hhdr, hsum, _, _⟩ := derGetTlv_some_slice h1
      dsimp only; split
      · rfl
      · exact checkDerNameAux_fuel_indep tl.length rest.length rest
          (by have hbl : (b0 :: tl).length = tl.length + 1 := rfl; omega) (Nat.le_refl _)

private theorem mem_inter_ro_of_sub {ro : RoState} {mBig mSmall : Mem 64}
    (hsub : ∀ k, k ∈ mSmall → k ∈ mBig) (hBig : mBig.inter ro.mem = ∅) :
    mSmall.inter ro.mem = ∅ :=
  mem_inter_empty_iff.mpr fun k hk hr => mem_inter_empty_iff.mp hBig k (hsub k hk) hr

private theorem sep_eq_sub_dom {A B : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hA : ∀ a1 a2, A a1 → A a2 → ∀ k, k ∈ a1 ↔ k ∈ a2)
    (h1 : A m1) (h2 : (A ⋆ B) m2) : ∀ k, k ∈ m1 → k ∈ m2 := by
  obtain ⟨ma, mb, hu, _, ha, _⟩ := sep_iff.mp h2
  intro k hk; rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
  exact Or.inl ((hA m1 ma h1 ha k).mp hk)

/-- Canonical FrameCalc V2.9 WP proof for `asym_check_der_name`. -/
public theorem asym_check_der_name_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro)) :
    ∀ a m Q X, asymCheckDerNameSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_check_der_name_body a m Q X := by
  rintro ⟨namePtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_check_der_name_body
  dsimp only [asymCheckDerNameSpec] at hspec
  by_cases hp0 : namePtr = 0#64
  · subst hp0; rw [ite_eq_left rfl] at hspec; exact wpRoInd_jnz_eq0_zero hspec
  refine wpRoInd_jnz_eq0_ne hp0 ?_
  rw [ite_eq_right hp0] at hspec
  obtain ⟨cbs, R, hmCbs, hBody⟩ := hspec
  refine wpRoInd_sa_cbs_copy hmCbs fun pName m1 hmName hDisj1 hNull1 dName hdName => ?_
  have hRetName : ∀ (rc : BitVec 32) (c : CBS) (mOut : Mem 64),
      (Eq (c.At pName) ⋆ Eq m) mOut → Q (rc, ()) m → dName (rc, ()) mOut := fun rc c mOut hSep hq =>
    hdName (rc, ()) mOut (Eq m) (by have r := cbs_At_to_region hSep; fperm r) fun _ heq =>
      heq ▸ hq
  by_cases hl0 : cbs.len = 0#64
  · rw [ite_eq_left hl0] at hBody
    refine wpRoInd_loop_group (fun _ () ml => ml = m1) (fun J _ () ml _ hml => by
      subst ml
      dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64]
      refine ⟨cbs.len, load_cbs_len_ro hmName, ?_⟩
      rw [hl0]; exact ⟨fun ht => absurd ht (by decide), fun _ => hRetName 1#32 cbs m1 hmName hBody⟩)
      fun J hJ => hJ 0 () m1 rfl
  rw [ite_eq_right hl0] at hBody
  by_cases hd0 : cbs.data = 0#64
  · rw [ite_eq_left hd0] at hBody
    have hGt0 : (0#64 : BitVec 64).ult cbs.len = true := by
      simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
      exact Nat.pos_of_ne_zero fun hz => hl0 (BitVec.eq_of_toNat_eq hz)
    refine wpRoInd_loop_group (fun _ () ml => ml = m1) (fun J _ () ml _ hml => by
      subst ml
      dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64]
      refine ⟨cbs.len, load_cbs_len_ro hmName, ?_⟩
      refine ⟨fun _ => ?_, fun hf => absurd (hGt0.symm.trans hf) (by decide)⟩
      refine wpRoInd_sa_cbs_zero hmName fun pRdn m2 hm2 _ _ dRdn hdRdn => ?_
      refine ⟨fun r m' => r.1 = 0#32 ∧ m' = m2, _, hDer _ m2 _ _ ?_, ?_, fun _ _ _ _ h => h⟩
      · dsimp only [bsslDerGetTlvSpec, vals, Arg.val]
        by_cases hnp : pName = 0#64 ∨ pRdn = 0#64
        · rw [ite_eq_left hnp]; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right hnp]
          refine ⟨cbs, region pRdn 16 ⋆ Eq m, by fperm hm2, ?_⟩
          rw [ite_eq_left hd0]; exact ⟨rfl, rfl⟩
      · rintro ⟨rc, ⟨⟩⟩ m' ⟨hr, _⟩; subst hr; subst m'
        refine wpRoInd_jnz_ne0_0 ?_
        refine hdRdn (1000#32, 0#32, ()) m2 (Eq (cbs.At pName) ⋆ Eq m) (by fperm hm2)
          fun m3 hm3 => ?_
        dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits,
          i32]
        exact ⟨fun ht => absurd ht (by decide), fun _ => hRetName 0#32 cbs m3 hm3 hBody⟩)
      fun J hJ => hJ 0 () m1 rfl
  rw [ite_eq_right hd0] at hBody
  obtain ⟨hNull, bs, hbsLen, hNoWrap, hbsM, hQ⟩ := hBody
  obtain ⟨hNull1, hpNameNe⟩ := hNull1 hNull
  have hFb1 : X509FrameBytesReadable ro m1 (Eq m) cbs.data bs :=
    hbsM.elim (fun hram => Or.inl fun _ e => e ▸ hram) (fun ⟨hdm, hro⟩ => Or.inr ⟨hDisj1 hdm, hro⟩)
  let OuterInv : Nat → Tup Val [] → Mem 64 → Prop := fun n () ml =>
    ∃ (cN : CBS) (bN : List UInt8),
      bN.length = n ∧ bN.length = cN.len.toNat ∧ cN.data ≠ 0#64 ∧
      cN.data.toNat + bN.length < 2 ^ 64 ∧ (Eq (cN.At pName) ⋆ Eq m) ml ∧
      X509FrameBytesReadable ro ml (Eq m) cN.data bN ∧ x509NullReserved ro ml ∧
      checkDerNameAux bN.length bN = checkDerName bs
  refine wpRoInd_loop_group OuterInv ?_ fun J hJ =>
    hJ bs.length () m1 ⟨cbs, bs, rfl, hbsLen, hd0, hNoWrap, hmName, hFb1, hNull1, rfl⟩
  intro J n () ml ih ⟨cN, bN, hbNlen, hcNlen, hcNdNe, hcNwrap, hmL, hFbL, hNullL, hCheckN⟩
  dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
    CmpOp.evalBits, i64]
  refine ⟨cN.len, load_cbs_len_ro hmL, ?_⟩
  by_cases hN0 : bN.length = 0
  · have hnil : bN = [] := List.eq_nil_of_length_eq_zero hN0; subst hnil
    have hcl0 : cN.len = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hcNlen.symm)
    rw [hcl0]; refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    have hT : checkDerName bs = true := by rw [← hCheckN]; rfl
    rw [hT] at hQ; simp only [↓reduceIte] at hQ
    exact hRetName 1#32 cN ml hmL hQ
  have hNne : bN ≠ [] := fun h => hN0 (by simp [h])
  have hGt0 : (0#64 : BitVec 64).ult cN.len = true := by
    simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]; omega
  refine ⟨fun _ => ?_, fun hf => absurd (hGt0.symm.trans hf) (by decide)⟩
  refine wpRoInd_sa_cbs_zero hmL fun pRdn m2 hm2 hDisj2 hNull2 dRdn hdRdn => ?_
  obtain ⟨hNull2', hpRdnNe⟩ := hNull2 hNullL
  have hFb2 : X509FrameBytesReadable ro m2 (Eq m) cN.data bN :=
    frameBytesReadable_ro_inter hFbL hDisj2
  have hRet0Rdn : ∀ (cN' : CBS) (mOut : Mem 64),
      (Eq (cN'.At pName) ⋆ region pRdn 16 ⋆ Eq m) mOut → checkDerName bs = false →
      dRdn (1000#32, 0#32, ()) mOut := fun cN' mOut hmO hF => by
    rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
    refine hdRdn (1000#32, 0#32, ()) mOut (Eq (cN'.At pName) ⋆ Eq m) (by fperm hmO) fun m3 hm3 => ?_
    dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
    exact ⟨fun ht => absurd ht (by decide), fun _ => hRetName 0#32 cN' m3 hm3 hQ⟩
  refine wpRoInd_call_der_u32_jnz hDer hpNameNe hpRdnNe hcNdNe hcNlen
    (by fperm hm2) hFb2 ?_ ?_
  · intro hNone
    have hF : checkDerName bs = false := by
      rw [← hCheckN, checkDerNameAux_unfold_ne_nil hNne]
      have h31 : derGetTlv bN 0x31 = none := hNone
      rw [h31]
    exact hRet0Rdn cN m2 (by fperm hm2) hF
  · intro rdnBs remBs m3 hD31 hhdr31 hsum31 _ _ hm3 hdom3 hFbRem hFbRdn
    let hdr31 := bN.length - (rdnBs.length + remBs.length)
    let cN' : CBS := { data := cN.data + BitVec.ofNat 64 hdr31 + BitVec.ofNat 64 rdnBs.length,
                       len := BitVec.ofNat 64 remBs.length }
    let cRdn0 : CBS := { data := cN.data + BitVec.ofNat 64 hdr31,
                         len := BitVec.ofNat 64 rdnBs.length }
    have hNull3 : x509NullReserved ro m3 := nullReserved_of_same_dom hdom3 hNull2'
    have hRdnFit : rdnBs.length < 2 ^ 64 := by omega
    have hRemFit : remBs.length < 2 ^ 64 := by omega
    have hRdnLen : rdnBs.length = cRdn0.len.toNat := by
      simp [cRdn0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRdnFit]
    have hRemLen : remBs.length = cN'.len.toNat := by
      simp [cN', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemFit]
    have hRdnNe : cRdn0.data ≠ 0#64 := ptr_add_ne_zero hcNdNe hcNwrap (by omega)
    have hRdnWrap : cRdn0.data.toNat + rdnBs.length < 2 ^ 64 := ptr_add_no_wrap hcNwrap (by omega)
    have hRemDataEq : cN'.data = cN.data + BitVec.ofNat 64 (hdr31 + rdnBs.length) := by
      dsimp only [cN']; rw [BitVec.ofNat_add, BitVec.add_assoc]
    have hRemNe : cN'.data ≠ 0#64 := hRemDataEq ▸ ptr_add_ne_zero hcNdNe hcNwrap (by omega)
    have hRemWrap : cN'.data.toNat + remBs.length < 2 ^ 64 :=
      hRemDataEq ▸ ptr_add_no_wrap hcNwrap (by omega)
    have hUnf : checkDerNameAux bN.length bN =
        if rdnBs.isEmpty || !checkRdnAux rdnBs.length rdnBs then false
        else checkDerNameAux remBs.length remBs := by
      rw [checkDerNameAux_unfold_ne_nil hNne]
      have h31 : derGetTlv bN 0x31 = some (rdnBs, remBs) := hD31
      rw [h31]
    refine ⟨cRdn0.len, load_cbs_len_ro (p := pRdn) (by fperm hm3), ?_⟩
    by_cases hRdn0 : rdnBs.length = 0
    · have hnilR : rdnBs = [] := List.eq_nil_of_length_eq_zero hRdn0
      have hEq0 : (cRdn0.len == 0#64) = true := by simp [cRdn0, hRdn0]
      have hF : checkDerName bs = false := by rw [← hCheckN, hUnf, hnilR]; rfl
      refine ⟨fun _ => hRet0Rdn cN' m3
        (by have r := cbs_At_to_region (p := pRdn) (by fperm hm3); fperm r) hF,
        fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
    have hEq0F : (cRdn0.len == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; rw [← hRdnLen] at this; exact hRdn0 this
    refine ⟨fun ht => absurd (hEq0F.symm.trans ht) (by decide), fun _ => ?_⟩
    let InnerInv : Nat → Tup Val [] → Mem 64 → Prop := fun k () mI =>
      ∃ (cR : CBS) (bR : List UInt8),
        bR.length = k ∧ bR.length = cR.len.toNat ∧ cR.data ≠ 0#64 ∧
        cR.data.toNat + bR.length < 2 ^ 64 ∧
        (Eq (cN'.At pName) ⋆ Eq (cR.At pRdn) ⋆ Eq m) mI ∧
        X509FrameBytesReadable ro mI (Eq m) cR.data bR ∧
        X509FrameBytesReadable ro mI (Eq m) cN'.data remBs ∧
        x509NullReserved ro mI ∧
        checkRdnAux bR.length bR = checkRdnAux rdnBs.length rdnBs
    refine wpRoInd_loop_group InnerInv ?_ fun Ji hJi =>
      hJi rdnBs.length () m3 ⟨cRdn0, rdnBs, rfl, hRdnLen, hRdnNe, hRdnWrap, hm3,
        hFbRdn, hFbRem, hNull3, rfl⟩
    intro Ji k () mI ihI ⟨cR, bR, hbRlen, hcRlen, hcRdNe, hcRwrap, hmI, hFbR, hFbRemI, hNullI,
      hCheckR⟩
    dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
      CmpOp.evalBits, i64]
    refine ⟨cR.len, load_cbs_len_ro (p := pRdn) (by fperm hmI), ?_⟩
    by_cases hR0 : bR.length = 0
    · have hnilB : bR = [] := List.eq_nil_of_length_eq_zero hR0; subst hnilB
      have hcl0 : cR.len = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hcRlen.symm)
      rw [hcl0]; refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      have hRdnOk : checkRdnAux rdnBs.length rdnBs = true := by rw [← hCheckR]; rfl
      have hCheckRem : checkDerNameAux remBs.length remBs = checkDerName bs := by
        rw [← hCheckN, hUnf, hRdnOk, show rdnBs.isEmpty = false by
          rcases rdnBs with _ | _
          · exact absurd rfl hRdn0
          · rfl]
        rfl
      have hmIR := cbs_At_to_region (p := pRdn) (by fperm hmI)
      refine hdRdn (0#32, 0#32, ()) mI (Eq (cN'.At pName) ⋆ Eq m) (by fperm hmIR)
        fun mNext hmNext => ?_
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i32]
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      have hSubDom : ∀ a, a ∈ mNext → a ∈ mI :=
        sep_eq_sub_dom (same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
          (fun _ _ e1 e2 _ => by subst e1; subst e2; rfl)) hmNext (by fperm hmIR)
      have hNullNext : x509NullReserved ro mNext :=
        nullReserved_of_sep_eq hNull (by fperm hmNext : (Eq m ⋆ Eq (cN'.At pName)) mNext)
      have hFbRemNext : X509FrameBytesReadable ro mNext (Eq m) cN'.data remBs :=
        frameBytesReadable_ro_inter hFbRemI (mem_inter_ro_of_sub hSubDom)
      exact ih remBs.length () mNext (by omega)
        ⟨cN', remBs, rfl, hRemLen, hRemNe, hRemWrap, hmNext, hFbRemNext, hNullNext, hCheckRem⟩
    have hRne : bR ≠ [] := fun h => hR0 (by simp [h])
    have hRgt0 : (0#64 : BitVec 64).ult cR.len = true := by
      simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]; omega
    refine ⟨fun _ => ?_, fun hf => absurd (hRgt0.symm.trans hf) (by decide)⟩
    refine wpRoInd_sa_cbs_zero hmI fun pAtv _ hmA hDisjA hNullA dAtv hdAtv => ?_
    obtain ⟨hNullA', hpAtvNe⟩ := hNullA hNullI
    refine wpRoInd_sa_cbs_zero hmA fun pOid _ hmO hDisjO hNullO dOid hdOid => ?_
    obtain ⟨hNullO', hpOidNe⟩ := hNullO hNullA'
    refine wpRoInd_sa_cbs_zero hmO fun pVal mV hmV hDisjV hNullV dVal hdVal => ?_
    obtain ⟨hNullV', hpValNe⟩ := hNullV hNullO'
    have hFbRV : X509FrameBytesReadable ro mV (Eq m) cR.data bR :=
      frameBytesReadable_ro_inter (frameBytesReadable_ro_inter
        (frameBytesReadable_ro_inter hFbR hDisjA) hDisjO) hDisjV
    have hFbRemV : X509FrameBytesReadable ro mV (Eq m) cN'.data remBs :=
      frameBytesReadable_ro_inter (frameBytesReadable_ro_inter
        (frameBytesReadable_ro_inter hFbRemI hDisjA) hDisjO) hDisjV
    have hFailV : ∀ (cR' : CBS) (mOut : Mem 64),
        (Eq (cN'.At pName) ⋆ Eq (cR'.At pRdn) ⋆ region pAtv 16 ⋆ region pOid 16 ⋆
          region pVal 16 ⋆ Eq m) mOut → checkRdnAux bR.length bR = false →
        dVal (1000#32, 0#32, ()) mOut := fun cR' mOut hmO hFR => by
      have hF : checkDerName bs = false := by
        rw [← hCheckN, hUnf, ← hCheckR, hFR]; simp
      refine hdVal (1000#32, 0#32, ()) mOut _ (by fperm hmO) fun mO1 hO1 => ?_
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i32]
      refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      refine hdOid (1000#32, 0#32, ()) mO1 _ (by fperm hO1) fun mO2 hO2 => ?_
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i32]
      refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      refine hdAtv (1000#32, 0#32, ()) mO2 _ (by fperm hO2) fun mO3 hO3 => ?_
      dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i32]
      refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      exact hRet0Rdn cN' mO3 (by have r := cbs_At_to_region (p := pRdn) (by fperm hO3); fperm r) hF
    -- 1) `bssl_der_get_tlv(&rdn, 0x30, &atv)`
    refine wpRoInd_call_der_u32_jnz hDer hpRdnNe hpAtvNe hcRdNe hcRlen
      (by fperm hmV) (frameBytesReadable_weaken_R hFbRV
        (fun _ hmr => ⟨Eq (cN'.At pName) ⋆ region pOid 16 ⋆ region pVal 16, by fperm hmr⟩)) ?_ ?_
    · intro hNone
      have hFR : checkRdnAux bR.length bR = false := by
        rw [checkRdnAux_unfold_ne_nil hRne]; have h30 : derGetTlv bR 0x30 = none := hNone; rw [h30]
      exact hFailV cR mV (by fperm hmV) hFR
    · intro atvBs restR m4 hD30 hhdr30 hsum30 _ _ hm4 hdom4 hFbRestR hFbAtv
      let hdr30 := bR.length - (atvBs.length + restR.length)
      let cR' : CBS := { data := cR.data + BitVec.ofNat 64 hdr30 + BitVec.ofNat 64 atvBs.length,
                         len := BitVec.ofNat 64 restR.length }
      let cAtv0 : CBS := { data := cR.data + BitVec.ofNat 64 hdr30,
                           len := BitVec.ofNat 64 atvBs.length }
      have hNull4 : x509NullReserved ro m4 := nullReserved_of_same_dom hdom4 hNullV'
      have hAtvLen : atvBs.length = cAtv0.len.toNat := by
        simp [cAtv0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : atvBs.length < 2 ^ 64)]
      have hRestRLen : restR.length = cR'.len.toNat := by
        simp [cR', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : restR.length < 2 ^ 64)]
      have hAtvNe : cAtv0.data ≠ 0#64 := ptr_add_ne_zero hcRdNe hcRwrap (by omega)
      have hAtvWrap : cAtv0.data.toNat + atvBs.length < 2 ^ 64 := ptr_add_no_wrap hcRwrap (by omega)
      have hRestRData : cR'.data = cR.data + BitVec.ofNat 64 (hdr30 + atvBs.length) := by
        dsimp only [cR']; rw [BitVec.ofNat_add, BitVec.add_assoc]
      have hRestRNe : cR'.data ≠ 0#64 := hRestRData ▸ ptr_add_ne_zero hcRdNe hcRwrap (by omega)
      have hRestRWrap : cR'.data.toNat + restR.length < 2 ^ 64 :=
        hRestRData ▸ ptr_add_no_wrap hcRwrap (by omega)
      have hFbAtvM : X509FrameBytesReadable ro m4 (Eq m) cAtv0.data atvBs := by
        have h := frameBytesReadable_slice (frameBytesReadable_ro_inter hFbRV
          (mem_inter_ro_of_same_dom hdom4)) (off := hdr30) (len := atvBs.length)
          (by omega) (by omega)
        have hv := (derGetTlv_some_slice hD30).2.2.1; exact hv.symm ▸ h
      have hFbRestRM : X509FrameBytesReadable ro m4 (Eq m) cR'.data restR := by
        have h := frameBytesReadable_slice (frameBytesReadable_ro_inter hFbRV
          (mem_inter_ro_of_same_dom hdom4)) (off := hdr30 + atvBs.length) (len := restR.length)
          (by omega) (by omega)
        have hr := (derGetTlv_some_slice hD30).2.2.2
        rw [List.take_of_length_le (by simp [List.length_drop]; omega), ← hRestRData] at h
        exact hr.symm ▸ h
      have hFbRem4 : X509FrameBytesReadable ro m4 (Eq m) cN'.data remBs :=
        frameBytesReadable_ro_inter hFbRemV (mem_inter_ro_of_same_dom hdom4)
      -- 2) `bssl_der_get_tlv(&atv, 0x06, &oid)`
      refine wpRoInd_call_der_u32_jnz hDer hpAtvNe hpOidNe hAtvNe hAtvLen
        (by fperm hm4) (frameBytesReadable_weaken_R hFbAtvM
          (fun _ hmr => ⟨Eq (cN'.At pName) ⋆ Eq (cR'.At pRdn) ⋆ region pVal 16, by fperm hmr⟩))
        ?_ ?_
      · intro hNone
        have hFR : checkRdnAux bR.length bR = false := by
          rw [checkRdnAux_unfold_ne_nil hRne]
          have h30 : derGetTlv bR 0x30 = some (atvBs, restR) := hD30
          have h06 : derGetTlv atvBs 0x06 = none := hNone
          rw [h30]; dsimp only; rw [h06]
        exact hFailV cR' m4 (by have r := cbs_At_to_region (p := pAtv) (by fperm hm4); fperm r) hFR
      · intro oidBs atv1 m5 hD06 hhdr06 hsum06 _ _ hm5 hdom5 _ _
        let hdr06 := atvBs.length - (oidBs.length + atv1.length)
        let cAtv1 : CBS :=
          { data := cAtv0.data + BitVec.ofNat 64 hdr06 + BitVec.ofNat 64 oidBs.length,
            len := BitVec.ofNat 64 atv1.length }
        let cOid : CBS := { data := cAtv0.data + BitVec.ofNat 64 hdr06,
                            len := BitVec.ofNat 64 oidBs.length }
        have hAtv1Len : atv1.length = cAtv1.len.toNat := by
          simp [cAtv1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : atv1.length < 2 ^ 64)]
        have hAtv1Data : cAtv1.data = cAtv0.data + BitVec.ofNat 64 (hdr06 + oidBs.length) := by
          dsimp only [cAtv1]; rw [BitVec.ofNat_add, BitVec.add_assoc]
        have hAtv1Ne : cAtv1.data ≠ 0#64 := hAtv1Data ▸ ptr_add_ne_zero hAtvNe hAtvWrap (by omega)
        have hFbAtv1M : X509FrameBytesReadable ro m5 (Eq m) cAtv1.data atv1 := by
          have h := frameBytesReadable_slice (frameBytesReadable_ro_inter hFbAtvM
            (mem_inter_ro_of_same_dom hdom5)) (off := hdr06 + oidBs.length) (len := atv1.length)
            (by omega) (by omega)
          have hr := (derGetTlv_some_slice hD06).2.2.2
          rw [List.take_of_length_le (by simp [List.length_drop]; omega), ← hAtv1Data] at h
          exact hr.symm ▸ h
        have hFail5 : checkRdnAux bR.length bR = false → dVal (1000#32, 0#32, ()) m5 := fun hFR =>
          hFailV cR' m5 (by
            have r1 := cbs_At_to_region (p := pAtv) (by fperm hm5)
            have r2 := cbs_At_to_region (p := pOid) (by fperm r1); fperm r2) hFR
        refine ⟨cOid.len, load_cbs_len_ro (p := pOid) (by fperm hm5), ?_⟩
        by_cases hOid0 : oidBs.length = 0
        · have hnilO : oidBs = [] := List.eq_nil_of_length_eq_zero hOid0
          have hEq0 : (cOid.len == 0#64) = true := by simp [cOid, hOid0]
          have hFR : checkRdnAux bR.length bR = false := by
            rw [checkRdnAux_unfold_ne_nil hRne]
            have h30 : derGetTlv bR 0x30 = some (atvBs, restR) := hD30
            have h06 : derGetTlv atvBs 0x06 = some (oidBs, atv1) := hD06
            rw [h30]; dsimp only; rw [h06, hnilO]; rfl
          exact ⟨fun _ => hFail5 hFR, fun hf => absurd (hEq0.symm.trans hf) (by decide)⟩
        have hOidNe0 : (cOid.len == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
          rw [show cOid.len.toNat = oidBs.length by
            simp [cOid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oidBs.length < 2 ^ 64)]]
            at this
          exact hOid0 this
        have hOidNE : oidBs.isEmpty = false := by
          rcases oidBs with _ | _
          · exact absurd rfl hOid0
          · rfl
        refine ⟨fun ht => absurd (hOidNe0.symm.trans ht) (by decide), fun _ => ?_⟩
        refine ⟨cAtv1.len, load_cbs_len_ro (p := pAtv) (by fperm hm5), ?_⟩
        by_cases hAtvLt2 : atv1.length < 2
        · have hUlt2 : cAtv1.len.ult 2#64 = true := by
            simp only [BitVec.ult, show (2#64 : BitVec 64).toNat = 2 from rfl, decide_eq_true_eq]
            omega
          have hFR : checkRdnAux bR.length bR = false := by
            rw [checkRdnAux_unfold_ne_nil hRne]
            have h30 : derGetTlv bR 0x30 = some (atvBs, restR) := hD30
            have h06 : derGetTlv atvBs 0x06 = some (oidBs, atv1) := hD06
            rw [h30]; dsimp only; rw [h06]; simp [hAtvLt2]
          exact ⟨fun _ => hFail5 hFR, fun hf => absurd (hUlt2.symm.trans hf) (by decide)⟩
        have hUlt2F : cAtv1.len.ult 2#64 = false := by
          simp only [BitVec.ult, show (2#64 : BitVec 64).toNat = 2 from rfl,
            decide_eq_false_iff_not]; omega
        refine ⟨fun ht => absurd (hUlt2F.symm.trans ht) (by decide), fun _ => ?_⟩
        refine ⟨cAtv1.data, load_cbs_data_ro (p := pAtv) (by fperm hm5), ?_⟩
        have hAtv1Pos : 0 < atv1.length := by omega
        have hAtv1Br : BytesReadable ro m5 cAtv1.data atv1 :=
          bytesReadable_of_frame (by fperm hm5 : (_ ⋆ Eq m) m5) hFbAtv1M
        have hLdTag := load_byte_of_bytesReadable hAtv1Br hAtv1Pos (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLdTag
        let vtag : UInt8 := atv1[0]'hAtv1Pos
        have hvtagGet : atv1.getD 0 0 = vtag := by
          simp [vtag, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hAtv1Pos]
        refine ⟨vtag.toBitVec, by
          dsimp only [Arg.val, lift2, i64]
          rw [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero, BitVec.add_zero]
          exact hLdTag, ?_⟩
        change ((BitVec.setWidth 32 vtag.toBitVec &&& 31#32 == 31#32) = true → _) ∧
          ((BitVec.setWidth 32 vtag.toBitVec &&& 31#32 == 31#32) = false → _)
        rw [bv8_and1f_eq_iff vtag]
        by_cases hHigh : (vtag &&& 0x1f) = 0x1f
        · have hEq1f : ((vtag &&& 0x1f) == 0x1f) = true := beq_iff_eq.mpr hHigh
          have hFR : checkRdnAux bR.length bR = false := by
            rw [checkRdnAux_unfold_ne_nil hRne,
              show derGetTlv bR 0x30 = some (atvBs, restR) from hD30]
            dsimp only; rw [show derGetTlv atvBs 0x06 = some (oidBs, atv1) from hD06]
            dsimp only; rw [hOidNE, hvtagGet, hEq1f]; simp [hAtvLt2]
          exact ⟨fun _ => hFail5 hFR, fun hf => absurd (hEq1f.symm.trans hf) (by decide)⟩
        have hNe1f : ((vtag &&& 0x1f) == 0x1f) = false := beq_eq_false_iff_ne.mpr hHigh
        refine ⟨fun ht => absurd (hNe1f.symm.trans ht) (by decide), fun _ => ?_⟩
        have hRdnAfterVt : checkRdnAux bR.length bR =
            (match derGetTlv atv1 vtag with
             | some (_, []) => checkRdnAux restR.length restR | _ => false) := by
          rw [checkRdnAux_unfold_ne_nil hRne,
            show derGetTlv bR 0x30 = some (atvBs, restR) from hD30]
          dsimp only; rw [show derGetTlv atvBs 0x06 = some (oidBs, atv1) from hD06]
          dsimp only; rw [hOidNE, hvtagGet, hNe1f]
          simp only [hAtvLt2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        -- 3) `bssl_der_get_tlv(&atv, vtag, &val)`
        refine wpRoInd_call_der_get_tlv (tagArg := Arg.var vtag.toBitVec) hDer hpAtvNe hpValNe
          hAtv1Ne hAtv1Len (by fperm hm5)
          (frameBytesReadable_weaken_R hFbAtv1M
            (fun _ hmr => ⟨Eq (cN'.At pName) ⋆ Eq (cR'.At pRdn) ⋆ Eq (cOid.At pOid), by fperm hmr⟩))
          ?_ ?_
        · intro hNone
          exact wpRoInd_jnz_ne0_0 (hFail5 (by
            rw [hRdnAfterVt, show derGetTlv atv1 vtag = none from hNone]))
        · intro valBs atv2 m6 hDvt _ _ _ _ hm6 hdom6 _ _
          let hdrVt := atv1.length - (valBs.length + atv2.length)
          let cAtv2 : CBS :=
            { data := cAtv1.data + BitVec.ofNat 64 hdrVt + BitVec.ofNat 64 valBs.length,
              len := BitVec.ofNat 64 atv2.length }
          refine wpRoInd_jnz_ne0_1 ?_
          dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
            CmpOp.evalBits, i64]
          refine ⟨cAtv2.len, load_cbs_len_ro (p := pAtv) (by fperm hm6), ?_⟩
          cases atv2 with
          | cons a0 ar =>
            have hNe0 : (cAtv2.len != 0#64) = true := by
              rw [bne_iff_ne]; intro heq
              have hlt : (a0 :: ar).length < 2 ^ 64 := by
                have := (derGetTlv_some_slice hDvt).2.1; omega
              have h0 := congrArg BitVec.toNat heq
              simp only [cAtv2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h0; simp at h0
            have hFR : checkRdnAux bR.length bR = false := by
              rw [hRdnAfterVt, show derGetTlv atv1 vtag = some (valBs, a0 :: ar) from hDvt]
            refine ⟨fun _ => hFailV cR' m6 (by
              have r1 := cbs_At_to_region (p := pAtv) (by fperm hm6)
              have r2 := cbs_At_to_region (p := pOid) (by fperm r1)
              have r3 := cbs_At_to_region (p := pVal) (by fperm r2); fperm r3) hFR,
              fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
          | nil =>
            have hEq0 : (cAtv2.len != 0#64) = false := by simp [cAtv2]
            refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
            have hStepR : checkRdnAux restR.length restR = checkRdnAux rdnBs.length rdnBs := by
              rw [← hCheckR, hRdnAfterVt,
                show derGetTlv atv1 vtag = some (valBs, []) from hDvt]
            have hm6R : (Eq (cN'.At pName) ⋆ Eq (cR'.At pRdn) ⋆ region pAtv 16 ⋆ region pOid 16 ⋆
                region pVal 16 ⋆ Eq m) m6 := by
              have r1 := cbs_At_to_region (p := pAtv) (by fperm hm6)
              have r2 := cbs_At_to_region (p := pOid) (by fperm r1)
              have r3 := cbs_At_to_region (p := pVal) (by fperm r2); fperm r3
            have hFbRestR6 : X509FrameBytesReadable ro m6 (Eq m) cR'.data restR :=
              frameBytesReadable_ro_inter (frameBytesReadable_ro_inter hFbRestRM
                (mem_inter_ro_of_same_dom hdom5)) (mem_inter_ro_of_same_dom hdom6)
            have hFbRem6 : X509FrameBytesReadable ro m6 (Eq m) cN'.data remBs :=
              frameBytesReadable_ro_inter (frameBytesReadable_ro_inter hFbRem4
                (mem_inter_ro_of_same_dom hdom5)) (mem_inter_ro_of_same_dom hdom6)
            refine hdVal (0#32, 0#32, ()) m6 _ (by fperm hm6R) fun m7 h7 => ?_
            dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
              CmpOp.evalBits, i32]
            refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
            refine hdOid (0#32, 0#32, ()) m7 _ (by fperm h7) fun m8 h8 => ?_
            dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
              CmpOp.evalBits, i32]
            refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
            refine hdAtv (0#32, 0#32, ()) m8 _ (by fperm h8) fun m9 h9 => ?_
            dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
              CmpOp.evalBits, i32]
            refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
            have hSub9 : ∀ a, a ∈ m9 → a ∈ m6 :=
              sep_eq_sub_dom (A := Eq (cN'.At pName) ⋆ (Eq (cR'.At pRdn) ⋆ Eq m))
                (B := region pAtv 16 ⋆ region pOid 16 ⋆ region pVal 16)
                (same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
                  (same_dom_sep_2 (fun _ _ => cbs_At_same_dom)
                    (fun _ _ e1 e2 _ => by subst e1; subst e2; rfl)))
                (by fperm h9) (by fperm hm6R)
            have hNull9 : x509NullReserved ro m9 :=
              nullReserved_of_sep_eq hNull (by fperm h9 : (Eq m ⋆ _) m9)
            exact ihI restR.length () m9 (by omega)
              ⟨cR', restR, rfl, hRestRLen, hRestRNe, hRestRWrap, by fperm h9,
                frameBytesReadable_ro_inter hFbRestR6 (mem_inter_ro_of_sub hSub9),
                frameBytesReadable_ro_inter hFbRem6 (mem_inter_ro_of_sub hSub9),
                hNull9, hStepR⟩

#assert_std3 asym_check_der_name_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
