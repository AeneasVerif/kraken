/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_from_limbs
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_copy
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proof for `bn_nat_from_limbs` (`Runtime.Proofs.BigNum.bn_nat_from_limbs`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem trimLenLoop_last_nz (xs : List (BitVec 64)) (n : Nat) :
    0 < trimLenLoop xs n → xs[trimLenLoop xs n - 1]! ≠ 0#64 := by
  induction n with
  | zero => simp [trimLenLoop]
  | succ k ih =>
    intro hpos
    unfold trimLenLoop at hpos ⊢
    split at hpos <;> split
    · exact ih hpos
    · contradiction
    · contradiction
    · rename_i hne _; simpa using hne

private theorem nat_from_limbs_mpz (Γ : Env)
    (hNatAlloc : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (rt buf n : BitVec 64) (st : RtC0State) (bufXs : List (BitVec 64))
    (objs : List LcnfObj) (R : Mem 64 → Prop) (Q : Post [Ty.bits 64]) (X : XPost) (m : Mem 64)
    (hnLen : n.toNat ≤ bufXs.length) (hnMax : n.toNat ≤ mpzMaxLimbs) (hb48 : st.Bounded48)
    (htnPos : 0 < trimLenLoop bufXs n.toNat)
    (hBig : 2 ^ 63 ≤ limbsVal (List.take n.toNat bufXs))
    (hfree : st.hasFree (16 + 8 * trimLenLoop bufXs n.toNat) ∨
      16 + 8 * trimLenLoop bufXs n.toNat ≤ st.rem)
    (hm : (rtC0Inv rt st ⋆ array64 buf bufXs ⋆ lcnfHeap objs ⋆ R) m)
    (hQ : ∀ (p : BitVec 64) (st' : RtC0State) (objs' : List LcnfObj) (m' : Mem 64),
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      natRep p (limbsVal (List.take n.toNat bufXs)) objs' →
      (limbsVal (List.take n.toNat bufXs) < 2 ^ 63 → objs' = objs) →
      (2 ^ 63 ≤ limbsVal (List.take n.toNat bufXs) →
        ∃ newObj, newObj.addr = p ∧
          mpzNatCanon newObj (limbsVal (List.take n.toNat bufXs)) ∧ objs' = newObj :: objs) →
      (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap objs' ⋆ R) m' → Q (p, PUnit.unit) m') :
    wp Γ Q X
      ((Blocks.cons (ts := []) (rs := [Ty.bits 64])
            (fun (_ : Tup Val []) =>
              Expr.call (as := [Ty.bits 64, Ty.bits 64]) (bs := [Ty.bits 64])
                "lcnf_nat_alloc"
                (Arg.var rt, Arg.var (BitVec.ofNat 64 (trimLenLoop bufXs n.toNat)), PUnit.unit)
                fun (p_3 : Tup Val [Ty.bits 64]) =>
                Expr.let_
                  { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                    args := (Arg.var p_3.fst, Arg.imm 16, PUnit.unit) } fun p_4 =>
                  Expr.call (as := [Ty.bits 64, Ty.bits 64, Ty.bits 64]) (bs := [])
                    "bn_copy"
                    (Arg.var p_4.fst, Arg.var buf,
                      Arg.var (BitVec.ofNat 64 (trimLenLoop bufXs n.toNat)), PUnit.unit)
                    fun _ => Expr.ret (Arg.var p_3.fst, PUnit.unit))
            Blocks.nil).get
        Member.here PUnit.unit) m := by
  let tn := trimLenLoop bufXs n.toNat
  have htnLeN : tn ≤ n.toNat := trimLenLoop_le bufXs n.toNat
  have htnLeBuf : tn ≤ bufXs.length := Nat.le_trans htnLeN hnLen
  have htnLeMax : tn ≤ mpzMaxLimbs := Nat.le_trans htnLeN hnMax
  have htnLt64 : tn < 2 ^ 64 := Nat.lt_of_le_of_lt htnLeN n.isLt
  have htnMod : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64]
  have hmax1 : max 1 tn = tn := Nat.max_eq_right htnPos
  sym =>
    ftactic => simp only [Blocks.get]
    fcall hNatAlloc
    · ftactic =>
        rename_i p st' m' hwf hpEven hMeta hRem hb48'
        let allocObj : LcnfObj := {
          addr := p, rc := 1#32,
          csSz := if 16 + 8 * max 1 (BitVec.ofNat 64 tn).toNat < 65536 then
            16 + 8 * max 1 (BitVec.ofNat 64 tn).toNat else 0,
          other := 0, tag := mpzTag,
          cap := max 1 (BitVec.ofNat 64 tn).toNat,
          arrSize := max 1 (BitVec.ofNat 64 tn).toNat,
          limbs := List.replicate (max 1 (BitVec.ofNat 64 tn).toNat) 0#64
        }
        replace hm : (rtC0Inv rt st' ⋆ cell64 p allocObj.header ⋆
            cell64 (p + 8#64) allocObj.mpzMeta ⋆ array64 (p + 16#64) allocObj.limbs ⋆
            array64 buf bufXs ⋆ lcnfHeap objs ⋆ R) m' := by
          have hmPre : (lcnfObjMem allocObj ⋆
              (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap objs ⋆ R)) m' := by
            framecalc using hm
          have hmL := lcnfObjMem_mpz_elim (o := allocObj) rfl hmPre
          framecalc using hmL
      fsteps
      fcall hCopy
      ftactic =>
        rename_i mCopy
        let newLimbs := List.take tn bufXs
        let newObj : LcnfObj := {
          addr := p, rc := allocObj.rc, csSz := allocObj.csSz, other := 0, tag := mpzTag,
          cap := tn, arrSize := tn, limbs := newLimbs
        }
        have hNewLen : newLimbs.length = tn := by simp [newLimbs, htnLeBuf]
        have hLimbsEq : List.take tn bufXs ++ List.drop tn allocObj.limbs = newLimbs := by
          have hdl : List.drop tn allocObj.limbs = [] :=
            List.drop_eq_nil_of_le (by simp [allocObj, htnMod, hmax1])
          simp [hdl, newLimbs]
        have hNewWf : newObj.Wf := mpz_wf_of_limbs hwf rfl rfl rfl rfl rfl
          (by dsimp [newObj]; decide)
          (by dsimp [newObj, allocObj]; rw [htnMod, hmax1])
          (by dsimp [newObj, allocObj]; rw [htnMod, hmax1]) hNewLen
        have hLastNz : newObj.limbs.getLast! ≠ 0#64 := by
          have hne : newLimbs ≠ [] := by
            intro he; have := congrArg List.length he; simp [hNewLen] at this; omega
          rw [list_getLast!_eq_getLast _ hne]
          have hidx : tn - 1 < newLimbs.length := by omega
          have hgl : newLimbs.getLast hne = newLimbs[tn - 1] := by
            rw [List.getLast_eq_getElem]
            congr 1; simp [hNewLen]
          change newLimbs.getLast hne ≠ 0#64
          rw [hgl, show newLimbs[tn - 1] = bufXs[tn - 1]! by
            simp only [newLimbs, List.getElem_take]
            exact (getElem!_pos bufXs (tn - 1) (by omega)).symm]
          exact trimLenLoop_last_nz bufXs n.toNat htnPos
        have hValEq : limbsVal newObj.limbs = limbsVal (List.take n.toNat bufXs) :=
          limbsVal_trimLenLoop bufXs n.toNat hnLen
        have hCanon : mpzNatCanon newObj (limbsVal (List.take n.toNat bufXs)) :=
          ⟨hNewWf, rfl, rfl, hNewLen.symm, hNewLen ▸ htnPos, hNewLen ▸ htnLeMax,
            hLastNz, hValEq, hBig⟩
        have hNotLt : ¬ limbsVal (List.take n.toNat bufXs) < 2 ^ 63 := by omega
        have hNatRep : natRep p (limbsVal (List.take n.toNat bufXs)) (newObj :: objs) := by
          simp only [natRep, hNotLt, ↓reduceIte]
          exact ⟨hpEven, newObj, List.mem_cons_self, rfl, hCanon⟩
        have hmOut :
            (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap (newObj :: objs) ⋆ R) mCopy := by
          have hhEq : newObj.header = allocObj.header := by
            simp only [LcnfObj.header, newObj, allocObj]
          have hmEq : newObj.mpzMeta = allocObj.mpzMeta := by
            simp only [LcnfObj.mpzMeta, newObj, allocObj, htnMod, hmax1]
          have hmObj : (lcnfObjMem newObj ⋆
              (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap objs ⋆ R)) mCopy := by
            apply lcnfObjMem_mpz_intro (o := newObj) rfl
            rw [hhEq, hmEq]
            change (cell64 p allocObj.header ⋆ cell64 (p + 8#64) allocObj.mpzMeta ⋆
              array64 (p + 16#64) newLimbs ⋆ _) mCopy
            rw [← hLimbsEq, ← htnMod]
            framecalc using hm
          rw [lcnfHeap_cons_eq]
          framecalc using hmObj
        exact hQ p st' (newObj :: objs) mCopy hMeta hRem hb48' hNatRep
          (fun hlt => absurd hlt hNotLt)
          (fun _ => ⟨newObj, rfl, hCanon, rfl⟩) hmOut

/-- `Γ`-parametric WP soundness proof for `bn_nat_from_limbs` against `bnNatFromLimbsSpec`. -/
public theorem bn_nat_from_limbs_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hNatAlloc : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, bnNatFromLimbsSpec xs m Q X → Func.wp Γ bn_nat_from_limbs.body xs m Q X := by
  rintro ⟨rt, buf, n, ⟨⟩⟩ m Q X ⟨st, bufXs, objs, R, hnLen, hnMax, hb48, hfree, hm, hQ⟩
  dsimp only [Func.wp, bn_nat_from_limbs, bn_nat_from_limbs_body]
  let tn := trimLenLoop bufXs n.toNat
  have htnLeN : tn ≤ n.toNat := trimLenLoop_le bufXs n.toNat
  have htnLt64 : tn < 2 ^ 64 := Nat.lt_of_le_of_lt htnLeN n.isLt
  have htnMod : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64]
  sym =>
    fcall hTrim
    · fsteps_nogrp
      · fsteps
        ftactic =>
          have htzBit : BitVec.ofNat 64 tn = 0#64 := by assumption
          have htz : tn = 0 := by
            have := congrArg BitVec.toNat htzBit
            rwa [htnMod] at this
          have hVal0 : limbsVal (List.take n.toNat bufXs) = 0 := by
            rw [← limbsVal_trimLenLoop bufXs n.toNat hnLen,
              show trimLenLoop bufXs n.toNat = 0 from htz]
            rfl
          have hNatRep : natRep 1#64 (limbsVal (List.take n.toNat bufXs)) objs := by
            rw [hVal0]; simp only [natRep, show (0 : Nat) < 2 ^ 63 by decide, ↓reduceIte]
          exact hQ 1#64 st objs m (by simp [RtC0State.PreservesMeta]) (Nat.le_refl _) hb48 hNatRep
            (fun _ => rfl) (fun h => by omega) hm
      · fstep
        fsteps_nogrp
        · ftactic =>
            rename_i htnNz htn1Bit
            have htn1 : tn = 1 := by
              have := congrArg BitVec.toNat htn1Bit
              rwa [htnMod] at this
            have hpow63 : (1#64).toNat * 2 ^ (63 : Nat) % 2 ^ 64 = 2 ^ 63 := by decide
            have hlt63 : bufXs[0 / 8].toNat < 2 ^ 63 := hpow63 ▸ hc
            have h1LeBuf : 1 ≤ bufXs.length := htn1 ▸ Nat.le_trans htnLeN hnLen
            have hGet : ∃ x0 xs, bufXs = x0 :: xs := match hxs : bufXs with
              | [] => absurd h1LeBuf (by simp [hxs])
              | x0 :: xs => ⟨x0, xs, rfl⟩
            rcases hGet with ⟨x0, xs, hcons⟩
            have hx0 : bufXs[0 / 8] = x0 := by subst hcons; simp
            have hltX0 : x0.toNat < 2 ^ 63 := hx0 ▸ hlt63
            have hValEq : limbsVal (List.take n.toNat bufXs) = x0.toNat := by
              rw [← limbsVal_trimLenLoop bufXs n.toNat hnLen,
                show trimLenLoop bufXs n.toNat = 1 from htn1, hcons]
              simp [limbsVal]
            have hValLt : limbsVal (List.take n.toNat bufXs) < 2 ^ 63 := hValEq ▸ hltX0
            have hSmall : (x0 <<< 1 ||| 1#64) =
                BitVec.ofNat 64 (2 * limbsVal (List.take n.toNat bufXs) + 1) := by
              rw [hValEq]
              exact bv64_ofNat_small_enc hltX0
            have hNatRep : natRep (x0 <<< 1 ||| 1#64)
                (limbsVal (List.take n.toNat bufXs)) objs := by
              simp only [natRep, hValLt, ↓reduceIte]
              exact hSmall
            rw [hx0]
            change Q (x0 <<< 1 ||| 1#64, PUnit.unit) m
            exact hQ _ st objs m (by simp [RtC0State.PreservesMeta])
              (Nat.le_refl _) hb48 hNatRep (fun _ => rfl)
              (fun h => absurd h (Nat.not_le_of_lt hValLt)) hm
        · ftactic =>
            rename_i htnNz htn1Bit
            have htn1 : tn = 1 := by
              have := congrArg BitVec.toNat htn1Bit
              rwa [htnMod] at this
            have hpow63 : (1#64).toNat * 2 ^ (63 : Nat) % 2 ^ 64 = 2 ^ 63 := by decide
            have hnlt63 : ¬ bufXs[0 / 8].toNat < 2 ^ 63 := fun h => hc (hpow63.symm ▸ h)
            have h1LeBuf : 1 ≤ bufXs.length := htn1 ▸ Nat.le_trans htnLeN hnLen
            have hValEq : limbsVal (List.take n.toNat bufXs) = bufXs[0 / 8].toNat := by
              rw [← limbsVal_trimLenLoop bufXs n.toNat hnLen,
                show trimLenLoop bufXs n.toNat = 1 from htn1]
              rcases bufXs with _ | ⟨x0, _⟩
              · exact absurd h1LeBuf (by decide)
              · simp [limbsVal]
            have hBig : 2 ^ 63 ≤ limbsVal (List.take n.toNat bufXs) := by omega
            exact nat_from_limbs_mpz Γ hNatAlloc hCopy rt buf n st bufXs objs R Q X m
              hnLen hnMax hb48 (by omega) hBig (hfree hBig) hm hQ
        · ftactic =>
            rename_i htnNz
            have htnPos : 0 < tn := Nat.pos_of_ne_zero fun h =>
              htnNz (by change BitVec.ofNat 64 tn = 0#64; rw [h])
            have htnNe1N : tn ≠ 1 := fun h =>
              hc (by change BitVec.ofNat 64 tn = 1#64; rw [h])
            have h2Le : 2 ≤ tn := by omega
            have hValGe : 2 ^ 64 ≤ limbsVal (List.take n.toNat bufXs) := by
              rw [← limbsVal_trimLenLoop bufXs n.toNat hnLen]
              exact limbsVal_take_ge_pow64 hnLen rfl h2Le
            have hBig : 2 ^ 63 ≤ limbsVal (List.take n.toNat bufXs) :=
              Nat.le_trans (by decide) hValGe
            exact nat_from_limbs_mpz Γ hNatAlloc hCopy rt buf n st bufXs objs R Q X m
              hnLen hnMax hb48 htnPos hBig (hfree hBig) hm hQ

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
