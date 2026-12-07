/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_nat_to_str
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_str_alloc_cap
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_alloc_mpz
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_alloc_sarray
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_dec_obj
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_free_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4dHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4dLoop
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_nat_to_str` (`Runtime.Proofs.Strings.lcnf_nat_to_str`)

Proves the `Γ`-parametric contract `lcnf_nat_to_str_wp` against `lcnfNatToStrSpec` over any
environment `Γ` supplying `r2b_str_alloc_cap`, `r2b_alloc_mpz`, `r2_alloc_sarray`,
`r2_dec_obj`, and `lcnf_free_obj`.

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
zero hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local macro "nat_lets" : tactic => `(tactic| repeat (
  rw [wp_let]
  dsimp only [Op.wp, OpCode.wp, Ty.hasFloat, List.any, i64, Ty.bool, vals,
    Arg.val_var, Arg.val_imm, lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool]
  try rw [ite_eq_right (by decide)]))

private theorem fc_cell64_to_region (a v : BitVec 64) (m : Mem 64) (h : cell64 a v m) :
    region a 8 m :=
  cell64_to_region h

private theorem fc_array64_to_region (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) (m : Mem 64) (h : array64 a xs m) :
    region a (8 * xs.length) m :=
  array64_to_region hfit h

private theorem fc_mkStrObj (r : BitVec 64) (cap len : Nat) (payload : List UInt8)
    (hcap : FC.Later (cap ≤ strMaxCap)) (hfit : FC.Later (payload.length + 1 ≤ cap))
    (m : Mem 64)
    (hm : (cell64 r strHeaderWord ⋆
      cell64 (r + 8#64) (BitVec.ofNat 64 (payload.length + 1)) ⋆
      cell64 (r + 16#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (r + 24#64) (BitVec.ofNat 64 len) ⋆
      bytes (r + 32#64) payload ⋆
      bytes (r + 32#64 + BitVec.ofNat 64 payload.length) [(0 : UInt8)] ⋆
      region (r + 32#64 + BitVec.ofNat 64 payload.length + 1#64)
        (strAllocBytes cap - (32 + payload.length + 1))) m) :
    lcnfObjMem (mkStrObj r 1#32 cap payload len) m := by
  simpa only [sep_emp] using
    mkStrObj_mem_of_parts (R := emp) hcap hfit (by simpa only [sep_emp] using hm)

private theorem fc_freeObjLayout_mpz (tmp cnBv : BitVec 64)
    (hcn : FC.Later (cnBv.toNat ≤ mpzMaxLimbsNat)) (m : Mem 64)
    (hm : (cell64 tmp mpzHeaderWord ⋆ cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆
      region (tmp + 16#64) (8 * cnBv.toNat)) m) :
    freeObjLayout tmp (mpzAllocBytes cnBv.toNat) mpzHeaderWord m := by
  have hlow := bv64_pack32_low (a := cnBv) (b := cnBv)
    (by unfold mpzMaxLimbsNat at hcn; omega)
  unfold freeObjLayout
  have ht : (mpzHeaderWord >>> 56).toNat = mpzTag := by decide
  rw [ht, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left rfl]
  refine ⟨cnBv ||| (cnBv <<< 32), by rw [hlow]; unfold mpzMaxLimbsNat at hcn; omega,
    by rw [hlow]; rfl, ?_⟩
  have h16 : mpzAllocBytes cnBv.toNat - 16 = 8 * cnBv.toNat := by unfold mpzAllocBytes; omega
  rw [h16]
  simpa only [sep_assoc] using hm

private theorem fc_freeObjLayout_sarray (buf cnBv : BitVec 64)
    (hcn : FC.Later (cnBv.toNat ≤ mpzMaxLimbsNat)) (m : Mem 64)
    (hm : (cell64 buf baHeaderWord ⋆ region (buf + 8#64) 8 ⋆
      cell64 (buf + 16#64) (20#64 * cnBv) ⋆
      region (buf + 24#64) (sarrayAllocBytes (20 * cnBv.toNat) - 24)) m) :
    freeObjLayout buf (sarrayAllocBytes (20 * cnBv.toNat)) baHeaderWord m := by
  have h20 : (20#64 * cnBv).toNat = 20 * cnBv.toNat := by
    rw [BitVec.toNat_mul, show (20#64 : BitVec 64).toNat = 20 from rfl,
      Nat.mod_eq_of_lt (by unfold mpzMaxLimbsNat at hcn; omega)]
  unfold freeObjLayout
  have ht : (baHeaderWord >>> 56).toNat = sarrayTag := by decide
  rw [ht, ite_eq_right (by decide), ite_eq_left rfl]
  refine ⟨20#64 * cnBv, by rw [h20]; unfold mpzMaxLimbsNat at hcn; omega,
    by rw [h20, show (baHeaderWord >>> 48).toNat % 128 = 1 by decide, Nat.one_mul]; rfl, ?_⟩
  simpa only [sep_assoc] using hm

private theorem lcnfHeap_focus_obj {objs : List LcnfObj} {o : LcnfObj} (ho : o ∈ objs) :
    ∃ i, ∃ (hi : i < objs.length), objs[i] = o ∧
      lcnfHeap objs =
        lcnfObjMem o ⋆ (lcnfHeap (objs.take i) ⋆ lcnfHeap (objs.drop (i + 1))) := by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ho
  have hf := lcnfHeap_focus objs hi
  rw [heq] at hf
  exact ⟨i, hi, heq, hf⟩

private theorem nat_to_str_mpz_free_wp (Γ : Env)
    (hfree : Γ.Has "lcnf_free_obj" lcnfFreeObjSpec)
    {Q : Post [i64]} {X : XPost} {R : Mem 64 → Prop}
    {rt tmp buf s cnBv : Val i64} {st : RtC0State} {sObj : LcnfObj} {tmpXsF : List (BitVec 64)}
    {m : Mem 64}
    (hbuf0 : buf ≠ 0#64) (hbuf8 : buf.toNat % 8 = 0)
    (htmp0 : tmp ≠ 0#64) (htmp8 : tmp.toNat % 8 = 0)
    (hcnLeMax : cnBv.toNat ≤ mpzMaxLimbsNat) (htmpFL : tmpXsF.length = cnBv.toNat)
    (hm : (lcnfObjMem sObj ⋆
      (rtC0Inv rt st ⋆ freeObjLayout buf (sarrayAllocBytes (20 * cnBv.toNat)) baHeaderWord ⋆
        array64 (tmp + 16#64) tmpXsF ⋆ cell64 tmp mpzHeaderWord ⋆
        cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R)) m)
    (hk : ∀ st' m', st'.PreservesMeta st → st'.rem ≤ st.rem →
      (rtC0Inv rt st' ⋆ lcnfObjMem sObj ⋆ R) m' → Q (s, ()) m') :
    wp Γ Q X (mpzFreeExpr rt tmp buf s) m := by
  unfold mpzFreeExpr
  apply wp_call_of_spec
  apply hfree
  dsimp only [lcnfFreeObjSpec, vals, Arg.val_var]
  rw [ite_eq_right (fun h => h (bv64_and1_zero_of_mod8 hbuf8))]
  have hbsaLo : rtMinObjBytes ≤ sarrayAllocBytes (20 * cnBv.toNat) := by
    unfold rtMinObjBytes sarrayAllocBytes align8; omega
  have hbsaHi : sarrayAllocBytes (20 * cnBv.toNat) < rtMaxObjBytes := by
    unfold rtMaxObjBytes sarrayAllocBytes align8 mpzMaxLimbsNat at *; omega
  have hm' : (rtC0Inv rt st ⋆ freeObjLayout buf (sarrayAllocBytes (20 * cnBv.toNat)) baHeaderWord ⋆
      (lcnfObjMem sObj ⋆ array64 (tmp + 16#64) tmpXsF ⋆
        cell64 tmp mpzHeaderWord ⋆ cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R)) m := by
    framecalc using hm
  refine ⟨st, baHeaderWord, sarrayAllocBytes (20 * cnBv.toNat),
    lcnfObjMem sObj ⋆ array64 (tmp + 16#64) tmpXsF ⋆
      cell64 tmp mpzHeaderWord ⋆ cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R,
    hbuf0, hbuf8, hbsaLo, hbsaHi, align8_mod8 _, hm',
    fun st1 m1 hpr1 hrem1 _ hm1 => ?_⟩
  have h8fit : 8 * tmpXsF.length ≤ 2 ^ 64 := by unfold mpzMaxLimbsNat at hcnLeMax; omega
  have htmpLay : ((rtC0Inv rt st1 ⋆ freeObjLayout tmp (mpzAllocBytes cnBv.toNat) mpzHeaderWord) ⋆
      (lcnfObjMem sObj ⋆ R)) m1 := by
    framecalc [← fc_freeObjLayout_mpz, → fc_array64_to_region,
      -FC.cell64_eq_bytes, -FC.region_open]
  apply wp_call_of_spec
  apply hfree
  dsimp only [lcnfFreeObjSpec, vals, Arg.val_var]
  rw [ite_eq_right (fun h => h (bv64_and1_zero_of_mod8 htmp8))]
  have hmpzLo : rtMinObjBytes ≤ mpzAllocBytes cnBv.toNat := by
    unfold rtMinObjBytes mpzAllocBytes; omega
  have hmpzHi : mpzAllocBytes cnBv.toNat < rtMaxObjBytes := by
    unfold rtMaxObjBytes mpzAllocBytes mpzMaxLimbsNat at *; omega
  have hmpzMod : mpzAllocBytes cnBv.toNat % 8 = 0 := by unfold mpzAllocBytes; omega
  refine ⟨st1, mpzHeaderWord, mpzAllocBytes cnBv.toNat, lcnfObjMem sObj ⋆ R,
    htmp0, htmp8, hmpzLo, hmpzHi, hmpzMod, htmpLay,
    fun st2 m2 hpr2 hrem2 _ hm2 => ?_⟩
  rw [wp_ret]; dsimp only [vals, Arg.val_var]
  exact hk st2 m2 (hpr1.trans hpr2) (by omega) (by framecalc using hm2)

private theorem nat_to_str_rev_free_wp (Γ : Env)
    (hfree : Γ.Has "lcnf_free_obj" lcnfFreeObjSpec)
    {Q : Post [i64]} {X : XPost} {R : Mem 64 → Prop}
    {rt tmp buf s dlenBv cnBv : Val i64} {st : RtC0State}
    {sBs0 bufBsF : List UInt8} {tmpXsF : List (BitVec 64)} {m : Mem 64} {val : Nat}
    (hs0 : s ≠ 0#64) (hs8 : s.toNat % 8 = 0)
    (hbuf0 : buf ≠ 0#64) (hbuf8 : buf.toNat % 8 = 0)
    (htmp0 : tmp ≠ 0#64) (htmp8 : tmp.toNat % 8 = 0)
    (hcnLeMax : cnBv.toNat ≤ mpzMaxLimbsNat)
    (hdlenPos : 1 ≤ dlenBv.toNat) (hdlenMax : dlenBv.toNat ≤ 20 * cnBv.toNat)
    (hadd1D : (dlenBv + 1#64).toNat = dlenBv.toNat + 1)
    (hvalPos : 0 < val) (hbufTake : bufBsF.take dlenBv.toNat = natDigitsRev val)
    (hsBs0L : sBs0.length = dlenBv.toNat) (htmpFL : tmpXsF.length = cnBv.toNat)
    (hbufFL : bufBsF.length = 20 * cnBv.toNat)
    (hm : (bytes (buf + 24#64) bufBsF ⋆ bytes (s + 32#64) sBs0 ⋆
      (rtC0Inv rt st ⋆ cell64 s strHeaderWord ⋆ cell64 (s + 8#64) (dlenBv + 1#64) ⋆
        cell64 (s + 16#64) (dlenBv + 1#64) ⋆ cell64 (s + 24#64) dlenBv ⋆
        bytes (s + 32#64 + dlenBv) [0] ⋆
        region (s + 32#64 + dlenBv + 1#64)
          (strAllocBytes (dlenBv.toNat + 1) - (32 + dlenBv.toNat + 1)) ⋆
        cell64 (buf + 8#64) dlenBv ⋆ cell64 buf baHeaderWord ⋆
        cell64 (buf + 16#64) (20#64 * cnBv) ⋆
        region (buf + 24#64 + BitVec.ofNat 64 (20 * cnBv.toNat))
          (sarrayAllocBytes (20 * cnBv.toNat) - 24 - 20 * cnBv.toNat) ⋆
        array64 (tmp + 16#64) tmpXsF ⋆ cell64 tmp mpzHeaderWord ⋆
        cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R)) m)
    (hk : ∀ st' m', st'.PreservesMeta st → st'.rem ≤ st.rem →
      let dec := natToDecimalBytes val
      let sObj := mkStrObj s 1#32 (dec.length + 1) dec dec.length
      StrCanon sObj → (rtC0Inv rt st' ⋆ lcnfObjMem sObj ⋆ R) m' → Q (s, ()) m') :
    wp Γ Q X (revFreeExpr rt tmp buf s dlenBv) m := by
  unfold revFreeExpr
  refine nat_to_str_rev_loop_wp Γ hdlenPos (by rw [hbufFL]; exact hdlenMax)
    (by rw [hbufFL]; unfold mpzMaxLimbsNat at hcnLeMax; omega) hsBs0L hm fun m7 hm7 => ?_
  have hdecEq : natToDecimalBytes val = (bufBsF.take dlenBv.toNat).reverse := by
    rw [hbufTake]; unfold natToDecimalBytes; rw [ite_eq_right (by omega)]
  have hdecLen2 : (natToDecimalBytes val).length = dlenBv.toNat := by
    rw [hdecEq, List.length_reverse, List.length_take_of_le (by omega)]
  let dec := natToDecimalBytes val
  let sObj := mkStrObj s 1#32 (dec.length + 1) dec dec.length
  have hcapS : dec.length + 1 ≤ strMaxCap := by
    dsimp only [dec]; rw [hdecLen2]; unfold strMaxCap mpzMaxLimbsNat at *; omega
  have hbufGe : 20 * cnBv.toNat ≤ sarrayAllocBytes (20 * cnBv.toNat) - 24 := by
    unfold sarrayAllocBytes align8; omega
  have hbufFit : sarrayAllocBytes (20 * cnBv.toNat) - 24 ≤ 2 ^ 64 := by
    unfold sarrayAllocBytes align8 mpzMaxLimbsNat at *; omega
  have hsMem : (lcnfObjMem sObj ⋆
      (rtC0Inv rt st ⋆ freeObjLayout buf (sarrayAllocBytes (20 * cnBv.toNat)) baHeaderWord ⋆
        array64 (tmp + 16#64) tmpXsF ⋆
        cell64 tmp mpzHeaderWord ⋆ cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R)) m7 := by
    have hrevL : (bufBsF.take dlenBv.toNat).reverse.length = dlenBv.toNat := by
      rw [List.length_reverse, List.length_take_of_le (by omega)]
    dsimp only [sObj, dec]
    rw [hdecLen2, hdecEq]
    framecalc [← fc_mkStrObj, ← fc_freeObjLayout_sarray, → fc_cell64_to_region,
      -FC.cell64_eq_bytes]
  have hcanonS : StrCanon sObj :=
    mkStrObj_canon hs0 hs8 (by decide) (Nat.le_refl _)
      (by dsimp only [dec]; rw [hdecLen2]; unfold strMaxCap mpzMaxLimbsNat at *; omega)
      (by dsimp only [dec]; rw [hdecLen2]; unfold mpzMaxLimbsNat at *; omega)
  exact nat_to_str_mpz_free_wp Γ hfree hbuf0 hbuf8 htmp0 htmp8 hcnLeMax htmpFL hsMem
    fun st' m' hpr' hrem' hm' => hk st' m' hpr' hrem' hcanonS hm'

private theorem nat_to_str_after_dec_wp (Γ : Env)
    (hstr : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec)
    (hsa : Γ.Has "r2_alloc_sarray" r2AllocSarraySpec)
    (hfree : Γ.Has "lcnf_free_obj" lcnfFreeObjSpec)
    {Q : Post [i64]} {X : XPost} {R : Mem 64 → Prop}
    {rt tmp cnBv : Val i64} {st : RtC0State} {tmpXs : List (BitVec 64)} {m : Mem 64}
    {val : Nat}
    (htmp0 : tmp ≠ 0#64) (htmp8 : tmp.toNat % 8 = 0)
    (hcnPos : 1 ≤ cnBv.toNat) (hcnLeMax : cnBv.toNat ≤ mpzMaxLimbsNat)
    (htmpL : tmpXs.length = cnBv.toNat)
    (hlast : tmpXs[cnBv.toNat - 1]'(by omega) ≠ 0#64)
    (hval : mpzLimbsVal (tmpXs.take cnBv.toNat) = val)
    (hneed : sarrayAllocBytes (20 * cnBv.toNat) + strAllocBytes (20 * cnBv.toNat + 1) ≤ st.rem)
    (hm : (rtC0Inv rt st ⋆ array64 (tmp + 16#64) tmpXs ⋆ cell64 tmp mpzHeaderWord ⋆
      cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R) m)
    (hk : ∀ s st' m',
      s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      let dec := natToDecimalBytes val
      let sObj := mkStrObj s 1#32 (dec.length + 1) dec dec.length
      StrCanon sObj → (rtC0Inv rt st' ⋆ lcnfObjMem sObj ⋆ R) m' → Q (s, ()) m') :
    wp Γ Q X (afterDecExpr rt tmp cnBv) m := by
  unfold afterDecExpr
  nat_lets
  have h20mul : (20 * cnBv).toNat = 20 * cnBv.toNat := by
    rw [BitVec.toNat_mul, show (20 : BitVec 64).toNat = 20 from rfl,
      Nat.mod_eq_of_lt (by unfold mpzMaxLimbsNat at hcnLeMax; omega)]
  have hsaLe : sarrayAllocBytes (20 * cnBv).toNat ≤ st.rem := by rw [h20mul]; omega
  apply wp_call_of_spec; apply hsa
  dsimp only [r2AllocSarraySpec, vals, Arg.val_var, Arg.val_imm]
  have hsaOk : (0 : BitVec 64).toNat ≤ (20 * cnBv).toNat ∧ (20 * cnBv).toNat ≤ baMaxCap :=
    ⟨by simp, by rw [h20mul]; unfold baMaxCap mpzMaxLimbsNat at *; omega⟩
  split
  case isFalse hc => exact absurd hsaOk hc
  rw [show baAllocBytes = sarrayAllocBytes from rfl]
  refine ⟨st, array64 (tmp + 16#64) tmpXs ⋆
      cell64 tmp mpzHeaderWord ⋆ cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R,
    Or.inr hsaLe, by framecalc using hm,
    fun buf st3 m4 hbuf0 hbuf8 hpr3 hrem3 hrem3Lo hm4 => ?_⟩
  have h20ge : 20 * cnBv.toNat ≤ sarrayAllocBytes (20 * cnBv).toNat - 24 := by
    rw [h20mul]; unfold sarrayAllocBytes align8; omega
  have hsaFit : sarrayAllocBytes (20 * cnBv).toNat - 24 ≤ 2 ^ 64 := by
    rw [h20mul]; unfold sarrayAllocBytes align8 mpzMaxLimbsNat at *; omega
  rw [h20mul] at h20ge hsaFit hm4
  have h4raw : (region (buf + 24#64) (sarrayAllocBytes (20 * cnBv.toNat) - 24) ⋆
      (rtC0Inv rt st3 ⋆ cell64 buf baHeaderWord ⋆ cell64 (buf + 8#64) 0#64 ⋆
        cell64 (buf + 16#64) (20 * cnBv) ⋆
        array64 (tmp + 16#64) tmpXs ⋆ cell64 tmp mpzHeaderWord ⋆
        cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R)) m4 := by
    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
  have hbufPop := region_pop_bytes (a := buf + 24#64) (k := 20 * cnBv.toNat)
    h20ge hsaFit h4raw
  rcases hbufPop with ⟨bufBs0, hbufBs0L, hmBuf4⟩
  have hmOuter : (array64 (tmp + 16#64) tmpXs ⋆ bytes (buf + 24#64) bufBs0 ⋆
      (rtC0Inv rt st3 ⋆ cell64 buf baHeaderWord ⋆ cell64 (buf + 8#64) 0#64 ⋆
        cell64 (buf + 16#64) (20 * cnBv) ⋆
        region (buf + 24#64 + BitVec.ofNat 64 (20 * cnBv.toNat))
          (sarrayAllocBytes (20 * cnBv.toNat) - 24 - 20 * cnBv.toNat) ⋆
        cell64 tmp mpzHeaderWord ⋆
        cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R)) m4 := by
    clear hm4 h4raw
    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
  rw [show (20 : BitVec 64) * cnBv = 20#64 * cnBv from rfl]
  refine nat_to_str_outer_div_wp Γ hcnPos hcnLeMax (by omega) hbufBs0L hlast hmOuter
    fun dlenBv tmpXsF bufBsF m5 hdlenEq hdlenPos hdlenMax htmpFL hbufFL hbufTake hm5 => ?_
  rw [hval] at hdlenEq hbufTake
  nat_lets
  have hmStoreLen : (cell64 (buf + 8#64) 0#64 ⋆
      (rtC0Inv rt st3 ⋆ cell64 buf baHeaderWord ⋆ cell64 (buf + 16#64) (20#64 * cnBv) ⋆
        region (buf + 24#64 + BitVec.ofNat 64 (20 * cnBv.toNat))
          (sarrayAllocBytes (20 * cnBv.toNat) - 24 - 20 * cnBv.toNat) ⋆
        array64 (tmp + 16#64) tmpXsF ⋆ bytes (buf + 24#64) bufBsF ⋆
        cell64 tmp mpzHeaderWord ⋆ cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R)) m5 := by
    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
  have hstLen := store_cell64 dlenBv hmStoreLen
  rw [show (8 : BitVec 64) = 8#64 from rfl, wp_store]; dsimp only [Arg.val_var]
  refine ⟨hstLen.1, ?_⟩; nat_lets
  apply wp_call_of_spec; apply hstr
  dsimp only [r2bStrAllocCapSpec, vals, Arg.val_var]
  have hadd1D : (dlenBv + 1#64).toNat = dlenBv.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by unfold mpzMaxLimbsNat at hcnLeMax; omega)]
  have hsBounds : dlenBv.toNat < strMaxCap ∧ dlenBv.toNat < (dlenBv + 1#64).toNat ∧
      (dlenBv + 1#64).toNat ≤ strMaxCap := by
    rw [hadd1D]; unfold strMaxCap mpzMaxLimbsNat at *; omega
  rw [show (1 : BitVec 64) = 1#64 from rfl, ite_eq_left hsBounds, hadd1D]
  have hsRem : strAllocBytes (dlenBv.toNat + 1) ≤ st3.rem := by
    rw [h20mul] at hrem3Lo
    have hmo := strAllocBytes_mono4 (show dlenBv.toNat + 1 ≤ 20 * cnBv.toNat + 1 by omega); omega
  refine ⟨st3, cell64 (buf + 8#64) dlenBv ⋆ cell64 buf baHeaderWord ⋆
      cell64 (buf + 16#64) (20#64 * cnBv) ⋆
      region (buf + 24#64 + BitVec.ofNat 64 (20 * cnBv.toNat))
        (sarrayAllocBytes (20 * cnBv.toNat) - 24 - 20 * cnBv.toNat) ⋆
      array64 (tmp + 16#64) tmpXsF ⋆ bytes (buf + 24#64) bufBsF ⋆
      cell64 tmp mpzHeaderWord ⋆ cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R,
    Or.inr hsRem, by have hst2 := hstLen.2; framecalc using hst2,
    fun s st4 m6 hs0 hs8 hpr4 hrem4 _ hm6 => ?_⟩
  have hm6' : (region (s + 32#64) dlenBv.toNat ⋆
      (rtC0Inv rt st4 ⋆ cell64 s strHeaderWord ⋆ cell64 (s + 8#64) (dlenBv + 1#64) ⋆
        cell64 (s + 16#64) (dlenBv + 1#64) ⋆ cell64 (s + 24#64) dlenBv ⋆
        bytes (s + 32#64 + dlenBv) [0] ⋆
        region (s + 32#64 + dlenBv + 1#64)
          (strAllocBytes (dlenBv.toNat + 1) - (32 + dlenBv.toNat + 1)) ⋆
        cell64 (buf + 8#64) dlenBv ⋆ cell64 buf baHeaderWord ⋆
        cell64 (buf + 16#64) (20#64 * cnBv) ⋆
        region (buf + 24#64 + BitVec.ofNat 64 (20 * cnBv.toNat))
          (sarrayAllocBytes (20 * cnBv.toNat) - 24 - 20 * cnBv.toNat) ⋆
        array64 (tmp + 16#64) tmpXsF ⋆ bytes (buf + 24#64) bufBsF ⋆
        cell64 tmp mpzHeaderWord ⋆ cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R)) m6 := by
    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
  rcases region_pop_bytes (a := s + 32#64) (k := dlenBv.toNat) (Nat.le_refl _)
      (by unfold strMaxCap mpzMaxLimbsNat at *; omega) hm6' with ⟨sBs0, hsBs0L, hmS6⟩
  rw [Nat.sub_self, region_zero, Std.ExtHashMap.sep_emp] at hmS6
  have hvalPos : 0 < val := by
    rw [← hval]
    exact mpzLimbsVal_pos_of_last_ne hcnPos (by simp [htmpL])
      (by simpa [List.getElem_take] using hlast)
  have hmRev : (bytes (buf + 24#64) bufBsF ⋆ bytes (s + 32#64) sBs0 ⋆
      (rtC0Inv rt st4 ⋆ cell64 s strHeaderWord ⋆ cell64 (s + 8#64) (dlenBv + 1#64) ⋆
        cell64 (s + 16#64) (dlenBv + 1#64) ⋆ cell64 (s + 24#64) dlenBv ⋆
        bytes (s + 32#64 + dlenBv) [0] ⋆
        region (s + 32#64 + dlenBv + 1#64)
          (strAllocBytes (dlenBv.toNat + 1) - (32 + dlenBv.toNat + 1)) ⋆
        cell64 (buf + 8#64) dlenBv ⋆ cell64 buf baHeaderWord ⋆
        cell64 (buf + 16#64) (20#64 * cnBv) ⋆
        region (buf + 24#64 + BitVec.ofNat 64 (20 * cnBv.toNat))
          (sarrayAllocBytes (20 * cnBv.toNat) - 24 - 20 * cnBv.toNat) ⋆
        array64 (tmp + 16#64) tmpXsF ⋆ cell64 tmp mpzHeaderWord ⋆
        cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R)) m6 := by
    clear hm6 hm6'
    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
  refine nat_to_str_rev_free_wp Γ hfree hs0 hs8 hbuf0 hbuf8 htmp0 htmp8 hcnLeMax hdlenPos hdlenMax
    hadd1D hvalPos hbufTake hsBs0L htmpFL hbufFL hmRev fun st' m' hpr' hrem' hcan' hm' =>
      hk s st' m' hs0 hs8 (hpr3.trans (hpr4.trans hpr')) (by omega) hcan' hm'

private theorem nat_to_str_after_trim_wp (Γ : Env)
    (hstr : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec)
    (hmpz : Γ.Has "r2b_alloc_mpz" r2bAllocMpzSpec)
    (hsa : Γ.Has "r2_alloc_sarray" r2AllocSarraySpec)
    (hdec : Γ.Has "r2_dec_obj" r2DecObjSpec)
    (hfree : Γ.Has "lcnf_free_obj" lcnfFreeObjSpec)
    {Q : Post [i64]} {X : XPost} {R : Mem 64 → Prop}
    {rt n cnBv : Val i64} {nObj : LcnfObj} {objs : List LcnfObj} {st : RtC0State} {m : Mem 64}
    (hnMem : nObj ∈ objs) (hnAddr : nObj.addr = n) (hcanon : MpzCanon nObj)
    (hwf : ∀ o ∈ objs, o.Wf)
    (hcnEq : cnBv.toNat = trimZeroLimbsLen nObj.limbs nObj.arrSize)
    (hcnLeArr : cnBv.toNat ≤ nObj.arrSize)
    (hrc1 : nObj.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound n objs)
    (hm : (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m)
    (hpost :
      let val := mpzLimbsVal (nObj.limbs.take nObj.arrSize)
      let dec := natToDecimalBytes val
      let cn := trimZeroLimbsLen nObj.limbs nObj.arrSize
      if cn = 0 then
        let bytes := strAllocBytes 2
        (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
        ∀ s st' objs' m',
          s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
          let sObj := mkStrObj s 1#32 2 [UInt8.ofNat 48] 1
          StrCanon sObj → DecObjRel n objs objs' →
          (rtC0Inv rt st' ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs' ⋆ R) m' → Q (s, ()) m'
      else if mpzMaxLimbsNat < cn then
        X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
      else
        let needRem := mpzAllocBytes cn + sarrayAllocBytes (20 * cn) + strAllocBytes (20 * cn + 1)
        needRem ≤ st.rem ∧
        ∀ s st' objs' m',
          s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
          let sObj := mkStrObj s 1#32 (dec.length + 1) dec dec.length
          StrCanon sObj → DecObjRel n objs objs' →
          (rtC0Inv rt st' ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs' ⋆ R) m' → Q (s, ()) m') :
    wp Γ Q X (afterTrimExpr rt n cnBv) m := by
  unfold afterTrimExpr
  have hn0 : n ≠ 0#64 := hnAddr ▸ (hwf nObj hnMem).1
  have hnBit : (n &&& 1#64) = 0#64 := bv64_and1_zero_of_mod8 (hnAddr ▸ (hwf nObj hnMem).2.1)
  have hnoNull : ¬ (n = 0#64 ∨ (n &&& 1#64) ≠ 0#64) := by
    intro h; rcases h with h | h <;> contradiction
  rw [wp_let]
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val_var, Arg.val_imm, liftCmp,
    CmpOp.evalBits, CmpOp.evalBool]
  rw [wp_jnz]; dsimp only [Arg.val_var]
  refine ⟨fun heq0 => ?_, fun hne0 => ?_⟩
  · have hcn0 : cnBv.toNat = 0 := by
      have hc : cnBv = 0#64 := by simpa using heq0
      rw [hc]; rfl
    have hcnTr0 : trimZeroLimbsLen nObj.limbs nObj.arrSize = 0 := by omega
    rw [ite_eq_left hcnTr0] at hpost
    rcases hpost with ⟨hfree0, hkpost⟩
    apply wp_call_of_spec
    apply hstr
    dsimp only [r2bStrAllocCapSpec, vals, Arg.val_var, Arg.val_imm]
    have hbounds : (1 : BitVec 64).toNat < strMaxCap ∧
        (1 : BitVec 64).toNat < (2 : BitVec 64).toNat ∧ (2 : BitVec 64).toNat ≤ strMaxCap := by
      simp only [strMaxCap]; decide
    rw [ite_eq_left hbounds, show ((2 : BitVec 64).toNat) = 2 from rfl]
    refine ⟨st, lcnfHeap objs ⋆ R, hfree0, by framecalc using hm,
      fun s st1 m1 hs0 hs8 hpr1 hrem1 _ hm1 => ?_⟩
    rw [show (1 : BitVec 64).toNat = 1 from rfl, show (1 : BitVec 64) = 1#64 from rfl] at hm1
    refine nat_to_str_zero_store_wp Γ hm1 fun m2 hstrMem => ?_
    have hstrMem' : (rtC0Inv rt st1 ⋆ lcnfHeap objs ⋆
        (lcnfObjMem (mkStrObj s 1#32 2 [UInt8.ofNat 48] 1) ⋆ R)) m2 := by
      framecalc using hstrMem
    have hcanon : StrCanon (mkStrObj s 1#32 2 [UInt8.ofNat 48] 1) :=
      mkStrObj_canon hs0 hs8 (by decide) (by decide) (by decide) (by decide)
    apply wp_call_of_spec
    apply hdec
    dsimp only [r2DecObjSpec, vals, Arg.val_var]
    rw [ite_eq_right hnoNull]
    refine ⟨st1, objs, lcnfObjMem (mkStrObj s 1#32 2 [UInt8.ofNat 48] 1) ⋆ R,
      ⟨nObj, hnMem, hnAddr, fun h1 => by
        have := hrc1 h1
        exact ⟨by unfold RtC0State.workCap; rw [← hpr1.2.2.2.2.2.1]; exact this.1, this.2⟩⟩,
      hwf, hstrMem', fun st2 objs' m3 hpr2 hrem2 hdecR hm3 => ?_⟩
    rw [wp_ret]; dsimp only [vals, Arg.val_var]
    exact hkpost s st2 objs' m3 hs0 hs8 (hpr1.trans hpr2) (by omega) hcanon hdecR
      (by framecalc using hm3)
  · have hcnNe : cnBv ≠ 0#64 := by simpa using hne0
    have hcnPos : 1 ≤ cnBv.toNat :=
      Nat.pos_of_ne_zero fun h0 => hcnNe (BitVec.eq_of_toNat_eq h0)
    have hcnTrNe : trimZeroLimbsLen nObj.limbs nObj.arrSize ≠ 0 := by omega
    rw [ite_eq_right hcnTrNe] at hpost
    rw [wp_let]
    dsimp only [Op.wp, OpCode.wp, vals, Arg.val_var, Arg.val_imm, liftCmp,
      CmpOp.evalBits, CmpOp.evalBool]
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hbig => ?_, fun hok => ?_⟩
    · rw [BitVec.ult, decide_eq_true_eq] at hbig
      have hmax : mpzMaxLimbsNat < trimZeroLimbsLen nObj.limbs nObj.arrSize := by
        unfold mpzMaxLimbsNat; have h1 : (13421770 : BitVec 64).toNat = 13421770 := rfl; omega
      rw [ite_eq_left hmax] at hpost
      rw [wp_exit]; dsimp only [vals, Arg.val_var, Arg.val_imm]
      exact hpost
    · rw [BitVec.ult, decide_eq_false_iff_not] at hok
      have hnotBig : ¬ mpzMaxLimbsNat < trimZeroLimbsLen nObj.limbs nObj.arrSize := by
        unfold mpzMaxLimbsNat; have h1 : (13421770 : BitVec 64).toNat = 13421770 := rfl; omega
      rw [ite_eq_right hnotBig] at hpost
      rcases hpost with ⟨hneed, hkpost⟩
      have hcnLeMax : cnBv.toNat ≤ mpzMaxLimbsNat := by omega
      have hmpzLe : mpzAllocBytes cnBv.toNat ≤ st.rem := by rw [← hcnEq] at hneed; omega
      apply wp_call_of_spec
      apply hmpz
      dsimp only [r2bAllocMpzSpec, vals, Arg.val_var]
      have hmpzCond : cnBv.toNat ≤ cnBv.toNat ∧ cnBv.toNat ≤ 33554429 :=
        ⟨Nat.le_refl _, by unfold mpzMaxLimbsNat at hcnLeMax; omega⟩
      rw [ite_eq_left hmpzCond]
      refine ⟨st, lcnfHeap objs ⋆ R, Or.inr hmpzLe, by framecalc using hm,
        fun tmp st1 m1 htmp0 htmp8 hpr1 hrem1 hrem1Lo hm1 => ?_⟩
      have hm1' : (region (tmp + 16#64) (8 * cnBv.toNat) ⋆
          ((rtC0Inv rt st1 ⋆ cell64 tmp mpzHeaderWord ⋆
            cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32))) ⋆ (lcnfHeap objs ⋆ R))) m1 := by
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      have htmpArr0 := region_to_array64_sep (a := tmp + 16#64) (n := cnBv.toNat)
        (by unfold mpzMaxLimbsNat at hcnLeMax; omega) hm1'
      rcases htmpArr0 with ⟨tmpXs0, htmpXs0Len, hmTmpArr⟩
      obtain ⟨iObj, hiObj, _hAtN, hfocusN⟩ := lcnfHeap_focus_obj hnMem
      have hmpzTag := hcanon.2.2.2.2.2.1
      have hmemAll : (array64 (tmp + 16#64) tmpXs0 ⋆ array64 (n + 16#64) nObj.limbs ⋆
          (rtC0Inv rt st1 ⋆ cell64 tmp mpzHeaderWord ⋆
            cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆
            cell64 n nObj.header ⋆ cell64 (n + 8#64) nObj.mpzMeta ⋆
            lcnfHeap (objs.take iObj) ⋆ lcnfHeap (objs.drop (iObj + 1)) ⋆ R)) m1 := by
        clear hm1 hm1'
        rw [hfocusN, r2b_lcnfObjMem_mpz_eq hmpzTag, hnAddr] at hmTmpArr
        framecalc [-FC.cell64_eq_bytes]
      have hcnLeLimbs : cnBv.toNat ≤ nObj.limbs.length := by
        have := hcanon.2.2.2.2.2.2.1; have := hcanon.2.2.2.2.2.2.2.1; omega
      refine nat_to_str_copy_loop_wp Γ hcnLeLimbs htmpXs0Len
        (by unfold mpzMaxLimbsNat at hcnLeMax; omega) hmemAll
        fun tmpXs m2 htmpL htmpTake hm2 => ?_
      have hmHeap2 : (rtC0Inv rt st1 ⋆ lcnfHeap objs ⋆
          (array64 (tmp + 16#64) tmpXs ⋆ cell64 tmp mpzHeaderWord ⋆
            cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R)) m2 := by
        rw [hfocusN, r2b_lcnfObjMem_mpz_eq hmpzTag, hnAddr]
        framecalc [-FC.cell64_eq_bytes]
      apply wp_call_of_spec
      apply hdec
      dsimp only [r2DecObjSpec, vals, Arg.val_var]
      rw [ite_eq_right hnoNull]
      refine ⟨st1, objs, array64 (tmp + 16#64) tmpXs ⋆ cell64 tmp mpzHeaderWord ⋆
          cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ R,
        ⟨nObj, hnMem, hnAddr, fun h1 => by
          have := hrc1 h1
          exact ⟨by unfold RtC0State.workCap; rw [← hpr1.2.2.2.2.2.1]; exact this.1, this.2⟩⟩,
        hwf, hmHeap2, fun st2 objs' m3 hpr2 hrem2 hdecR hm3 => ?_⟩
      have htrimLast := trimZeroLimbsLen_last_ne nObj.limbs nObj.arrSize
        (by have := hcanon.2.2.2.2.2.2.1; have := hcanon.2.2.2.2.2.2.2.1; omega)
        (by rw [← hcnEq]; exact hcnPos) hcnEq
      have htmpLast : tmpXs[cnBv.toNat - 1]'(by omega) ≠ 0#64 := by
        simp only [htmpTake, List.getElem_take]; exact htrimLast.2.2.2
      have hvalEq : mpzLimbsVal (tmpXs.take cnBv.toNat) =
          mpzLimbsVal (nObj.limbs.take nObj.arrSize) := by
        rw [htmpTake, List.take_of_length_le (List.length_take_le _ _),
          hcnEq, trimZeroLimbsLen_val]
      have hneed2 :
          sarrayAllocBytes (20 * cnBv.toNat) + strAllocBytes (20 * cnBv.toNat + 1) ≤ st2.rem := by
        rw [hcnEq] at hrem1Lo ⊢; omega
      have hm3' : (rtC0Inv rt st2 ⋆ array64 (tmp + 16#64) tmpXs ⋆ cell64 tmp mpzHeaderWord ⋆
          cell64 (tmp + 8#64) (cnBv ||| (cnBv <<< 32)) ⋆ (lcnfHeap objs' ⋆ R)) m3 := by
        framecalc [-FC.cell64_eq_bytes]
      refine nat_to_str_after_dec_wp Γ hstr hsa hfree (R := lcnfHeap objs' ⋆ R) htmp0 htmp8 hcnPos
        hcnLeMax htmpL htmpLast hvalEq hneed2 hm3'
        fun s st' m' hs0 hs8 hpr' hrem' hcan' hm' =>
          hkpost s st' objs' m' hs0 hs8 (hpr1.trans (hpr2.trans hpr')) (by omega) hcan' hdecR
            (by framecalc using hm')

/-- `Γ`-parametric WP soundness proof for `lcnf_nat_to_str` against `lcnfNatToStrSpec`. -/
public theorem lcnf_nat_to_str_wp (Γ : Env)
    (hstr : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec)
    (hmpz : Γ.Has "r2b_alloc_mpz" r2bAllocMpzSpec)
    (hsa : Γ.Has "r2_alloc_sarray" r2AllocSarraySpec)
    (hdec : Γ.Has "r2_dec_obj" r2DecObjSpec)
    (hfree : Γ.Has "lcnf_free_obj" lcnfFreeObjSpec) :
    ∀ xs m Q X, lcnfNatToStrSpec xs m Q X → Func.wp Γ lcnf_nat_to_str_body xs m Q X := by
  intro ⟨rt, n, ⟨⟩⟩ m Q X ⟨st, val, objs, R, hnat, hwf, hm, hbody⟩
  dsimp only [Func.wp, Ty.hasFloat, List.any, lcnf_nat_to_str_body]
  try rw [if_neg (by decide)]
  repeat rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val_var, Arg.val_imm, lift2]
  rw [wp_jnz]; dsimp only [Arg.val_var]
  refine ⟨fun hsc => ?_, fun hptr => ?_⟩
  · have hbit : (n &&& 1#64) ≠ 0#64 := by
      simpa [liftCmp, CmpOp.evalBits, CmpOp.evalBool, bne_iff_ne] using hsc
    unfold NatInHeap at hnat
    rw [ite_eq_left hbit] at hnat
    rw [ite_eq_left hbit] at hbody
    subst hnat
    have hlt : (n >>> 1).toNat < 2 ^ 63 := by
      have hn64 := n.isLt
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
    exact nat_to_str_boxed_wp Γ hstr (R := lcnfHeap objs ⋆ R) hlt hbody.1
      (by framecalc using hm) fun s st' m' hs0 hs8 hpr hrem hcan hm' =>
        hbody.2 s st' m' hs0 hs8 hpr hrem hcan (by framecalc using hm')
  · have hzero : (n &&& 1#64) = 0#64 := by
      simpa [liftCmp, CmpOp.evalBits, CmpOp.evalBool, bne_iff_ne] using hptr
    have hnotBit : ¬ (n &&& 1#64) ≠ 0#64 := fun h => h hzero
    rw [ite_eq_right hnotBit] at hbody
    rcases hbody with ⟨nObj, hnMem, hnAddr, hcanon, hrc1, hbody⟩
    unfold NatInHeap at hnat
    rw [ite_eq_right hnotBit] at hnat
    rcases hnat with ⟨nObj', hnMem', hnAddr', _, hvalEq⟩
    have hmHeap : (lcnfHeap objs ⋆ (rtC0Inv rt st ⋆ R)) m := by framecalc using hm
    have hsame := lcnfHeap_addr_uniq hmHeap hnMem hnAddr hnMem' hnAddr'
    subst hsame
    rw [hvalEq] at hbody
    obtain ⟨iObj, hiObj, _hAtN, hfocusN⟩ := lcnfHeap_focus_obj hnMem
    have hmpzTag := hcanon.2.2.2.2.2.1
    have hmemLoad : (cell64 (n + 8#64) nObj.mpzMeta ⋆
        (cell64 n nObj.header ⋆ array64 (n + 16#64) nObj.limbs ⋆
          lcnfHeap (objs.take iObj) ⋆ lcnfHeap (objs.drop (iObj + 1)) ⋆ rtC0Inv rt st ⋆ R)) m := by
      have hm' := hmHeap
      clear hm hmHeap
      rw [hfocusN, r2b_lcnfObjMem_mpz_eq hmpzTag, hnAddr] at hm'
      framecalc [-FC.cell64_eq_bytes]
    nat_lets
    have hldMeta := loadVal_cell64 (a := n + 8#64) hmemLoad
    rw [show (8 : BitVec 64) = 8#64 from rfl]
    refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ nObj.mpzMeta
      (by simpa [Arg.val_var, lift2] using hldMeta) ?_
    repeat rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val_var, Arg.val_imm, lift2]
    refine ⟨by decide, ?_⟩
    have h32s : (BitVec.signExtend 64 (32 : BitVec 32)).toNat % 64 = 32 := by decide
    rw [h32s, lcnfObjMem_mpz_meta_shift hcanon]
    have hszVal : (BitVec.ofNat 64 nObj.arrSize).toNat = nObj.arrSize := by
      have hleCap := hcanon.2.2.2.2.2.2.2.1
      have hcapMax := hcanon.2.2.2.2.2.2.2.2
      exact bv64_toNat_ofNat_lt4 (by omega)
    have hmArr : (array64 (n + 16#64) nObj.limbs ⋆
        (cell64 n nObj.header ⋆ cell64 (n + 8#64) nObj.mpzMeta ⋆
          lcnfHeap (objs.take iObj) ⋆ lcnfHeap (objs.drop (iObj + 1)) ⋆ rtC0Inv rt st ⋆ R)) m := by
      clear hm hmHeap
      framecalc [-FC.cell64_eq_bytes]
    have hlimbsLen : nObj.limbs.length < 2 ^ 64 := by
      rw [hcanon.2.2.2.2.2.2.1]; have := hcanon.2.2.2.2.2.2.2.2; omega
    have hszLe : (BitVec.ofNat 64 nObj.arrSize).toNat ≤ nObj.limbs.length := by
      rw [hszVal, hcanon.2.2.2.2.2.2.1]; exact hcanon.2.2.2.2.2.2.2.1
    refine nat_to_str_trim_limbs_wp Γ (Q := Q) (X := X) (k := fun cnBv => afterTrimExpr rt n cnBv)
      hszLe hlimbsLen hmArr fun cnBv hcnEq hcnLe => ?_
    rw [hszVal] at hcnEq hcnLe
    exact nat_to_str_after_trim_wp Γ hstr hmpz hsa hdec hfree hnMem hnAddr hcanon hwf hcnEq hcnLe
      hrc1 hm hbody

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
