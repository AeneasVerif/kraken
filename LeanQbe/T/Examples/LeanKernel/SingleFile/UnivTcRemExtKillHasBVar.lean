/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgImplicit
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Unconditional `LkTwoZoneExtInv` `lk_expr_has_loose_bvar` WP (ZERO `hNoSyn`!)
(`SingleFile/UnivTcRemExtKillHasBVar`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) general FrameCalc WP soundness proof for
real compiled `lk_expr_has_loose_bvar.body` directly on `LkTwoZoneExtInv` + `LkHeapWf H` +
`LiveExprIn H ep e`:

- **ZERO `LkExprBindFastOk` restriction!** Handles arbitrary expressions (including loose bvars,
  DAG sharing via `LkPtrPairSet`, dynamic stack growth, and OOM cleanup returning `2#32`).
- **ZERO `LkExprMemDet` / `LkNoNonMissingSyntaxMData`!** Uses `liveExprIn_func hwfH` directly over
  `LkHeapMap`, matching `UnivTcCicUnifiedWpExprEq`.
- **Read-only on `H` and `ext`!** Leaves `LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F`
  completely unchanged (preserving `LkAlgRcState`, `LkHeapPin`, `LkDfsExprAlloc`, and
  `LkHeapFVarsFreshForGen` trivially!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillHasBVar

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgImplicit
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcRemExtKillHasBVar leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers: `LiveExprIn H` Extraction, `PsetBufH`, & `LkDagWorkInvH` -/

local macro "call_spec_h " h:ident : tactic =>
  `(tactic| (apply wp_call_of_spec; apply $h; dsimp only [vals, Arg.val]))
local macro "wp_op_h" : tactic =>
  `(tactic| (rw [wp]; dsimp only [Op.wp, OpCode.wp, op2, lift2, liftCmp, CmpOp.evalBits, vals,
    Arg.val]))
local macro "fstep_h " t:term : tactic => `(tactic| (sym => fsteps; tactic => exact $t))
local macro "bv64" : term => `(BitVec.ofNat 64)
local macro "amIns" : term => `(AllocMap.insert)
local macro "SRG" : term => `(SameRegionsGeom)
local macro "MHI" : term => `(MultiHeapInv)

private abbrev Slot24sH := List (BitVec 64 × BitVec 64 × BitVec 64)
private abbrev PairWorkH := List (BitVec 64 × BitVec 64 × LkExpr)
private abbrev pairBsH {α : Type} (st : List (BitVec 64 × BitVec 64 × α)) (tl : List UInt8) :=
  bytes64 (lkPairWords st) ++ tl

private def lkExprWorkSizeH : PairWorkH → Nat
  | [] => 0
  | (_, _, e) :: rest => lkExprSize e + lkExprWorkSizeH rest

private theorem lkExprWorkSizeH_append (a b : PairWorkH) :
    lkExprWorkSizeH (a ++ b) = lkExprWorkSizeH a + lkExprWorkSizeH b := by
  induction a <;> simp [lkExprWorkSizeH, *, Nat.add_assoc]

private theorem lkHeapObjsMem_extract_h {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {m : Mem 64},
      p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m →
      ∃ R : Mem 64 → Prop, (o.atPtr p ⋆ R) m
  | [], _, _, _, hp, _, _ => absurd hp (List.not_mem_nil)
  | a :: rest, p, o, m, hp, ho, hm => by
    unfold lkHeapObjsMem at hm
    by_cases hpa : p = a
    · subst hpa; rw [ho] at hm; exact ⟨_, hm⟩
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact absurd rfl hpa
      · cases ha : H a with
        | none =>
          rw [ha] at hm
          exact False.elim ((sep_iff.mp hm).choose_spec.choose_spec.2.2.1)
        | some oa =>
          rw [ha] at hm
          obtain ⟨m1, m2, rfl, hdisj, h1, h2⟩ := sep_iff.mp hm
          obtain ⟨R, hR⟩ := lkHeapObjsMem_extract_h hp' ho h2
          exact ⟨oa.atPtr a ⋆ R, by
            have h := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hR⟩; fperm h⟩

private theorem sep_eq_lift_h {P R F : Mem 64 → Prop} {mR m : Mem 64}
    (h1 : (P ⋆ R) mR) (h2 : (F ⋆ Eq mR) m) : (P ⋆ (R ⋆ F)) m := by
  obtain ⟨mF, mR', rfl, hd, hF, rfl⟩ := sep_iff.mp h2
  have h1' : (F ⋆ (P ⋆ R)) (mF ∪ mR) := sep_iff.mpr ⟨mF, mR, rfl, hd, hF, h1⟩
  fperm h1'

private theorem liveCtor_obj_sep_h {H : LkHeapMap} {addrs : List (BitVec 64)} {mR : Mem 64}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hmR : lkHeapObjsMem H addrs mR)
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ (o : LkHeapObj) (R : Mem 64 → Prop),
      H p = some o ∧ p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      o.hdr.tag.toNat = tag ∧ o.hdr.other.toNat = objs.length ∧
      o.pay = .ctor objs sc ∧
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆
        bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length)) sc ⋆ R) mR := by
  rcases hc with ⟨hp0, hpNs, ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨R, hR⟩ := lkHeapObjsMem_extract_h ((hdom p).mp ⟨o, ho⟩) ho hmR
    dsimp only [LkHeapObj.atPtr] at hR; rw [hpay] at hR; dsimp only [LkObjPayload.atPtr] at hR
    rw [Nat.mul_comm objs.length 8] at hR
    exact ⟨o, region (p + BitVec.ofNat 64 (8 + 8 * objs.length + sc.length))
        (o.cap - (8 + 8 * objs.length + sc.length)) ⋆ R,
      ho, hp0, hpNs, ht, hoth, hpay, by fperm hR⟩
  · cases hp

private theorem liveExpr_ctor_h {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) :
    ∃ (objs : List (BitVec 64)) (tail : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty p (lkExprTag e).toNat objs
        (scalarToBytes i64 e.data ++ tail) := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact ⟨_, [], by simpa [lkExprTag] using hc⟩
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact ⟨_, [], by simpa [lkExprTag] using hc⟩
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, [], by simpa [lkExprTag] using hc⟩
  | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, by simpa [lkExprTag] using hc⟩
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, by simpa [lkExprTag] using hc⟩

private theorem liveExpr_bvr_spec_h {H : LkHeapMap} {addrs : List (BitVec 64)} {mR m : Mem 64}
    {F : Mem 64 → Prop} {p : BitVec 64} {e : LkExpr} {Q : Post [i64]} {X : XPost}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hmR : lkHeapObjsMem H addrs mR)
    (hobjWf : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hF : (F ⋆ Eq mR) m) (he : LiveExprIn H p e)
    (hQ : Q (bv64 (lkDataLooseBVarRange e.data), ()) m) :
    lkExprLooseBVarRangeSpec (p, ()) m Q X := by
  obtain ⟨objs, tail, hc⟩ := liveExpr_ctor_h he
  obtain ⟨o, R, ho, _, _, _, hoth, hpay, hmO⟩ := liveCtor_obj_sep_h hdom hmR hc
  have hwf := hobjWf p o ho; rw [hpay] at hwf
  have hlen8 : (scalarToBytes i64 e.data).length = 8 := scalarToBytes_length i64 e.data
  have hfit : (scalarToBytes i64 e.data ++ tail).length < 2 ^ 64 := by
    have := hwf.2.2.2.1; have := hwf.2.2.2.2; omega
  rw [bytes_append_split _ _ _ 8 hlen8 (by omega)] at hmO
  have hlt256 : objs.length < 256 := by rw [← hoth]; exact o.hdr.other.isLt
  have hshl : o.hdr.other.setWidth 64 <<< 3 = bv64 (8 * objs.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hoth,
      Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have haddr : p + 8#64 + (o.hdr.other.setWidth 64 <<< 3) =
      p + bv64 (8 + 8 * objs.length) := by
    rw [hshl, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : 8 + 8 * objs.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * objs.length < 2 ^ 64)]
  have hcell : bytes (p + bv64 (8 + 8 * objs.length)) (scalarToBytes i64 e.data) =
      cell64 (p + 8#64 + (o.hdr.other.setWidth 64 <<< 3)) e.data := by rw [haddr]; rfl
  rw [hcell] at hmO
  have hmL := sep_eq_lift_h (by fperm hmO :
    ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      cell64 (p + 8#64 + (o.hdr.other.setWidth 64 <<< 3)) e.data) ⋆ _) mR) hF
  exact ⟨o.hdr, e.data, _, by fperm hmL, hQ⟩

private theorem liveExpr_tag_spec_h {H : LkHeapMap} {addrs : List (BitVec 64)} {mR m : Mem 64}
    {F : Mem 64 → Prop} {p : BitVec 64} {e : LkExpr} {Q : Post [i32]} {X : XPost}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hmR : lkHeapObjsMem H addrs mR)
    (hF : (F ⋆ Eq mR) m) (he : LiveExprIn H p e)
    (hQ : Q (lkExprTag e, ()) m) : lkObjTagSpec (p, ()) m Q X := by
  obtain ⟨objs, tail, hc⟩ := liveExpr_ctor_h he
  obtain ⟨o, R, _, _, hpNs, ht, _, _, hmO⟩ := liveCtor_obj_sep_h hdom hmR hc
  have hmL := sep_eq_lift_h (by fperm hmO : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ _) mR) hF
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hpNs]; decide)]
  have hsw : o.hdr.tag.setWidth 32 = lkExprTag e := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := o.hdr.tag.isLt; omega), ht]
  exact ⟨o.hdr, _, hmL, hsw ▸ hQ⟩

private theorem liveExpr_unsh_spec_h {H : LkHeapMap} {addrs : List (BitVec 64)} {mR m : Mem 64}
    {F : Mem 64 → Prop} {p : BitVec 64} {e : LkExpr} {Q : Post [i32]} {X : XPost}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hmR : lkHeapObjsMem H addrs mR)
    (hF : (F ⋆ Eq mR) m) (he : LiveExprIn H p e)
    (hQ : ∀ b : BitVec 32, (b = 0#32 ∨ b = 1#32) → Q (b, ()) m) :
    lkIsLikelyUnsharedSpec (p, ()) m Q X := by
  obtain ⟨objs, tail, hc⟩ := liveExpr_ctor_h he
  obtain ⟨o, R, _, hp0, hpNs, _, _, _, hmO⟩ := liveCtor_obj_sep_h hdom hmR hc
  have hmL := sep_eq_lift_h (by fperm hmO : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ _) mR) hF
  dsimp only [lkIsLikelyUnsharedSpec]
  rw [ite_eq_right (by rw [hpNs]; decide)]
  refine ⟨o.hdr, _, hmL, hQ _ ?_⟩
  by_cases hrc : o.hdr.rc = 1#32 ∨ o.hdr.rc = 4294967295#32
  · rw [ite_eq_left hrc]; exact Or.inr rfl
  · rw [ite_eq_right hrc]; exact Or.inl rfl

private theorem liveCtor_get_spec_h {H : LkHeapMap} {addrs : List (BitVec 64)} {mR m : Mem 64}
    {F : Mem 64 → Prop} {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    {idx : BitVec 32} {Q : Post [i64]} {X : XPost}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) (hmR : lkHeapObjsMem H addrs mR)
    (hF : (F ⋆ Eq mR) m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hi : idx.toNat < objs.length)
    (hQ : Q (objs[idx.toNat]'hi, ()) m) : lkCtorGetSpec (p, idx, ()) m Q X := by
  obtain ⟨o, R, _, _, _, _, hoth, _, hmO⟩ := liveCtor_obj_sep_h hdom hmR hc
  have hlt256 : idx.toNat < 256 := by
    have := o.hdr.other.isLt; omega
  have hsp := array64_focus (p + 8#64) objs hi
  rw [hsp] at hmO
  have haddr : p + 8#64 + (idx.setWidth 64 <<< 3) = p + 8#64 + bv64 (8 * idx.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hmL := sep_eq_lift_h (by fperm hmO :
    (cell64 (p + 8#64 + bv64 (8 * idx.toNat)) (objs[idx.toNat]'hi) ⋆ _) mR) hF
  exact ⟨objs[idx.toNat]'hi, _, haddr.symm ▸ hmL, hQ⟩

private theorem liveExpr_bvar_unbox_h {H : LkHeapMap} {p ip : BitVec 64} {bi : Nat}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p 0 [ip] (scalarToBytes i64 (LkExpr.bvar bi).data))
    (hnat : LiveNatIn H ip bi) (hbi : bi < lkExprMaxBvr) :
    isTaggedScalar ip = true ∧ (ip >>> (1 : BitVec 64)).toNat = bi := by
  rcases hnat with (⟨hsm, rfl⟩ | ⟨hgt, _⟩) | ⟨_, _, _, _, hp, _⟩
  · unfold lkMaxSmallNat at hsm
    have hsc : isTaggedScalar (lkBox (bv64 bi)) = true := by
      unfold isTaggedScalar lkBox
      have h0 : ((bv64 bi <<< (1 : Nat)) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
          show (1#64 : BitVec 64).toNat = 1 from rfl, show (0#64 : BitVec 64).toNat = 0 from rfl,
          Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.pow_one]; omega
      rw [BitVec.and_or_distrib_right, h0]; decide
    have hunb : (lkBox (bv64 bi) >>> (1 : BitVec 64)).toNat = bi := by
      change (lkUnbox (lkBox (bv64 bi))).toNat = bi
      have h1 : ((bv64 bi <<< (1 : Nat)) ||| 1#64) = bv64 (2 * bi + 1) := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk; cases k with
        | zero =>
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
            show (0 : Nat) < 64 by omega, decide_true, Bool.true_and, Nat.testBit_zero]
          simp [show (2 * bi + 1) % 2 = 1 by omega]
        | succ j =>
          have hj : (1#64 : BitVec 64).getLsbD (j + 1) = false :=
            (by decide : ∀ k : Fin 63, (1#64 : BitVec 64).getLsbD (k.val + 1) = false)
              ⟨j, by omega⟩
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
            hj, Bool.or_false, hk, show j < 64 by omega, show ¬(j + 1 < 1) by omega,
            show j + 1 - 1 = j by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]
          rw [Nat.testBit_succ, show (2 * bi + 1) / 2 = bi by omega]
      unfold lkUnbox lkBox
      rw [h1, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    exact ⟨hsc, hunb⟩
  · unfold lkExprMaxBvr at hbi; unfold lkMaxSmallNat at hgt; omega
  · cases hp

private theorem liveExpr_bvr_eq_h {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) :
    e.structLooseBVarRange ≤ lkExprMaxBvr ∧
    lkDataLooseBVarRange e.data = e.structLooseBVarRange := by
  have hb := liveExprIn_bvarBounded he
  have hinv := lkExpr_data_invariant e hb
  exact ⟨by rw [← hinv.1]; unfold lkDataLooseBVarRange lkExprMaxBvr
            have := e.data.isLt; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega,
         hinv.1⟩

private theorem wp_cmp_eq32_true_h {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a b : BitVec 32} {t e : Expr Val Cont rs} (h : a = b) (ht : wp Γ Q X t m) :
    wp Γ Q X (.let_ (op2 (.cmp .eq i32) (Arg.var a) (Arg.imm b)) fun p =>
      .jnz (Arg.var p.fst) t e) m := by wp_op_h; rw [wp]; subst h; simp [ht]

private theorem wp_cmp_eq32_false_h {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a b : BitVec 32} {t e : Expr Val Cont rs} (h : a ≠ b) (he : wp Γ Q X e m) :
    wp Γ Q X (.let_ (op2 (.cmp .eq i32) (Arg.var a) (Arg.imm b)) fun p =>
      .jnz (Arg.var p.fst) t e) m := by wp_op_h; rw [wp]; simp [h, he]

private theorem wp_cmp_ne32_true_h {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a b : BitVec 32} {t e : Expr Val Cont rs} (h : a ≠ b) (ht : wp Γ Q X t m) :
    wp Γ Q X (.let_ (op2 (.cmp .ne i32) (Arg.var a) (Arg.imm b)) fun p =>
      .jnz (Arg.var p.fst) t e) m := by wp_op_h; rw [wp]; simp [h, ht]

private theorem wp_cmp_ne32_false_h {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a b : BitVec 32} {t e : Expr Val Cont rs} (h : a = b) (he : wp Γ Q X e m) :
    wp Γ Q X (.let_ (op2 (.cmp .ne i32) (Arg.var a) (Arg.imm b)) fun p =>
      .jnz (Arg.var p.fst) t e) m := by wp_op_h; rw [wp]; subst h; simp [he]

private theorem wp_pass_i64_h {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {J0 : Cont [i64]} {entry : Tup Cont [[i64]] → Expr Val Cont rs}
    (he : ∀ J : Cont [i64], (∀ v m', J0 (v, ()) m' → J (v, ()) m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .jump J0 (Arg.var p.fst, ())) .nil) entry) m :=
  wp_join_state1 (t := i64) (α := BitVec 64) id (fun v m' => J0 (v, ()) m') (fun _ _ _ h => h) he

private theorem wp_dead_join0_h {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (he : ∀ J : Cont [], wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join_state0 (α := Unit) (fun _ _ => False) (fun _ _ _ h => False.elim h) (fun J _ => he J)

private structure PsetBufH (psRaw : BitVec 64) (psCap : Nat) where
  entries : BitVec 64
  cap : BitVec 64
  len : BitVec 64
  es : Slot24sH
  allocCap : Nat

private def pLiveH (live0 : AllocMap) (psRaw : BitVec 64) (psCap : Nat) (stk : BitVec 64)
    (stkCap : Nat) (pb : PsetBufH psRaw psCap) : AllocMap :=
  let base := (amIns live0 psRaw psCap).insert stk stkCap
  if pb.entries = 0#64 then base else amIns base pb.entries pb.allocCap

private def PsetBufH.mem {psRaw : BitVec 64} {psCap : Nat} (pb : PsetBufH psRaw psCap) :
    Mem 64 → Prop :=
  lkPsetHdrMem psRaw pb.entries pb.cap pb.len ⋆
    lkSlot24BufFoot pb.entries pb.cap pb.es pb.allocCap ⋆ region (psRaw + 24#64) (psCap - 24)

private def PsetBufH.Wf {psRaw : BitVec 64} {psCap : Nat} (pb : PsetBufH psRaw psCap)
    (live0 : AllocMap) (stk : BitVec 64) : Prop :=
  24 ≤ psCap ∧ psCap ≤ 2 ^ 64 ∧ (pb.entries = 0#64 ↔ pb.cap = 0#64) ∧
  pb.len.toNat ≤ pb.cap.toNat ∧ pb.cap.toNat < 2 ^ 59 ∧
  (pb.entries ≠ 0#64 → pb.entries ≠ psRaw ∧ pb.entries ≠ stk ∧ live0 pb.entries = none ∧
    pb.es.length = pb.cap.toNat ∧ lkHmapCountUsed pb.es ≤ pb.len.toNat ∧
    pb.cap.toNat * 24 ≤ pb.allocCap ∧ pb.allocCap ≤ 2 ^ 64)

private def PsetBufH.Has {psRaw : BitVec 64} {psCap : Nat} (pb : PsetBufH psRaw psCap)
    (a b : BitVec 64) : Prop :=
  pb.entries ≠ 0#64 ∧ ∃ e ∈ pb.es, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b

private structure PsetStkWfH (regs0 regs : List RegionEntry) (live0 : AllocMap)
    (psRaw cap stk top : BitVec 64) (psCap stkCap : Nat) (pb : PsetBufH psRaw psCap)
    (st : PairWorkH) (tail : List UInt8) : Prop where
  geom : SRG regs0 regs
  stk0 : stk ≠ 0#64
  nePS : stk ≠ psRaw
  liveStk : live0 stk = none
  pbWf : pb.Wf live0 stk
  stLen : st.length = top.toNat
  topLe : top.toNat ≤ cap.toNat
  capPos : 0 < cap.toNat
  capLe : cap.toNat ≤ 0x01000000
  stkCapLe : 16 * cap.toNat ≤ stkCap
  totLen : 16 * st.length + tail.length = stkCap
  stkFit : stk.toNat + stkCap < 2 ^ 64

private abbrev PsetBrkStH (psRaw : BitVec 64) (psCap : Nat) :=
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
    List RegionEntry × Nat × PsetBufH psRaw psCap × List UInt8

private abbrev PsetLoopStH (psRaw : BitVec 64) (psCap : Nat) :=
  BitVec 64 × BitVec 64 × BitVec 64 × List RegionEntry × Nat ×
    PsetBufH psRaw psCap × PairWorkH × List UInt8

private abbrev PsetBrkInvH (regs0 : List RegionEntry) (live0 : AllocMap) (psRaw : BitVec 64)
    (psCap : Nat) (target : Bool) (b : PsetBrkStH psRaw psCap) : Prop :=
  let (_, stk, _, found, oom, regs, stkCap, pb, bs) := b
  SRG regs0 regs ∧ stk ≠ 0#64 ∧ stk ≠ psRaw ∧ live0 stk = none ∧
    bs.length = stkCap ∧ pb.Wf live0 stk ∧ (oom ≠ 0#32 ∨ found = if target then 1#32 else 0#32)

private theorem PsetStkWfH.bsLen {regs0 regs : List RegionEntry} {live0 : AllocMap}
    {psRaw cap stk top : BitVec 64} {psCap stkCap : Nat} {pb : PsetBufH psRaw psCap}
    {st : PairWorkH} {tail : List UInt8}
    (h : PsetStkWfH regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail) :
    (pairBsH st tail).length = stkCap := by
  rw [List.length_append, bytes64_length, lkPairWords_length]; have := h.totLen; omega

private theorem PsetStkWfH.upd {regs0 regs regs' : List RegionEntry} {live0 : AllocMap}
    {psRaw cap stk top : BitVec 64} {psCap stkCap : Nat} {pb pb' : PsetBufH psRaw psCap}
    {st : PairWorkH} {tail : List UInt8}
    (h : PsetStkWfH regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail)
    (hg : SRG regs0 regs') (hp : pb'.Wf live0 stk) :
    PsetStkWfH regs0 regs' live0 psRaw cap stk top psCap stkCap pb' st tail :=
  ⟨hg, h.stk0, h.nePS, h.liveStk, hp, h.stLen, h.topLe, h.capPos, h.capLe, h.stkCapLe, h.totLen,
    h.stkFit⟩

private theorem lkCell3_to_region24_h {p a b c : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ⋆ F) m) :
    (region p 24 ⋆ F) m := by
  have c2r : ∀ {q v : BitVec 64} {R : Mem 64 → Prop} {m1},
      (cell64 q v ⋆ R) m1 → (region q 8 ⋆ R) m1 := fun {q v _ _} h =>
    sep_mono (P := cell64 q v)
      (fun _ hc => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 v.toInt, hc.symm⟩) h
  have h1 := c2r (by fperm hm : (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ F)) m)
  have h2 := c2r (by fperm h1 : (cell64 (p + 8#64) b ⋆ (region p 8 ⋆ cell64 (p + 16#64) c ⋆ F)) m)
  have h3 := c2r (by fperm h2 : (cell64 (p + 16#64) c ⋆ (region p 8 ⋆ region (p + 8#64) 8 ⋆ F)) m)
  have h4 : (((region p 8 ⋆ region (p + 8#64) 8) ⋆ region (p + 16#64) 8) ⋆ F) m := by fperm h3
  rwa [region_merge_off (n := 16) (by bv_omega) rfl (by decide),
    region_merge_off (n := 24) (by bv_omega) rfl (by decide)] at h4

private theorem lkRegion_to_psetHdr_h {p : BitVec 64} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hle : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ F) m) :
    ∃ e0 c0 l0, (lkPsetHdrMem p e0 c0 l0 ⋆ region (p + 24#64) (cap - 24) ⋆ F) m := by
  have hsp : region p cap = (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) (cap - 24)) := by
    rw [region_split_at (a := 8) (by omega) hfit,
      region_split_at (p := p + 8#64) (a := 8) (by omega) (by omega),
      region_split_at (p := p + 8#64 + 8#64) (a := 8) (by omega) (by omega),
      show p + 8#64 + 8#64 = p + 16#64 by bv_omega,
      show p + 16#64 + 8#64 = p + 24#64 by bv_omega,
      show cap - 8 - 8 - 8 = cap - 24 by omega]; ac_rfl
  rw [hsp] at hm
  have st : ∀ {q : BitVec 64} {R : Mem 64 → Prop}, (region q 8 ⋆ R) m → ∃ v, (cell64 q v ⋆ R) m :=
    fun h => sep_ex_l.mp (sep_mono (P' := fun m' => ∃ v : BitVec 64, cell64 _ v m')
      (fun _ => region_to_cell_bits (b := 8)) h)
  obtain ⟨e0, hm1⟩ := st (by fperm hm : (region p 8 ⋆ (region (p + 8#64) 8 ⋆
    region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m)
  obtain ⟨c0, hm2⟩ := st (by fperm hm1 : (region (p + 8#64) 8 ⋆ (cell64 p e0 ⋆
    region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m)
  obtain ⟨l0, hm3⟩ := st (by fperm hm2 : (region (p + 16#64) 8 ⋆ (cell64 p e0 ⋆
    cell64 (p + 8#64) c0 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m)
  exact ⟨e0, c0, l0, by unfold lkPsetHdrMem; fperm hm3⟩

private theorem lkPsetHdr_to_region_h {p e0 c0 l0 : BitVec 64} {cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hle : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (lkPsetHdrMem p e0 c0 l0 ⋆ region (p + 24#64) (cap - 24) ⋆ F) m) :
    (region p cap ⋆ F) m := by
  unfold lkPsetHdrMem at hm
  have h1 := lkCell3_to_region24_h (by fperm hm : ((cell64 p e0 ⋆ cell64 (p + 8#64) c0 ⋆
    cell64 (p + 16#64) l0) ⋆ (region (p + 24#64) (cap - 24) ⋆ F)) m)
  have h2 : ((region p 24 ⋆ region (p + 24#64) (cap - 24)) ⋆ F) m := by fperm h1
  rwa [region_merge_off (n := cap) rfl (by omega) hfit] at h2

private theorem lkSlot24Array_to_region_h : ∀ (p : BitVec 64) (es : Slot24sH) (F : Mem 64 → Prop)
    (m : Mem 64), es.length * 24 ≤ 2 ^ 64 → (lkSlot24Array p es ⋆ F) m →
    (region p (es.length * 24) ⋆ F) m
  | _, [], _, _, _, hm => by simp [region_zero, lkSlot24Array] at hm ⊢; exact hm
  | p, e :: es, F, m, hfit, hm => by
    simp only [lkSlot24Array, lkSlot24Cell] at hm
    have h1 := lkCell3_to_region24_h (by fperm hm : ((cell64 p e.1 ⋆ cell64 (p + 8#64) e.2.1 ⋆
      cell64 (p + 16#64) e.2.2) ⋆ (lkSlot24Array (p + 24#64) es ⋆ F)) m)
    have h2 := lkSlot24Array_to_region_h (p + 24#64) es (region p 24 ⋆ F) m
      (by simp at hfit; omega) (by fperm h1)
    have h3 : ((region p 24 ⋆ region (p + 24#64) (es.length * 24)) ⋆ F) m := by fperm h2
    rwa [region_merge_off (n := (e :: es).length * 24) rfl (by simp; omega) hfit] at h3

private theorem lkSlot24Buf_to_region_h {p cap : BitVec 64} {es : Slot24sH} {allocCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (he0 : p ≠ 0#64) (hlen : es.length = cap.toNat)
    (hle : cap.toNat * 24 ≤ allocCap) (hfit : allocCap ≤ 2 ^ 64)
    (hm : (lkSlot24BufFoot p cap es allocCap ⋆ F) m) : (region p allocCap ⋆ F) m := by
  unfold lkSlot24BufFoot at hm; rw [ite_eq_right he0] at hm
  have h1 := lkSlot24Array_to_region_h p es (region (p + bv64 (cap.toNat * 24))
    (allocCap - cap.toNat * 24) ⋆ F) m (by omega) (by fperm hm)
  rw [hlen] at h1; have h2 : ((region p (cap.toNat * 24) ⋆ region (p + bv64 (cap.toNat * 24))
    (allocCap - cap.toNat * 24)) ⋆ F) m := by fperm h1
  rwa [region_merge_off (n := allocCap) rfl (by omega) hfit] at h2

private theorem allocMap_erase_insert_self_h (M : AllocMap) (p : BitVec 64) (c : Nat)
    (hnone : M p = none) : (amIns M p c).erase p = M := by
  funext q; unfold AllocMap.erase AllocMap.insert; by_cases hq : q = p <;> simp [hq, hnone]

private theorem allocMap_insert_comm_h (M : AllocMap) {p q : BitVec 64} {cp cq : Nat}
    (hne : p ≠ q) : amIns (amIns M p cp) q cq = amIns (amIns M q cq) p cp := by
  funext r; unfold AllocMap.insert
  by_cases hrp : r = p <;> by_cases hrq : r = q <;> simp [hrp, hrq, hne, hne.symm]

private theorem psetStkLive_stk_some_h {live0 : AllocMap} {psRaw stk : BitVec 64}
    {psCap stkCap : Nat} {pb : PsetBufH psRaw psCap} (hwf : pb.Wf live0 stk) :
    pLiveH live0 psRaw psCap stk stkCap pb stk = some stkCap := by
  unfold pLiveH; by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he]; simp [AllocMap.insert]
  · rw [ite_eq_right he]; simp [AllocMap.insert, (hwf.2.2.2.2.2 he).2.1.symm]

private theorem psetStkLive_erase_stk_h {live0 : AllocMap} {psRaw stk : BitVec 64}
    {psCap stkCap : Nat} {pb : PsetBufH psRaw psCap} (hnePS : stk ≠ psRaw)
    (hliveStk : live0 stk = none) (hwf : pb.Wf live0 stk) :
    (pLiveH live0 psRaw psCap stk stkCap pb).erase stk =
      if pb.entries = 0#64 then amIns live0 psRaw psCap
      else amIns (amIns live0 psRaw psCap) pb.entries pb.allocCap := by
  unfold pLiveH; by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he, ite_eq_left he]
    exact allocMap_erase_insert_self_h _ _ _ (by simp [AllocMap.insert, hnePS, hliveStk])
  · rw [ite_eq_right he, ite_eq_right he]; have hneE := (hwf.2.2.2.2.2 he).2.1
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases hq : q = stk <;> by_cases hqe : q = pb.entries <;>
      simp [hq, hqe, hneE, hneE.symm, hnePS, hliveStk]

private theorem psetStkLive_realloc_h {live0 : AllocMap} {psRaw stk np : BitVec 64}
    {psCap stkCap newStkCap : Nat} {pb : PsetBufH psRaw psCap} (hnePS : stk ≠ psRaw)
    (hliveStk : live0 stk = none) (hwf : pb.Wf live0 stk)
    (hnoneNp : (pLiveH live0 psRaw psCap stk stkCap pb).erase stk np = none) :
    np ≠ psRaw ∧ live0 np = none ∧ pb.Wf live0 np ∧
    amIns ((pLiveH live0 psRaw psCap stk stkCap pb).erase stk) np newStkCap =
      pLiveH live0 psRaw psCap np newStkCap pb := by
  rw [psetStkLive_erase_stk_h hnePS hliveStk hwf] at hnoneNp ⊢
  by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he] at hnoneNp ⊢
    have hnpPS : np ≠ psRaw := fun h => by subst h; simp [AllocMap.insert] at hnoneNp
    exact ⟨hnpPS, by simpa [AllocMap.insert, hnpPS] using hnoneNp,
      ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, fun h => absurd he h⟩,
      by unfold pLiveH; rw [ite_eq_left he]⟩
  · rw [ite_eq_right he] at hnoneNp ⊢
    have hnpE : np ≠ pb.entries := fun h => by subst h; simp [AllocMap.insert] at hnoneNp
    have hnpPS : np ≠ psRaw := fun h => by subst h; simp [AllocMap.insert, hnpE] at hnoneNp
    refine ⟨hnpPS, by simpa [AllocMap.insert, hnpE, hnpPS] using hnoneNp,
      ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, fun h =>
        let h' := hwf.2.2.2.2.2 h; ⟨h'.1, hnpE.symm, h'.2.2⟩⟩,
      by unfold pLiveH; rw [ite_eq_right he]; exact allocMap_insert_comm_h _ hnpE.symm⟩

private theorem lkPsetHdr_free_step_h {rt psRaw : BitVec 64} {regs : List RegionEntry}
    {live0 : AllocMap} {psCap : Nat} {F : Mem 64 → Prop} {mR m : Mem 64} {Q : Post []} {X : XPost}
    (hps0 : psRaw ≠ 0#64) (hlivePS : live0 psRaw = none) (hps24 : 24 ≤ psCap)
    (hpsLt : psCap ≤ 2 ^ 64)
    (hm : (MHI rt regs (amIns live0 psRaw psCap) ⋆ lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆
      region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR) m)
    (hQ : ∀ regs' m', SRG regs regs' → (MHI rt regs' live0 ⋆ F ⋆ Eq mR) m' → Q () m') :
    c0MheapFreeSpec (rt, psRaw, ()) m Q X := by
  have hmr := lkPsetHdr_to_region_h hps24 hpsLt (by fperm hm :
    (lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆
      (MHI rt regs (amIns live0 psRaw psCap) ⋆ F ⋆ Eq mR)) m)
  refine ⟨regs, amIns live0 psRaw psCap, F ⋆ Eq mR, ?_⟩; rw [ite_eq_right hps0]
  refine ⟨psCap, by simp [AllocMap.insert], by fperm hmr, fun r' m' hg hm' =>
    hQ r' m' hg (by rw [allocMap_erase_insert_self_h _ _ _ hlivePS] at hm'; fperm hm')⟩

private theorem lkPsetBufH_brk_wp {Γ : Env} (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDestroy : Γ.Has "lk_pset_destroy" lkPsetDestroySpec) {rt psRaw : BitVec 64} {target : Bool}
    {regs0 : List RegionEntry} {live0 : AllocMap} {psCap : Nat} {b : PsetBrkStH psRaw psCap}
    {F : Mem 64 → Prop} {mR m : Mem 64} {Q : Post [i32]} {X : XPost} (hps0 : psRaw ≠ 0#64)
    (hlivePS : live0 psRaw = none) (hinv : PsetBrkInvH regs0 live0 psRaw psCap target b)
    (hm : (MHI rt b.2.2.2.2.2.1 (pLiveH live0 psRaw psCap b.2.1 b.2.2.2.2.2.2.1
      b.2.2.2.2.2.2.2.1) ⋆ bytes b.2.1 b.2.2.2.2.2.2.2.2 ⋆ b.2.2.2.2.2.2.2.1.mem ⋆ F ⋆ Eq mR) m)
    (hQ0 : ∀ res regs' m', SRG regs0 regs' → (MHI rt regs' live0 ⋆ F ⋆ Eq mR) m' →
      (res = (if target then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var b.2.1, ())
      fun _ => .call (as := [i64, i64]) (bs := []) "lk_pset_destroy" (Arg.var rt, Arg.var psRaw, ())
      fun _ => .call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var psRaw, ())
      fun _ => .group (sig := [[i32]]) (fun _ => .cons (fun p => .ret (Arg.var p.fst, ())) .nil)
      fun Js => .let_ (op2 (.cmp .ne i32) (Arg.var b.2.2.2.2.1) (Arg.imm 0)) fun p =>
        .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 2, ()))
          (.jump Js.fst (Arg.var b.2.2.2.1, ()))) m := by
  rcases b with ⟨_, stk, _, found, oom, regs, stkCap, pb, bs⟩; dsimp only at hm
  rcases hinv with ⟨hgeom, hstk0, hnePS, hliveStk, hlen, hwf, hres⟩
  call_spec_h hFree; dsimp only [c0MheapFreeSpec]
  refine ⟨regs, pLiveH live0 psRaw psCap stk stkCap pb, pb.mem ⋆ F ⋆ Eq mR, ?_⟩
  rw [ite_eq_right hstk0]
  refine ⟨stkCap, psetStkLive_stk_some_h hwf, bytes_to_region_sep hlen (by fperm hm),
    fun regs1 m1 hgeom1 hm1 => ?_⟩
  rw [psetStkLive_erase_stk_h hnePS hliveStk hwf] at hm1; call_spec_h hDestroy
  dsimp only [lkPsetDestroySpec]
  have finishPS : ∀ regs2 m2, SRG regs1 regs2 → (MHI rt regs2 (amIns live0 psRaw psCap) ⋆
      lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR) m2 →
      wp Γ Q X (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var psRaw, ())
        fun _ => .group (sig := [[i32]]) (fun _ => .cons (fun p => .ret (Arg.var p.fst, ())) .nil)
          fun Js => .let_ (op2 (.cmp .ne i32) (Arg.var oom) (Arg.imm 0)) fun p =>
            .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 2, ())) (.jump Js.fst (Arg.var found, ())))
        m2 := fun regs2 m2 hgeom2 hm2 => by
    call_spec_h hFree
    refine lkPsetHdr_free_step_h hps0 hlivePS hwf.1 hwf.2.1 hm2 fun r3 m3 hg3 hm3 => ?_
    have hgt := SameRegionsGeom.trans hgeom
      (SameRegionsGeom.trans (SameRegionsGeom.trans hgeom1 hgeom2) hg3)
    refine wp_join_state1 (t := i32) (α := BitVec 32) id (fun r m' => m' = m3 ∧
      (r = (if target then 1#32 else 0#32) ∨ r = 2#32))
      (fun _ r _ ⟨hmE, hr⟩ => hmE ▸ hQ0 r r3 m3 hgt hm3 hr) fun _ hJ => ?_
    by_cases ho : oom = 0#32
    · exact wp_cmp_ne32_false_h ho (hJ found m3 ⟨rfl, Or.inl (hres.resolve_left fun h => h ho)⟩)
    · exact wp_cmp_ne32_true_h ho (hJ 2#32 m3 ⟨rfl, Or.inr rfl⟩)
  by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he] at hm1
    refine ⟨regs1, amIns live0 psRaw psCap, pb.entries, pb.cap, pb.len,
      region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR, ?_⟩
    rw [ite_eq_left he]; unfold PsetBufH.mem lkSlot24BufFoot at hm1; rw [ite_eq_left he] at hm1
    exact ⟨by rw [← he]; fperm hm1, fun m2 hm2 => finishPS regs1 m2 (SameRegionsGeom.refl regs1)
      (by fperm hm2)⟩
  · rw [ite_eq_right he] at hm1; have hE := hwf.2.2.2.2.2 he; unfold PsetBufH.mem at hm1
    have hm1r := lkSlot24Buf_to_region_h he hE.2.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2 (by fperm hm1 :
      (lkSlot24BufFoot pb.entries pb.cap pb.es pb.allocCap ⋆
        (MHI rt regs1 (amIns (amIns live0 psRaw psCap) pb.entries pb.allocCap) ⋆
         lkPsetHdrMem psRaw pb.entries pb.cap pb.len ⋆ region (psRaw + 24#64) (psCap - 24) ⋆
         F ⋆ Eq mR)) m1)
    refine ⟨regs1, amIns (amIns live0 psRaw psCap) pb.entries pb.allocCap, pb.entries, pb.cap,
      pb.len, region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR, ?_⟩; rw [ite_eq_right he]
    refine ⟨pb.allocCap, by simp [AllocMap.insert], by fperm hm1r, fun r2 m2 hg2 hm2 => ?_⟩
    rw [allocMap_erase_insert_self_h _ _ _ (by simp [AllocMap.insert, hE.1, hE.2.2.1])] at hm2
    exact finishPS r2 m2 hg2 (by fperm hm2)

private theorem lkPsetBufH_insert_step {rt psRaw stk a b : BitVec 64} {regs : List RegionEntry}
    {live0 : AllocMap} {psCap stkCap : Nat} {pb : PsetBufH psRaw psCap} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost} (hwf : pb.Wf live0 stk)
    (hm : (MHI rt regs (pLiveH live0 psRaw psCap stk stkCap pb) ⋆ pb.mem ⋆ R) m)
    (hQ : ∀ (r : BitVec 32) (regs' : List RegionEntry) (pb' : PsetBufH psRaw psCap) (m' : Mem 64),
      SRG regs regs' → pb'.Wf live0 stk →
      (MHI rt regs' (pLiveH live0 psRaw psCap stk stkCap pb') ⋆ pb'.mem ⋆ R) m' →
      ((r = 2#32) ∨ (r = 0#32 ∧ pb.Has a b ∧ (∀ x y, pb'.Has x y ↔ pb.Has x y)) ∨
       (r = 1#32 ∧ ∀ x y, pb'.Has x y ↔ (x = a ∧ y = b) ∨ pb.Has x y)) → Q (r, ()) m') :
    lkPsetInsertStrongSpec (rt, psRaw, a, b, ()) m Q X := by
  dsimp only [lkPsetInsertStrongSpec]; have hliveE : pb.entries ≠ 0#64 →
      pLiveH live0 psRaw psCap stk stkCap pb pb.entries = some pb.allocCap := fun he => by
    unfold pLiveH; rw [ite_eq_right he]; simp [AllocMap.insert]
  refine ⟨regs, pLiveH live0 psRaw psCap stk stkCap pb, pb.entries, pb.cap, pb.len, pb.es,
    pb.allocCap, region (psRaw + 24#64) (psCap - 24) ⋆ R, hwf.2.2.1, fun he =>
      let hE := hwf.2.2.2.2.2 he
      ⟨hE.2.2.2.1, hwf.2.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2, hliveE he⟩,
    by unfold PsetBufH.mem at hm; fperm hm, ?_⟩
  by_cases hhit : pb.entries ≠ 0#64 ∧
      lkPsetProbeAux pb.es (pb.cap - 1#64) a b (lkHashPair a b &&& (pb.cap - 1#64))
        pb.cap.toNat = true
  · rw [ite_eq_left hhit]; exact hQ 0#32 regs pb m (SameRegionsGeom.refl regs) hwf hm (Or.inr
      (Or.inl ⟨rfl, ⟨hhit.1, lkPsetProbeAux_true_mem _ _ _ _ _ _ hhit.2⟩, fun _ _ => Iff.rfl⟩))
  rw [ite_eq_right hhit]
  rintro r m' (⟨rfl, _, hm'⟩ | ⟨regs1, live1, entries1, cap1, es1, allocCap1, hgeom1, he1, hc1,
    hes1, hcapLt1, hle1, hfit1, _, hcnt1, hmem1, hnoReh, hReh, hmatch⟩)
  · exact hQ 2#32 regs pb m' (SameRegionsGeom.refl regs) hwf (by unfold PsetBufH.mem; fperm hm')
      (Or.inl rfl)
  have hBase : entries1 ≠ psRaw ∧ entries1 ≠ stk ∧ live0 entries1 = none ∧
      live1 = pLiveH live0 psRaw psCap stk stkCap ⟨entries1, cap1, pb.len, es1, allocCap1⟩ ∧
      pb.len.toNat < cap1.toNat := by
    by_cases hre : pb.cap = 0#64 ∨ pb.cap.ult ((pb.len + 1#64) * 2#64) = true
    · obtain ⟨hnone1, hlenLt1, _, hlive1Eq⟩ := hReh hre
      have hbaseNone : ((amIns live0 psRaw psCap).insert stk stkCap) entries1 = none ∧
          live1 = pLiveH live0 psRaw psCap stk stkCap ⟨entries1, cap1, pb.len, es1,
            allocCap1⟩ := by
        rw [hlive1Eq]; unfold pLiveH at hnone1 ⊢; by_cases he : pb.entries = 0#64
        · rw [ite_eq_left he] at hnone1; rw [ite_eq_left he, ite_eq_left he, ite_eq_right he1]
          exact ⟨hnone1, rfl⟩
        · rw [ite_eq_right he] at hnone1; rw [ite_eq_right he, ite_eq_right he, ite_eq_right he1]
          have hneE : entries1 ≠ pb.entries := fun h => by subst h; simp [AllocMap.insert] at hnone1
          have hE := hwf.2.2.2.2.2 he; refine ⟨by simpa [AllocMap.insert, hneE] using hnone1, ?_⟩
          funext q; unfold AllocMap.erase AllocMap.insert
          by_cases hq : q = pb.entries <;> by_cases hq1 : q = entries1 <;>
            simp [hq, hq1, hneE, hneE.symm, hE.1, hE.2.1, hE.2.2.1]
      have hneStk : entries1 ≠ stk := fun h => by subst h; simp [AllocMap.insert] at hbaseNone
      have hnePS : entries1 ≠ psRaw := fun h => by
        subst h; simp [AllocMap.insert, hneStk] at hbaseNone
      exact ⟨hnePS, hneStk, by simpa [AllocMap.insert, hneStk, hnePS] using hbaseNone.1,
        hbaseNone.2, hlenLt1⟩
    · have hc0 : pb.cap ≠ 0#64 := fun h => hre (Or.inl h)
      have hgf : pb.cap.ult ((pb.len + 1#64) * 2#64) = false :=
        Bool.eq_false_iff.mpr fun h => hre (Or.inr h)
      obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := hnoReh hc0 hgf
      have hE := hwf.2.2.2.2.2 (fun h => hc0 (hwf.2.2.1.mp h))
      have hlen1 : pb.len.toNat < pb.cap.toNat := by
        have := hwf.2.2.2.2.1; have := hwf.2.2.2.1
        have hmul : ((pb.len + 1#64) * 2#64).toNat = (pb.len.toNat + 1) * 2 := by
          rw [BitVec.toNat_mul, bv64_add1_toNat (by omega),
            show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
        unfold BitVec.ult at hgf; rw [hmul] at hgf; simp only [decide_eq_false_iff_not] at hgf
        omega
      exact ⟨hE.1, hE.2.1, hE.2.2.1, rfl, hlen1⟩
  obtain ⟨hnePS, hneStk, h0, hlive1Eq, hlenLt1⟩ := hBase
  have hcntLe : lkHmapCountUsed es1 ≤ pb.len.toNat := by
    rw [hcnt1]; split
    · exact Nat.zero_le _
    · rename_i he0; exact (hwf.2.2.2.2.2 he0).2.2.2.2.1
  let pbN : PsetBufH psRaw psCap := ⟨entries1, cap1, pb.len, es1, allocCap1⟩
  have hwfN : pbN.Wf live0 stk := ⟨hwf.1, hwf.2.1, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩,
    by dsimp [pbN]; omega, hcapLt1, fun _ => ⟨hnePS, hneStk, h0, hes1, hcntLe, hle1, hfit1⟩⟩
  cases hpr : lkPsetInsProbe es1 cap1 a b with
  | none =>
    rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hm'⟩
    exact hQ 2#32 regs1 pbN m' hgeom1 hwfN
      (by rw [hlive1Eq] at hm'; unfold PsetBufH.mem; dsimp only [pbN]; fperm hm') (Or.inl rfl)
  | some opt =>
    cases opt with
    | none =>
      rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hm'⟩
      refine hQ 0#32 regs1 pbN m' hgeom1 hwfN
        (by rw [hlive1Eq] at hm'; unfold PsetBufH.mem; dsimp only [pbN]; fperm hm')
        (Or.inr (Or.inl ⟨rfl, (hmem1 a b).mp (lkPsetInsProbe_some_none_mem hpr), fun x y => by
          unfold PsetBufH.Has; dsimp only [pbN]; simp only [he1, ne_eq, not_false_eq_true, true_and]
          exact hmem1 x y⟩))
    | some dst =>
      rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hdstLt, hdst0, hm'⟩
      let pb' : PsetBufH psRaw psCap :=
        ⟨entries1, cap1, pb.len + 1#64, es1.set dst.toNat (a, b, 1#64), allocCap1⟩
      have hdstB : dst.toNat < es1.length := by omega
      rw [getD_eq_getElem hdstB] at hdst0
      have hl1 : (pb.len + 1#64).toNat = pb.len.toNat + 1 := bv64_add1_toNat (by omega)
      have hcnt' : lkHmapCountUsed (es1.set dst.toNat (a, b, 1#64)) ≤ (pb.len + 1#64).toNat := by
        rw [lkHmapCountUsed_set_zero hdstB hdst0, hl1]; omega
      refine hQ 1#32 regs1 pb' m' hgeom1 ⟨hwf.1, hwf.2.1, ⟨fun h => absurd h he1,
          fun h => absurd h hc1⟩, by change (pb.len + 1#64).toNat ≤ cap1.toNat; rw [hl1]; omega,
          hcapLt1, fun _ => ⟨hnePS, hneStk, h0, by dsimp [pb']; simp [hes1], hcnt', hle1, hfit1⟩⟩
        (by rw [hlive1Eq] at hm'; unfold PsetBufH.mem; dsimp only [pb']; fperm hm')
        (Or.inr (Or.inr ⟨rfl, fun x y => ?_⟩))
      unfold PsetBufH.Has; dsimp only [pb']; simp only [he1, ne_eq, not_false_eq_true, true_and]
      constructor
      · rintro ⟨e, he, hst, rfl, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he; rw [List.length_set] at hj
        by_cases hji : j = dst.toNat
        · subst hji; rw [List.getElem_set_self] at *; exact Or.inl ⟨rfl, rfl⟩
        · rw [List.getElem_set_ne (Ne.symm hji)] at hst ⊢
          exact Or.inr ((hmem1 _ _).mp ⟨es1[j]'hj, List.getElem_mem hj, hst, rfl, rfl⟩)
      · rintro (⟨rfl, rfl⟩ | hhas)
        · have h := List.getElem_mem (l := es1.set dst.toNat (x, y, 1#64)) (n := dst.toNat)
            (by simp [hdstB])
          rw [List.getElem_set_self] at h; exact ⟨(x, y, 1#64), h, rfl, rfl, rfl⟩
        · obtain ⟨e, he, hst, h1, h2⟩ := (hmem1 x y).mpr hhas
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hji : j ≠ dst.toNat := fun heq => by subst heq; rw [hdst0] at hst; cases hst
          have h := List.getElem_mem (l := es1.set dst.toNat (a, b, 1#64)) (n := j) (by simp [hj])
          rw [List.getElem_set_ne (Ne.symm hji)] at h; exact ⟨es1[j]'hj, h, hst, h1, h2⟩

private def LkDagWorkInvH {psRaw : BitVec 64} {psCap : Nat} (H : LkHeapMap)
    (target : Bool) (pb : PsetBufH psRaw psCap) (st : PairWorkH) : Prop :=
  if target = false then ∀ x ∈ st, x.2.2.hasLooseBVar x.2.1.toNat = false
  else ∃ x ∈ st, x.2.2.hasLooseBVar x.2.1.toNat = true ∧
    ∀ p w e', pb.Has p w → LiveExprIn H p e' → e'.hasLooseBVar w.toNat = true →
      lkExprSize x.2.2 < lkExprSize e'

private theorem lkDagWorkInvH_init {psRaw : BitVec 64} {psCap : Nat} {H : LkHeapMap}
    {ep w : BitVec 64} {e0 : LkExpr} :
    LkDagWorkInvH (psRaw := psRaw) (psCap := psCap) H (e0.hasLooseBVar w.toNat)
      ⟨0#64, 0#64, 0#64, [], 0⟩ [(ep, w, e0)] := by
  unfold LkDagWorkInvH; cases h : e0.hasLooseBVar w.toNat
  · simp [h]
  · simp only [Bool.true_eq_false, ↓reduceIte]
    exact ⟨(ep, w, e0), by simp, h, fun _ _ _ hhas => absurd rfl hhas.1⟩

private theorem lkDagWorkInvH_nil_false {psRaw : BitVec 64} {psCap : Nat} {H : LkHeapMap}
    {target : Bool} {pb : PsetBufH psRaw psCap} (h : LkDagWorkInvH H target pb []) :
    target = false := by unfold LkDagWorkInvH at h; cases target <;> simp at h ⊢

private theorem lkDagWorkInvH_true_of_mem {psRaw : BitVec 64} {psCap : Nat} {H : LkHeapMap}
    {target : Bool} {pb : PsetBufH psRaw psCap} {st : PairWorkH}
    {x : BitVec 64 × BitVec 64 × LkExpr} (hinv : LkDagWorkInvH H target pb st) (hmem : x ∈ st)
    (ht : x.2.2.hasLooseBVar x.2.1.toNat = true) : target = true := by
  cases target
  · unfold LkDagWorkInvH at hinv; simp only [↓reduceIte] at hinv; have := hinv x hmem; simp_all
  · rfl

private theorem lkDagWorkInvH_skip_false {psRaw : BitVec 64} {psCap : Nat} {H : LkHeapMap}
    {target : Bool} {pb : PsetBufH psRaw psCap} {stInit : PairWorkH} {cp w : BitVec 64}
    {cur : LkExpr} (hinv : LkDagWorkInvH H target pb (stInit ++ [(cp, w, cur)]))
    (hf : cur.hasLooseBVar w.toNat = false) : LkDagWorkInvH H target pb stInit := by
  unfold LkDagWorkInvH at hinv ⊢; cases target
  · simp only [↓reduceIte] at hinv ⊢; exact fun x hx => hinv x (List.mem_append_left _ hx)
  · simp only [Bool.true_eq_false, ↓reduceIte] at hinv ⊢
    rcases hinv with ⟨x, hx, hxt, hmin⟩; rcases List.mem_append.mp hx with hL | hR
    · exact ⟨x, hL, hxt, hmin⟩
    · simp at hR; subst hR; simp_all

private theorem lkDagWorkInvH_skip_cached {psRaw : BitVec 64} {psCap : Nat} {H : LkHeapMap}
    {target : Bool} {pb pb' : PsetBufH psRaw psCap} {stInit : PairWorkH} {cp w : BitVec 64}
    {cur : LkExpr} (hinv : LkDagWorkInvH H target pb (stInit ++ [(cp, w, cur)]))
    (hcur : LiveExprIn H cp cur) (hhas : pb.Has cp w) (heqv : ∀ x y, pb'.Has x y ↔ pb.Has x y) :
    LkDagWorkInvH H target pb' stInit := by
  unfold LkDagWorkInvH at hinv ⊢; cases target
  · simp only [↓reduceIte] at hinv ⊢; exact fun x hx => hinv x (List.mem_append_left _ hx)
  · simp only [Bool.true_eq_false, ↓reduceIte] at hinv ⊢
    rcases hinv with ⟨x, hx, hxt, hmin⟩; rcases List.mem_append.mp hx with hL | hR
    · exact ⟨x, hL, hxt, fun p w' e' hp => hmin p w' e' ((heqv p w').mp hp)⟩
    · simp at hR; subst hR; dsimp only at hxt hmin; have := hmin cp w cur hhas hcur hxt; omega

private theorem lkDagWorkInvH_expand {psRaw : BitVec 64} {psCap : Nat} {H : LkHeapMap}
    {target : Bool} {pb pb' : PsetBufH psRaw psCap} {stInit children : PairWorkH}
    {cp w : BitVec 64} {cur : LkExpr} (hwfH : LkHeapWf H)
    (hinv : LkDagWorkInvH H target pb (stInit ++ [(cp, w, cur)])) (hcur : LiveExprIn H cp cur)
    (hchEq : cur.hasLooseBVar w.toNat = children.any (fun c => c.2.2.hasLooseBVar c.2.1.toNat))
    (hchRk : ∀ c ∈ children, lkExprSize c.2.2 < lkExprSize cur)
    (hpb : ∀ p v, pb'.Has p v → (p = cp ∧ v = w) ∨ pb.Has p v) :
    LkDagWorkInvH H target pb' (stInit ++ children) := by
  unfold LkDagWorkInvH at hinv ⊢; cases target
  · simp only [↓reduceIte] at hinv ⊢; intro x hx
    rcases List.mem_append.mp hx with hL | hR
    · exact hinv x (List.mem_append_left _ hL)
    · have hf := hinv (cp, w, cur) (by simp); dsimp only at hf; rw [hchEq] at hf
      cases hc : x.2.2.hasLooseBVar x.2.1.toNat
      · rfl
      · rw [List.any_eq_true.mpr ⟨x, hR, hc⟩] at hf; exact Bool.noConfusion hf
  · simp only [Bool.true_eq_false, ↓reduceIte] at hinv ⊢; rcases hinv with ⟨x, hx, hxt, hmin⟩
    let Goal := ∃ y ∈ stInit ++ children, y.2.2.hasLooseBVar y.2.1.toNat = true ∧
      ∀ p v e', pb'.Has p v → LiveExprIn H p e' → e'.hasLooseBVar v.toNat = true →
        lkExprSize y.2.2 < lkExprSize e'
    have mkX : x ∈ stInit → (∀ e', LiveExprIn H cp e' → e'.hasLooseBVar w.toNat = true →
        lkExprSize x.2.2 < lkExprSize e') → Goal := fun hL hG =>
      ⟨x, List.mem_append_left _ hL, hxt, fun p v e' hp he' heT =>
        (hpb p v hp).elim (fun ⟨rfl, rfl⟩ => hG e' he' heT) (fun hold => hmin p v e' hold he' heT)⟩
    by_cases hcurT : cur.hasLooseBVar w.toNat = true
    · rw [hcurT] at hchEq; obtain ⟨c, hcMem, hcT⟩ := List.any_eq_true.mp hchEq.symm
      have hcRk := hchRk c hcMem
      have mkC : lkExprSize c.2.2 ≤ lkExprSize x.2.2 → Goal := fun hle =>
        ⟨c, List.mem_append_right _ hcMem, hcT, fun p v e' hp he' heT => by
          rcases hpb p v hp with ⟨rfl, rfl⟩ | hold
          · rw [liveExprIn_func hwfH he' hcur]; exact hcRk
          · have := hmin p v e' hold he' heT; omega⟩
      rcases List.mem_append.mp hx with hL | hR
      · by_cases hcmp : lkExprSize x.2.2 ≤ lkExprSize c.2.2
        · exact mkX hL fun e' he' _ => by rw [liveExprIn_func hwfH he' hcur]; omega
        · exact mkC (by omega)
      · simp at hR; subst hR; dsimp only at *; exact mkC (by omega)
    · have hcurF : cur.hasLooseBVar w.toNat = false := Bool.eq_false_iff.mpr hcurT
      rcases List.mem_append.mp hx with hL | hR
      · exact mkX hL fun e' he' heT => by
          rw [liveExprIn_func hwfH he' hcur, hcurF] at heT; cases heT
      · simp at hR; subst hR; dsimp only at hxt; rw [hcurF] at hxt; cases hxt

private theorem lkPairBuf_eq_h {α : Type} (stk pa pb : BitVec 64) (x : α)
    (st : List (BitVec 64 × BitVec 64 × α)) (tl : List UInt8)
    (hfit : 16 * (st.length + 1) + tl.length ≤ 2 ^ 64) :
    bytes stk (pairBsH (st ++ [(pa, pb, x)]) tl) =
      (bytes stk (bytes64 (lkPairWords st)) ⋆ cell64 (stk + bv64 (16 * st.length)) pa ⋆
       cell64 (stk + bv64 (16 * st.length + 8)) pb ⋆
       bytes (stk + bv64 (16 * (st.length + 1))) tl) := by
  have h1 : (bytes64 (lkPairWords st)).length = 16 * st.length := by
    rw [bytes64_length, lkPairWords_length]; omega
  rw [show pairBsH (st ++ [(pa, pb, x)]) tl = bytes64 (lkPairWords st) ++
      (Int.toBytes 8 pa.toInt ++ (Int.toBytes 8 pb.toInt ++ tl)) by
        unfold pairBsH; rw [lkPairWords_append, bytes64_append]
        simp [lkPairWords, bytes64, List.append_assoc],
    bytes_append_split stk _ _ (16 * st.length) h1 (by simp [Int.toBytes_length]; omega),
    bytes_append_split (stk + bv64 (16 * st.length)) _ _ 8 (Int.toBytes_length 8 _)
      (by simp [Int.toBytes_length]; omega),
    bytes_append_split (stk + bv64 (16 * st.length) + 8#64) _ _ 8 (Int.toBytes_length 8 _)
      (by simp [Int.toBytes_length]; omega),
    show stk + bv64 (16 * st.length) + 8#64 = stk + bv64 (16 * st.length + 8) by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp,
    show stk + bv64 (16 * st.length + 8) + 8#64 = stk + bv64 (16 * (st.length + 1)) by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega,
    ← Core.ProofsCoreAlgLevel.cell64_eq_bytes, ← Core.ProofsCoreAlgLevel.cell64_eq_bytes]
  ac_rfl

private theorem lkPairBufPushPrep_h {α : Type} {stk top : BitVec 64} {rawCap : Nat}
    {st : List (BitVec 64 × BitVec 64 × α)} {tail : List UInt8} {G : Mem 64 → Prop} {m : Mem 64}
    (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 60) (htail16 : 16 ≤ tail.length)
    (htotLen : 16 * st.length + tail.length = rawCap) (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm : (bytes stk (pairBsH st tail) ⋆ G) m) :
    ∃ (v0 v1 : BitVec 64),
      stk + ((top <<< (1 : BitVec 64)) * (8 : BitVec 64)) = stk + bv64 (16 * st.length) ∧
      stk + (((top <<< (1 : BitVec 64)) + 1#64) * (8 : BitVec 64)) =
        stk + bv64 (16 * st.length + 8) ∧
      (cell64 (stk + bv64 (16 * st.length)) v0 ⋆ (cell64 (stk + bv64 (16 * st.length + 8)) v1 ⋆
        bytes stk (bytes64 (lkPairWords st)) ⋆
        bytes (stk + bv64 (16 * (st.length + 1))) (tail.drop 16) ⋆ G)) m := by
  have hpwLen : (lkPairWords st).length = 2 * st.length := lkPairWords_length st
  obtain ⟨v0, hsp0⟩ := bytes_u64_push_split (stk := stk) (xs := lkPairWords st) (tail := tail)
    (F := G) (by omega) (by rw [hpwLen]; omega) hm
  rw [show 8 * (lkPairWords st).length = 16 * st.length by rw [hpwLen]; omega,
    show 8 * ((lkPairWords st).length + 1) = 16 * st.length + 8 by rw [hpwLen]; omega] at hsp0
  have htail8' : 8 ≤ (tail.drop 8).length := by rw [List.length_drop]; omega
  rw [bytes_prefix (stk + bv64 (16 * st.length + 8)) (tail.drop 8) 8 htail8'
    (by rw [List.length_drop]; omega), List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16 * st.length + 8 + 8 = 16 * (st.length + 1) by omega] at hsp0
  obtain ⟨v1, hsp2⟩ := sep_ex_l.mp (sep_mono (P' := fun m' => ∃ v : BitVec 64, cell64 (stk + bv64
    (16 * st.length + 8)) v m') (fun _ h => bytes8_to_cell64 (List.length_take_of_le htail8') h)
    (by fperm hsp0 : (bytes (stk + bv64 (16 * st.length + 8)) ((tail.drop 8).take 8) ⋆ (cell64 (stk
    + bv64 (16 * st.length)) v0 ⋆ bytes stk (bytes64 (lkPairWords st)) ⋆ bytes (stk + bv64 (16 *
    (st.length + 1))) (tail.drop 16) ⋆ G)) m))
  exact ⟨v0, v1, by rw [lkPairAddr0 stk top htopLt, hstlen],
    by rw [lkPairAddr1 stk top htopLt, hstlen], by fperm hsp2⟩

private theorem lkPairBufPush1Step_h {α : Type} {stk top pa : BitVec 64} {pbArg : Arg Val i64}
    {rawCap : Nat} {x : α} {st : List (BitVec 64 × BitVec 64 × α)} {tail : List UInt8}
    {G : Mem 64 → Prop} {m : Mem 64} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 60) (htail16 : 16 ≤ tail.length)
    (htotLen : 16 * st.length + tail.length = rawCap) (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm : (bytes stk (pairBsH st tail) ⋆ G) m)
    (hk : ∀ m', (bytes stk (pairBsH (st ++ [(pa, pbArg.val, x)]) (tail.drop 16)) ⋆ G) m' →
      wp Γ Q X (k (top + 1#64, ())) m') :
    wp Γ Q X (.let_ (op2 (.shl i64) (Arg.var top) (Arg.imm 1)) fun p1 =>
      .let_ (op2 (.mul i64) (Arg.var p1.fst) (Arg.imm 8)) fun p2 =>
      .let_ (op2 (.add i64) (Arg.var stk) (Arg.var p2.fst)) fun p3 =>
      .store (t := i64) (Arg.var pa) (Arg.var p3.fst)
      (.let_ (op2 (.shl i64) (Arg.var top) (Arg.imm 1)) fun p4 =>
      .let_ (op2 (.add i64) (Arg.var p4.fst) (Arg.imm 1)) fun p5 =>
      .let_ (op2 (.mul i64) (Arg.var p5.fst) (Arg.imm 8)) fun p6 =>
      .let_ (op2 (.add i64) (Arg.var stk) (Arg.var p6.fst)) fun p7 =>
      .store (t := i64) pbArg (Arg.var p7.fst)
      (.let_ (op2 (.add i64) (Arg.var top) (Arg.imm 1)) k))) m := by
  obtain ⟨v0, v1, haddr0, haddr1, hsp⟩ := lkPairBufPushPrep_h hstlen htopLt htail16 htotLen hfit hm
  wp_op_h; wp_op_h; wp_op_h; rw [wp]; dsimp only [Arg.val]
  refine store_cell64_step _ pa hsp haddr0 fun m1 hm1 => ?_
  wp_op_h; wp_op_h; wp_op_h; wp_op_h; rw [wp]; dsimp only [Arg.val]
  refine store_cell64_step _ pbArg.val (by fperm hm1) haddr1 fun m2 hm2 => ?_
  wp_op_h; exact hk m2 (by rw [lkPairBuf_eq_h stk pa pbArg.val x st (tail.drop 16)
    (by rw [List.length_drop]; omega)]; fperm hm2)

private theorem lkPairBufPush1StepAdd_h {α : Type} {stk top pa pb : BitVec 64} {rawCap : Nat}
    {x : α} {st : List (BitVec 64 × BitVec 64 × α)} {tail : List UInt8}
    {G : Mem 64 → Prop} {m : Mem 64} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 60) (htail16 : 16 ≤ tail.length)
    (htotLen : 16 * st.length + tail.length = rawCap) (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm : (bytes stk (pairBsH st tail) ⋆ G) m)
    (hk : ∀ m', (bytes stk (pairBsH (st ++ [(pa, pb + 1#64, x)]) (tail.drop 16)) ⋆ G) m' →
      wp Γ Q X (k (top + 1#64, ())) m') :
    wp Γ Q X (.let_ (op2 (.shl i64) (Arg.var top) (Arg.imm 1)) fun p1 =>
      .let_ (op2 (.mul i64) (Arg.var p1.fst) (Arg.imm 8)) fun p2 =>
      .let_ (op2 (.add i64) (Arg.var stk) (Arg.var p2.fst)) fun p3 =>
      .store (t := i64) (Arg.var pa) (Arg.var p3.fst)
      (.let_ (op2 (.add i64) (Arg.var pb) (Arg.imm 1)) fun pb1 =>
      .let_ (op2 (.shl i64) (Arg.var top) (Arg.imm 1)) fun p4 =>
      .let_ (op2 (.add i64) (Arg.var p4.fst) (Arg.imm 1)) fun p5 =>
      .let_ (op2 (.mul i64) (Arg.var p5.fst) (Arg.imm 8)) fun p6 =>
      .let_ (op2 (.add i64) (Arg.var stk) (Arg.var p6.fst)) fun p7 =>
      .store (t := i64) (Arg.var pb1.fst) (Arg.var p7.fst)
      (.let_ (op2 (.add i64) (Arg.var top) (Arg.imm 1)) k))) m := by
  obtain ⟨v0, v1, haddr0, haddr1, hsp⟩ := lkPairBufPushPrep_h hstlen htopLt htail16 htotLen hfit hm
  wp_op_h; wp_op_h; wp_op_h; rw [wp]; dsimp only [Arg.val]
  refine store_cell64_step _ pa hsp haddr0 fun m1 hm1 => ?_
  wp_op_h; wp_op_h; wp_op_h; wp_op_h; wp_op_h; rw [wp]; dsimp only [Arg.val]
  refine store_cell64_step _ (pb + 1#64) (by fperm hm1) haddr1 fun m2 hm2 => ?_
  wp_op_h; exact hk m2 (by rw [lkPairBuf_eq_h stk pa (pb + 1#64) x st (tail.drop 16)
    (by rw [List.length_drop]; omega)]; fperm hm2)

private theorem lkPsetBufH_oom_cleanup {Γ : Env} (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hPsetDest : Γ.Has "lk_pset_destroy" lkPsetDestroySpec) {rt psRaw : BitVec 64}
    {regs0 regs1 : List RegionEntry} {live0 : AllocMap} {psCap : Nat} {F : Mem 64 → Prop}
    {mR m3 : Mem 64} {Q : Post [i32]} {X : XPost} (hgeom1 : SRG regs0 regs1)
    (hps0 : psRaw ≠ 0#64) (hlivePS : live0 psRaw = none) (hps24 : 24 ≤ psCap)
    (hpsLt : psCap ≤ 2 ^ 64)
    (hm3 : (MHI rt regs1 (amIns live0 psRaw psCap) ⋆ (lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆
      region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR)) m3)
    (hOom : ∀ regs' m', SRG regs0 regs' → (MHI rt regs' live0 ⋆ F ⋆ Eq mR) m' → Q (2#32, ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "lk_pset_destroy" (Arg.var rt, Arg.var psRaw, ())
      fun _ => .call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var psRaw, ())
      fun _ => .ret (Arg.imm 2, ())) m3 := by
  call_spec_h hPsetDest; dsimp only [lkPsetDestroySpec]
  refine ⟨regs1, amIns live0 psRaw psCap, 0#64, 0#64, 0#64,
    region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR, ?_⟩; simp only [↓reduceIte]
  refine ⟨by fperm hm3, fun m4 hm4 => ?_⟩; call_spec_h hFree
  exact lkPsetHdr_free_step_h hps0 hlivePS hps24 hpsLt (by fperm hm4)
    fun regs3 m5 hgeom3 hm5 => hOom regs3 m5 (SameRegionsGeom.trans hgeom1 hgeom3) hm5

private theorem lkPsetBufH_stk_init_prep {rt psRaw raw : BitVec 64} {regs2 : List RegionEntry}
    {live0 : AllocMap} {psCap stkCap0 : Nat} {F : Mem 64 → Prop} {mR m3 : Mem 64}
    (hps24 : 24 ≤ psCap) (hpsLt : psCap ≤ 2 ^ 64) (hstk16 : 16 ≤ stkCap0)
    (hstkFit : raw.toNat + stkCap0 < 2 ^ 64) (hliveStk1 : (amIns live0 psRaw psCap) raw = none)
    (hm3 : (MHI rt regs2 ((amIns live0 psRaw psCap).insert raw stkCap0) ⋆ region raw stkCap0 ⋆
      (lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR)) m3) :
    let pb0 : PsetBufH psRaw psCap := ⟨0#64, 0#64, 0#64, [], 0⟩
    raw ≠ psRaw ∧ live0 raw = none ∧ pb0.Wf live0 raw ∧
    ∃ (bs0 : List UInt8) (v0 v1 : BitVec 64), bs0.length = stkCap0 ∧
      (cell64 (raw + bv64 0) v0 ⋆ (cell64 (raw + bv64 8) v1 ⋆
        bytes raw (bytes64 (lkPairWords ([] : PairWorkH))) ⋆
        bytes (raw + bv64 16) (bs0.drop 16) ⋆
        (MHI rt regs2 (pLiveH live0 psRaw psCap raw stkCap0 pb0) ⋆ pb0.mem ⋆ F ⋆ Eq mR))) m3 := by
  let pb0 : PsetBufH psRaw psCap := ⟨0#64, 0#64, 0#64, [], 0⟩
  have hnePS : raw ≠ psRaw := fun h => by subst h; simp [AllocMap.insert] at hliveStk1
  have hwf : pb0.Wf live0 raw := ⟨hps24, hpsLt, ⟨fun _ => rfl, fun _ => rfl⟩,
    (by dsimp [pb0]; decide), (by dsimp [pb0]; decide), fun h => absurd rfl h⟩
  obtain ⟨bs0, hbs0Len, hm3r⟩ := region_sep_unpack (by fperm hm3 :
    (region raw stkCap0 ⋆ (MHI rt regs2 ((amIns live0 psRaw psCap).insert raw stkCap0) ⋆
      lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ F ⋆ Eq mR)) m3)
  have hm3' : (bytes raw (pairBsH ([] : PairWorkH) bs0) ⋆
      (MHI rt regs2 (pLiveH live0 psRaw psCap raw stkCap0 pb0) ⋆ pb0.mem ⋆ F ⋆ Eq mR)) m3 := by
    unfold pairBsH pLiveH PsetBufH.mem lkSlot24BufFoot
    simp only [pb0, ↓reduceIte, lkPairWords, bytes64, List.flatMap_nil, List.nil_append, sep_emp]
    fperm hm3r
  obtain ⟨v0, v1, _, _, hsp0⟩ := lkPairBufPushPrep_h (st := ([] : PairWorkH)) (top := 0#64)
    rfl (by decide) (by omega) (by simp [hbs0Len]) hstkFit hm3'
  exact ⟨hnePS, by simpa [AllocMap.insert, hnePS] using hliveStk1, hwf, bs0, v0, v1, hbs0Len,
    by fperm hsp0⟩

private theorem lkPsetBufH_pop_step {rt psRaw cap stk top : BitVec 64}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : PsetBufH psRaw psCap} {st : PairWorkH} {tail : List UInt8} {F : Mem 64 → Prop}
    {mR mL : Mem 64} (htopZ : top ≠ 0#64)
    (hwf : PsetStkWfH regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail)
    (hmL : (MHI rt regs (pLiveH live0 psRaw psCap stk stkCap pb) ⋆
      bytes stk (pairBsH st tail) ⋆ pb.mem ⋆ F ⋆ Eq mR) mL) :
    ∃ (stInit : PairWorkH) (curP w : BitVec 64) (cur : LkExpr),
      st = stInit ++ [(curP, w, cur)] ∧ (top - 1#64).toNat = stInit.length ∧
      stk + (((top - 1#64) <<< (1 : BitVec 64)) * (8 : BitVec 64)) =
        stk + bv64 (16 * stInit.length) ∧
      stk + ((((top - 1#64) <<< (1 : BitVec 64)) + 1#64) * (8 : BitVec 64)) =
        stk + bv64 (16 * stInit.length + 8) ∧
      PsetStkWfH regs0 regs live0 psRaw cap stk (top - 1#64) psCap stkCap pb stInit
        (Int.toBytes 8 curP.toInt ++ Int.toBytes 8 w.toInt ++ tail) ∧
      (cell64 (stk + bv64 (16 * stInit.length)) curP ⋆
        (cell64 (stk + bv64 (16 * stInit.length + 8)) w ⋆
          bytes stk (bytes64 (lkPairWords stInit)) ⋆
          bytes (stk + bv64 (16 * (stInit.length + 1))) tail ⋆
          (MHI rt regs (pLiveH live0 psRaw psCap stk stkCap pb) ⋆ pb.mem ⋆ F ⋆ Eq mR))) mL ∧
      (MHI rt regs (pLiveH live0 psRaw psCap stk stkCap pb) ⋆
        bytes stk (pairBsH stInit (Int.toBytes 8 curP.toInt ++ Int.toBytes 8 w.toInt ++ tail)) ⋆
        pb.mem ⋆ F ⋆ Eq mR) mL := by
  have htopPos : 0 < top.toNat := Nat.pos_of_ne_zero fun h => htopZ (BitVec.eq_of_toNat_eq h)
  have hstlen := hwf.stLen; have htotLen := hwf.totLen; have htopLe := hwf.topLe
  have hcapLe := hwf.capLe; have hfit := hwf.stkFit
  obtain ⟨stInit, ⟨curP, w, cur⟩, rfl⟩ :=
    list_exists_snoc (show st ≠ [] from fun h => by subst h; simp at hstlen; omega)
  simp only [List.length_append, List.length_singleton] at hstlen htotLen
  have hsub : (top - 1#64).toNat = stInit.length := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  have hboth := hmL; rw [lkPairBuf_eq_h stk curP w cur stInit tail (by omega)] at hboth
  have hm_end : (MHI rt regs (pLiveH live0 psRaw psCap stk stkCap pb) ⋆
      bytes stk (pairBsH stInit (Int.toBytes 8 curP.toInt ++ Int.toBytes 8 w.toInt ++ tail)) ⋆
      pb.mem ⋆ F ⋆ Eq mR) mL := by
    unfold pairBsH at hmL ⊢; rw [lkPairWords_append, bytes64_append] at hmL
    simpa [lkPairWords, bytes64, List.append_assoc] using hmL
  exact ⟨stInit, curP, w, cur, rfl, hsub,
    by rw [lkPairAddr0 stk (top - 1#64) (by rw [hsub]; omega), hsub],
    by rw [lkPairAddr1 stk (top - 1#64) (by rw [hsub]; omega), hsub],
    ⟨hwf.geom, hwf.stk0, hwf.nePS, hwf.liveStk, hwf.pbWf, hsub.symm, by rw [hsub]; omega,
      hwf.capPos, hcapLe, hwf.stkCapLe, by simp [Int.toBytes_length]; omega, hfit⟩,
    by fperm hboth, hm_end⟩

private theorem lkPsetPairReallocH {Γ : Env}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {rt psRaw cap stk top : BitVec 64} {k : Nat} {oomArg : Arg Val i32}
    {regs0 regs1 : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb1 : PsetBufH psRaw psCap} {stInit : PairWorkH} {tail1 : List UInt8}
    {F : Mem 64 → Prop} {mR m1 : Mem 64} {Q : Post [i32]} {X : XPost}
    {B : Cont [i64, i64, i64, i32, i32]} {Jre : Cont [i64, i64, i32]}
    (hk : k ≤ 4) (hoom0 : oomArg.val = 0#32)
    (hwf : PsetStkWfH regs0 regs1 live0 psRaw cap stk top psCap stkCap pb1 stInit tail1)
    (hm1 : (MHI rt regs1 (pLiveH live0 psRaw psCap stk stkCap pb1) ⋆
      bytes stk (pairBsH stInit tail1) ⋆ pb1.mem ⋆ F ⋆ Eq mR) m1)
    (hOom : ∀ m', (MHI rt regs1 (pLiveH live0 psRaw psCap stk stkCap pb1) ⋆
      bytes stk (pairBsH stInit tail1) ⋆ pb1.mem ⋆ F ⋆ Eq mR) m' →
      B (cap, stk, top, 0#32, 1#32, ()) m')
    (hOk : ∀ cap' stk' regs2 stkCap' tail' m2,
      PsetStkWfH regs0 regs2 live0 psRaw cap' stk' top psCap stkCap' pb1 stInit tail' →
      top.toNat + k ≤ cap'.toNat →
      (MHI rt regs2 (pLiveH live0 psRaw psCap stk' stkCap' pb1) ⋆
        bytes stk' (pairBsH stInit tail') ⋆ pb1.mem ⋆ F ⋆ Eq mR) m2 →
      Jre (cap', stk', 0#32, ()) m2) :
    wp Γ Q X (.let_ (op2 (.add i64) (Arg.var top) (Arg.imm (bv64 k))) fun p1 =>
      .let_ (op2 (.cmp .ugt i64) (Arg.var p1.fst) (Arg.var cap)) fun p2 => .jnz (Arg.var p2.fst)
        (.let_ (op2 (.shl i64) (Arg.var cap) (Arg.imm 1)) fun p3 =>
         .let_ (op2 (.add i64) (Arg.var p3.fst) (Arg.imm (bv64 k))) fun p4 =>
         .let_ (op2 (.cmp .ule i64) (Arg.var p4.fst) (Arg.var cap)) fun p5 => .jnz (Arg.var p5.fst)
          (.jump B (Arg.var cap, Arg.var stk, Arg.var top, Arg.imm 0, Arg.imm 1, ()))
          (.let_ (op2 (.cmp .ugt i64) (Arg.var p4.fst) (Arg.imm 0x01000000)) fun p6 =>
            .jnz (Arg.var p6.fst)
              (.jump B (Arg.var cap, Arg.var stk, Arg.var top, Arg.imm 0, Arg.imm 1, ()))
              (.let_ (op2 (.shl i64) (Arg.var p4.fst) (Arg.imm 4)) fun p7 =>
               .call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
                 (Arg.var rt, Arg.var stk, Arg.var p7.fst, ()) fun p8 =>
               .let_ (op2 (.cmp .eq i64) (Arg.var p8.fst) (Arg.imm 0)) fun p9 =>
               .jnz (Arg.var p9.fst) (.jump B (Arg.var cap, Arg.var stk, Arg.var top, Arg.imm 0,
                 Arg.imm 1, ())) (.jump Jre (Arg.var p4.fst, Arg.var p8.fst, Arg.imm 0, ())))))
        (.jump Jre (Arg.var cap, Arg.var stk, oomArg, ()))) m1 := by
  have htopK : (top + bv64 k).toNat = top.toNat + k := by
    have := hwf.topLe; have := hwf.capLe
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  wp_op_h; wp_op_h; rw [wp]; dsimp only [Arg.val]
  by_cases hgrow : cap.toNat < top.toNat + k
  · have hultT : cap.ult (top + bv64 k) = true := by unfold BitVec.ult; rw [htopK]; simp [hgrow]
    refine ⟨fun _ => ?_, fun hf => absurd (hultT.symm.trans hf) (by decide)⟩
    have hcapLe := hwf.capLe; have hcapPos := hwf.capPos
    let ncap := (cap <<< (1 : BitVec 64)) + bv64 k
    have hncap : ncap.toNat = 2 * cap.toNat + k := by
      dsimp only [ncap]
      rw [BitVec.toNat_add, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
        show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.pow_one, Nat.mul_comm _ 2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have huleF : ncap.ule cap = false := by unfold BitVec.ule; rw [hncap]; simp; omega
    by_cases hbig : 0x01000000 < 2 * cap.toNat + k
    · have hugtT : (0x01000000#64 : BitVec 64).ult ncap = true := by
        simp [BitVec.ult, hncap, hbig]
      dsimp only [ncap] at huleF hugtT
      wp_op_h; wp_op_h; wp_op_h; rw [wp]; dsimp only [Arg.val]
      refine ⟨fun h => absurd (huleF.symm.trans h) (by decide), fun _ => ?_⟩
      wp_op_h; rw [wp]; dsimp only [Arg.val]
      refine ⟨fun _ => ?_, fun h => absurd (hugtT.symm.trans h) (by decide)⟩
      rw [wp]; dsimp only [vals, Arg.val]; exact hOom m1 hm1
    · have hugtF : (0x01000000#64 : BitVec 64).ult ncap = false := by
        simp [BitVec.ult, hncap, hbig]
      have hnewSz : (ncap <<< (4 : BitVec 64)).toNat = 16 * (2 * cap.toNat + k) := by
        rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hncap,
          show (4 : BitVec 64).toNat = 4 from rfl, Nat.shiftLeft_eq,
          show (2 : Nat) ^ 4 = 16 from rfl, Nat.mul_comm _ 16, Nat.mod_eq_of_lt (by omega)]
      have hnewSz' : ((cap <<< (1 : Nat) + bv64 k) <<< (4 : Nat)).toNat =
          16 * (2 * cap.toNat + k) := by
        simpa only [ncap, BitVec.shiftLeft_eq', show (1 : BitVec 64).toNat = 1 from rfl,
          show (4 : BitVec 64).toNat = 4 from rfl] using hnewSz
      have hnewNe0' : ((cap <<< (1 : Nat) + bv64 k) <<< (4 : Nat)) ≠ 0#64 := fun h => by
        have := congrArg BitVec.toNat h; rw [hnewSz'] at this; simp at this; omega
      sym => fsteps_nogrp; ftactic =>
      call_spec_h hRealloc; dsimp only [c0MheapReallocSpec]
      rw [ite_eq_right hwf.stk0]
      refine ⟨regs1, pLiveH live0 psRaw psCap stk stkCap pb1, pb1.mem ⋆ F ⋆ Eq mR,
        stkCap, pairBsH stInit tail1, psetStkLive_stk_some_h hwf.pbWf, hwf.bsLen, by fperm hm1, ?_⟩
      rw [ite_eq_right hnewNe0']
      rintro np m2 (⟨rfl, _, hm2⟩ | ⟨regs2, newCap, bs', hgeom2, hnp0, _, hnewLe, _, _, _,
        hfit', hnoneNp, hbsLen', hpre', hm2⟩)
      · wp_op_h; rw [wp]; dsimp only [Arg.val]
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        rw [wp]; dsimp only [vals, Arg.val]; exact hOom m2 (by fperm hm2)
      · obtain ⟨hnePS', hliveNp, hpb1Wf', hliveEq'⟩ :=
          psetStkLive_realloc_h hwf.nePS hwf.liveStk hwf.pbWf hnoneNp
        rw [hliveEq'] at hm2
        have hpwLen : 8 * (lkPairWords stInit).length = 16 * stInit.length := by
          rw [lkPairWords_length]; omega
        have hnewLe' : 16 * (2 * cap.toNat + k) ≤ newCap := by rwa [hnewSz'] at hnewLe
        have hbsEq : bs' = pairBsH stInit (bs'.drop (16 * stInit.length)) := by
          have := hwf.totLen; have := hwf.stLen; have := hwf.topLe
          unfold pairBsH; rw [← hpwLen]; exact bytes_u64_realloc_eq hpre' (by omega)
            (by rw [hnewSz']; omega)
        rw [hbsEq] at hm2
        fstep_h hOk ncap np regs2 newCap (bs'.drop (16 * stInit.length)) m2
          ⟨SameRegionsGeom.trans hwf.geom hgeom2, hnp0, hnePS', hliveNp, hpb1Wf', hwf.stLen,
            by have := hwf.topLe; rw [hncap]; omega, by rw [hncap]; omega, by omega,
            by rw [hncap]; exact hnewLe',
            by rw [List.length_drop, hbsLen']; have := hwf.stLen; have := hwf.topLe; omega,
            hfit'⟩ (by have := hwf.topLe; rw [hncap]; omega) (by fperm hm2)
  · have hultF : cap.ult (top + bv64 k) = false := by unfold BitVec.ult; rw [htopK]; simp [hgrow]
    refine ⟨fun ht => absurd (ht.symm.trans hultF) (by decide), fun _ => ?_⟩
    rw [wp]; dsimp only [vals]; rw [hoom0]
    exact hOk cap stk regs1 stkCap tail1 m1 hwf (by omega) hm1

/-! ## 1. General `LkTwoZoneExtInv` `lk_expr_has_loose_bvar` Spec & WP (ZERO `hNoSyn`!) -/

public section

/-- **General Read-Only `lk_expr_has_loose_bvar(rt, ep, idx)` Specification on `LkTwoZoneExtInv`:**
ZERO `LkExprBindFastOk`, ZERO `LkExprMemDet`, ZERO `LkNoNonMissingSyntaxMData`, ZERO `LkExtFramed`!
Preserves `LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F` identically (`H' = H`) and returns
`1#32` iff `e.hasLooseBVar idx.toNat = true`, `0#32` iff `false`, or `2#32` on OOM! -/
@[expose] def lkExprHasLooseBVarRcSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, ep, idx, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (e : LkExpr) (F : Mem 64 → Prop),
      LkHeapWf H ∧ LiveExprIn H ep e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (res : BitVec 32) (m' : Mem 64),
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
        (res = (if e.hasLooseBVar idx.toNat then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

theorem lkExprHasLooseBVarRcSpec_mono : SpecMono lkExprHasLooseBVarRcSpec := by
  rintro ⟨rt, ep, idx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, ext, e, F, hwf, he, hm, hQ⟩ himp
  exact ⟨H, ext, e, F, hwf, he, hm, fun r m' hm' hr => himp _ _ (hQ r m' hm' hr)⟩

theorem lkExprHasLooseBVarRcSpec_xfree : lkExprHasLooseBVarRcSpec.XFree := by xfree

/-- **General Real-Compiled `lk_expr_has_loose_bvar` WP (ZERO `LkExprBindFastOk`, ZERO `hNoSyn`!):**
Directly proves `Func.wp Γ lk_expr_has_loose_bvar.body` against `lkExprHasLooseBVarRcSpec`! -/
theorem lk_expr_has_loose_bvar_rc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hRange : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hPsetInit : Γ.Has "lk_pset_init" lkPsetInitSpec)
    (hPsetIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec)
    (hPsetDest : Γ.Has "lk_pset_destroy" lkPsetDestroySpec) :
    ∀ xs m Q X, lkExprHasLooseBVarRcSpec xs m Q X →
      Func.wp Γ lk_expr_has_loose_bvar.body xs m Q X := by
  dsimp [lk_expr_has_loose_bvar]
  rintro ⟨rt, ep, idx, ⟨⟩⟩ m0 Q X ⟨H, ext, e0, Fext, hwfH, he0, hm0Ext, hQExt⟩
  unfold Func.wp lk_expr_has_loose_bvar_body
  rcases sep_pure_l.mp hm0Ext with ⟨_, hm0Core⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm0Core :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ Fext)) m0)
  have hobjWf : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap :=
    fun q o ho => (w.objWf q o (Or.inl ho)).2.2.2.2.2.1
  let Frest : Mem 64 → Prop :=
    lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ Fext
  have hsplit : (lkHeapObjsMem H w.addrs ⋆ (MHI rt w.regs w.live ⋆ Frest)) m0 := by
    dsimp only [LkZoneCoreData.mem] at hmW; dsimp only [Frest]; fperm hmW
  obtain ⟨mR, mOther, hu0, hd0, hmObjs, hOther⟩ := sep_iff.mp hsplit
  have hm0 : (MHI rt w.regs w.live ⋆ Frest ⋆ Eq mR) m0 := by
    have h := sep_iff.mpr ⟨mR, mOther, hu0, hd0, rfl, hOther⟩; fperm h
  have hQ0 : ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
      SRG w.regs regs' → (MHI rt regs' w.live ⋆ Frest ⋆ Eq mR) m' →
      (res = (if e0.hasLooseBVar idx.toNat then 1#32 else 0#32) ∨ res = 2#32) →
      Q (res, ()) m' := fun res regs' m' hgeom hm' hres => by
    let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0 := { w with regs := regs' }
    have hmR' : (lkHeapObjsMem H w.addrs ⋆ (MHI rt regs' w.live ⋆ Frest)) m' :=
      sep_mono (P := Eq mR) (fun _ h => h ▸ hmObjs) (by fperm hm')
    have hcore := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆ Fext)
      (by dsimp only [LkZoneCoreData.mem, w', Frest] at hmR' ⊢; fperm hmR')
    exact hQExt res m' (sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore⟩) hres
  have hm0R : ((MHI rt w.regs w.live ⋆ Frest) ⋆ Eq mR) m0 := by fperm hm0
  have ⟨hbvrLe0, hbvrEq0⟩ := liveExpr_bvr_eq_h he0
  call_spec_h hRange; refine liveExpr_bvr_spec_h w.domH hmObjs hobjWf hm0R he0 ?_
  have hr0Nat : (bv64 (lkDataLooseBVarRange e0.data)).toNat = e0.structLooseBVarRange := by
    rw [hbvrEq0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkExprMaxBvr at hbvrLe0; omega)]
  by_cases hshort0 : e0.structLooseBVarRange ≤ idx.toNat
  · have hule : (bv64 (lkDataLooseBVarRange e0.data)).ule idx = true := by
      unfold BitVec.ule; rw [hr0Nat]; simp [hshort0]
    fstep_h hQ0 0#32 w.regs m0 (SameRegionsGeom.refl w.regs) hm0
      (Or.inl (by rw [lkExpr_hasLooseBVar_false_of_range_le e0 idx.toNat hshort0]; rfl))
  have hule : (bv64 (lkDataLooseBVarRange e0.data)).ule idx = false := by
    unfold BitVec.ule; rw [hr0Nat]; simp [hshort0]
  sym => fsteps_nogrp; ftactic =>
  call_spec_h hMalloc; dsimp only [c0MheapMallocSpec]
  refine ⟨w.regs, w.live, Frest ⋆ Eq mR, by fperm hm0, ?_⟩
  rintro psRaw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, psCap, hgeom1, hps0, _, hpsGe, hpsLt, _, _, _,
    hlivePS, hm1⟩)
  · fstep_h hQ0 2#32 w.regs m1 (SameRegionsGeom.refl w.regs) (by fperm hm1) (Or.inr rfl)
  have hps24 : 24 ≤ psCap := by simpa using hpsGe
  obtain ⟨eInit, cInit, lInit, hm1p⟩ := lkRegion_to_psetHdr_h hps24 (by omega) (by fperm hm1)
  sym => fsteps_nogrp; ftactic =>
  call_spec_h hPsetInit; dsimp only [lkPsetInitSpec]
  refine ⟨eInit, cInit, lInit, region (psRaw + 24#64) (psCap - 24) ⋆
    MHI rt regs1 (amIns w.live psRaw psCap) ⋆ Frest ⋆ Eq mR, by fperm hm1p, fun m2 hm2 => ?_⟩
  sym => fsteps_nogrp; ftactic =>
  call_spec_h hMalloc; dsimp only [c0MheapMallocSpec]
  refine ⟨regs1, amIns w.live psRaw psCap, lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆
    region (psRaw + 24#64) (psCap - 24) ⋆ Frest ⋆ Eq mR, by fperm hm2, ?_⟩
  rintro raw m3 (⟨rfl, _, hm3⟩ | ⟨regs2, stkCap0, hgeom2, hstk0, _, hstkGe, _, _, _, hstkFit,
    hliveStk1, hm3⟩)
  · sym => fsteps_nogrp; ftactic =>
    exact lkPsetBufH_oom_cleanup hFree hPsetDest hgeom1 hps0 hlivePS hps24 (by omega) hm3
      (fun r m' hg hm' => hQ0 2#32 r m' hg hm' (Or.inr rfl))
  have hstk512 : 512 ≤ stkCap0 := by
    simpa [show ((32 : BitVec 64) <<< (4 : BitVec 64)).toNat = 512 by decide] using hstkGe
  obtain ⟨hnePS, hliveStk0, hpb0Wf, bs0, v0, v1, hbs0Len, hsp0a⟩ :=
    lkPsetBufH_stk_init_prep hps24 (by omega) (by omega) hstkFit hliveStk1 hm3
  let pb0 : PsetBufH psRaw psCap := ⟨0#64, 0#64, 0#64, [], 0⟩; clear hm3
  sym => fsteps_nogrp; ftactic =>
  rename_i m5 hm5
  have hm5'' : (MHI rt regs2 (pLiveH w.live psRaw psCap raw stkCap0 pb0) ⋆
      bytes raw (pairBsH [(ep, idx, e0)] (bs0.drop 16)) ⋆ pb0.mem ⋆ Frest ⋆ Eq mR) m5 := by
    rw [show [(ep, idx, e0)] = [] ++ [(ep, idx, e0)] from rfl, lkPairBuf_eq_h raw ep idx e0 []
      (bs0.drop 16) (by simp [List.length_drop]; omega)]; fperm hm5
  clear hm0 hm0R hm1 hm1p hm2 hm5 hsp0a
  refine wp_while_record_break (β := PsetBrkStH psRaw psCap) (α := PsetLoopStH psRaw psCap)
    (fun b => (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, ()))
    (PsetBrkInvH w.regs w.live psRaw psCap (e0.hasLooseBVar idx.toNat))
    (fun ⟨_, stk, _, _, _, regs, stkCap, pb, bs⟩ =>
      MHI rt regs (pLiveH w.live psRaw psCap stk stkCap pb) ⋆ bytes stk bs ⋆ pb.mem ⋆ Frest ⋆ Eq mR)
    (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => lkExprWorkSizeH s.2.2.2.2.2.2.1)
    (fun ⟨cap, stk, top, regs, stkCap, pb, st, tail⟩ =>
      PsetStkWfH w.regs regs w.live psRaw cap stk top psCap stkCap pb st tail ∧
      (∀ x ∈ st, LiveExprIn H x.1 x.2.2) ∧
      LkDagWorkInvH H (e0.hasLooseBVar idx.toNat) pb st)
    (fun ⟨_, stk, _, regs, stkCap, pb, st, tail⟩ =>
      MHI rt regs (pLiveH w.live psRaw psCap stk stkCap pb) ⋆
        bytes stk (pairBsH st tail) ⋆ pb.mem ⋆ Frest ⋆ Eq mR) emp ?_ ?_ ?_
  · rintro _B b mB hinv hmB; rw [sep_emp] at hmB; dsimp only at hmB; simp only [Blocks.get]
    exact lkPsetBufH_brk_wp hFree hPsetDest hps0 hlivePS hinv hmB hQ0
  · rintro _B _L ⟨cap, stk, top, regs, stkCap, pb, st, tail⟩ mL hBrk ih ⟨hwf, hstMem, hdag⟩ hmL
    rw [sep_emp] at hmL; dsimp only at hmL; simp only [Blocks.get]
    by_cases htopZ : top = 0#64
    · subst htopZ; have hnil : st = [] := List.eq_nil_of_length_eq_zero hwf.stLen; subst hnil
      fstep_h hBrk (cap, stk, 0#64, 0#32, 0#32, regs, stkCap, pb, pairBsH ([] : PairWorkH) tail) mL
        ⟨hwf.geom, hwf.stk0, hwf.nePS, hwf.liveStk, hwf.bsLen, hwf.pbWf,
          Or.inr (by simp [lkDagWorkInvH_nil_false hdag])⟩ (by rw [sep_emp]; exact hmL)
    have hugt : (0#64 : BitVec 64).ult top = true := by
      have hp : 0 < top.toNat := Nat.pos_of_ne_zero fun h => htopZ (BitVec.eq_of_toNat_eq h)
      simp [BitVec.ult, hp]
    obtain ⟨stInit, curP, want, cur, rfl, htopSub, haddr0, haddr1, hwf1, hpop, hmL_norm⟩ :=
      lkPsetBufH_pop_step htopZ hwf hmL
    let tail1 := Int.toBytes 8 curP.toInt ++ Int.toBytes 8 want.toInt ++ tail
    have hcurM : LiveExprIn H curP cur := hstMem (curP, want, cur) (by simp)
    have hstInitM : ∀ x ∈ stInit, LiveExprIn H x.1 x.2.2 :=
      fun x hx => hstMem x (List.mem_append_left _ hx)
    have hmL_R : ((MHI rt regs (pLiveH w.live psRaw psCap stk stkCap pb) ⋆
        bytes stk (pairBsH stInit tail1) ⋆ pb.mem ⋆ Frest) ⋆ Eq mR) mL := by fperm hmL_norm
    have hmeasDrop : lkExprWorkSizeH stInit < lkExprWorkSizeH (stInit ++ [(curP, want, cur)]) := by
      rw [lkExprWorkSizeH_append]; simp only [lkExprWorkSizeH]; have := lkExprSize_pos cur; omega
    have mkBrk : ∀ {regs' pb' m'} (found' oom' : BitVec 32),
        PsetStkWfH w.regs regs' w.live psRaw cap stk (top - 1#64) psCap stkCap pb' stInit tail1 →
        (oom' ≠ 0#32 ∨ found' = if e0.hasLooseBVar idx.toNat then 1#32 else 0#32) →
        (MHI rt regs' (pLiveH w.live psRaw psCap stk stkCap pb') ⋆
          bytes stk (pairBsH stInit tail1) ⋆ pb'.mem ⋆ Frest ⋆ Eq mR) m' →
        _B (cap, stk, top - 1#64, found', oom', ()) m' :=
      fun {regs' pb' m'} found' oom' hw hres hm' =>
        hBrk (cap, stk, top - 1#64, found', oom', regs', stkCap, pb', pairBsH stInit tail1) m'
          ⟨hw.geom, hw.stk0, hw.nePS, hw.liveStk, hw.bsLen, hw.pbWf, hres⟩
          (by rw [sep_emp]; exact hm')
    clear hmL; sym => fsteps_nogrp; ftactic =>
    clear hpop; call_spec_h hRange; refine liveExpr_bvr_spec_h w.domH hmObjs hobjWf hmL_R hcurM ?_
    have ⟨hbvrLeC, hbvrEqC⟩ := liveExpr_bvr_eq_h hcurM
    have hrCNat : (bv64 (lkDataLooseBVarRange cur.data)).toNat = cur.structLooseBVarRange := by
      rw [hbvrEqC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkExprMaxBvr at hbvrLeC; omega)]
    by_cases hskipR : cur.structLooseBVarRange ≤ want.toNat
    · have huleC : (bv64 (lkDataLooseBVarRange cur.data)).ule want = true := by
        unfold BitVec.ule; rw [hrCNat]; simp [hskipR]
      fstep_h ih (cap, stk, top - 1#64, regs, stkCap, pb, stInit, tail1) mL hmeasDrop ⟨hwf1,
        hstInitM, lkDagWorkInvH_skip_false hdag
          (lkExpr_hasLooseBVar_false_of_range_le cur want.toNat hskipR)⟩
        (by rw [sep_emp]; exact hmL_norm)
    have huleC : (bv64 (lkDataLooseBVarRange cur.data)).ule want = false := by
      unfold BitVec.ule; rw [hrCNat]; simp [hskipR]
    have hw1 : (want + 1#64).toNat = want.toNat + 1 :=
      bv64_add1_toNat (by unfold lkExprMaxBvr at hbvrLeC; omega)
    sym => fsteps_nogrp; ftactic =>
    call_spec_h hTag; refine liveExpr_tag_spec_h w.domH hmObjs hmL_R hcurM ?_
    by_cases htag0 : lkExprTag cur = 0#32
    · cases cur <;> simp [lkExprTag] at htag0
      rename_i bi; dsimp only [lkExprTag]; refine wp_cmp_eq32_true_h rfl ?_; call_spec_h hGet
      rcases hcurM with ⟨ip, hc, hnat, hbiLt⟩
      obtain ⟨hipSc, hipUnb⟩ := liveExpr_bvar_unbox_h hc hnat hbiLt
      refine liveCtor_get_spec_h w.domH hmObjs hmL_R hc (idx := 0#32) (by simp) ?_
      have hand1 : (ip &&& 1#64) ≠ 0#64 := (isTaggedScalar_iff_and1_ne ip).mp hipSc
      have hne0T : ((ip &&& 1#64) != 0#64) = true := bne_iff_ne.mpr hand1
      wp_op_h; wp_op_h; rw [wp]; dsimp only [Arg.val]
      refine ⟨fun _ => ?_, fun h => absurd (hne0T.symm.trans h) (by decide)⟩
      wp_op_h; wp_op_h; rw [wp]; dsimp only [Arg.val]
      by_cases hbiEq : (ip >>> (1 : BitVec 64)) = want
      · have hbiNat : bi = want.toNat := by rw [← hipUnb, hbiEq]
        have hbeqT : ((ip >>> (1 : BitVec 64)) == want) = true := beq_iff_eq.mpr hbiEq
        refine ⟨fun _ => ?_, fun h => absurd (hbeqT.symm.trans h) (by decide)⟩
        rw [wp]; dsimp only [vals, Arg.val]
        exact mkBrk 1#32 0#32 hwf1 (Or.inr (by simp [lkDagWorkInvH_true_of_mem hdag
          (x := (curP, want, .bvar bi)) (by simp) (by simp [LkExpr.hasLooseBVar, hbiNat])]))
          hmL_norm
      · have hbiNe : bi ≠ want.toNat := fun heq => hbiEq <| BitVec.eq_of_toNat_eq (by omega)
        have hbeqF : ((ip >>> (1 : BitVec 64)) == want) = false := beq_eq_false_iff_ne.mpr hbiEq
        refine ⟨fun h => absurd (hbeqF.symm.trans h) (by decide), fun _ => ?_⟩
        rw [wp]; dsimp only [vals, Arg.val]
        exact ih (cap, stk, top - 1#64, regs, stkCap, pb, stInit, tail1) mL hmeasDrop ⟨hwf1,
          hstInitM, lkDagWorkInvH_skip_false hdag (by simp [LkExpr.hasLooseBVar, hbiNe])⟩
          (by rw [sep_emp]; exact hmL_norm)
    refine wp_cmp_eq32_false_h htag0 ?_
    refine wp_join_state1 (t := i32) (α := List RegionEntry × PsetBufH psRaw psCap) (fun _ => 0#32)
      (fun ⟨regs1, pb1⟩ m1 =>
        PsetStkWfH w.regs regs1 w.live psRaw cap stk (top - 1#64) psCap stkCap pb1 stInit tail1 ∧
        (∀ p v, pb1.Has p v → (p = curP ∧ v = want) ∨ pb.Has p v) ∧
        (MHI rt regs1 (pLiveH w.live psRaw psCap stk stkCap pb1) ⋆
          bytes stk (pairBsH stInit tail1) ⋆ pb1.mem ⋆ Frest ⋆ Eq mR) m1)
      (fun _J2 ⟨regs1, pb1⟩ m1 ⟨hwfJ, hpb1Has, hm1⟩ => ?_) (fun J2 hJ2 => ?_)
    · dsimp only [Blocks.get]; refine wp_join_state (ts := [i64, i64, i32])
        (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × PsetBufH psRaw psCap × List UInt8)
        (fun s => (s.1, s.2.1, 0#32, ()))
        (fun ⟨cap', stk', regs2, stkCap', pb2, tail'⟩ m2 =>
          PsetStkWfH w.regs regs2 w.live psRaw cap' stk' (top - 1#64) psCap stkCap' pb2 stInit
            tail' ∧
          (∀ p v, pb2.Has p v → (p = curP ∧ v = want) ∨ pb.Has p v) ∧
          (top - 1#64).toNat + 3 ≤ cap'.toNat ∧
          (MHI rt regs2 (pLiveH w.live psRaw psCap stk' stkCap' pb2) ⋆
            bytes stk' (pairBsH stInit tail') ⋆ pb2.mem ⋆ Frest ⋆ Eq mR) m2) ?_ ?_
      · rintro _Jre ⟨cap', stk', regs2, stkCap', pb2, tail'⟩ m2 ⟨hwf2, hpb2Has, htop3, hm2⟩
        dsimp only [Blocks.get]
        refine wp_join_state1 (t := i64) (α := BitVec 64 × PairWorkH × List UInt8) (fun s => s.1)
          (fun ⟨top', st', tail''⟩ m3 =>
            lkExprWorkSizeH st' < lkExprWorkSizeH (stInit ++ [(curP, want, cur)]) ∧
            PsetStkWfH w.regs regs2 w.live psRaw cap' stk' top' psCap stkCap' pb2 st' tail'' ∧
            (∀ x ∈ st', LiveExprIn H x.1 x.2.2) ∧
            LkDagWorkInvH H (e0.hasLooseBVar idx.toNat) pb2 st' ∧
            (MHI rt regs2 (pLiveH w.live psRaw psCap stk' stkCap' pb2) ⋆
              bytes stk' (pairBsH st' tail'') ⋆ pb2.mem ⋆ Frest ⋆ Eq mR) m3)
          (fun _Jt ⟨top', st', tail''⟩ m3 ⟨hmeas, hwf3, hmem', hdag', hm3⟩ =>
            ih (cap', stk', top', regs2, stkCap', pb2, st', tail'') m3 hmeas
              ⟨hwf3, hmem', hdag'⟩ (by rw [sep_emp]; exact hm3)) (fun Jt hJt => ?_)
        let G2 :=
          MHI rt regs2 (pLiveH w.live psRaw psCap stk' stkCap' pb2) ⋆ pb2.mem ⋆ Frest ⋆ Eq mR
        have hm2G : (bytes stk' (pairBsH stInit tail') ⋆ G2) m2 := by dsimp only [G2]; fperm hm2
        have htop1 : (top - 1#64 + 1#64).toNat = stInit.length + 1 := by
          have := hwf2.capLe; rw [bv64_add1_toNat (by rw [htopSub]; omega), htopSub]
        have htop2 : (top - 1#64 + 1#64 + 1#64).toNat = stInit.length + 2 := by
          have := hwf2.capLe; rw [bv64_add1_toNat (by rw [htop1]; omega), htop1]
        have htop3' : (top - 1#64 + 1#64 + 1#64 + 1#64).toNat = stInit.length + 3 := by
          have := hwf2.capLe; rw [bv64_add1_toNat (by rw [htop2]; omega), htop2]
        have hLiftR : ∀ {stX : PairWorkH} {tailX : List UInt8} {mX : Mem 64},
            (bytes stk' (pairBsH stX tailX) ⋆ G2) mX →
            ((MHI rt regs2 (pLiveH w.live psRaw psCap stk' stkCap' pb2) ⋆
              bytes stk' (pairBsH stX tailX) ⋆ pb2.mem ⋆ Frest) ⋆ Eq mR) mX :=
          fun h => by dsimp only [G2] at h; fperm h
        have mkPush : ∀ {top' ch tl' m'}, lkExprWorkSizeH ch < lkExprSize cur →
            stInit.length + ch.length = top'.toNat → top'.toNat ≤ cap'.toNat →
            16 * (stInit.length + ch.length) + tl'.length = stkCap' →
            (∀ x ∈ ch, LiveExprIn H x.1 x.2.2) →
            cur.hasLooseBVar want.toNat = ch.any (fun c => c.2.2.hasLooseBVar c.2.1.toNat) →
            (∀ c ∈ ch, lkExprSize c.2.2 < lkExprSize cur) →
            (bytes stk' (pairBsH (stInit ++ ch) tl') ⋆ G2) m' → Jt (top', ()) m' :=
          fun {top' ch tl' m'} hsz hln hle htl hmc heq hrk hm' =>
            hJt (top', stInit ++ ch, tl') m'
              ⟨by rw [lkExprWorkSizeH_append, lkExprWorkSizeH_append]
                  simp [lkExprWorkSizeH]; omega,
               ⟨hwf2.geom, hwf2.stk0, hwf2.nePS, hwf2.liveStk, hwf2.pbWf,
                by rw [List.length_append]; exact hln, hle, hwf2.capPos, hwf2.capLe, hwf2.stkCapLe,
                by rw [List.length_append]; exact htl, hwf2.stkFit⟩,
               fun x hx => (List.mem_append.mp hx).elim (hstInitM x) (hmc x),
               lkDagWorkInvH_expand hwfH hdag hcurM heq hrk hpb2Has,
               by dsimp only [G2] at hm'; fperm hm'⟩
        have htl48 : 48 ≤ tail'.length := by have := hwf2.totLen; have := hwf2.stkCapLe; omega
        have mkPush1 : ∀ {p1 w1 e1 m'}, LiveExprIn H p1 e1 → lkExprSize e1 < lkExprSize cur →
            cur.hasLooseBVar want.toNat = e1.hasLooseBVar w1.toNat →
            (bytes stk' (pairBsH (stInit ++ [(p1, w1, e1)]) (tail'.drop 16)) ⋆ G2) m' →
            Jt (top - 1#64 + 1#64, ()) m' := fun {p1 w1 e1 m'} hm1 hsz heq hm' =>
          mkPush (by simp [lkExprWorkSizeH]; exact hsz) (by simp [htop1]) (by rw [htop1]; omega)
            (by have := hwf2.totLen; simp [List.length_drop]; omega)
            (fun x hx => by simp at hx; subst hx; exact hm1) (by simpa using heq)
            (fun c hc => by simp at hc; subst hc; exact hsz) hm'
        have mkPush2 : ∀ {p1 w1 e1 p2 w2 e2 m'}, LiveExprIn H p1 e1 → LiveExprIn H p2 e2 →
            lkExprSize e1 + lkExprSize e2 < lkExprSize cur →
            cur.hasLooseBVar want.toNat = (e1.hasLooseBVar w1.toNat || e2.hasLooseBVar w2.toNat) →
            (bytes stk' (pairBsH ((stInit ++ [(p1, w1, e1)]) ++ [(p2, w2, e2)])
              ((tail'.drop 16).drop 16)) ⋆ G2) m' →
            Jt (top - 1#64 + 1#64 + 1#64, ()) m' := fun {p1 w1 e1 p2 w2 e2 m'} h1 h2 hsz heq hm' =>
          mkPush (ch := [(p1, w1, e1), (p2, w2, e2)]) (tl' := (tail'.drop 16).drop 16)
            (by simp [lkExprWorkSizeH]; exact hsz) (by simp [htop2]) (by rw [htop2]; omega)
            (by have := hwf2.totLen; simp [List.length_drop]; omega)
            (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
            (by simpa using heq) (fun c hc => by
              have := lkExprSize_pos e1; have := lkExprSize_pos e2
              simp at hc; rcases hc with rfl | rfl <;> (dsimp only; omega))
            (by rwa [List.append_assoc] at hm')
        have htLt60 : (top - 1#64).toNat < 2 ^ 60 := by have := hwf2.capLe; omega
        have ht1Lt60 : (top - 1#64 + 1#64).toNat < 2 ^ 60 := by
          have := hwf2.capLe; rw [htop1]; omega
        have htl1 : 16 ≤ (tail'.drop 16).length := by rw [List.length_drop]; omega
        have htot1 : 16 * (stInit ++ [(curP, want, cur)]).length + (tail'.drop 16).length =
            stkCap' := by have := hwf2.totLen; simp [List.length_drop]; omega
        have htot1' : ∀ {a b c}, 16 * (stInit ++ [(a, b, c)]).length + (tail'.drop 16).length =
            stkCap' := fun {_ _ _} => by simpa using htot1
        clear hmL_norm hmL_R hm1 hm2 hBrk ih hJt mkBrk
        cases cur with
        | bvar _ => exact absurd rfl htag0
        | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
          simp [LkExpr.structLooseBVarRange] at hskipR
        | app f a =>
          rcases hcurM with ⟨fp, ap, hc, hfM, haM⟩
          refine wp_cmp_eq32_true_h rfl ?_; call_spec_h hGet
          refine liveCtor_get_spec_h w.domH hmObjs (hLiftR hm2G) hc (idx := 1#32) (by simp)
            (lkPairBufPush1Step_h (x := a) htopSub.symm htLt60 (by omega) hwf2.totLen
              hwf2.stkFit hm2G fun m3 hm3 => ?_)
          call_spec_h hGet
          refine liveCtor_get_spec_h w.domH hmObjs (hLiftR hm3) hc (idx := 0#32) (by simp)
            (lkPairBufPush1Step_h (top := top - 1#64 + 1#64) (x := f) (by simp [htop1]) ht1Lt60
              htl1 htot1' hwf2.stkFit hm3 fun m4 hm4 =>
              mkPush2 haM hfM (by simp [lkExprSize]; omega)
                (by simp only [LkExpr.hasLooseBVar]; exact Bool.or_comm _ _) hm4)
        | lam nm ty b bi | forallE nm ty b bi =>
          dsimp only [lkExprTag]; rcases hcurM with ⟨np, tp, bp, hc, _, htM, hbM⟩
          refine wp_cmp_eq32_false_h (by decide) (wp_pass_i64_h fun J1 hJ1 =>
            wp_join_state0 (α := Unit) (fun _ m' => m' = m2) (fun _ _ m' _ => ?_) (fun _ hJb => by
              first | exact wp_cmp_eq32_true_h rfl (hJb () m2 rfl)
                    | exact wp_cmp_eq32_false_h (by decide)
                        (wp_cmp_eq32_true_h rfl (hJb () m2 rfl))))
          subst m'; call_spec_h hGet
          refine liveCtor_get_spec_h w.domH hmObjs (hLiftR hm2G) hc (idx := 2#32) (by simp)
            (lkPairBufPush1StepAdd_h (pb := want) (x := b) htopSub.symm htLt60 (by omega)
              hwf2.totLen hwf2.stkFit hm2G fun m3 hm3 => ?_)
          call_spec_h hGet
          refine liveCtor_get_spec_h w.domH hmObjs (hLiftR hm3) hc (idx := 1#32) (by simp)
            (lkPairBufPush1Step_h (top := top - 1#64 + 1#64) (x := ty) (by simp [htop1]) ht1Lt60
              htl1 htot1' hwf2.stkFit hm3 fun m4 hm4 => hJ1 _ m4 (mkPush2 hbM htM
                (by simp [lkExprSize]; omega)
                (by simp only [LkExpr.hasLooseBVar, hw1]; exact Bool.or_comm _ _) hm4))
        | letE nm ty val b nd =>
          dsimp only [lkExprTag]; rcases hcurM with ⟨np, tp, vp, bp, hc, _, htM, hvM, hbM⟩
          refine wp_cmp_eq32_false_h (by decide) (wp_pass_i64_h fun J1 hJ1 =>
            wp_dead_join0_h fun _ => wp_cmp_eq32_false_h (by decide)
              (wp_cmp_eq32_false_h (by decide) (wp_pass_i64_h fun J2' hJ2' =>
                wp_cmp_eq32_true_h rfl ?_)))
          call_spec_h hGet
          refine liveCtor_get_spec_h w.domH hmObjs (hLiftR hm2G) hc (idx := 3#32) (by simp)
            (lkPairBufPush1StepAdd_h (pb := want) (x := b) htopSub.symm htLt60 (by omega)
              hwf2.totLen hwf2.stkFit hm2G fun m3 hm3 => ?_)
          call_spec_h hGet
          refine liveCtor_get_spec_h w.domH hmObjs (hLiftR hm3) hc (idx := 2#32) (by simp)
            (lkPairBufPush1Step_h (top := top - 1#64 + 1#64) (x := val) (by simp [htop1]) ht1Lt60
              htl1 htot1' hwf2.stkFit hm3 fun m4 hm4 => ?_)
          call_spec_h hGet
          refine liveCtor_get_spec_h w.domH hmObjs (hLiftR hm4) hc (idx := 1#32) (by simp)
            (lkPairBufPush1Step_h (top := top - 1#64 + 1#64 + 1#64) (x := ty) (by simp [htop2])
              (by have := hwf2.capLe; rw [htop2]; omega)
              (by simp [List.length_drop]; omega)
              (by have := hwf2.totLen; simp [List.length_drop]; omega) hwf2.stkFit hm4 fun m5 hm5 =>
            hJ2' _ m5 (hJ1 _ m5 (mkPush (top' := top - 1#64 + 1#64 + 1#64 + 1#64)
              (ch := [(bp, want + 1#64, b), (vp, want, val), (tp, want, ty)])
              (tl' := ((tail'.drop 16).drop 16).drop 16)
              (by simp only [lkExprWorkSizeH, lkExprSize]; omega) (by rw [htop3']; rfl)
              (by rw [htop3']; omega) (by have := hwf2.totLen; simp [List.length_drop]; omega)
              (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
              (by simp only [LkExpr.hasLooseBVar, List.any_cons, List.any_nil, Bool.or_false, hw1]
                  cases ty.hasLooseBVar want.toNat <;> cases val.hasLooseBVar want.toNat <;>
                  cases b.hasLooseBVar (want.toNat + 1) <;> rfl)
              (fun c hc => by simp at hc; rcases hc with rfl | rfl | rfl <;>
                (simp only [lkExprSize]; omega))
              (by rwa [List.append_assoc, List.append_assoc] at hm5))))
        | mdata md e' =>
          dsimp only [lkExprTag]; rcases hcurM with ⟨mp, ep', hc, _, heM⟩
          refine wp_cmp_eq32_false_h (by decide) (wp_pass_i64_h fun J1 hJ1 =>
            wp_dead_join0_h fun _ => wp_cmp_eq32_false_h (by decide)
              (wp_cmp_eq32_false_h (by decide) (wp_pass_i64_h fun J2' hJ2' =>
                wp_cmp_eq32_false_h (by decide) (wp_pass_i64_h fun J3' hJ3' =>
                  wp_cmp_eq32_true_h rfl ?_))))
          call_spec_h hGet
          refine liveCtor_get_spec_h w.domH hmObjs (hLiftR hm2G) hc (idx := 1#32) (by simp)
            (lkPairBufPush1Step_h (x := e') htopSub.symm htLt60 (by omega) hwf2.totLen hwf2.stkFit
              hm2G fun m3 hm3 => hJ3' _ m3 (hJ2' _ m3 (hJ1 _ m3
                (mkPush1 heM (by simp [lkExprSize]) rfl hm3))))
        | proj sn pi e' =>
          dsimp only [lkExprTag]; rcases hcurM with ⟨sp, ip, ep', hc, _, _, heM⟩
          refine wp_cmp_eq32_false_h (by decide) (wp_pass_i64_h fun J1 hJ1 =>
            wp_dead_join0_h fun _ => wp_cmp_eq32_false_h (by decide)
              (wp_cmp_eq32_false_h (by decide) (wp_pass_i64_h fun J2' hJ2' =>
                wp_cmp_eq32_false_h (by decide) (wp_pass_i64_h fun J3' hJ3' =>
                  wp_cmp_eq32_false_h (by decide) (wp_pass_i64_h fun J4' hJ4' =>
                    wp_cmp_eq32_true_h rfl ?_)))))
          call_spec_h hGet
          refine liveCtor_get_spec_h w.domH hmObjs (hLiftR hm2G) hc (idx := 2#32) (by simp)
            (lkPairBufPush1Step_h (x := e') htopSub.symm htLt60 (by omega) hwf2.totLen hwf2.stkFit
              hm2G fun m3 hm3 => hJ4' _ m3 (hJ3' _ m3 (hJ2' _ m3 (hJ1 _ m3
                (mkPush1 heM (by simp [lkExprSize]) rfl hm3)))))
      · intro _ hJre; exact lkPsetPairReallocH hRealloc (k := 3) (by decide) rfl hwfJ hm1
          (fun m' hm' => mkBrk 0#32 1#32 hwfJ (Or.inl (by decide)) hm')
          (fun c' s' r2 sc' t' m2 hwf2 h3 hm2 =>
            hJre (c', s', r2, sc', pb1, t') m2 ⟨hwf2, hpb1Has, h3, hm2⟩)
    · call_spec_h hUnsh; refine liveExpr_unsh_spec_h w.domH hmObjs hmL_R hcurM fun unsh hunsh => ?_
      rcases hunsh with rfl | rfl
      · refine wp_cmp_eq32_true_h rfl ?_; call_spec_h hPsetIns
        refine lkPsetBufH_insert_step hwf1.pbWf (R := bytes stk (pairBsH stInit tail1) ⋆ Frest ⋆
          Eq mR) (by fperm hmL_norm) fun r regs1 pb1 m1 hgeom1 hpb1Wf hm1 hres => ?_
        have hwf01 := hwf1.upd (SameRegionsGeom.trans hwf1.geom hgeom1) hpb1Wf
        rcases hres with rfl | ⟨rfl, hhas, heqv⟩ | ⟨rfl, heqv⟩
        · exact wp_cmp_eq32_true_h rfl (mkBrk 0#32 1#32 hwf01 (Or.inl (by decide)) (by fperm hm1))
        · exact wp_cmp_eq32_false_h (by decide) (wp_cmp_eq32_true_h rfl
            (ih (cap, stk, top - 1#64, regs1, stkCap, pb1, stInit, tail1) m1 hmeasDrop
              ⟨hwf01, hstInitM, lkDagWorkInvH_skip_cached hdag hcurM hhas heqv⟩
              (by rw [sep_emp]; fperm hm1)))
        · exact wp_cmp_eq32_false_h (by decide) (wp_cmp_eq32_false_h (by decide)
            (hJ2 (regs1, pb1) m1 ⟨hwf01, fun p v h => (heqv p v).mp h, by fperm hm1⟩))
      · exact wp_cmp_eq32_false_h (by decide) (hJ2 (regs, pb) mL
          ⟨hwf1, fun _ _ h => Or.inr h, hmL_norm⟩)
  · intro _ _ _ hL
    exact hL (32#64, raw, 1#64, regs2, stkCap0, pb0, [(ep, idx, e0)], bs0.drop 16) m5
      ⟨⟨SameRegionsGeom.trans hgeom1 hgeom2, hstk0, hnePS, hliveStk0, hpb0Wf, rfl, by decide,
          by decide, by decide, hstk512, by simp [List.length_drop, hbs0Len]; omega, hstkFit⟩,
        fun x hx => by simp at hx; subst hx; exact he0, lkDagWorkInvH_init⟩
      (by rw [sep_emp]; exact hm5'')

end

/-! ## 2. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkExprHasLooseBVarRcSpec
#assert_std3 lkExprHasLooseBVarRcSpec_mono
#assert_std3 lkExprHasLooseBVarRcSpec_xfree
#assert_std3 lk_expr_has_loose_bvar_rc_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillHasBVar
