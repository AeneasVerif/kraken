/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Fresh

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors (lkNameNumHashPartAt)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors (lkExprFVarData)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (lkExprNumObjFields)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase (liveCtor_sep)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
  hiding rcAddList rcAddList_nil rcAddList_cons
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open scoped LeanQbe.T.FC

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcMemSafeLowerPart2Fresh leaked arch imports: {arch.toList}"

private theorem rcAddList_mem_pos (R : BitVec 64 → Nat) :
    ∀ {xs : List (BitVec 64)} {x : BitVec 64}, x ∈ xs → 0 < rcAddList R xs x
  | _ :: rest, x, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · unfold rcAddList rcAdd1; rw [ite_eq_left rfl]; omega
    · have := rcAddList_mem_pos R htl; unfold rcAddList rcAdd1; omega

private theorem rcAddList_eq_lctx (R : BitVec 64 → Nat) :
    ∀ (xs : List (BitVec 64)), rcAddList R xs = UnivAlgLctxWpBase.rcAddList R xs
  | [] => by funext q; simp [rcAddList, UnivAlgLctxWpBase.rcAddList]
  | x :: rest => by
    funext q; simp only [rcAddList, rcAdd1, rcAddList_eq_lctx R rest,
      UnivAlgLctxWpBase.rcAddList, List.count_cons]
    by_cases hqx : q = x
    · subst hqx; simp; omega
    · rw [ite_eq_right hqx, beq_false_of_ne (Ne.symm hqx)]; simp

private theorem bytes_scalar_i64 (a v : BitVec 64) :
    bytes a (scalarToBytes i64 v) = cell64 a v := rfl

private theorem ctor_atPtr_1_u64 (p a v : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a] (scalarToBytes i64 v)) =
      ((cell64 (p + 8#64) a ⋆ emp) ⋆ cell64 (p + 16#64) v ⋆ region (p + 24#64) (cap - 24)) := by
  dsimp only [LkObjPayload.atPtr, array64]
  rw [scalarToBytes_length, show i64.bytes = 8 from rfl, bytes_scalar_i64]
  rfl

private theorem ctor_atPtr_2_u64 (p a b v : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b] (scalarToBytes i64 v)) =
      ((cell64 (p + 8#64) a ⋆ (cell64 (p + 16#64) b ⋆ emp)) ⋆
        cell64 (p + 24#64) v ⋆ region (p + 32#64) (cap - 32)) := by
  dsimp only [LkObjPayload.atPtr, array64]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    scalarToBytes_length, show i64.bytes = 8 from rfl, bytes_scalar_i64]
  rfl

private theorem scalarToBytes_i8 (u : BitVec 8) :
    scalarToBytes i8 u = [u.toNat.toUInt8] := by
  have hall : ∀ b : BitVec 8, scalarToBytes i8 b = [b.toNat.toUInt8] := by decide
  exact hall u

private theorem ctor_atPtr_4_u8 (p a b c d : BitVec 64) (u : BitVec 8) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b, c, d] [u.toNat.toUInt8]) =
      ((cell64 (p + 8#64) a ⋆ (cell64 (p + 16#64) b ⋆
        (cell64 (p + 24#64) c ⋆ (cell64 (p + 32#64) d ⋆ emp)))) ⋆
        cell (t := i8) (p + 40#64) u ⋆ region (p + 41#64) (cap - 41)) := by
  have hbi : bytes (p + 40#64) [u.toNat.toUInt8] = cell (t := i8) (p + 40#64) u := by
    rw [← scalarToBytes_i8 u]; rfl
  dsimp only [LkObjPayload.atPtr, array64]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show p + BitVec.ofNat 64 (8 + [a, b, c, d].length * 8) = p + 40#64 from rfl, hbi]
  rfl

private theorem ctor_atPtr_5_0 (p a b c d e : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b, c, d, e] []) =
      ((cell64 (p + 8#64) a ⋆ (cell64 (p + 16#64) b ⋆
        (cell64 (p + 24#64) c ⋆ (cell64 (p + 32#64) d ⋆ (cell64 (p + 40#64) e ⋆ emp))))) ⋆
        emp ⋆ region (p + 48#64) (cap - 48)) := by
  dsimp only [LkObjPayload.atPtr, array64]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show p + 32#64 + 8 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
    bytes_nil]
  rfl

public section

/-! ## 2. Pure `LkAlgRcState` Constructor Helpers for `lctxMk{C,L}declFresh` -/

theorem liveNameIn_hashAt_l {rt p : BitVec 64} {H : LkHeapMap} {nm : LkName} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hnm : LiveNameIn H p nm) : lkNameHashAt p nm.hash m := by
  dsimp only [lkNameHashAt]
  cases nm with
  | anonymous => rw [hnm]; rw [ite_eq_left (by decide)]; rfl
  | str pre s =>
    rcases hnm with ⟨a, b, hc, _, _⟩
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    obtain ⟨_, F1, _, _, _, hm⟩ := liveCtor_sep hinv hc
    have h24 : p + BitVec.ofNat 64 (8 + [a, b].length * 8) = p + 24#64 := rfl
    rw [h24, bytes_scalar_i64] at hm
    exact ⟨_, by fperm hm⟩
  | num pre n =>
    rcases hnm with ⟨a, b, hc, _, _⟩
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    obtain ⟨_, F1, _, _, _, hm⟩ := liveCtor_sep hinv hc
    have h24 : p + BitVec.ofNat 64 (8 + [a, b].length * 8) = p + 24#64 := rfl
    rw [h24, bytes_scalar_i64] at hm
    exact ⟨_, by fperm hm⟩

theorem lkBox_isTaggedScalar_l (n : BitVec 64) : isTaggedScalar (lkBox n) = true := by
  unfold lkBox isTaggedScalar
  have h1 : (((n <<< (1 : Nat)) ||| 1#64) &&& 1#64) = 1#64 := by
    ext i
    simp only [BitVec.getElem_and, BitVec.getElem_or]
    cases hi : (1#64 : BitVec 64)[i] <;> simp
  simp [h1]

private theorem lkNameNumHashPartAt_box_l (n : BitVec 64) (hn : n.toNat < 2 ^ 63) (m : Mem 64) :
    lkNameNumHashPartAt (lkBox n) n m := by
  dsimp only [lkNameNumHashPartAt]; rw [ite_eq_left (lkBox_isTaggedScalar_l n)]
  symm; unfold lkUnbox lkBox
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases hlt : 1 + i < 64
  · have h1f : (1#64 : BitVec 64).getLsbD (1 + i) = false := by
      rw [BitVec.getLsbD_ofNat]; simp only [hlt, decide_true, Bool.true_and]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
        (by rw [Nat.pow_add, Nat.pow_one]; have := Nat.one_le_two_pow (n := i); omega)]; rfl
    rw [h1f, Bool.or_false, decide_eq_true hlt, Bool.true_and,
      decide_eq_false (by omega : ¬(1 + i < 1)), Bool.not_false, Bool.true_and,
      show 1 + i - 1 = i by omega, BitVec.getLsbD_eq_getElem hi]
  · have hi63 : i = 63 := by omega
    subst hi63
    have hnf : n[63] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt hn]; rfl
    simp [hnf]

theorem liveNatIn_box_l (H : LkHeapMap) (n : BitVec 64) (hn : n.toNat < 2 ^ 63) :
    LiveNatIn H (lkBox n) n.toNat := by
  left; left; refine ⟨by unfold lkMaxSmallNat; omega, ?_⟩
  rw [BitVec.ofNat_toNat]; simp

theorem lkAlgRc_add1_scalar {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {x : BitVec 64} (hSt : LkAlgRcState M H R) (hsc : isTaggedScalar x = true) :
    LkAlgRcState M H (rcAdd1 R x) := by
  rcases hSt with ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, ⟨addrs, hacc⟩, hLive⟩
  have hNone : H x = none := by
    cases hx : H x with
    | none => rfl
    | some ox => rw [(hwf x ox hx).2] at hsc; cases hsc
  refine ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, ⟨addrs, hacc.1, hacc.2.1, fun q oq hq => ?_⟩,
    fun q hq => by
      by_cases hqx : q = x
      · subst hqx; exact Or.inr (Or.inl hsc)
      · exact hLive q (by
          unfold rcSupp at hq ⊢; unfold rcAdd1 at hq; rw [ite_eq_right hqx] at hq; omega)⟩
  have hne : q ≠ x := fun h => by rw [h, hNone] at hq; cases hq
  simpa [rcAdd1, hne] using hacc.2.2 q oq hq

theorem lkAlgRc_insert_fresh_steal {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {cap : Nat}
    (hSt : LkAlgRcState M H (rcAddList R objs))
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false) (hfr : H p = none) (hcap : cap ≤ 2 ^ 64)
    (htag : tag ≤ lkMaxCtorTag) (hobjs : objs.length ≤ lkMaxCtorNumObjs)
    (hsc : sc.length ≤ lkMaxCtorScalarsSize)
    (hsz : lkCtorAlignedSize objs.length sc.length ≤ cap)
    (hcsCap : lkCtorAlignedSize objs.length sc.length < 65536)
    (hchLive : ∀ c ∈ objs, LkLiveObjAtH H c)
    (htc' : LkHeapTcWf M (H.insert p
      (LkHeapObj.mk (lkMkCtorHdr tag objs.length sc.length) cap (.ctor objs sc)))) :
    let eo : LkHeapObj := LkHeapObj.mk (lkMkCtorHdr tag objs.length sc.length) cap (.ctor objs sc)
    LkAlgRcState M (H.insert p eo) (rcAdd1 R p) := by
  dsimp only
  let eo : LkHeapObj := LkHeapObj.mk (lkMkCtorHdr tag objs.length sc.length) cap (.ctor objs sc)
  rcases hSt with ⟨hwf, hnd, _, hmpz, hmpzB, hcs, ⟨addrs, hacc⟩, hRlive⟩
  have hR0live : ∀ q, rcSupp R q → LkLiveObjAtH H q := fun q hq =>
    hRlive q (by unfold rcSupp at hq ⊢; have := rcAddList_le R objs q; omega)
  obtain ⟨_, heoCs, _, _, _⟩ := lkCtorObj_wf_cs_lctx tag objs sc cap htag hobjs hsc hsz hcap hcsCap
  have hwf' : LkHeapWf (H.insert p eo) := lkHeapWf_insert_fresh_lctx hwf hp0 hns
  have hnd' : LkHeapNoDanglingH (H.insert p eo) :=
    lkHeapNoDanglingH_insert_fresh_lctx hnd hfr hchLive
  have hmpz' : LkHeapMpzWf (H.insert p eo) := lkHeapMpzWf_insert_nonMpz_lctx hmpz (by simp [eo])
  have hmpzB' : LkHeapMpzBoundWf (H.insert p eo) :=
    lkHeapMpzBoundWf_insert_nonMpz_lctx hmpzB (by simp [eo])
  have hcs' : ∀ q o, (H.insert p eo) q = some o → LkObjCsSzWf o :=
    lkObjCsSzWf_insert_fresh_lctx hcs heoCs
  have hRc' : LkRcInv (H.insert p eo) (rcAdd1 R p) :=
    ⟨p :: addrs,
      UnivAlgLctxWpBase.lkRcAcc_alloc_steal_list (rcAddList_eq_lctx R objs ▸ hacc) hnd hR0live
      hp0 hns hfr rfl rfl
      fun c hc heq => by
        subst heq
        rcases hchLive c hc with rfl | hscQ | ⟨oc, hoc⟩
        · exact hp0 rfl
        · exact absurd hscQ (by rw [hns]; decide)
        · rw [hfr] at hoc; cases hoc⟩
  have hLive' : ∀ q, rcSupp (rcAdd1 R p) q → LkLiveObjAtH (H.insert p eo) q := fun q hq => by
    by_cases hqp : q = p
    · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
    · have hq0 : rcSupp R q := by
        unfold rcSupp at hq ⊢; unfold rcAdd1 at hq; rw [ite_eq_right hqp] at hq; omega
      rcases hR0live q hq0 with rfl | hscQ | ⟨oq, hoq⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hscQ)
      · exact Or.inr (Or.inr ⟨oq, by simp [LkHeapMap.insert, hqp, hoq]⟩)
  exact ⟨hwf', hnd', htc', hmpz', hmpzB', hcs', hRc', hLive'⟩

theorem lkAlgRc_dec_chain {M : Nat} {rt : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Mem 64 → Prop} (hFr : LkExtFramed ext F) :
    ∀ (xs : List (BitVec 64)),
      LkAlgRcState M H (rcAddList R xs) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m →
      (∀ H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' → LkAlgRcState M H' R →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q m') →
      (xs.foldr (fun x k m0 => lkDecExtCoreSpec (rt, x, ()) m0 (fun _ m1 => k m1)
        (fun _ _ _ _ => False)) Q) m
  | [], hSt, hm, hQ => hQ H m (LkHeapLeOn.refl _ H) hSt hm
  | x :: rest, hSt, hm, hQ => by
    simp only [List.foldr_cons]
    have hSt1 : LkAlgRcState M H (rcAdd1 (rcAddList R rest) x) := by
      have hEq : rcAddList R (x :: rest) = rcAdd1 (rcAddList R rest) x := rfl
      exact hEq ▸ hSt
    refine lkAlgRc_dec hFr hSt1 hm fun _ H1 m1 hle1 hSt2 hm1 => ?_
    have hleR1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at hq ⊢; have := rcAddList_le R rest q; omega)
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) :=
      liveFootprint_reach hSt.2.1 (fun q hq =>
        hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; have := rcAddList_le R (x :: rest) q; omega))
    exact lkAlgRc_dec_chain hFr rest hSt2 hm1 fun H2 m2 hle2 hSt3 hm2 =>
      hQ H2 m2 (hleR1.trans (hle2.anti (heapReach_of_heapLeOn ⟨hfpR.2, hfpR.1⟩ hleR1
        (fun _ h => TwoZoneReach.root h)))) hSt3 hm2

theorem lkAlgRc_name_mk_num_box {M : Nat} {rt pre n : BitVec 64}
    {preN : LkName} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgRcState M H (rcAdd1 R pre))
    (hpre : LiveNameIn H pre preN) (hn : n.toNat < 2 ^ 63)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveNameIn H' r (.num preN n.toNat)) → Q (r, ()) m') :
    lkNameMkNumExtSpec (rt, pre, lkBox n, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨preN.hash, n, regs, live, rm, R0, liveNameIn_hashAt_l hinv hpre,
    lkNameNumHashPartAt_box_l n hn m, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1' := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    have hSt2 : LkAlgRcState M H (rcAddList R [pre, lkBox n]) := by
      have hEq : rcAddList R [pre, lkBox n] = rcAdd1 (rcAdd1 R pre) (lkBox n) := by
        funext q; simp only [rcAddList, rcAdd1]; omega
      rw [hEq]; exact lkAlgRc_add1_scalar hSt (lkBox_isTaggedScalar_l n)
    exact lkAlgRc_dec_chain hFr [pre, lkBox n] hSt2 hm1' fun H2 m3 hle2 hSt3 hm3 =>
      hQ 0#64 H2 m3 hle2 (by rw [ite_eq_left rfl]; exact hSt3) hm3 (fun h => absurd rfl h)
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h32, hcapEq, hliveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have hHashEq : lkMixHash preN.hash n = (LkName.num preN n.toNat).hash := by
      dsimp only [LkName.hash, lkNameNumHashPart]
      rw [ite_eq_left (by omega : n.toNat < 2 ^ 64), BitVec.ofNat_toNat]
      simp
    let eo : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr 2 [pre, lkBox n].length
        (scalarToBytes i64 (LkName.num preN n.toNat).hash).length) cap
        (.ctor [pre, lkBox n] (scalarToBytes i64 (LkName.num preN n.toNat).hash))
    have hszLe : lkCtorAlignedSize [pre, lkBox n].length
        (scalarToBytes i64 (LkName.num preN n.toNat).hash).length ≤ cap := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32
    have hcsCap : lkCtorAlignedSize [pre, lkBox n].length
        (scalarToBytes i64 (LkName.num preN n.toNat).hash).length < 65536 := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      change lkCtorAlignedSize 2 8 < 65536; decide
    obtain ⟨heoWf, _, heoRc, heoTag, heoOth⟩ := lkCtorObj_wf_cs_lctx 2 [pre, lkBox n]
      (scalarToBytes i64 (LkName.num preN n.toNat).hash) cap (by decide)
      (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide)
      hszLe hcapLt hcsCap
    have hmPay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [ctor_atPtr_2_u64,
        show [pre, lkBox n].length = 2 from rfl,
        show (scalarToBytes i64 (LkName.num preN n.toNat).hash).length = 8 by
          rw [scalarToBytes_length]; rfl,
        ← hHashEq]
      fperm hm'
    obtain ⟨hfr, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns heoRc
      hliveNone heoWf rfl hmPay
    have hStSc : LkAlgRcState M H (rcAddList R [pre, lkBox n]) := by
      have hEq : rcAddList R [pre, lkBox n] = rcAdd1 (rcAdd1 R pre) (lkBox n) := by
        funext q; simp only [rcAddList, rcAdd1]; omega
      rw [hEq]; exact lkAlgRc_add1_scalar hSt (lkBox_isTaggedScalar_l n)
    have hchLive : ∀ c ∈ [pre, lkBox n], LkLiveObjAtH H c := fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hSt.2.2.2.2.2.2.2 c (rcAdd1_self_pos R c)
      · exact Or.inr (Or.inl (lkBox_isTaggedScalar_l n))
    have htc' : LkHeapTcWf M (H.insert p eo) :=
      lkHeapTcWf_insert_nonExpr_lctx hSt.2.2.1 hfr hp0 hns (by simp [eo]) hchLive
        (not_liveExprIn_of_other_ne (H := H.insert p eo) (eo := eo)
          (by simp [LkHeapMap.insert]) fun e ht => by
            dsimp only [eo] at ht ⊢; rw [heoTag] at ht; rw [heoOth]; cases e <;>
              simp [Core.ProofsCoreAlgCommon.lkExprTag, lkExprNumObjFields] at ht ⊢)
    have hSt' : LkAlgRcState M (H.insert p eo) (rcAdd1 R p) :=
      lkAlgRc_insert_fresh_steal (p := p) (tag := 2) (objs := [pre, lkBox n])
        (sc := scalarToBytes i64 (LkName.num preN n.toNat).hash) (cap := cap)
        hStSc hp0 hns hfr hcapLt (by decide) (by simp [lkMaxCtorNumObjs])
        (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide)
        hszLe hcsCap hchLive htc'
    have hle := lkHeapLe_of_alloc (obj := eo) hfr
    have hNm' : LiveNameIn (H.insert p eo) p (.num preN n.toNat) :=
      ⟨pre, lkBox n, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNameIn_mono_on hle (fun _ _ _ _ => trivial) trivial hpre,
        liveNatIn_box_l (H.insert p eo) n hn⟩
    exact hQ p (H.insert p eo) m' hle.to_on (by rw [ite_eq_right hp0]; exact hSt') hmExt
      (fun _ => ⟨hle, hNm'⟩)

theorem lkAlgRc_expr_mk_fvar {M : Nat} {rt fidp : BitVec 64} {fid : LkName}
    {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgRcState M H (rcAdd1 R fidp))
    (hfid : LiveNameIn H fidp fid)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.fvar fid)) → Q (r, ()) m') :
    lkExprMkFVarExtSpec (rt, fidp, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨fid.hash, regs, live, rm, R0, liveNameIn_hashAt_l hinv hfid, hmU,
    fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1' := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    refine lkAlgRc_dec hFr hSt hm1' fun _ H1 m2 hle1 hSt1 hm2 =>
      hQ 0#64 H1 m2 hle1 (by rw [ite_eq_left rfl]; exact hSt1) hm2 (fun h => absurd rfl h)
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h24, hcapEq, hliveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have hDataEq : lkExprFVarData fid.hash = (LkExpr.fvar fid).data := lkExprFVarData_eq_data fid
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 1 8, cap := cap,
        pay := .ctor [fidp] (scalarToBytes i64 (LkExpr.fvar fid).data) }
    have hszLe : lkCtorAlignedSize [fidp].length
        (scalarToBytes i64 (LkExpr.fvar fid).data).length ≤ cap := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h24
    have hcsCap : lkCtorAlignedSize [fidp].length
        (scalarToBytes i64 (LkExpr.fvar fid).data).length < 65536 := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      change lkCtorAlignedSize 1 8 < 65536; decide
    obtain ⟨heoWf, _, heoRc, heoTag, heoOth⟩ := lkCtorObj_wf_cs_lctx 1 [fidp]
      (scalarToBytes i64 (LkExpr.fvar fid).data) cap (by decide)
      (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide)
      hszLe hcapLt hcsCap
    have hmPay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [ctor_atPtr_1_u64, ← hDataEq]; fperm hm'
    obtain ⟨hfr, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns heoRc
      hliveNone heoWf rfl hmPay
    have hle := lkHeapLe_of_alloc (obj := eo) hfr
    have hFv : LiveExprIn (H.insert p eo) p (.fvar fid) :=
      ⟨fidp, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNameIn_mono_on hle (fun _ _ _ _ => trivial) trivial hfid⟩
    have hchLive : ∀ c ∈ [fidp], LkLiveObjAtH H c := fun c hc => by
      simp at hc; subst hc; exact hSt.2.2.2.2.2.2.2 c (rcAdd1_self_pos R c)
    have htc' : LkHeapTcWf M (H.insert p eo) :=
      lkHeapTcWf_insert_expr_lctx hSt.1 hSt.2.2.1 hfr hp0 hns (by simp [eo]) hchLive hFv
        (by simp [lkMDataDepth]) trivial
    have hSt' := lkAlgRc_insert_fresh_steal (by simpa [rcAddList] using hSt) hp0 hns hfr hcapLt
      (by decide) (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszLe hcsCap
      hchLive htc'
    exact hQ p (H.insert p eo) m' hle.to_on (by rw [ite_eq_right hp0]; exact hSt') hmExt
      (fun _ => ⟨hle, hFv⟩)

theorem lkAlgRc_ldecl_mk_cdecl {M : Nat} {rt idxNum fidp unp typ : BitVec 64}
    {bi : BitVec 32} {fid un : LkName} {tyE : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgRcState M H (rcAddList R [lkBox idxNum, fidp, unp, typ]))
    (hidx : idxNum.toNat < 2 ^ 63) (hfid : LiveNameIn H fidp fid)
    (hun : LiveNameIn H unp un) (hty : LiveExprIn H typ tyE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLctxEntryMemSafe H' r fid) → Q (r, ()) m') :
    lkLdeclMkCdeclExtSpec (rt, lkBox idxNum, fidp, unp, typ, bi, ()) m Q X := by
  dsimp only [lkLdeclMkCdeclExtSpec, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by decide)]
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ | ⟨regs', cap, hgeom, hp0, hal, hns, h48, hcapEq, _, _, _,
      hliveNone, hm1⟩
  · rw [ite_eq_left rfl]
    have hm1' := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgRc_dec_chain hFr [lkBox idxNum, fidp, unp, typ] hSt hm1'
      fun H' m' hle hSt' hm' => hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hSt') hm'
        (fun h => absurd rfl h)
  · rw [ite_eq_right hp0]
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have h48' : 48 ≤ cap := by simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h48
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (4#32 : BitVec 32).toNat = 4 from rfl,
      show (1#32 : BitVec 32).toNat = 1 from rfl,
      List.replicate, array64_cons, array64_nil] at hm1
    have ha1 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : p + 24#64 + 8 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
    have ha4 : p + BitVec.ofNat 64 (8 + 4 * 8) = p + 40#64 := rfl
    rw [ha1, ha2, ha3, ha4] at hm1
    have hregSp : region (p + 40#64) (cap - 40) =
        (region (p + 40#64) 1 ⋆ region (p + 41#64) (cap - 41)) := by
      have hsp := region_split_at (p := p + 40#64) (a := 1) (b := cap - 40) (by omega) (by omega)
      rw [show p + 40#64 + BitVec.ofNat 64 1 = p + 41#64 by rw [BitVec.add_assoc]; rfl] at hsp
      exact hsp
    have hcap40 : cap - (8 + 4 * 8) = cap - 40 := rfl
    rw [hcap40, hregSp] at hm1
    let Rbase : Mem 64 → Prop :=
      MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 4 1) ⋆ region (p + 41#64) (cap - 41) ⋆ R0
    have hm1B : (region (p + 40#64) 1 ⋆ (cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆
        cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) 1#64 ⋆ Rbase)) m1 := by
      dsimp only [Rbase]; fperm hm1
    obtain ⟨mB, mRest, huB, hdB, ⟨bs1, hbs1Len, rfl⟩, hmRest⟩ := sep_iff.mp hm1B
    rcases bs1 with _ | ⟨b0, _ | _⟩ <;> simp at hbs1Len
    let b0v : BitVec 8 := BitVec.ofNat 8 b0.toNat
    have hc1 : cell (t := i8) (p + 40#64) b0v ([b0].At (p + 40#64)) := by
      have hsc : scalarToBytes i8 b0v = [b0] := by
        rw [scalarToBytes_i8]
        have hb : b0v.toNat.toUInt8 = b0 := by
          dsimp only [b0v]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b0.toNat_lt]; simp
        rw [hb]
      change (scalarToBytes i8 b0v).At (p + 40#64) = [b0].At (p + 40#64); rw [hsc]
    have hm1' : (cell (t := i8) (p + 40#64) b0v ⋆ (cell64 (p + 8#64) 1#64 ⋆
        cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
        cell64 (p + 32#64) 1#64 ⋆ Rbase)) m1 := sep_iff.mpr ⟨_, mRest, huB, hdB, hc1, hmRest⟩
    have ho0 : p + 8#64 + ((0#32).setWidth 64 <<< 3) = p + 8#64 := by simp
    have ho1 : p + 8#64 + ((1#32).setWidth 64 <<< 3) = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ho2 : p + 8#64 + ((2#32).setWidth 64 <<< 3) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have ho3 : p + 8#64 + ((3#32).setWidth 64 <<< 3) = p + 32#64 := by rw [BitVec.add_assoc]; rfl
    have ho4 : p + 8#64 + (32#32).setWidth 64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
    refine ⟨1#64, cell (t := i8) (p + 40#64) b0v ⋆ cell64 (p + 16#64) 1#64 ⋆
        cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) 1#64 ⋆ Rbase,
      by rw [ho0]; fperm hm1', fun m2 hm2 => ?_⟩
    rw [ho0] at hm2
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell (t := i8) (p + 40#64) b0v ⋆
        cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) 1#64 ⋆ Rbase,
      by rw [ho1]; fperm hm2, fun m3 hm3 => ?_⟩
    rw [ho1] at hm3
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell (t := i8) (p + 40#64) b0v ⋆ cell64 (p + 32#64) 1#64 ⋆ Rbase,
      by rw [ho2]; fperm hm3, fun m4 hm4 => ?_⟩
    rw [ho2] at hm4
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell64 (p + 24#64) unp ⋆ cell (t := i8) (p + 40#64) b0v ⋆ Rbase,
      by rw [ho3]; fperm hm4, fun m5 hm5 => ?_⟩
    rw [ho3] at hm5
    refine ⟨b0v, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell64 (p + 24#64) unp ⋆ cell64 (p + 32#64) typ ⋆ Rbase,
      by rw [ho4]; fperm hm5, fun m6 hm6 => ?_⟩
    rw [ho4] at hm6
    let bi8 : BitVec 8 := (bi &&& 3#32).setWidth 8
    let biVal : LkBinderInfo := match (bi &&& 3#32).toNat with
      | 0 => .default | 1 => .implicit | 2 => .strictImplicit | _ => .instImplicit
    have hbiEq : biVal.toU8 = bi8 := by
      have hlt4 : (bi &&& 3#32).toNat < 4 := by
        rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have h8 : bi8.toNat = (bi &&& 3#32).toNat := by
        dsimp only [bi8]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      apply BitVec.eq_of_toNat_eq; rw [h8]; dsimp only [biVal]
      match h : (bi &&& 3#32).toNat with
      | 0 | 1 | 2 | 3 => rfl
      | n + 4 => omega
    let eo : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr 0 [lkBox idxNum, fidp, unp, typ].length [bi8.toNat.toUInt8].length)
        cap (.ctor [lkBox idxNum, fidp, unp, typ] [bi8.toNat.toUInt8])
    have hszLe : lkCtorAlignedSize [lkBox idxNum, fidp, unp, typ].length
        [bi8.toNat.toUInt8].length ≤ cap := by
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h48
    obtain ⟨heoWf, _, heoRc, heoTag, heoOth⟩ := lkCtorObj_wf_cs_lctx 0
      [lkBox idxNum, fidp, unp, typ] [bi8.toNat.toUInt8] cap (by decide)
      (by simp [lkMaxCtorNumObjs]) (by change 1 ≤ lkMaxCtorScalarsSize; decide) hszLe hcapLt
      (by change lkCtorAlignedSize 4 1 < 65536; decide)
    have hmPay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m6 := by
      dsimp only [eo]; rw [ctor_atPtr_4_u8]; dsimp only [Rbase, bi8] at hm6 ⊢; fperm hm6
    obtain ⟨hfr, hmExt⟩ := hIns p cap regs' m6 eo.hdr eo.pay hgeom hp0 hal hns heoRc
      hliveNone heoWf rfl hmPay
    have hchLive : ∀ c ∈ [lkBox idxNum, fidp, unp, typ], LkLiveObjAtH H c := fun c hc =>
      hSt.2.2.2.2.2.2.2 c (rcAddList_mem_pos R hc)
    have htc' : LkHeapTcWf M (H.insert p eo) :=
      lkHeapTcWf_insert_nonExpr_lctx hSt.2.2.1 hfr hp0 hns (by simp [eo]) hchLive
        (not_liveExprIn_of_other_ne (H := H.insert p eo) (eo := eo)
          (by simp [LkHeapMap.insert]) fun e ht => by
            dsimp only [eo] at ht ⊢; rw [heoTag] at ht; rw [heoOth]; cases e <;>
              simp [Core.ProofsCoreAlgCommon.lkExprTag, lkExprNumObjFields] at ht ⊢)
    have hSt' : LkAlgRcState M (H.insert p eo) (rcAdd1 R p) :=
      lkAlgRc_insert_fresh_steal (p := p) (tag := 0) (objs := [lkBox idxNum, fidp, unp, typ])
        (sc := [bi8.toNat.toUInt8]) (cap := cap) hSt hp0 hns hfr hcapLt (by decide)
        (by simp [lkMaxCtorNumObjs]) (by change 1 ≤ lkMaxCtorScalarsSize; decide) hszLe
        (by change lkCtorAlignedSize 4 1 < 65536; decide) hchLive htc'
    have hle := lkHeapLe_of_alloc (obj := eo) hfr
    have hent : LiveLctxEntryMemSafe (H.insert p eo) p fid :=
      Or.inl ⟨lkBox idxNum, fidp, unp, typ, idxNum.toNat, un, tyE, biVal,
        ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, by rw [hbiEq]⟩⟩,
        liveNatIn_box_l _ idxNum hidx,
        liveNameIn_mono_on hle (fun _ _ _ _ => trivial) trivial hfid,
        liveNameIn_mono_on hle (fun _ _ _ _ => trivial) trivial hun,
        liveExprIn_mono_on hle (fun _ _ _ _ => trivial) trivial hty⟩
    exact hQ p (H.insert p eo) m6 hle.to_on (by rw [ite_eq_right hp0]; exact hSt') hmExt
      (fun _ => ⟨hle, hent⟩)

theorem lkAlgRc_ldecl_mk_ldecl {M : Nat} {rt idxNum fidp unp typ valp : BitVec 64}
    {fid un : LkName} {tyE valE : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgRcState M H (rcAddList R [lkBox idxNum, fidp, unp, typ, valp]))
    (hidx : idxNum.toNat < 2 ^ 63) (hfid : LiveNameIn H fidp fid)
    (hun : LiveNameIn H unp un) (hty : LiveExprIn H typ tyE) (hval : LiveExprIn H valp valE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLctxEntryMemSafe H' r fid) → Q (r, ()) m') :
    lkLdeclMkLdeclExtSpec (rt, lkBox idxNum, fidp, unp, typ, valp, ()) m Q X := by
  dsimp only [lkLdeclMkLdeclExtSpec, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by decide)]
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ | ⟨regs', cap, hgeom, hp0, hal, hns, h48, hcapEq, _, _, _,
      hliveNone, hm1⟩
  · rw [ite_eq_left rfl]
    have hm1' := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgRc_dec_chain hFr [lkBox idxNum, fidp, unp, typ, valp] hSt hm1'
      fun H' m' hle hSt' hm' => hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hSt') hm'
        (fun h => absurd rfl h)
  · rw [ite_eq_right hp0]
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have h48' : 48 ≤ cap := by simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h48
    simp only [show (1#32 : BitVec 32).toNat = 1 from rfl,
      show (5#32 : BitVec 32).toNat = 5 from rfl,
      show (0#32 : BitVec 32).toNat = 0 from rfl,
      List.replicate, array64_cons, array64_nil] at hm1
    have ha1 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : p + 24#64 + 8 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
    have ha4 : p + 32#64 + 8 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
    have ha5 : p + BitVec.ofNat 64 (8 + 5 * 8) = p + 48#64 := rfl
    rw [ha1, ha2, ha3, ha4, ha5, show cap - (8 + 5 * 8) = cap - 48 from rfl] at hm1
    let Rbase : Mem 64 → Prop :=
      MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 5 0) ⋆ region (p + 48#64) (cap - 48) ⋆ R0
    have ho0 : p + 8#64 + ((0#32).setWidth 64 <<< 3) = p + 8#64 := by simp
    have ho1 : p + 8#64 + ((1#32).setWidth 64 <<< 3) = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ho2 : p + 8#64 + ((2#32).setWidth 64 <<< 3) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have ho3 : p + 8#64 + ((3#32).setWidth 64 <<< 3) = p + 32#64 := by rw [BitVec.add_assoc]; rfl
    have ho4 : p + 8#64 + ((4#32).setWidth 64 <<< 3) = p + 40#64 := by rw [BitVec.add_assoc]; rfl
    refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
        cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) 1#64 ⋆ Rbase,
      by rw [ho0]; dsimp only [Rbase]; fperm hm1, fun m2 hm2 => ?_⟩
    rw [ho0] at hm2
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 24#64) 1#64 ⋆
        cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) 1#64 ⋆ Rbase,
      by rw [ho1]; fperm hm2, fun m3 hm3 => ?_⟩
    rw [ho1] at hm3
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) 1#64 ⋆ Rbase,
      by rw [ho2]; fperm hm3, fun m4 hm4 => ?_⟩
    rw [ho2] at hm4
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell64 (p + 24#64) unp ⋆ cell64 (p + 40#64) 1#64 ⋆ Rbase,
      by rw [ho3]; fperm hm4, fun m5 hm5 => ?_⟩
    rw [ho3] at hm5
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell64 (p + 24#64) unp ⋆ cell64 (p + 32#64) typ ⋆ Rbase,
      by rw [ho4]; fperm hm5, fun m6 hm6 => ?_⟩
    rw [ho4] at hm6
    let eo : LkHeapObj :=
      LkHeapObj.mk
        (lkMkCtorHdr 1 [lkBox idxNum, fidp, unp, typ, valp].length ([] : List UInt8).length)
        cap (.ctor [lkBox idxNum, fidp, unp, typ, valp] [])
    have hszLe : lkCtorAlignedSize [lkBox idxNum, fidp, unp, typ, valp].length 0 ≤ cap := by
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h48
    obtain ⟨heoWf, _, heoRc, heoTag, heoOth⟩ := lkCtorObj_wf_cs_lctx 1
      [lkBox idxNum, fidp, unp, typ, valp] [] cap (by decide)
      (by simp [lkMaxCtorNumObjs]) (by decide) hszLe hcapLt
      (by change lkCtorAlignedSize 5 0 < 65536; decide)
    have hmPay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m6 := by
      dsimp only [eo]; rw [ctor_atPtr_5_0]; dsimp only [Rbase] at hm6; fperm hm6
    obtain ⟨hfr, hmExt⟩ := hIns p cap regs' m6 eo.hdr eo.pay hgeom hp0 hal hns heoRc
      hliveNone heoWf rfl hmPay
    have hchLive : ∀ c ∈ [lkBox idxNum, fidp, unp, typ, valp], LkLiveObjAtH H c := fun c hc =>
      hSt.2.2.2.2.2.2.2 c (rcAddList_mem_pos R hc)
    have htc' : LkHeapTcWf M (H.insert p eo) :=
      lkHeapTcWf_insert_nonExpr_lctx hSt.2.2.1 hfr hp0 hns (by simp [eo]) hchLive
        (not_liveExprIn_of_other_ne (H := H.insert p eo) (eo := eo)
          (by simp [LkHeapMap.insert]) fun e ht => by
            dsimp only [eo] at ht ⊢; rw [heoTag] at ht; rw [heoOth]; cases e <;>
              simp [Core.ProofsCoreAlgCommon.lkExprTag, lkExprNumObjFields] at ht ⊢)
    have hSt' : LkAlgRcState M (H.insert p eo) (rcAdd1 R p) :=
      lkAlgRc_insert_fresh_steal (p := p) (tag := 1) (objs := [lkBox idxNum, fidp, unp, typ, valp])
        (sc := []) (cap := cap) hSt hp0 hns hfr hcapLt (by decide)
        (by simp [lkMaxCtorNumObjs]) (by decide) hszLe
        (by change lkCtorAlignedSize 5 0 < 65536; decide)
        hchLive htc'
    have hle := lkHeapLe_of_alloc (obj := eo) hfr
    have hent : LiveLctxEntryMemSafe (H.insert p eo) p fid :=
      Or.inr ⟨lkBox idxNum, fidp, unp, typ, valp, idxNum.toNat, un, tyE, valE,
        ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNatIn_box_l _ idxNum hidx,
        liveNameIn_mono_on hle (fun _ _ _ _ => trivial) trivial hfid,
        liveNameIn_mono_on hle (fun _ _ _ _ => trivial) trivial hun,
        liveExprIn_mono_on hle (fun _ _ _ _ => trivial) trivial hty,
        liveExprIn_mono_on hle (fun _ _ _ _ => trivial) trivial hval⟩
    exact hQ p (H.insert p eo) m6 hle.to_on (by rw [ite_eq_right hp0]; exact hSt') hmExt
      (fun _ => ⟨hle, hent⟩)


end

#assert_std3 liveNatIn_box_l
#assert_std3 lkAlgRc_dec_chain
#assert_std3 liveNameIn_hashAt_l
#assert_std3 lkBox_isTaggedScalar_l
#assert_std3 lkAlgRc_add1_scalar
#assert_std3 lkAlgRc_insert_fresh_steal
#assert_std3 lkAlgRc_name_mk_num_box
#assert_std3 lkAlgRc_expr_mk_fvar
#assert_std3 lkAlgRc_ldecl_mk_cdecl
#assert_std3 lkAlgRc_ldecl_mk_ldecl

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Fresh
