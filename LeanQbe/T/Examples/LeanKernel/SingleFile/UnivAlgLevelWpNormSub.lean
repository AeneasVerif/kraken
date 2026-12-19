/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase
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
# Wave-E3 `lk_level_normalize` Sub-Loop WPs on `LkTwoZoneExtInv` (`UnivAlgLevelWpNormSub`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) exact-RC sub-loop WP infrastructure for
`Core/Level.lean:lk_level_normalize` on `LkTwoZoneExtInv` + `LkTempState` (ZERO `LkBaseWorld`,
ZERO `lkLevelSize < 2^60`!):

1. **Exact Temporary RC Multiset & Framing:** `lkNormQuadsRc`, `lkNormStateRc`, `LkExtFramed`
   lifting for `allocMap3`/4-buffer scratch arrays, `lkTwoZoneExt_free_bytes`, and `LkProtected`
   monotonicity across `LkTempState` steps.
2. **Logical State `LkNormTzSt` & `LkNormFramesWfTz`:** exact two-zone frame well-formedness and
   exact RC state invariant (`RawInv`, `SemInv`, `Inv`).
3. **Sub-Loop WPs:** `lkNormExit_tz_wp`, `lkNormFinishMaxDec_tz_wp`, `lkNormPendPushMax_tz_wp`,
   `lkNormPendDrainDesc_tz_wp`, `lkNormPendDrainAsc_tz_wp`, `lkNormFstkLoop_tz_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormSub

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (liveCtor_objTag liveCtor_ctorGet)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLevelWpNormSub leaked arch imports: {arch.toList}"

local fc_simp_set! wpNS := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_and_eq, wp_let_or_eq, wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_select_eq,
  wp_let_zext_eq, wp_let_trunc_eq, wp_let_ofBool_eq, wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge, vals_nil, vals_cons,
  Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there, evalBits_eq_beq, evalBits_ne_bne,
  evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq, evalBits_uge_eq, lift1, lift2, liftCmp,
  shl_three, cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true,
  beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true, BitVec.reduceToNat, Nat.reduceMod,
  Nat.reduceLeDiff]

public section

/-! ## 1. Exact Temporary RC Multiset, `LkExtFramed`, & `LkProtected` Helpers -/

/-- Owned `lhsPtr` multiset stored in kind-2 (`imaxRhs`) frames of `fWords`. -/
@[expose] def lkNormQuadsRc : List (BitVec 64) → BitVec 64 → Nat
  | w0 :: _ :: _ :: w3 :: rest =>
    if w0 = 2#64 then rcAdd1 (lkNormQuadsRc rest) w3 else lkNormQuadsRc rest
  | _ => fun _ => 0

theorem lkNormQuadsRc_nil : lkNormQuadsRc [] = (fun _ => 0) := rfl

theorem lkNormQuadsRc_append {xs ys : List (BitVec 64)} {n : Nat} (hlen : xs.length = 4 * n) :
    lkNormQuadsRc (xs ++ ys) = rcAdd (lkNormQuadsRc xs) (lkNormQuadsRc ys) := by
  induction n generalizing xs with
  | zero =>
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; simp [lkNormQuadsRc, rcAdd_zero_left]
  | succ k ih =>
    rcases xs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · simp at hlen; omega
    · simp at hlen; omega
    · simp at hlen; simp only [List.cons_append, lkNormQuadsRc]
      rw [ih (by omega)]
      split
      · rw [rcAdd_rcAdd1_left]
      · rfl

theorem lkNormQuadsRc_quad (w0 w1 w2 w3 : BitVec 64) :
    lkNormQuadsRc [w0, w1, w2, w3] = if w0 = 2#64 then rcList [w3] else (fun _ => 0) := by
  simp [lkNormQuadsRc, rcList_cons, rcList_nil]

theorem lkNormQuadsRc_append4 {ws : List (BitVec 64)} {n : Nat} (hlen : ws.length = 4 * n)
    (w0 w1 w2 w3 : BitVec 64) :
    lkNormQuadsRc (ws ++ [w0, w1, w2, w3]) =
      if w0 = 2#64 then rcAdd1 (lkNormQuadsRc ws) w3 else lkNormQuadsRc ws := by
  rw [lkNormQuadsRc_append hlen, lkNormQuadsRc_quad]
  split
  · rw [rcList_cons, rcList_nil, rcAdd_rcAdd1_right, rcAdd_zero_right]
  · rw [rcAdd_zero_right]

theorem lkNormQuadsRc_take_step {ws : List (BitVec 64)} {k : Nat} (hk : 4 * (k + 1) ≤ ws.length) :
    lkNormQuadsRc (ws.take (4 * (k + 1))) =
      if ws[4 * k]'(by omega) = 2#64 then
        rcAdd1 (lkNormQuadsRc (ws.take (4 * k))) (ws[4 * k + 3]'(by omega))
      else lkNormQuadsRc (ws.take (4 * k)) := by
  have hlen : (ws.take (4 * k)).length = 4 * k := List.length_take_of_le (by omega)
  have h1 : ws.take (4 * (k + 1)) = ws.take (4 * k) ++
      [ws[4 * k]'(by omega), ws[4 * k + 1]'(by omega),
       ws[4 * k + 2]'(by omega), ws[4 * k + 3]'(by omega)] := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 _
      rw [List.length_take_of_le (by omega)] at hi1
      rw [List.getElem_take]
      by_cases hlt : i < 4 * k
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega)]
        have h0 : i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3 := by omega
        rcases h0 with rfl | rfl | rfl | rfl <;>
          simp [hlen, show 4 * k + 1 - 4 * k = 1 by omega, show 4 * k + 2 - 4 * k = 2 by omega,
            show 4 * k + 3 - 4 * k = 3 by omega]
  rw [h1, lkNormQuadsRc_append4 hlen]

/-- Exact temporary-handle RC multiset held by `lk_level_normalize` at any loop point. -/
@[expose] def lkNormStateRc (T0 : BitVec 64 → Nat) (aWords fWords : List (BitVec 64))
    (hasRes : BitVec 32) (res : BitVec 64) (oom : BitVec 32) : BitVec 64 → Nat :=
  rcAdd T0 (rcAdd (rcList aWords)
    (rcAdd (lkNormQuadsRc fWords)
      (if oom = 0#32 ∧ hasRes = 1#32 then rcList [res] else fun _ => 0)))

theorem rcList_take_step {ws : List (BitVec 64)} {k : Nat} (hk : k < ws.length) :
    rcList (ws.take (k + 1)) = rcAdd1 (rcList (ws.take k)) (ws[k]'hk) := by
  rw [List.take_succ_eq_append_getElem hk, rcList_append, rcList_cons, rcList_nil,
    rcAdd_rcAdd1_right, rcAdd_zero_right]

theorem rcList_pos_of_mem {ws : List (BitVec 64)} {x : BitVec 64} (hx : x ∈ ws) :
    0 < rcList ws x := by
  induction ws with
  | nil => cases hx
  | cons y ys ih =>
    rw [rcList_cons]; rcases List.mem_cons.mp hx with rfl | hmem
    · simp [rcAdd1]
    · have := ih hmem; simp only [rcAdd1]; split <;> omega

theorem lkNormQuadsRc_pos_of_frame {fs : List LkNormFrame} {k orig lhsNorm lp rp}
    (hmem : LkNormFrame.imaxRhs k orig lhsNorm lp rp ∈ fs) :
    0 < lkNormQuadsRc (lkNormQuadWords fs) lp := by
  induction fs with
  | nil => cases hmem
  | cons f rest ih =>
    simp only [lkNormQuadWords, lkNormQuadsRc]
    rcases List.mem_cons.mp hmem with rfl | hr
    · simp [LkNormFrame.words, rcAdd1]
    · have := ih hr; split
      · simp only [rcAdd1]; split <;> omega
      · exact this

theorem rcAdd_le_left (A B : BitVec 64 → Nat) : ∀ p, A p ≤ rcAdd A B p :=
  fun _ => Nat.le_add_right _ _

theorem rcAdd_le_right (A B : BitVec 64 → Nat) : ∀ p, B p ≤ rcAdd A B p :=
  fun _ => Nat.le_add_left _ _

theorem lkExtFramed_insert_region {ext : AllocMap} {p : BitVec 64} {cap : Nat}
    {F : Mem 64 → Prop} (hpos : 0 < cap) (hF : LkExtFramed ext F) :
    LkExtFramed (AllocMap.insert ext p cap) (region p cap ⋆ F) :=
  lkExtFramed_insert (fun _ hm => region_mem_base hpos hm) hF

theorem lkExtFramed_insert_bytes {ext : AllocMap} {p : BitVec 64} {cap : Nat}
    {bs : List UInt8} {F : Mem 64 → Prop} (hpos : 0 < bs.length) (hF : LkExtFramed ext F) :
    LkExtFramed (AllocMap.insert ext p cap) (bytes p bs ⋆ F) :=
  lkExtFramed_insert (fun _ hm => region_mem_base (by omega) (bytes_to_region hm)) hF

theorem lkExtFramed_perm {ext : AllocMap} {F1 F2 : Mem 64 → Prop}
    (hEq : ∀ m, F2 m → F1 m) (hF : LkExtFramed ext F1) : LkExtFramed ext F2 :=
  fun q c hqc m hm => hF q c hqc m (hEq m hm)

theorem lkExtFramed_allocMap3_reg {ext : AllocMap} {fPtr aPtr pPtr : BitVec 64}
    {fCap aCap pCap : Nat} {F : Mem 64 → Prop}
    (hf : 0 < fCap) (ha : 0 < aCap) (hp : 0 < pCap) (hF : LkExtFramed ext F) :
    LkExtFramed (allocMap3 ext fPtr fCap aPtr aCap pPtr pCap)
      (region fPtr fCap ⋆ region aPtr aCap ⋆ region pPtr pCap ⋆ F) := by
  unfold allocMap3
  have h1 := lkExtFramed_insert_region (p := fPtr) hf hF
  have h2 := lkExtFramed_insert_region (p := aPtr) ha h1
  have h3 := lkExtFramed_insert_region (p := pPtr) hp h2
  exact lkExtFramed_perm (fun _ hm => by fperm hm) h3

theorem lkExtFramed_allocMap3 {ext : AllocMap} {fPtr aPtr pPtr : BitVec 64}
    {fCap aCap pCap : Nat} {bsF bsA bsP : List UInt8} {F : Mem 64 → Prop}
    (hf : 0 < bsF.length) (ha : 0 < bsA.length) (hp : 0 < bsP.length) (hF : LkExtFramed ext F) :
    LkExtFramed (allocMap3 ext fPtr fCap aPtr aCap pPtr pCap)
      (bytes fPtr bsF ⋆ bytes aPtr bsA ⋆ bytes pPtr bsP ⋆ F) := by
  unfold allocMap3
  have h1 := lkExtFramed_insert_bytes (p := fPtr) (cap := fCap) hf hF
  have h2 := lkExtFramed_insert_bytes (p := aPtr) (cap := aCap) ha h1
  have h3 := lkExtFramed_insert_bytes (p := pPtr) (cap := pCap) hp h2
  exact lkExtFramed_perm (fun _ hm => by fperm hm) h3

theorem lkTwoZoneExt_free_bytes {rt p : BitVec 64} {cap : Nat} {H : LkHeapMap}
    {ext : AllocMap} {bs : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (hp0 : p ≠ 0#64) (hpos : 0 < cap) (hnone : ext p = none) (hlen : bs.length = cap)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext p cap) ⋆
      bytes p bs ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q () m') :
    c0MheapFreeSpec (rt, p, ()) m Q X := by
  have hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext p cap) ⋆
      region p cap ⋆ F) m := by
    have h1 : (bytes p bs ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext p cap) ⋆
        F)) m := by fperm hm
    have h2 : (region p cap ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext p cap) ⋆
        F)) m := sep_mono (fun _ hb => by rw [← hlen]; exact bytes_to_region hb) h1
    fperm h2
  refine lkTwoZoneExt_free hp0 hpos (by simp [AllocMap.insert]) hm' fun m' _ hm1 => ?_
  rw [allocMap_erase_insert6 hnone] at hm1
  exact hQ m' hm1

theorem lkHeapLeOn_protected_trans_sub {H0 H1 H2 H3 : LkHeapMap} {R0 T0 T2 : BitVec 64 → Nat}
    (hs1 : LkTempState H0 R0 H1 T0) (hT : ∀ q, T0 q ≤ T2 q)
    (h12 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H2)
    (h23 : LkHeapLeOn (LkProtected H0 H2 T2) H2 H3) :
    LkHeapLeOn (LkProtected H0 H1 T0) H1 H3 :=
  lkHeapLeOn_protected_trans hs1 h12 (LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T hT hp) h23)

theorem lkProtected_step {H0 H1 H2 : LkHeapMap} {R0 T0 T1 : BitVec 64 → Nat}
    (hs1 : LkTempState H0 R0 H1 T1) (hT : ∀ q, T0 q ≤ T1 q)
    (hle : LkHeapLeOn (LkProtected H0 H1 T1) H1 H2) :
    LkHeapLeOn (LkProtected H0 H1 T0) H1 H2 ∧
    (∀ p, LkProtected H0 H1 T0 p → LkProtected H0 H2 T0 p) ∧
    (∀ p u, LkProtected H0 H1 T0 p → LiveLevelIn H1 p u → LiveLevelIn H2 p u) := by
  have hle0 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H2 :=
    LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T hT hp) hle
  refine ⟨hle0, fun p hp => hp.elim Or.inl fun hR => ?_, fun p u hp hu => ?_⟩
  · exact Or.inr (heapReach_of_heapLeOn
      (liveFootprint_reach hs1.2.2.1 fun q hq => hs1.2.2.2.1 q (Nat.lt_of_lt_of_le hq (hT q)))
      (LkHeapLeOn.anti (fun _ h => Or.inr h) hle0) (fun _ hr => TwoZoneReach.root hr) p hR)
  · exact liveLevelIn_mono_on hle0 (fun a b ha he => ha.elim
      (fun h0 => Or.inl ((lkTempState_rev_H0 hs1).2 a b h0 he))
      (fun hR => Or.inr (TwoZoneReach.step hR he))) hp hu

theorem liveLevelIn_mono_Tsub {H0 H1 H2 : LkHeapMap} {R0 T1 : BitVec 64 → Nat}
    {p : BitVec 64} {u : LkLevel}
    (hs1 : LkTempState H0 R0 H1 T1) (hle : LkHeapLeOn (LkProtected H0 H1 T1) H1 H2)
    (hpT : 0 < T1 p) (hu : LiveLevelIn H1 p u) : LiveLevelIn H2 p u :=
  liveLevelIn_mono_protected hs1 hle (lkProtected_of_T hpT) hu

theorem liveLevelIn_zero_iff_tz {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) :
    (p = 1#64 ↔ u = .zero) ∧ (isTaggedScalar p = true ↔ u = .zero) := by
  cases u with
  | zero => rw [h]; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => by decide⟩⟩
  | succ _ | param _ | mvar _ =>
    rcases h with ⟨_, hc, _⟩
    exact ⟨⟨fun h1 => by subst h1; exact absurd hc.2.1 (by decide), fun h => by cases h⟩,
      ⟨(fun hs => by rw [hc.2.1] at hs; cases hs), (fun h => by cases h)⟩⟩
  | max _ _ | imax _ _ =>
    rcases h with ⟨_, _, hc, _, _⟩
    exact ⟨⟨fun h1 => by subst h1; exact absurd hc.2.1 (by decide), fun h => by cases h⟩,
      ⟨(fun hs => by rw [hc.2.1] at hs; cases hs), (fun h => by cases h)⟩⟩

private theorem twoZoneCtor_child_edge {H : LkHeapMap} {p c : BitVec 64} {tag : Nat}
    {ptrs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag ptrs sc) (hmem : c ∈ ptrs) :
    TwoZoneEdge H LkPersistMap.empty p c :=
  Or.inl ⟨tag, ptrs, sc, hc, hmem⟩

theorem lkTwoZoneExt_level_max_lhs {rt p : BitVec 64} {H0 H : LkHeapMap}
    {R0 T0 T : BitVec 64 → Nat} {ext : AllocMap} {l1 l2 : LkLevel} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempState H0 R0 H T)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.max l1 l2)) (hprot : LkProtected H0 H T0 p)
    (hQ : ∀ c, LiveLevelIn H c l1 → LkProtected H0 H T0 c → Q (c, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases hp with ⟨c0, c1, hc, hc0, _⟩
  have hLH := lkTwoZoneExt_to_liveHeapInv hm (lkTempState_objWf_csSz hs)
  have hedge := twoZoneCtor_child_edge (c := c0) hc (by simp)
  have hc0P : LkProtected H0 H T0 c0 := hprot.elim
    (fun h0 => Or.inl ((lkTempState_rev_H0 hs).2 p c0 h0 hedge))
    (fun hR => Or.inr (TwoZoneReach.step hR hedge))
  exact lkCtorGetSpec_xfree _ _ _ _ _
    (liveCtor_ctorGet hLH hc (i := 0) (v := c0) (by simp) (by decide) rfl (hQ c0 hc0 hc0P))

theorem lkTwoZoneExt_level_max_rhs {rt p : BitVec 64} {H0 H : LkHeapMap}
    {R0 T0 T : BitVec 64 → Nat} {ext : AllocMap} {l1 l2 : LkLevel} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempState H0 R0 H T)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.max l1 l2)) (hprot : LkProtected H0 H T0 p)
    (hQ : ∀ c, LiveLevelIn H c l2 → LkProtected H0 H T0 c → Q (c, ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  rcases hp with ⟨c0, c1, hc, _, hc1⟩
  have hLH := lkTwoZoneExt_to_liveHeapInv hm (lkTempState_objWf_csSz hs)
  have hedge := twoZoneCtor_child_edge (c := c1) hc (by simp)
  have hc1P : LkProtected H0 H T0 c1 := hprot.elim
    (fun h0 => Or.inl ((lkTempState_rev_H0 hs).2 p c1 h0 hedge))
    (fun hR => Or.inr (TwoZoneReach.step hR hedge))
  exact lkCtorGetSpec_xfree _ _ _ _ _
    (liveCtor_ctorGet hLH hc (i := 1) (v := c1) (by simp) (by decide) rfl (hQ c1 hc1 hc1P))

theorem lkTwoZoneExt_level_imax_lhs {rt p : BitVec 64} {H0 H : LkHeapMap}
    {R0 T0 T : BitVec 64 → Nat} {ext : AllocMap} {l1 l2 : LkLevel} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempState H0 R0 H T)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.imax l1 l2)) (hprot : LkProtected H0 H T0 p)
    (hQ : ∀ c, LiveLevelIn H c l1 → LkProtected H0 H T0 c → Q (c, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases hp with ⟨c0, c1, hc, hc0, _⟩
  have hLH := lkTwoZoneExt_to_liveHeapInv hm (lkTempState_objWf_csSz hs)
  have hedge := twoZoneCtor_child_edge (c := c0) hc (by simp)
  have hc0P : LkProtected H0 H T0 c0 := hprot.elim
    (fun h0 => Or.inl ((lkTempState_rev_H0 hs).2 p c0 h0 hedge))
    (fun hR => Or.inr (TwoZoneReach.step hR hedge))
  exact lkCtorGetSpec_xfree _ _ _ _ _
    (liveCtor_ctorGet hLH hc (i := 0) (v := c0) (by simp) (by decide) rfl (hQ c0 hc0 hc0P))

theorem lkTwoZoneExt_level_imax_rhs {rt p : BitVec 64} {H0 H : LkHeapMap}
    {R0 T0 T : BitVec 64 → Nat} {ext : AllocMap} {l1 l2 : LkLevel} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempState H0 R0 H T)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.imax l1 l2)) (hprot : LkProtected H0 H T0 p)
    (hQ : ∀ c, LiveLevelIn H c l2 → LkProtected H0 H T0 c → Q (c, ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  rcases hp with ⟨c0, c1, hc, _, hc1⟩
  have hLH := lkTwoZoneExt_to_liveHeapInv hm (lkTempState_objWf_csSz hs)
  have hedge := twoZoneCtor_child_edge (c := c1) hc (by simp)
  have hc1P : LkProtected H0 H T0 c1 := hprot.elim
    (fun h0 => Or.inl ((lkTempState_rev_H0 hs).2 p c1 h0 hedge))
    (fun hR => Or.inr (TwoZoneReach.step hR hedge))
  exact lkCtorGetSpec_xfree _ _ _ _ _
    (liveCtor_ctorGet hLH hc (i := 1) (v := c1) (by simp) (by decide) rfl (hQ c1 hc1 hc1P))

theorem lkTwoZoneExt_level_max_lhs_plain {rt p : BitVec 64} {H0 H : LkHeapMap}
    {R0 T : BitVec 64 → Nat} {ext : AllocMap} {l1 l2 : LkLevel} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempState H0 R0 H T)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.max l1 l2))
    (hQ : ∀ c, LiveLevelIn H c l1 → Q (c, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases hp with ⟨c0, _, hc, hc0, _⟩
  exact lkCtorGetSpec_xfree _ _ _ _ _ (liveCtor_ctorGet
    (lkTwoZoneExt_to_liveHeapInv hm (lkTempState_objWf_csSz hs)) hc (i := 0) (v := c0)
    (by simp) (by decide) rfl (hQ c0 hc0))

theorem lkTwoZoneExt_level_max_rhs_plain {rt p : BitVec 64} {H0 H : LkHeapMap}
    {R0 T : BitVec 64 → Nat} {ext : AllocMap} {l1 l2 : LkLevel} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempState H0 R0 H T)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.max l1 l2))
    (hQ : ∀ c, LiveLevelIn H c l2 → Q (c, ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  rcases hp with ⟨_, c1, hc, _, hc1⟩
  exact lkCtorGetSpec_xfree _ _ _ _ _ (liveCtor_ctorGet
    (lkTwoZoneExt_to_liveHeapInv hm (lkTempState_objWf_csSz hs)) hc (i := 1) (v := c1)
    (by simp) (by decide) rfl (hQ c1 hc1))

/-! ## 2. Logical State `LkNormTzSt` & Two-Zone Frame Well-Formedness -/

/-- Exact two-zone well-formedness of the logical `LkNormFrame` stack (ZERO `lkLevelSize < 2^60`!).
-/
@[expose] def LkNormFramesWfTz (H0 : LkHeapMap) (T0 : BitVec 64 → Nat) (H : LkHeapMap)
    (lu0 : LkLevel) : List LkNormFrame → Nat → Nat → Prop
  | [], _, _ => True
  | f :: rest, aOff, pOff =>
    (match f with
     | .maxFrame k ab pb orig args pend =>
       ab.toNat = aOff ∧ pb.toNat = pOff ∧
       k.toNat < 2 ^ 60 ∧ lkLevelSize orig ≤ lkLevelSize lu0 ∧
       (∀ e ∈ args, LiveLevelIn H e.2 e.1) ∧
       (∀ e ∈ pend, LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧
         lkLevelSize e.1 ≤ lkLevelSize orig)
     | .imaxLhs k orig rhs rp =>
       k.toNat < 2 ^ 60 ∧ lkLevelSize orig ≤ lkLevelSize lu0 ∧
       LiveLevelIn H rp rhs ∧ LkProtected H0 H T0 rp ∧ lkLevelSize rhs ≤ lkLevelSize orig
     | .imaxRhs k orig lhsNorm lp _ =>
       k.toNat < 2 ^ 60 ∧ lkLevelSize orig ≤ lkLevelSize lu0 ∧ LiveLevelIn H lp lhsNorm
     | .addOff k orig =>
       k.toNat < 2 ^ 60 ∧ lkLevelSize orig ≤ lkLevelSize lu0) ∧
    LkNormFramesWfTz H0 T0 H lu0 rest (aOff + f.argSlice.length) (pOff + f.pendSlice.length)

theorem lkNormFramesWfTz_append {H0 H : LkHeapMap} {T0 : BitVec 64 → Nat} {lu0 : LkLevel} :
    ∀ {fs1 fs2 : List LkNormFrame} {aOff pOff : Nat},
      LkNormFramesWfTz H0 T0 H lu0 (fs1 ++ fs2) aOff pOff ↔
        LkNormFramesWfTz H0 T0 H lu0 fs1 aOff pOff ∧
        LkNormFramesWfTz H0 T0 H lu0 fs2 (aOff + (lkNormAllArgs fs1).length)
          (pOff + (lkNormAllPend fs1).length)
  | [], _, _, _ => by simp [LkNormFramesWfTz, lkNormAllArgs, lkNormAllPend]
  | _ :: _, _, _, _ => by
    simp only [List.cons_append, LkNormFramesWfTz, lkNormAllArgs, lkNormAllPend,
      List.length_append, lkNormFramesWfTz_append, Nat.add_assoc, and_assoc]

theorem LkNormFramesWfTz.mono_step {H0 H1 H2 : LkHeapMap} {R0 T0 T1 : BitVec 64 → Nat}
    {lu0 : LkLevel} (hs1 : LkTempState H0 R0 H1 T1)
    (hle : LkHeapLeOn (LkProtected H0 H1 T1) H1 H2) (hT0 : ∀ q, T0 q ≤ T1 q) :
    ∀ {fs : List LkNormFrame} {aOff pOff : Nat},
      (∀ q, rcList ((lkNormAllArgs fs).map Prod.snd) q ≤ T1 q) →
      (∀ q, lkNormQuadsRc (lkNormQuadWords fs) q ≤ T1 q) →
      LkNormFramesWfTz H0 T0 H1 lu0 fs aOff pOff →
      LkNormFramesWfTz H0 T0 H2 lu0 fs aOff pOff
  | [], _, _, _, _, _ => trivial
  | f :: rest, aOff, pOff, hTa, hTf, ⟨hf, hrest⟩ => by
    have hstep0 := lkProtected_step hs1 hT0 hle
    have hTaRest : ∀ q, rcList ((lkNormAllArgs rest).map Prod.snd) q ≤ T1 q := fun q => by
      have h := hTa q
      simp only [lkNormAllArgs, List.map_append, rcList_append, rcAdd] at h; omega
    have hTfRest : ∀ q, lkNormQuadsRc (lkNormQuadWords rest) q ≤ T1 q := fun q => by
      have h := hTf q
      simp only [lkNormQuadWords, lkNormQuadsRc] at h
      split at h
      · simp only [rcAdd1] at h; split at h <;> omega
      · exact h
    refine ⟨?_, LkNormFramesWfTz.mono_step hs1 hle hT0 hTaRest hTfRest hrest⟩
    cases f with
    | maxFrame k ab pb orig args pend =>
      rcases hf with ⟨h1, h2, h3, h4, ha, hp⟩
      refine ⟨h1, h2, h3, h4, fun e he => ?_, fun e he => ?_⟩
      · have hpos : 0 < T1 e.2 := by
          have hmem : e.2 ∈ (lkNormAllArgs (LkNormFrame.maxFrame k ab pb orig args pend ::
              rest)).map Prod.snd := by
            simp only [lkNormAllArgs, LkNormFrame.argSlice, List.map_append, List.mem_append]
            exact Or.inl (List.mem_map_of_mem (f := Prod.snd) he)
          exact Nat.lt_of_lt_of_le (rcList_pos_of_mem hmem) (hTa e.2)
        exact liveLevelIn_mono_Tsub hs1 hle hpos (ha e he)
      · exact ⟨hstep0.2.2 e.2 e.1 (hp e he).2.1 (hp e he).1,
          hstep0.2.1 e.2 (hp e he).2.1, (hp e he).2.2⟩
    | imaxLhs _ _ _ rp =>
      rcases hf with ⟨h1, h2, hr, hrP, hs⟩
      exact ⟨h1, h2, hstep0.2.2 rp _ hrP hr, hstep0.2.1 rp hrP, hs⟩
    | imaxRhs k orig lhsNorm lp rp =>
      rcases hf with ⟨h1, h2, hl⟩
      have hpos : 0 < T1 lp :=
        Nat.lt_of_lt_of_le (lkNormQuadsRc_pos_of_frame (List.mem_cons_self)) (hTf lp)
      exact ⟨h1, h2, liveLevelIn_mono_Tsub hs1 hle hpos hl⟩
    | addOff _ _ => exact hf

/-- Exact two-zone loop state for `lk_level_normalize`. -/
structure LkNormTzSt where
  (fcap fPtr ftop acap aPtr atop pcap pPtr ptop cur res : BitVec 64) (hasRes oom : BitVec 32)
  (fRawCap aRawCap pRawCap : Nat) (fWords aWords pWords : List (BitVec 64))
  (fTail aTail pTail : List UInt8) (H : LkHeapMap) (curLvl resOrig : LkLevel)
  (frames : List LkNormFrame)

@[expose] def LkNormTzSt.args (st : LkNormTzSt) :
    Tup Val [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i32, i64, i32] :=
  (st.fcap, st.fPtr, st.ftop, st.acap, st.aPtr, st.atop, st.pcap, st.pPtr, st.ptop,
    st.cur, st.hasRes, st.res, st.oom, ())

@[expose] def LkNormTzSt.work (st : LkNormTzSt) : Nat :=
  lkNormStateWork st.oom st.hasRes st.curLvl st.frames

@[expose] def LkNormTzSt.rcT (T0 : BitVec 64 → Nat) (st : LkNormTzSt) : BitVec 64 → Nat :=
  lkNormStateRc T0 st.aWords st.fWords st.hasRes st.res st.oom

@[expose] def LkNormTzSt.Mem (rt : BitVec 64) (ext : AllocMap) (F : Mem 64 → Prop)
    (st : LkNormTzSt) : Mem 64 → Prop :=
  LkTwoZoneExtInv rt st.H LkPersistMap.empty
      (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
    bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
    bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
    bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F

@[expose] def LkNormTzSt.RawInv (H0 H1 : LkHeapMap) (R0 T0 : BitVec 64 → Nat) (ext : AllocMap)
    (st : LkNormTzSt) : Prop :=
  LkHeapLeOn (LkProtected H0 H1 T0) H1 st.H ∧
  LkTempState H0 R0 st.H (st.rcT T0) ∧
  Alloc3Fresh ext st.fPtr st.aPtr st.pPtr ∧
  st.fWords.length = 4 * st.ftop.toNat ∧ st.ftop.toNat ≤ st.fcap.toNat ∧
  0 < st.fcap.toNat ∧ st.fcap.toNat ≤ 0x01000000 ∧
  32 * st.fcap.toNat ≤ st.fRawCap ∧ st.fRawCap < 2 ^ 64 ∧
  8 * st.fWords.length + st.fTail.length = st.fRawCap ∧
  st.aWords.length = st.atop.toNat ∧ st.atop.toNat ≤ st.acap.toNat ∧
  0 < st.acap.toNat ∧ st.acap.toNat ≤ 0x01000000 ∧
  8 * st.acap.toNat ≤ st.aRawCap ∧ st.aRawCap < 2 ^ 64 ∧
  8 * st.aWords.length + st.aTail.length = st.aRawCap ∧
  st.pWords.length = st.ptop.toNat ∧ st.ptop.toNat ≤ st.pcap.toNat ∧
  0 < st.pcap.toNat ∧ st.pcap.toNat ≤ 0x01000000 ∧
  8 * st.pcap.toNat ≤ st.pRawCap ∧ st.pRawCap < 2 ^ 64 ∧
  8 * st.pWords.length + st.pTail.length = st.pRawCap

@[expose] def LkNormTzSt.SemInv (H0 : LkHeapMap) (T0 : BitVec 64 → Nat) (lu0 : LkLevel)
    (st : LkNormTzSt) : Prop :=
  st.fWords = lkNormQuadWords st.frames ∧
  st.aWords = (lkNormAllArgs st.frames).map Prod.snd ∧
  st.pWords = (lkNormAllPend st.frames).map Prod.snd ∧
  LkNormFramesWfTz H0 T0 st.H lu0 st.frames 0 0 ∧
  (st.hasRes = 0#32 ∨ st.hasRes = 1#32) ∧
  (st.hasRes = 0#32 → LiveLevelIn st.H st.cur st.curLvl ∧ LkProtected H0 st.H T0 st.cur ∧
    LkNormChainRev lu0 st.frames.reverse st.curLvl) ∧
  (st.hasRes = 1#32 → LiveLevelIn st.H st.res (lkLevelNormalizeLex st.resOrig) ∧
    LkNormChainRev lu0 st.frames.reverse st.resOrig)

@[expose] def LkNormTzSt.Inv (H0 H1 : LkHeapMap) (R0 T0 : BitVec 64 → Nat) (ext : AllocMap)
    (lu0 : LkLevel) (st : LkNormTzSt) : Prop :=
  st.RawInv H0 H1 R0 T0 ext ∧ (st.oom = 0#32 → st.SemInv H0 T0 lu0)

theorem lkNormTzSt_extFramed {H0 H1 : LkHeapMap} {R0 T0 : BitVec 64 → Nat} {ext : AllocMap}
    {F : Mem 64 → Prop} {st : LkNormTzSt}
    (hRaw : st.RawInv H0 H1 R0 T0 ext) (hExtFr : LkExtFramed ext F) :
    LkExtFramed (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap)
      (bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
        bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
        bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F) := by
  rcases hRaw with ⟨_, _, _, _, _, hfPos, _, hfGe, _, hfTot, _, _, haPos, _, haGe, _, haTot,
    _, _, hpPos, _, hpGe, _, hpTot⟩
  exact lkExtFramed_allocMap3 (by rw [List.length_append, bytes64_length]; omega)
    (by rw [List.length_append, bytes64_length]; omega)
    (by rw [List.length_append, bytes64_length]; omega) hExtFr

/-! ## 3. Sub-Loop WPs on `LkTwoZoneExtInv` + `LkTempState` -/

theorem lkNormExit_tz_wp {Γ : Env} {rt : BitVec 64} {H0 H1 : LkHeapMap}
    {R0 T0 : BitVec 64 → Nat} {ext : AllocMap} {lu0 : LkLevel}
    {st : LkNormTzSt} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hs1 : LkTempState H0 R0 H1 T0) (hExtFr : LkExtFramed ext F)
    (hRaw : st.RawInv H0 H1 R0 T0 ext) (hm : st.Mem rt ext F m)
    (hDone : st.oom = 0#32 →
      st.aWords = [] ∧ st.fWords = [] ∧ st.hasRes = 1#32 ∧ st.res ≠ 0#64 ∧
      LiveLevelIn st.H st.res (lkLevelNormalizeLex lu0))
    (hQ : ∀ r H' m',
      LkHeapLeOn (LkProtected H0 H1 T0) H1 H' →
      LkTempState H0 R0 H' (if r = 0#64 then T0 else rcAdd1 T0 r) →
      (r ≠ 0#64 → LiveLevelIn H' r (lkLevelNormalizeLex lu0)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    wp Γ Q X (eNormExit rt st.fPtr st.ftop st.aPtr st.atop st.pPtr st.res st.oom) m := by
  have hExtFr3 := lkNormTzSt_extFramed hRaw hExtFr
  rcases hRaw with ⟨hle1, hsSt, hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot,
    halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap, hpRawGe,
    hpRawLt, hpTot⟩
  rcases hfresh with ⟨hf0, ha0, hp0, hfN, haN, hpN, hfa, hfp, hap⟩
  have hfBsLen : (bytes64 st.fWords ++ st.fTail).length = st.fRawCap := by
    rw [List.length_append, bytes64_length]; omega
  have haBsLen : (bytes64 st.aWords ++ st.aTail).length = st.aRawCap := by
    rw [List.length_append, bytes64_length]; omega
  have hpBsLen : (bytes64 st.pWords ++ st.pTail).length = st.pRawCap := by
    rw [List.length_append, bytes64_length]; omega
  have hpNone : AllocMap.insert (AllocMap.insert ext st.fPtr st.fRawCap) st.aPtr st.aRawCap
      st.pPtr = none := by simp [AllocMap.insert, Ne.symm hfp, Ne.symm hap, hpN]
  have haNone : AllocMap.insert ext st.fPtr st.fRawCap st.aPtr = none := by
    simp [AllocMap.insert, Ne.symm hfa, haN]
  let M3 := fun (H' : LkHeapMap) =>
    LkTwoZoneExtInv rt H' LkPersistMap.empty
        (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
      bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
      bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
      bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F
  refine wp_join_state (ts := [i64, i64, i64]) (α := BitVec 64 × BitVec 64 × BitVec 64 × LkHeapMap)
    (fun x => (x.1, x.2.1, x.2.2.1, ()))
    (fun x m1 => LkHeapLeOn (LkProtected H0 H1 T0) H1 x.2.2.2 ∧
      LkTempState H0 R0 x.2.2.2 (if x.2.2.1 = 0#64 then T0 else rcAdd1 T0 x.2.2.1) ∧
      (x.2.2.1 ≠ 0#64 → LiveLevelIn x.2.2.2 x.2.2.1 (lkLevelNormalizeLex lu0)) ∧
      M3 x.2.2.2 m1) ?_ ?_
  · rintro _ ⟨_, _, rOut, HEnd⟩ m1 ⟨hleEnd, hsEnd, hrOut, hm1⟩
    dsimp only [M3] at hleEnd hsEnd hrOut hm1
    refine wpCall hFree <| lkTwoZoneExt_free_bytes (H := HEnd)
        (F := bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
          bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆ F) hp0 (by omega) hpNone hpBsLen
        (by unfold allocMap3 at hm1; dsimp only [vals, Arg.val]; fperm hm1) fun m2 hm2 =>
      wpCall hFree <| lkTwoZoneExt_free_bytes (H := HEnd)
        (F := bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆ F) ha0 (by omega) haNone haBsLen
        (by dsimp only [vals, Arg.val] at hm2 ⊢; fperm hm2) fun m3 hm3 =>
      wpCall hFree <| lkTwoZoneExt_free_bytes (H := HEnd) (F := F) hf0 (by omega) hfN hfBsLen
        (by dsimp only [vals, Arg.val] at hm3 ⊢; fperm hm3) fun m4 hm4 =>
      hQ rOut HEnd m4 hleEnd hsEnd hrOut hm4
  · intro Jret hJret
    by_cases hoom0 : st.oom = 0#32
    · obtain ⟨haNil, hfNil, hhr1, hres0, hresL⟩ := hDone hoom0
      have hrcEq : st.rcT T0 = rcAdd1 T0 st.res := by
        simp [LkNormTzSt.rcT, lkNormStateRc, haNil, hfNil, hoom0, hhr1, rcList_nil,
          lkNormQuadsRc_nil, rcList_cons, rcAdd_rcAdd1_right, rcAdd_zero_right]
      rw [hrcEq] at hsSt
      fsimp [wpNS]; exact jnz_ne_f hoom0 (hJret (st.ftop, st.atop, st.res, st.H) m
        ⟨hle1, by rw [ite_eq_right hres0]; exact hsSt, fun _ => hresL, hm⟩)
    · have hrcOom : st.rcT T0 = rcAdd (rcAdd T0 (lkNormQuadsRc st.fWords)) (rcList st.aWords) := by
        simp only [LkNormTzSt.rcT, lkNormStateRc, hoom0, false_and, ↓reduceIte, rcAdd_zero_right]
        rw [rcAdd_comm (rcList st.aWords), rcAdd_assoc]
      rw [hrcOom] at hsSt
      have hTleA : ∀ k q, T0 q ≤
          rcAdd (rcAdd T0 (lkNormQuadsRc st.fWords)) (rcList (st.aWords.take k)) q :=
        fun _ q => Nat.le_trans (rcAdd_le_left _ _ q) (rcAdd_le_left _ _ q)
      fsimp [wpNS]
      refine jnz_ne_t hoom0 <| wp_while_record (ts := [i64]) (α := BitVec 64 × LkHeapMap)
        (fun x => (x.1, ())) (fun x => x.1.toNat)
        (fun x => x.1.toNat ≤ st.atop.toNat ∧
          LkHeapLeOn (LkProtected H0 H1 T0) H1 x.2 ∧
          LkTempState H0 R0 x.2
            (rcAdd (rcAdd T0 (lkNormQuadsRc st.fWords)) (rcList (st.aWords.take x.1.toNat))))
        (fun x => M3 x.2) emp
        (fun _ hLa => hLa (st.atop, st.H) m
          ⟨Nat.le_refl _, hle1, by rw [← halen, List.take_length]; exact hsSt⟩
          (by rw [sep_emp]; exact hm))
        fun _ ⟨ai, Ha⟩ m1 ⟨haiLe, hle1a, hsa⟩ hm1 iha => ?_
      rw [sep_emp] at hm1; dsimp only [M3] at haiLe hle1a hsa hm1; dsimp only [Blocks.get] at ⊢
      by_cases haPos : 0 < ai.toNat
      · have ham1 := bv64_sub1 haPos
        have hstepRc : rcAdd (rcAdd T0 (lkNormQuadsRc st.fWords))
              (rcList (st.aWords.take ai.toNat)) =
            rcAdd1 (rcAdd (rcAdd T0 (lkNormQuadsRc st.fWords))
              (rcList (st.aWords.take (ai - (1 : BitVec 64)).toNat)))
              (st.aWords[(ai - (1 : BitVec 64)).toNat]'(by omega)) := by
          rw [show ai.toNat = (ai - (1 : BitVec 64)).toNat + 1 by omega,
            rcList_take_step (by omega), rcAdd_rcAdd1_right]
        rw [hstepRc] at hsa
        fsimp [wpNS]; refine jnz_t (bv64_ult_t (by change 0 < ai.toNat; exact haPos)) (lkU64LoadAt
          (idx := ai - (1 : BitVec 64)) (ws := st.aWords) (tail := st.aTail) (by omega) (by omega)
          (sep_3of5 hm1) <| wpCall hDec <| lkTempState_dec hsa hExtFr3 (sep_h5 hm1)
            fun _ Ha' m2 hsa' hlea' hm2 => ?_)
        have hle1' : LkHeapLeOn (LkProtected H0 H1 T0) H1 Ha' :=
          lkHeapLeOn_protected_trans_sub hs1 (hTleA _) hle1a hlea'
        exact iha (ai - (1 : BitVec 64), Ha') m2 (by dsimp only; omega)
          ⟨by dsimp only; omega, hle1', hsa'⟩ (by rw [sep_emp]; exact sep_uh5 hm2)
      · clear iha
        have hai0 : ai.toNat = 0 := by omega
        rw [hai0, List.take_zero, rcList_nil, rcAdd_zero_right] at hsa
        fsimp [wpNS]
        refine jnz_f (bv64_ult_f (by change ¬ 0 < ai.toNat; exact haPos)) <|
          wp_while_record (ts := [i64]) (α := BitVec 64 × LkHeapMap) (fun x => (x.1, ()))
          (fun x => x.1.toNat)
          (fun x => x.1.toNat ≤ st.ftop.toNat ∧
            LkHeapLeOn (LkProtected H0 H1 T0) H1 x.2 ∧
            LkTempState H0 R0 x.2 (rcAdd T0 (lkNormQuadsRc (st.fWords.take (4 * x.1.toNat)))))
          (fun x => M3 x.2) emp
          (fun _ hLf => hLf (st.ftop, Ha) m1
            ⟨Nat.le_refl _, hle1a, by rw [← hflen, List.take_length]; exact hsa⟩
            (by rw [sep_emp]; exact hm1))
          fun _ ⟨fi, Hf⟩ m2 ⟨hfiLe, hle1f, hsf⟩ hm2 ihf => ?_
        rw [sep_emp] at hm2; dsimp only [M3] at hfiLe hle1f hsf hm2; dsimp only [Blocks.get] at ⊢
        by_cases hfPos : 0 < fi.toNat
        · have hfm1 := bv64_sub1 hfPos
          have hsh := bv64_shl2 (k := fi - (1 : BitVec 64)) (by omega)
          have hsh3 := bv64_add3 (a := (fi - (1 : BitVec 64)) <<< (2 : Nat)) (by omega)
          have hqStep := lkNormQuadsRc_take_step (ws := st.fWords)
            (k := (fi - (1 : BitVec 64)).toNat) (by omega)
          rw [show fi.toNat = (fi - (1 : BitVec 64)).toNat + 1 by omega, hqStep] at hsf
          fsimp [wpNS]; refine jnz_t (bv64_ult_t (by change 0 < fi.toNat; exact hfPos)) <|
            wp_join_state0 (α := LkHeapMap)
              (fun Hf' m3 => LkHeapLeOn (LkProtected H0 H1 T0) H1 Hf' ∧
                LkTempState H0 R0 Hf'
                  (rcAdd T0 (lkNormQuadsRc (st.fWords.take (4 * (fi - (1 : BitVec 64)).toNat)))) ∧
                M3 Hf' m3)
            (fun _ Hf' m3 ⟨hle', hsf', hm3⟩ => ihf (fi - (1 : BitVec 64), Hf') m3
              (by dsimp only; omega) ⟨by dsimp only; omega, hle',
                hsf'⟩ (by rw [sep_emp]; exact hm3))
            fun _ hJn => ?_
          fsimp [wpNS]; refine lkU64LoadAt (idx := (fi - (1 : BitVec 64)) <<< (2 : Nat))
            (ws := st.fWords) (tail := st.fTail) (by omega) (by omega) (sep_2of5 hm2) ?_
          by_cases hk2 : st.fWords[((fi - (1 : BitVec 64)) <<< (2 : Nat)).toNat]'(by omega) = 2#64
          · have hk2' : st.fWords[4 * (fi - (1 : BitVec 64)).toNat]'(by omega) = 2#64 := by
              simpa only [hsh] using hk2
            rw [ite_eq_left hk2', rcAdd_rcAdd1_right] at hsf
            have hw3Eq : st.fWords[(((fi - (1 : BitVec 64)) <<< (2 : Nat)) +
                (3 : BitVec 64)).toNat]'(by omega) =
                st.fWords[4 * (fi - (1 : BitVec 64)).toNat + 3]'(by omega) := by
              congr 1; omega
            refine jnz_p hk2 (lkU64LoadAt (idx := ((fi - (1 : BitVec 64)) <<< (2 : Nat)) +
                (3 : BitVec 64)) (ws := st.fWords) (tail := st.fTail) (by omega) (by omega)
                (sep_2of5 hm2) <| wpCall hDec <| lkTempState_dec (hw3Eq ▸ hsf) hExtFr3 (sep_h5 hm2)
                  fun _ Hf' m3 hsf' hlef' hm3 => ?_)
            exact hJn Hf' m3
              ⟨lkHeapLeOn_protected_trans_sub hs1 (rcAdd_le_left _ _) hle1f hlef',
                hsf', sep_uh5 hm3⟩
          · have hk2' : st.fWords[4 * (fi - (1 : BitVec 64)).toNat]'(by omega) ≠ 2#64 := by
              simpa only [hsh] using hk2
            rw [ite_eq_right hk2'] at hsf
            exact jnz_np hk2 (hJn Hf m2 ⟨hle1f, hsf, hm2⟩)
        · clear ihf
          have hfi0 : fi.toNat = 0 := by omega
          rw [hfi0, Nat.mul_zero, List.take_zero, lkNormQuadsRc_nil, rcAdd_zero_right] at hsf
          fsimp [wpNS]; exact jnz_f (bv64_ult_f (by change ¬ 0 < fi.toNat; exact hfPos))
            (hJret (fi, ai, 0#64, Hf) m2 ⟨hle1f, by simp [hsf], fun h => absurd rfl h, hm2⟩)

theorem lkNormFinishMaxDec_tz_wp {Γ : Env} {rt pool fcap fPtr ftop acap aPtr atop pcap pPtr
    ptop cur abase k : BitVec 64} {hasRes : BitVec 32} {H0 H1 H : LkHeapMap}
    {R0 T0 Tbase : BitVec 64 → Nat} {ext : AllocMap}
    {fRawCap aRawCap pRawCap : Nat} {aBelow : List (BitVec 64)}
    {topArgs : List (LkLevel × BitVec 64)} {aTail : List UInt8}
    {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jloop : J13} {Jret : Cont [i64, i64, i64, i32]}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hFinish : Γ.Has "lk_level_finish_max" lkLevelFinishMaxTwoZoneSpec)
    (hs1 : LkTempState H0 R0 H1 T0) (hle1 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H)
    (hT0Le : ∀ q, T0 q ≤ Tbase q)
    (hsCur : LkTempState H0 R0 H (rcAdd Tbase (rcList (topArgs.map Prod.snd))))
    (hExtFr : LkExtFramed (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap)
      (region aPtr aRawCap ⋆ F))
    (habase : aBelow.length = abase.toNat) (hatop : aBelow.length + topArgs.length = atop.toNat)
    (haRawLt : aRawCap < 2 ^ 64)
    (haTot : 8 * (aBelow.length + topArgs.length) + aTail.length = aRawCap)
    (hkLt : k.toNat < 2 ^ 60)
    (hargsOk : ∀ e ∈ topArgs, LiveLevelIn H e.2 e.1)
    (hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆
      bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆ F) m0)
    (hOom : ∀ H' aTail' m',
      LkHeapLeOn (LkProtected H0 H Tbase) H H' →
      LkHeapLeOn (LkProtected H0 H1 T0) H1 H' →
      LkTempState H0 R0 H' Tbase →
      8 * aBelow.length + aTail'.length = aRawCap →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆
        bytes aPtr (bytes64 aBelow ++ aTail') ⋆ F) m' →
      Jloop (fcap, fPtr, ftop - (1 : BitVec 64), acap, aPtr, abase, pcap, pPtr, ptop, cur, hasRes,
        0#64, 1#32, ()) m')
    (hOk : ∀ out H' aTail' m',
      LkHeapLeOn (LkProtected H0 H Tbase) H H' →
      LkHeapLeOn (LkProtected H0 H1 T0) H1 H' →
      out ≠ 0#64 →
      LkTempState H0 R0 H' (rcAdd1 Tbase out) →
      LiveLevelIn H' out (lkFinishMaxLex (topArgs.map Prod.fst) k.toNat) →
      8 * aBelow.length + aTail'.length = aRawCap →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆
        bytes aPtr (bytes64 aBelow ++ aTail') ⋆ F) m' →
      Jret (ftop - (1 : BitVec 64), abase, out, 0#32, ()) m') :
    wp Γ Q X (eNormFinishMaxDec rt pool fcap fPtr ftop acap aPtr atop pcap pPtr ptop
      cur abase k hasRes 0#32 Jloop Jret) m0 := by
  have hcnt := bv64_sub_nat (a := atop) (b := abase) (by omega)
  have hfitA : 8 * (aBelow.length + (topArgs.map Prod.snd).length) + aTail.length ≤ 2 ^ 64 := by
    rw [List.length_map]; omega
  have hsp := lkU64SliceSplit (base := aPtr) (pref := aBelow) (mid := topArgs.map Prod.snd)
    (tail := aTail)
    (F := LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆ F) hfitA (by fperm hm0)
  have haddrA : aPtr + abase * (8 : BitVec 64) = aPtr + BitVec.ofNat 64 (8 * aBelow.length) := by
    rw [Core.ProofsCoreAlgLevel.bv64_mul8_eq abase (by omega), habase]
  let ext3 := allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap
  let Frest := bytes aPtr (bytes64 aBelow) ⋆
    bytes (aPtr + BitVec.ofNat 64 (8 * (aBelow.length + (topArgs.map Prod.snd).length))) aTail ⋆ F
  have hExtFrSlice : LkExtFramed ext3 (region (aPtr + abase * (8 : BitVec 64))
      (8 * (topArgs.map Prod.snd).length) ⋆ Frest) := by
    intro q c hqc mF hmF
    rw [haddrA] at hmF
    have hreg : (region aPtr aRawCap ⋆ F) mF := by
      have hm1 : (region aPtr (8 * aBelow.length) ⋆
          region (aPtr + BitVec.ofNat 64 (8 * aBelow.length))
            (8 * (topArgs.map Prod.snd).length) ⋆
          region (aPtr + BitVec.ofNat 64 (8 * (aBelow.length + (topArgs.map Prod.snd).length)))
            aTail.length ⋆ F) mF := by
        dsimp only [Frest] at hmF
        have hperm1 : (bytes aPtr (bytes64 aBelow) ⋆
            (region (aPtr + BitVec.ofNat 64 (8 * aBelow.length))
              (8 * (topArgs.map Prod.snd).length) ⋆
            bytes (aPtr + BitVec.ofNat 64 (8 * (aBelow.length + (topArgs.map Prod.snd).length)))
              aTail ⋆ F)) mF := by fperm hmF
        have hreg1 : (region aPtr (8 * aBelow.length) ⋆
            (region (aPtr + BitVec.ofNat 64 (8 * aBelow.length))
              (8 * (topArgs.map Prod.snd).length) ⋆
            bytes (aPtr + BitVec.ofNat 64 (8 * (aBelow.length + (topArgs.map Prod.snd).length)))
              aTail ⋆ F)) mF := sep_mono
          (fun _ hb => by rw [← bytes64_length aBelow]; exact bytes_to_region hb) hperm1
        have hperm2 : (bytes (aPtr + BitVec.ofNat 64
              (8 * (aBelow.length + (topArgs.map Prod.snd).length))) aTail ⋆
            (region aPtr (8 * aBelow.length) ⋆
            region (aPtr + BitVec.ofNat 64 (8 * aBelow.length))
              (8 * (topArgs.map Prod.snd).length) ⋆ F)) mF := by fperm hreg1
        have hreg2 := sep_mono (fun _ hb => bytes_to_region hb) hperm2
        fperm hreg2
      have hsp1 := region_split (a := aPtr) (n1 := 8 * aBelow.length)
        (n2 := 8 * (topArgs.map Prod.snd).length) (by rw [List.length_map]; omega)
      have hsp2 := region_split (a := aPtr)
        (n1 := 8 * aBelow.length + 8 * (topArgs.map Prod.snd).length)
        (n2 := aTail.length) (by rw [List.length_map]; omega)
      have hm2 : (region aPtr (8 * aBelow.length + 8 * (topArgs.map Prod.snd).length) ⋆
          region (aPtr + BitVec.ofNat 64 (8 * (aBelow.length + (topArgs.map Prod.snd).length)))
            aTail.length ⋆ F) mF := by
        rw [hsp1]; fperm hm1
      have hsum : 8 * aBelow.length + 8 * (topArgs.map Prod.snd).length =
          8 * (aBelow.length + (topArgs.map Prod.snd).length) := by omega
      have htotEq : 8 * aBelow.length + 8 * (topArgs.map Prod.snd).length + aTail.length =
          aRawCap := by rw [List.length_map]; omega
      rw [hsum] at hm2; rw [← htotEq, hsp2, hsum]; fperm hm2
    exact hExtFr q c hqc mF hreg
  fsimp [wpNS]
  refine wpCall hFinish ⟨H0, H, R0, rcAdd Tbase (rcList (topArgs.map Prod.snd)), ext3,
    topArgs.map Prod.fst, topArgs.map Prod.snd, Frest, hsCur, hExtFrSlice,
    by dsimp only [vals, Arg.val]; rw [List.length_map, hcnt]; omega,
    by dsimp only [vals, Arg.val]; rw [List.length_map, hcnt]; omega,
    by rw [List.length_map]; omega, hkLt,
    fun idx hkp hkl => by
      rw [List.getElem_map, List.getElem_map]
      refine ⟨hargsOk _ (List.getElem_mem _), lkProtected_of_T ?_⟩
      exact Nat.lt_of_lt_of_le
        (rcList_pos_of_mem (List.mem_map_of_mem (f := Prod.snd) (List.getElem_mem _)))
        (rcAdd_le_right _ _ _),
    by dsimp only [vals, Arg.val, ext3, Frest]; rw [haddrA]; fperm hsp,
    fun out H2 ptrs' m1 hleH2 hs2 hplen' hperm hm1 hout => ?_⟩
  dsimp only [vals, Arg.val, ext3, Frest] at hm1 hout; rw [haddrA] at hm1
  have hplen_eq : ptrs'.length = topArgs.length := by rw [List.length_map] at hplen'; exact hplen'
  have hmerge1 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext3 ⋆
      bytes aPtr (bytes64 (aBelow ++ ptrs') ++ aTail) ⋆ F) m1 := by
    have h := lkU64SliceMerge (base := aPtr) (pref := aBelow) (mid' := ptrs') (tail := aTail)
      (F := LkTwoZoneExtInv rt H2 LkPersistMap.empty ext3 ⋆ F) (m := m1)
      (by omega) (by rw [hplen_eq]; rw [List.length_map] at hm1; fperm hm1)
    fperm h
  have htot' : 8 * (aBelow ++ ptrs').length + aTail.length = aRawCap := by
    simp [List.length_append, hplen_eq]; omega
  let Tout : BitVec 64 → Nat := if out = 0#64 then Tbase else rcAdd1 Tbase out
  have hhs2Eq : (if out = 0#64 then rcAdd Tbase (rcList (topArgs.map Prod.snd))
      else rcAdd1 (rcAdd Tbase (rcList (topArgs.map Prod.snd))) out) =
      rcAdd Tout (rcList ptrs') := by
    rw [rcList_perm hperm]; dsimp only [Tout]; split
    · rfl
    · rw [rcAdd_rcAdd1_left]
  rw [hhs2Eq] at hs2
  have hExtFrM : LkExtFramed ext3 (bytes aPtr (bytes64 (aBelow ++ ptrs') ++ aTail) ⋆ F) :=
    lkExtFramed_perm (fun _ hm => sep_mono (fun _ hb => by
      rw [show aRawCap = (bytes64 (aBelow ++ ptrs') ++ aTail).length by
        rw [List.length_append, bytes64_length]; omega]
      exact bytes_to_region hb) hm) hExtFr
  have hTbaseLeTout : ∀ q, Tbase q ≤ Tout q := fun q => by
    dsimp only [Tout]; split
    · exact Nat.le_refl _
    · exact rc_le_add1 Tbase out q
  have hstep12 := lkProtected_step hsCur (rcAdd_le_left _ _) hleH2
  have hle12 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H2 :=
    lkHeapLeOn_protected_trans_sub hs1 (fun q => Nat.le_trans (hT0Le q) (rcAdd_le_left _ _ q))
      hle1 hleH2
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkHeapMap)
    (fun x => (x.1, ())) (fun x => atop.toNat - x.1.toNat)
    (fun x => abase.toNat ≤ x.1.toNat ∧ x.1.toNat ≤ atop.toNat ∧
      LkHeapLeOn (LkProtected H0 H2 Tout) H2 x.2 ∧
      LkTempState H0 R0 x.2 (rcAdd Tout (rcList (ptrs'.drop (x.1.toNat - abase.toNat)))))
    (fun x => LkTwoZoneExtInv rt x.2 LkPersistMap.empty ext3 ⋆
      bytes aPtr (bytes64 (aBelow ++ ptrs') ++ aTail) ⋆ F) emp
    (fun _ hLd => hLd (abase, H2) m1
      ⟨Nat.le_refl _, by dsimp only; omega, LkHeapLeOn.refl _ H2,
        by simp only [Nat.sub_self, List.drop_zero]; exact hs2⟩
      (by rw [sep_emp]; exact hmerge1))
    fun _ ⟨di, Hd⟩ m2 ⟨hdiGe, hdiLe, hle2d, hsd⟩ hm2 ihd => ?_
  rw [sep_emp] at hm2; dsimp only at hdiGe hdiLe hle2d hsd hm2; dsimp only [Blocks.get] at ⊢
  by_cases hlt : di.toNat < atop.toNat
  · have hd1 := bv64_add1 (a := di) (by omega)
    have hidxLt : di.toNat - abase.toNat < ptrs'.length := by omega
    have hgetEq : (aBelow ++ ptrs')[di.toNat]'(by simp [List.length_append, hplen_eq]; omega) =
        ptrs'[di.toNat - abase.toNat]'hidxLt := by
      rw [List.getElem_append_right (by omega)]; congr 1; omega
    have hdropStep : ptrs'.drop (di.toNat - abase.toNat) =
        (ptrs'[di.toNat - abase.toNat]'hidxLt) :: ptrs'.drop (di.toNat - abase.toNat + 1) :=
      List.drop_eq_getElem_cons hidxLt
    rw [hdropStep, rcList_cons, rcAdd_rcAdd1_right, ← hgetEq] at hsd
    fsimp [wpNS]; refine jnz_t (bv64_ult_t hlt) <|
      lkU64LoadAt (idx := di) (ws := aBelow ++ ptrs') (tail := aTail)
        (by simp [List.length_append, hplen_eq]; omega) (by omega) (sep_2of3 hm2) <|
      wpCall hDec <| lkTempState_dec hsd hExtFrM (sep_h3 hm2) fun _ Hd' m3 hsd' hled' hm3 => ?_
    have hle2' : LkHeapLeOn (LkProtected H0 H2 Tout) H2 Hd' := by
      have hsub := (lkProtected_step hs2 (rcAdd_le_left _ _) (LkHeapLeOn.refl _ H2)).2.1
      have hhs2Out : LkTempState H0 R0 H2 (rcAdd Tout (rcList ptrs')) := hs2
      have hle2d' : LkHeapLeOn (LkProtected H0 H2 Tout) H2 Hd := hle2d
      have hsub2d : ∀ p, LkProtected H0 H2 Tout p → LkProtected H0 Hd Tout p := fun p hp =>
        hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
          (liveFootprint_reach hhs2Out.2.2.1 fun q hq => hhs2Out.2.2.2.1 q
            (Nat.lt_of_lt_of_le hq (rcAdd_le_left _ _ q)))
          (LkHeapLeOn.anti (fun _ h => Or.inr h) hle2d')
          (fun _ hr => TwoZoneReach.root hr) p hR)
      exact LkHeapLeOn.trans hle2d'
        (LkHeapLeOn.anti (fun p hp => lkProtected_mono_T (rcAdd_le_left _ _) (hsub2d p hp)) hled')
    exact ihd (di + (1 : BitVec 64), Hd') m3 (by dsimp only; omega)
      ⟨by dsimp only; omega, by dsimp only; omega, hle2',
        by dsimp only; rw [show (di + (1 : BitVec 64)).toNat - abase.toNat =
          di.toNat - abase.toNat + 1 by omega]; exact hsd'⟩
      (by rw [sep_emp]; exact sep_uh3 hm3)
  · clear ihd; let aTail' := bytes64 ptrs' ++ aTail
    have haTail'Len : 8 * aBelow.length + aTail'.length = aRawCap := by
      simp [aTail', List.length_append, bytes64_length, hplen_eq]; omega
    have hm2' : (LkTwoZoneExtInv rt Hd LkPersistMap.empty ext3 ⋆
        bytes aPtr (bytes64 aBelow ++ aTail') ⋆ F) m2 := by
      simpa only [aTail', bytes64_append, List.append_assoc] using hm2
    have hdropNil : ptrs'.drop (di.toNat - abase.toNat) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdropNil, rcList_nil, rcAdd_zero_right] at hsd
    have hleHd : LkHeapLeOn (LkProtected H0 H Tbase) H Hd :=
      LkHeapLeOn.trans hstep12.1
        (LkHeapLeOn.anti (fun p hp => lkProtected_mono_T hTbaseLeTout (hstep12.2.1 p hp)) hle2d)
    have hle1d : LkHeapLeOn (LkProtected H0 H1 T0) H1 Hd :=
      lkHeapLeOn_protected_trans_sub hs1 (fun q => Nat.le_trans (hT0Le q) (hTbaseLeTout q))
        hle12 hle2d
    fsimp [wpNS]; refine jnz_f (bv64_ult_f hlt) ?_
    by_cases hout0 : out = 0#64
    · subst hout0; dsimp only [Tout] at hsd; rw [ite_eq_left rfl] at hsd
      exact jnz_p rfl (hOom Hd aTail' m2 hleHd hle1d hsd haTail'Len hm2')
    · dsimp only [Tout] at hsd hle2d; rw [ite_eq_right hout0] at hsd hle2d
      have houtReal : LiveLevelIn Hd out (lkFinishMaxLex (topArgs.map Prod.fst) k.toNat) := by
        have hpos : 0 < rcAdd1 Tbase out out := rcAdd1_self_pos Tbase out
        exact liveLevelIn_mono_on hle2d
          (fun a b ha he => ha.elim (fun h0 => Or.inl ((lkTempState_rev_H0 hs2).2 a b h0 he))
            (fun hR => Or.inr (TwoZoneReach.step hR he)))
          (lkProtected_of_T hpos) (hout hout0)
      exact jnz_np hout0 (hOk out Hd aTail' m2 hleHd hle1d hout0 hsd houtReal haTail'Len hm2')

theorem lkNormPendPushMax_tz_wp {Γ : Env} {rt fPtr aPtr pPtr' pm1 item : BitVec 64}
    {H0 H : LkHeapMap} {R0 T0 T : BitVec 64 → Nat} {ext : AllocMap}
    {fCap aCap pRawCap' : Nat} {l1 l2 orig : LkLevel}
    {pBelow : List (BitVec 64)} {pInit pend0 : List (LkLevel × BitVec 64)} {pTail' : List UInt8}
    {F : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : BitVec 64 → Expr Val Cont [i64]}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hs : LkTempState H0 R0 H T)
    (hitem : LiveLevelIn H item (.max l1 l2) ∧ LkProtected H0 H T0 item ∧
      lkLevelSize (.max l1 l2) ≤ lkLevelSize orig)
    (hpm1Len : (pBelow ++ pInit.map Prod.snd).length = pm1.toNat) (hpm1Cap : pm1.toNat + 2 < 2 ^ 64)
    (h16 : 16 ≤ pTail'.length) (hrawLt' : pRawCap' < 2 ^ 64)
    (htot' : 8 * (pBelow ++ pInit.map Prod.snd).length + pTail'.length = pRawCap')
    (hreal : ∀ e ∈ pInit ++ [(.max l1 l2, item)],
      LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧ lkLevelSize e.1 ≤ lkLevelSize orig)
    (hred : lkReduceMax (lkNormPendFlat (pInit ++ [(.max l1 l2, item)])) =
      lkReduceMax (lkNormPendFlat pend0))
    (hm2 : (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
      bytes pPtr' (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail') ⋆ F) m2)
    (hK : ∀ s1 s0 m4, ((pm1 + (1 : BitVec 64)) + (1 : BitVec 64)).toNat = pm1.toNat + 2 →
      8 * (pBelow.length + (pInit ++ [(l2, s1), (l1, s0)]).length) + (pTail'.drop 16).length =
        pRawCap' →
      (∀ e ∈ pInit ++ [(l2, s1), (l1, s0)],
        LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧ lkLevelSize e.1 ≤ lkLevelSize orig) →
      lkReduceMax (lkNormPendFlat (pInit ++ [(l2, s1), (l1, s0)])) =
        lkReduceMax (lkNormPendFlat pend0) →
      lkNormPendWork (pInit ++ [(l2, s1), (l1, s0)]) <
        lkNormPendWork (pInit ++ [(.max l1 l2, item)]) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 (pBelow ++ (pInit ++ [(l2, s1), (l1, s0)]).map Prod.snd) ++
          pTail'.drop 16) ⋆ F) m4 →
      wp Γ Q X (k ((pm1 + (1 : BitVec 64)) + (1 : BitVec 64))) m4) :
    wp Γ Q X (eNormPendPushMax pPtr' pm1 item k) m2 := by
  fsimp [wpNS]
  refine wpCall hGet <| lkTwoZoneExt_level_max_rhs hs (sep_h3 hm2) hitem.1 hitem.2.1
    fun s1 hs1 hs1P => lkU64Push1 (ws := pBelow ++ pInit.map Prod.snd) (top := pm1) (w := s1)
      hpm1Len (by omega) (by omega) (sep_2of3 hm2) fun m3 hm3 => ?_
  have hpt1 := bv64_add1 (a := pm1) (by omega)
  have hpt2 := bv64_add1 (a := pm1 + (1 : BitVec 64)) (by omega)
  fsimp [wpNS]
  refine wpCall hGet <| lkTwoZoneExt_level_max_lhs hs
    (by fperm hm3 : (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
      (bytes pPtr' (bytes64 ((pBelow ++ pInit.map Prod.snd) ++ [s1]) ++ pTail'.drop 8) ⋆ F)) m3)
    hitem.1 hitem.2.1 fun s0 hs0 hs0P =>
    lkU64Push1 (ws := (pBelow ++ pInit.map Prod.snd) ++ [s1])
      (top := pm1 + (1 : BitVec 64)) (w := s0)
      (by rw [List.length_append, List.length_singleton, hpm1Len, hpt1])
      (by simp [List.length_drop]; omega)
      (by rw [List.length_append, List.length_singleton, List.length_drop]; omega) hm3
      fun m4 hm4 => ?_
  have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
      bytes pPtr' (bytes64 (pBelow ++ (pInit ++ [(l2, s1), (l1, s0)]).map Prod.snd) ++
        pTail'.drop 16) ⋆ F) m4 := by
    rw [List.drop_drop] at hm4; simp only [List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append] at hm4 ⊢; fperm hm4
  have hszOrig : lkLevelSize (.max l1 l2) ≤ lkLevelSize orig := hitem.2.2
  simp only [lkLevelSize] at hszOrig
  refine hK s1 s0 m4 (by omega) (by simp [List.length_drop] at htot' ⊢; omega) (fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · exact hreal e (List.mem_append_left _ h1)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact ⟨hs1, hs1P, by dsimp; omega⟩
        · exact ⟨hs0, hs0P, by dsimp; omega⟩)
    (by rw [← hred, show pInit ++ [(l2, s1), (l1, s0)] = (pInit ++ [(l2, s1)]) ++ [(l1, s0)]
          by simp, lkNormPendFlat_snoc, lkNormPendFlat_snoc, lkNormPendFlat_snoc,
          ← List.append_assoc]
        exact lkReduceMax_append_congr (lkReduceMax_flatten_norm_max l1 l2).symm rfl)
    (by simp only [lkNormPendWork_append, lkNormPendWork, lkNormWork]; omega) hm4'

abbrev eNormPendDrainDescTz (rt pbase pcap0 pPtr0 ptop0 cur0 : BitVec 64) (oom0 : BitVec 32)
    (Jout : Cont [i64, i64, i64, i64, i32]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64]]) (fun Jp => Blocks.cons (fun p =>
    nCmp64 CmpOp.ugt (Arg.var p.2.2.1) (Arg.var pbase) fun cgt =>
    Expr.jnz (Arg.var cgt)
      (nBin64 (OpCode.sub i64) (Arg.var p.2.2.1) (Arg.imm 1) fun pm1 =>
        nLdIdx8 (Arg.var p.2.1) (Arg.var pm1) fun item =>
        let jOom := Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var pm1, Arg.var cur0,
          Arg.imm 1, ())
        let jItem := Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var pm1, Arg.var item,
          Arg.var oom0, ())
        nBin64 (OpCode.and i64) (Arg.var item) (Arg.imm 1) fun b1 =>
        nCmp64 CmpOp.eq (Arg.var b1) (Arg.imm 0) fun cns =>
        Expr.jnz (Arg.var cns)
          (Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var item, ()) fun tg =>
            nCmp32 CmpOp.eq (Arg.var tg.1) (Arg.imm 2) fun cmx =>
            Expr.jnz (Arg.var cmx)
              (Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun pg =>
                eNormPendPushMax pg.2.1 pm1 item fun pt2 =>
                  Expr.jump Jp.1 (Arg.var pg.1, Arg.var pg.2.1, Arg.var pt2, ())) Blocks.nil)
                fun Jg => eGrowU64Plus2 rt p.1 p.2.1 pm1 jOom jOom
                  (fun nc np => Expr.jump Jg.1 (Arg.var nc, Arg.var np, Arg.var oom0, ()))) jItem)
          jItem)
      (Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var cur0,
        Arg.var oom0, ())))
    Blocks.nil) fun Jp => Expr.jump Jp.1 (Arg.var pcap0, Arg.var pPtr0, Arg.var ptop0, ())

theorem lkNormPendDrainDesc_tz_wp {Γ : Env} {rt pbase pcap0 pPtr0 ptop0 cur0 fPtr aPtr : BitVec 64}
    {H0 H : LkHeapMap} {R0 T0 T : BitVec 64 → Nat} {ext : AllocMap}
    {fCap aCap pRawCap0 : Nat} {orig : LkLevel} {pBelow : List (BitVec 64)}
    {pend0 : List (LkLevel × BitVec 64)} {pTail0 : List UInt8}
    {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jout : Cont [i64, i64, i64, i64, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hs : LkTempState H0 R0 H T)
    (hfresh0 : Alloc3Fresh ext fPtr aPtr pPtr0) (hpbase : pBelow.length = pbase.toNat)
    (hptop0 : pBelow.length + pend0.length = ptop0.toNat) (hne0 : pend0 ≠ [])
    (htopLe0 : ptop0.toNat ≤ pcap0.toNat) (hcapPos0 : 0 < pcap0.toNat)
    (hcapLe0 : pcap0.toNat ≤ 0x01000000) (hrawGe0 : 8 * pcap0.toNat ≤ pRawCap0)
    (hrawLt0 : pRawCap0 < 2 ^ 64)
    (htot0 : 8 * (pBelow.length + pend0.length) + pTail0.length = pRawCap0)
    (hreal0 : ∀ e ∈ pend0, LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧
      lkLevelSize e.1 ≤ lkLevelSize orig)
    (hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fCap aPtr aCap pPtr0 pRawCap0) ⋆
      bytes pPtr0 (bytes64 (pBelow ++ pend0.map Prod.snd) ++ pTail0) ⋆ F) m0)
    (hOom : ∀ pcap' pPtr' ptop' pRawCap' pWords' pTail' m', Alloc3Fresh ext fPtr aPtr pPtr' →
      pWords'.length = ptop'.toNat → ptop'.toNat ≤ pcap'.toNat → 0 < pcap'.toNat →
      pcap'.toNat ≤ 0x01000000 → 8 * pcap'.toNat ≤ pRawCap' → pRawCap' < 2 ^ 64 →
      8 * pWords'.length + pTail'.length = pRawCap' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 pWords' ++ pTail') ⋆ F) m' →
      Jout (pcap', pPtr', ptop', cur0, 1#32, ()) m')
    (hOk : ∀ pcap' pPtr' ptop' item itemLvl pRawCap' pend' pTail' m',
      Alloc3Fresh ext fPtr aPtr pPtr' → pBelow.length + pend'.length = ptop'.toNat →
      ptop'.toNat ≤ pcap'.toNat → 0 < pcap'.toNat → pcap'.toNat ≤ 0x01000000 →
      8 * pcap'.toNat ≤ pRawCap' → pRawCap' < 2 ^ 64 →
      8 * (pBelow.length + pend'.length) + pTail'.length = pRawCap' →
      LiveLevelIn H item itemLvl → LkProtected H0 H T0 item →
      lkLevelSize itemLvl ≤ lkLevelSize orig →
      (∀ e ∈ pend', LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧
        lkLevelSize e.1 ≤ lkLevelSize orig) →
      lkReduceMax (lkFlattenMax (lkLevelNormalizeLex itemLvl) ++ lkNormPendFlat pend') =
        lkReduceMax (lkNormPendFlat pend0) →
      (1 + lkNormWork itemLvl) + lkNormPendWork pend' + 1 ≤ lkNormPendWork pend0 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 (pBelow ++ pend'.map Prod.snd) ++ pTail') ⋆ F) m' →
      Jout (pcap', pPtr', ptop', item, 0#32, ()) m') :
    wp Γ Q X (eNormPendDrainDescTz rt pbase pcap0 pPtr0 ptop0 cur0 0#32 Jout) m0 := by
  have hcs := lkTempState_objWf_csSz hs
  refine wp_while_record (ts := [i64, i64, i64])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Nat × List (LkLevel × BitVec 64) × List UInt8)
    (fun st => (st.1, st.2.1, st.2.2.1, ())) (fun st => lkNormPendWork st.2.2.2.2.1)
    (fun st => let (pcap, pPtr, ptop, pRawCap, pend, pTail) := st
      Alloc3Fresh ext fPtr aPtr pPtr ∧ pend ≠ [] ∧ pBelow.length + pend.length = ptop.toNat ∧
      ptop.toNat ≤ pcap.toNat ∧ 0 < pcap.toNat ∧ pcap.toNat ≤ 0x01000000 ∧
      8 * pcap.toNat ≤ pRawCap ∧ pRawCap < 2 ^ 64 ∧
      8 * (pBelow.length + pend.length) + pTail.length = pRawCap ∧
      (∀ e ∈ pend, LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧
        lkLevelSize e.1 ≤ lkLevelSize orig) ∧
      lkReduceMax (lkNormPendFlat pend) = lkReduceMax (lkNormPendFlat pend0) ∧
      lkNormPendWork pend ≤ lkNormPendWork pend0)
    (fun st => LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMap3 ext fPtr fCap aPtr aCap st.2.1 st.2.2.2.1) ⋆
      bytes st.2.1 (bytes64 (pBelow ++ st.2.2.2.2.1.map Prod.snd) ++ st.2.2.2.2.2) ⋆ F) emp
    (fun _ hL => hL (pcap0, pPtr0, ptop0, pRawCap0, pend0, pTail0) m0
      ⟨hfresh0, hne0, hptop0, htopLe0, hcapPos0, hcapLe0, hrawGe0, hrawLt0, htot0, hreal0, rfl,
        Nat.le_refl _⟩ (by rw [sep_emp]; exact hm0))
    fun _ ⟨pcap, pPtr, ptop, pRawCap, pend, pTail⟩ m1
      ⟨hfresh, hne, hptop, htopLe, hcapPos, hcapLe, hrawGe, hrawLt, htot, hreal, hred, hwk⟩
      hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get] at ⊢
  dsimp only at hfresh hne hptop htopLe hcapPos hcapLe hrawGe hrawLt htot hreal hred hwk hm1
  obtain ⟨pInit, ⟨lvl, item⟩, rfl⟩ := list_exists_snoc hne
  have hgt : pbase.toNat < ptop.toNat := by simp at hptop; omega
  have hpm1 := bv64_sub1 (a := ptop) (by omega)
  have hpopLen : (pBelow ++ pInit.map Prod.snd).length + 1 = ptop.toNat := by simp at hptop ⊢; omega
  have hpopEq : pBelow ++ (pInit ++ [(lvl, item)]).map Prod.snd =
      (pBelow ++ pInit.map Prod.snd) ++ [item] := by simp [List.append_assoc]
  have hm1' : (bytes pPtr (bytes64 ((pBelow ++ pInit.map Prod.snd) ++ [item]) ++ pTail) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆ F)) m1 := by
    rw [← hpopEq]; fperm hm1
  fsimp [wpNS]; refine jnz_t (bv64_ult_t hgt) <| lkU64PopLoad hpopLen
    (by simp [List.length_append, List.length_map] at htot ⊢; omega) hm1' fun hm1p => ?_
  let pTail1 := Int.toBytes 8 item.toInt ++ pTail
  have htail1Len : 8 * (pBelow.length + pInit.length) + pTail1.length = pRawCap := by
    simp only [pTail1, List.length_append, Int.toBytes_length]
    simp only [List.length_append, List.length_singleton] at htot; omega
  have hm1p' : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
      bytes pPtr (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail1) ⋆ F) m1 := by fperm hm1p
  have hitem := hreal (lvl, item) (by simp)
  have hdone : ∀ (hl : lkLevelSize lvl ≤ lkLevelSize orig),
      Jout (pcap, pPtr, ptop - (1 : BitVec 64), item, 0#32, ()) m1 := fun hl =>
    hOk pcap pPtr (ptop - (1 : BitVec 64)) item lvl pRawCap pInit pTail1 m1 hfresh
      (by simp at hptop; omega) (by omega) hcapPos hcapLe hrawGe hrawLt htail1Len hitem.1 hitem.2.1
      hl (fun e he => hreal e (List.mem_append_left _ he))
      (by rw [← lkNormPendFlat_snoc]; exact hred)
      (by rw [lkNormPendWork_append] at hwk; simp [lkNormPendWork] at hwk; omega) hm1p'
  cases hlv : lvl with
  | zero =>
    clear ih; exact jnz_np ((isTaggedScalar_iff_and1_ne item).mp
      ((liveLevelIn_zero_iff_tz (hlv ▸ hitem.1)).2.mpr rfl)) (hdone (hlv ▸ hitem.2.2))
  | succ _ | imax _ _ | param _ | mvar _ =>
    have hns : isTaggedScalar item = false := Bool.eq_false_iff.mpr fun h => by
      have := (liveLevelIn_zero_iff_tz (hlv ▸ hitem.1)).2.mp h; cases this
    clear ih; refine jnz_p ((isTaggedScalar_false_iff_and1_eq item).mp hns) <|
      wpCall hTag <| lkTwoZoneExt_level_tag hcs (sep_h3 hm1p') (hlv ▸ hitem.1) ?_
    fsimp [wpNS]; dsimp only [lkLevelTag]; exact jnz_np (by decide) (hdone (hlv ▸ hitem.2.2))
  | max l1 l2 =>
    subst hlv; have hns : isTaggedScalar item = false := Bool.eq_false_iff.mpr fun h => by
      have := (liveLevelIn_zero_iff_tz hitem.1).2.mp h; cases this
    have hOom1 : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty
          (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
        bytes pPtr (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail1) ⋆ F) m' →
        Jout (pcap, pPtr, ptop - (1 : BitVec 64), cur0, 1#32, ()) m' := fun m' hm' =>
      hOom pcap pPtr (ptop - (1 : BitVec 64)) pRawCap (pBelow ++ pInit.map Prod.snd) pTail1 m'
        hfresh (by simp at hptop ⊢; omega) (by omega) hcapPos hcapLe hrawGe hrawLt
        (by simp [List.length_append, List.length_map]; exact htail1Len) hm'
    refine jnz_p ((isTaggedScalar_false_iff_and1_eq item).mp hns) <|
      wpCall hTag <| lkTwoZoneExt_level_tag hcs (sep_h3 hm1p') hitem.1 ?_
    fsimp [wpNS]; refine jnz_p rfl <| wp_fwd_join fun Jg hJg =>
      lkTwoZoneExt_growU64Plus2_wp hRealloc hfresh (by simp at hptop ⊢; omega) hcapPos hcapLe
        (by omega) hrawGe hrawLt (by simp [List.length_append, List.length_map]; exact htail1Len)
        hm1p' (hOom1 m1 hm1p') hOom1
        fun pcap' pPtr' pRawCap' pTail' m2 hfresh' hle2 hcapPos' hcapLe' hrawGe' hrawLt' htot'
          h16 hm2 => hJg _ m2 <| lkNormPendPushMax_tz_wp hGet hs hitem
            (by simp at hptop ⊢; omega) (by omega) h16 hrawLt' htot' hreal hred hm2
            fun s1 s0 m4 hpt2 htot4 hreal4 hred4 hmeas hm4' =>
            ih (pcap', pPtr', ((ptop - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64),
              pRawCap', pInit ++ [(l2, s1), (l1, s0)], pTail'.drop 16) m4
              (by dsimp only; exact hmeas)
              ⟨hfresh', by simp, by simp at hptop ⊢; omega, by omega, hcapPos', hcapLe', hrawGe',
                hrawLt', htot4, hreal4, hred4, by omega⟩ (by rw [sep_emp]; exact hm4')

abbrev eNormPendDrainAscTz (rt pbase pcap0 pPtr0 ptop0 cur0 : BitVec 64)
    (hasRes0 oom0 : BitVec 32) (Jout : Cont [i64, i64, i64, i64, i32, i32, i32]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i32, i32]]) (fun Jp => Blocks.cons (fun p =>
    let jExit := Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1,
      Arg.var p.2.2.2.2.1, Arg.var oom0, Arg.var p.2.2.2.2.2.1, ())
    nCmp64 CmpOp.ugt (Arg.var p.2.2.1) (Arg.var pbase) fun cgt =>
    Expr.jnz (Arg.var cgt) (nCmp32 CmpOp.eq (Arg.var p.2.2.2.2.2.1) (Arg.imm 0) fun cfn =>
      Expr.jnz (Arg.var cfn) (nCmp32 CmpOp.eq (Arg.var oom0) (Arg.imm 0) fun coom =>
        Expr.jnz (Arg.var coom)
          (nBin64 (OpCode.sub i64) (Arg.var p.2.2.1) (Arg.imm 1) fun pm1 =>
            nLdIdx8 (Arg.var p.2.1) (Arg.var pm1) fun item =>
            let jOom := Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var pm1,
              Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.imm 1, Arg.var p.2.2.2.2.2.1, ())
            Expr.group (sig := [[i64, i64, i64, i64, i32, i32, i32]]) (fun _ => Blocks.cons
              (fun q => Expr.jump Jp.1 (Arg.var q.1, Arg.var q.2.1, Arg.var q.2.2.1,
                Arg.var q.2.2.2.1, Arg.var q.2.2.2.2.1, Arg.var q.2.2.2.2.2.2.1, ())) Blocks.nil)
              fun Jnext =>
            let jFound := Expr.jump Jnext.1 (Arg.var p.1, Arg.var p.2.1, Arg.var pm1,
              Arg.var item, Arg.imm 0, Arg.var oom0, Arg.imm 1, ())
            nBin64 (OpCode.and i64) (Arg.var item) (Arg.imm 1) fun b1 =>
            nCmp64 CmpOp.eq (Arg.var b1) (Arg.imm 0) fun cns =>
            Expr.jnz (Arg.var cns)
              (Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var item, ()) fun tg =>
                nCmp32 CmpOp.eq (Arg.var tg.1) (Arg.imm 2) fun cmx =>
                Expr.jnz (Arg.var cmx)
                  (Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun pg =>
                    eNormPendPushMax pg.2.1 pm1 item fun pt2 =>
                      Expr.jump Jnext.1 (Arg.var pg.1, Arg.var pg.2.1, Arg.var pt2,
                        Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var pg.2.2.1,
                        Arg.var p.2.2.2.2.2.1, ())) Blocks.nil) fun Jg =>
                    eGrowU64Plus2 rt p.1 p.2.1 pm1 jOom jOom
                      (fun nc np => Expr.jump Jg.1 (Arg.var nc, Arg.var np, Arg.var oom0, ())))
                  jFound) jFound) jExit) jExit) jExit)
    Blocks.nil) fun Jp => Expr.jump Jp.1 (Arg.var pcap0, Arg.var pPtr0, Arg.var ptop0,
      Arg.var cur0, Arg.var hasRes0, Arg.imm 0, ())

theorem lkNormPendDrainAsc_tz_wp {Γ : Env} {rt pbase pcap0 pPtr0 ptop0 cur0 fPtr aPtr : BitVec 64}
    {hasRes0 : BitVec 32} {H0 H : LkHeapMap} {R0 T0 T : BitVec 64 → Nat} {ext : AllocMap}
    {fCap aCap pRawCap0 : Nat} {orig : LkLevel} {pBelow : List (BitVec 64)}
    {pend0 : List (LkLevel × BitVec 64)} {pTail0 : List UInt8}
    {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jout : Cont [i64, i64, i64, i64, i32, i32, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hs : LkTempState H0 R0 H T)
    (hfresh0 : Alloc3Fresh ext fPtr aPtr pPtr0) (hpbase : pBelow.length = pbase.toNat)
    (hptop0 : pBelow.length + pend0.length = ptop0.toNat) (htopLe0 : ptop0.toNat ≤ pcap0.toNat)
    (hcapPos0 : 0 < pcap0.toNat) (hcapLe0 : pcap0.toNat ≤ 0x01000000)
    (hrawGe0 : 8 * pcap0.toNat ≤ pRawCap0) (hrawLt0 : pRawCap0 < 2 ^ 64)
    (htot0 : 8 * (pBelow.length + pend0.length) + pTail0.length = pRawCap0)
    (hreal0 : ∀ e ∈ pend0, LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧
      lkLevelSize e.1 ≤ lkLevelSize orig)
    (hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fCap aPtr aCap pPtr0 pRawCap0) ⋆
      bytes pPtr0 (bytes64 (pBelow ++ pend0.map Prod.snd) ++ pTail0) ⋆ F) m0)
    (hOom : ∀ pcap' pPtr' ptop' pRawCap' pWords' pTail' m', Alloc3Fresh ext fPtr aPtr pPtr' →
      pWords'.length = ptop'.toNat → ptop'.toNat ≤ pcap'.toNat → 0 < pcap'.toNat →
      pcap'.toNat ≤ 0x01000000 → 8 * pcap'.toNat ≤ pRawCap' → pRawCap' < 2 ^ 64 →
      8 * pWords'.length + pTail'.length = pRawCap' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 pWords' ++ pTail') ⋆ F) m' →
      Jout (pcap', pPtr', ptop', cur0, hasRes0, 1#32, 0#32, ()) m')
    (hEmpty : pend0 = [] → ∀ m',
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr fCap aPtr aCap pPtr0 pRawCap0) ⋆
        bytes pPtr0 (bytes64 (pBelow ++ pend0.map Prod.snd) ++ pTail0) ⋆ F) m' →
      Jout (pcap0, pPtr0, ptop0, cur0, hasRes0, 0#32, 0#32, ()) m')
    (hFound : ∀ pcap' pPtr' ptop' item itemLvl pRawCap' pend' pTail' m',
      Alloc3Fresh ext fPtr aPtr pPtr' → pBelow.length + pend'.length = ptop'.toNat →
      ptop'.toNat ≤ pcap'.toNat → 0 < pcap'.toNat → pcap'.toNat ≤ 0x01000000 →
      8 * pcap'.toNat ≤ pRawCap' → pRawCap' < 2 ^ 64 →
      8 * (pBelow.length + pend'.length) + pTail'.length = pRawCap' →
      LiveLevelIn H item itemLvl → LkProtected H0 H T0 item →
      lkLevelSize itemLvl ≤ lkLevelSize orig →
      (∀ e ∈ pend', LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧
        lkLevelSize e.1 ≤ lkLevelSize orig) →
      lkReduceMax (lkFlattenMax (lkLevelNormalizeLex itemLvl) ++ lkNormPendFlat pend') =
        lkReduceMax (lkNormPendFlat pend0) →
      (1 + lkNormWork itemLvl) + lkNormPendWork pend' + 1 ≤ lkNormPendWork pend0 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 (pBelow ++ pend'.map Prod.snd) ++ pTail') ⋆ F) m' →
      Jout (pcap', pPtr', ptop', item, 0#32, 0#32, 1#32, ()) m') :
    wp Γ Q X (eNormPendDrainAscTz rt pbase pcap0 pPtr0 ptop0 cur0 hasRes0 0#32 Jout) m0 := by
  have hcs := lkTempState_objWf_csSz hs
  refine wp_while_record (ts := [i64, i64, i64, i64, i32, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
      Nat × List (LkLevel × BitVec 64) × List UInt8 × LkLevel)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, ()))
    (fun st => (if st.2.2.2.2.2.1 = 0#32 then 1 else 0) + lkNormPendWork st.2.2.2.2.2.2.2.1)
    (fun st => let (pcap, pPtr, ptop, cur, hr, fn, pRawCap, pend, pTail, itLvl) := st
      Alloc3Fresh ext fPtr aPtr pPtr ∧ pBelow.length + pend.length = ptop.toNat ∧
      ptop.toNat ≤ pcap.toNat ∧ 0 < pcap.toNat ∧ pcap.toNat ≤ 0x01000000 ∧
      8 * pcap.toNat ≤ pRawCap ∧ pRawCap < 2 ^ 64 ∧
      8 * (pBelow.length + pend.length) + pTail.length = pRawCap ∧
      (∀ e ∈ pend, LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧
        lkLevelSize e.1 ≤ lkLevelSize orig) ∧
      (fn = 0#32 → cur = cur0 ∧ hr = hasRes0 ∧
        (pend = [] → pend0 = [] ∧ pcap = pcap0 ∧ pPtr = pPtr0 ∧ ptop = ptop0 ∧
          pRawCap = pRawCap0 ∧ pTail = pTail0) ∧
        lkReduceMax (lkNormPendFlat pend) = lkReduceMax (lkNormPendFlat pend0) ∧
        lkNormPendWork pend ≤ lkNormPendWork pend0) ∧
      (fn ≠ 0#32 → fn = 1#32 ∧ hr = 0#32 ∧ LiveLevelIn H cur itLvl ∧ LkProtected H0 H T0 cur ∧
        lkLevelSize itLvl ≤ lkLevelSize orig ∧
        lkReduceMax (lkFlattenMax (lkLevelNormalizeLex itLvl) ++ lkNormPendFlat pend) =
          lkReduceMax (lkNormPendFlat pend0) ∧
        (1 + lkNormWork itLvl) + lkNormPendWork pend + 1 ≤ lkNormPendWork pend0))
    (fun st => LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMap3 ext fPtr fCap aPtr aCap st.2.1 st.2.2.2.2.2.2.1) ⋆
      bytes st.2.1 (bytes64 (pBelow ++ st.2.2.2.2.2.2.2.1.map Prod.snd) ++
        st.2.2.2.2.2.2.2.2.1) ⋆ F) emp
    (fun _ hL => hL (pcap0, pPtr0, ptop0, cur0, hasRes0, 0#32, pRawCap0, pend0, pTail0, .zero) m0
      ⟨hfresh0, hptop0, htopLe0, hcapPos0, hcapLe0, hrawGe0, hrawLt0, htot0, hreal0,
        fun _ => ⟨rfl, rfl, fun h => ⟨h, rfl, rfl, rfl, rfl, rfl⟩, rfl, Nat.le_refl _⟩,
        fun h => absurd rfl h⟩ (by rw [sep_emp]; exact hm0))
    fun _ ⟨pcap, pPtr, ptop, cur, hr, fn, pRawCap, pend, pTail, itLvl⟩ m1
      ⟨hfresh, hptop, htopLe, hcapPos, hcapLe, hrawGe, hrawLt, htot, hreal, hfn0, hfn1⟩
      hm1 ih => ?_
  rw [sep_emp] at hm1
  dsimp only at hfresh hptop htopLe hcapPos hcapLe hrawGe hrawLt htot hreal hfn0 hfn1 hm1
  dsimp only [Blocks.get] at ⊢
  by_cases hfnZ : fn = 0#32
  · subst hfnZ; rcases hfn0 rfl with ⟨rfl, rfl, hnil0, hred, hwk⟩
    cases pend with
    | nil =>
      rcases hnil0 rfl with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; clear ih; fsimp [wpNS]
      exact jnz_f (bv64_ult_f (by simp at hptop; omega)) (hEmpty rfl m1 hm1)
    | cons pe pes =>
      obtain ⟨pInit, ⟨lvl, item⟩, hpEq⟩ := list_exists_snoc (xs := pe :: pes) (by simp)
      rw [hpEq] at hptop htot hreal hred hwk hm1
      have hgt : pbase.toNat < ptop.toNat := by simp at hptop; omega
      have hpm1 := bv64_sub1 (a := ptop) (by omega)
      have hpopLen : (pBelow ++ pInit.map Prod.snd).length + 1 = ptop.toNat := by
        simp at hptop ⊢; omega
      have hpopEq : pBelow ++ (pInit ++ [(lvl, item)]).map Prod.snd =
          (pBelow ++ pInit.map Prod.snd) ++ [item] := by simp [List.append_assoc]
      have hm1' : (bytes pPtr (bytes64 ((pBelow ++ pInit.map Prod.snd) ++ [item]) ++ pTail) ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty
            (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆ F)) m1 := by
        rw [← hpopEq]; fperm hm1
      fsimp [wpNS]; refine jnz_t (bv64_ult_t hgt) (jnz_p rfl (jnz_p rfl <| lkU64PopLoad hpopLen
        (by simp [List.length_append, List.length_map] at htot ⊢; omega) hm1' fun hm1p => ?_))
      let pTail1 := Int.toBytes 8 item.toInt ++ pTail
      have htail1Len : 8 * (pBelow.length + pInit.length) + pTail1.length = pRawCap := by
        simp only [pTail1, List.length_append, Int.toBytes_length]
        simp only [List.length_append, List.length_singleton] at htot; omega
      have hm1p' : (LkTwoZoneExtInv rt H LkPersistMap.empty
            (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
          bytes pPtr (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail1) ⋆ F) m1 := by fperm hm1p
      have hitem := hreal (lvl, item) (by simp); refine wp_fwd_join fun Jnext hJnext => ?_
      have hfoundStep : ∀ (hl : lkLevelSize lvl ≤ lkLevelSize orig),
          Jnext (pcap, pPtr, ptop - (1 : BitVec 64), item, 0#32, 0#32, 1#32, ()) m1 := fun hl =>
        hJnext _ m1 <| ih (pcap, pPtr, ptop - (1 : BitVec 64), item, 0#32, 1#32, pRawCap,
          pInit, pTail1, lvl) m1
          (by dsimp only; rw [hpEq]
              simp only [ite_true, show (1#32 : BitVec 32) ≠ 0#32 by decide, ite_false,
                lkNormPendWork_append, lkNormPendWork]; omega)
          ⟨hfresh, by simp at hptop; omega, by omega, hcapPos, hcapLe, hrawGe, hrawLt, htail1Len,
            fun e he => hreal e (List.mem_append_left _ he), fun h => absurd h (by decide),
            fun _ => ⟨rfl, rfl, hitem.1, hitem.2.1, hl, by rw [← lkNormPendFlat_snoc]; exact hred,
              by rw [lkNormPendWork_append] at hwk; simp [lkNormPendWork] at hwk; omega⟩⟩
          (by rw [sep_emp]; exact hm1p')
      cases hlv : lvl with
      | zero => fsimp [wpNS]; exact jnz_np ((isTaggedScalar_iff_and1_ne item).mp
          ((liveLevelIn_zero_iff_tz (hlv ▸ hitem.1)).2.mpr rfl)) (hfoundStep (hlv ▸ hitem.2.2))
      | succ _ | imax _ _ | param _ | mvar _ =>
        have hns : isTaggedScalar item = false := Bool.eq_false_iff.mpr fun h => by
          have := (liveLevelIn_zero_iff_tz (hlv ▸ hitem.1)).2.mp h; cases this
        fsimp [wpNS]; refine jnz_p ((isTaggedScalar_false_iff_and1_eq item).mp hns) <|
          wpCall hTag <| lkTwoZoneExt_level_tag hcs (sep_h3 hm1p') (hlv ▸ hitem.1) ?_
        fsimp [wpNS]; dsimp only [lkLevelTag]
        exact jnz_np (by decide) (hfoundStep (hlv ▸ hitem.2.2))
      | max l1 l2 =>
        subst hlv; have hns : isTaggedScalar item = false := Bool.eq_false_iff.mpr fun h => by
          have := (liveLevelIn_zero_iff_tz hitem.1).2.mp h; cases this
        have hOom1 : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty
              (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
            bytes pPtr (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail1) ⋆ F) m' →
            Jout (pcap, pPtr, ptop - (1 : BitVec 64), cur, hr, 1#32, 0#32, ()) m' := fun m' hm' =>
          hOom pcap pPtr (ptop - (1 : BitVec 64)) pRawCap (pBelow ++ pInit.map Prod.snd) pTail1 m'
            hfresh (by simp at hptop ⊢; omega) (by omega) hcapPos hcapLe hrawGe hrawLt
            (by simp [List.length_append, List.length_map]; exact htail1Len) hm'
        fsimp [wpNS]; refine jnz_p ((isTaggedScalar_false_iff_and1_eq item).mp hns) <|
          wpCall hTag <| lkTwoZoneExt_level_tag hcs (sep_h3 hm1p') hitem.1 ?_
        fsimp [wpNS]; refine jnz_p rfl <| wp_fwd_join fun Jg hJg =>
          lkTwoZoneExt_growU64Plus2_wp hRealloc hfresh (by simp at hptop ⊢; omega) hcapPos hcapLe
            (by omega) hrawGe hrawLt
            (by simp [List.length_append, List.length_map]; exact htail1Len)
            hm1p' (hOom1 m1 hm1p') hOom1
            fun pcap' pPtr' pRawCap' pTail' m2 hfresh' hle2 hcapPos' hcapLe' hrawGe' hrawLt' htot'
              h16 hm2 => hJg _ m2 <| lkNormPendPushMax_tz_wp hGet hs hitem
                (by simp at hptop ⊢; omega) (by omega) h16 hrawLt' htot' hreal hred hm2
                fun s1 s0 m4 hpt2 htot4 hreal4 hred4 hmeas hm4' => hJnext _ m4 <| ih (pcap', pPtr',
                  ((ptop - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64), cur, hr, 0#32,
                  pRawCap', pInit ++ [(l2, s1), (l1, s0)], pTail'.drop 16, .zero) m4
                  (by dsimp only; rw [hpEq]; omega)
                  ⟨hfresh', by simp at hptop ⊢; omega, by omega, hcapPos', hcapLe', hrawGe',
                    hrawLt', htot4, hreal4, fun _ => ⟨rfl, rfl, fun h => by simp at h, hred4,
                    by omega⟩, fun h => absurd rfl h⟩ (by rw [sep_emp]; exact hm4')
  · rcases hfn1 hfnZ with ⟨rfl, rfl, hitReal, hitProt, hitSz, hred, hwk⟩; clear ih; fsimp [wpNS]
    by_cases hgt : pbase.toNat < ptop.toNat
    · exact jnz_t (bv64_ult_t hgt) (jnz_np (by decide) (hFound pcap pPtr ptop cur itLvl pRawCap
        pend pTail m1 hfresh hptop htopLe hcapPos hcapLe hrawGe hrawLt htot hitReal hitProt hitSz
        hreal hred hwk hm1))
    · exact jnz_f (bv64_ult_f hgt) (hFound pcap pPtr ptop cur itLvl pRawCap pend pTail m1 hfresh
        hptop htopLe hcapPos hcapLe hrawGe hrawLt htot hitReal hitProt hitSz hreal hred hwk hm1)

abbrev eNormFstkLoopTz (rt acap0 aPtr0 atop0 fsPtr0 : BitVec 64) (oom0 : BitVec 32)
    (Jafter : Cont [i64, i64, i64, i32, i64, i64, i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64]]) (fun Jf => Blocks.cons (fun p =>
    let jExit := Expr.jump Jafter (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var oom0,
      Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var p.2.2.2.2.2.1, ())
    nCmp64 CmpOp.ugt (Arg.var p.2.2.2.2.2.1) (Arg.imm 0) fun cgt =>
    Expr.jnz (Arg.var cgt) (nCmp32 CmpOp.eq (Arg.var oom0) (Arg.imm 0) fun coom =>
      Expr.jnz (Arg.var coom)
        (nBin64 (OpCode.sub i64) (Arg.var p.2.2.2.2.2.1) (Arg.imm 1) fun fm1 =>
          let jOom := Expr.jump Jafter (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.imm 1,
            Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var fm1, ())
          nLdIdx8 (Arg.var p.2.2.2.2.1) (Arg.var fm1) fun it =>
          Expr.group (sig := [[i64, i64, i64, i32, i64, i64, i64]]) (fun _ =>
            Blocks.cons (fun q => Expr.jump Jf.1 (Arg.var q.1, Arg.var q.2.1, Arg.var q.2.2.1,
              Arg.var q.2.2.2.2.1, Arg.var q.2.2.2.2.2.1, Arg.var q.2.2.2.2.2.2.1, ()))
              Blocks.nil) fun Jnext =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun pa =>
              nStIdx8 (Arg.var pa.2.1) (Arg.var p.2.2.1) (Arg.var it)
                (nBin64 (OpCode.add i64) (Arg.var p.2.2.1) (Arg.imm 1) fun at1 =>
                  Expr.jump Jnext.1 (Arg.var pa.1, Arg.var pa.2.1, Arg.var at1, Arg.var pa.2.2.1,
                    Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var fm1, ()))) Blocks.nil)
              fun Ja =>
            let decOomA := Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
              (Arg.var rt, Arg.var it, ()) fun _ => jOom
            nCmp64 CmpOp.eq (Arg.var p.2.2.1) (Arg.var p.1) fun ceq =>
            Expr.jnz (Arg.var ceq)
              (nBin64 (OpCode.shl i64) (Arg.var p.1) (Arg.imm 1) fun nac =>
                Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => decOomA) Blocks.nil)
                  fun Jao => eGrowBody rt p.1 p.2.1 nac (OpCode.shl i64) 3 (Expr.jump Jao.1 ())
                    decOomA
                    (fun nc np => Expr.jump Ja.1 (Arg.var nc, Arg.var np, Arg.var oom0, ())))
              (Expr.jump Ja.1 (Arg.var p.1, Arg.var p.2.1, Arg.var oom0, ()))) Blocks.nil)
            fun JpushArg =>
          nBin64 (OpCode.and i64) (Arg.var it) (Arg.imm 1) fun b1 =>
          nCmp64 CmpOp.eq (Arg.var b1) (Arg.imm 0) fun cns =>
          Expr.jnz (Arg.var cns)
            (Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var it, ()) fun tg =>
              nCmp32 CmpOp.eq (Arg.var tg.1) (Arg.imm 2) fun cmx =>
              Expr.jnz (Arg.var cmx)
                (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                  (Arg.var it, Arg.imm 0, ()) fun c0 =>
                  Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                    (Arg.var it, Arg.imm 1, ()) fun c1 =>
                  Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var c0.1, ()) fun _ =>
                  Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var c1.1, ()) fun _ =>
                  Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                    (Arg.var rt, Arg.var it, ()) fun _ =>
                  let decOomF := Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                    (Arg.var rt, Arg.var c0.1, ()) fun _ =>
                    Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                      (Arg.var rt, Arg.var c1.1, ()) fun _ => jOom
                  Expr.group (sig := [[i32, i64, i64]]) (fun _ => Blocks.cons (fun pf =>
                    nStIdx8 (Arg.var pf.2.2.1) (Arg.var fm1) (Arg.var c1.1)
                      (nBin64 (OpCode.add i64) (Arg.var fm1) (Arg.imm 1) fun f1 =>
                        nStIdx8 (Arg.var pf.2.2.1) (Arg.var f1) (Arg.var c0.1)
                          (nBin64 (OpCode.add i64) (Arg.var f1) (Arg.imm 1) fun f2 =>
                            Expr.jump Jnext.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1,
                              Arg.var pf.1, Arg.var pf.2.1, Arg.var pf.2.2.1,
                              Arg.var f2, ())))) Blocks.nil) fun Jfs =>
                  nBin64 (OpCode.add i64) (Arg.var fm1) (Arg.imm 2) fun need =>
                  nCmp64 CmpOp.ugt (Arg.var need) (Arg.var p.2.2.2.1) fun cgtf =>
                  Expr.jnz (Arg.var cgtf)
                    (nBin64 (OpCode.shl i64) (Arg.var p.2.2.2.1) (Arg.imm 1) fun sh =>
                      nBin64 (OpCode.add i64) (Arg.var sh) (Arg.imm 2) fun nfc =>
                      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => decOomF) Blocks.nil)
                        fun Jfo => eGrowBody rt p.2.2.2.1 p.2.2.2.2.1 nfc (OpCode.shl i64) 3
                          (Expr.jump Jfo.1 ()) decOomF
                          (fun nc np => Expr.jump Jfs.1
                            (Arg.var oom0, Arg.var nc, Arg.var np, ())))
                    (Expr.jump Jfs.1 (Arg.var oom0, Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, ())))
                (Expr.jump JpushArg.1 ()))
            (Expr.jump JpushArg.1 ())) jExit) jExit)
    Blocks.nil) fun Jf => Expr.jump Jf.1 (Arg.var acap0, Arg.var aPtr0, Arg.var atop0, Arg.imm 8,
      Arg.var fsPtr0, Arg.imm 1, ())

private theorem lkNormFstk_growArg_tz {Γ : Env} {rt acap aPtr atop fcap fsPtr fm1 it fPtr pPtr :
    BitVec 64} {H0 H1 H Hc : LkHeapMap} {R0 T0 Tbase : BitVec 64 → Nat} {ext : AllocMap}
    {fCap pCap aRawCap fsRawCap : Nat} {aBelow : List (BitVec 64)}
    {topArgs fsInit : List (LkLevel × BitVec 64)} {aTail fsTail1 : List UInt8}
    {F : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jafter : Cont [i64, i64, i64, i32, i64, i64, i64]} {Ja : Cont [i64, i64, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hs1 : LkTempState H0 R0 H1 T0) (hleHc : LkHeapLeOn (LkProtected H0 H Tbase) H Hc)
    (hle1c : LkHeapLeOn (LkProtected H0 H1 T0) H1 Hc)
    (hT0Le : ∀ q, T0 q ≤ Tbase q)
    (hSubH : ∀ p, LkProtected H0 H Tbase p → LkProtected H0 Hc Tbase p)
    (hscSplit : LkTempState H0 R0 Hc (rcAdd1
      (rcAdd Tbase (rcAdd (rcList (topArgs.map Prod.snd)) (rcList (fsInit.map Prod.snd)))) it))
    (hExtFr4 : LkExtFramed
      (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap)
      (bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
        bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F))
    (hfresh : Alloc3Fresh ext fPtr aPtr pPtr) (_hfsNe : fsPtr ≠ 0#64)
    (hfsNone : allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap fsPtr = none)
    (hatop : aBelow.length + topArgs.length = atop.toNat) (haLe : atop.toNat ≤ acap.toNat)
    (haPos : 0 < acap.toNat) (haCap : acap.toNat ≤ 0x01000000)
    (haRawGe : 8 * acap.toNat ≤ aRawCap) (haRawLt : aRawCap < 2 ^ 64)
    (haTot : 8 * (aBelow.length + topArgs.length) + aTail.length = aRawCap)
    (hargs : ∀ e ∈ topArgs, LiveLevelIn Hc e.2 e.1)
    (hm1p' : (LkTwoZoneExtInv rt Hc LkPersistMap.empty
        (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
      bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
      bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m1)
    (hPushA : ∀ acap' aPtr' aRawCap' aTail' m2, Alloc3Fresh ext fPtr aPtr' pPtr →
      allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap fsPtr = none →
      atop.toNat + 1 ≤ acap'.toNat → 0 < acap'.toNat → acap'.toNat ≤ 0x01000000 →
      8 * acap'.toNat ≤ aRawCap' → aRawCap' < 2 ^ 64 →
      8 * (aBelow.length + topArgs.length) + aTail'.length = aRawCap' → 8 ≤ aTail'.length →
      (LkTwoZoneExtInv rt Hc LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap) fsPtr fsRawCap) ⋆
        bytes aPtr' (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail') ⋆
        bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m2 →
      Ja (acap', aPtr', 0#32, ()) m2)
    (hOomAfter : ∀ H2 m3, LkHeapLeOn (LkProtected H0 H Tbase) H H2 →
      LkHeapLeOn (LkProtected H0 H1 T0) H1 H2 →
      LkTempState H0 R0 H2
        (rcAdd Tbase (rcAdd (rcList (topArgs.map Prod.snd)) (rcList (fsInit.map Prod.snd)))) →
      (∀ e ∈ topArgs, LiveLevelIn H2 e.2 e.1) →
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
        bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
        bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m3 →
      Jafter (acap, aPtr, atop, 1#32, fcap, fsPtr, fm1, ()) m3) :
    let jOom := Expr.jump Jafter (Arg.var acap, Arg.var aPtr, Arg.var atop, Arg.imm 1,
      Arg.var fcap, Arg.var fsPtr, Arg.var fm1, ())
    let decOomA := Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
      (Arg.var rt, Arg.var it, ()) fun _ => jOom
    wp Γ Q X (nCmp64 CmpOp.eq (Arg.var atop) (Arg.var acap) fun ceq =>
      Expr.jnz (Arg.var ceq)
        (nBin64 (OpCode.shl i64) (Arg.var acap) (Arg.imm 1) fun nac =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => decOomA) Blocks.nil)
            fun Jao => eGrowBody rt acap aPtr nac (OpCode.shl i64) 3 (Expr.jump Jao.1 ())
              decOomA (fun nc np => Expr.jump Ja (Arg.var nc, Arg.var np, Arg.var 0#32, ())))
        (Expr.jump Ja (Arg.var acap, Arg.var aPtr, Arg.var 0#32, ()))) m1 := by
  have hTbaseIn : ∀ (ts fs : List (BitVec 64)) q,
      Tbase q ≤ rcAdd Tbase (rcAdd (rcList ts) (rcList fs)) q := fun _ _ q => rcAdd_le_left _ _ q
  by_cases heqA : atop = acap
  · have hnac := bv64_shl1 haCap
    have hOomA : ∀ m2, (LkTwoZoneExtInv rt Hc LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
          bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
          bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m2 →
        wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var it,
          ()) fun _ => Expr.jump Jafter (Arg.var acap, Arg.var aPtr, Arg.var atop, Arg.imm 1,
          Arg.var fcap, Arg.var fsPtr, Arg.var fm1, ())) m2 :=
      fun m2 hm2 => wpCall hDec <| lkTempState_dec hscSplit hExtFr4 (sep_h4 hm2)
        fun _ H2 m3 hs2 hlec2 hm3 =>
        hOomAfter H2 m3
          (LkHeapLeOn.trans hleHc (LkHeapLeOn.anti
            (fun p hp => lkProtected_mono_T (hTbaseIn _ _) (hSubH p hp)) hlec2))
          (lkHeapLeOn_protected_trans_sub hs1
            (fun q => Nat.le_trans (hT0Le q) (hTbaseIn _ _ q)) hle1c hlec2)
          hs2
          (fun e he => liveLevelIn_mono_on hlec2
            (fun a b ha he' => ha.elim (fun h0 => Or.inl
              ((lkTempState_rev_H0 hscSplit).2 a b h0 he'))
              (fun hR => Or.inr (TwoZoneReach.step hR he')))
            (lkProtected_of_T (Nat.lt_of_lt_of_le
              (rcList_pos_of_mem (List.mem_map_of_mem (f := Prod.snd) he))
              (Nat.le_trans (rcAdd_le_left _ _ _) (rcAdd_le_right _ _ _)))) (hargs e he))
          (sep_uh4 hm3)
    fsimp [wpNS]; refine jnz_p heqA <| wp_fwd_join fun Jao hJao => ?_; fsimp [wpNS]
    refine jnz_f (bv64_ule_f (a := acap <<< (1 : Nat)) (b := acap) (by omega)) ?_
    by_cases hbig : 0x01000000 < 2 * acap.toNat
    · exact jnz_t (bv64_ult_t (by change 0x01000000 < _; omega)) (hJao () m1 (hOomA m1 hm1p'))
    · refine jnz_f (bv64_ult_f (by change ¬ 0x01000000 < _; omega)) <|
        lkTwoZoneExt_grow_realloc_wp (stride := 8) (ws := aBelow ++ topArgs.map Prod.snd)
          (nc := acap <<< (1 : Nat)) (sz := BitVec.ofNat 64 (8 * (acap <<< (1 : Nat)).toNat))
          (rawCap := aRawCap) (onOk := fun nc np => Expr.jump Ja (Arg.var nc, Arg.var np,
            Arg.var 0#32, ())) hRealloc hfresh.2.1 (by omega)
          (allocMap4_lookup_a hfresh hfsNone) (by simp; omega) (by simp [haTot])
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          (by fperm hm1p' : (LkTwoZoneExtInv rt Hc LkPersistMap.empty
              (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap)
                fsPtr fsRawCap) ⋆
            bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
            (bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F)) m1)
          (fun m2 hm2 => hOomA m2 (by fperm hm2))
          fun np newCap tail' m2 hnp0 hnone' hle' hlt' htot' hm2 => by
            obtain ⟨hfr', hfsN', heq4⟩ := allocMap4_realloc_a (newCap := newCap) hfresh hfsNone
              hnp0 hnone'
            rw [heq4] at hm2; rw [wp_jump]; dsimp only [vals, Arg.val]
            exact hPushA _ np newCap tail' m2 hfr' hfsN' (by omega) (by omega) (by omega) hle'
              hlt' (by simp at htot'; exact htot') (by simp at htot'; omega) (by fperm hm2)
  · have hltA : atop.toNat < acap.toNat :=
      Nat.lt_of_le_of_ne haLe (fun h => heqA (BitVec.eq_of_toNat_eq h))
    fsimp [wpNS]; exact jnz_np heqA (hPushA acap aPtr aRawCap aTail m1 hfresh hfsNone (by omega)
      haPos haCap haRawGe haRawLt haTot (by omega) hm1p')

theorem lkNormFstkLoop_tz_wp {Γ : Env} {rt acap0 aPtr0 atop0 fsPtr0 resPtr fPtr pPtr : BitVec 64}
    {H0 H1 H : LkHeapMap} {R0 T0 Tbase : BitVec 64 → Nat} {ext : AllocMap}
    {fCap pCap aRawCap0 fsRawCap0 : Nat} {resOrig : LkLevel} {aBelow : List (BitVec 64)}
    {topArgs0 : List (LkLevel × BitVec 64)} {aTail0 fsTail0 : List UInt8}
    {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jafter : Cont [i64, i64, i64, i32, i64, i64, i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hs1 : LkTempState H0 R0 H1 T0) (hle1 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H)
    (hT0Le : ∀ q, T0 q ≤ Tbase q)
    (hsCur : LkTempState H0 R0 H (rcAdd Tbase (rcAdd (rcList (topArgs0.map Prod.snd))
      (rcList [resPtr]))))
    (hExtFrBase : ∀ aP aC fsP fsC bsA bsFs, 0 < bsA.length → 0 < bsFs.length →
      LkExtFramed (AllocMap.insert (allocMap3 ext fPtr fCap aP aC pPtr pCap) fsP fsC)
        (bytes aP bsA ⋆ bytes fsP bsFs ⋆ F))
    (hfresh0 : Alloc3Fresh ext fPtr aPtr0 pPtr) (hfs0 : fsPtr0 ≠ 0#64)
    (hfsNone0 : allocMap3 ext fPtr fCap aPtr0 aRawCap0 pPtr pCap fsPtr0 = none)
    (hatop0 : aBelow.length + topArgs0.length = atop0.toNat) (haLe0 : atop0.toNat ≤ acap0.toNat)
    (haPos0 : 0 < acap0.toNat) (haCap0 : acap0.toNat ≤ 0x01000000)
    (haRawGe0 : 8 * acap0.toNat ≤ aRawCap0) (haRawLt0 : aRawCap0 < 2 ^ 64)
    (haTot0 : 8 * (aBelow.length + topArgs0.length) + aTail0.length = aRawCap0)
    (hfsRawGe0 : 64 ≤ fsRawCap0) (hfsRawLt0 : fsRawCap0 < 2 ^ 64)
    (hfsTot0 : 8 + fsTail0.length = fsRawCap0)
    (hresReal : LiveLevelIn H resPtr (lkLevelNormalizeLex resOrig))
    (hargs0 : ∀ e ∈ topArgs0, LiveLevelIn H e.2 e.1)
    (hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr0 aRawCap0 pPtr pCap) fsPtr0 fsRawCap0) ⋆
        bytes aPtr0 (bytes64 (aBelow ++ topArgs0.map Prod.snd) ++ aTail0) ⋆
        bytes fsPtr0 (bytes64 [resPtr] ++ fsTail0) ⋆ F) m0)
    (hAfter : ∀ acap' aPtr' atop' oom' fcap' fsPtr' fslen' H' aRawCap' fsRawCap'
      aWords' aTail' fsWords' fsTail' (topArgs' : List (LkLevel × BitVec 64)) m',
      LkHeapLeOn (LkProtected H0 H Tbase) H H' →
      LkHeapLeOn (LkProtected H0 H1 T0) H1 H' →
      LkTempState H0 R0 H' (rcAdd Tbase (rcAdd (rcList (topArgs'.map Prod.snd))
        (rcList fsWords'))) →
      Alloc3Fresh ext fPtr aPtr' pPtr → fsPtr' ≠ 0#64 →
      allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap fsPtr' = none →
      aWords'.length = atop'.toNat → atop'.toNat ≤ acap'.toNat → 0 < acap'.toNat →
      acap'.toNat ≤ 0x01000000 → 8 * acap'.toNat ≤ aRawCap' → aRawCap' < 2 ^ 64 →
      8 * aWords'.length + aTail'.length = aRawCap' → fsWords'.length = fslen'.toNat →
      fslen'.toNat ≤ fcap'.toNat → 0 < fcap'.toNat → fcap'.toNat ≤ 0x01000000 →
      8 * fcap'.toNat ≤ fsRawCap' → fsRawCap' < 2 ^ 64 →
      8 * fsWords'.length + fsTail'.length = fsRawCap' →
      aWords' = aBelow ++ topArgs'.map Prod.snd → (∀ e ∈ topArgs', LiveLevelIn H' e.2 e.1) →
      (oom' = 0#32 → fslen' = 0#64 ∧ fsWords' = [] ∧ aBelow.length + topArgs'.length = atop'.toNat ∧
        topArgs'.map Prod.fst =
          topArgs0.map Prod.fst ++ lkFlattenMax (lkLevelNormalizeLex resOrig)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap) fsPtr' fsRawCap') ⋆
        bytes aPtr' (bytes64 aWords' ++ aTail') ⋆
        bytes fsPtr' (bytes64 fsWords' ++ fsTail') ⋆ F) m' →
      Jafter (acap', aPtr', atop', oom', fcap', fsPtr', fslen', ()) m') :
    wp Γ Q X (eNormFstkLoopTz rt acap0 aPtr0 atop0 fsPtr0 0#32 Jafter) m0 := by
  have hTbaseIn : ∀ (ts fs : List (BitVec 64)) q,
      Tbase q ≤ rcAdd Tbase (rcAdd (rcList ts) (rcList fs)) q := fun _ _ q => rcAdd_le_left _ _ q
  refine wp_while_record (ts := [i64, i64, i64, i64, i64, i64])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × LkHeapMap ×
      Nat × Nat × List (LkLevel × BitVec 64) × List UInt8 × List (LkLevel × BitVec 64) × List UInt8)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, ()))
    (fun st => lkFstkSizeSum st.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun st => let (acap, aPtr, atop, fcap, fsPtr, fslen, Hc, aRawCap, fsRawCap,
        topArgs, aTail, fstk, fsTail) := st
      LkHeapLeOn (LkProtected H0 H Tbase) H Hc ∧
      LkHeapLeOn (LkProtected H0 H1 T0) H1 Hc ∧
      LkTempState H0 R0 Hc
        (rcAdd Tbase (rcAdd (rcList (topArgs.map Prod.snd)) (rcList (fstk.map Prod.snd)))) ∧
      Alloc3Fresh ext fPtr aPtr pPtr ∧ fsPtr ≠ 0#64 ∧
      allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap fsPtr = none ∧
      aBelow.length + topArgs.length = atop.toNat ∧ atop.toNat ≤ acap.toNat ∧ 0 < acap.toNat ∧
      acap.toNat ≤ 0x01000000 ∧ 8 * acap.toNat ≤ aRawCap ∧ aRawCap < 2 ^ 64 ∧
      8 * (aBelow.length + topArgs.length) + aTail.length = aRawCap ∧
      fstk.length = fslen.toNat ∧ fslen.toNat ≤ fcap.toNat ∧ 0 < fcap.toNat ∧
      fcap.toNat ≤ 0x01000000 ∧ 8 * fcap.toNat ≤ fsRawCap ∧ fsRawCap < 2 ^ 64 ∧
      8 * fstk.length + fsTail.length = fsRawCap ∧
      (∀ e ∈ topArgs, LiveLevelIn Hc e.2 e.1) ∧ (∀ e ∈ fstk, LiveLevelIn Hc e.2 e.1) ∧
      topArgs.map Prod.fst ++ lkFstkFlat fstk =
        topArgs0.map Prod.fst ++ lkFlattenMax (lkLevelNormalizeLex resOrig))
    (fun st =>
      let (_, aPtr, _, _, fsPtr, _, Hc, aRawCap, fsRawCap, topArgs, aTail, fstk, fsTail) := st
      LkTwoZoneExtInv rt Hc LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
        bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
        bytes fsPtr (bytes64 (fstk.map Prod.snd) ++ fsTail) ⋆ F) emp
    (fun _ hL => hL (acap0, aPtr0, atop0, 8#64, fsPtr0, 1#64, H, aRawCap0, fsRawCap0, topArgs0,
        aTail0, [(lkLevelNormalizeLex resOrig, resPtr)], fsTail0) m0
      ⟨LkHeapLeOn.refl _ H, hle1, hsCur, hfresh0, hfs0, hfsNone0, hatop0, haLe0, haPos0, haCap0,
        haRawGe0, haRawLt0, haTot0, rfl, by decide, by decide, by decide, hfsRawGe0, hfsRawLt0,
        by simpa using hfsTot0, hargs0, fun e he => by simp at he; subst he; exact hresReal,
        by simp [lkFstkFlat]⟩ (by rw [sep_emp]; exact hm0))
    fun _ ⟨acap, aPtr, atop, fcap, fsPtr, fslen, Hc, aRawCap, fsRawCap, topArgs, aTail, fstk,
      fsTail⟩ m1 ⟨hleHc, hle1c, hsc, hfresh, hfsNe, hfsNone, hatop, haLe, haPos, haCap, haRawGe,
      haRawLt, haTot, hfslen, hfsLe, hfsPos, hfsCap, hfsRawGe, hfsRawLt, hfsTot, hargs, hfsReal,
      hflatInv⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only at hm1; dsimp only [Blocks.get] at ⊢
  cases fstk with
  | nil =>
    have hf0 : fslen = 0#64 := BitVec.eq_of_toNat_eq (by simp at hfslen ⊢; exact hfslen.symm)
    subst hf0; clear ih; fsimp [wpNS]
    refine jnz_f (bv64_ult_f (by decide)) (hAfter acap aPtr atop 0#32 fcap fsPtr 0#64 Hc aRawCap
      fsRawCap (aBelow ++ topArgs.map Prod.snd) aTail [] fsTail topArgs m1 hleHc hle1c hsc hfresh
      hfsNe hfsNone (by simp [hatop]) haLe haPos haCap haRawGe haRawLt (by simp; exact haTot) rfl
      hfsLe hfsPos hfsCap hfsRawGe hfsRawLt hfsTot rfl hargs
      (fun _ => ⟨rfl, rfl, hatop, by simpa [lkFstkFlat] using hflatInv⟩) hm1)
  | cons fe fes =>
    obtain ⟨fsInit, ⟨lvl, it⟩, hfsEq⟩ := list_exists_snoc (xs := fe :: fes) (by simp)
    rw [hfsEq] at hsc hfslen hfsTot hfsReal hflatInv hm1
    have hfsPos' : 0 < fslen.toNat := by simp at hfslen; omega
    have hfm1 := bv64_sub1 hfsPos'
    have hpopLen : (fsInit.map Prod.snd).length + 1 = fslen.toNat := by simp at hfslen ⊢; omega
    have hm1' : (bytes fsPtr (bytes64 (fsInit.map Prod.snd ++ [it]) ++ fsTail) ⋆
        (LkTwoZoneExtInv rt Hc LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
          bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆ F)) m1 := by
      rw [List.map_append] at hm1; fperm hm1
    fsimp [wpNS]; refine jnz_t (bv64_ult_t (by change 0 < fslen.toNat; exact hfsPos'))
      (jnz_p rfl ?_)
    refine lkU64PopLoad hpopLen (by simp [List.length_map] at hfsTot ⊢; omega) hm1' fun hm1p => ?_
    let fsTail1 := Int.toBytes 8 it.toInt ++ fsTail
    have hfsTail1Len : 8 * fsInit.length + fsTail1.length = fsRawCap := by
      simp only [fsTail1, List.length_append, Int.toBytes_length]
      simp only [List.length_append, List.length_singleton] at hfsTot; omega
    have hm1p' : (LkTwoZoneExtInv rt Hc LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
        bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
        bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m1 := by fperm hm1p
    have hExtFr4 := hExtFrBase aPtr aRawCap fsPtr fsRawCap
      (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) (bytes64 (fsInit.map Prod.snd) ++ fsTail1)
      (by rw [List.length_append, bytes64_length]; simp at haTot ⊢; omega)
      (by rw [List.length_append, bytes64_length]; simp at hfsTail1Len ⊢; omega)
    have hitReal : LiveLevelIn Hc it lvl := hfsReal (lvl, it) (by simp)
    have hscSplit : LkTempState H0 R0 Hc (rcAdd1
        (rcAdd Tbase (rcAdd (rcList (topArgs.map Prod.snd)) (rcList
          (fsInit.map Prod.snd)))) it) := by
      simpa only [List.map_append, List.map_singleton, rcList_append, rcList_cons, rcList_nil,
        rcAdd_rcAdd1_right, rcAdd_zero_right] using hsc
    have hSubH : ∀ p, LkProtected H0 H Tbase p → LkProtected H0 Hc Tbase p := fun p hp =>
      hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
        (liveFootprint_reach hsCur.2.2.1 fun q hq => hsCur.2.2.2.1 q
          (Nat.lt_of_lt_of_le hq (rcAdd_le_left _ _ q)))
        (LkHeapLeOn.anti (fun _ h => Or.inr h) hleHc) (fun _ hr => TwoZoneReach.root hr) p hR)
    have hcsC := lkTempState_objWf_csSz hsc
    refine wp_fwd_join fun Jnext hJnext => wp_fwd_join fun JpushArg hJpushArg => ?_
    have hPushArgOk : (∀ a b, lvl ≠ .max a b) → JpushArg () m1 := fun hnm => by
      refine hJpushArg () m1 ?_; dsimp only [Blocks.get]
      refine wp_fwd_join fun Ja hJa => ?_
      have hPushA : ∀ acap' aPtr' aRawCap' aTail' m2, Alloc3Fresh ext fPtr aPtr' pPtr →
          allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap fsPtr = none →
          atop.toNat + 1 ≤ acap'.toNat → 0 < acap'.toNat → acap'.toNat ≤ 0x01000000 →
          8 * acap'.toNat ≤ aRawCap' → aRawCap' < 2 ^ 64 →
          8 * (aBelow.length + topArgs.length) + aTail'.length = aRawCap' → 8 ≤ aTail'.length →
          (LkTwoZoneExtInv rt Hc LkPersistMap.empty
              (AllocMap.insert (allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap) fsPtr fsRawCap) ⋆
            bytes aPtr' (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail') ⋆
            bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m2 →
          Ja (acap', aPtr', 0#32, ()) m2 :=
        fun acap' aPtr' aRawCap' aTail' m2 hfr' hfsN' hat1 haPos' haCap' haRG' haRL' haT' h8 hm2 =>
        hJa _ m2 <| by
          dsimp only [Blocks.get]; fsimp [wpNS]
          refine lkU64Push1 (ws := aBelow ++ topArgs.map Prod.snd) (top := atop) (w := it)
            (by simp [hatop]) h8 (by simp; omega) (sep_2of4 hm2) fun m3 hm3 => ?_
          have hatp1 := bv64_add1 (a := atop) (by omega)
          have hm3' : (LkTwoZoneExtInv rt Hc LkPersistMap.empty
                (AllocMap.insert (allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap)
                  fsPtr fsRawCap) ⋆
              bytes aPtr' (bytes64 (aBelow ++ (topArgs ++ [(lvl, it)]).map Prod.snd) ++
                aTail'.drop 8) ⋆
              bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m3 := by
            simp only [List.map_append, List.map_singleton, List.append_assoc] at hm3 ⊢; fperm hm3
          have hscMove : LkTempState H0 R0 Hc
              (rcAdd Tbase (rcAdd (rcList ((topArgs ++ [(lvl, it)]).map Prod.snd))
                (rcList (fsInit.map Prod.snd)))) := by
            simpa only [List.map_append, List.map_singleton, rcList_append, rcList_cons,
              rcList_nil, rcAdd_rcAdd1_right, rcAdd_rcAdd1_left, rcAdd_zero_right] using hscSplit
          exact hJnext _ m3 <| ih (acap', aPtr', atop + (1 : BitVec 64), fcap, fsPtr,
              fslen - (1 : BitVec 64), Hc, aRawCap', fsRawCap, topArgs ++ [(lvl, it)],
              aTail'.drop 8, fsInit, fsTail1) m3
            (by dsimp only; rw [hfsEq, lkFstkSizeSum_append]; simp only [lkFstkSizeSum]
                have := lkLevelSize_pos lvl; omega)
            ⟨hleHc, hle1c, hscMove, hfr', hfsNe, hfsN', by simp; omega, by omega, haPos', haCap',
              haRG', haRL', by simp [List.length_drop]; omega, by simp at hfslen; omega, by omega,
              hfsPos, hfsCap, hfsRawGe, hfsRawLt, hfsTail1Len, fun e he => by
                rcases List.mem_append.mp he with h1 | h2
                · exact hargs e h1
                · simp at h2; subst h2; exact hitReal,
              fun e he => hfsReal e (List.mem_append_left _ he),
              by rw [lkFstkFlat_snoc, lkFlattenMax_of_not_max hnm] at hflatInv
                 simpa [List.append_assoc] using hflatInv⟩ (by rw [sep_emp]; exact hm3')
      exact lkNormFstk_growArg_tz hRealloc hDec hs1 hleHc hle1c hT0Le hSubH hscSplit hExtFr4
        hfresh hfsNe hfsNone hatop haLe haPos haCap haRawGe haRawLt haTot
        hargs hm1p' hPushA fun H2 m3 hleH2 hle12 hs2 hargs2 hm3 =>
        hAfter acap aPtr atop 1#32 fcap fsPtr (fslen - (1 : BitVec 64)) H2 aRawCap fsRawCap
          (aBelow ++ topArgs.map Prod.snd) aTail (fsInit.map Prod.snd) fsTail1 topArgs m3
          hleH2 hle12 hs2 hfresh hfsNe hfsNone (by simp [hatop]) haLe haPos haCap haRawGe haRawLt
          (by simp; exact haTot) (by simp at hfslen ⊢; omega) (by omega) hfsPos hfsCap
          hfsRawGe hfsRawLt (by simp; exact hfsTail1Len) rfl hargs2
          (fun h => absurd h (by decide)) hm3
    cases hlv : lvl with
    | zero =>
      subst hlv; fsimp [wpNS]
      exact jnz_np ((isTaggedScalar_iff_and1_ne it).mp
        ((liveLevelIn_zero_iff_tz hitReal).2.mpr rfl))
        (hPushArgOk fun _ _ h => by cases h)
    | succ _ | imax _ _ | param _ | mvar _ =>
      subst hlv; have hns : isTaggedScalar it = false := Bool.eq_false_iff.mpr fun h => by
        have := (liveLevelIn_zero_iff_tz hitReal).2.mp h; cases this
      fsimp [wpNS]; refine jnz_p ((isTaggedScalar_false_iff_and1_eq it).mp hns) <|
        wpCall hTag <| lkTwoZoneExt_level_tag hcsC (sep_h4 hm1p') hitReal ?_
      fsimp [wpNS]; dsimp only [lkLevelTag]
      exact jnz_np (by decide) (hPushArgOk fun _ _ h => by cases h)
    | max c0l c1l =>
      subst hlv; have hns : isTaggedScalar it = false := Bool.eq_false_iff.mpr fun h => by
        have := (liveLevelIn_zero_iff_tz hitReal).2.mp h; cases this
      fsimp [wpNS]; refine jnz_p ((isTaggedScalar_false_iff_and1_eq it).mp hns) <|
        wpCall hTag <| lkTwoZoneExt_level_tag hcsC (sep_h4 hm1p') hitReal ?_
      fsimp [wpNS]; refine jnz_p rfl <| wpCall hGet <| lkTwoZoneExt_level_max_lhs_plain hsc
        (sep_h4 hm1p') hitReal fun c0 hc0 => wpCall hGet <| lkTwoZoneExt_level_max_rhs_plain hsc
        (sep_h4 hm1p') hitReal fun c1 hc1 => ?_
      have hc0L := liveLevelIn_liveObjAt hc0
      refine wpCall hInc <| lkTwoZoneExt_inc_step (sep_h4 hm1p') hc0L fun m2 hm2 => ?_
      obtain ⟨hs2, hle2⟩ := lkTempState_inc hscSplit hc0L
      have hc1_2 := liveLevelIn_mono hle2 hc1; have hc1L := liveLevelIn_liveObjAt hc1_2
      refine wpCall hInc <| lkTwoZoneExt_inc_step hm2 hc1L fun m3 hm3 => ?_
      obtain ⟨hs3, hle3⟩ := lkTempState_inc hs2 hc1L
      have hle23 : Hc ⊆_heap ((Hc.incAtN c0 1).incAtN c1 1) := LkHeapLe.trans hle2 hle3
      let Trest := rcAdd Tbase (rcAdd (rcList (topArgs.map Prod.snd)) (rcList
        (fsInit.map Prod.snd)))
      have hs3Sw : LkTempState H0 R0 ((Hc.incAtN c0 1).incAtN c1 1)
          (rcAdd1 (rcAdd1 (rcAdd1 Trest c0) c1) it) := by
        have hEq : rcAdd1 (rcAdd1 (rcAdd1 Trest it) c0) c1 =
            rcAdd1 (rcAdd1 (rcAdd1 Trest c0) c1) it := by
          funext q; simp only [rcAdd1]; split <;> split <;> split <;> omega
        exact hEq ▸ hs3
      refine wpCall hDec <| lkTempState_dec hs3Sw hExtFr4 hm3 fun _ H4 m4 hs4 hle34 hm4 => ?_
      have hleC4 : LkHeapLeOn (LkProtected H0 Hc (rcAdd1 (rcAdd1 Trest c0) c1)) Hc H4 :=
        LkHeapLeOn.trans hle23.to_on
          (LkHeapLeOn.anti (fun p hp => hp.elim Or.inl fun hR =>
            Or.inr (heapReach_of_heapLeOn
              (liveFootprint_reach hscSplit.2.2.1 fun q hq => by
                simp only [rcSupp, rcAdd1] at hq
                by_cases h1 : q = c1
                · subst h1; exact liveLevelIn_liveObjAt hc1
                · by_cases h0 : q = c0
                  · subst h0; exact hc0L
                  · simp [h1, h0] at hq
                    exact hscSplit.2.2.2.1 q (Nat.lt_of_lt_of_le hq (rc_le_add1 Trest it q)))
              (LkHeapLeOn.anti (fun _ _ => trivial) hle23.to_on)
              (fun _ hr => TwoZoneReach.root hr) p hR)) hle34)
      have hTbaseLe2 : ∀ q, Tbase q ≤ rcAdd1 (rcAdd1 Trest c0) c1 q := fun q =>
        Nat.le_trans (hTbaseIn _ _ q) (Nat.le_trans (rc_le_add1 _ c0 q) (rc_le_add1 _ c1 q))
      have hleH4 : LkHeapLeOn (LkProtected H0 H Tbase) H H4 :=
        LkHeapLeOn.trans hleHc
          (LkHeapLeOn.anti (fun p hp => lkProtected_mono_T hTbaseLe2 (hSubH p hp)) hleC4)
      have hle14 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H4 :=
        lkHeapLeOn_protected_trans_sub hs1 (fun q => Nat.le_trans (hT0Le q) (hTbaseLe2 q))
          hle1c hleC4
      have hmonoC4 : ∀ {p u}, 0 < rcAdd1 (rcAdd1 Trest c0) c1 p → LiveLevelIn Hc p u →
          LiveLevelIn H4 p u := fun hp hu =>
        liveLevelIn_mono_on hle34 (fun a b ha he => ha.elim
          (fun h0 => Or.inl ((lkTempState_rev_H0 hs3Sw).2 a b h0 he))
          (fun hR => Or.inr (TwoZoneReach.step hR he)))
          (lkProtected_of_T hp) (liveLevelIn_mono hle23 hu)
      have hc0_4 : LiveLevelIn H4 c0 c0l :=
        hmonoC4 (Nat.lt_of_lt_of_le (rcAdd1_self_pos Trest c0) (rc_le_add1 _ c1 c0)) hc0
      have hc1_4 : LiveLevelIn H4 c1 c1l := hmonoC4 (rcAdd1_self_pos _ c1) hc1
      have hfsInitLen : fsInit.length = (fslen - (1 : BitVec 64)).toNat := by simp at hfslen; omega
      have hm4' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty
            (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
          bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
          bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m4 := sep_uh4 hm4
      refine wp_fwd_join fun Jfs hJfs => ?_
      have hPushFs : ∀ fcap' fsPtr' fsRawCap' fsTail' m5, fsPtr' ≠ 0#64 →
          allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap fsPtr' = none →
          (fslen - (1 : BitVec 64)).toNat + 2 ≤ fcap'.toNat → 0 < fcap'.toNat →
          fcap'.toNat ≤ 0x01000000 → 8 * fcap'.toNat ≤ fsRawCap' → fsRawCap' < 2 ^ 64 →
          8 * fsInit.length + fsTail'.length = fsRawCap' → 16 ≤ fsTail'.length →
          (LkTwoZoneExtInv rt H4 LkPersistMap.empty
              (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr' fsRawCap') ⋆
            bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
            bytes fsPtr' (bytes64 (fsInit.map Prod.snd) ++ fsTail') ⋆ F) m5 →
          Jfs (0#32, fcap', fsPtr', ()) m5 :=
        fun fcap' fsPtr' fsRawCap' fsTail' m5 hfs0' hfsN' hle2' hfsP' hfsC' hfsRG' hfsRL'
          hfsT' h16 hm5 => hJfs _ m5 <| by
        dsimp only [Blocks.get]; fsimp [wpNS]
        refine lkU64Push1 (ws := fsInit.map Prod.snd) (top := fslen - (1 : BitVec 64)) (w := c1)
          (Q := fun m6 =>
            storeOk m6 i64 (fsPtr' + ((fslen - (1 : BitVec 64)) + (1 : BitVec 64)) * 8#64) ∧
            Jnext (acap, aPtr, atop, 0#32, fcap', fsPtr',
              ((fslen - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64), ())
              (storeMem m6 i64 (fsPtr' + ((fslen - (1 : BitVec 64)) + (1 : BitVec 64)) * 8#64) c0))
          (by simp [hfsInitLen]) (by omega) (by simp; omega) (sep_3of4 hm5) fun m6 hm6 => ?_
        have hf1 := bv64_add1 (a := fslen - (1 : BitVec 64)) (by omega)
        have hf2 := bv64_add1 (a := (fslen - (1 : BitVec 64)) + (1 : BitVec 64)) (by omega)
        refine lkU64Push1 (ws := fsInit.map Prod.snd ++ [c1])
          (top := (fslen - (1 : BitVec 64)) + (1 : BitVec 64)) (w := c0)
          (by rw [List.length_append, List.length_singleton, List.length_map, hfsInitLen, hf1])
          (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega) hm6
          fun m7 hm7 => ?_
        have hm7' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty
              (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr' fsRawCap') ⋆
            bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
            bytes fsPtr' (bytes64 ((fsInit ++ [(c1l, c1), (c0l, c0)]).map Prod.snd) ++
              fsTail'.drop 16) ⋆ F) m7 := by
          rw [List.drop_drop] at hm7; simp only [List.map_append, List.map_cons, List.map_nil,
            List.append_assoc, List.cons_append, List.nil_append] at hm7 ⊢; fperm hm7
        have hs4Eq : LkTempState H0 R0 H4 (rcAdd Tbase (rcAdd (rcList (topArgs.map Prod.snd))
            (rcList ((fsInit ++ [(c1l, c1), (c0l, c0)]).map Prod.snd)))) := by
          simpa only [Trest, List.map_append, List.map_cons, List.map_nil, rcList_append,
            rcList_cons, rcList_nil, rcAdd_rcAdd1_right, rcAdd_zero_right, rcAdd1_comm] using hs4
        exact hJnext _ m7 <| ih (acap, aPtr, atop, fcap', fsPtr',
            ((fslen - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64), H4, aRawCap,
            fsRawCap', topArgs, aTail, fsInit ++ [(c1l, c1), (c0l, c0)], fsTail'.drop 16) m7
          (by dsimp only; rw [hfsEq]; simp only [lkFstkSizeSum_append, lkFstkSizeSum, lkLevelSize]
              omega)
          ⟨hleH4, hle14, hs4Eq, hfresh, hfs0', hfsN', hatop, haLe, haPos, haCap, haRawGe, haRawLt,
            haTot, by rw [List.length_append, List.length_cons, List.length_singleton, hfsInitLen,
              hf2, hf1], by omega, hfsP', hfsC', hfsRG', hfsRL', by simp [List.length_drop]; omega,
            fun e he => hmonoC4 (Nat.lt_of_lt_of_le
              (rcList_pos_of_mem (List.mem_map_of_mem (f := Prod.snd) he))
              (Nat.le_trans (rcAdd_le_left _ _ _)
                (Nat.le_trans (rcAdd_le_right _ _ _)
                  (Nat.le_trans (rc_le_add1 _ c0 _) (rc_le_add1 _ c1 _))))) (hargs e he),
            fun e he => by
              rcases List.mem_append.mp he with h1 | h2
              · exact hmonoC4 (Nat.lt_of_lt_of_le
                  (rcList_pos_of_mem (List.mem_map_of_mem (f := Prod.snd) h1))
                  (Nat.le_trans (rcAdd_le_right _ _ _)
                    (Nat.le_trans (rcAdd_le_right _ _ _)
                      (Nat.le_trans (rc_le_add1 _ c0 _) (rc_le_add1 _ c1 _)))))
                  (hfsReal e (List.mem_append_left _ h1))
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl
                · exact hc1_4
                · exact hc0_4,
            by rw [← hflatInv, show fsInit ++ [(c1l, c1), (c0l, c0)] =
                (fsInit ++ [(c1l, c1)]) ++ [(c0l, c0)] by simp,
                lkFstkFlat_snoc, lkFstkFlat_snoc, lkFstkFlat_snoc, lkFlattenMax,
                List.append_assoc]⟩ (by rw [sep_emp]; exact hm7')
      have hadd2 := bv64_add2 (a := fslen - (1 : BitVec 64)) (by omega)
      by_cases hneed : fcap.toNat < (fslen - (1 : BitVec 64)).toNat + 2
      · have hnfc := bv64_shl1_add2 hfsCap
        have hOomF : ∀ m5, (LkTwoZoneExtInv rt H4 LkPersistMap.empty
              (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
              bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
              bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m5 →
            wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                (Arg.var rt, Arg.var c0, ()) fun _ =>
              Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var c1, ())
                fun _ => Expr.jump Jafter (Arg.var acap, Arg.var aPtr, Arg.var atop, Arg.imm 1,
                Arg.var fcap, Arg.var fsPtr, Arg.var (fslen - (1 : BitVec 64)), ())) m5 :=
          fun m5 hm5 => by
          have hs4Sw : LkTempState H0 R0 H4 (rcAdd1 (rcAdd1 Trest c1) c0) := by
            rwa [rcAdd1_comm]
          refine wpCall hDec <| lkTempState_dec hs4Sw hExtFr4 (sep_h4 hm5)
            fun _ H5 m6 hs5 hle45 hm6 =>
            wpCall hDec <| lkTempState_dec hs5 hExtFr4 hm6 fun _ H6 m7 hs6 hle56 hm7 => ?_
          have hsub45 : ∀ p, LkProtected H0 H4 Trest p → LkProtected H0 H5 Trest p := fun p hp =>
            hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
              (liveFootprint_reach hs4Sw.2.2.1 fun q hq => hs4Sw.2.2.2.1 q
                (Nat.lt_of_lt_of_le hq (Nat.le_trans (rc_le_add1 _ c1 q) (rc_le_add1 _ c0 q))))
              (LkHeapLeOn.anti (fun _ h => lkProtected_mono_T (rc_le_add1 Trest c1) (Or.inr h))
                hle45)
              (fun _ hr => TwoZoneReach.root hr) p hR)
          have hle46 : LkHeapLeOn (LkProtected H0 H4 Trest) H4 H6 :=
            LkHeapLeOn.trans (LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T (rc_le_add1 _ c1) hp)
              hle45) (LkHeapLeOn.anti hsub45 hle56)
          have hSubH4 : ∀ p, LkProtected H0 H Tbase p → LkProtected H0 H4 Tbase p := fun p hp =>
            hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
              (liveFootprint_reach hsCur.2.2.1 fun q hq => hsCur.2.2.2.1 q
                (Nat.lt_of_lt_of_le hq (rcAdd_le_left _ _ q)))
              (LkHeapLeOn.anti (fun _ h => Or.inr h) hleH4)
              (fun _ hr => TwoZoneReach.root hr) p hR)
          have hleH6 : LkHeapLeOn (LkProtected H0 H Tbase) H H6 :=
            LkHeapLeOn.trans hleH4 (LkHeapLeOn.anti (fun p hp =>
              lkProtected_mono_T (hTbaseIn _ _) (hSubH4 p hp)) hle46)
          have hle16 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H6 :=
            lkHeapLeOn_protected_trans_sub hs1 (fun q => Nat.le_trans (hT0Le q) (hTbaseIn _ _ q))
              hle14 hle46
          exact hAfter acap aPtr atop 1#32 fcap fsPtr (fslen - (1 : BitVec 64)) H6 aRawCap fsRawCap
            (aBelow ++ topArgs.map Prod.snd) aTail (fsInit.map Prod.snd) fsTail1 topArgs m7
            hleH6 hle16 hs6 hfresh hfsNe hfsNone (by simp [hatop]) haLe haPos haCap haRawGe haRawLt
            (by simp; exact haTot) (by simp [hfsInitLen]) (by omega) hfsPos hfsCap hfsRawGe hfsRawLt
            (by simp; exact hfsTail1Len) rfl
            (fun e he =>
              have h4e : LiveLevelIn H4 e.2 e.1 := hmonoC4 (Nat.lt_of_lt_of_le
                (rcList_pos_of_mem (List.mem_map_of_mem (f := Prod.snd) he))
                (Nat.le_trans (rcAdd_le_left _ _ _)
                  (Nat.le_trans (rcAdd_le_right _ _ _)
                    (Nat.le_trans (rc_le_add1 _ c0 _) (rc_le_add1 _ c1 _))))) (hargs e he)
              liveLevelIn_mono_on hle46 (fun a b ha he' => ha.elim
                (fun h0 => Or.inl ((lkTempState_rev_H0 hs4Sw).2 a b h0 he'))
                (fun hR => Or.inr (TwoZoneReach.step hR he')))
                (lkProtected_of_T (Nat.lt_of_lt_of_le
                  (rcList_pos_of_mem (List.mem_map_of_mem (f := Prod.snd) he))
                  (Nat.le_trans (rcAdd_le_left _ _ _) (rcAdd_le_right _ _ _)))) h4e)
            (fun h => absurd h (by decide)) (sep_uh4 hm7)
        fsimp [wpNS]; refine jnz_t (bv64_ult_t (by omega)) <| wp_fwd_join fun Jfo hJfo => ?_
        fsimp [wpNS]
        refine jnz_f (bv64_ule_f (a := (fcap <<< (1 : Nat)) + (2 : BitVec 64)) (b := fcap)
          (by omega)) ?_
        by_cases hbig : 0x01000000 < 2 * fcap.toNat + 2
        · exact jnz_t (bv64_ult_t (by change 0x01000000 < _; omega)) (hJfo () m4 (hOomF m4 hm4'))
        · refine jnz_f (bv64_ult_f (by change ¬ 0x01000000 < _; omega)) <|
            lkTwoZoneExt_grow_realloc_wp (stride := 8) (ws := fsInit.map Prod.snd)
              (nc := (fcap <<< (1 : Nat)) + (2 : BitVec 64))
              (sz := BitVec.ofNat 64 (8 * ((fcap <<< (1 : Nat)) + (2 : BitVec 64)).toNat))
              (rawCap := fsRawCap) (onOk := fun nc np => Expr.jump Jfs (Arg.var 0#32, Arg.var nc,
                Arg.var np, ())) hRealloc hfsNe (by omega) (by simp [AllocMap.insert])
              (by simp; omega) (by simp [hfsTail1Len])
              (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
              (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
              (by fperm hm4' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty
                  (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap)
                    fsPtr fsRawCap) ⋆
                bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆
                (bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆ F)) m4)
              (fun m5 hm5 => hOomF m5 (by fperm hm5))
              fun np newCap tail' m5 hnp0 hnone' hle' hlt' htot' hm5 => by
                rw [allocMap_erase_insert6 hfsNone] at hnone' hm5
                rw [wp_jump]; dsimp only [vals, Arg.val]
                exact hPushFs _ np newCap tail' m5 hnp0 hnone' (by omega) (by omega) (by omega) hle'
                  hlt' (by simp at htot'; exact htot') (by simp at htot'; omega) (by fperm hm5)
      · fsimp [wpNS]; exact jnz_f (bv64_ult_f (by omega)) (hPushFs fcap fsPtr fsRawCap fsTail1 m4
          hfsNe hfsNone (by omega) hfsPos hfsCap hfsRawGe hfsRawLt hfsTail1Len (by omega) hm4')

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkNormQuadsRc
#assert_std3 lkNormQuadsRc_nil
#assert_std3 lkNormQuadsRc_append
#assert_std3 lkNormQuadsRc_quad
#assert_std3 lkNormQuadsRc_append4
#assert_std3 lkNormQuadsRc_take_step
#assert_std3 lkNormStateRc
#assert_std3 rcList_take_step
#assert_std3 rcList_pos_of_mem
#assert_std3 lkNormQuadsRc_pos_of_frame
#assert_std3 rcAdd_le_left
#assert_std3 rcAdd_le_right
#assert_std3 lkExtFramed_insert_region
#assert_std3 lkExtFramed_insert_bytes
#assert_std3 lkExtFramed_perm
#assert_std3 lkExtFramed_allocMap3_reg
#assert_std3 lkExtFramed_allocMap3
#assert_std3 lkTwoZoneExt_free_bytes
#assert_std3 lkHeapLeOn_protected_trans_sub
#assert_std3 lkProtected_step
#assert_std3 liveLevelIn_mono_Tsub
#assert_std3 liveLevelIn_zero_iff_tz
#assert_std3 lkTwoZoneExt_level_max_lhs
#assert_std3 lkTwoZoneExt_level_max_rhs
#assert_std3 lkTwoZoneExt_level_imax_lhs
#assert_std3 lkTwoZoneExt_level_imax_rhs
#assert_std3 lkTwoZoneExt_level_max_lhs_plain
#assert_std3 lkTwoZoneExt_level_max_rhs_plain
#assert_std3 LkNormFramesWfTz
#assert_std3 lkNormFramesWfTz_append
#assert_std3 LkNormFramesWfTz.mono_step
#assert_std3 LkNormTzSt
#assert_std3 LkNormTzSt.args
#assert_std3 LkNormTzSt.work
#assert_std3 LkNormTzSt.rcT
#assert_std3 LkNormTzSt.Mem
#assert_std3 LkNormTzSt.RawInv
#assert_std3 LkNormTzSt.SemInv
#assert_std3 LkNormTzSt.Inv
#assert_std3 lkNormTzSt_extFramed
#assert_std3 lkNormExit_tz_wp
#assert_std3 lkNormFinishMaxDec_tz_wp
#assert_std3 lkNormPendPushMax_tz_wp
#assert_std3 eNormPendDrainDescTz
#assert_std3 lkNormPendDrainDesc_tz_wp
#assert_std3 eNormPendDrainAscTz
#assert_std3 lkNormPendDrainAsc_tz_wp
#assert_std3 eNormFstkLoopTz
#assert_std3 lkNormFstkLoop_tz_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormSub
