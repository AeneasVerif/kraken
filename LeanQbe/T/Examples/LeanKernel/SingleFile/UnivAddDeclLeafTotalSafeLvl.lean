/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total-Safety WP for `lk_level_check_with_vis` (`lparams = 0`) & Shared `Expr`/`Level` Read Helpers
(`SingleFile/UnivAddDeclLeafTotalSafeLvl`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 shard:

1. **Shared `LkLeafHmap` Stack-Realloc & `array64` Indexing Helpers:**
   - `array64_focus_lt` & `array64_focus_pair_lt`: focuses any `i < vs.length` cell or 2-word
     stack entry `(2*i, 2*i+1)` for reads/writes;
   - `lkLeafStk_realloc_2word_step`: handles `c0_mheap_realloc` on a temporary 2-word-per-entry DFS
     stack alongside a live `LkLeafHmap`, preserving the active prefix `elems.take (keepPairs * 2)`!
2. **Read-Only `LkLevel` / `LkExpr` C0 Accessor Helpers:**
   - `lkHeapObj_ctor_u64_prefix_sep`, `lkExprData_step_of_obj`, `lkCtorGet_step_of_obj`,
     `hdr_toWord_fields_nat`, `lkObjTag_step_of_obj`.
3. **Real-C0 `lk_level_check_with_vis` Total-Safety WP (`lparams = 0#64`):**
   - `lkLevelCheckWithVisSafeSpec`, `lk_level_check_with_vis_safe_wp`,
   - `sfCanonΓL1_has_level_check_with_vis_safe`: lifts directly into
     `sfCanonΓL1 lkSfRtLiveMod ro`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeLvl

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsContainers Runtime.ProofsHashMap
open Core.Abstract Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Env.Environment Env.Spec Env.ProofsUpstreamBase Env.ProofsDecl Env.ProofsEnv
open TypeChecker.EngineWpState
open Kernel FullWpCanon FullWpBadHdr FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivTcCicEnvWpLvlChk
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivAddDeclLeafTotalSafeBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclLeafTotalSafeLvl leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. `array64` Focus/Update & Prefix-Preserving Temp-Stack Realloc Helpers -/

theorem array64_focus_lt {base : BitVec 64} {vs : List (BitVec 64)} {k : Nat}
    (hk : k < vs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 base vs ⋆ R) m) :
    ∃ R' : Mem 64 → Prop,
      (cell64 (base + BitVec.ofNat 64 (k * 8)) (vs[k]'hk) ⋆ R') m ∧
      ∀ (v' : BitVec 64) (m' : Mem 64),
        (cell64 (base + BitVec.ofNat 64 (k * 8)) v' ⋆ R') m' →
        (array64 base (vs.set k v') ⋆ R) m' := by
  induction vs generalizing base k R with
  | nil => cases hk
  | cons x xs ih =>
    dsimp only [array64] at hm
    cases k with
    | zero =>
      simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero, List.set_cons_zero]
      refine ⟨array64 (base + 8#64) xs ⋆ R, by framecalc using hm, fun v' m' hm' => ?_⟩
      dsimp only [array64]; framecalc using hm'
    | succ k' =>
      have hk' : k' < xs.length := by simpa using hk
      have hm1 : (array64 (base + 8#64) xs ⋆ (cell64 base x ⋆ R)) m := by framecalc using hm
      obtain ⟨R', hcell, hclose⟩ := ih hk' hm1
      have haddr : base + 8#64 + BitVec.ofNat 64 (k' * 8) =
          base + BitVec.ofNat 64 ((k' + 1) * 8) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
      rw [haddr] at hcell
      refine ⟨R', hcell, fun v' m' hm' => ?_⟩
      rw [← haddr] at hm'
      have hcl := hclose v' m' hm'
      simp only [List.set_cons_succ, array64]
      framecalc using hcl

/-- Focus two adjacent 64-bit slots `idx * 2` and `idx * 2 + 1` of `array64 base vs` simultaneously
for fast C0 `stk[t << 1]` and `stk[(t << 1) + 1]` loads or stores! -/
theorem array64_focus_pair_lt {base : BitVec 64} {vs : List (BitVec 64)} {idx : Nat}
    (h1 : idx * 2 + 1 < vs.length) (hfit : (idx * 2 + 1) * 8 < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 base vs ⋆ R) m) :
    ∃ R' : Mem 64 → Prop,
      (cell64 (base + BitVec.ofNat 64 (idx * 2 * 8)) (vs[idx * 2]'(by omega)) ⋆
       cell64 (base + BitVec.ofNat 64 ((idx * 2 + 1) * 8)) (vs[idx * 2 + 1]'h1) ⋆ R') m ∧
      ∀ (v0 v1 : BitVec 64) (m' : Mem 64),
        (cell64 (base + BitVec.ofNat 64 (idx * 2 * 8)) v0 ⋆
         cell64 (base + BitVec.ofNat 64 ((idx * 2 + 1) * 8)) v1 ⋆ R') m' →
        (array64 base ((vs.set (idx * 2) v0).set (idx * 2 + 1) v1) ⋆ R) m' := by
  induction idx generalizing base vs R with
  | zero =>
    rcases vs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simp at h1
    · simp at h1
    · dsimp only [array64] at hm
      simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, BitVec.add_zero,
        List.getElem_cons_zero, List.getElem_cons_succ, List.set_cons_zero, List.set_cons_succ]
      refine ⟨array64 (base + 8#64 + 8#64) ys ⋆ R, by framecalc using hm, fun v0 v1 m' hm' => ?_⟩
      dsimp only [array64]; framecalc using hm'
  | succ idx' ih =>
    rcases vs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simp at h1
    · simp at h1
    · dsimp only [array64] at hm
      have h1' : idx' * 2 + 1 < ys.length := by simp at h1; omega
      have hm1 : (array64 (base + 8#64 + 8#64) ys ⋆
          (cell64 base x ⋆ cell64 (base + 8#64) y ⋆ R)) m := by framecalc using hm
      obtain ⟨R', hpair, hclose⟩ := ih h1' (by omega) hm1
      have ha0 : base + 8#64 + 8#64 + BitVec.ofNat 64 (idx' * 2 * 8) =
          base + BitVec.ofNat 64 ((idx' + 1) * 2 * 8) := by
        rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; wnf; omega
      have ha1 : base + 8#64 + 8#64 + BitVec.ofNat 64 ((idx' * 2 + 1) * 8) =
          base + BitVec.ofNat 64 (((idx' + 1) * 2 + 1) * 8) := by
        rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; wnf; omega
      have hidx0 : (idx' + 1) * 2 = (idx' * 2) + 2 := by omega
      have hidx1 : (idx' + 1) * 2 + 1 = (idx' * 2 + 1) + 2 := by omega
      rw [ha0, ha1] at hpair
      refine ⟨R', ?_, fun v0 v1 m' hm' => ?_⟩
      · simpa only [hidx0, hidx1, List.getElem_cons_succ] using hpair
      · rw [← ha0, ← ha1] at hm'
        have hcl := hclose v0 v1 m' hm'
        simp only [hidx0, List.set_cons_succ, array64]
        framecalc using hcl

theorem bv64_shl1_mul8_eq (t : BitVec 64) (ht : t.toNat * 16 < 2 ^ 64) :
    ((t <<< (1 : BitVec 64)) * 8#64) = BitVec.ofNat 64 (t.toNat * 2 * 8) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega

theorem bv64_shl1_add1_mul8_eq (t : BitVec 64) (ht : (t.toNat * 2 + 1) * 8 < 2 ^ 64) :
    (((t <<< (1 : BitVec 64)) + 1#64) * 8#64) =
      BitVec.ofNat 64 ((t.toNat * 2 + 1) * 8) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega

theorem bv64_shl4_eq_mul16 (k : BitVec 64) (hk : k.toNat * 16 < 2 ^ 64) :
    (k <<< (4 : BitVec 64)) = BitVec.ofNat 64 (k.toNat * 16) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega

/-- Realloc helper for a 2-word-per-entry temporary DFS stack coexisting with `LkLeafHmap`.
Preserves the active `keepPairs * 2`-word prefix on success, and restores the exact original
stack on OOM (`0#64`)! -/
theorem lkLeafStk_realloc_2word_step {liveBase : AllocMap} {rt stk cap ncap : BitVec 64}
    {regs : List RegionEntry} {scap keepPairs : Nat} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert liveBase stk scap)} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hstkNe : stk ≠ 0#64) (hstkNone : liveBase stk = none)
    (hcapLe : cap.toNat < ncap.toNat) (hncapHi : ncap.toNat ≤ 0x01000000)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2) (hkeep : keepPairs ≤ cap.toNat)
    (hm : (MultiHeapInv rt regs sVis.live ⋆ array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ R) m)
    (hOom : ∀ m', (MultiHeapInv rt regs sVis.live ⋆ array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ R) m' →
      Q (0#64, ()) m')
    (hOk : ∀ (np : BitVec 64) (regs' : List RegionEntry) (newScap : Nat)
      (newElems : List (BitVec 64)) (sVis' : LkLeafHmap (AllocMap.insert liveBase np newScap))
      (m' : Mem 64),
      np ≠ 0#64 → liveBase np = none →
      ncap.toNat * 16 ≤ newScap → newScap ≤ 2 ^ 64 →
      newElems.length = ncap.toNat * 2 →
      newElems.take (keepPairs * 2) = elems.take (keepPairs * 2) →
      (∀ p, sVis'.mem p = sVis.mem p) →
      (MultiHeapInv rt regs' sVis'.live ⋆ array64 np newElems ⋆
        region (np + BitVec.ofNat 64 (newElems.length * 8)) (newScap - newElems.length * 8) ⋆
        R) m' →
      Q (np, ()) m') :
    c0MheapReallocSpec (rt, stk, ncap <<< (4 : BitVec 64), ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [c0MheapReallocSpec]; rw [ite_eq_right hstkNe]
  have hszEq : (ncap <<< (4 : BitVec 64)) = BitVec.ofNat 64 (ncap.toNat * 16) :=
    bv64_shl4_eq_mul16 ncap (by omega)
  have hszToNat : (ncap <<< (4 : BitVec 64)).toNat = ncap.toNat * 16 := by
    rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hszNe : (ncap <<< (4 : BitVec 64)) ≠ 0#64 := fun h => by
    have h0 : (ncap <<< (4 : BitVec 64)).toNat = 0 := by rw [h]; rfl
    omega
  have hstkLive : sVis.live stk = some scap := by
    unfold LkLeafHmap.live
    by_cases he : sVis.entries = 0#64
    · rw [ite_eq_left he, AllocMap.insert_self]
    · rw [ite_eq_right he]
      have a7 := (sVis.nzWf he).2.2.2.2.2.2.1
      have hne : stk ≠ sVis.entries := fun heq => by
        rw [← heq, AllocMap.insert_self] at a7; cases a7
      rw [AllocMap.insert_ne _ hne, AllocMap.insert_self]
  obtain ⟨bs, hbsLen, hbsPref, hmBs⟩ := array64_slack_to_bytes_exact (by omega) hscapFit
    (by framecalc using hm : (array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
      (MultiHeapInv rt regs sVis.live ⋆ R)) m)
  refine ⟨regs, sVis.live, R, scap, bs, hstkLive, hbsLen, by framecalc using hmBs, ?_⟩
  rw [ite_eq_right hszNe]
  rintro np m' (⟨rfl, _, hmFail⟩ |
    ⟨regs', newScap, bs', _, hnpNe, _, hszLe, _, _, _, hnpLt64, hnpNoneE, hbs'Len, htakeEq, hmOk⟩)
  · have hprefK : bs.take (elems.length * 8) = array64Bytes (elems.take elems.length) := by
      rw [List.take_length]; exact hbsPref
    obtain ⟨vsF, hvsFLen, hvsFPref, hmF⟩ := realloc_bytes_to_array64_prefix
      (keepWords := elems.length) (totalWords := elems.length) (newCap := scap)
      (Nat.le_refl _) (Nat.le_refl _) (by omega) hscapFit hbsLen hprefK
      (by framecalc using hmFail : (bytes stk bs ⋆ (MultiHeapInv rt regs sVis.live ⋆ R)) m')
    have hvsEq : vsF = elems := by
      rw [List.take_length, List.take_of_length_le (by omega)] at hvsFPref; exact hvsFPref
    subst hvsEq
    exact hOom m' (by framecalc using hmF)
  · have hdropLive : sVis.live.erase stk = sVis.dropInsert.live := sVis.dropInsert_live hstkNone
    rw [hdropLive] at hnpNoneE hmOk
    have hnpNoneBase : liveBase np = none := by
      unfold LkLeafHmap.live at hnpNoneE
      by_cases he : sVis.dropInsert.entries = 0#64
      · rwa [ite_eq_left he] at hnpNoneE
      · rw [ite_eq_right he] at hnpNoneE
        by_cases heq : np = sVis.dropInsert.entries
        · subst heq; rw [AllocMap.insert_self] at hnpNoneE; cases hnpNoneE
        · rwa [AllocMap.insert_ne _ heq] at hnpNoneE
    let sVis' : LkLeafHmap (AllocMap.insert liveBase np newScap) :=
      sVis.dropInsert.liftInsert hnpNoneE
    have hlive'Eq : AllocMap.insert sVis.dropInsert.live np newScap = sVis'.live :=
      (sVis.dropInsert.liftInsert_live hnpNoneE).symm
    rw [hlive'Eq] at hmOk
    have hkeepLeMin : keepPairs * 2 * 8 ≤ min scap (ncap <<< (4 : BitVec 64)).toNat := by
      rw [hszToNat]; omega
    have hprefK : bs'.take (keepPairs * 2 * 8) = array64Bytes (elems.take (keepPairs * 2)) := by
      have h1 := congrArg (List.take (keepPairs * 2 * 8)) htakeEq
      rw [List.take_take, Nat.min_eq_left hkeepLeMin, List.take_take,
        Nat.min_eq_left hkeepLeMin] at h1
      have h2 := congrArg (List.take (keepPairs * 2 * 8)) hbsPref
      rw [List.take_take, Nat.min_eq_left (by omega), array64Bytes_take] at h2
      exact h1.trans h2
    obtain ⟨newElems, hnewLen, hnewPref, hmNew⟩ := realloc_bytes_to_array64_prefix
      (keepWords := keepPairs * 2) (totalWords := ncap.toNat * 2) (newCap := newScap)
      (by omega) (by omega) (by rw [hszToNat] at hszLe; omega) (by omega) hbs'Len hprefK
      (by framecalc using hmOk : (bytes np bs' ⋆ (MultiHeapInv rt regs' sVis'.live ⋆ R)) m')
    refine hOk np regs' newScap newElems sVis' m' hnpNe hnpNoneBase
      (by rw [hszToNat] at hszLe; omega) (by omega) hnewLen hnewPref (fun _ => rfl) ?_
    rw [hnewLen]
    framecalc using hmNew

theorem lkHeapObj_ctor_u64_prefix_sep {p : BitVec 64} {o : LkHeapObj}
    {objs : List (BitVec 64)} {d : BitVec 64} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hpay : o.pay = .ctor objs (scalarToBytes i64 d ++ tail))
    (hno : o.hdr.other.toNat = objs.length)
    (hfit : 8 + tail.length ≤ 2 ^ 64)
    (hm : (o.atPtr p ⋆ F) m) :
    ∃ F', (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      cell64 (p + 8#64 + (o.hdr.other.setWidth 64 <<< 3)) d ⋆ F') m := by
  dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; dsimp only [LkObjPayload.atPtr] at hm
  have hlen8 : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 d
  have happ := eq_append_At (p + BitVec.ofNat 64 (8 + objs.length * 8))
    (scalarToBytes i64 d) tail (by rw [hlen8]; exact hfit)
  have haddr : p + BitVec.ofNat 64 (8 + objs.length * 8) =
      p + 8#64 + (o.hdr.other.setWidth 64 <<< 3) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    have hlt := o.hdr.other.isLt
    rw [← hno]; wnf; omega
  have hbytes : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (scalarToBytes i64 d ++ tail) =
      (cell64 (p + 8#64 + (o.hdr.other.setWidth 64 <<< 3)) d ⋆
       bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) + 8#64) tail) := by
    unfold bytes cell64
    rw [happ, hlen8, haddr]
    rfl
  rw [hbytes] at hm
  exact ⟨array64 (p + 8#64) objs ⋆
    bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) + 8#64) tail ⋆
    region (p + BitVec.ofNat 64 (8 + objs.length * 8 + (scalarToBytes i64 d ++ tail).length))
      (o.cap - (8 + objs.length * 8 + (scalarToBytes i64 d ++ tail).length)) ⋆ F,
    by framecalc using hm⟩

theorem lkExprData_step_of_obj {p : BitVec 64} {o : LkHeapObj}
    {objs : List (BitVec 64)} {d : BitVec 64} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hpay : o.pay = .ctor objs (scalarToBytes i64 d ++ tail))
    (hno : o.hdr.other.toNat = objs.length)
    (hfit : 8 + tail.length ≤ 2 ^ 64)
    (hm : (o.atPtr p ⋆ F) m) (hQ : Q (d, ()) m) :
    lkExprDataSpec (p, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨F', hF'⟩ := lkHeapObj_ctor_u64_prefix_sep hpay hno hfit hm
  exact ⟨o.hdr, d, F', hF', hQ⟩

theorem lkCtorGet_step_of_obj {p : BitVec 64} {o : LkHeapObj}
    {objs : List (BitVec 64)} {sc : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {i : BitVec 32} (hi : i.toNat < objs.length) {Q : Post [i64]}
    (hpay : o.pay = .ctor objs sc) (hm : (o.atPtr p ⋆ F) m)
    (hQ : Q (objs[i.toNat]'hi, ()) m) :
    lkCtorGetSpec (p, i, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨F', hF'⟩ := lkHeapObj_ctor_field_sep hpay hm i.toNat hi
  have haddr : p + 8#64 + (i.setWidth 64 <<< 3) = p + 8#64 + BitVec.ofNat 64 (i.toNat * 8) := by
    congr 1; apply BitVec.eq_of_toNat_eq; have := i.isLt; wnf; omega
  rw [← haddr] at hF'
  exact ⟨objs[i.toNat]'hi, F', hF', hQ⟩

theorem hdr_toWord_fields_nat (hdr : LeanObjHdr) :
    (hdr.toWord >>> (56 : Nat)).setWidth 32 = hdr.tag.setWidth 32 ∧
    ((hdr.toWord >>> (48 : Nat)) &&& 255#64).setWidth 32 = hdr.other.setWidth 32 ∧
    ((hdr.toWord >>> (32 : Nat)) &&& 0xFFFF#64) = hdr.csSz.setWidth 64 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · unfold LeanObjHdr.toWord; apply BitVec.eq_of_toNat_eq; wnf; omega

theorem lkObjTag_step_of_obj {p : BitVec 64} {o : LkHeapObj}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hns : isTaggedScalar p = false)
    (hm : (o.atPtr p ⋆ F) m) (hQ : Q (o.hdr.tag.setWidth 32, ()) m) :
    lkObjTagSpec (p, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
  obtain ⟨F', hF'⟩ := lkHeapObj_hdr_sep hm
  exact ⟨o.hdr, F', hF', hQ⟩

/-! ## 2. `LkLevel` Structural Properties & DFS Stack Invariant -/

/-- Compound `LkLevel` constructors that expand onto the DFS post-order stack. -/
@[expose] def isCompoundLevel : LkLevel → Bool
  | .succ _ | .max _ _ | .imax _ _ => true
  | _ => false

theorem liveLevel_nonZero_extract {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) (hne1 : p ≠ 1#64) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (o : LkHeapObj) (objs : List (BitVec 64)),
      H p = some o ∧
      o.hdr.other.toNat = objs.length ∧
      o.pay = .ctor objs (scalarToBytes i64 u.data) ∧
      match u with
      | .zero => False
      | .succ a => o.hdr.tag.toNat = 1 ∧ ∃ ap, objs = [ap] ∧ LiveLevelIn H ap a
      | .max a b => o.hdr.tag.toNat = 2 ∧ ∃ ap bp, objs = [ap, bp] ∧
          LiveLevelIn H ap a ∧ LiveLevelIn H bp b
      | .imax a b => o.hdr.tag.toNat = 3 ∧ ∃ ap bp, objs = [ap, bp] ∧
          LiveLevelIn H ap a ∧ LiveLevelIn H bp b
      | .param nm => o.hdr.tag.toNat = 4 ∧ ∃ np, objs = [np] ∧ LiveNameIn H np nm
      | .mvar nm => o.hdr.tag.toNat = 5 ∧ ∃ np, objs = [np] ∧ LiveNameIn H np nm := by
  cases u with
  | zero => exact absurd h hne1
  | succ a =>
    rcases h with ⟨ap, hc, ha⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [ap], ho, hno, hpay, ht, ap, rfl, ha⟩
  | max a b =>
    rcases h with ⟨ap, bp, hc, ha, hb⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [ap, bp], ho, hno, hpay, ht, ap, bp, rfl, ha, hb⟩
  | imax a b =>
    rcases h with ⟨ap, bp, hc, ha, hb⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [ap, bp], ho, hno, hpay, ht, ap, bp, rfl, ha, hb⟩
  | param nm =>
    rcases h with ⟨np, hc, hnm⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [np], ho, hno, hpay, ht, np, rfl, hnm⟩
  | mvar nm =>
    rcases h with ⟨np, hc, hnm⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [np], ho, hno, hpay, ht, np, rfl, hnm⟩

/-- Total termination weight of a ghost level DFS stack `g : List (LkLevel × Bool)`. -/
@[expose] def lvlStkWeight : List (LkLevel × Bool) → Nat
  | [] => 0
  | (u, post) :: rest => lkDfsFrameWeight (lkLevelWeight u) post + lvlStkWeight rest

/-- Matching between physical 2-word stack array `elems` (first `g.length` pairs) and `g`. -/
@[expose] def LvlStkMatches (H : LkHeapMap) (elems : List (BitVec 64))
    (g : List (LkLevel × Bool)) : Prop :=
  g.length * 2 ≤ elems.length ∧
  ∀ (k : Nat) (hk : k < g.length),
    let cur := elems.getD (k * 2) 0#64
    let post := elems.getD (k * 2 + 1) 0#64
    let (u, isPost) := g[k]'hk
    LiveLevelIn H cur u ∧
    (if isPost then post = 1#64 ∧ isCompoundLevel u = true else post = 0#64)

private theorem list_getD_set_ne {α : Type} {xs : List α} {i j : Nat} {v d : α} (hne : j ≠ i) :
    (xs.set i v).getD j d = xs.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

private theorem list_getD_set_eq {α : Type} {xs : List α} {i : Nat} {v d : α} (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

theorem list_snoc_of_ne_nil_lt {α : Type} : ∀ {xs : List α}, xs ≠ [] →
    ∃ (init : List α) (last : α), xs = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: zs, _ => by
    obtain ⟨init, last, h⟩ := list_snoc_of_ne_nil_lt (xs := y :: zs) (by simp)
    exact ⟨x :: init, last, by simp [h]⟩

theorem lvlStkMatches_take_prefix {H : LkHeapMap} {oldVs newVs : List (BitVec 64)}
    {g : List (LkLevel × Bool)}
    (hm : LvlStkMatches H oldVs g)
    (hlen : g.length * 2 ≤ newVs.length)
    (hpref : newVs.take (g.length * 2) = oldVs.take (g.length * 2)) :
    LvlStkMatches H newVs g := by
  refine ⟨hlen, fun k hk => ?_⟩
  have hlt1 : k * 2 < g.length * 2 := by omega
  have hlt2 : k * 2 + 1 < g.length * 2 := by omega
  have hg1 : newVs.getD (k * 2) 0#64 = oldVs.getD (k * 2) 0#64 := by
    have h1 := congrArg (fun l => l.getD (k * 2) 0#64) hpref
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hlt1, ↓reduceIte] at h1
    exact h1
  have hg2 : newVs.getD (k * 2 + 1) 0#64 = oldVs.getD (k * 2 + 1) 0#64 := by
    have h2 := congrArg (fun l => l.getD (k * 2 + 1) 0#64) hpref
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hlt2, ↓reduceIte] at h2
    exact h2
  rw [hg1, hg2]; exact hm.2 k hk

theorem lvlStkMatches_push {H : LkHeapMap} {elems : List (BitVec 64)}
    {g : List (LkLevel × Bool)} {cur post : BitVec 64} {u : LkLevel} {isPost : Bool}
    (hm : LvlStkMatches H elems g)
    (hcap : (g.length + 1) * 2 ≤ elems.length)
    (hu : LiveLevelIn H cur u)
    (hp : if isPost then post = 1#64 ∧ isCompoundLevel u = true else post = 0#64) :
    LvlStkMatches H ((elems.set (g.length * 2) cur).set (g.length * 2 + 1) post)
      (g ++ [(u, isPost)]) := by
  refine ⟨by simp; omega, fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < g.length
  · rw [list_getD_set_ne (by omega), list_getD_set_ne (by omega),
        list_getD_set_ne (by omega), list_getD_set_ne (by omega),
        List.getElem_append_left hlt]
    exact hm.2 k hlt
  · have hkEq : k = g.length := by omega
    subst hkEq
    rw [list_getD_set_ne (by omega), list_getD_set_eq (by omega),
        list_getD_set_eq (by simp; omega), List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hu, hp⟩

theorem lvlStkWeight_append (a b : List (LkLevel × Bool)) :
    lvlStkWeight (a ++ b) = lvlStkWeight a + lvlStkWeight b := by
  induction a with
  | nil => simp [lvlStkWeight]
  | cons x xs ih =>
    rcases x with ⟨u, p⟩; simp only [List.cons_append, lvlStkWeight, ih]; omega

theorem lvlStkMatches_pop {H : LkHeapMap} {elems : List (BitVec 64)}
    {g : List (LkLevel × Bool)} (hne : g ≠ []) (hm : LvlStkMatches H elems g) :
    ∃ (gInit : List (LkLevel × Bool)) (u : LkLevel) (isPost : Bool),
      g = gInit ++ [(u, isPost)] ∧
      gInit.length = g.length - 1 ∧
      LvlStkMatches H elems gInit ∧
      LiveLevelIn H (elems.getD (gInit.length * 2) 0#64) u ∧
      (if isPost then elems.getD (gInit.length * 2 + 1) 0#64 = 1#64 ∧ isCompoundLevel u = true
       else elems.getD (gInit.length * 2 + 1) 0#64 = 0#64) ∧
      lvlStkWeight g = lvlStkWeight gInit + lkDfsFrameWeight (lkLevelWeight u) isPost := by
  obtain ⟨gInit, ⟨u, isPost⟩, hgEq⟩ := list_snoc_of_ne_nil_lt hne
  have hlenG : g.length = gInit.length + 1 := by rw [hgEq]; simp
  have hlenEl : g.length * 2 ≤ elems.length := hm.1
  have hltLast : gInit.length < g.length := by omega
  have hgetLast : g[gInit.length]'hltLast = (u, isPost) := by
    subst hgEq; rw [List.getElem_append_right (Nat.le_refl _)]; simp
  refine ⟨gInit, u, isPost, hgEq, by omega, ⟨by omega, fun k hk => ?_⟩, ?_, ?_, ?_⟩
  · have hk' : k < g.length := by omega
    have hge : g[k]'hk' = gInit[k]'hk := by
      subst hgEq; exact List.getElem_append_left hk
    have h := hm.2 k hk'; rwa [hge] at h
  · have h := hm.2 gInit.length hltLast; rw [hgetLast] at h; exact h.1
  · have h := hm.2 gInit.length hltLast; rw [hgetLast] at h; exact h.2
  · rw [hgEq, lvlStkWeight_append]; simp [lvlStkWeight]

/-! ## 3. Modular Sub-AST Slices & Real-C0 `lk_level_check_with_vis` Total-Safety WP -/

/-- Total-safety specification of `lk_level_check_with_vis(rt, pool, vis, l, 0#64)` over any live
level `LiveLevelIn H l uV` and live `LkLeafHmap` `vis`: preserves `H`, `addrs`, `liveBase`, `R`,
and `LkLeafHmap` well-formedness on `vis` across all early exits, OOMs, and stack reallocs! -/
@[expose] def lkLevelCheckWithVisSafeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, vis, l, lpsP, ()) m Q _ =>
    rt ≠ 0#64 ∧ vis ≠ 0#64 ∧ lpsP = 0#64 ∧
    ∃ (H : LkHeapMap) (addrs : List (BitVec 64)) (uV : LkLevel)
      (regs : List RegionEntry) (liveBase : AllocMap) (sVis : LkLeafHmap liveBase)
      (R : Mem 64 → Prop),
      (∀ p o, H p = some o → p ∈ addrs) ∧
      (∀ p o, H p = some o → LkObjCsSzWf o) ∧
      LiveLevelIn H l uV ∧
      (MultiHeapInv rt regs sVis.live ⋆ sVis.mem vis ⋆ lkHeapObjsMem H addrs ⋆ R) m ∧
      ∀ (res : BitVec 64) (regs' : List RegionEntry) (sVis' : LkLeafHmap liveBase)
        (m' : Mem 64),
        (MultiHeapInv rt regs' sVis'.live ⋆ sVis'.mem vis ⋆ lkHeapObjsMem H addrs ⋆ R) m' →
        Q (res, ()) m'

theorem lkLevelCheckWithVisSafeSpec_mono : SpecMono lkLevelCheckWithVisSafeSpec := by
  rintro ⟨rt, pool, vis, l, lpsP, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨hrt, hvis, hlps, H, addrs, uV, regs, liveBase, sVis, R, hdom, hcs, hu, hm, hQ⟩ hi
  exact ⟨hrt, hvis, hlps, H, addrs, uV, regs, liveBase, sVis, R, hdom, hcs, hu, hm,
    fun res regs' sVis' m' hm' => hi _ _ (hQ res regs' sVis' m' hm')⟩

theorem lkLevelCheckWithVisSafeSpec_xfree : lkLevelCheckWithVisSafeSpec.XFree :=
  fun _ _ _ _ _ h => h

private abbrev LvlSafeInv (rt vis : BitVec 64) (H : LkHeapMap) (addrs : List (BitVec 64))
    (liveBase : AllocMap) (R : Mem 64 → Prop)
    (st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (LkLevel × Bool))
    (mL : Mem 64) : Prop :=
  let (cap, stk, top, _res, g) := st
  ∃ (regs : List RegionEntry) (scap : Nat) (elems : List (BitVec 64))
    (sVis : LkLeafHmap (AllocMap.insert liveBase stk scap)),
    stk ≠ 0#64 ∧ liveBase stk = none ∧
    16 ≤ cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧
    cap.toNat * 16 ≤ scap ∧ scap ≤ 2 ^ 64 ∧
    elems.length = cap.toNat * 2 ∧
    top.toNat = g.length ∧ g.length ≤ cap.toNat ∧
    LvlStkMatches H elems g ∧
    (MultiHeapInv rt regs sVis.live ⋆ sVis.mem vis ⋆
     array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
       (scap - elems.length * 8) ⋆
     lkHeapObjsMem H addrs ⋆ R) mL

private theorem lkLvlSafe_break_wp {Γ : Env} {rt vis cap stk res : BitVec 64}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {liveBase : AllocMap} {R : Mem 64 → Prop}
    {regs : List RegionEntry} {scap : Nat} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert liveBase stk scap)} {mL : Mem 64}
    {Q : Post [i64]}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hstkNe : stk ≠ 0#64) (hstkNone : liveBase stk = none)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2)
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem vis ⋆
      array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
        (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mL)
    (hQ : ∀ (res : BitVec 64) (regs' : List RegionEntry) (sVis' : LkLeafHmap liveBase)
      (m' : Mem 64),
      (MultiHeapInv rt regs' sVis'.live ⋆ sVis'.mem vis ⋆ lkHeapObjsMem H addrs ⋆ R) m' →
      Q (res, ()) m') :
    wp Γ Q (fun _ _ _ _ => False)
      (.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
        (Arg.var (t := i64) rt, Arg.var (t := i64) stk, ())
        fun _ => .ret (Arg.var (t := i64) res, ())) mL := by
  have hmReg : (MultiHeapInv rt regs sVis.live ⋆ region stk scap ⋆
      (sVis.mem vis ⋆ lkHeapObjsMem H addrs ⋆ R)) mL := by
    have h0 : (array64 stk elems ⋆
        region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
        (MultiHeapInv rt regs sVis.live ⋆ sVis.mem vis ⋆ lkHeapObjsMem H addrs ⋆ R)) mL := by
      framecalc using hmL
    have h1 := array64_slack_to_region (by omega) hscapFit h0
    framecalc using h1
  have hstkLive : sVis.live stk = some scap := by
    unfold LkLeafHmap.live
    by_cases he : sVis.entries = 0#64
    · rw [ite_eq_left he, AllocMap.insert_self]
    · rw [ite_eq_right he]
      have a7 := (sVis.nzWf he).2.2.2.2.2.2.1
      have hne : stk ≠ sVis.entries := fun heq => by
        rw [← heq, AllocMap.insert_self] at a7; cases a7
      rw [AllocMap.insert_ne _ hne, AllocMap.insert_self]
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs, sVis.live, sVis.mem vis ⋆ lkHeapObjsMem H addrs ⋆ R, ?_⟩
  rw [ite_eq_right hstkNe]
  refine ⟨scap, hstkLive, hmReg, fun regs' m' _ hm' => ?_⟩
  rw [sVis.dropInsert_live hstkNone] at hm'
  change (MultiHeapInv rt regs' sVis.dropInsert.live ⋆
    (sVis.dropInsert.mem vis ⋆ lkHeapObjsMem H addrs ⋆ R)) m' at hm'
  exact hQ res regs' sVis.dropInsert m' (by framecalc using hm')

private def kLetS {ts : List Ty} (v : Tup Val ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := ts') _ k => if h : ts' = ts then k (h ▸ v) else .hlt
  | _ => .hlt

private def kLoadS (v : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (t := t') _ k => if h : t' = i64 then k (h ▸ v) else .hlt
  | _ => .hlt

private def kCallS {bs : List Ty} (v : Tup Val bs) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call (bs := bs') _ _ k => if h : bs' = bs then k (h ▸ v) else .hlt
  | _ => .hlt

private def kJnzTS : Expr Val Cont [i64] → Expr Val Cont [i64] | .jnz _ t _ => t | _ => .hlt
private def kJnzES : Expr Val Cont [i64] → Expr Val Cont [i64] | .jnz _ _ e => e | _ => .hlt

private def kGrpES (J : Cont [i64, i64, i64, i64]) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) _ k => if h : s = [[i64, i64, i64, i64]] then k (h ▸ (J, ())) else .hlt
  | _ => .hlt

private def kGrpB0S (L : Cont [i64, i64, i64, i64]) (v : Tup Val [i64, i64, i64, i64]) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) bs _ =>
    if h : s = [[i64, i64, i64, i64]] then (h ▸ (bs (h ▸ (L, ())))).get .here v else .hlt
  | _ => .hlt

private def kSkipStoreS : Nat → Expr Val Cont [i64] → Expr Val Cont [i64]
  | 0, e => e
  | n + 1, .let_ (ts := ts') _ k =>
    if h : ts' = [i64] then kSkipStoreS n (k (h ▸ ((0#64 : BitVec 64), ()))) else .hlt
  | _ + 1, .store _ _ k => k
  | _ + 1, _ => .hlt

private def kSkipLoadS (v : BitVec 64) : Nat → Expr Val Cont [i64] → Expr Val Cont [i64]
  | 0, e => e
  | n + 1, .let_ (ts := ts') _ k =>
    if h : ts' = [i64] then kSkipLoadS v n (k (h ▸ ((0#64 : BitVec 64), ()))) else .hlt
  | _ + 1, .load (t := t') _ k => if h : t' = i64 then k (h ▸ v) else .hlt
  | _ + 1, _ => .hlt

private abbrev kFS (e : Expr Val Cont [i64]) := e |> kLetS (ts := [.bool]) (false, ()) |> kJnzES
private abbrev kTS (e : Expr Val Cont [i64]) := e |> kLetS (ts := [.bool]) (true, ()) |> kJnzTS
private abbrev kL0S (e : Expr Val Cont [i64]) := e |> kLetS (ts := [i64]) (0#64, ())

private def lvlSafeIterExpr (rt pool vis l : BitVec 64)
    (Jbrk L Jcont : Cont [i64, i64, i64, i64])
    (cap stk top cur post : BitVec 64) : Expr Val Cont [i64] :=
  lk_level_check_with_vis_body Val Cont (rt, pool, vis, l, 0#64, ())
  |> kFS |> kFS |> kFS |> kFS |> kL0S |> kFS
  |> kCallS (bs := [i64]) (0#64, ()) |> kFS
  |> kL0S |> kCallS (bs := [i64]) (0#64, ()) |> kFS
  |> kSkipStoreS 5 |> kSkipStoreS 5
  |> kGrpES Jbrk |> kGrpB0S L (cap, stk, top, 0#64, ())
  |> kTS |> kTS
  |> kLetS (ts := [i64]) (top - 1#64, ())
  |> kSkipLoadS cur 6 |> kSkipLoadS post 6
  |> kGrpES Jcont

private def lvlSafePostTrueExpr (rt pool vis l : BitVec 64)
    (Jbrk L Jcont : Cont [i64, i64, i64, i64]) (cap stk top cur : BitVec 64) :
    Expr Val Cont [i64] :=
  lvlSafeIterExpr rt pool vis l Jbrk L Jcont cap stk top cur 1#64 |> kFS

private def lvlSafeTagSplitExpr (rt pool vis l : BitVec 64)
    (Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i64] :=
  lvlSafeIterExpr rt pool vis l Jbrk L Jcont cap stk top cur 0#64
  |> kTS |> kFS |> kFS |> kL0S |> kFS
  |> kCallS (bs := [i64]) (0#64, ()) |> kFS
  |> kLoadS hdrW
  |> kL0S |> kLetS (ts := [i64]) ((hdrW >>> (32 : Nat)) &&& 0xFFFF#64, ())
  |> kL0S |> kL0S |> kLetS (ts := [i32]) (((hdrW >>> (48 : Nat)) &&& 255#64).setWidth 32, ())
  |> kL0S |> kLetS (ts := [i32]) ((hdrW >>> (56 : Nat)).setWidth 32, ())
  |> kFS |> kGrpES Jtag

private def lvlSafeTag4Expr (rt pool vis l : BitVec 64)
    (Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i64] :=
  lvlSafeTagSplitExpr rt pool vis l Jbrk L Jcont Jtag cap stk top cur hdrW |> kTS |> kFS |> kFS

private def lvlSafeTag123Expr (rt pool vis l : BitVec 64)
    (Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i64] :=
  lvlSafeTagSplitExpr rt pool vis l Jbrk L Jcont Jtag cap stk top cur hdrW |> kFS

/-- Helper 1 (`post = false`, `tag = 4` `Level.param`, `lparams = 0#64`). -/
private theorem lkLvlSafe_tag4_wp {Γ : Env} {Q : Post [i64]}
    {rt pool vis l cap stk top cur np : BitVec 64} {nm : LkName}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {liveBase : AllocMap} {R : Mem 64 → Prop}
    {regs : List RegionEntry} {scap : Nat} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert liveBase stk scap)} {o : LkHeapObj}
    {mL : Mem 64} {Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]}
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (ho : H cur = some o) (hdom : ∀ p o, H p = some o → p ∈ addrs)
    (hno : o.hdr.other.toNat = ([np] : List (BitVec 64)).length)
    (hpay : o.pay = .ctor [np] (scalarToBytes i64 (LkLevel.param nm).data))
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem vis ⋆
      array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
        (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mL)
    (hFail : ∀ (errR : BitVec 64) (regsE : List RegionEntry)
      (sVisE : LkLeafHmap (AllocMap.insert liveBase stk scap)) (mE : Mem 64),
      (MultiHeapInv rt regsE sVisE.live ⋆ sVisE.mem vis ⋆
       array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
         (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mE →
      Jbrk (cap, stk, top - 1#64, errR, ()) mE)
    (hDone : ∀ (regsC : List RegionEntry)
      (sVisC : LkLeafHmap (AllocMap.insert liveBase stk scap)) (mC : Mem 64),
      (MultiHeapInv rt regsC sVisC.live ⋆ sVisC.mem vis ⋆
       array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
         (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mC →
      Jtag (cap, stk, top - 1#64, 0#64, ()) mC) :
    wp Γ Q (fun _ _ _ _ => False)
      (lvlSafeTag4Expr rt pool vis l Jbrk L Jcont Jtag cap stk top cur o.hdr.toWord) mL := by
  dsimp only [lvlSafeTag4Expr, lvlSafeTagSplitExpr, lvlSafeIterExpr, kTS, kFS, kL0S,
    kSkipStoreS, kSkipLoadS, kJnzTS, kJnzES, kLetS, kLoadS, kCallS, kGrpES, kGrpB0S,
    lk_level_check_with_vis_body, Blocks.get]
  obtain ⟨Fo, hFo⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
    (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
  apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
  refine lkExprData_step_of_obj (tail := []) (by simpa using hpay) hno (by decide) hFo ?_
  by_cases hmv : (((LkLevel.param nm).data >>> (32 : Nat)) &&& 1#64) ≠ 0#64
  · sym => fsteps_nogrp; ftactic => exact hFail 4#64 regs sVis mL hmL
  · have hmv0 := Classical.not_not.mp hmv
    by_cases hhp : (((LkLevel.param nm).data >>> (33 : Nat)) &&& 1#64) = 0#64
    · sym => fsteps_nogrp; ftactic => exact hFail 6#64 regs sVis mL hmL
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine lkCtorGet_step_of_obj (i := 0#32) (by simp) hpay hFo ?_
        have hget0 : ([np] : List (BitVec 64))[(0#32 : BitVec 32).toNat] = np := rfl
        rw [hget0]
        by_cases hbad : np = 0#64 ∨ np = 2#64 ∨ np = 4#64 ∨ np = 6#64
        · rcases hbad with rfl | rfl | rfl | rfl <;>
            (sym => fsteps_nogrp; ftactic => exact hFail 6#64 regs sVis mL hmL)
        · have hn0 : np ≠ 0#64 := fun h => hbad (Or.inl h)
          have hn2 : np ≠ 2#64 := fun h => hbad (Or.inr (Or.inl h))
          have hn4 : np ≠ 4#64 := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
          have hn6 : np ≠ 6#64 := fun h => hbad (Or.inr (Or.inr (Or.inr h)))
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jlps, ⟨⟩⟩ ⟨hJlps, _⟩; sym => fsteps_nogrp; ftactic =>
            apply hJlps; sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
            refine lkLeafHmap_insert_step
              (R := array64 stk elems ⋆
                    region (stk + BitVec.ofNat 64 (elems.length * 8))
                      (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R)
              (by framecalc using hmL) fun ok regs' sVis' m' hm' => ?_
            by_cases hok : ok = 0#64
            · subst hok; sym => fsteps_nogrp; ftactic =>
                exact hFail 2#64 regs' sVis' m' (by framecalc using hm')
            · sym => fsteps_nogrp; ftactic =>
                exact hDone regs' sVis' m' (by framecalc using hm')

/-- Helper 2a (`post = false`, `tag = 1` `Level.succ`). -/
private theorem lkLvlSafe_tag1_wp {Γ : Env} {Q : Post [i64]}
    {rt pool vis l cap stk top cur ap : BitVec 64} {a : LkLevel}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {liveBase : AllocMap} {R : Mem 64 → Prop}
    {regs : List RegionEntry} {scap : Nat} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert liveBase stk scap)} {o : LkHeapObj}
    {gInit : List (LkLevel × Bool)} {mL : Mem 64}
    {Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hdom : ∀ p o, H p = some o → p ∈ addrs) (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hstkNe : stk ≠ 0#64) (hstkNone : liveBase stk = none)
    (hcapLo : 16 ≤ cap.toNat) (hcapHi : cap.toNat ≤ 0x01000000)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2) (htop1 : (top - 1#64).toNat = gInit.length)
    (hgLeCap : gInit.length + 1 ≤ cap.toNat) (hmatchInit : LvlStkMatches H elems gInit)
    (hcurLive : LiveLevelIn H cur (.succ a)) (haLive : LiveLevelIn H ap a)
    (ho : H cur = some o) (htag1 : o.hdr.tag.toNat = 1)
    (hno : o.hdr.other.toNat = ([ap] : List (BitVec 64)).length)
    (hpay : o.pay = .ctor [ap] (scalarToBytes i64 (LkLevel.succ a).data))
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem vis ⋆
      array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
        (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mL)
    (hFail : ∀ (errR : BitVec 64) (regsE : List RegionEntry) (scapE : Nat)
      (capE stkE : BitVec 64) (elemsE : List (BitVec 64))
      (sVisE : LkLeafHmap (AllocMap.insert liveBase stkE scapE)) (mE : Mem 64),
      stkE ≠ 0#64 → liveBase stkE = none →
      capE.toNat ≤ 0x01000000 → capE.toNat * 16 ≤ scapE → scapE ≤ 2 ^ 64 →
      elemsE.length = capE.toNat * 2 →
      (MultiHeapInv rt regsE sVisE.live ⋆ sVisE.mem vis ⋆
       array64 stkE elemsE ⋆ region (stkE + BitVec.ofNat 64 (elemsE.length * 8))
         (scapE - elemsE.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mE →
      Jbrk (capE, stkE, top - 1#64, errR, ()) mE)
    (hContPush : ∀ (capP stkP topP : BitVec 64) (gNew : List (LkLevel × Bool)) (mP : Mem 64),
      lvlStkWeight gNew < lvlStkWeight gInit + lkDfsFrameWeight (lkLevelWeight (.succ a)) false →
      LvlSafeInv rt vis H addrs liveBase R (capP, stkP, topP, 0#64, gNew) mP →
      Jtag (capP, stkP, topP, 0#64, ()) mP) :
    wp Γ Q (fun _ _ _ _ => False)
      (lvlSafeTag123Expr rt pool vis l Jbrk L Jcont Jtag cap stk top cur o.hdr.toWord) mL := by
  dsimp only [lvlSafeTag123Expr, lvlSafeTagSplitExpr, lvlSafeIterExpr, kTS, kFS, kL0S,
    kSkipStoreS, kSkipLoadS, kJnzTS, kJnzES, kLetS, kLoadS, kCallS, kGrpES, kGrpB0S,
    lk_level_check_with_vis_body, Blocks.get]
  obtain ⟨hfTag, hfOth, hfCs⟩ := hdr_toWord_fields_nat o.hdr
  have hcsW := (hcs cur o ho _ _ hpay).1
  have hscLen : (scalarToBytes i64 (LkLevel.succ a).data).length = 8 := scalarToBytes_length i64 _
  have ht1 : o.hdr.tag.setWidth 32 = 1#32 := by apply BitVec.eq_of_toNat_eq; wnf; omega
  have ho1 : o.hdr.other.setWidth 32 = 1#32 := by
    apply BitVec.eq_of_toNat_eq; simp at hno; wnf; omega
  have hcsOk : (((o.hdr.toWord >>> (32 : Nat)) &&& 0xFFFF#64).ult 24#64) = false := by
    rw [hfCs]; have := o.hdr.csSz.isLt; simp [BitVec.ult]; simp [hscLen] at hcsW; omega
  rw [ht1] at hfTag; rw [ho1] at hfOth
  let Jpush (p : BitVec 64 × BitVec 64) (mP : Mem 64) : Prop :=
    let (capP, stkP) := p
    ∃ (regsP : List RegionEntry) (scapP : Nat) (elemsP : List (BitVec 64))
      (sVisP : LkLeafHmap (AllocMap.insert liveBase stkP scapP)),
      stkP ≠ 0#64 ∧ liveBase stkP = none ∧
      16 ≤ capP.toNat ∧ capP.toNat ≤ 0x01000000 ∧
      capP.toNat * 16 ≤ scapP ∧ scapP ≤ 2 ^ 64 ∧
      elemsP.length = capP.toNat * 2 ∧ gInit.length + 3 ≤ capP.toNat ∧
      LvlStkMatches H elemsP gInit ∧
      (MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem vis ⋆
       array64 stkP elemsP ⋆ region (stkP + BitVec.ofNat 64 (elemsP.length * 8))
         (scapP - elemsP.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mP
  refine wp_join_group (fun _ mJ => mJ = mL) ?_ ?_
  · rintro _ ⟨⟩ mJ hmJ; subst mJ
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jw, ⟨⟩⟩ ⟨hJw, _⟩; sym => fsteps_nogrp; ftactic =>
      apply hJw; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jm, ⟨⟩⟩ ⟨hJm, _⟩; sym => fsteps_nogrp; ftactic =>
      apply hJm; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
      refine lkLeafHmap_insert_step
        (R := array64 stk elems ⋆
              region (stk + BitVec.ofNat 64 (elems.length * 8))
                (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R)
        (by framecalc using hmL) fun ok regs1 sVis1 m1 hm1 => ?_
      by_cases hok : ok = 0#64
      · subst hok; sym => fsteps_nogrp; ftactic =>
          exact hFail 2#64 regs1 scap cap stk elems sVis1 m1
            hstkNe hstkNone hcapHi hcapSc hscapFit helLen (by framecalc using hm1)
      · sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (fun xs mP => xs.2.2.1 = 0#64 ∧ Jpush (xs.1, xs.2.1) mP) ?_ ?_
        · rintro _ ⟨capP, stkP, resP, ⟨⟩⟩ mP ⟨rfl, regsP, scapP, elemsP, sVisP, h1, h2, h3, h4,
            h5, h6, h7, h8, h9, hmP⟩
          dsimp only at h1 h2 h3 h4 h5 h7 h8 hmP
          obtain ⟨Rp1, hp1, hcl1⟩ := array64_focus_pair_lt (idx := gInit.length)
            (by omega) (by omega) (by framecalc using hmP : (array64 stkP elemsP ⋆ _) mP)
          have ha0 : stkP + BitVec.ofNat 64 (gInit.length * 2 * 8) =
              stkP + ((top - 1#64) <<< (1 : BitVec 64)) * 8#64 := by
            rw [bv64_shl1_mul8_eq _ (by omega), htop1]
          have ha1 : stkP + BitVec.ofNat 64 ((gInit.length * 2 + 1) * 8) =
              stkP + (((top - 1#64) <<< (1 : BitVec 64)) + 1#64) * 8#64 := by
            rw [bv64_shl1_add1_mul8_eq _ (by omega), htop1]
          rw [ha0, ha1] at hp1; clear hmP
          sym => fsteps_nogrp; ftactic =>
            rename_i mP1 hmP1
            have hmP1' := hcl1 cur 1#64 mP1 (by rw [ha0, ha1]; framecalc using hmP1)
            clear hp1 hcl1 hmP1
            let elemsP1 := (elemsP.set (gInit.length * 2) cur).set (gInit.length * 2 + 1) 1#64
            have htopP1 : (top - 1#64 + 1#64).toNat = gInit.length + 1 := by
              rw [BitVec.toNat_add, htop1, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hmMatch1 : LvlStkMatches H elemsP1 (gInit ++ [(LkLevel.succ a, true)]) :=
              lvlStkMatches_push h9 (by omega) hcurLive ⟨rfl, rfl⟩
            obtain ⟨Fo1, hFo1⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
              (by framecalc using hmP1' : (lkHeapObjsMem H addrs ⋆ _) mP1)
            rintro ⟨_Jwo, ⟨⟩⟩ ⟨hJwo, _⟩; sym => fsteps_nogrp; ftactic =>
            apply hJwo; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine lkCtorGet_step_of_obj (i := 0#32) (by simp) hpay hFo1 ?_
            have hget0 : ([ap] : List (BitVec 64))[(0#32 : BitVec 32).toNat] = ap := rfl
            rw [hget0]
            obtain ⟨Rp2, hp2, hcl2⟩ := array64_focus_pair_lt (idx := gInit.length + 1)
              (by simp [elemsP1]; omega) (by omega)
              (by framecalc using hmP1' : (array64 stkP elemsP1 ⋆ _) mP1)
            have hb0 : stkP + BitVec.ofNat 64 ((gInit.length + 1) * 2 * 8) =
                stkP + ((top - 1#64 + 1#64) <<< (1 : BitVec 64)) * 8#64 := by
              rw [bv64_shl1_mul8_eq _ (by omega), htopP1]
            have hb1 : stkP + BitVec.ofNat 64 (((gInit.length + 1) * 2 + 1) * 8) =
                stkP + (((top - 1#64 + 1#64) <<< (1 : BitVec 64)) + 1#64) * 8#64 := by
              rw [bv64_shl1_add1_mul8_eq _ (by omega), htopP1]
            rw [hb0, hb1] at hp2; clear hmP1' hFo1
            sym => fsteps_nogrp; ftactic =>
              rename_i mP2 hmP2
              have hmP2' := hcl2 ap 0#64 mP2 (by rw [hb0, hb1]; framecalc using hmP2)
              clear hp2 hcl2 hmP2
              let elemsP2 := (elemsP1.set ((gInit.length + 1) * 2) ap).set
                ((gInit.length + 1) * 2 + 1) 0#64
              have hmMatch2 : LvlStkMatches H elemsP2
                  ((gInit ++ [(LkLevel.succ a, true)]) ++ [(a, false)]) := by
                have hlen1 : (gInit ++ [(LkLevel.succ a, true)]).length = gInit.length + 1 := by
                  simp
                simpa [elemsP2, hlen1] using lvlStkMatches_push (isPost := false) hmMatch1
                  (by simp [elemsP1]; omega) haLive rfl
              have htopP2 : (top - 1#64 + 1#64 + 1#64).toNat = gInit.length + 2 := by
                rw [BitVec.toNat_add, htopP1, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              exact hContPush capP stkP (top - 1#64 + 1#64 + 1#64)
                ((gInit ++ [(LkLevel.succ a, true)]) ++ [(a, false)]) mP2
                (by simp only [lvlStkWeight_append, lvlStkWeight, lkDfsFrameWeight,
                      lkLevelWeight, ↓reduceIte, Bool.false_eq_true]; omega)
                ⟨regsP, scapP, elemsP2, sVisP, h1, h2, h3, h4, h5, h6,
                 by simp [elemsP2, elemsP1, h7],
                 by rw [htopP2]; simp only [List.length_append, List.length_singleton],
                 by simp only [List.length_append, List.length_singleton]; omega,
                 hmMatch2, by
                   have heqL : elemsP2.length = elemsP.length := by simp [elemsP2, elemsP1]
                   rw [heqL]; framecalc using hmP2'⟩
        · intro Jp hJp
          clear hIns hGet hdom hcs hcurLive haLive ho htag1 hno hpay hmL hContPush
          have htopAdd3 : ((top - 1#64) + 3#64).toNat = gInit.length + 3 := by
            rw [BitVec.toNat_add, htop1, show (3#64 : BitVec 64).toNat = 3 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          by_cases hgrow : cap.toNat < gInit.length + 3
          · have hultG : cap.ult ((top - 1#64) + 3#64) = true := by
              simp [BitVec.ult, htopAdd3, hgrow]
            have hncapToNat : (cap <<< (1 : Nat)).toNat = cap.toNat * 2 := by wnf; omega
            have hncapGt : (cap <<< (1 : Nat)).ule cap = false := by
              simp only [BitVec.ule, hncapToNat]; exact decide_eq_false (by omega)
            by_cases hbig : 0x01000000 < (cap <<< (1 : Nat)).toNat
            · have hultB : (0x01000000#64 : BitVec 64).ult (cap <<< (1 : Nat)) = true := by
                simp only [BitVec.ult]; exact decide_eq_true (by change 0x01000000 < _; omega)
              sym => fsteps_nogrp; ftactic =>
                exact hFail 2#64 regs1 scap cap stk elems sVis1 m1
                  hstkNe hstkNone hcapHi hcapSc hscapFit helLen (by framecalc using hm1)
            · have hultB : (0x01000000#64 : BitVec 64).ult (cap <<< (1 : Nat)) = false := by
                simp only [BitVec.ult]; exact decide_eq_false (by change ¬ 0x01000000 < _; omega)
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
                have hshlEq : ((cap <<< (1 : Nat)) <<< (4 : Nat)) =
                    ((cap <<< (1 : Nat)) <<< (4 : BitVec 64)) := rfl
                rw [hshlEq]
                refine lkLeafStk_realloc_2word_step (keepPairs := gInit.length)
                  hstkNe hstkNone (by omega) (by omega) hcapSc hscapFit helLen (by omega)
                  (R := sVis1.mem vis ⋆ lkHeapObjsMem H addrs ⋆ R) (by framecalc using hm1)
                  (fun mF hmF => by
                    sym => fsteps_nogrp; ftactic =>
                      exact hFail 2#64 regs1 scap cap stk elems sVis1 mF
                        hstkNe hstkNone hcapHi hcapSc hscapFit helLen (by framecalc using hmF))
                  (fun np regs2 scap2 elems2 sVis2 m2 hnpNe hnpNone hsc2 hfit2
                      hel2 hpref2 hmem2 hm2 => by
                    sym => fsteps_nogrp; ftactic =>
                      exact ⟨rfl, regs2, scap2, elems2, sVis2, hnpNe, hnpNone,
                        by omega, by omega, hsc2, hfit2, hel2, by omega,
                        lvlStkMatches_take_prefix hmatchInit (by omega) hpref2,
                        by rw [hmem2 vis]; framecalc using hm2⟩)
          · have hultG : cap.ult ((top - 1#64) + 3#64) = false := by
              simp [BitVec.ult, htopAdd3, hgrow]
            sym => fsteps_nogrp; ftactic =>
              exact ⟨rfl, regs1, scap, elems, sVis1, hstkNe,
                hstkNone, hcapLo, hcapHi, hcapSc, hscapFit, helLen, by omega,
                hmatchInit, by framecalc using hm1⟩
  · intro Jin hJin
    clear hRealloc hIns hGet hdom hcs hstkNe hstkNone hcapLo hcapHi hcapSc hscapFit
      helLen htop1 hgLeCap hmatchInit hcurLive haLive ho htag1 hno hpay hmL hFail hContPush
      hcsW hscLen ho1 hcsOk hfOth hfCs
    sym => fsteps_nogrp; ftactic => exact rfl

/-- Helper 2b (`post = false`, `tag ∈ {2, 3}` `Level.max` / `Level.imax`). -/
private theorem lkLvlSafe_tag23_wp {Γ : Env} {Q : Post [i64]}
    {rt pool vis l cap stk top cur ap bp : BitVec 64} {curU a b : LkLevel}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {liveBase : AllocMap} {R : Mem 64 → Prop}
    {regs : List RegionEntry} {scap : Nat} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert liveBase stk scap)} {o : LkHeapObj}
    {gInit : List (LkLevel × Bool)} {mL : Mem 64}
    {Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hdom : ∀ p o, H p = some o → p ∈ addrs) (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hstkNe : stk ≠ 0#64) (hstkNone : liveBase stk = none)
    (hcapLo : 16 ≤ cap.toNat) (hcapHi : cap.toNat ≤ 0x01000000)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2) (htop1 : (top - 1#64).toNat = gInit.length)
    (hgLeCap : gInit.length + 1 ≤ cap.toNat) (hmatchInit : LvlStkMatches H elems gInit)
    (hcurLive : LiveLevelIn H cur curU) (haLive : LiveLevelIn H ap a)
    (hbLive : LiveLevelIn H bp b) (ho : H cur = some o)
    (hMI : curU = .max a b ∧ o.hdr.tag.toNat = 2 ∨ curU = .imax a b ∧ o.hdr.tag.toNat = 3)
    (hno : o.hdr.other.toNat = ([ap, bp] : List (BitVec 64)).length)
    (hpay : o.pay = .ctor [ap, bp] (scalarToBytes i64 curU.data))
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem vis ⋆
      array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
        (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mL)
    (hFail : ∀ (errR : BitVec 64) (regsE : List RegionEntry) (scapE : Nat)
      (capE stkE : BitVec 64) (elemsE : List (BitVec 64))
      (sVisE : LkLeafHmap (AllocMap.insert liveBase stkE scapE)) (mE : Mem 64),
      stkE ≠ 0#64 → liveBase stkE = none →
      capE.toNat ≤ 0x01000000 → capE.toNat * 16 ≤ scapE → scapE ≤ 2 ^ 64 →
      elemsE.length = capE.toNat * 2 →
      (MultiHeapInv rt regsE sVisE.live ⋆ sVisE.mem vis ⋆
       array64 stkE elemsE ⋆ region (stkE + BitVec.ofNat 64 (elemsE.length * 8))
         (scapE - elemsE.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mE →
      Jbrk (capE, stkE, top - 1#64, errR, ()) mE)
    (hContPush : ∀ (capP stkP topP : BitVec 64) (gNew : List (LkLevel × Bool)) (mP : Mem 64),
      lvlStkWeight gNew < lvlStkWeight gInit + lkDfsFrameWeight (lkLevelWeight curU) false →
      LvlSafeInv rt vis H addrs liveBase R (capP, stkP, topP, 0#64, gNew) mP →
      Jtag (capP, stkP, topP, 0#64, ()) mP) :
    wp Γ Q (fun _ _ _ _ => False)
      (lvlSafeTag123Expr rt pool vis l Jbrk L Jcont Jtag cap stk top cur o.hdr.toWord) mL := by
  dsimp only [lvlSafeTag123Expr, lvlSafeTagSplitExpr, lvlSafeIterExpr, kTS, kFS, kL0S,
    kSkipStoreS, kSkipLoadS, kJnzTS, kJnzES, kLetS, kLoadS, kCallS, kGrpES, kGrpB0S,
    lk_level_check_with_vis_body, Blocks.get]
  obtain ⟨hfTag, hfOth, hfCs⟩ := hdr_toWord_fields_nat o.hdr
  have hcsW := (hcs cur o ho _ _ hpay).1
  have hscLen : (scalarToBytes i64 curU.data).length = 8 := scalarToBytes_length i64 _
  have htag23 : o.hdr.tag.setWidth 32 = 2#32 ∨ o.hdr.tag.setWidth 32 = 3#32 := by
    rcases hMI with ⟨_, h2⟩ | ⟨_, h3⟩
    · exact Or.inl (by apply BitVec.eq_of_toNat_eq; wnf; omega)
    · exact Or.inr (by apply BitVec.eq_of_toNat_eq; wnf; omega)
  have hfTagNe1 : (o.hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 1#32 := by
    rw [hfTag]; rcases htag23 with h2 | h3
    · rw [h2]; decide
    · rw [h3]; decide
  have ho2 : o.hdr.other.setWidth 32 = 2#32 := by
    apply BitVec.eq_of_toNat_eq; simp at hno; wnf; omega
  have hcsOk : (((o.hdr.toWord >>> (32 : Nat)) &&& 0xFFFF#64).ult 32#64) = false := by
    rw [hfCs]; have := o.hdr.csSz.isLt; simp [BitVec.ult]; simp [hscLen] at hcsW; omega
  rw [ho2] at hfOth
  let Jpush (p : BitVec 64 × BitVec 64) (mP : Mem 64) : Prop :=
    let (capP, stkP) := p
    ∃ (regsP : List RegionEntry) (scapP : Nat) (elemsP : List (BitVec 64))
      (sVisP : LkLeafHmap (AllocMap.insert liveBase stkP scapP)),
      stkP ≠ 0#64 ∧ liveBase stkP = none ∧
      16 ≤ capP.toNat ∧ capP.toNat ≤ 0x01000000 ∧
      capP.toNat * 16 ≤ scapP ∧ scapP ≤ 2 ^ 64 ∧
      elemsP.length = capP.toNat * 2 ∧ gInit.length + 3 ≤ capP.toNat ∧
      LvlStkMatches H elemsP gInit ∧
      (MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem vis ⋆
       array64 stkP elemsP ⋆ region (stkP + BitVec.ofNat 64 (elemsP.length * 8))
         (scapP - elemsP.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mP
  refine wp_join_group (fun _ mJ => mJ = mL) ?_ ?_
  · rintro _ ⟨⟩ mJ hmJ; subst mJ
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jw, ⟨⟩⟩ ⟨hJw, _⟩; sym => fsteps_nogrp; ftactic =>
      apply hJw; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jm, ⟨⟩⟩ ⟨hJm, _⟩; sym => fsteps_nogrp; ftactic =>
      apply hJm; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
      refine lkLeafHmap_insert_step
        (R := array64 stk elems ⋆
              region (stk + BitVec.ofNat 64 (elems.length * 8))
                (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R)
        (by framecalc using hmL) fun ok regs1 sVis1 m1 hm1 => ?_
      by_cases hok : ok = 0#64
      · subst hok; sym => fsteps_nogrp; ftactic =>
          exact hFail 2#64 regs1 scap cap stk elems sVis1 m1
            hstkNe hstkNone hcapHi hcapSc hscapFit helLen (by framecalc using hm1)
      · sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (fun xs mP => xs.2.2.1 = 0#64 ∧ Jpush (xs.1, xs.2.1) mP) ?_ ?_
        · rintro _ ⟨capP, stkP, resP, ⟨⟩⟩ mP ⟨rfl, regsP, scapP, elemsP, sVisP, h1, h2, h3, h4,
            h5, h6, h7, h8, h9, hmP⟩
          dsimp only at h1 h2 h3 h4 h5 h7 h8 hmP
          obtain ⟨Rp1, hp1, hcl1⟩ := array64_focus_pair_lt (idx := gInit.length)
            (by omega) (by omega) (by framecalc using hmP : (array64 stkP elemsP ⋆ _) mP)
          have ha0 : stkP + BitVec.ofNat 64 (gInit.length * 2 * 8) =
              stkP + ((top - 1#64) <<< (1 : BitVec 64)) * 8#64 := by
            rw [bv64_shl1_mul8_eq _ (by omega), htop1]
          have ha1 : stkP + BitVec.ofNat 64 ((gInit.length * 2 + 1) * 8) =
              stkP + (((top - 1#64) <<< (1 : BitVec 64)) + 1#64) * 8#64 := by
            rw [bv64_shl1_add1_mul8_eq _ (by omega), htop1]
          rw [ha0, ha1] at hp1; clear hmP
          sym => fsteps_nogrp; ftactic =>
            rename_i mP1 hmP1
            have hmP1' := hcl1 cur 1#64 mP1 (by rw [ha0, ha1]; framecalc using hmP1)
            clear hp1 hcl1 hmP1
            let elemsP1 := (elemsP.set (gInit.length * 2) cur).set (gInit.length * 2 + 1) 1#64
            have htopP1 : (top - 1#64 + 1#64).toNat = gInit.length + 1 := by
              rw [BitVec.toNat_add, htop1, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hCompU : isCompoundLevel curU = true := by
              rcases hMI with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
            have hWtU : lkLevelWeight curU = 1 + lkLevelWeight a + lkLevelWeight b := by
              rcases hMI with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
            have hmMatch1 : LvlStkMatches H elemsP1 (gInit ++ [(curU, true)]) :=
              lvlStkMatches_push h9 (by omega) hcurLive ⟨rfl, hCompU⟩
            obtain ⟨Fo1, hFo1⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
              (by framecalc using hmP1' : (lkHeapObjsMem H addrs ⋆ _) mP1)
            rintro ⟨_Jwo, ⟨⟩⟩ ⟨hJwo, _⟩; sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine lkCtorGet_step_of_obj (i := 1#32) (by simp) hpay hFo1 ?_
            have hget1 : ([ap, bp] : List (BitVec 64))[(1#32 : BitVec 32).toNat] = bp := rfl
            rw [hget1]
            obtain ⟨Rp2, hp2, hcl2⟩ := array64_focus_pair_lt (idx := gInit.length + 1)
              (by simp [elemsP1]; omega) (by omega)
              (by framecalc using hmP1' : (array64 stkP elemsP1 ⋆ _) mP1)
            have hb0 : stkP + BitVec.ofNat 64 ((gInit.length + 1) * 2 * 8) =
                stkP + ((top - 1#64 + 1#64) <<< (1 : BitVec 64)) * 8#64 := by
              rw [bv64_shl1_mul8_eq _ (by omega), htopP1]
            have hb1 : stkP + BitVec.ofNat 64 (((gInit.length + 1) * 2 + 1) * 8) =
                stkP + (((top - 1#64 + 1#64) <<< (1 : BitVec 64)) + 1#64) * 8#64 := by
              rw [bv64_shl1_add1_mul8_eq _ (by omega), htopP1]
            rw [hb0, hb1] at hp2; clear hmP1' hFo1
            sym => fsteps_nogrp; ftactic =>
              rename_i mP2 hmP2
              have hmP2' := hcl2 bp 0#64 mP2 (by rw [hb0, hb1]; framecalc using hmP2)
              clear hp2 hcl2 hmP2
              let elemsP2 := (elemsP1.set ((gInit.length + 1) * 2) bp).set
                ((gInit.length + 1) * 2 + 1) 0#64
              have hmMatch2 : LvlStkMatches H elemsP2
                  ((gInit ++ [(curU, true)]) ++ [(b, false)]) := by
                have hlen1 : (gInit ++ [(curU, true)]).length = gInit.length + 1 := by simp
                simpa [elemsP2, hlen1] using lvlStkMatches_push (isPost := false) hmMatch1
                  (by simp [elemsP1]; omega) hbLive rfl
              obtain ⟨Fo2, hFo2⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
                (by framecalc using hmP2' : (lkHeapObjsMem H addrs ⋆ _) mP2)
              apply hJwo; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine lkCtorGet_step_of_obj (i := 0#32) (by simp) hpay hFo2 ?_
              have hget0 : ([ap, bp] : List (BitVec 64))[(0#32 : BitVec 32).toNat] = ap := rfl
              rw [hget0]
              have htopP2 : (top - 1#64 + 1#64 + 1#64).toNat = gInit.length + 2 := by
                rw [BitVec.toNat_add, htopP1, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              obtain ⟨Rp3, hp3, hcl3⟩ := array64_focus_pair_lt (idx := gInit.length + 2)
                (by simp [elemsP2, elemsP1]; omega) (by omega)
                (by framecalc using hmP2' : (array64 stkP elemsP2 ⋆ _) mP2)
              have hc0 : stkP + BitVec.ofNat 64 ((gInit.length + 2) * 2 * 8) =
                  stkP + ((top - 1#64 + 1#64 + 1#64) <<< (1 : BitVec 64)) * 8#64 := by
                rw [bv64_shl1_mul8_eq _ (by omega), htopP2]
              have hc1 : stkP + BitVec.ofNat 64 (((gInit.length + 2) * 2 + 1) * 8) =
                  stkP + (((top - 1#64 + 1#64 + 1#64) <<< (1 : BitVec 64)) + 1#64) * 8#64 := by
                rw [bv64_shl1_add1_mul8_eq _ (by omega), htopP2]
              rw [hc0, hc1] at hp3; clear hmP2' hFo2
              sym => fsteps_nogrp; ftactic =>
                rename_i mP3 hmP3
                have hmP3' := hcl3 ap 0#64 mP3 (by rw [hc0, hc1]; framecalc using hmP3)
                clear hp3 hcl3 hmP3
                let elemsP3 := (elemsP2.set ((gInit.length + 2) * 2) ap).set
                  ((gInit.length + 2) * 2 + 1) 0#64
                have hmMatch3 : LvlStkMatches H elemsP3
                    (((gInit ++ [(curU, true)]) ++ [(b, false)]) ++ [(a, false)]) := by
                  have hlen2 : ((gInit ++ [(curU, true)]) ++ [(b, false)]).length =
                      gInit.length + 2 := by simp
                  simpa [elemsP3, hlen2] using lvlStkMatches_push (isPost := false) hmMatch2
                    (by simp [elemsP2, elemsP1]; omega) haLive rfl
                have htopP3 : (top - 1#64 + 1#64 + 1#64 + 1#64).toNat = gInit.length + 3 := by
                  rw [BitVec.toNat_add, htopP2, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                exact hContPush capP stkP (top - 1#64 + 1#64 + 1#64 + 1#64)
                  (((gInit ++ [(curU, true)]) ++ [(b, false)]) ++ [(a, false)]) mP3
                  (by simp only [lvlStkWeight_append, lvlStkWeight, lkDfsFrameWeight, hWtU,
                        ↓reduceIte, Bool.false_eq_true]; omega)
                  ⟨regsP, scapP, elemsP3, sVisP, h1, h2, h3, h4, h5, h6,
                   by simp [elemsP3, elemsP2, elemsP1, h7],
                   by rw [htopP3]; simp only [List.length_append, List.length_singleton],
                   by simp only [List.length_append, List.length_singleton]; omega,
                   hmMatch3, by
                     have heqL : elemsP3.length = elemsP.length := by
                       simp [elemsP3, elemsP2, elemsP1]
                     rw [heqL]; framecalc using hmP3'⟩
        · intro Jp hJp
          clear hIns hGet hdom hcs hcurLive haLive hbLive ho hMI hno hpay hmL hContPush
          have htopAdd3 : ((top - 1#64) + 3#64).toNat = gInit.length + 3 := by
            rw [BitVec.toNat_add, htop1, show (3#64 : BitVec 64).toNat = 3 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          by_cases hgrow : cap.toNat < gInit.length + 3
          · have hultG : cap.ult ((top - 1#64) + 3#64) = true := by
              simp [BitVec.ult, htopAdd3, hgrow]
            have hncapToNat : (cap <<< (1 : Nat)).toNat = cap.toNat * 2 := by wnf; omega
            have hncapGt : (cap <<< (1 : Nat)).ule cap = false := by
              simp only [BitVec.ule, hncapToNat]; exact decide_eq_false (by omega)
            by_cases hbig : 0x01000000 < (cap <<< (1 : Nat)).toNat
            · have hultB : (0x01000000#64 : BitVec 64).ult (cap <<< (1 : Nat)) = true := by
                simp only [BitVec.ult]; exact decide_eq_true (by change 0x01000000 < _; omega)
              sym => fsteps_nogrp; ftactic =>
                exact hFail 2#64 regs1 scap cap stk elems sVis1 m1
                  hstkNe hstkNone hcapHi hcapSc hscapFit helLen (by framecalc using hm1)
            · have hultB : (0x01000000#64 : BitVec 64).ult (cap <<< (1 : Nat)) = false := by
                simp only [BitVec.ult]; exact decide_eq_false (by change ¬ 0x01000000 < _; omega)
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
                have hshlEq : ((cap <<< (1 : Nat)) <<< (4 : Nat)) =
                    ((cap <<< (1 : Nat)) <<< (4 : BitVec 64)) := rfl
                rw [hshlEq]
                refine lkLeafStk_realloc_2word_step (keepPairs := gInit.length)
                  hstkNe hstkNone (by omega) (by omega) hcapSc hscapFit helLen (by omega)
                  (R := sVis1.mem vis ⋆ lkHeapObjsMem H addrs ⋆ R) (by framecalc using hm1)
                  (fun mF hmF => by
                    sym => fsteps_nogrp; ftactic =>
                      exact hFail 2#64 regs1 scap cap stk elems sVis1 mF
                        hstkNe hstkNone hcapHi hcapSc hscapFit helLen (by framecalc using hmF))
                  (fun np regs2 scap2 elems2 sVis2 m2 hnpNe hnpNone hsc2 hfit2
                      hel2 hpref2 hmem2 hm2 => by
                    sym => fsteps_nogrp; ftactic =>
                      exact ⟨rfl, regs2, scap2, elems2, sVis2, hnpNe, hnpNone,
                        by omega, by omega, hsc2, hfit2, hel2, by omega,
                        lvlStkMatches_take_prefix hmatchInit (by omega) hpref2,
                        by rw [hmem2 vis]; framecalc using hm2⟩)
          · have hultG : cap.ult ((top - 1#64) + 3#64) = false := by
              simp [BitVec.ult, htopAdd3, hgrow]
            sym => fsteps_nogrp; ftactic =>
              exact ⟨rfl, regs1, scap, elems, sVis1, hstkNe,
                hstkNone, hcapLo, hcapHi, hcapSc, hscapFit, helLen, by omega,
                hmatchInit, by framecalc using hm1⟩
  · intro Jin hJin
    clear hRealloc hIns hGet hdom hcs hstkNe hstkNone hcapLo hcapHi hcapSc hscapFit
      helLen htop1 hgLeCap hmatchInit hcurLive haLive hbLive ho hMI hno hpay hmL hFail hContPush
      hcsW hscLen hfTagNe1 ho2 hcsOk hfOth hfCs
    rcases htag23 with ht | ht <;> (rw [ht] at hfTag; sym => fsteps_nogrp; ftactic => exact rfl)

/-- Helper 3 (`post = true` branch of `lk_level_check_with_vis`). -/
private theorem lkLvlSafe_post_true_wp {Γ : Env} {Q : Post [i64]}
    {rt pool vis l cap stk top cur : BitVec 64} {curU : LkLevel}
    {H : LkHeapMap} {addrs : List (BitVec 64)} {liveBase : AllocMap} {R : Mem 64 → Prop}
    {regs : List RegionEntry} {scap : Nat} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert liveBase stk scap)} {mL : Mem 64}
    {Jbrk L Jcont : Cont [i64, i64, i64, i64]}
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hdom : ∀ p o, H p = some o → p ∈ addrs)
    (hcurLive : LiveLevelIn H cur curU) (hcomp : isCompoundLevel curU = true)
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem vis ⋆
      array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
        (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mL)
    (hFail : ∀ (errR : BitVec 64) (regsE : List RegionEntry)
      (sVisE : LkLeafHmap (AllocMap.insert liveBase stk scap)) (mE : Mem 64),
      (MultiHeapInv rt regsE sVisE.live ⋆ sVisE.mem vis ⋆
       array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
         (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mE →
      Jbrk (cap, stk, top - 1#64, errR, ()) mE)
    (hDone : ∀ (regsC : List RegionEntry)
      (sVisC : LkLeafHmap (AllocMap.insert liveBase stk scap)) (mC : Mem 64),
      (MultiHeapInv rt regsC sVisC.live ⋆ sVisC.mem vis ⋆
       array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
         (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mC →
      Jcont (cap, stk, top - 1#64, 0#64, ()) mC) :
    wp Γ Q (fun _ _ _ _ => False)
      (lvlSafePostTrueExpr rt pool vis l Jbrk L Jcont cap stk top cur) mL := by
  dsimp only [lvlSafePostTrueExpr, lvlSafeIterExpr, kTS, kFS, kL0S, kSkipStoreS, kSkipLoadS,
    kJnzTS, kJnzES, kLetS, kLoadS, kCallS, kGrpES, kGrpB0S,
    lk_level_check_with_vis_body, Blocks.get]
  have hcur1 : cur ≠ 1#64 := by
    cases curU with
    | zero | param _ | mvar _ => simp [isCompoundLevel] at hcomp
    | succ _ =>
      rcases hcurLive with ⟨_, hc, _⟩
      exact fun h => by rw [h] at hc; exact absurd hc.2.1 (by decide)
    | max _ _ | imax _ _ =>
      rcases hcurLive with ⟨_, _, hc, _⟩
      exact fun h => by rw [h] at hc; exact absurd hc.2.1 (by decide)
  obtain ⟨_, hcurns, o, objs, ho, hno, hpay, hmatchU⟩ := liveLevel_nonZero_extract hcurLive hcur1
  obtain ⟨Fo, hFo⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
    (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine lkObjTag_step_of_obj hcurns hFo ?_
  apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
  refine lkExprData_step_of_obj (tail := []) (by simpa using hpay) hno (by decide) hFo ?_
  by_cases hmv : ((curU.data >>> (32 : Nat)) &&& 1#64) ≠ 0#64
  · sym => fsteps_nogrp; ftactic => exact hFail 4#64 regs sVis mL hmL
  · have hmv0 := Classical.not_not.mp hmv
    have hObjs0 : 0 < objs.length := by
      cases curU with
      | zero | param _ | mvar _ => simp [isCompoundLevel] at hcomp
      | succ _ => rcases hmatchU with ⟨_, _, rfl, _⟩; simp
      | max _ _ | imax _ _ => rcases hmatchU with ⟨_, _, _, rfl, _, _⟩; simp
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine lkCtorGet_step_of_obj (i := 0#32) hObjs0 hpay hFo ?_
      refine wp_join_group (fun p mJ => p.1 = 0#64 ∧ mJ = mL) ?_ ?_
      · rintro _ ⟨res0, ehp0, ⟨⟩⟩ mJ ⟨rfl, hmJ⟩; subst mJ; try dsimp only [Blocks.get]
        refine wp_join_group (fun p mJ2 => p.1 = 0#64 ∧ mJ2 = mL) ?_ ?_
        · rintro _ ⟨res1, ehp1, ⟨⟩⟩ mJ2 ⟨rfl, hmJ2⟩; subst mJ2; try dsimp only [Blocks.get]
          by_cases he : ((curU.data >>> (33 : Nat)) &&& 1#64).setWidth 32 ≠ ehp1
          · sym => fsteps_nogrp; ftactic => exact hFail 6#64 regs sVis mL hmL
          · have heEq := Classical.not_not.mp he
            by_cases hehp : ehp1 ≠ 0#32
            · sym => fsteps_nogrp; ftactic =>
                rintro ⟨_Jb, ⟨⟩⟩ ⟨hJb, _⟩; sym => fsteps_nogrp; ftactic =>
                apply hJb; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                refine lkLeafHmap_insert_step
                  (R := array64 stk elems ⋆
                        region (stk + BitVec.ofNat 64 (elems.length * 8))
                          (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R)
                  (by framecalc using hmL) fun ok regs' sVis' m' hm' => ?_
                by_cases hok : ok = 0#64
                · subst hok; sym => fsteps_nogrp; ftactic =>
                    exact hFail 2#64 regs' sVis' m' (by framecalc using hm')
                · sym => fsteps_nogrp; ftactic =>
                    exact hDone regs' sVis' m' (by framecalc using hm')
            · have hehp0 : ehp1 = 0#32 := Classical.not_not.mp hehp; subst hehp0
              sym => fsteps_nogrp; ftactic =>
                rintro ⟨_Jb, ⟨⟩⟩ ⟨hJb, _⟩; sym => fsteps_nogrp; ftactic =>
                apply hJb; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                refine lkLeafHmap_insert_step
                  (R := array64 stk elems ⋆
                        region (stk + BitVec.ofNat 64 (elems.length * 8))
                          (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R)
                  (by framecalc using hmL) fun ok regs' sVis' m' hm' => ?_
                by_cases hok : ok = 0#64
                · subst hok; sym => fsteps_nogrp; ftactic =>
                    exact hFail 2#64 regs' sVis' m' (by framecalc using hm')
                · sym => fsteps_nogrp; ftactic =>
                    exact hDone regs' sVis' m' (by framecalc using hm')
        · intro J1 hJ1
          cases curU with
          | zero | param _ | mvar _ => simp [isCompoundLevel] at hcomp
          | succ _ =>
            obtain ⟨ht1, _⟩ := hmatchU
            have ht1' : o.hdr.tag.setWidth 32 = 1#32 := by apply BitVec.eq_of_toNat_eq; wnf; omega
            rw [ht1']; sym => fsteps; ftactic => exact ⟨rfl, rfl⟩
          | max _ _ | imax _ _ =>
            have htag23 : o.hdr.tag.setWidth 32 = 2#32 ∨ o.hdr.tag.setWidth 32 = 3#32 := by
              rcases hmatchU with ⟨ht, _⟩
              first
              | exact Or.inl (by apply BitVec.eq_of_toNat_eq; wnf; omega)
              | exact Or.inr (by apply BitVec.eq_of_toNat_eq; wnf; omega)
            have hObjs1 : 1 < objs.length := by rcases hmatchU with ⟨_, _, _, rfl, _, _⟩; simp
            refine wp_join_group (fun _ m23 => m23 = mL) ?_ ?_
            · rintro _ ⟨⟩ m23 hm23; subst m23
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine lkCtorGet_step_of_obj (i := 1#32) hObjs1 hpay hFo ?_
              refine wp_join_group (fun p mC => p.1 = 0#64 ∧ mC = mL) ?_ ?_
              · rintro _ ⟨_, ehpC, ⟨⟩⟩ mC ⟨rfl, hmC⟩; subst mC
                sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
              · intro _Jch1 _hJch1
                by_cases hch1 : objs[(1#32 : BitVec 32).toNat]'hObjs1 = 1#64
                · rw [hch1]; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
                · sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
                    refine lkLeafHmap_get_or_step
                      (R := MultiHeapInv rt regs sVis.live ⋆ array64 stk elems ⋆
                            region (stk + BitVec.ofNat 64 (elems.length * 8))
                              (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R)
                      (by framecalc using hmL) fun v1 => ?_
                    by_cases hv1 : (v1 >>> (62 : Nat)) = 2#64
                    · by_cases hp1 : (v1 &&& 3#64) = 2#64
                      · sym => fsteps; ftactic => exact ⟨rfl, rfl⟩
                      · sym => fsteps; ftactic => exact ⟨rfl, rfl⟩
                    · sym => fsteps_nogrp; ftactic => exact hFail 6#64 regs sVis mL hmL
            · intro _Jt23 _hJt23
              rcases htag23 with ht | ht <;> (rw [ht]; sym => fsteps_nogrp; ftactic => exact rfl)
      · intro J0 hJ0
        by_cases hch0 : objs[(0#32 : BitVec 32).toNat]'hObjs0 = 1#64
        · rw [hch0]; sym => fsteps; ftactic => exact ⟨rfl, rfl⟩
        · sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
            refine lkLeafHmap_get_or_step
              (R := MultiHeapInv rt regs sVis.live ⋆ array64 stk elems ⋆
                    region (stk + BitVec.ofNat 64 (elems.length * 8))
                      (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R)
              (by framecalc using hmL) fun v0 => ?_
            by_cases hv0 : (v0 >>> (62 : Nat)) = 2#64
            · by_cases hp0 : (v0 &&& 3#64) = 2#64
              · sym => fsteps; ftactic => exact ⟨rfl, rfl⟩
              · sym => fsteps; ftactic => exact ⟨rfl, rfl⟩
            · sym => fsteps_nogrp; ftactic => exact hFail 6#64 regs sVis mL hmL

theorem lk_level_check_with_vis_safe_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec) :
    ∀ xs m Q, lkLevelCheckWithVisSafeSpec xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_level_check_with_vis.body xs m Q (fun _ _ _ _ => False) := by
  rintro ⟨rt, pool, vis, l, lpsP, ⟨⟩⟩ m Q
    ⟨hrt0, hvis0, rfl, H, addrs, uV, regs0, liveBase, sVis0, R, hdom, hcs, huV, hm0, hQ⟩
  dsimp [lk_level_check_with_vis]; unfold Func.wp lk_level_check_with_vis_body
  by_cases hl1 : l = 1#64
  · subst hl1; have hq := hQ 0#64 regs0 sVis0 m hm0; clear hQ; sym => fsteps
  obtain ⟨hl0, hlns, _, _, _, _, _, _⟩ := liveLevel_nonZero_extract huV hl1
  have hland : (l &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq l).mp hlns
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
    refine lkLeafHmap_get_or_step
      (R := MultiHeapInv rt regs0 sVis0.live ⋆ lkHeapObjsMem H addrs ⋆ R)
      (by framecalc using hm0) fun c0 => ?_
    by_cases hc0 : c0 = 0#64
    · subst hc0; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
      refine ⟨regs0, sVis0.live, sVis0.mem vis ⋆ lkHeapObjsMem H addrs ⋆ R,
        by framecalc using hm0, fun sraw m1 hres => ?_⟩
      rcases hres with ⟨rfl, _, hm1⟩ |
          ⟨regs1, scap1, _, hsNe, _, hsLe, _, _, _, hsLt64, hsNone, hm1⟩
      · have hq := hQ 2#64 regs0 sVis0 m1 (by framecalc using hm1); clear hQ; sym => fsteps
      change 256 ≤ scap1 at hsLe
      have hfit1 : scap1 ≤ 2 ^ 64 := by omega
      have hsNoneBase : liveBase sraw = none := by
        unfold LkLeafHmap.live at hsNone
        by_cases he : sVis0.entries = 0#64
        · rwa [ite_eq_left he] at hsNone
        · rw [ite_eq_right he] at hsNone
          by_cases heq : sraw = sVis0.entries
          · subst heq; rw [AllocMap.insert_self] at hsNone; cases hsNone
          · rwa [AllocMap.insert_ne _ heq] at hsNone
      obtain ⟨elems0, helLen0, hmArr0⟩ := region_split_array64_lt (p := sraw) (m := m1)
        (n := 32) (by omega) hfit1
        (R := MultiHeapInv rt regs1 (AllocMap.insert sVis0.live sraw scap1) ⋆
              sVis0.mem vis ⋆ lkHeapObjsMem H addrs ⋆ R) (by framecalc using hm1)
      let sVis1 : LkLeafHmap (AllocMap.insert liveBase sraw scap1) := sVis0.liftInsert hsNone
      have hlive1 : AllocMap.insert sVis0.live sraw scap1 = sVis1.live :=
        (sVis0.liftInsert_live hsNone).symm
      rw [hlive1] at hmArr0
      obtain ⟨Rp0, hpair0, hclose0⟩ := array64_focus_pair_lt (base := sraw) (vs := elems0)
        (idx := 0) (by omega) (by decide) (by framecalc using hmArr0 : (array64 sraw elems0 ⋆ _) m1)
      simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, BitVec.add_zero] at hpair0
      have hm1Save : True → _ := fun _ => hmArr0; clear hmArr0 hm1 hm0
      sym => fsteps_nogrp; ftactic =>
        rename_i m2 hm2
        have hmStk0 := hclose0 l 0#64 m2 (by
          simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, BitVec.add_zero]
          framecalc using hm2)
        clear hpair0 hclose0 hm2 hm1Save
        let elemsInit := (elems0.set 0 l).set 1 0#64
        have hmMatch0 : LvlStkMatches H elemsInit [(uV, false)] := by
          have h0 : LvlStkMatches H elems0 [] := ⟨by simp, fun _ hk => by cases hk⟩
          simpa [elemsInit] using
            lvlStkMatches_push (isPost := false) h0 (by simp [helLen0]) huV rfl
        rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩
        dsimp only [Blocks.get] at hJbrk
        refine wp_while_record_mem (ts := [i64, i64, i64, i64])
          (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (LkLevel × Bool))
          (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()))
          (fun st => if st.2.2.2.1 ≠ 0#64 then 0 else 1 + lvlStkWeight st.2.2.2.2)
          (LvlSafeInv rt vis H addrs liveBase R)
          (fun _L hL => hL (16#64, sraw, 1#64, 0#64, [(uV, false)]) m2
            ⟨regs1, scap1, elemsInit, sVis1, hsNe, hsNoneBase, by decide, by decide,
             by change 16 * 16 ≤ scap1; omega, hfit1, by simp [elemsInit, helLen0],
             by simp, by simp, hmMatch0, by
               have hlenE : elemsInit.length * 8 = 256 := by simp [elemsInit, helLen0]
               have hsm : sVis0.mem vis = sVis1.mem vis := rfl
               rw [hlenE]; have h32 : 32 * 8 = 256 := rfl; rw [h32, hsm] at hmStk0
               framecalc using hmStk0⟩)
          fun _L ⟨cap, stk, top, res, g⟩ mL
            ⟨regs, scap, elems, sVis, hstkNe, hstkNone, hcapLo, hcapHi,
             hcapSc, hscapFit, helLen, htopEq, hgleCap, hmatch, hmL⟩ ih => ?_
        dsimp only [Blocks.get]
        by_cases hExit : top = 0#64 ∨ res ≠ 0#64
        · have hExitWp := lkLvlSafe_break_wp (res := res) (Q := Q) hFree hstkNe hstkNone
            hcapSc hscapFit helLen hmL hQ
          rcases hExit with rfl | hne
          · sym => fsteps_nogrp; ftactic => exact hExitWp
          · by_cases ht0 : top = 0#64
            · subst ht0; sym => fsteps_nogrp; ftactic => exact hExitWp
            · have htp : 0 < top.toNat :=
                Nat.pos_of_ne_zero fun h => ht0 (BitVec.eq_of_toNat_eq h)
              have hult : BitVec.ult 0#64 top = true := by simp [BitVec.ult, htp]
              sym => fsteps_nogrp; ftactic => exact hExitWp
        · have htopNe : top ≠ 0#64 := fun h => hExit (Or.inl h)
          have hres0 : res = 0#64 := Classical.not_not.mp fun h => hExit (Or.inr h)
          subst hres0
          have hgNe : g ≠ [] := fun h =>
            htopNe (BitVec.eq_of_toNat_eq (by rw [h] at htopEq; simpa using htopEq))
          obtain ⟨gInit, curU, isPost, hgEq, hgInitLen, hmatchInit, hcurLive, hpostOk, hwtEq⟩ :=
            lvlStkMatches_pop hgNe hmatch
          have htopPos : 0 < top.toNat := by
            have : 0 < g.length := by rw [hgEq]; simp
            omega
          have hult : BitVec.ult 0#64 top = true := by simp [BitVec.ult, htopPos]
          have htop1 : (top - 1#64).toNat = gInit.length := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ top.toNat; omega)]
            change top.toNat - 1 = gInit.length; omega
          have hltPair : gInit.length * 2 + 1 < elems.length := by omega
          obtain ⟨Rpop, hpopPair, _⟩ := array64_focus_pair_lt (idx := gInit.length) hltPair
            (by omega) (by framecalc using hmL : (array64 stk elems ⋆ _) mL)
          have hcurAt : elems[gInit.length * 2]'(by omega) =
              elems.getD (gInit.length * 2) 0#64 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          have hpostAt : elems[gInit.length * 2 + 1]'hltPair =
              elems.getD (gInit.length * 2 + 1) 0#64 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltPair]; rfl
          rw [hcurAt, hpostAt] at hpopPair
          generalize hcurEqG : elems.getD (gInit.length * 2) 0#64 = cur at hpopPair hcurLive
          generalize hpostEqG : elems.getD (gInit.length * 2 + 1) 0#64 = post at hpopPair hpostOk
          rw [← htop1, ← bv64_shl1_mul8_eq (top - 1#64) (by omega),
              ← bv64_shl1_add1_mul8_eq (top - 1#64) (by omega)] at hpopPair
          have hFailJ := fun (errR : BitVec 64) (regsE : List RegionEntry) (scapE : Nat)
              (capE stkE : BitVec 64) (elemsE : List (BitVec 64))
              (sVisE : LkLeafHmap (AllocMap.insert liveBase stkE scapE)) (mE : Mem 64)
              (h1 : stkE ≠ 0#64) (h2 : liveBase stkE = none) (_h3 : capE.toNat ≤ 0x01000000)
              (h4 : capE.toNat * 16 ≤ scapE) (h5 : scapE ≤ 2 ^ 64)
              (h6 : elemsE.length = capE.toNat * 2)
              (hmE : (MultiHeapInv rt regsE sVisE.live ⋆ sVisE.mem vis ⋆
                array64 stkE elemsE ⋆ region (stkE + BitVec.ofNat 64 (elemsE.length * 8))
                  (scapE - elemsE.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mE) =>
            hJbrk (capE, stkE, top - 1#64, errR, ()) mE
              (lkLvlSafe_break_wp (res := errR) (Q := Q) hFree h1 h2 h4 h5 h6 hmE hQ)
          have hSaveL : True → _ := fun _ => hmL; clear hmL
          sym => fsteps_nogrp; ftactic =>
            have hmL := hSaveL trivial; clear hSaveL hpopPair
            rintro ⟨_Jcont, ⟨⟩⟩ ⟨hJcont, _⟩
            have hContPop := fun (regsC : List RegionEntry)
                (sVisC : LkLeafHmap (AllocMap.insert liveBase stk scap)) (mC : Mem 64)
                (hmC : (MultiHeapInv rt regsC sVisC.live ⋆ sVisC.mem vis ⋆
                  array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
                    (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R) mC) =>
              ih (cap, stk, top - 1#64, 0#64, gInit) mC
                (by simp only [not_true_eq_false, ↓reduceIte, hwtEq]
                    cases isPost <;> simp [lkDfsFrameWeight] <;>
                      have := lkLevelWeight_pos curU <;> omega)
                ⟨regsC, scap, elems, sVisC, hstkNe, hstkNone, hcapLo, hcapHi, hcapSc, hscapFit,
                 helLen, htop1, by omega, hmatchInit, hmC⟩
            cases isPost with
            | false =>
              subst hpostOk
              by_cases hcur1 : cur = 1#64
              · subst hcur1; sym => fsteps_nogrp; ftactic => exact hContPop regs sVis mL hmL
              · obtain ⟨hcur0, hcurns, o, objs, ho, hno, hpay, hmatchU⟩ :=
                  liveLevel_nonZero_extract hcurLive hcur1
                have hcurAnd : (cur &&& 1#64) = 0#64 :=
                  (isTaggedScalar_false_iff_and1_eq cur).mp hcurns
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
                  refine lkLeafHmap_get_or_step
                    (R := MultiHeapInv rt regs sVis.live ⋆ array64 stk elems ⋆
                          region (stk + BitVec.ofNat 64 (elems.length * 8))
                            (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R)
                    (by framecalc using hmL) fun cv => ?_
                  by_cases hcv : cv ≠ 0#64
                  · by_cases hcv2 : (cv >>> (62 : Nat)) = 2#64
                    · sym => fsteps_nogrp; ftactic => exact hContPop regs sVis mL hmL
                    · sym => fsteps_nogrp; ftactic =>
                        exact lkLvlSafe_break_wp (res := 6#64) (Q := Q) hFree hstkNe hstkNone
                          hcapSc hscapFit helLen hmL hQ
                  · have hcv0 : cv = 0#64 := Classical.not_not.mp hcv; subst hcv0
                    obtain ⟨Fo, hFo⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
                      (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
                    obtain ⟨Fhdr, hFhdr⟩ := lkHeapObj_hdr_sep hFo
                    have hCellHdr := leanObjHdr_to_cell64 hFhdr
                    obtain ⟨hfTag, hfOth, hfCs⟩ := hdr_toWord_fields_nat o.hdr
                    have hSaveObj : True → _ := fun _ => And.intro hmL hFo; clear hmL hFo hFhdr
                    cases curU with
                    | zero => exact False.elim hmatchU
                    | mvar nm =>
                      obtain ⟨htag5, _⟩ := hmatchU
                      have ht5 : o.hdr.tag.setWidth 32 = 5#32 := by
                        apply BitVec.eq_of_toNat_eq; wnf; omega
                      rw [ht5] at hfTag
                      sym => fsteps_nogrp; ftactic =>
                        have ⟨hmL, _⟩ := hSaveObj trivial; clear hSaveObj hCellHdr
                        exact lkLvlSafe_break_wp (res := 4#64) (Q := Q) hFree hstkNe hstkNone
                          hcapSc hscapFit helLen hmL hQ
                    | param nm =>
                      obtain ⟨htag4, np, rfl, _⟩ := hmatchU
                      have ht4 : o.hdr.tag.setWidth 32 = 4#32 := by
                        apply BitVec.eq_of_toNat_eq; wnf; omega
                      have ho1 : o.hdr.other.setWidth 32 = 1#32 := by
                        apply BitVec.eq_of_toNat_eq; simp at hno; wnf; omega
                      have hcsW := (hcs cur o ho _ _ hpay).1
                      have hscLen : (scalarToBytes i64 (LkLevel.param nm).data).length = 8 :=
                        scalarToBytes_length i64 _
                      have hcs24 : 24 ≤ o.hdr.csSz.toNat := by simp [hscLen] at hcsW; omega
                      rw [ht4] at hfTag; rw [ho1] at hfOth
                      have hcsNotLt : (((o.hdr.toWord >>> (32 : Nat)) &&& 0xFFFF#64).ult 24#64) =
                          false := by
                        rw [hfCs]; have := o.hdr.csSz.isLt; simp [BitVec.ult]; omega
                      sym => fsteps_nogrp; ftactic =>
                        have ⟨hmL, _⟩ := hSaveObj trivial; clear hSaveObj hCellHdr
                        rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩
                        sym => fsteps_nogrp; ftactic =>
                          have hSub := lkLvlSafe_tag4_wp (Q := Q) (rt := rt) (pool := pool)
                            (vis := vis) (l := l) (Jbrk := _Jbrk) (L := _L) (Jcont := _Jcont)
                            (Jtag := _Jtag) hIns hGet hData ho hdom hno hpay hmL
                            (fun e rE sE mE hmE => hFailJ e rE scap cap stk elems sE mE
                              hstkNe hstkNone hcapHi hcapSc hscapFit helLen hmE)
                            (fun rC sC mC hmC => hJtag (cap, stk, top - 1#64, 0#64, ()) mC
                              (hJcont _ mC (hContPop rC sC mC hmC)))
                          dsimp only [lvlSafeTag4Expr, lvlSafeTagSplitExpr, lvlSafeIterExpr,
                            kTS, kFS, kL0S, kSkipStoreS, kSkipLoadS, kJnzTS, kJnzES, kLetS,
                            kLoadS, kCallS, kGrpES, kGrpB0S,
                            lk_level_check_with_vis_body, Blocks.get] at hSub
                          exact hSub
                    | succ a =>
                      obtain ⟨ht1, ap, rfl, haLive⟩ := hmatchU
                      have hTagNe5 : (o.hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 5#32 := by
                        rw [hfTag]; intro heq
                        have h5 := congrArg BitVec.toNat heq; wnf at h5; omega
                      have hTagNe4 : (o.hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 4#32 := by
                        rw [hfTag]; intro heq
                        have h4 := congrArg BitVec.toNat heq; wnf at h4; omega
                      sym => fsteps_nogrp; ftactic =>
                        have ⟨hmL, _⟩ := hSaveObj trivial; clear hSaveObj hCellHdr
                        rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩
                        sym => fsteps_nogrp; ftactic =>
                          have hSub := lkLvlSafe_tag1_wp (Q := Q) (rt := rt) (pool := pool)
                            (vis := vis) (l := l) (Jbrk := _Jbrk) (L := _L) (Jcont := _Jcont)
                            (Jtag := _Jtag) hRealloc hIns hGet hdom hcs hstkNe hstkNone hcapLo
                            hcapHi hcapSc hscapFit helLen htop1 (by omega) hmatchInit hcurLive
                            haLive ho ht1 hno hpay hmL hFailJ
                            (fun capP stkP topP gNew mP hlt hInvP =>
                              hJtag (capP, stkP, topP, 0#64, ()) mP
                                (hJcont _ mP (ih (capP, stkP, topP, 0#64, gNew) mP
                                  (by simp only [not_true_eq_false, ↓reduceIte, hwtEq]; omega)
                                  hInvP)))
                          dsimp only [lvlSafeTag123Expr, lvlSafeTagSplitExpr, lvlSafeIterExpr,
                            kTS, kFS, kL0S, kSkipStoreS, kSkipLoadS, kJnzTS, kJnzES, kLetS,
                            kLoadS, kCallS, kGrpES, kGrpB0S,
                            lk_level_check_with_vis_body, Blocks.get] at hSub
                          exact hSub
                    | max a b =>
                      obtain ⟨ht2, ap, bp, rfl, haLive, hbLive⟩ := hmatchU
                      have hTagNe5 : (o.hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 5#32 := by
                        rw [hfTag]; intro heq
                        have h5 := congrArg BitVec.toNat heq; wnf at h5; omega
                      have hTagNe4 : (o.hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 4#32 := by
                        rw [hfTag]; intro heq
                        have h4 := congrArg BitVec.toNat heq; wnf at h4; omega
                      sym => fsteps_nogrp; ftactic =>
                        have ⟨hmL, _⟩ := hSaveObj trivial; clear hSaveObj hCellHdr
                        rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩
                        sym => fsteps_nogrp; ftactic =>
                          have hSub := lkLvlSafe_tag23_wp (Q := Q) (rt := rt) (pool := pool)
                            (vis := vis) (l := l) (Jbrk := _Jbrk) (L := _L) (Jcont := _Jcont)
                            (Jtag := _Jtag) hRealloc hIns hGet hdom hcs hstkNe hstkNone hcapLo
                            hcapHi hcapSc hscapFit helLen htop1 (by omega) hmatchInit hcurLive
                            haLive hbLive ho (Or.inl ⟨rfl, ht2⟩) hno hpay
                            hmL hFailJ (fun capP stkP topP gNew mP hlt hInvP =>
                              hJtag (capP, stkP, topP, 0#64, ()) mP
                                (hJcont _ mP (ih (capP, stkP, topP, 0#64, gNew) mP
                                  (by simp only [not_true_eq_false, ↓reduceIte, hwtEq]; omega)
                                  hInvP)))
                          dsimp only [lvlSafeTag123Expr, lvlSafeTagSplitExpr, lvlSafeIterExpr,
                            kTS, kFS, kL0S, kSkipStoreS, kSkipLoadS, kJnzTS, kJnzES, kLetS,
                            kLoadS, kCallS, kGrpES, kGrpB0S,
                            lk_level_check_with_vis_body, Blocks.get] at hSub
                          exact hSub
                    | imax a b =>
                      obtain ⟨ht3, ap, bp, rfl, haLive, hbLive⟩ := hmatchU
                      have hTagNe5 : (o.hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 5#32 := by
                        rw [hfTag]; intro heq
                        have h5 := congrArg BitVec.toNat heq; wnf at h5; omega
                      have hTagNe4 : (o.hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 4#32 := by
                        rw [hfTag]; intro heq
                        have h4 := congrArg BitVec.toNat heq; wnf at h4; omega
                      sym => fsteps_nogrp; ftactic =>
                        have ⟨hmL, _⟩ := hSaveObj trivial; clear hSaveObj hCellHdr
                        rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩
                        sym => fsteps_nogrp; ftactic =>
                          have hSub := lkLvlSafe_tag23_wp (Q := Q) (rt := rt) (pool := pool)
                            (vis := vis) (l := l) (Jbrk := _Jbrk) (L := _L) (Jcont := _Jcont)
                            (Jtag := _Jtag) hRealloc hIns hGet hdom hcs hstkNe hstkNone hcapLo
                            hcapHi hcapSc hscapFit helLen htop1 (by omega) hmatchInit hcurLive
                            haLive hbLive ho (Or.inr ⟨rfl, ht3⟩) hno hpay
                            hmL hFailJ (fun capP stkP topP gNew mP hlt hInvP =>
                              hJtag (capP, stkP, topP, 0#64, ()) mP
                                (hJcont _ mP (ih (capP, stkP, topP, 0#64, gNew) mP
                                  (by simp only [not_true_eq_false, ↓reduceIte, hwtEq]; omega)
                                  hInvP)))
                          dsimp only [lvlSafeTag123Expr, lvlSafeTagSplitExpr, lvlSafeIterExpr,
                            kTS, kFS, kL0S, kSkipStoreS, kSkipLoadS, kJnzTS, kJnzES, kLetS,
                            kLoadS, kCallS, kGrpES, kGrpB0S,
                            lk_level_check_with_vis_body, Blocks.get] at hSub
                          exact hSub
            | true =>
              obtain ⟨hpost1, hcomp⟩ := hpostOk; subst hpost1
              sym => fsteps_nogrp; ftactic =>
                have hSub := lkLvlSafe_post_true_wp (Q := Q) (rt := rt) (pool := pool)
                  (vis := vis) (l := l) (Jbrk := _Jbrk) (L := _L) (Jcont := _Jcont)
                  hGetOr hIns hTag hGet hData hdom hcurLive hcomp hmL
                  (fun e rE sE mE hmE => hFailJ e rE scap cap stk elems sE mE
                    hstkNe hstkNone hcapHi hcapSc hscapFit helLen hmE)
                  (fun rC sC mC hmC => hJcont _ mC (hContPop rC sC mC hmC))
                dsimp only [lvlSafePostTrueExpr, lvlSafeIterExpr, kTS, kFS, kL0S, kSkipStoreS,
                  kSkipLoadS, kJnzTS, kJnzES, kLetS, kLoadS, kCallS, kGrpES, kGrpB0S,
                  lk_level_check_with_vis_body, Blocks.get] at hSub
                exact hSub
    · have hq0 := hQ 0#64 regs0 sVis0 m hm0
      have hq6 := hQ 6#64 regs0 sVis0 m hm0
      clear hQ
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_Jret, ⟨⟩⟩ ⟨hJret, _⟩
        dsimp only [Blocks.get] at hJret
        by_cases h2 : (c0 >>> (62 : Nat)) = 2#64
        · sym => fsteps_nogrp; ftactic => exact hq0
        · sym => fsteps_nogrp; ftactic => exact hq6

/-- Lifts real compiled `lk_level_check_with_vis` (`lkLevelCheckWithVisSafeSpec`) directly into
`sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sfCanonΓL1_has_level_check_with_vis_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_check_with_vis" lkLevelCheckWithVisSafeSpec := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get, lk_expr_data] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_obj_tag" || f.name == "lk_ctor_get" || f.name == "lk_expr_data") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_name_eq") rfl
  have hL : List.Sublist [lk_list_head, lk_list_tail] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_list_head" || f.name == "lk_list_tail") rfl
  have hH : List.Sublist [lk_hmap_get_or, lk_hmap_insert] lkHashMap_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_hmap_get_or" || f.name == "lk_hmap_insert") rfl
  have hCore : List.Sublist
      [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get, lk_expr_data,
       lk_name_eq, lk_list_head, lk_list_tail, lk_hmap_get_or, lk_hmap_insert]
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts hM hO hN hL (List.nil_sublist _) hH (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hRt : List.Sublist [lk_level_check_with_vis] lkSfEnvLocalRt_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_level_check_with_vis") rfl
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_expr_data, lk_name_eq, lk_list_head, lk_list_tail, lk_hmap_get_or, lk_hmap_insert])
    (f := lk_level_check_with_vis)
    (by simpa [List.append_assoc] using lkCoreEnvRt_sub_rtCoreEnv_lt hCore hRt)
    (by t_kernel_rfl) lk_level_check_with_vis_wf (by t_kernel_rfl) (by t_kernel_rfl)
    lkLevelCheckWithVisSafeSpec_xfree (fun xs m Q hs =>
      lk_level_check_with_vis_safe_wp _ (sfCanonΓL1_has_mheap_malloc ro hnd)
        (sfCanonΓL1_has_mheap_realloc ro hnd) (sfCanonΓL1_has_mheap_free ro hnd)
        (sfCanonΓL1_has_hmap_get_or ro hnd) (sfCanonΓL1_has_hmap_insert_sem ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
        (sfCanonΓL1_has_expr_data ro hnd) xs m Q hs)

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 array64_focus_lt
#assert_std3 array64_focus_pair_lt
#assert_std3 bv64_shl1_mul8_eq
#assert_std3 bv64_shl1_add1_mul8_eq
#assert_std3 bv64_shl4_eq_mul16
#assert_std3 lkLeafStk_realloc_2word_step
#assert_std3 lkHeapObj_ctor_u64_prefix_sep
#assert_std3 lkExprData_step_of_obj
#assert_std3 lkCtorGet_step_of_obj
#assert_std3 hdr_toWord_fields_nat
#assert_std3 lkObjTag_step_of_obj
#assert_std3 isCompoundLevel
#assert_std3 liveLevel_nonZero_extract
#assert_std3 lvlStkWeight
#assert_std3 LvlStkMatches
#assert_std3 list_snoc_of_ne_nil_lt
#assert_std3 lvlStkMatches_take_prefix
#assert_std3 lvlStkMatches_push
#assert_std3 lvlStkWeight_append
#assert_std3 lvlStkMatches_pop
#assert_std3 lkLevelCheckWithVisSafeSpec
#assert_std3 lkLevelCheckWithVisSafeSpec_mono
#assert_std3 lkLevelCheckWithVisSafeSpec_xfree
#assert_std3 lk_level_check_with_vis_safe_wp
#assert_std3 sfCanonΓL1_has_level_check_with_vis_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeLvl
