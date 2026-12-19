/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpWitHeap
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Real Compiled C0 Recursor/Ctor/Quot Lifts, Closed Zero-Mock Env, & Non-Vacuity Witness
(`SingleFile/UnivAlgNatRecWpRec`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) completion of Wave-E3:

1. **Real Compiled C0 Lifts for the `3` Recursor / Ctor / Quot Targets (`H' = H`, `m' = m`)**:
   - `lk_tc_is_quot_name` (`lkAlg_isQuotName_live`, `sfu_isQuotName_ok`, full `↔` on `Quot`),
   - `lk_tc_is_constructor_app` (`lkAlg_isCtorApp_live`, `sfu_isCtorApp_ok`, sound + hit),
   - `lk_tc_get_rec_rule_for` (`lkAlg_getRecRuleFor_live`, `sfu_getRecRuleFor_ok`, sound + hit).
2. **Closed Zero-Mock Compiled Environment (`sfAlgNatRecCompiledEnv Ψ`) & Soundness**:
   - Extends `sfUnifiedCompiledEnv Ψ` with `23` real compiled C0 `Fn`s (`sfAlgNatRecExtraFns`),
     ALL proved `∈ lkSfFullMod.fns` (`sfAlgNatRecExtraFns_sub_lkSfFullMod`).
   - `sfAlgNatRecCompiledEnv_sound`: every call accepted by `sfAlgNatRecCompiledEnv Ψ` is backed
     by a real compiled `f.body` with `Func.wpRoInd` (`0` mocks, `0` `Env.override` shadowing!).
   - `SfAlgNatRecCalleeEnv` + `sfAlgNatRecCalleeEnv_compiled`: discharges ALL `7` target C0 specs
     (`lk_nat_succ`, `lk_expr_to_nat_val`, `lk_nat_lit_to_ctor`, `lk_reduce_nat_binop`,
     `lk_tc_get_rec_rule_for`, `lk_tc_is_constructor_app`, `lk_tc_is_quot_name`).
3. **Concrete `0`-Hypothesis Non-Vacuity Witness (`nv_algNatRec_all7_zero_hyp`)**:
   - Constructs a concrete `12`-object finite `Mem 64` with non-empty `lkenv` (real `.ctorInfo`
     for `"Quot.mk"`), `"Quot.mk"` name object, and non-empty `rv.rules = [rule0]` via the verified
     `c0MultiHeapMod` allocator (`0` hypotheses!), proves `SfUnifiedTcInvAt`, and fires ALL `7` real
     compiled C0 targets (including exact `p = 5#64` on `lk_nat_succ`, `SHL 1 (2^34)` overflow
     `res = 0#64 ∧ H' = H`, `0`-extra-hyp `sfuLe_natSucc_ok` & `sfuLe_reduceNatBinop_ok`, and
     positive hits `r = 1#32` / `r = 1#32` / `rP ≠ 0#64` on `Quot`, `CtorApp`, and `RecRuleFor`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.BigNum LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzDiv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzPow
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzBit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpWitHeap
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgNatRecWpRec leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers for Field-Read, Ctor-Kind, & List Traversal on `LkLiveHeapInv` -/

private theorem liveCtor_fieldGet0_r {rt : BitVec 64} {H : LkHeapMap} {p v0 : BitVec 64}
    {tag : Nat} {tl : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: tl) sc)
    (hQ : Q (v0, ()) m) : lkCps (lkFieldGetSpec 0) (p, ()) Q m := by
  obtain ⟨hdr, F, _, _, _, hm⟩ := liveCtor_sep hinv hc
  rw [array64_cons] at hm
  exact ⟨v0, _, by fperm hm, hQ⟩

private theorem liveCtor_fieldGet6_r {rt : BitVec 64} {H : LkHeapMap}
    {p v0 v1 v2 v3 v4 v5 v6 : BitVec 64} {tag : Nat} {sc : List UInt8} {m : Mem 64}
    {Q : Post [i64]} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [v0, v1, v2, v3, v4, v5, v6] sc)
    (hQ : Q (v6, ()) m) : lkCps (lkFieldGetSpec 6) (p, ()) Q m := by
  obtain ⟨hdr, F, _, _, _, hm⟩ := liveCtor_sep hinv hc
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
    array64_cons, array64_nil] at hm
  have ha : p + 8#64 + 8 + 8 + 8 + 8 + 8 + 8 = p + BitVec.ofNat 64 (8 + 6 * 8) := by
    simp only [BitVec.add_assoc]; rfl
  rw [ha] at hm
  exact ⟨v6, _, by fperm hm, hQ⟩

private theorem liveCtor_listHead_r {rt : BitVec 64} {H : LkHeapMap} {p h t : BitVec 64}
    {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p 1 [h, t] [])
    (hQ : Q (h, ()) m) : lkCps lkListHeadSpec (p, ()) Q m := by
  obtain ⟨hdr, F, _, _, _, hm⟩ := liveCtor_sep hinv hc
  rw [array64_cons, array64_cons, array64_nil] at hm
  exact ⟨h, _, by fperm hm, hQ⟩

private theorem liveCtor_listTail_r {rt : BitVec 64} {H : LkHeapMap} {p h t : BitVec 64}
    {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p 1 [h, t] [])
    (hQ : Q (t, ()) m) : lkCps lkListTailSpec (p, ()) Q m := by
  obtain ⟨hdr, F, _, _, _, hm⟩ := liveCtor_sep hinv hc
  rw [array64_cons, array64_cons, array64_nil, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm
  exact ⟨t, _, by fperm hm, hQ⟩

private theorem lkMkAppSpine_const_head_r {fnE : LkExpr} (hna : ∀ f a, fnE ≠ .app f a) :
    ∀ {args1 args2 : List LkExpr} {nm us},
      lkMkAppSpine fnE args1 = lkMkAppSpine (.const nm us) args2 → fnE = .const nm us := by
  have go : ∀ (r1 r2 : List LkExpr) {nm us},
      lkMkAppSpine fnE r1.reverse = lkMkAppSpine (.const nm us) r2.reverse →
      fnE = .const nm us := by
    intro r1
    induction r1 with
    | nil =>
      intro r2 nm us h
      cases r2 with
      | nil => exact h
      | cons b ys =>
        simp only [List.reverse_nil, List.reverse_cons, lkMkAppSpine, List.foldl_nil,
          List.foldl_append, List.foldl_cons] at h
        exact False.elim (hna _ _ h)
    | cons a xs ih =>
      intro r2 nm us h
      cases r2 with
      | nil =>
        simp only [List.reverse_nil, List.reverse_cons, lkMkAppSpine, List.foldl_nil,
          List.foldl_append, List.foldl_cons] at h
        cases h
      | cons b ys =>
        simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
          List.foldl_nil] at h
        injection h with hfn _; exact ih ys hfn
  intro args1 args2 nm us h
  exact go args1.reverse args2.reverse (by simpa using h)

private theorem bytes_u8_cons_r (p : BitVec 64) (b : UInt8) (rest : List UInt8)
    (h : rest.length + 1 ≤ 2 ^ 64) :
    bytes p (b :: rest) = (cell (t := i8) p b.toBitVec ⋆ bytes (p + 1#64) rest) := by
  have hc : cell (t := i8) p b.toBitVec = bytes p [b] := by
    rw [TypeChecker.EngineWpState.cell_i8_eq_bytes]; simp
  rw [show b :: rest = [b] ++ rest from rfl,
    bytes_append_split p [b] rest 1 rfl (by simpa using h), ← hc]

private theorem lkAlg_liveStr_eqU64Le_iff_r {rt : BitVec 64} {H : LkHeapMap}
    {s len w0 w1 : BitVec 64} {bs : List UInt8} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hs : LiveStrIn H s bs) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32, (r ≠ 0#32 ↔ lkBytesMatchU64Le bs len.toNat w0 w1) → Q (r, ()) m) :
    lkCps lkStrEqU64LeSpec (s, len, w0, w1, ()) Q m := by
  obtain ⟨hlt, F, hm⟩ := liveStrIn_to_lkStringMemAt hinv hs
  dsimp only [lkCps, lkStrEqU64LeSpec]
  refine ⟨BitVec.ofNat 64 (bs.length + 1), _, by fperm hm, ?_⟩; dsimp only
  have h1 : (BitVec.ofNat 64 (bs.length + 1)).toNat = bs.length + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h2 : (len + 1#64).toNat = len.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlen]
  by_cases hsz : BitVec.ofNat 64 (bs.length + 1) ≠ len + 1#64
  · rw [ite_eq_left hsz]
    exact hQ 0#32 ⟨fun h => absurd rfl h, fun hm0 => absurd (BitVec.eq_of_toNat_eq (by
      rw [h1, h2, hm0.1])) hsz⟩
  · rw [ite_eq_right hsz]
    have hblen : bs.length = len.toNat := by
      have htn := congrArg BitVec.toNat (Decidable.of_not_not hsz); omega
    suffices ∀ (i rem : Nat), i + rem = len.toNat →
        (∀ j (hj : j < i) (hjb : j < bs.length), (bs[j]'hjb).toBitVec.setWidth 32 =
          lkU64LeWant (BitVec.ofNat 64 j) w0 w1) →
        lkStrEqU64LeLoop s len w0 w1 i rem Q m from
      this 0 len.toNat (Nat.zero_add _) fun j hj _ => by omega
    intro i rem; induction rem generalizing i with
    | zero =>
      intro hir hprev; dsimp only [lkStrEqU64LeLoop]
      exact hQ 1#32 ⟨fun _ => ⟨hblen, fun j hj => hprev j (by omega) (by omega)⟩,
        fun _ => by decide⟩
    | succ r ih =>
      intro hir hprev; dsimp only [lkStrEqU64LeLoop]
      have hiB : i < bs.length := by omega
      have hsp : bs = bs.take i ++ (bs[i]'hiB :: bs.drop (i + 1)) := by
        rw [← List.drop_eq_getElem_cons hiB, List.take_append_drop]
      have hbi : (cell (t := i8) (s + 32#64 + BitVec.ofNat 64 i) (bs[i]'hiB).toBitVec ⋆
          (bytes (s + 32#64) (bs.take i) ⋆
           bytes (s + 32#64 + BitVec.ofNat 64 i + 1#64) (bs.drop (i + 1)) ⋆
           cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ F)) m := by
        have hm' : (bytes (s + 32#64) (bs.take i ++ (bs[i]'hiB :: bs.drop (i + 1))) ⋆
            (cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ F)) m := by
          rw [← hsp]; fperm hm
        have hlenSum : (bs.take i ++ (bs[i]'hiB :: bs.drop (i + 1))).length ≤ 2 ^ 64 := by
          rw [← hsp]; omega
        rw [bytes_append_split (s + 32#64) (bs.take i) (bs[i]'hiB :: bs.drop (i + 1)) i
            (List.length_take_of_le (by omega)) hlenSum,
          bytes_u8_cons_r _ _ _ (by simp; omega)] at hm'
        fperm hm'
      refine ⟨(bs[i]'hiB).toBitVec, _, hbi, ?_⟩; dsimp only
      by_cases hb : (bs[i]'hiB).toBitVec.setWidth 32 ≠ lkU64LeWant (BitVec.ofNat 64 i) w0 w1
      · rw [ite_eq_left hb]
        exact hQ 0#32 ⟨fun h => absurd rfl h, fun hm0 => absurd (hm0.2 i (by omega)) hb⟩
      · rw [ite_eq_right hb]
        refine ih (i + 1) (by omega) fun j hj hjb => ?_
        by_cases hji : j < i
        · exact hprev j hji hjb
        · have hjeq : j = i := by omega
          subst hjeq; exact Decidable.of_not_not hb

private theorem lkAlg_liveName_isStr1_iff_r {rt : BitVec 64} {H : LkHeapMap}
    {nm len w0 : BitVec 64} {n : LkName} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hn : LiveNameIn H nm n) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32,
      (r ≠ 0#32 ↔ ∃ bs, n = .str .anonymous bs ∧ lkBytesMatchU64Le bs len.toNat w0 0#64) →
      Q (r, ()) m) :
    lkCps lkNameIsStr1Spec (nm, len, w0, ()) Q m := by
  dsimp only [lkCps, lkNameIsStr1Spec]
  cases n with
  | anonymous =>
    rw [hn, ite_eq_left (by decide)]
    exact hQ 0#32 ⟨fun h => absurd rfl h, fun ⟨_, hc, _⟩ => by cases hc⟩
  | num _ _ =>
    rcases hn with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    exact liveCtor_objTag hinv hc (by decide)
      (by dsimp only; rw [ite_eq_left (by decide)]
          exact hQ 0#32 ⟨fun h => absurd rfl h, fun ⟨_, hc, _⟩ => by cases hc⟩)
  | str pre bs =>
    rcases hn with ⟨pp, sp, hc, hpre, hs⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    refine liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGet hinv hc (i := 0) (v := pp) (by simp) (by decide) rfl ?_; dsimp only
      cases pre with
      | anonymous =>
        rw [hpre, ite_eq_right (by decide)]
        refine liveCtor_ctorGet hinv hc (i := 1) (v := sp) (by simp) (by decide) rfl ?_; dsimp only
        exact lkAlg_liveStr_eqU64Le_iff_r hinv hs hlen fun r hr =>
          hQ r ⟨fun hr0 => ⟨bs, rfl, hr.mp hr0⟩,
            fun ⟨bs', heq, hm0⟩ => hr.mpr (by injection heq with _ h; subst h; exact hm0)⟩
      | str _ _ =>
        rcases hpre with ⟨_, _, hcp, _, _⟩
        rw [ite_eq_left (isTaggedScalar_false_and1 hcp.2.1)]
        exact hQ 0#32 ⟨(fun h => absurd rfl h), (fun ⟨_, hc, _⟩ => by cases hc)⟩
      | num _ _ =>
        rcases hpre with ⟨_, _, hcp, _, _⟩
        rw [ite_eq_left (isTaggedScalar_false_and1 hcp.2.1)]
        exact hQ 0#32 ⟨(fun h => absurd rfl h), (fun ⟨_, hc, _⟩ => by cases hc)⟩)

private theorem lkBytesMatchU64Le_quot_iff {bs : List UInt8} :
    lkBytesMatchU64Le bs 4 0x00000000746F7551#64 0#64 ↔ bs = "Quot".toUTF8.toList := by
  refine ⟨lkBytesMatchU64Le_quot, fun h => ?_⟩; subst h
  have hL : "Quot".toUTF8.toList = [0x51, 0x75, 0x6F, 0x74] := by
    rw [byteArray_toList_eq_data_toList]; decide
  rw [hL]; refine ⟨rfl, fun j hj => ?_⟩
  rcases j with _ | _ | _ | _ | k
  · dsimp only [List.getElem_cons_zero]; decide
  · dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide
  · dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide
  · dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide
  · omega

private theorem lkBytesMatchU64Le_mk_iff {bs : List UInt8} :
    lkBytesMatchU64Le bs 2 0x0000000000006B6D#64 0#64 ↔ bs = "mk".toUTF8.toList := by
  refine ⟨lkBytesMatchU64Le_mk, fun h => ?_⟩; subst h
  have hL : "mk".toUTF8.toList = [0x6D, 0x6B] := by
    rw [byteArray_toList_eq_data_toList]; decide
  rw [hL]; refine ⟨rfl, fun j hj => ?_⟩
  rcases j with _ | _ | k
  · dsimp only [List.getElem_cons_zero]; decide
  · dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide
  · omega

private theorem lkBytesMatchU64Le_lift_iff {bs : List UInt8} :
    lkBytesMatchU64Le bs 4 0x000000007466696C#64 0#64 ↔ bs = "lift".toUTF8.toList := by
  refine ⟨lkBytesMatchU64Le_lift, fun h => ?_⟩; subst h
  have hL : "lift".toUTF8.toList = [0x6C, 0x69, 0x66, 0x74] := by
    rw [byteArray_toList_eq_data_toList]; decide
  rw [hL]; refine ⟨rfl, fun j hj => ?_⟩
  rcases j with _ | _ | _ | _ | k
  · dsimp only [List.getElem_cons_zero]; decide
  · dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide
  · dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide
  · dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide
  · omega

private theorem lkBytesMatchU64Le_ind_iff {bs : List UInt8} :
    lkBytesMatchU64Le bs 3 0x0000000000646E69#64 0#64 ↔ bs = "ind".toUTF8.toList := by
  refine ⟨lkBytesMatchU64Le_ind, fun h => ?_⟩; subst h
  have hL : "ind".toUTF8.toList = [0x69, 0x6E, 0x64] := by
    rw [byteArray_toList_eq_data_toList]; decide
  rw [hL]; refine ⟨rfl, fun j hj => ?_⟩
  rcases j with _ | _ | _ | k
  · dsimp only [List.getElem_cons_zero]; decide
  · dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide
  · dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide
  · omega

private theorem liveCInfo_isCtor_r {rt : BitVec 64} {H : LkHeapMap} {ciP : BitVec 64}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciP ci)
    (hQ : ∀ r : BitVec 32, (r ≠ 0#32 → ∃ cv, ci = .ctorInfo cv) →
      ((∃ cv, ci = .ctorInfo cv) → r = 1#32) → Q (r, ()) m) :
    lkCps (lkCinfoIsKindSpec 6#32) (ciP, ()) Q m := by
  dsimp only [lkCps, lkCinfoIsKindSpec, lkRhIsTagSpec]
  cases ci with
  | ctorInfo cv =>
    rcases hci with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (by
      dsimp only; exact hQ 1#32 (fun _ => ⟨cv, rfl⟩) (fun _ => rfl))
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | recInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (by
      dsimp only; exact hQ 0#32 (fun h => absurd rfl h) (fun ⟨_, h⟩ => by cases h))

private theorem liveRecRuleLoop_r {rt pool fnNm : BitVec 64} {H : LkHeapMap} {fnN : LkName}
    {rvP : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzBoundWf H)
    (hFnUp : UpNameAt m fnNm fnN) :
    ∀ (rules : List LkRecursorRule) (rulesP : BitVec 64),
      LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty)
        rules rulesP →
      HeapReach H (fun p => p = rvP) rulesP →
      (∀ rP : BitVec 64,
        (rP ≠ 0#64 → ∃ rV : LkRecursorRule,
          LiveRecRuleIn H rP rV ∧ rV ∈ rules ∧
          HeapReach H (fun p => p = rvP) rP ∧ rV.ctor = fnN) →
        ((∃ rV ∈ rules, rV.ctor = fnN) → rP ≠ 0#64) →
        Q (rP, ()) m) →
      lkTcGetRecRuleLoop pool fnNm rules.length rulesP Q m
  | [], rulesP, hL, _, hQ => by
    subst hL
    exact ⟨by decide, hQ 0#64 (fun h => absurd rfl h) (fun ⟨_, h, _⟩ => by cases h)⟩
  | r0 :: rs, rulesP, ⟨rp, tp, hcCons, hr0, htl⟩, hReachCons, hQ => by
    have hEdgeH : TwoZoneEdge H LkPersistMap.empty rulesP rp := Or.inl ⟨_, _, _, hcCons, by simp⟩
    have hEdgeT : TwoZoneEdge H LkPersistMap.empty rulesP tp := Or.inl ⟨_, _, _, hcCons, by simp⟩
    have hReachR : HeapReach H (fun p => p = rvP) rp := TwoZoneReach.step hReachCons hEdgeH
    have hReachT : HeapReach H (fun p => p = rvP) tp := TwoZoneReach.step hReachCons hEdgeT
    refine ⟨isTaggedScalar_false_and1 hcCons.2.1, ?_⟩
    refine liveCtor_listHead_r hinv hcCons ?_
    rcases r0 with ⟨ctor0, nf0, rhs0⟩
    rcases hr0 with ⟨cp0, nfp0, rhp0, hcR0, hCtor0, hNf0, hRhs0⟩
    refine liveCtor_fieldGet0_r hinv hcR0 ?_
    refine ⟨ctor0, fnN, liveNameIn_to_upNameAt hinv hmpz hCtor0, hFnUp, ?_⟩
    dsimp only
    by_cases heq : ctor0 = fnN
    · rw [ite_eq_left heq, ite_eq_left (by decide)]
      exact hQ rp (fun _ =>
        ⟨⟨ctor0, nf0, rhs0⟩, ⟨cp0, nfp0, rhp0, hcR0, hCtor0, hNf0, hRhs0⟩,
         List.mem_cons_self, hReachR, heq⟩)
        (fun _ => hcR0.1)
    · rw [ite_eq_right heq, ite_eq_right (by decide)]
      refine liveCtor_listTail_r hinv hcCons ?_
      exact liveRecRuleLoop_r hinv hmpz hFnUp rs tp htl hReachT fun rP hrP hHit =>
        hQ rP (fun hr0 =>
          let ⟨rV, hLive, hMem, hR, hCt⟩ := hrP hr0
          ⟨rV, hLive, List.mem_cons_of_mem _ hMem, hR, hCt⟩)
          (fun ⟨rV, hMem, hCt⟩ => by
            rcases List.mem_cons.mp hMem with rfl | hTl
            · exact absurd hCt heq
            · exact hHit ⟨rV, hTl, hCt⟩)

private theorem lkEnvLiveMem_cap1_hit_r {rt pool envP nameP : BitVec 64} {H : LkHeapMap}
    {lkenv : LkEnv} {qnm : LkName} {ci : LkConstInfo} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hlimb : LkHeapMpzBoundWf H) (hnm : LiveNameIn H nameP qnm)
    (hEnv : (lkEnvLiveMem H envP lkenv ⋆ F) m)
    (hCap1 : ∃ Rc, (cell64 (envP + 8#64) 1#64 ⋆ Rc) m)
    (hFind : lkenv.find? qnm = some ci)
    (hQ : ∀ ciP, ciP ≠ 0#64 → LiveCInfoIn H ciP ci → Q (ciP, ()) m) :
    lkSfEnvFindLocalSpec (pool, envP, nameP, ()) m Q X := by
  dsimp only [lkSfEnvFindLocalSpec]
  obtain ⟨m1, m2, hu, hd, ⟨hEnvNe, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    _, _, hsl, hneEnt, _, hcomp, hm1⟩, hF⟩ := sep_iff.mp hEnv
  have hUpQ := liveNameIn_to_upNameAt hinv hlimb hnm
  rw [ite_eq_right (fun h => h.elim hEnvNe hUpQ.ne_zero)]
  have hm : ((lkEnvStructMem envP entries cap len tomb qi tl ⋆
      cell64 (envP + 40#64) ver ⋆ cell64 (envP + 48#64) 0#64 ⋆
      cell64 (envP + 56#64) upGen ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) ⋆ F) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF⟩
  unfold lkEnvStructMem at hm
  obtain ⟨Rc, hRc⟩ := hCap1
  have hcapEq : cap = 1#64 :=
    Option.some.inj ((loadVal_cell64 (by fperm hm)).symm.trans (loadVal_cell64 hRc))
  subst hcapEq
  have hEntNe : entries ≠ 0#64 := hneEnt (by decide)
  refine ⟨entries, 1#64, _, by fperm hm, ?_⟩
  rw [ite_eq_left ⟨by decide, hEntNe⟩]
  rw [ite_eq_right (by decide), lkEnvEntriesMem_eq_slots] at hm
  rcases slots with _ | ⟨ent, _ | _⟩ <;> try (simp at hsl)
  obtain ⟨ent', hmem', hst', hnm', hh', hci'⟩ := hcomp qnm ci hFind
  rw [List.mem_singleton] at hmem'; subst hmem'
  have hUpEnt := liveNameIn_to_upNameAt hinv hlimb hnm'
  have hMeta : LkEnvSlotsMeta m [lkEnvEntryToSlot ent'] (fun _ => some qnm) := by
    intro i hi _
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact ⟨qnm, rfl, hUpEnt.ne_zero, hUpEnt⟩
  refine ⟨[lkEnvEntryToSlot ent'], fun _ => some qnm, qnm, _, by decide, by decide, rfl,
    by fperm hm, hUpQ, hMeta, ?_⟩
  have hIdx0 : (qnm.hash &&& (1#64 - 1#64)) = 0#64 := by
    rw [show (1#64 : BitVec 64) - 1#64 = 0#64 by decide, BitVec.and_zero]
  have hfs : lkEnvFindSlot [lkEnvEntryToSlot ent'] (fun _ => some qnm) qnm.hash qnm (1#64 - 1#64)
      (qnm.hash &&& (1#64 - 1#64)) (1#64 : BitVec 64).toNat = some 0 := by
    rw [hIdx0]; simp [lkEnvFindSlot, lkEnvEntryToSlot, hst', hh']
  rw [hfs]
  have hciNe0 : ent'.cinfo ≠ 0#64 := by
    cases ci <;> exact hci'.choose_spec.1.1
  exact hQ ent'.cinfo hciNe0 hci'

public section

/-! ## 1. Real Compiled C0 Lifts for the `3` Recursor / Ctor / Quot Targets -/

/-- Live-heap lift of real compiled `lkTcIsQuotNameSpec` (`lk_tc_is_quot_name`, read-only,
full `↔` completeness on `Quot.mk`, `Quot.lift`, `Quot.ind`!). -/
theorem lkAlg_isQuotName_live {rt : BitVec 64} {H : LkHeapMap} {nm : BitVec 64} {nmN : LkName}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ r : BitVec 32,
      (r = 1#32 ↔ nmN = lkStrName2 "Quot" "mk") →
      (r = 2#32 ↔ nmN = lkStrName2 "Quot" "lift") →
      (r = 3#32 ↔ nmN = lkStrName2 "Quot" "ind") → Q (r, ()) m) :
    lkTcIsQuotNameSpec (nm, ()) m Q X := by
  dsimp only [lkTcIsQuotNameSpec]
  cases nmN with
  | anonymous =>
    rw [hnm, ite_eq_left (by decide)]
    exact hQ 0#32 ⟨(fun h => by cases h), (fun h => by cases h)⟩
      ⟨(fun h => by cases h), (fun h => by cases h)⟩
      ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | num _ _ =>
    rcases hnm with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    exact liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_left (by decide)]
      exact hQ 0#32 ⟨(fun h => by cases h), (fun h => by cases h)⟩
        ⟨(fun h => by cases h), (fun h => by cases h)⟩
        ⟨(fun h => by cases h), (fun h => by cases h)⟩)
  | str pre bs =>
    rcases hnm with ⟨pp, sp, hc, hpre, hs⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    refine liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGet hinv hc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
      refine lkAlg_liveName_isStr1_iff_r hinv hpre (by decide) fun isQ hQpre => ?_; dsimp only
      by_cases h0 : isQ = 0#32
      · rw [ite_eq_left h0]
        have hNotQuot : pre ≠ .str .anonymous "Quot".toUTF8.toList := fun heq =>
          hQpre.mpr ⟨"Quot".toUTF8.toList, heq, lkBytesMatchU64Le_quot_iff.mpr rfl⟩ h0
        exact hQ 0#32
          ⟨(fun h => by cases h), (fun h => by injection h with hp _; exact absurd hp hNotQuot)⟩
          ⟨(fun h => by cases h), (fun h => by injection h with hp _; exact absurd hp hNotQuot)⟩
          ⟨(fun h => by cases h), (fun h => by injection h with hp _; exact absurd hp hNotQuot)⟩
      · rw [ite_eq_right h0]
        obtain ⟨pbs, rfl, hpm⟩ := hQpre.mp h0
        have hpQuot : pbs = "Quot".toUTF8.toList := lkBytesMatchU64Le_quot hpm
        subst hpQuot
        refine liveCtor_ctorGet hinv hc (i := 1) (v := sp) (by simp) (by decide) rfl ?_
        dsimp only [lkQuotNameTable, lkStrMatchChain]
        refine lkAlg_liveStr_eqU64Le_iff_r hinv hs (by decide) fun r1 hr1 => ?_; dsimp only
        by_cases h1 : r1 ≠ 0#32
        · rw [ite_eq_left h1]
          have hbs : bs = "mk".toUTF8.toList := lkBytesMatchU64Le_mk (hr1.mp h1)
          subst hbs
          exact hQ 1#32 ⟨(fun _ => rfl), (fun _ => rfl)⟩
            ⟨(fun h => by cases h), (fun h => by
              injection h with _ h2
              exact absurd (by simpa [byteArray_toList_eq_data_toList] using h2) (by decide))⟩
            ⟨(fun h => by cases h), (fun h => by
              injection h with _ h2
              exact absurd (by simpa [byteArray_toList_eq_data_toList] using h2) (by decide))⟩
        · rw [ite_eq_right h1]
          have hNotMk : bs ≠ "mk".toUTF8.toList := fun heq =>
            h1 (hr1.mpr (lkBytesMatchU64Le_mk_iff.mpr heq))
          refine lkAlg_liveStr_eqU64Le_iff_r hinv hs (by decide) fun r2 hr2 => ?_; dsimp only
          by_cases h2 : r2 ≠ 0#32
          · rw [ite_eq_left h2]
            have hbs : bs = "lift".toUTF8.toList := lkBytesMatchU64Le_lift (hr2.mp h2)
            subst hbs
            exact hQ 2#32
              ⟨(fun h => by cases h), (fun h => by injection h with _ h2; exact absurd h2 hNotMk)⟩
              ⟨(fun _ => rfl), (fun _ => rfl)⟩
              ⟨(fun h => by cases h), (fun h => by
                injection h with _ h2
                exact absurd (by simpa [byteArray_toList_eq_data_toList] using h2) (by decide))⟩
          · rw [ite_eq_right h2]
            have hNotLift : bs ≠ "lift".toUTF8.toList := fun heq =>
              h2 (hr2.mpr (lkBytesMatchU64Le_lift_iff.mpr heq))
            refine lkAlg_liveStr_eqU64Le_iff_r hinv hs (by decide) fun r3 hr3 => ?_; dsimp only
            by_cases h3 : r3 ≠ 0#32
            · rw [ite_eq_left h3]
              have hbs : bs = "ind".toUTF8.toList := lkBytesMatchU64Le_ind (hr3.mp h3)
              subst hbs
              exact hQ 3#32
                ⟨(fun h => by cases h),
                  (fun h => by injection h with _ h2; exact absurd h2 hNotMk)⟩
                ⟨(fun h => by cases h),
                  (fun h => by injection h with _ h2; exact absurd h2 hNotLift)⟩
                ⟨(fun _ => rfl), (fun _ => rfl)⟩
            · rw [ite_eq_right h3]
              have hNotInd : bs ≠ "ind".toUTF8.toList := fun heq =>
                h3 (hr3.mpr (lkBytesMatchU64Le_ind_iff.mpr heq))
              exact hQ 0#32
                ⟨(fun h => by cases h),
                  (fun h => by injection h with _ h2; exact absurd h2 hNotMk)⟩
                ⟨(fun h => by cases h),
                  (fun h => by injection h with _ h2; exact absurd h2 hNotLift)⟩
                ⟨(fun h => by cases h),
                  (fun h => by injection h with _ h2; exact absurd h2 hNotInd)⟩)

/-- `SfUnifiedTcInvAt` discharge of `WhnfCastBLowerExtH.isQuotName_ok` from real compiled
`lk_tc_is_quot_name` (`H' = H`, `m' = m`, full `↔` completeness on `Quot.mk/lift/ind`!)! -/
theorem sfu_isQuotName_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k nm nmN m} {Q : Post [i32]}
    (hQuotNm : Γ.Has "lk_tc_is_quot_name" lkTcIsQuotNameSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ r : BitVec 32,
      (r = 1#32 ↔ nmN = lkStrName2 "Quot" "mk") →
      (r = 2#32 ↔ nmN = lkStrName2 "Quot" "lift") →
      (r = 3#32 ↔ nmN = lkStrName2 "Quot" "ind") → Q (r, ()) m) :
    Γ "lk_tc_is_quot_name" [i64] [i32] (nm, ()) m Q (fun _ _ _ _ => False) :=
  hQuotNm _ _ _ _ (lkAlg_isQuotName_live hm.to_liveHeapInv hnm hQ)

/-- Live-heap lift of real compiled `lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec`
(`lk_tc_is_constructor_app`, read-only with exact `lkenv.find?` constructor soundness AND
exact `r = 1#32` hit completeness on `cap = 1` environments!). -/
theorem lkAlg_isCtorApp_live {tc st rt pool envP : BitVec 64} {H : LkHeapMap}
    {lkenv : LkEnv} {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzBoundWf H)
    (hTcSt : ∃ R0, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envP ⋆ R0) m)
    (hEnv : ∃ Fe, (lkEnvLiveMem H envP lkenv ⋆ Fe) m)
    (hPow : ∀ (cap : BitVec 64) (Rc : Mem 64 → Prop),
      (cell64 (envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r : BitVec 32,
      (r ≠ 0#32 → ∃ nm us args cv,
        eE = lkMkAppSpine (.const nm us) args ∧ lkenv.find? nm = some (.ctorInfo cv)) →
      (∀ nm us args cv, eE = lkMkAppSpine (.const nm us) args →
        lkenv.find? nm = some (.ctorInfo cv) →
        (∃ Rc, (cell64 (envP + 8#64) 1#64 ⋆ Rc) m) → r = 1#32) →
      Q (r, ()) m) :
    lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec (tc, e, ()) m Q X := by
  obtain ⟨hd, fnE, revP, revE, hna, hhd, _, _, hSpineEq, hsp, _⟩ := liveExpr_appSpine hinv he
  dsimp only [lkTcIsConstructorAppSpec]
  refine ⟨hd, revP.length, hsp, ?_⟩
  cases fnE with
  | const nm us =>
    rcases hhd with ⟨nmp, usp, hcHd, hnm, _, _⟩
    refine liveCtor_objTag hinv hcHd (by decide) ?_; dsimp only
    rw [ite_eq_right (by decide)]
    obtain ⟨R0, hm0⟩ := hTcSt
    obtain ⟨Fe, hmE⟩ := hEnv
    have hEnvNe : envP ≠ 0#64 := by
      obtain ⟨_, _, _, _, hL, _⟩ := sep_iff.mp hmE; exact hL.1
    refine ⟨st, envP, cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R0, by fperm hm0, ?_⟩
    rw [ite_eq_right hEnvNe]
    refine ⟨rt, pool, R0, hm0, ?_⟩
    refine liveCtor_ctorGet hinv hcHd (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
    dsimp only [lkCps, lkSfEnvFindRtLocalSpec]
    by_cases hHitCase : (∃ cv, lkenv.find? nm = some (.ctorInfo cv)) ∧
        (∃ Rc, (cell64 (envP + 8#64) 1#64 ⋆ Rc) m)
    · obtain ⟨⟨cv, hFind⟩, hCap1⟩ := hHitCase
      refine lkEnvLiveMem_cap1_hit_r hinv hmpz hnm hmE hCap1 hFind fun ciP hci0 hLiveCi => ?_
      dsimp only; rw [ite_eq_right hci0]
      exact liveCInfo_isCtor_r hinv hLiveCi fun r hr h1 =>
        hQ r (fun hr0 =>
            let ⟨cv', hEq⟩ := hr hr0; ⟨nm, us, revE.reverse, cv', hSpineEq, hEq ▸ hFind⟩)
          (fun _ _ _ _ _ _ _ => h1 ⟨cv, rfl⟩)
    · refine lkEnvLiveMem_to_sfEnvFindLocal hinv hmpz hnm hmE hPow fun ciP hci => ?_
      dsimp only
      by_cases hci0 : ciP = 0#64
      · rw [ite_eq_left hci0]
        refine hQ 0#32 (fun h => absurd rfl h) fun nm' us' args' cv' hEq hF' hC1 => ?_
        have hEqNm : nm = nm' := by
          have := lkMkAppSpine_const_head_r hna (hSpineEq.symm.trans hEq); injection this
        subst hEqNm; exact False.elim (hHitCase ⟨⟨cv', hF'⟩, hC1⟩)
      · rw [ite_eq_right hci0]
        obtain ⟨ci, hLiveCi, hFind⟩ := hci hci0
        exact liveCInfo_isCtor_r hinv hLiveCi fun r hr h1 =>
          hQ r (fun hr0 =>
              let ⟨cv, hEq⟩ := hr hr0; ⟨nm, us, revE.reverse, cv, hSpineEq, hEq ▸ hFind⟩)
            (fun nm' us' args' cv' hEq hF' hC1 => by
              have hEqNm : nm = nm' := by
                have := lkMkAppSpine_const_head_r hna (hSpineEq.symm.trans hEq); injection this
              subst hEqNm; exact False.elim (hHitCase ⟨⟨cv', hF'⟩, hC1⟩))
  | _ =>
    refine liveExpr_objTag_ctor hinv hhd fun t _ _ h4 _ _ => ?_; dsimp only
    have ht4 : t ≠ 4#32 := fun ht => by obtain ⟨_, _, hc⟩ := h4 ht; cases hc
    rw [ite_eq_left ht4]
    exact hQ 0#32 (fun h => absurd rfl h) fun nm' us' args' _ hEq _ _ => by
      have hbad := lkMkAppSpine_const_head_r hna (hSpineEq.symm.trans hEq); cases hbad

/-- `SfUnifiedTcInvAt` discharge of `WhnfCastBLowerExtH.isCtorApp_ok` + semantic constructor
soundness & `cap = 1` positive-hit completeness from real compiled `lk_tc_is_constructor_app`! -/
theorem sfu_isCtorApp_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e eE m} {Q : Post [i32]}
    (hCtorApp : Γ.Has "lk_tc_is_constructor_app"
      (lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec))
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r : BitVec 32,
      (r ≠ 0#32 → ∃ nm us args cv,
        eE = lkMkAppSpine (.const nm us) args ∧ lkenv.find? nm = some (.ctorInfo cv)) →
      (∀ nm us args cv, eE = lkMkAppSpine (.const nm us) args →
        lkenv.find? nm = some (.ctorInfo cv) →
        (∃ Rc, (cell64 (cfg.base.envP + 8#64) 1#64 ⋆ Rc) m) → r = 1#32) →
      Q (r, ()) m) :
    Γ "lk_tc_is_constructor_app" [i64, i64] [i32] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  rcases hm with ⟨_, dyn, cs, _, _, _, _, _, _, hmpzB, _, _, _, _, _, _, _, _, _, _, hmem⟩
  have hTcSt : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
      cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ R0) m := by
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  have hEnvCov : ∃ Fe,
      (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ Fe) m :=
    ⟨_, by fperm hmem⟩
  obtain ⟨Fe, hmCov⟩ := hEnvCov
  have hEnv : ∃ Fe', (lkEnvLiveMem H cfg.base.envP lkenv ⋆ Fe') m :=
    ⟨Fe, sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem h.1) hmCov⟩
  have hPow : ∀ (cap : BitVec 64) (Rc : Mem 64 → Prop),
      (cell64 (cfg.base.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
    intro cap Rc hcap hc0
    obtain ⟨mE, mF, rfl, hd, hCov, _⟩ := sep_iff.mp hmCov
    have hcapE : ∃ Re, (cell64 (cfg.base.envP + 8#64) cap ⋆ Re) mE := by
      rcases lkEnvLiveMemCov_to_liveMem hCov.1 with ⟨_, es, cap0, len, tomb, ver, up, qi, tl, sl,
        _, _, _, _, _, _, hmE⟩
      unfold lkEnvStructMem at hmE
      have hmE0 : (cell64 (cfg.base.envP + 8#64) cap0 ⋆
          (cell64 cfg.base.envP es ⋆ cell64 (cfg.base.envP + 16#64) len ⋆
           cell64 (cfg.base.envP + 24#64) tomb ⋆ cell (t := i32) (cfg.base.envP + 32#64) qi ⋆
           cell (t := i32) (cfg.base.envP + 36#64) tl ⋆ cell64 (cfg.base.envP + 40#64) ver ⋆
           cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) up ⋆
           (if cap0 = 0#64 then emp else lkEnvEntriesMem es sl))) mE := by fperm hmE
      have hcap0 : ((cell64 (cfg.base.envP + 8#64) cap0 ⋆
          (cell64 cfg.base.envP es ⋆ cell64 (cfg.base.envP + 16#64) len ⋆
           cell64 (cfg.base.envP + 24#64) tomb ⋆ cell (t := i32) (cfg.base.envP + 32#64) qi ⋆
           cell (t := i32) (cfg.base.envP + 36#64) tl ⋆ cell64 (cfg.base.envP + 40#64) ver ⋆
           cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) up ⋆
           (if cap0 = 0#64 then emp else lkEnvEntriesMem es sl))) ⋆ Eq mF) (mE ∪ mF) :=
        sep_iff.mpr ⟨mE, mF, rfl, hd, hmE0, rfl⟩
      have heq : cap = cap0 := Option.some.inj ((loadVal_cell64 hcap).symm.trans
        (loadVal_cell64 (by fperm hcap0)))
      subst heq; exact ⟨_, hmE0⟩
    obtain ⟨Re, hRe⟩ := hcapE
    exact hCov.2.2 cap Re hRe hc0
  exact hCtorApp _ _ _ _ (lkAlg_isCtorApp_live hinv hmpzB hTcSt hEnv hPow he hQ)

/-- Live-heap lift of real compiled `lkTcGetRecRuleForSpec` (`lk_tc_get_rec_rule_for`, read-only,
exact `WhnfCastBLowerExtH.getRecRuleFor_ok` postcondition AND positive-hit completeness!). -/
theorem lkAlg_getRecRuleFor_live {tc st rt pool rvP maj : BitVec 64} {H : LkHeapMap}
    {rv : LkRecursorVal} {majE : LkExpr} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzBoundWf H)
    (hTcPool : ∃ R0, (cell64 tc st ⋆ cell64 (st + 8#64) pool ⋆ R0) m)
    (hrv : LiveRecValIn H rvP rv) (hmaj : LiveExprIn H maj majE)
    (hQ : ∀ rP : BitVec 64,
      (rP ≠ 0#64 → ∃ rV us args, LiveRecRuleIn H rP rV ∧ rV ∈ rv.rules ∧
        HeapReach H (fun p => p = rvP) rP ∧
        majE = lkMkAppSpine (.const rV.ctor us) args) →
      (∀ nm us args, majE = lkMkAppSpine (.const nm us) args →
        (∃ rV ∈ rv.rules, rV.ctor = nm) → rP ≠ 0#64) →
      Q (rP, ()) m) :
    lkTcGetRecRuleForSpec (tc, rvP, maj, ()) m Q X := by
  obtain ⟨hd, fnE, revP, revE, hna, hhd, _, _, hSpineEq, hsp, _⟩ := liveExpr_appSpine hinv hmaj
  dsimp only [lkTcGetRecRuleForSpec]
  refine ⟨hd, revP.length, hsp, ?_⟩
  cases fnE with
  | const nm us =>
    rcases hhd with ⟨nmp, usp, hcHd, hnm, _, _⟩
    refine liveCtor_objTag hinv hcHd (by decide) ?_; dsimp only
    rw [ite_eq_right (by decide)]
    refine liveCtor_ctorGet hinv hcHd (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
    obtain ⟨R0, hm0⟩ := hTcPool
    rcases rv with ⟨cv, all, np, ni, nMaj, nMin, rules, kFlag, iuFlag⟩
    rcases hrv with ⟨cvp, ap, npp, nip, nmp0, nminp, rules0, hcRv, _, _, _, _, _, _, hRules⟩
    have hEdgeRv : TwoZoneEdge H LkPersistMap.empty rvP rules0 :=
      Or.inl ⟨_, _, _, hcRv, by simp⟩
    have hReach0 : HeapReach H (fun p => p = rvP) rules0 :=
      TwoZoneReach.step (TwoZoneReach.root rfl) hEdgeRv
    refine ⟨st, pool, rules.length, R0, hm0, ?_⟩
    refine liveCtor_fieldGet6_r hinv hcRv ?_
    exact liveRecRuleLoop_r hinv hmpz (liveNameIn_to_upNameAt hinv hmpz hnm) rules rules0
      hRules hReach0 fun rP hrP hHit => hQ rP
        (fun hr0 =>
          let ⟨rV, hLive, hMem, hR, hCt⟩ := hrP hr0
          ⟨rV, us, revE.reverse, hLive, hMem, hR, hCt ▸ hSpineEq⟩)
        (fun nm' us' args' hEq hEx => by
          have hEqNm : nm = nm' := by
            have := lkMkAppSpine_const_head_r hna (hSpineEq.symm.trans hEq); injection this
          subst hEqNm; exact hHit hEx)
  | _ =>
    refine liveExpr_objTag_ctor hinv hhd fun t _ _ h4 _ _ => ?_; dsimp only
    have ht4 : t ≠ 4#32 := fun ht => by obtain ⟨_, _, hc⟩ := h4 ht; cases hc
    rw [ite_eq_left ht4]
    exact hQ 0#64 (fun h => absurd rfl h) fun nm' us' args' hEq _ => by
      have hbad := lkMkAppSpine_const_head_r hna (hSpineEq.symm.trans hEq); cases hbad

/-- `SfUnifiedTcInvAt` discharge of `WhnfCastBLowerExtH.getRecRuleFor_ok` from real compiled
`lk_tc_get_rec_rule_for` (`H' = H`, `m' = m`, with positive-hit completeness!)! -/
theorem sfu_getRecRuleFor_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k rvP rv maj majE m} {Q : Post [i64]}
    (hRecRule : Γ.Has "lk_tc_get_rec_rule_for" lkTcGetRecRuleForSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hrv : LiveRecValIn H rvP rv) (hmaj : LiveExprIn H maj majE)
    (hQ : ∀ rP : BitVec 64,
      (rP ≠ 0#64 → ∃ rV us args, LiveRecRuleIn H rP rV ∧ rV ∈ rv.rules ∧
        HeapReach H (fun p => p = rvP) rP ∧
        majE = lkMkAppSpine (.const rV.ctor us) args) →
      (∀ nm us args, majE = lkMkAppSpine (.const nm us) args →
        (∃ rV ∈ rv.rules, rV.ctor = nm) → rP ≠ 0#64) →
      Q (rP, ()) m) :
    Γ "lk_tc_get_rec_rule_for" [i64, i64, i64] [i64] (cfg.base.tc, rvP, maj, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, hmpzB, _, _, _, _, _, _, _, _, _, _, hmem⟩
  have hTcPool : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆
      cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ R0) m := by
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  exact hRecRule _ _ _ _ (lkAlg_getRecRuleFor_live hinv hmpzB hTcPool hrv hmaj hQ)

/-! ## 2. Closed Zero-Mock Compiled Environment (`sfAlgNatRecCompiledEnv Ψ`) & Soundness -/

/-- The `23` real compiled C0 functions (ALL verified `∈ lkSfFullMod.fns`!) given view-preserving
MPZ (`LkHeapMpzBoundLe`) / `LkTwoZoneExtInv` + `LkRcInv` / `lkSfEnvFindRtLocalSpec` WP specs. -/
@[expose] def sfAlgNatRecExtraFns : List Fn :=
  [ bn_bitwise, lk_nat_beq, lk_nat_ble
  , lk_mpz_add_u64, lk_mpz_add_mpz, lk_nat_succ, lk_nat_add, lk_nat_sub
  , lk_nat_divmod, lk_nat_div, lk_nat_mod, lk_nat_gcd
  , lk_nat_pow, lk_nat_shl, lk_nat_shr
  , lk_nat_bitwise_slow, lk_nat_land, lk_nat_lor, lk_nat_lxor
  , lk_expr_to_nat_val, lk_nat_lit_to_ctor, lk_reduce_nat_binop
  , lk_tc_is_constructor_app ]

/-- Real compiled C0 specification table for the `23` functions in `sfAlgNatRecExtraFns`. -/
@[expose] def sfAlgNatRecExtraSpecs : List SpecEntry :=
  [ ⟨"bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64], bnBitwiseFullSpec, false⟩
  , ⟨"lk_nat_beq", [i64, i64, i64], [i64], lkNatBeqViewSpec, false⟩
  , ⟨"lk_nat_ble", [i64, i64, i64], [i64], lkNatBleViewSpec, false⟩
  , ⟨"lk_mpz_add_u64", [i64, i64, i64], [i64], lkMpzAddU64ViewSpec, false⟩
  , ⟨"lk_mpz_add_mpz", [i64, i64, i64], [i64], lkMpzAddMpzViewSpec, false⟩
  , ⟨"lk_nat_succ", [i64, i64, i64], [i64], lkNatSuccViewSpec, false⟩
  , ⟨"lk_nat_add", [i64, i64, i64, i64], [i64], lkNatAddViewSpec, false⟩
  , ⟨"lk_nat_sub", [i64, i64, i64, i64], [i64], lkNatSubViewSpec, false⟩
  , ⟨"lk_nat_divmod", [i64, i64, i64, i64], [i64], lkNatDivModViewSpec, false⟩
  , ⟨"lk_nat_div", [i64, i64, i64, i64], [i64], lkNatDivViewSpec, false⟩
  , ⟨"lk_nat_mod", [i64, i64, i64, i64], [i64], lkNatModViewSpec, false⟩
  , ⟨"lk_nat_gcd", [i64, i64, i64, i64], [i64], lkNatGcdViewSpec, false⟩
  , ⟨"lk_nat_pow", [i64, i64, i64, i64], [i64], lkNatPowTwoZoneExtSpec, false⟩
  , ⟨"lk_nat_shl", [i64, i64, i64, i64], [i64], lkNatShlViewSpec, false⟩
  , ⟨"lk_nat_shr", [i64, i64, i64, i64], [i64], lkNatShrViewSpec, false⟩
  , ⟨"lk_nat_bitwise_slow", [i64, i64, i64, i64], [i64], lkNatBitwiseSlowViewSpec, false⟩
  , ⟨"lk_nat_land", [i64, i64, i64, i64], [i64], lkNatLandViewSpec, false⟩
  , ⟨"lk_nat_lor", [i64, i64, i64, i64], [i64], lkNatLorViewSpec, false⟩
  , ⟨"lk_nat_lxor", [i64, i64, i64, i64], [i64], lkNatLxorViewSpec, false⟩
  , ⟨"lk_expr_to_nat_val", [i64], [i64], lkExprToNatValLiveSpec, false⟩
  , ⟨"lk_nat_lit_to_ctor", [i64, i64, i64], [i64], lkNatLitToCtorLiveSpec, false⟩
  , ⟨"lk_reduce_nat_binop", [i64, i64, i32, i64, i64], [i64], lkReduceNatBinopLiveSpec, false⟩
  , ⟨"lk_tc_is_constructor_app", [i64, i64], [i32],
      lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec, false⟩ ]

/-- **Closed Zero-Mock Compiled Environment (`sfAlgNatRecCompiledEnv Ψ`)**: extends
`sfUnifiedCompiledEnv Ψ` with all `23` real compiled C0 Nat/MPZ/Ctor specs (`0` mocks, `0`
`Env.override` shadowing!). -/
abbrev sfAlgNatRecCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  envOr (sfUnifiedCompiledEnv Ψ) (Env.ofTable sfAlgNatRecExtraSpecs)

/-- Master callee bundle combining `SfUnifiedCompiledCalleeEnv` with ALL `7` Wave-E3 target
compiled C0 helper specifications! -/
structure SfAlgNatRecCalleeEnv (Γ : Env) (Ψ : CodeSpecEnv) : Prop where
  hUnified : SfUnifiedCompiledCalleeEnv Γ Ψ
  hNatSucc : Γ.Has "lk_nat_succ" lkNatSuccViewSpec
  hExprToNatVal : Γ.Has "lk_expr_to_nat_val" lkExprToNatValLiveSpec
  hNatLitToCtor : Γ.Has "lk_nat_lit_to_ctor" lkNatLitToCtorLiveSpec
  hReduceNatBinop : Γ.Has "lk_reduce_nat_binop" lkReduceNatBinopLiveSpec
  hGetRecRuleFor : Γ.Has "lk_tc_get_rec_rule_for" lkTcGetRecRuleForSpec
  hIsCtorApp : Γ.Has "lk_tc_is_constructor_app" (lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec)
  hIsQuotName : Γ.Has "lk_tc_is_quot_name" lkTcIsQuotNameSpec

/-- Every function in `sfAlgNatRecExtraFns` is literally a member of `lkSfFullMod.fns`. -/
theorem sfAlgNatRecExtraFns_sub_lkSfFullMod :
    ∀ f ∈ sfAlgNatRecExtraFns, f ∈ lkSfFullMod.fns := by
  have memMpz : ∀ {f : Fn}, f ∈ lkMpzArith_fns →
      lkSfRtLiveNames.contains f.name = true → f ∈ lkSfFullMod.fns := fun {f} hf hlive => by
    have hm1 : f ∈ lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod, lkMpz_fns]; simp only [List.mem_append]; right; right; exact hf
    have hm2 : f ∈ lkSfRtCoreEnv_fns := by
      simp only [lkSfRtCoreEnv_fns, Core.Abstract.lkCoreFullMod, Core.ExprEq.lkExprEqMod,
        Core.Expr.lkExprMod, Core.Level.lkLevelMod, Core.Name.lkNameMod, List.mem_append]
      repeat (first | exact hm1 | left)
    dsimp only [lkSfFullMod, lkSfRtLive_fns]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hm2, hlive⟩))))
  obtain ⟨h1, h2, h3, h4, _, h6, _⟩ := lk_alg_natrec_all7_mem_lkSfFullMod
  obtain ⟨mBw, mAddU64, mAddMpz, mBwSlow, mDivMod, mAdd, mSub, _, mDiv, mMod, mGcd, mPow,
    mLand, mLor, mLxor, mShl, mShr⟩ := lk_alg_mpz_callees_mem_lkSfFullMod
  intro f hf
  simp only [sfAlgNatRecExtraFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mBw
  · exact memMpz (by simp [lkMpzArith_fns]) (by t_kernel_rfl)
  · exact memMpz (by simp [lkMpzArith_fns]) (by t_kernel_rfl)
  · exact mAddU64
  · exact mAddMpz
  · exact h1
  · exact mAdd
  · exact mSub
  · exact mDivMod
  · exact mDiv
  · exact mMod
  · exact mGcd
  · exact mPow
  · exact mShl
  · exact mShr
  · exact mBwSlow
  · exact mLand
  · exact mLor
  · exact mLxor
  · exact h2
  · exact h3
  · exact h4
  · exact h6

end

/-! ## 3. Private Soundness Helpers for `sfAlgNatRecCompiledEnv Ψ` -/

private theorem func_wp_to_wpRoInd_r {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem envOfTable_impl_sound_r {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {fs : List Fn} {tbl : List SpecEntry} (hok : TableImplRoInd ro Γ Ψ fs tbl) :
    ∀ nm as bs xs m Q X, Env.ofTable tbl nm as bs xs m Q X →
      ∃ f ∈ fs, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  induction tbl generalizing fs with
  | nil => intro _ _ _ _ _ _ _ h; exact False.elim h
  | cons e es ih =>
    cases fs with
    | nil => exact False.elim hok
    | cons f fs' =>
      obtain ⟨⟨hnm, has0, hrs0, hwp⟩, hrest⟩ := hok
      intro nm as bs xs m Q X h
      rcases h with ⟨⟨rfl, rfl, rfl⟩, heff⟩ | ⟨_, htail⟩
      · exact ⟨f, List.mem_cons_self, hnm, has0, hrs0, hwp xs m Q X heff⟩
      · obtain ⟨f', hf', hfn, has', hrs', hwp'⟩ := ih hrest nm as bs xs m Q X htail
        exact ⟨f', List.mem_cons_of_mem _ hf', hfn, has', hrs', hwp'⟩

private theorem sfAlgNatRecExtraSpecs_nodup :
    (sfAlgNatRecExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAlgNatRecExtraSpecs.map SpecEntry.name =
      [ "bn_bitwise", "lk_nat_beq", "lk_nat_ble"
      , "lk_mpz_add_u64", "lk_mpz_add_mpz", "lk_nat_succ", "lk_nat_add", "lk_nat_sub"
      , "lk_nat_divmod", "lk_nat_div", "lk_nat_mod", "lk_nat_gcd"
      , "lk_nat_pow", "lk_nat_shl", "lk_nat_shr"
      , "lk_nat_bitwise_slow", "lk_nat_land", "lk_nat_lor", "lk_nat_lxor"
      , "lk_expr_to_nat_val", "lk_nat_lit_to_ctor", "lk_reduce_nat_binop"
      , "lk_tc_is_constructor_app" ] := rfl
  rw [hEq]; decide

private theorem sat_append_split_r {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem_r {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mem_spec_r" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem lkSfEnvFindRtLocalSpec_mono_r : SpecMono lkSfEnvFindRtLocalSpec := by
  rintro ⟨rt, pool, envP, nm, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfEnvFindRtLocalSpec, lkSfEnvFindLocalSpec] at h ⊢
  by_cases h0 : envP = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨es, cap, R1, hm1, hbr⟩; refine ⟨es, cap, R1, hm1, ?_⟩
    by_cases hne : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hne] at hbr ⊢
      rcases hbr with ⟨slots, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, hQ⟩
      refine ⟨slots, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, ?_⟩
      cases hfl : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat <;> (rw [hfl] at hQ; exact himp _ _ hQ)
    · rw [ite_eq_right hne] at hbr ⊢; exact himp _ _ hbr

private theorem sfLowerExtraSpecs_nodup_r (Ψ : CodeSpecEnv) :
    ((sfLowerExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have hEq : (sfLowerExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_drop_children", "lk_dec"
      , "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str", "lk_expr_mk_const", "lk_expr_mk_app"
      , "lk_list_cons", "lk_mk_const_str1", "lk_mk_const_str2", "lk_level_mk_succ"
      , "lk_expr_mk_sort", "lk_nat_sub", "lk_expr_instantiate_lparams", "lk_expr_eq_core"
      , "lk_expr_eqv", "lk_hmap_insert", "lk_level_check_with_vis", "lk_level_check_structural"
      , "lk_str_lit_to_ctor", "lk_expr_map_find", "lk_expr_map_insert"
      , "lk_expr_pset_contains_ordered", "lk_expr_pset_contains", "lk_expr_pset_insert"
      , "lk_lit_type", "lk_is_str_oflist_app"
      , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar"
      , "lk_lctx_is_let_fvar", "lk_lctx_get_let_value", "lk_lctx_whnf_fvar"
      , "lk_sf_env_is_quot_init", "lk_sf_env_find_local", "lk_env_find_rt"
      , "lk_tc_check_level", "lk_tc_is_nat_succ", "lk_tc_is_delta", "lk_apply_rev_args"
      , "lk_tc_unfold_definition_core", "lk_tc_unfold_definition"
      , "lk_sf_tc_unfold_app_spine"
      , "lk_cpp0_try_reduce_accel", "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
      , "lk_sf_tc_unfold_definition" ] := rfl
  rw [hEq]; decide

private theorem lkTcStateFullCertSpecs_nodup_r :
    (lkTcStateFullCertSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie lkTcStateFullCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem lkUnivRtCoreSpecs_nodup_r : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
  have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by decide
  have hdisj : ∀ nm ∈ lkUnivRtCoreExtraSpecs.map SpecEntry.name,
      nm ∉ lkCoreFullCertSpecs.map SpecEntry.name := by
    have hEq : lkCoreFullCertSpecs.map SpecEntry.name = lkCoreFullCertMod.fns.map Fn.name := by
      have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
    rw [hEq]; intro nm hnm hmem
    have hchk : (lkCoreFullCertMod.fns.any fun f =>
        f.name == "lk_nat_size_in_bytes" || f.name == "lk_nat_to_u64_sat") = false := by
      t_kernel_rfl
    have hnot := List.any_eq_false.mp hchk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
    simp only [lkUnivRtCoreExtraSpecs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hnm
    have hf0 := hnot f hf
    rcases hnm with hEq | hEq <;> simp [hEq] at hf0
  rw [lkUnivRtCoreSpecsTable, List.map_append]
  exact List.nodup_append.mpr
    ⟨lkCoreFullCertSpecs_nodup, h2, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩

private theorem sfAlgNatRecExtraSpecs_tableImplRoInd (ro : RoState) (Ψ : CodeSpecEnv) :
    TableImplRoInd ro (sfAlgNatRecCompiledEnv Ψ) Ψ sfAlgNatRecExtraFns sfAlgNatRecExtraSpecs := by
  let Γ := sfAlgNatRecCompiledEnv Ψ
  have hLUni : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfUnifiedCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hLLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfLowerCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLUni (fun xs m Q X hs => Or.inl (h xs m Q X hs))
  have hLCore : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkUnivRtCoreEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inl (h xs m Q X hs))))
  have hLRt : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkRuntimeCertEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inr (h xs m Q X hs))))
  have hLTc : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkTcStateFullCertEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs)))
  have hLExLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLExA : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgNatRecExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hSatCoreAll : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self lkUnivRtCoreSpecs_nodup_r
  obtain ⟨hsatFull, _⟩ := sat_append_split_r hSatCoreAll
  obtain ⟨hF0, _⟩ := sat_append_split_r hsatFull
  obtain ⟨hF1, _⟩ := sat_append_split_r hF0
  obtain ⟨hF2, _⟩ := sat_append_split_r hF1
  obtain ⟨hsatCore, _⟩ := sat_append_split_r hF2
  obtain ⟨hC0, _⟩ := sat_append_split_r hsatCore
  obtain ⟨hC1, _⟩ := sat_append_split_r hC0
  obtain ⟨hC2, hsatNl⟩ := sat_append_split_r hC1
  obtain ⟨hsatMh, _⟩ := sat_append_split_r hC2
  have hSatRtAll : lkRuntimeCertEnv.Sat lkRuntimeCertSpecs :=
    Env.Sat.ofTable_self lkRuntimeCertSpecs_nodup
  obtain ⟨hR0, _⟩ := sat_append_split_r hSatRtAll
  obtain ⟨hR1, hsatMpz⟩ := sat_append_split_r hR0
  obtain ⟨hR2, _⟩ := sat_append_split_r hR1
  obtain ⟨_, hsatBn⟩ := sat_append_split_r hR2
  have hSatTcAll : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self lkTcStateFullCertSpecs_nodup_r
  obtain ⟨hT0, _⟩ := sat_append_split_r hSatTcAll
  obtain ⟨hT1, hsatHlp⟩ := sat_append_split_r hT0
  obtain ⟨hT2, _⟩ := sat_append_split_r hT1
  obtain ⟨hsatEnv, _⟩ := sat_append_split_r hT2
  obtain ⟨hE0, _⟩ := sat_append_split_r hsatEnv
  obtain ⟨hE1, _⟩ := sat_append_split_r hE0
  obtain ⟨hE2, _⟩ := sat_append_split_r hE1
  obtain ⟨_, hsatDecl⟩ := sat_append_split_r hE2
  have hSatExLow : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_r Ψ)
  have hSatExA : (Env.ofTable sfAlgNatRecExtraSpecs).Sat sfAlgNatRecExtraSpecs :=
    Env.Sat.ofTable_self sfAlgNatRecExtraSpecs_nodup
  -- MultiHeap + Core + Runtime + Decl + Lower callees
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec := hLCore (has_of_sat_mem_r hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_r mheapSpecs))
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec := hLCore (has_of_sat_mem_r hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_r mheapSpecs))
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec := hLCore lkUnivRtCoreEnv_specs.tag_has
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := hLCore lkUnivRtCoreEnv_specs.ctorGet_has
  have hGetAppFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec :=
    hLCore lkUnivRtCoreEnv_specs.getAppFn_has
  have hNil : Γ.Has "lk_list_nil" lkListNilSpec :=
    hLCore (has_of_sat_mem_r hsatNl (by mem_spec_r lkCoreNameLevelSpecs))
  have hTrim : Γ.Has "bn_trim" bnTrimSpec :=
    hLRt (has_of_sat_mem_r hsatBn (by mem_spec_r lkBnCertSpecs))
  have hCopy : Γ.Has "bn_copy" bnCopySpec :=
    hLRt (has_of_sat_mem_r hsatBn (by mem_spec_r lkBnCertSpecs))
  have hZero : Γ.Has "bn_zero" bnZeroSpec :=
    hLRt (has_of_sat_mem_r hsatBn (by mem_spec_r lkBnCertSpecs))
  have hSubBn : Γ.Has "bn_sub" bnSubSpec :=
    hLRt (has_of_sat_mem_r hsatBn (by mem_spec_r lkBnCertSpecs))
  have hDivModBn : Γ.Has "bn_divmod" bnDivModSpec :=
    hLRt (has_of_sat_mem_r hsatBn (by mem_spec_r lkBnCertSpecs))
  have hShlBn : Γ.Has "bn_shl" bnShlSpec :=
    hLRt (has_of_sat_mem_r hsatBn (by mem_spec_r lkBnCertSpecs))
  have hShrBn : Γ.Has "bn_shr" bnShrSpec :=
    hLRt (has_of_sat_mem_r hsatBn (by mem_spec_r lkBnCertSpecs))
  have hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec :=
    hLRt (has_of_sat_mem_r hsatMpz (by mem_spec_r lkMpzCertSpecs))
  have hAllocLimbs : Γ.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpec :=
    hLRt (has_of_sat_mem_r hsatMpz (by mem_spec_r lkMpzCertSpecs))
  have hAllocU64 : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec :=
    hLRt (has_of_sat_mem_r hsatMpz (by mem_spec_r lkMpzCertSpecs))
  have hMul : Γ.Has "lk_nat_mul" lkNatMulSpec :=
    hLRt (has_of_sat_mem_r hsatMpz (by mem_spec_r lkMpzCertSpecs))
  have hNameNatOp : Γ.Has "lk_name_is_nat_op" lkNameIsNatOpSpec :=
    hLTc (has_of_sat_mem_r hsatHlp (by mem_spec_r lkTcExtraHelpersSpecs))
  have hIsCtor : Γ.Has "lk_cinfo_is_ctor" (lkCinfoIsKindSpec 6#32) :=
    hLTc (has_of_sat_mem_r hsatDecl (by mem_spec_r lkEnvDeclFullSpecs))
  have hDecExt : Γ.Has "lk_dec" lkDecExtCoreSpec :=
    hLExLow (has_of_sat_mem_r hSatExLow (by mem_spec_r sfLowerExtraSpecs))
  have hLitNatExt : Γ.Has "lk_lit_mk_nat" (lkLitMkExtSpec 0) :=
    hLExLow (has_of_sat_mem_r hSatExLow (by mem_spec_r sfLowerExtraSpecs))
  have hMkLitExt : Γ.Has "lk_expr_mk_lit" lkExprMkLitExtSpec :=
    hLExLow (has_of_sat_mem_r hSatExLow (by mem_spec_r sfLowerExtraSpecs))
  have hMkAppExt : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec :=
    hLExLow (has_of_sat_mem_r hSatExLow (by mem_spec_r sfLowerExtraSpecs))
  have hMkC2Ext : Γ.Has "lk_mk_const_str2" lkMkConstStr2ExtSpec :=
    hLExLow (has_of_sat_mem_r hSatExLow (by mem_spec_r sfLowerExtraSpecs))
  have hFindRt : Γ.Has "lk_env_find_rt" lkSfEnvFindRtLocalSpec :=
    hLExLow (has_of_sat_mem_r hSatExLow (by mem_spec_r sfLowerExtraSpecs))
  -- Self-table callees from `sfAlgNatRecExtraSpecs`
  have hBwFull : Γ.Has "bn_bitwise" bnBitwiseFullSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hBeqV : Γ.Has "lk_nat_beq" lkNatBeqViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hBleV : Γ.Has "lk_nat_ble" lkNatBleViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hAddU64 : Γ.Has "lk_mpz_add_u64" lkMpzAddU64ViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hAddMpz : Γ.Has "lk_mpz_add_mpz" lkMpzAddMpzViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hAddV : Γ.Has "lk_nat_add" lkNatAddViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hSubV : Γ.Has "lk_nat_sub" lkNatSubViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hDivModV : Γ.Has "lk_nat_divmod" lkNatDivModViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hDivV : Γ.Has "lk_nat_div" lkNatDivViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hModV : Γ.Has "lk_nat_mod" lkNatModViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hGcdV : Γ.Has "lk_nat_gcd" lkNatGcdViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hPowV : Γ.Has "lk_nat_pow" lkNatPowTwoZoneExtSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hShlV : Γ.Has "lk_nat_shl" lkNatShlViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hShrV : Γ.Has "lk_nat_shr" lkNatShrViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hBwSlow : Γ.Has "lk_nat_bitwise_slow" lkNatBitwiseSlowViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hLandV : Γ.Has "lk_nat_land" lkNatLandViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hLorV : Γ.Has "lk_nat_lor" lkNatLorViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hLxorV : Γ.Has "lk_nat_lxor" lkNatLxorViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hToNatV : Γ.Has "lk_expr_to_nat_val" lkExprToNatValLiveSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have wpRow : ∀ {f : Fn} {S : Spec f.as f.rs},
      (∀ xs m Q X, S xs m Q X → Func.wp Γ f.body xs m Q X) →
      (f.name = f.name ∧ ∃ (has : f.as = f.as) (hrs : f.rs = f.rs),
        ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) :=
    fun h => ⟨rfl, rfl, rfl, fun xs m Q X hs => func_wp_to_wpRoInd_r (h xs m Q X hs)⟩
  dsimp only [TableImplRoInd, sfAlgNatRecExtraFns, sfAlgNatRecExtraSpecs, SpecEntry.eff]
  refine ⟨wpRow (bn_bitwise_full_wp Γ hTrim),
    wpRow (lk_nat_beq_view_wp Γ),
    wpRow (lk_nat_ble_view_wp Γ),
    wpRow (lk_mpz_add_u64_view_wp Γ hMalloc hFinish),
    wpRow (lk_mpz_add_mpz_view_wp Γ hMalloc hFinish),
    wpRow (lk_nat_succ_view_wp Γ hAllocU64 hAddU64),
    wpRow (lk_nat_add_view_wp Γ hAllocU64 hAddU64 hAddMpz),
    wpRow (lk_nat_sub_view_wp Γ hBleV hMalloc hSubBn hFinish),
    wpRow (lk_nat_divmod_view_wp Γ hAllocLimbs hBeqV hBleV hMalloc hFree hDivModBn hFinish),
    wpRow (lk_nat_div_view_wp Γ hDivModV),
    wpRow (lk_nat_mod_view_wp Γ hDivModV),
    wpRow (lk_nat_gcd_view_wp Γ hAllocLimbs hBeqV hMalloc hFree hCopy hDivModBn hTrim hFinish),
    wpRow (lk_nat_pow_twoZoneExt_wp Γ hAllocLimbs hMul hDecExt),
    wpRow (lk_nat_shl_view_wp Γ hMalloc hZero hShlBn hFinish),
    wpRow (lk_nat_shr_view_wp Γ hMalloc hShrBn hFinish),
    wpRow (lk_nat_bitwise_slow_view_wp Γ hMalloc hBwFull hFinish),
    wpRow (lk_nat_land_view_wp Γ hBwSlow),
    wpRow (lk_nat_lor_view_wp Γ hBwSlow),
    wpRow (lk_nat_lxor_view_wp Γ hBwSlow),
    wpRow (lk_expr_to_nat_val_live_wp Γ hTag hGet hNameNatOp),
    wpRow (lk_nat_lit_to_ctor_live_wp Γ hToNatV hNil hMkC2Ext hSubV hLitNatExt hMkLitExt hDecExt
      hMkAppExt),
    wpRow (lk_reduce_nat_binop_live_wp Γ hBeqV hBleV hNil hMkC2Ext hAddV hSubV hMul hDivV hModV
      hGcdV hPowV hLandV hLorV hLxorV hShlV hShrV hLitNatExt hMkLitExt),
    wpRow (lk_tc_is_constructor_app_wp Γ lkSfEnvFindRtLocalSpec lkSfEnvFindRtLocalSpec_mono_r
      hGetAppFn hTag hGet hFindRt hIsCtor),
    trivial⟩

public section

/-- **Closed Zero-Mock Compiled Soundness (`sfAlgNatRecCompiledEnv_sound`)**: EVERY call accepted
by `sfAlgNatRecCompiledEnv Ψ` is implemented by a real compiled function `f` (in
`sfLowerCompiledMod.fns` OR `sfAlgNatRecExtraFns ⊆ lkSfFullMod.fns`) whose `.body` satisfies
`Func.wpRoInd ro (sfAlgNatRecCompiledEnv Ψ) Ψ` (`0` mocks, `0` externs, `0` `Env.override`!). -/
theorem sfAlgNatRecCompiledEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfAlgNatRecCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f, (f ∈ sfLowerCompiledMod.fns ∨ f ∈ sfAlgNatRecExtraFns) ∧
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfAlgNatRecCompiledEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hUni | hEx
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfUnifiedCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hUni
    exact ⟨f, Or.inl hf, hfn, has, hrs,
      wpRoInd_conseq ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩
        (fun _ _ _ _ _ _ _ hg => Or.inl hg) (fun _ _ _ _ _ _ _ hp => hp)
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      envOfTable_impl_sound_r (sfAlgNatRecExtraSpecs_tableImplRoInd ro Ψ) nm as bs xs m Q X hEx
    exact ⟨f, Or.inr hf, hfn, has, hrs, hwp⟩

/-- **Zero-Mock Compiled `SfAlgNatRecCalleeEnv` Discharge**: discharges `SfUnifiedCompiledCalleeEnv`
AND ALL `7` Wave-E3 target specifications directly on `sfAlgNatRecCompiledEnv Ψ`! -/
theorem sfAlgNatRecCalleeEnv_compiled (Ψ : CodeSpecEnv) :
    SfAlgNatRecCalleeEnv (sfAlgNatRecCompiledEnv Ψ) Ψ := by
  have hLUni : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfUnifiedCompiledEnv Ψ).Has nm S → (sfAlgNatRecCompiledEnv Ψ).Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hLTc : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkTcStateFullCertEnv.Has nm S → (sfAlgNatRecCompiledEnv Ψ).Has nm S :=
    fun h => hLUni (fun xs m Q X hs => Or.inl (Or.inl (Or.inr (h xs m Q X hs))))
  have hLExA : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgNatRecExtraSpecs).Has nm S → (sfAlgNatRecCompiledEnv Ψ).Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hSatTcAll : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self lkTcStateFullCertSpecs_nodup_r
  obtain ⟨_, hsatSt⟩ := sat_append_split_r hSatTcAll
  have hSatExA : (Env.ofTable sfAlgNatRecExtraSpecs).Sat sfAlgNatRecExtraSpecs :=
    Env.Sat.ofTable_self sfAlgNatRecExtraSpecs_nodup
  have hU0 := sfUnifiedCompiledCalleeEnv_compiled Ψ
  exact
    { hUnified :=
        { hRtCore :=
            { inc_has := hLUni hU0.hRtCore.inc_has, dec_has := hLUni hU0.hRtCore.dec_has
              tag_has := hLUni hU0.hRtCore.tag_has, ctorGet_has := hLUni hU0.hRtCore.ctorGet_has
              natSizeInBytes_has := hLUni hU0.hRtCore.natSizeInBytes_has
              hasLooseBvars_has := hLUni hU0.hRtCore.hasLooseBvars_has
              hasFvar_has := hLUni hU0.hRtCore.hasFvar_has
              getAppFn_has := hLUni hU0.hRtCore.getAppFn_has
              normZero_has := hLUni hU0.hRtCore.normZero_has
              levelEquiv_has := hLUni hU0.hRtCore.levelEquiv_has
              levelEq_has := hLUni hU0.hRtCore.levelEq_has
              levelMkSucc_has := hLUni hU0.hRtCore.levelMkSucc_has
              exprMkSort_has := hLUni hU0.hRtCore.exprMkSort_has
              exprEqv_has := hLUni hU0.hRtCore.exprEqv_has
              litEq_has := hLUni hU0.hRtCore.litEq_has
              litType_has := hLUni hU0.hRtCore.litType_has
              nameEq_has := hLUni hU0.hRtCore.nameEq_has
              stringEq_has := hLUni hU0.hRtCore.stringEq_has
              natBeq_has := hLUni hU0.hRtCore.natBeq_has
              natToU64Sat_has := hLUni hU0.hRtCore.natToU64Sat_has
              exprData_has := hLUni hU0.hRtCore.exprData_has
              exprBinderInfo_has := hLUni hU0.hRtCore.exprBinderInfo_has
              exprGetAppNumArgs_has := hLUni hU0.hRtCore.exprGetAppNumArgs_has
              listHead_has := hLUni hU0.hRtCore.listHead_has
              listTail_has := hLUni hU0.hRtCore.listTail_has
              box_has := hLUni hU0.hRtCore.box_has }
          hLower :=
            { hSetErr := hLUni hU0.hLower.hSetErr, hSyncEnv := hLUni hU0.hLower.hSyncEnv
              hIsEager := hLUni hU0.hLower.hIsEager, hToProj := hLUni hU0.hLower.hToProj
              hChkNat := hLUni hU0.hLower.hChkNat, hChkLvl := hLUni hU0.hLower.hChkLvl
              hBoolT := hLUni hU0.hLower.hBoolT, hNatZ := hLUni hU0.hLower.hNatZ
              hNatS := hLUni hU0.hLower.hNatS, hUnfold := hLUni hU0.hLower.hUnfold
              hSfUnfold := hLUni hU0.hLower.hSfUnfold, hQuot := hLUni hU0.hLower.hQuot
              hSfQuot := hLUni hU0.hLower.hSfQuot, hStrOfList := hLUni hU0.hLower.hStrOfList
              hStrToCtor := hLUni hU0.hLower.hStrToCtor, hLitTy := hLUni hU0.hLower.hLitTy
              hMapIns := hLUni hU0.hLower.hMapIns, hMapFind := hLUni hU0.hLower.hMapFind
              hPsetIns := hLUni hU0.hLower.hPsetIns, hPsetCont := hLUni hU0.hLower.hPsetCont
              hIsLet := hLUni hU0.hLower.hIsLet, hFindFvar := hLUni hU0.hLower.hFindFvar
              hCtorGet := hLUni hU0.hLower.hCtorGet, hWhnfFvar := hLUni hU0.hLower.hWhnfFvar
              hAccel := hLUni hU0.hLower.hAccel }
          hDecExt := hLUni hU0.hDecExt, hLvlMkSuccExt := hLUni hU0.hLvlMkSuccExt
          hMkSortExt := hLUni hU0.hMkSortExt, hExprEqvHeap := hLUni hU0.hExprEqvHeap
          hNatSubRc := hLUni hU0.hNatSubRc, hNatSuccRc := hLUni hU0.hNatSuccRc
          hMapRehRc := hLUni hU0.hMapRehRc, hMapInsRc := hLUni hU0.hMapInsRc
          hMapFindRc := hLUni hU0.hMapFindRc, hPsetContRc := hLUni hU0.hPsetContRc
          hPsetInsRc := hLUni hU0.hPsetInsRc, hUnfoldPlainRc := hLUni hU0.hUnfoldPlainRc
          hSfUnfoldRc := hLUni hU0.hSfUnfoldRc }
      hNatSucc := hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
      hExprToNatVal := hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
      hNatLitToCtor := hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
      hReduceNatBinop := hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
      hGetRecRuleFor := hLTc (has_of_sat_mem_r hsatSt (by mem_spec_r lkTcStateClosedSpecs))
      hIsCtorApp := hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
      hIsQuotName := hLTc (has_of_sat_mem_r hsatSt (by mem_spec_r lkTcStateClosedSpecs)) }

end


private theorem shl_overflow_gt_max_r (k : Nat) (hk : 2 ^ 34 ≤ k) :
    lkMaxMpzLimbs < limbLenNat (lkNatBinOpEval 14#32 1 k) := by
  have hsh : lkNatBinOpEval 14#32 1 k = 2 ^ k := by
    simp [lkNatBinOpEval, Nat.shiftLeft_eq]
  rw [hsh]; unfold limbLenNat lkMaxMpzLimbs
  have hnz : (2 : Nat) ^ k ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos k)
  have hlog : k ≤ ((2 : Nat) ^ k).log2 := (Nat.le_log2 hnz).mpr (Nat.le_refl _)
  simp only [hnz, ↓reduceIte]; omega

public section

/-! ## 5. Concrete `0`-Hypothesis Non-Vacuity Witness (All `7` Real Compiled C0 Targets!) -/

/-- **Concrete `0`-Hypothesis Non-Vacuity Witness (`nv_algNatRec_all7_zero_hyp`)**:
proves zero-mock compiled soundness (`sfAlgNatRecCompiledEnv_sound`) AND `lkSfFullMod` membership
for all `7` targets, builds a concrete `12`-object finite `Mem 64` with non-empty `lkenv` (real
`.ctorInfo` for `"Quot.mk"`), `"Quot.mk"` name object, and non-empty `rv.rules = [rule0]`, and
concretely exercises ALL `7` real compiled C0 WPs — including exact `p = 5#64` on `lk_nat_succ 3`,
`SHL 1 (2^34)` overflow (`res = 0#64 ∧ H' = H`) under strict `sfu_reduceNatBinop_ok`, `0`-extra-hyp
inductive `sfuLe_natSucc_ok` & `sfuLe_reduceNatBinop_ok`, AND positive hits `r = 1#32` / `r = 1#32`
/ `rP ≠ 0#64` on `lk_tc_is_quot_name`, `lk_tc_is_constructor_app`, and `lk_tc_get_rec_rule_for`! -/
theorem nv_algNatRec_all7_zero_hyp :
    let Γ := sfAlgNatRecCompiledEnv sfMissCodeSpecEnv
    let c0 : LkName := lkStrName2 "Quot" "mk"
    let cv0 : LkConstantVal := ⟨c0, [], .sort .zero⟩
    let ctorV0 : LkConstructorVal := ⟨cv0, .anonymous, 0, 0, 0, false⟩
    let rule0 : LkRecursorRule := ⟨c0, 0, .sort .zero⟩
    let rv : LkRecursorVal := ⟨cv0, [], 0, 0, 0, 0, [rule0], false, false⟩
    let lkenv1 : LkEnv :=
      { constants := [(c0, .ctorInfo ctorV0)], quotInit := false, trustLevel := 0 }
    (∀ nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f, (f ∈ sfLowerCompiledMod.fns ∨ f ∈ sfAlgNatRecExtraFns) ∧ f.name = nm ∧
        ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd RoState.empty Γ sfMissCodeSpecEnv f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    (lk_nat_succ ∈ lkSfFullMod.fns ∧ lk_expr_to_nat_val ∈ lkSfFullMod.fns ∧
     lk_nat_lit_to_ctor ∈ lkSfFullMod.fns ∧ lk_reduce_nat_binop ∈ lkSfFullMod.fns ∧
     lk_tc_get_rec_rule_for ∈ lkSfFullMod.fns ∧ lk_tc_is_constructor_app ∈ lkSfFullMod.fns ∧
     lk_tc_is_quot_name ∈ lkSfFullMod.fns) ∧
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pNmQM pExprC pCInfo pRv : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkenv1
          (fun _ => 0) (fun _ => True) :=
        { base := (sfuWitCfgModeV budC oc).base
          R_env := rcAdd1 (rcUnit pNmQM) pCInfo
          envPNe := (sfuWitCfgModeV budC oc).envPNe }
      let R0 := rcAdd1 (rcUnit pRv) pExprC
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H (R0, AllocMap.empty, emp)
        .empty [] 100 m0 ∧
      -- 1a. `lk_nat_succ(rt, 0, 3#64)` -> exact `p = 5#64` (strict `SfUnifiedTcInvAt`)!
      Γ "lk_nat_succ" [i64, i64, i64] [i64] (sfuWitRt, 0#64, 3#64, ()) m0
        (fun (p, ()) m' => p = 5#64 ∧ ∃ H', H ⊆_heap H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H'
            (rcAdd1 R0 5#64, AllocMap.empty, emp) .empty [] 100 m' ∧
          LiveNatIn H' 5#64 2)
        (fun _ _ _ _ => False) ∧
      -- 1b. `lk_nat_succ(rt, 0, 3#64)` -> exact `p = 5#64` (`0`-extra-hyp `SfUnifiedTcInvAtLe`)!
      Γ "lk_nat_succ" [i64, i64, i64] [i64] (sfuWitRt, 0#64, 3#64, ()) m0
        (fun (p, ()) m' => p = 5#64 ∧ ∃ H', H ⊆_heap H' ∧
          SfUnifiedTcInvAtLe cfg sfMissCodeSpecEnv SfFVarStore.empty H'
            (rcAdd1 R0 5#64, AllocMap.empty, emp) .empty [] 100 m' ∧
          LiveNatIn H' 5#64 2)
        (fun _ _ _ _ => False) ∧
      -- 2. `lk_expr_to_nat_val(pExprC)`
      Γ "lk_expr_to_nat_val" [i64] [i64] (pExprC, ()) m0
        (fun (val, ()) m' => m' = m0 ∧ (val ≠ 0#64 → ∃ n, LiveNatIn H val n))
        (fun _ _ _ _ => False) ∧
      -- 3. `lk_nat_lit_to_ctor(rt, 0, pExprC)`
      Γ "lk_nat_lit_to_ctor" [i64, i64, i64] [i64] (sfuWitRt, 0#64, pExprC, ()) m0
        (fun (r, ()) m' => ∃ H', LkHeapLeOn (sfRcReach cfg H R0) H H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H'
            (if r = 0#64 then R0 else rcAdd1 R0 r, AllocMap.empty, emp) .empty [] 100 m')
        (fun _ _ _ _ => False) ∧
      -- 4a. `lk_reduce_nat_binop(ADD=2, 1, 2)` -> chains POSITIVE `.lit (.natVal 3)` calls
      --     to `lk_expr_to_nat_val` AND `lk_nat_lit_to_ctor`!
      Γ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (sfuWitRt, 0#64, 2#32, 3#64, 5#64, ()) m0
        (fun (res, ()) m1 => ∃ H1, LkHeapLeOn (sfRcReach cfg H R0) H H1 ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
            (if res = 0#64 then R0 else rcAdd1 R0 res, AllocMap.empty, emp) .empty [] 100 m1 ∧
          (res ≠ 0#64 → LiveExprIn H1 res (.lit (.natVal 3)) ∧
            Γ "lk_expr_to_nat_val" [i64] [i64] (res, ()) m1
              (fun (v, ()) _ => v ≠ 0#64 → ∃ n, LiveNatIn H1 v n ∧ trNatLit 3 = trNatLit n)
              (fun _ _ _ _ => False) ∧
            Γ "lk_nat_lit_to_ctor" [i64, i64, i64] [i64] (sfuWitRt, 0#64, res, ()) m1
              (fun (c, ()) m2 => ∃ H2, LkHeapLeOn (sfRcReach cfg H1 (rcAdd1 R0 res)) H1 H2 ∧
                SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H2
                  (if c = 0#64 then rcAdd1 R0 res else rcAdd1 (rcAdd1 R0 res) c,
                    AllocMap.empty, emp) .empty [] 100 m2)
              (fun _ _ _ _ => False)))
        (fun _ _ _ _ => False) ∧
      -- 4b. `lk_reduce_nat_binop(BEQ=9, 1, 1)` -> `Bool.true`!
      Γ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (sfuWitRt, 0#64, 9#32, 3#64, 3#64, ()) m0
        (fun (res, ()) m1 => ∃ H1, LkHeapLeOn (sfRcReach cfg H R0) H H1 ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
            (if res = 0#64 then R0 else rcAdd1 R0 res, AllocMap.empty, emp) .empty [] 100 m1 ∧
          (res ≠ 0#64 → LiveExprIn H1 res (.const (lkStrName2 "Bool" "true") [])))
        (fun _ _ _ _ => False) ∧
      -- 4c. `[P1-1]` OVERFLOW `lk_reduce_nat_binop(SHL=14, 1, 2^34)` -> `res = 0#64 ∧ H' = H`
      --     under strict `SfUnifiedTcInvAt` (AND `0`-extra-hyp `SfUnifiedTcInvAtLe`)!
      Γ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (sfuWitRt, 0#64, 14#32, 3#64, lkBox (BitVec.ofNat 64 (2 ^ 34)), ()) m0
        (fun (res, ()) m1 => res = 0#64 ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
            (R0, AllocMap.empty, emp) .empty [] 100 m1)
        (fun _ _ _ _ => False) ∧
      Γ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (sfuWitRt, 0#64, 14#32, 3#64, lkBox (BitVec.ofNat 64 (2 ^ 34)), ()) m0
        (fun (res, ()) m1 => res = 0#64 ∧
          SfUnifiedTcInvAtLe cfg sfMissCodeSpecEnv SfFVarStore.empty H
            (R0, AllocMap.empty, emp) .empty [] 100 m1)
        (fun _ _ _ _ => False) ∧
      -- 5. POSITIVE HIT: `lk_tc_get_rec_rule_for(tc, pRv, pExprC)` -> `rP ≠ 0#64` (`rule0`)!
      Γ "lk_tc_get_rec_rule_for" [i64, i64, i64] [i64] (sfuWitTc, pRv, pExprC, ()) m0
        (fun (rP, ()) m' => m' = m0 ∧ rP ≠ 0#64 ∧
          ∃ rV, LiveRecRuleIn H rP rV ∧ rV ∈ rv.rules ∧ rV.ctor = c0)
        (fun _ _ _ _ => False) ∧
      -- 6. POSITIVE HIT: `lk_tc_is_constructor_app(tc, pExprC)` (non-empty `lkenv1`) -> `r = 1#32`!
      Γ "lk_tc_is_constructor_app" [i64, i64] [i32] (sfuWitTc, pExprC, ()) m0
        (fun (r, ()) m' => m' = m0 ∧ r = 1#32)
        (fun _ _ _ _ => False) ∧
      -- 7. POSITIVE HIT: `lk_tc_is_quot_name(pNmQM)` (`"Quot.mk"`) -> `r = 1#32`!
      Γ "lk_tc_is_quot_name" [i64] [i32] (pNmQM, ()) m0
        (fun (r, ()) m' => m' = m0 ∧ r = 1#32)
        (fun _ _ _ _ => False) := by
  refine ⟨sfAlgNatRecCompiledEnv_sound RoState.empty sfMissCodeSpecEnv sfMissCodeSpecEnv_mono,
    lk_alg_natrec_all7_mem_lkSfFullMod, ?_⟩
  obtain ⟨budC, oc, pNmQM, pExprC, pCInfo, pRv, H, m0, hNmQM, hExprC, hRv, hCap1, hInv0⟩ :=
    sfAlgWit_rec_base
  have hCal := sfAlgNatRecCalleeEnv_compiled sfMissCodeSpecEnv
  have hNat1 : LiveNatIn H 3#64 1 := Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; decide, rfl⟩)
  have hNat2 : LiveNatIn H 5#64 2 := Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; decide, rfl⟩)
  have hNat2p34 : LiveNatIn H (lkBox (BitVec.ofNat 64 (2 ^ 34))) (2 ^ 34) :=
    Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; decide, rfl⟩)
  have hLim2 : limbLenNat 2 ≠ lkMaxMpzLimbs := by unfold limbLenNat lkMaxMpzLimbs; decide
  have hLim3 : lkNatBinOpStrictOk 2#32 1 2 := fun _ => by
    unfold lkNatBinOpEval limbLenNat lkMaxMpzLimbs; decide
  have hLimBeq : lkNatBinOpStrictOk 9#32 1 1 := fun h => by rcases h with h | h | h | h <;> cases h
  have hOvShl : lkMaxMpzLimbs < limbLenNat (lkNatBinOpEval 14#32 1 (2 ^ 34)) :=
    shl_overflow_gt_max_r (2 ^ 34) (Nat.le_refl _)
  have hLimShl : lkNatBinOpStrictOk 14#32 1 (2 ^ 34) := fun _ => Nat.ne_of_gt hOvShl
  refine ⟨budC, oc, pNmQM, pExprC, pCInfo, pRv, H, m0, hInv0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · refine sfu_natSucc_ok hCal.hNatSucc hInv0 hNat1 hLim2 fun p H' m' hle hm' hp hSm => ?_
    have hp5 : p = 5#64 := hSm (by unfold lkMaxSmallNat; decide)
    subst hp5; rw [ite_eq_right (by decide)] at hm'
    exact ⟨rfl, H', hle, hm', (hp (by decide)).1⟩
  · refine sfuLe_natSucc_ok hCal.hNatSucc (SfUnifiedTcInvAt.to_le hInv0) hNat1
      fun p H' m' hle hm' hp hSm => ?_
    have hp5 : p = 5#64 := hSm (by unfold lkMaxSmallNat; decide)
    subst hp5; rw [ite_eq_right (by decide)] at hm'
    exact ⟨rfl, H', hle, hm', (hp (by decide)).1⟩
  · exact sfu_exprToNatVal_ok hCal.hExprToNatVal hInv0 hExprC fun val hv =>
      ⟨rfl, fun hne => let ⟨n, hn, _, _⟩ := hv hne; ⟨n, hn⟩⟩
  · exact sfu_natLitToCtor_ok hCal.hNatLitToCtor hInv0 hExprC fun r H' m' hle hm' _ =>
      ⟨H', hle, hm'⟩
  · refine sfu_reduceNatBinop_ok hCal.hReduceNatBinop hInv0 hNat1 hNat2 hLim3
      fun res H1 m1 hle1 hm1 _ hres => ⟨H1, hle1, hm1, fun hr0 => ?_⟩
    have hLit3 : LiveExprIn H1 res (.lit (.natVal 3)) :=
      (hres hr0).2.2.1 (Or.inl rfl)
    rw [ite_eq_right hr0] at hm1
    refine ⟨hLit3,
      sfu_exprToNatVal_ok hCal.hExprToNatVal hm1 hLit3 (fun v hv => fun hv0 =>
        let ⟨n, hn, _, htr⟩ := hv hv0; ⟨n, hn, htr _ .lit⟩),
      sfu_natLitToCtor_ok hCal.hNatLitToCtor hm1 hLit3 (fun c H2 m2 hle2 hm2 _ =>
        ⟨H2, hle2, hm2⟩)⟩
  · refine sfu_reduceNatBinop_ok hCal.hReduceNatBinop hInv0 hNat1 hNat1 hLimBeq
      fun res H1 m1 hle1 hm1 _ hres => ⟨H1, hle1, hm1, fun hr0 => ?_⟩
    simpa [lkNatPredEval] using (hres hr0).2.2.2 (Or.inl rfl)
  · refine sfu_reduceNatBinop_ok hCal.hReduceNatBinop hInv0 hNat1 hNat2p34 hLimShl
      fun res H1 m1 _ hm1 hOv _ => ?_
    obtain ⟨rfl, rfl⟩ := hOv (Or.inr (Or.inr (Or.inr rfl))) hOvShl
    rw [ite_eq_left rfl] at hm1; exact ⟨rfl, hm1⟩
  · refine sfuLe_reduceNatBinop_ok hCal.hReduceNatBinop (SfUnifiedTcInvAt.to_le hInv0)
      hNat1 hNat2p34 fun res H1 m1 _ hm1 hOv _ => ?_
    obtain ⟨rfl, rfl⟩ := hOv (Or.inr (Or.inr (Or.inr rfl))) hOvShl
    rw [ite_eq_left rfl] at hm1; exact ⟨rfl, hm1⟩
  · refine sfu_getRecRuleFor_ok hCal.hGetRecRuleFor hInv0 hRv hExprC fun rP hrP hHit => ?_
    have hrNe0 : rP ≠ 0#64 := hHit sfAlgWitC0 [] [] rfl ⟨sfAlgWitRule0, List.mem_cons_self, rfl⟩
    obtain ⟨rV, _, _, hL, hM, _, hEq⟩ := hrP hrNe0
    refine ⟨rfl, hrNe0, rV, hL, hM, ?_⟩
    dsimp only [sfAlgWitRv1] at hM; rw [List.mem_singleton] at hM; subst hM; rfl
  · exact sfu_isCtorApp_ok hCal.hIsCtorApp hInv0 hExprC fun r _ hHit =>
      ⟨rfl, hHit sfAlgWitC0 [] [] sfAlgWitCtorVal0 rfl
        (by simp [LkEnv.find?, sfAlgWitLkEnv1, sfAlgWitCInfo0]) hCap1⟩
  · exact sfu_isQuotName_ok hCal.hIsQuotName hInv0 hNmQM fun r h1 _ _ => ⟨rfl, h1.mpr rfl⟩

end

/-! ## 6. Direct `#assert_std3` Audit Guards (100% of Public Declarations) -/

#assert_std3 lkAlg_isQuotName_live
#assert_std3 sfu_isQuotName_ok
#assert_std3 lkAlg_isCtorApp_live
#assert_std3 sfu_isCtorApp_ok
#assert_std3 lkAlg_getRecRuleFor_live
#assert_std3 sfu_getRecRuleFor_ok
#assert_std3 sfAlgNatRecExtraFns
#assert_std3 sfAlgNatRecExtraSpecs
#assert_std3 sfAlgNatRecCompiledEnv
#assert_std3 SfAlgNatRecCalleeEnv
#assert_std3 sfAlgNatRecExtraFns_sub_lkSfFullMod
#assert_std3 sfAlgNatRecCompiledEnv_sound
#assert_std3 sfAlgNatRecCalleeEnv_compiled
#assert_std3 nv_algNatRec_all7_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
