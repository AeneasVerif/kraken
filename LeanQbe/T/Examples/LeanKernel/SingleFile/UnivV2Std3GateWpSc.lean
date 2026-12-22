/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdRo
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact Functional-Soundness WPs for Layer-1 `lkStd3CleanAxiom_fns` (`lk_sc_*`)
(`SingleFile/UnivV2Std3GateWpSc`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms,
`0` `unsafe`, `0` `maxHeartbeats`, `0` new open hypothesis structures) read-only total safety
AND exact functional soundness for all `15` canonical-axiom/name/expr predicates in
`Env/Std3CleanCacheC0.lean:lkStd3CleanAxiom_fns` (`lk_sc_str_eq_packed` ..
`lk_sc_check_canon_std3_axiom`), lifted directly into `sfCanonΓL1 lkSfRtLiveMod ro`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpSc

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Abstract Core.Name Core.Spec Core.ProofsNameLevel Core.ProofsNameLevelCtors
open Core.ProofsTwoZone Core.ProofsCoreAlgCommon
open Env.Spec Env.Std3CleanCacheC0 Env.ProofsUpstreamBase
open Accel.Hook.Spec Accel.Hook.ProofGateSpec
open Kernel FullWpCanon FullWpL1Env
open UnivHeapDen UnivCanonAxiomsWpBase UnivModeVTotalSafeRo
open UnivAddDeclLeafTotalSafeBase UnivLeafUpdQuotSafeUpdRo UnivArenaDriverWpBase
open UnivArenaDriverWpModeV
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Std3GateWpSc leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure Soundness Predicates & `LkDecodeObjsRo → UpNameAt` Bridge -/

/-- Exact predicate asserting `nm` is none of the 4 kernel `Quot` primitive names. -/
@[expose] def LkNameNotStdQuot (nm : LkName) : Prop :=
  nm ≠ lkStrName1 "Quot" ∧ nm ≠ lkStrName2 "Quot" "mk" ∧
  nm ≠ lkStrName2 "Quot" "lift" ∧ nm ≠ lkStrName2 "Quot" "ind"

/-- Exact `LkExpr` shape of `Quot.sound` accepted by `lk_sc_check_quot_sound_type`
(`Eq.{max 1 u}` in Lean 4.38 or `Eq.{u}` in Lean 4.37). -/
@[expose] def LkExprIsQuotSoundTypeAny (u : LkName) (ty : LkExpr) : Prop :=
  ∃ (eqLvl : LkLevel), (eqLvl = .max (.succ .zero) (.param u) ∨ eqLvl = .param u) ∧
  ∃ (n0 n1 nr0 nr1 n2 n3 n4 : LkName) (bi0 bi1 bir0 bir1 bi2 bi3 bi4 : LkBinderInfo),
    let relTy := LkExpr.forallE nr0 (.bvar 0) (.forallE nr1 (.bvar 1) (.sort .zero) bir1) bir0
    let qt := LkExpr.app (.app (.const (lkStrName1 "Quot") [.param u]) (.bvar 4)) (.bvar 3)
    let mkA :=
      LkExpr.app (.app (.app (.const (lkStrName2 "Quot" "mk") [.param u]) (.bvar 4)) (.bvar 3))
        (.bvar 2)
    let mkB :=
      LkExpr.app (.app (.app (.const (lkStrName2 "Quot" "mk") [.param u]) (.bvar 4)) (.bvar 3))
        (.bvar 1)
    ty = .forallE n0 (.sort (.param u)) (.forallE n1 relTy (.forallE n2 (.bvar 1)
      (.forallE n3 (.bvar 2) (.forallE n4 (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
        (.app (.app (.app (.const (lkStrName1 "Eq") [eqLvl]) qt) mkA) mkB)
        bi4) bi3) bi2) bi1) bi0

/-- Exact predicate verified by `lk_sc_check_canon_std3_axiom` on an `LkAxiomVal`. -/
@[expose] def LkAxiomIsCanonStd3Any (av : LkAxiomVal) : Prop :=
  av.isUnsafe = false ∧
  ((av.toConstantVal.name = lkStrName1 "propext" ∧ av.toConstantVal.levelParams = [] ∧
    LkExprIsPropextType av.toConstantVal.type) ∨
   (∃ u : LkName, u ≠ .anonymous ∧ av.toConstantVal.name = lkStrName2 "Quot" "sound" ∧
    av.toConstantVal.levelParams = [u] ∧ LkExprIsQuotSoundTypeAny u av.toConstantVal.type) ∨
   (∃ u : LkName, u ≠ .anonymous ∧ av.toConstantVal.name = lkStrName2 "Classical" "choice" ∧
    av.toConstantVal.levelParams = [u] ∧ LkExprIsChoiceType u av.toConstantVal.type))

theorem lkAxiomIsCanonStd3_of_any_438 {av : LkAxiomVal} (h : LkAxiomIsCanonStd3Any av)
    (h438 : ∀ u, av.toConstantVal.name = lkStrName2 "Quot" "sound" →
      av.toConstantVal.levelParams = [u] → LkExprIsQuotSoundTypeAny u av.toConstantVal.type →
      LkExprIsQuotSoundType u av.toConstantVal.type) :
    LkAxiomIsCanonStd3 av := by
  rcases h with ⟨hSafe, h1 | ⟨u, hu, hnm, hlps, hty⟩ | h3⟩
  · exact ⟨hSafe, Or.inl h1⟩
  · exact ⟨hSafe, Or.inr (Or.inl ⟨u, hu, hnm, hlps, h438 u hnm hlps hty⟩)⟩
  · exact ⟨hSafe, Or.inr (Or.inr h3)⟩

theorem sc_liveNat_eq_box_iff {H : LkHeapMap} {mObj : Mem 64} {p idx : BitVec 64} {n : Nat}
    (hRo : LkDecodeObjsRo H mObj) (hn : LiveNatIn H p n) :
    p = ((idx <<< 1) ||| 1#64) ↔ n = roBvarIdx idx := by
  have hscBox : isTaggedScalar ((idx <<< 1) ||| 1#64) = true := by
    unfold isTaggedScalar; simp only [bne_iff_ne, ne_eq]
    intro h0; have h0b := congrArg (fun x : BitVec 64 => x.getLsbD 0) h0; simp at h0b
  rcases hn with (⟨hle, rfl⟩ | ⟨hgt, eo, _, _, _, _, _, hHe, _, _, _, _, _, _, _⟩) |
      ⟨_, _, _, _, hP, _⟩
  · unfold lkMaxSmallNat at hle; unfold lkBox roBvarIdx
    constructor
    · intro heq
      have hsh := congrArg (fun x : BitVec 64 => (x >>> (1#64 : BitVec 64)).toNat) heq
      have hL : ((((BitVec.ofNat 64 n <<< 1) ||| 1#64) >>> (1#64 : BitVec 64))).toNat = n := by
        wnf; omega
      rw [hL] at hsh; exact hsh
    · intro heq; subst heq; rw [BitVec.ofNat_toNat]
      have hshL : ∀ a : BitVec 64, a <<< (1#64 : BitVec 64) = a <<< (1 : Nat) := fun a =>
        BitVec.eq_of_toNat_eq (by simp)
      have hshR : ∀ a : BitVec 64, a >>> (1#64 : BitVec 64) = a >>> (1 : Nat) := fun a =>
        BitVec.eq_of_toNat_eq (by simp)
      change (((idx <<< 1#64 ||| 1#64) >>> 1#64) <<< 1#64) ||| 1#64 = (idx <<< 1#64) ||| 1#64
      rw [hshL, hshR, hshL]
      apply BitVec.eq_of_getLsbD_eq; intro i hi64
      cases i with
      | zero => simp
      | succ j =>
        have h64 : 1 + j < 64 := by omega
        simp [hi64, h64]
  · have hns : isTaggedScalar p = false := by
      rcases hRo with ⟨_, _, _, owf, _, _⟩; exact (owf p eo hHe).2.1
    constructor
    · intro heq; rw [heq, hscBox] at hns; cases hns
    · intro heq; exfalso
      have hlt : roBvarIdx idx ≤ lkMaxSmallNat := by
        unfold roBvarIdx lkMaxSmallNat; wnf; omega
      omega
  · cases hP

theorem sc_liveNat_eq_const_iff {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {n k : Nat}
    (hRo : LkDecodeObjsRo H mObj) (hn : LiveNatIn H p n) (hk : k < 2 ^ 63) :
    p = lkBox (BitVec.ofNat 64 k) ↔ n = k := by
  have h1 := sc_liveNat_eq_box_iff (idx := BitVec.ofNat 64 k) hRo hn
  have hrb : roBvarIdx (BitVec.ofNat 64 k) = k := by
    unfold roBvarIdx; wnf; omega
  rw [hrb] at h1; exact h1

private theorem sc_bytes_u64_at24 {p h : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes (p + 24#64) (scalarToBytes i64 h) ⋆ R) m) :
    (cell64 (p + 24#64) h ⋆ R) m := by
  have heq : bytes (p + 24#64) (scalarToBytes i64 h) = cell64 (p + 24#64) h := by
    funext m'; rfl
  rwa [heq] at hm

private theorem sc_ro_liveStr_to_strMemAt {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {R : Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mObj) (hs : LiveStrIn H p bs) (hm : (Eq mObj ⋆ R) m) :
    lkStringMemAt p bs m := by
  obtain ⟨_, _, hfit, o, szN, arrCap, ulen, ho, _, hpay, hszEq⟩ := liveString_extract_lt hs
  obtain ⟨Fo, hFo⟩ := ro_obj_sep hRo ho hm
  dsimp only [LkHeapObj.atPtr] at hFo; rw [hpay, hszEq] at hFo
  dsimp only [LkObjPayload.atPtr] at hFo
  have hsp : bytes (p + 32#64) (bs ++ [0]) =
      (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) := by
    unfold bytes; exact Mem.At_append_sep bs [0] (p + 32#64) (by simp; omega)
  rw [hsp] at hFo
  exact ⟨hfit, _, by fperm hFo⟩

private theorem sc_ro_liveNat_to_upNatAt {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64}
    {n : Nat} {R : Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mObj) (hn : LiveNatIn H p n) (hm : (Eq mObj ⋆ R) m) :
    UpNatAt m p n := by
  unfold UpNatAt
  rcases hn with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, hHe, htag, hpay,
      hdne, hsz, hpos, hlast, hval⟩) | ⟨_, _, _, _, hP, _⟩
  · rw [ite_eq_left hle]
  · rw [ite_eq_right (by omega : ¬ n ≤ lkMaxSmallNat)]
    have ⟨hne, hns, hmpz⟩ :
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧
        (limbs.length < 2 ^ 31 ∧ mpA.toNat < 2 ^ 31 ∧
          (mpD ≠ 0#64 → mpS.toNat = limbs.length ∧ 0 < limbs.length)) := by
      rcases hRo with ⟨_, _, _, owf, mpzWf, _⟩
      exact ⟨(owf p eo hHe).1, (owf p eo hHe).2.1, mpzWf p eo mpA mpS mpD limbs lcap hHe hpay⟩
    obtain ⟨Fo, hFo⟩ := ro_obj_sep hRo hHe hm
    dsimp only [LkHeapObj.atPtr] at hFo; rw [hpay] at hFo; dsimp only [LkObjPayload.atPtr] at hFo
    rw [ite_eq_right hdne] at hFo
    have hmpSEq : BitVec.ofNat 32 limbs.length = mpS := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), (hmpz.2.2 hdne).1]
    refine ⟨hne, hns, limbs, mpD, hpos, hmpz.1, hlast, hval,
      ⟨_, by rw [hmpSEq]; framecalc using hFo⟩,
      ⟨_, by framecalc using hFo⟩,
      fun i hi => ?_⟩
    have hArr : (array64 mpD limbs ⋆
        (LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ cell (t := i32) (p + 8#64) mpA ⋆
         cell (t := i32) (p + 12#64) mpS ⋆ cell64 (p + 16#64) mpD ⋆
         region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (lcap - limbs.length * 8) ⋆
         region (p + 24#64) (eo.cap - 24) ⋆ Fo)) m := by framecalc using hFo
    rw [array64_focus mpD limbs hi, sep_assoc] at hArr
    have hoff : mpD + BitVec.ofNat 64 (i * 8) = mpD + BitVec.ofNat 64 (8 * i) := by
      congr 1; rw [Nat.mul_comm]
    rw [hoff]; exact ⟨_, hArr⟩
  · cases hP

/-- Direct read-only `UpNameAt` projection from `LkDecodeObjsRo H mObj` (`0` extra MPZ bounds!). -/
theorem lkDecodeObjsRo_to_upNameAt {H : LkHeapMap} {mObj m : Mem 64} {R : Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mObj) (hm : (Eq mObj ⋆ R) m) :
    ∀ {p : BitVec 64} {nm : LkName}, LiveNameIn H p nm → UpNameAt m p nm
  | _, .anonymous, h => h
  | p, .str pre bs, ⟨pp, sp, hC, hpre, hs⟩ => by
    obtain ⟨hpNe, hpNs, o, ho, htag, _, hpay⟩ := liveCtor_extract_lt hC
    obtain ⟨Fo, hFo⟩ := ro_obj_sep hRo ho hm
    dsimp only [LkHeapObj.atPtr] at hFo; rw [hpay] at hFo; dsimp only [LkObjPayload.atPtr] at hFo
    rw [array64_cons, array64_cons, array64_nil,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show [pp, sp].length = 2 from rfl,
      show p + BitVec.ofNat 64 (8 + 2 * 8) = p + 24#64 from rfl] at hFo
    have htag8 : o.hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
    have h24 : (cell64 (p + 24#64) (LkName.str pre bs).hash ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) sp ⋆
         region (p + BitVec.ofNat 64
             (8 + 2 * 8 + (scalarToBytes i64 (LkName.str pre bs).hash).length))
           (o.cap - (8 + 2 * 8 + (scalarToBytes i64 (LkName.str pre bs).hash).length)) ⋆ Fo)) m :=
      sc_bytes_u64_at24 (by framecalc using hFo)
    exact ⟨hpNe, hpNs, ⟨o.hdr, htag8, _, by framecalc using hFo⟩, pp, sp,
      ⟨_, by framecalc using hFo⟩, ⟨_, by framecalc using hFo⟩, ⟨_, h24⟩,
      lkDecodeObjsRo_to_upNameAt hRo hm hpre, sc_ro_liveStr_to_strMemAt hRo hs hm⟩
  | p, .num pre n, ⟨pp, np, hC, hpre, hn⟩ => by
    obtain ⟨hpNe, hpNs, o, ho, htag, _, hpay⟩ := liveCtor_extract_lt hC
    obtain ⟨Fo, hFo⟩ := ro_obj_sep hRo ho hm
    dsimp only [LkHeapObj.atPtr] at hFo; rw [hpay] at hFo; dsimp only [LkObjPayload.atPtr] at hFo
    rw [array64_cons, array64_cons, array64_nil,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show [pp, np].length = 2 from rfl,
      show p + BitVec.ofNat 64 (8 + 2 * 8) = p + 24#64 from rfl] at hFo
    have htag8 : o.hdr.tag = 2#8 := BitVec.eq_of_toNat_eq htag
    have h24 : (cell64 (p + 24#64) (LkName.num pre n).hash ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) np ⋆
         region (p + BitVec.ofNat 64
             (8 + 2 * 8 + (scalarToBytes i64 (LkName.num pre n).hash).length))
           (o.cap - (8 + 2 * 8 + (scalarToBytes i64 (LkName.num pre n).hash).length)) ⋆ Fo)) m :=
      sc_bytes_u64_at24 (by framecalc using hFo)
    exact ⟨hpNe, hpNs, ⟨o.hdr, htag8, _, by framecalc using hFo⟩, pp, np,
      ⟨_, by framecalc using hFo⟩, ⟨_, by framecalc using hFo⟩, ⟨_, h24⟩,
      lkDecodeObjsRo_to_upNameAt hRo hm hpre, sc_ro_liveNat_to_upNatAt hRo hn hm⟩

/-! ## 2. Exact Functional-Soundness WPs for `lk_sc_str_eq_packed` .. `lk_sc_expr_is_const1_lvl` -/

private theorem sc_packedBytes_len (sz : Nat) (w0 w1 : BitVec 64) :
    (packedBytes sz w0 w1).length = sz := by
  simp [packedBytes]

private theorem sc_packedBytes_get {sz i : Nat} (w0 w1 : BitVec 64) (hi : i < sz) :
    (packedBytes sz w0 w1)[i]'(by rw [sc_packedBytes_len]; exact hi) =
      UInt8.ofNat ((((if i < 8 then w0 else w1) >>>
        BitVec.ofNat 64 (if i < 8 then i * 8 else (i - 8) * 8)) &&& 255#64).toNat) := by
  simp [packedBytes]

private theorem sc_byte_eq_packed_iff (b : UInt8) (w0 w1 : BitVec 64) {i sz : Nat}
    (hi : i < sz) (hsz : sz ≤ 16) :
    ((b.toBitVec.setWidth 32).setWidth 64 =
      if (BitVec.ofNat 64 i).ult 8 = true then
        (w0 >>> (BitVec.ofNat 64 i <<< 3)) &&& 255
      else (w1 >>> ((BitVec.ofNat 64 i - 8) <<< 3)) &&& 255) ↔
    b = (packedBytes sz w0 w1)[i]'(by rw [sc_packedBytes_len]; exact hi) := by
  rw [sc_packedBytes_get w0 w1 hi]
  have hsh : ∀ k : Nat, k < 8 →
      (BitVec.ofNat 64 k <<< 3) = BitVec.ofNat 64 (k * 8) := fun k hk => by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  have hsh2 : ¬ i < 8 → ((BitVec.ofNat 64 i - 8) <<< 3) =
      BitVec.ofNat 64 ((i - 8) * 8) := fun hge => by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  have hult8 : ((BitVec.ofNat 64 i).ult 8 = true) ↔ i < 8 := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show (8 : BitVec 64).toNat = 8 from rfl, decide_eq_true_eq]
  have hblt : b.toNat < 256 := by rw [← UInt8.toNat_toBitVec]; exact b.toBitVec.isLt
  have hlhs : ((b.toBitVec.setWidth 32).setWidth 64).toNat = b.toNat := by
    simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
  have hMod : ∀ w sh : BitVec 64, ((w >>> sh) &&& 255#64).toNat < 256 := fun w sh => by
    rw [BitVec.toNat_and]
    have h := Nat.and_le_right (n := (w >>> sh).toNat) (m := (255#64 : BitVec 64).toNat)
    have h255 : (255#64 : BitVec 64).toNat = 255 := rfl; omega
  have h256 : (2 : Nat) ^ 8 = 256 := rfl
  by_cases hi8 : i < 8
  · rw [ite_eq_left (hult8.mpr hi8), ite_eq_left hi8, ite_eq_left hi8, hsh i hi8]
    have hrlt := hMod w0 (BitVec.ofNat 64 (i * 8))
    constructor
    · intro h; have ht := congrArg BitVec.toNat h; rw [hlhs] at ht
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec, UInt8.toNat_ofNat', h256,
          Nat.mod_eq_of_lt hrlt, ht]; rfl))
    · intro h; subst h; apply BitVec.eq_of_toNat_eq
      rw [hlhs, UInt8.toNat_ofNat', h256, Nat.mod_eq_of_lt hrlt]; rfl
  · rw [ite_eq_right (fun h => hi8 (hult8.mp h)), ite_eq_right hi8, ite_eq_right hi8, hsh2 hi8]
    have hrlt := hMod w1 (BitVec.ofNat 64 ((i - 8) * 8))
    constructor
    · intro h; have ht := congrArg BitVec.toNat h; rw [hlhs] at ht
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec, UInt8.toNat_ofNat', h256,
          Nat.mod_eq_of_lt hrlt, ht]; rfl))
    · intro h; subst h; apply BitVec.eq_of_toNat_eq
      rw [hlhs, UInt8.toNat_ofNat', h256, Nat.mod_eq_of_lt hrlt]; rfl

@[expose] def lkScStrEqPackedSoundSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (s, sz, w0, w1, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (bs : List UInt8) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveStrIn H s bs ∧ (Eq mObj ⋆ R) m ∧
      Q (if 1 ≤ sz.toNat ∧ sz.toNat ≤ 16 ∧ (bs ++ [0] == packedBytes sz.toNat w0 w1) = true
         then 1#32 else 0#32, ()) m

theorem lk_sc_str_eq_packed_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec) :
    ∀ xs m Q X, lkScStrEqPackedSoundSpec xs m Q X →
      Func.wp Γ lk_sc_str_eq_packed.body xs m Q X := by
  dsimp [lk_sc_str_eq_packed]
  rintro ⟨s, sz, w0, w1, ⟨⟩⟩ m Q X ⟨H, mObj, bs, R, hRo, hs, hm, hQ⟩
  unfold Func.wp lk_sc_str_eq_packed_body
  obtain ⟨hne, hns, hlt64, o, szN, arrCap, ulen, ho, htag, hpay, hszEq⟩ := liveString_extract_lt hs
  have hev : (s &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
  obtain ⟨Fo, hFo⟩ := ro_obj_sep hRo ho hm
  by_cases hszBad : sz = 0#64 ∨ (16#64 : BitVec 64).ult sz = true
  · have hno : ¬ (1 ≤ sz.toNat ∧ sz.toNat ≤ 16 ∧
        (bs ++ [0] == packedBytes sz.toNat w0 w1) = true) := by
      intro ⟨h1, h2, _⟩; rcases hszBad with rfl | hgt
      · simp at h1
      · simp [BitVec.ult] at hgt; omega
    rw [ite_eq_right hno] at hQ
    rcases hszBad with rfl | hgt
    · c0_hsteps; exact hQ
    · have hszNe : sz ≠ 0#64 := fun hz => by subst hz; simp [BitVec.ult] at hgt
      c0_hsteps; exact hQ
  · have hszNe : sz ≠ 0#64 := fun h => hszBad (Or.inl h)
    have hult16 : (16#64 : BitVec 64).ult sz = false := by
      cases h : (16#64 : BitVec 64).ult sz
      · rfl
      · exact absurd (Or.inr h) hszBad
    have hszGe1 : 1 ≤ sz.toNat :=
      Classical.byContradiction fun h => hszNe (BitVec.eq_of_toNat_eq (by simp; omega))
    have hszLe16 : sz.toNat ≤ 16 := by simp [BitVec.ult] at hult16; omega
    c0_hsteps
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by rw [hns]; decide)]
    obtain ⟨Fh, hFh⟩ := lkHeapObj_hdr_sep hFo
    refine ⟨o.hdr, Fh, hFh, ?_⟩
    have ht249 : o.hdr.tag.setWidth 32 = 249#32 := by
      dsimp only [lkTagString] at htag; apply BitVec.eq_of_toNat_eq; wnf; omega
    rw [ht249]; c0_hsteps
    apply wp_call_of_spec; apply hSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
    dsimp only [LkHeapObj.atPtr] at hFo; rw [hpay] at hFo; dsimp only [LkObjPayload.atPtr] at hFo
    refine ⟨BitVec.ofNat 64 szN, _, by framecalc using hFo, ?_⟩
    by_cases heqSz : BitVec.ofNat 64 szN = sz
    · rw [heqSz]
      have hszBs : (bs ++ [0]).length = sz.toNat := by
        have ht := congrArg BitVec.toNat heqSz
        rw [hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length + 1 < 2 ^ 64)] at ht
        simp [ht]
      have hpbLen : (packedBytes sz.toNat w0 w1).length = sz.toNat := sc_packedBytes_len _ _ _
      obtain ⟨Fstr, hBytes⟩ : ∃ Fstr, (bytes (s + 32#64) (bs ++ [0]) ⋆ Fstr) m :=
        ⟨_, by framecalc using hFo⟩
      c0_hsteps_nogrp
      refine wp_while_record_pure (ts := [i64]) (α := BitVec 64) (fun i => (i, ()))
        (fun i => sz.toNat - i.toNat)
        (fun i => i.toNat ≤ sz.toNat ∧
          ∀ j (hj : j < i.toNat) (hjs : j < sz.toNat),
            (bs ++ [0])[j]'(by rw [hszBs]; exact hjs) =
              (packedBytes sz.toNat w0 w1)[j]'(by rw [hpbLen]; exact hjs))
        (fun _ hL => hL 0#64 ⟨Nat.zero_le _, fun _ h _ => by cases h⟩)
        fun _ i ⟨hile, hpref⟩ ih => ?_
      by_cases hilt : i.toNat < sz.toNat
      · have hultI : i.ult sz = true := by simp [BitVec.ult, hilt]
        have hblen : i.toNat < (bs ++ [0]).length := by omega
        obtain ⟨Fb, hFb⟩ := Core.ProofsNameLevelCtors.bytes_get_cell hblen (by omega) hBytes
        have haddr : s + 32#64 + i = s + 32#64 + BitVec.ofNat 64 i.toNat := by
          congr 1; exact BitVec.eq_of_toNat_eq (by wnf; omega)
        have hiEq : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq (by wnf; omega)
        have hEqIff := sc_byte_eq_packed_iff ((bs ++ [0])[i.toNat]'hblen) w0 w1 hilt hszLe16
        rw [hiEq] at hEqIff
        by_cases hmatch : (bs ++ [0])[i.toNat]'hblen =
            (packedBytes sz.toNat w0 w1)[i.toNat]'(by omega)
        · have hbw := hEqIff.mpr hmatch
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by wnf; omega
          by_cases hi8 : i.toNat < 8
          · have hult8 : i.ult 8 = true := by simp [BitVec.ult, hi8]
            rw [ite_eq_left hult8] at hbw
            have hR : (w0 >>> ((BitVec.ofNat 64 (8 * i.toNat)).toNat % 64)) &&& 255 =
                (w0 >>> (i <<< 3)) &&& 255 := by
              congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
            c0_hsteps; apply wp_call_of_spec; apply hAt
            dsimp only [vals, Arg.val, lkStringByteAtSpec]
            refine ⟨((bs ++ [0])[i.toNat]'hblen).toBitVec, Fb, by rwa [haddr], ?_⟩
            wp_unfold; rw [hbw, ← hR]; exact ⟨fun h => absurd rfl h, fun _ =>
              ih (i + 1#64) (by rw [hi1]; omega) ⟨by rw [hi1]; omega, fun j hj hjs => by
                rw [hi1] at hj
                by_cases hji : j < i.toNat
                · exact hpref j hji hjs
                · have hjeq : j = i.toNat := by omega
                  subst hjeq; exact hmatch⟩⟩
          · have hult8 : i.ult 8 = false := by simp [BitVec.ult]; omega
            rw [ite_eq_right (by rw [hult8]; decide)] at hbw
            have hR : (w1 >>> ((BitVec.ofNat 64 (8 * (i - 8).toNat)).toNat % 64)) &&& 255 =
                (w1 >>> ((i - 8) <<< 3)) &&& 255 := by
              congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
            c0_hsteps; apply wp_call_of_spec; apply hAt
            dsimp only [vals, Arg.val, lkStringByteAtSpec]
            refine ⟨((bs ++ [0])[i.toNat]'hblen).toBitVec, Fb, by rwa [haddr], ?_⟩
            wp_unfold; rw [hbw, ← hR]; exact ⟨fun h => absurd rfl h, fun _ =>
              ih (i + 1#64) (by rw [hi1]; omega) ⟨by rw [hi1]; omega, fun j hj hjs => by
                rw [hi1] at hj
                by_cases hji : j < i.toNat
                · exact hpref j hji hjs
                · have hjeq : j = i.toNat := by omega
                  subst hjeq; exact hmatch⟩⟩
        · clear ih
          have hno : ¬ (1 ≤ sz.toNat ∧ sz.toNat ≤ 16 ∧
              (bs ++ [0] == packedBytes sz.toNat w0 w1) = true) := by
            intro ⟨_, _, hbeq⟩
            have heq := beq_iff_eq.mp hbeq
            exact hmatch (by simp [heq])
          rw [ite_eq_right hno] at hQ
          have hneW : _ ≠ _ := fun h => hmatch (hEqIff.mp h)
          by_cases hi8 : i.toNat < 8
          · have hult8 : i.ult 8 = true := by simp [BitVec.ult, hi8]
            rw [ite_eq_left hult8] at hneW
            have hR : (w0 >>> ((BitVec.ofNat 64 (8 * i.toNat)).toNat % 64)) &&& 255 =
                (w0 >>> (i <<< 3)) &&& 255 := by
              congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
            c0_hsteps; apply wp_call_of_spec; apply hAt
            dsimp only [vals, Arg.val, lkStringByteAtSpec]
            refine ⟨((bs ++ [0])[i.toNat]'hblen).toBitVec, Fb, by rwa [haddr], ?_⟩
            wp_unfold; refine ⟨fun _ => hQ, fun h => absurd ?_ hneW⟩
            rw [← hR]; exact h
          · have hult8 : i.ult 8 = false := by simp [BitVec.ult]; omega
            rw [ite_eq_right (by rw [hult8]; decide)] at hneW
            have hR : (w1 >>> ((BitVec.ofNat 64 (8 * (i - 8).toNat)).toNat % 64)) &&& 255 =
                (w1 >>> ((i - 8) <<< 3)) &&& 255 := by
              congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
            c0_hsteps; apply wp_call_of_spec; apply hAt
            dsimp only [vals, Arg.val, lkStringByteAtSpec]
            refine ⟨((bs ++ [0])[i.toNat]'hblen).toBitVec, Fb, by rwa [haddr], ?_⟩
            wp_unfold; refine ⟨fun _ => hQ, fun h => absurd ?_ hneW⟩
            rw [← hR]; exact h
      · clear ih
        have hieq : i.toNat = sz.toNat := by omega
        have hultI : i.ult sz = false := by simp [BitVec.ult]; omega
        have hlistEq : bs ++ [0] = packedBytes sz.toNat w0 w1 :=
          List.ext_getElem (by omega) fun j hj1 hj2 => hpref j (by omega) (by omega)
        rw [ite_eq_left ⟨hszGe1, hszLe16, beq_iff_eq.mpr hlistEq⟩] at hQ
        c0_hsteps; exact hQ
    · have hno : ¬ (1 ≤ sz.toNat ∧ sz.toNat ≤ 16 ∧
          (bs ++ [0] == packedBytes sz.toNat w0 w1) = true) := by
        intro ⟨_, _, hbeq⟩
        have hlen := congrArg List.length (beq_iff_eq.mp hbeq)
        rw [sc_packedBytes_len] at hlen
        simp only [List.length_append, List.length_singleton] at hlen
        exact heqSz (BitVec.eq_of_toNat_eq (by wnf; omega))
      rw [ite_eq_right hno] at hQ
      c0_hsteps; exact hQ

@[expose] def lkScNameIsStr1SoundSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (nm, sz, w0, w1, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (nmV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveNameIn H nm nmV ∧ (Eq mObj ⋆ R) m ∧
      Q (if roNameIsStr1Pure (lkNameToRo nmV) sz w0 w1 then 1#32 else 0#32, ()) m

theorem lk_sc_name_is_str1_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStr : Γ.Has "lk_sc_str_eq_packed" lkScStrEqPackedSoundSpec) :
    ∀ xs m Q X, lkScNameIsStr1SoundSpec xs m Q X →
      Func.wp Γ lk_sc_name_is_str1.body xs m Q X := by
  dsimp [lk_sc_name_is_str1]
  rintro ⟨nm, sz, w0, w1, ⟨⟩⟩ m Q X ⟨H, mObj, nmV, R, hRo, hnm, hm, hQ⟩
  unfold Func.wp lk_sc_name_is_str1_body
  cases nmV with
  | anonymous =>
    rw [LiveNameIn, LkName.Realizes] at hnm; subst hnm
    have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    simp only [lkNameToRo, roNameIsStr1Pure, Bool.false_eq_true, ↓reduceIte] at hQ
    c0_hsteps; exact hQ
  | num pre k =>
    rcases hnm with ⟨_, _, hC, _⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (nm &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    simp only [lkNameToRo, roNameIsStr1Pure, Bool.false_eq_true, ↓reduceIte] at hQ
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hC hm ?_; c0_hsteps; exact hQ
  | str pre s =>
    rcases hnm with ⟨pp, sp, hC, hpre, hs⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (nm &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hC hm ?_; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hC hm ?_
    cases pre with
    | anonymous =>
      rw [LkName.Realizes] at hpre; subst hpre; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get1 hRo hC hm ?_
      apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, lkScStrEqPackedSoundSpec]
      refine ⟨H, mObj, s, R, hRo, hs, hm, ?_⟩
      c0_hsteps
      simpa only [lkNameToRo, roNameIsStr1Pure, Bool.and_eq_true, decide_eq_true_eq,
        and_assoc] using hQ
    | str _ _ | num _ _ =>
      rcases hpre with ⟨_, _, hCp, _⟩
      obtain ⟨_, hnsp, _⟩ := liveCtor_extract_lt hCp
      have hppNe : pp ≠ 1#64 := fun h => by rw [h] at hnsp; simp [isTaggedScalar] at hnsp
      simp only [lkNameToRo, roNameIsStr1Pure, Bool.false_eq_true, ↓reduceIte] at hQ
      c0_hsteps; exact hQ

@[expose] def lkScNameIsStr2SoundSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (nm, pSz, pW0, pW1, sSz, sW0, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (nmV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveNameIn H nm nmV ∧ (Eq mObj ⋆ R) m ∧
      Q (if roNameIsStr2Pure (lkNameToRo nmV) pSz pW0 pW1 sSz sW0 then 1#32 else 0#32, ()) m

theorem lk_sc_name_is_str2_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStr : Γ.Has "lk_sc_str_eq_packed" lkScStrEqPackedSoundSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec) :
    ∀ xs m Q X, lkScNameIsStr2SoundSpec xs m Q X →
      Func.wp Γ lk_sc_name_is_str2.body xs m Q X := by
  dsimp [lk_sc_name_is_str2]
  rintro ⟨nm, pSz, pW0, pW1, sSz, sW0, ⟨⟩⟩ m Q X ⟨H, mObj, nmV, R, hRo, hnm, hm, hQ⟩
  unfold Func.wp lk_sc_name_is_str2_body
  cases nmV with
  | anonymous =>
    rw [LiveNameIn, LkName.Realizes] at hnm; subst hnm
    have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    simp only [lkNameToRo, roNameIsStr2Pure, Bool.false_eq_true, ↓reduceIte] at hQ
    c0_hsteps; exact hQ
  | num _ _ =>
    rcases hnm with ⟨_, _, hC, _⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (nm &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    simp only [lkNameToRo, roNameIsStr2Pure, Bool.false_eq_true, ↓reduceIte] at hQ
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hC hm ?_; c0_hsteps; exact hQ
  | str pre s =>
    rcases hnm with ⟨pp, sp, hC, hpre, hs⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (nm &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hC hm ?_; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hC hm ?_
    apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
    refine ⟨H, mObj, pre, R, hRo, hpre, hm, ?_⟩
    by_cases hp : roNameIsStr1Pure (lkNameToRo pre) pSz pW0 pW1 = true
    · rw [ite_eq_left hp]; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get1 hRo hC hm ?_
      apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, lkScStrEqPackedSoundSpec]
      refine ⟨H, mObj, s, R, hRo, hs, hm, ?_⟩
      c0_hsteps
      cases pre with
      | str pre2 p =>
        cases pre2 with
        | anonymous =>
          simp only [lkNameToRo, roNameIsStr1Pure, Bool.and_eq_true, decide_eq_true_eq] at hp
          have hEq : (roNameIsStr2Pure (lkNameToRo (.str (.str .anonymous p) s)) pSz pW0 pW1 sSz
              sW0 = true) ↔ (1 ≤ sSz.toNat ∧ sSz.toNat ≤ 16 ∧
              (s ++ [0] == packedBytes sSz.toNat sW0 0) = true) := by
            simp [lkNameToRo, roNameIsStr2Pure, hp.1, hp.2, and_assoc]
          by_cases hsok : 1 ≤ sSz.toNat ∧ sSz.toNat ≤ 16 ∧
              (s ++ [0] == packedBytes sSz.toNat sW0 0) = true
          · rw [ite_eq_left hsok]; rw [ite_eq_left (hEq.mpr hsok)] at hQ; exact hQ
          · rw [ite_eq_right hsok]; rw [ite_eq_right (fun h => hsok (hEq.mp h))] at hQ; exact hQ
        | str _ _ | num _ _ => simp [lkNameToRo, roNameIsStr1Pure] at hp
      | anonymous | num _ _ => simp [lkNameToRo, roNameIsStr1Pure] at hp
    · rw [ite_eq_right hp]
      have hno : roNameIsStr2Pure (lkNameToRo (.str pre s)) pSz pW0 pW1 sSz sW0 = false := by
        cases pre with
        | str pre2 p =>
          cases pre2 with
          | anonymous =>
            simp only [lkNameToRo, roNameIsStr1Pure, Bool.and_eq_true, decide_eq_true_eq,
              not_and] at hp
            simp only [lkNameToRo, roNameIsStr2Pure, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            by_cases h1 : 1 ≤ pSz.toNat ∧ pSz.toNat ≤ 16
            · left; left; right
              cases hb : (p ++ [0] == packedBytes pSz.toNat pW0 pW1)
              · rfl
              · exact absurd hb (hp h1)
            · left; left; left; exact h1
          | str _ _ | num _ _ => rfl
        | anonymous | num _ _ => rfl
      rw [hno] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
      c0_hsteps; exact hQ

private theorem sc_pb_quot :
    packedBytes (5 : BitVec 64).toNat 0x00000000746F7551 0 =
      "Quot".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

private theorem sc_pb_mk :
    packedBytes (3 : BitVec 64).toNat 0x0000000000006B6D 0 =
      "mk".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

private theorem sc_pb_lift :
    packedBytes (5 : BitVec 64).toNat 0x000000007466696C 0 =
      "lift".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

private theorem sc_pb_ind :
    packedBytes (4 : BitVec 64).toNat 0x0000000000646E69 0 =
      "ind".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

@[expose] def lkScStdQuotTagSoundSpec : Spec [i64] [i32] :=
  fun (nm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (nmV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveNameIn H nm nmV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ↔ LkNameNotStdQuot nmV) → Q (r, ()) m

theorem lk_sc_std_quot_tag_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStr : Γ.Has "lk_sc_str_eq_packed" lkScStrEqPackedSoundSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec) :
    ∀ xs m Q X, lkScStdQuotTagSoundSpec xs m Q X →
      Func.wp Γ lk_sc_std_quot_tag.body xs m Q X := by
  dsimp [lk_sc_std_quot_tag]
  rintro ⟨nm, ⟨⟩⟩ m Q X ⟨H, mObj, nmV, R, hRo, hnm, hm, hQ⟩
  unfold Func.wp lk_sc_std_quot_tag_body
  cases nmV with
  | anonymous =>
    rw [LiveNameIn, LkName.Realizes] at hnm; subst hnm
    have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    c0_hsteps
    exact hQ 0#32 ⟨fun _ => by simp [LkNameNotStdQuot, lkStrName1, lkStrName2], fun _ => rfl⟩
  | num _ _ =>
    rcases hnm with ⟨_, _, hC, _⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (nm &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hC hm ?_; c0_hsteps
    exact hQ 0#32 ⟨fun _ => by simp [LkNameNotStdQuot, lkStrName1, lkStrName2], fun _ => rfl⟩
  | str pre s =>
    rcases hnm with ⟨pp, sp, hC, hpre, hs⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (nm &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hC hm ?_; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hC hm ?_
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC hm ?_
    cases pre with
    | anonymous =>
      rw [LkName.Realizes] at hpre; subst hpre; c0_hsteps
      apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, lkScStrEqPackedSoundSpec]
      refine ⟨H, mObj, s, R, hRo, hs, hm, ?_⟩
      by_cases hq : s = "Quot".toUTF8.toList
      · rw [ite_eq_left ⟨by decide, by decide, by rw [hq, sc_pb_quot]; simp⟩]
        c0_hsteps
        exact hQ 1#32 ⟨(fun h => by cases h), fun h => absurd (by rw [hq]; rfl) h.1⟩
      · have hno : ¬ (1 ≤ (5 : BitVec 64).toNat ∧ (5 : BitVec 64).toNat ≤ 16 ∧
            (s ++ [0] == packedBytes (5 : BitVec 64).toNat 0x00000000746F7551 0) = true) :=
          fun ⟨_, _, hb⟩ => hq (List.append_cancel_right
            (by rw [sc_pb_quot] at hb; exact beq_iff_eq.mp hb))
        rw [ite_eq_right hno]; c0_hsteps
        exact hQ 0#32 ⟨fun _ => ⟨fun h => hq (by injection h),
          by simp [lkStrName2, lkStrName1], by simp [lkStrName2, lkStrName1],
          by simp [lkStrName2, lkStrName1]⟩, fun _ => rfl⟩
    | str pre2 p =>
      rcases hpre with ⟨_, _, hCp, _, _⟩
      obtain ⟨_, hnsp, _⟩ := liveCtor_extract_lt hCp
      have hppNe : pp ≠ 1#64 := fun h => by rw [h] at hnsp; simp [isTaggedScalar] at hnsp
      c0_hsteps; apply wp_call_of_spec; apply hS1
      dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
      refine ⟨H, mObj, .str pre2 p, R, hRo, ⟨_, _, hCp, ‹_›, ‹_›⟩, hm, ?_⟩
      by_cases hpq : roNameIsStr1Pure (lkNameToRo (.str pre2 p)) 5 0x00000000746F7551 0 = true
      · have hpreEqQ : LkName.str pre2 p = lkStrName1 "Quot" := by
          cases pre2 with
          | anonymous =>
            simp only [lkNameToRo, roNameIsStr1Pure, Bool.and_eq_true, sc_pb_quot] at hpq
            have hpe := List.append_cancel_right (beq_iff_eq.mp hpq.2)
            rw [hpe]; rfl
          | str _ _ | num _ _ => simp [lkNameToRo, roNameIsStr1Pure] at hpq
        rw [ite_eq_left hpq]; c0_hsteps
        apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, lkScStrEqPackedSoundSpec]
        refine ⟨H, mObj, s, R, hRo, hs, hm, ?_⟩
        by_cases hmk : s = "mk".toUTF8.toList
        · rw [ite_eq_left ⟨by decide, by decide, by rw [hmk, sc_pb_mk]; simp⟩]
          c0_hsteps
          exact hQ 2#32 ⟨(fun h => by cases h), fun h => absurd (by rw [hpreEqQ, hmk]; rfl) h.2.1⟩
        · have hnoMk : ¬ (1 ≤ (3 : BitVec 64).toNat ∧ (3 : BitVec 64).toNat ≤ 16 ∧
              (s ++ [0] == packedBytes (3 : BitVec 64).toNat 0x0000000000006B6D 0) = true) :=
            fun ⟨_, _, hb⟩ => hmk (List.append_cancel_right
              (by rw [sc_pb_mk] at hb; exact beq_iff_eq.mp hb))
          rw [ite_eq_right hnoMk]; c0_hsteps
          apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, lkScStrEqPackedSoundSpec]
          refine ⟨H, mObj, s, R, hRo, hs, hm, ?_⟩
          by_cases hlf : s = "lift".toUTF8.toList
          · rw [ite_eq_left ⟨by decide, by decide, by rw [hlf, sc_pb_lift]; simp⟩]
            c0_hsteps
            exact hQ 3#32 ⟨(fun h => by cases h),
              fun h => absurd (by rw [hpreEqQ, hlf]; rfl) h.2.2.1⟩
          · have hnoLf : ¬ (1 ≤ (5 : BitVec 64).toNat ∧ (5 : BitVec 64).toNat ≤ 16 ∧
                (s ++ [0] == packedBytes (5 : BitVec 64).toNat 0x000000007466696C 0) = true) :=
              fun ⟨_, _, hb⟩ => hlf (List.append_cancel_right
                (by rw [sc_pb_lift] at hb; exact beq_iff_eq.mp hb))
            rw [ite_eq_right hnoLf]; c0_hsteps
            apply wp_call_of_spec; apply hStr; dsimp only [vals, Arg.val, lkScStrEqPackedSoundSpec]
            refine ⟨H, mObj, s, R, hRo, hs, hm, ?_⟩
            by_cases hin : s = "ind".toUTF8.toList
            · rw [ite_eq_left ⟨by decide, by decide, by rw [hin, sc_pb_ind]; simp⟩]
              c0_hsteps
              exact hQ 4#32 ⟨(fun h => by cases h),
                fun h => absurd (by rw [hpreEqQ, hin]; rfl) h.2.2.2⟩
            · have hnoIn : ¬ (1 ≤ (4 : BitVec 64).toNat ∧ (4 : BitVec 64).toNat ≤ 16 ∧
                  (s ++ [0] == packedBytes (4 : BitVec 64).toNat 0x0000000000646E69 0) = true) :=
                fun ⟨_, _, hb⟩ => hin (List.append_cancel_right
                  (by rw [sc_pb_ind] at hb; exact beq_iff_eq.mp hb))
              rw [ite_eq_right hnoIn]; c0_hsteps
              exact hQ 0#32 ⟨fun _ => ⟨by simp [lkStrName1],
                fun h => hmk (by injection h), fun h => hlf (by injection h),
                fun h => hin (by injection h)⟩, fun _ => rfl⟩
      · rw [ite_eq_right hpq]; c0_hsteps
        have hneQ : LkName.str pre2 p ≠ lkStrName1 "Quot" := fun h => by
          rw [h] at hpq; apply hpq
          simp only [lkStrName1, lkNameToRo, roNameIsStr1Pure, sc_pb_quot,
            Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true, and_true]
          decide
        exact hQ 0#32 ⟨fun _ => ⟨by simp [lkStrName1],
          fun h => hneQ (by injection h), fun h => hneQ (by injection h),
          fun h => hneQ (by injection h)⟩, fun _ => rfl⟩
    | num pre2 k =>
      rcases hpre with ⟨_, _, hCp, _, _⟩
      obtain ⟨_, hnsp, _⟩ := liveCtor_extract_lt hCp
      have hppNe : pp ≠ 1#64 := fun h => by rw [h] at hnsp; simp [isTaggedScalar] at hnsp
      c0_hsteps; apply wp_call_of_spec; apply hS1
      dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
      refine ⟨H, mObj, .num pre2 k, R, hRo, ⟨_, _, hCp, ‹_›, ‹_›⟩, hm, ?_⟩
      simp only [lkNameToRo, roNameIsStr1Pure, Bool.false_eq_true, ↓reduceIte]
      c0_hsteps
      exact hQ 0#32 ⟨fun _ => by simp [LkNameNotStdQuot, lkStrName1, lkStrName2], fun _ => rfl⟩

private def scLvlTag : LkLevel → Nat
  | .zero => 0 | .succ _ => 1 | .max _ _ => 2 | .imax _ _ => 3
  | .param _ => 4 | .mvar _ => 5

private theorem sc_liveLevel_ne_zero_ctor {H : LkHeapMap} {lv : BitVec 64} {u : LkLevel}
    (hlv : u.Realizes H LkPersistMap.empty lv) (hne0 : u ≠ .zero) :
    ∃ tag objs sc, LkTwoZoneCtor H LkPersistMap.empty lv tag objs sc ∧ tag = scLvlTag u := by
  cases u with
  | zero => exact absurd rfl hne0
  | succ _ => rcases hlv with ⟨_, hC, _⟩; exact ⟨1, _, _, hC, rfl⟩
  | max _ _ => rcases hlv with ⟨_, _, hC, _, _⟩; exact ⟨2, _, _, hC, rfl⟩
  | imax _ _ => rcases hlv with ⟨_, _, hC, _, _⟩; exact ⟨3, _, _, hC, rfl⟩
  | param _ => rcases hlv with ⟨_, hC, _⟩; exact ⟨4, _, _, hC, rfl⟩
  | mvar _ => rcases hlv with ⟨_, hC, _⟩; exact ⟨5, _, _, hC, rfl⟩

private theorem sc_liveLevel_ne_one {H : LkHeapMap} {lv : BitVec 64} {u : LkLevel}
    (hlv : u.Realizes H LkPersistMap.empty lv) (hne0 : u ≠ .zero) : lv ≠ 1#64 := by
  obtain ⟨_, _, _, hC, _⟩ := sc_liveLevel_ne_zero_ctor hlv hne0
  obtain ⟨_, hns, _⟩ := liveCtor_extract_lt hC
  intro h; rw [h] at hns; simp [isTaggedScalar] at hns

@[expose] def lkScLvlIsOneSoundSpec : Spec [i64] [i32] :=
  fun (lv, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (uV : LkLevel) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveLevelIn H lv uV ∧ (Eq mObj ⋆ R) m ∧
      Q (if uV = .succ .zero then 1#32 else 0#32, ()) m

theorem lk_sc_lvl_is_one_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkScLvlIsOneSoundSpec xs m Q X →
      Func.wp Γ lk_sc_lvl_is_one.body xs m Q X := by
  dsimp [lk_sc_lvl_is_one]
  rintro ⟨lv, ⟨⟩⟩ m Q X ⟨H, mObj, uV, R, hRo, hlv, hm, hQ⟩
  unfold Func.wp lk_sc_lvl_is_one_body
  cases uV with
  | zero =>
    rw [LiveLevelIn, LkLevel.Realizes] at hlv; subst hlv
    simp only [reduceCtorEq, ↓reduceIte] at hQ
    have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    c0_hsteps; exact hQ
  | succ ua =>
    rcases hlv with ⟨ap, hC, hua⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hC hm ?_; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hC hm ?_
    by_cases hua0 : ua = .zero
    · subst hua0; rw [LkLevel.Realizes] at hua; subst hua
      simp only [↓reduceIte] at hQ; c0_hsteps; exact hQ
    · have hapNe : ap ≠ 1#64 := sc_liveLevel_ne_one hua hua0
      simp only [LkLevel.succ.injEq, hua0, ↓reduceIte] at hQ
      c0_hsteps; exact hQ
  | max _ _ | imax _ _ | param _ | mvar _ =>
    obtain ⟨tag, objs, sc, hC, htagEq⟩ := sc_liveLevel_ne_zero_ctor hlv (by simp)
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    have htagNe1 : BitVec.ofNat 32 tag ≠ 1#32 := by rw [htagEq]; dsimp only [scLvlTag]; decide
    simp only [reduceCtorEq, ↓reduceIte] at hQ
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hC hm ?_; c0_hsteps; exact hQ

@[expose] def lkScLvlIsParamSoundSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, lv, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (uV : LkLevel) (unV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveLevelIn H lv uV ∧ LiveNameIn H uNm unV ∧
      (Eq mObj ⋆ R) m ∧
      Q (if uV = .param unV then 1#32 else 0#32, ()) m

theorem lk_sc_lvl_is_param_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNeq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec) :
    ∀ xs m Q X, lkScLvlIsParamSoundSpec xs m Q X →
      Func.wp Γ lk_sc_lvl_is_param.body xs m Q X := by
  dsimp [lk_sc_lvl_is_param]
  rintro ⟨pool, lv, uNm, ⟨⟩⟩ m Q X ⟨H, mObj, uV, unV, R, hRo, hlv, hun, hm, hQ⟩
  unfold Func.wp lk_sc_lvl_is_param_body
  cases uV with
  | zero =>
    rw [LiveLevelIn, LkLevel.Realizes] at hlv; subst hlv
    simp only [reduceCtorEq, ↓reduceIte] at hQ
    have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    c0_hsteps; exact hQ
  | param pnV =>
    rcases hlv with ⟨pn, hC, hpn⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hC hm ?_; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hC hm ?_
    by_cases hpeq : pn = uNm
    · subst hpeq
      have hnvEq : pnV = unV := by
        have hwf : LkHeapWf H := fun q o hq => by
          rcases hRo with ⟨_, _, _, owf, _, _⟩
          have hw := owf q o hq; exact ⟨hw.1, hw.2.1⟩
        exact liveNameIn_func hwf hpn hun
      subst hnvEq; simp only [↓reduceIte] at hQ; c0_hsteps; exact hQ
    · c0_hsteps; apply wp_call_of_spec; apply hNeq
      dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
      refine ⟨pnV, unV, lkDecodeObjsRo_to_upNameAt hRo hm hpn,
        lkDecodeObjsRo_to_upNameAt hRo hm hun, ?_⟩
      by_cases hnvEq : pnV = unV
      · subst hnvEq; simp only [↓reduceIte] at hQ ⊢; c0_hsteps; exact hQ
      · rw [ite_eq_right hnvEq]
        simp only [LkLevel.param.injEq, hnvEq, ↓reduceIte] at hQ
        c0_hsteps; exact hQ
  | succ _ | max _ _ | imax _ _ | mvar _ =>
    obtain ⟨tag, objs, sc, hC, htagEq⟩ := sc_liveLevel_ne_zero_ctor hlv (by simp)
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    have htagNe4 : BitVec.ofNat 32 tag ≠ 4#32 := by rw [htagEq]; dsimp only [scLvlTag]; decide
    simp only [reduceCtorEq, ↓reduceIte] at hQ
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hC hm ?_; c0_hsteps; exact hQ

@[expose] def lkScLvlIsMaxOneParamSoundSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, lv, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (uV : LkLevel) (unV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveLevelIn H lv uV ∧ LiveNameIn H uNm unV ∧
      (Eq mObj ⋆ R) m ∧
      Q (if uV = .max (.succ .zero) (.param unV) then 1#32 else 0#32, ()) m

theorem lk_sc_lvl_is_max_one_param_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hOne : Γ.Has "lk_sc_lvl_is_one" lkScLvlIsOneSoundSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" lkScLvlIsParamSoundSpec) :
    ∀ xs m Q X, lkScLvlIsMaxOneParamSoundSpec xs m Q X →
      Func.wp Γ lk_sc_lvl_is_max_one_param.body xs m Q X := by
  dsimp [lk_sc_lvl_is_max_one_param]
  rintro ⟨pool, lv, uNm, ⟨⟩⟩ m Q X ⟨H, mObj, uV, unV, R, hRo, hlv, hun, hm, hQ⟩
  unfold Func.wp lk_sc_lvl_is_max_one_param_body
  cases uV with
  | zero =>
    rw [LiveLevelIn, LkLevel.Realizes] at hlv; subst hlv
    simp only [reduceCtorEq, ↓reduceIte] at hQ
    have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    c0_hsteps; exact hQ
  | max ua ub =>
    rcases hlv with ⟨ap, bp, hC, hua, hub⟩
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hC hm ?_; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hC hm ?_
    apply wp_call_of_spec; apply hOne; dsimp only [vals, Arg.val, lkScLvlIsOneSoundSpec]
    refine ⟨H, mObj, ua, R, hRo, hua, hm, ?_⟩
    by_cases h1 : ua = .succ .zero
    · rw [ite_eq_left h1]; subst h1; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get1 hRo hC hm ?_
      apply wp_call_of_spec; apply hPar; dsimp only [vals, Arg.val, lkScLvlIsParamSoundSpec]
      refine ⟨H, mObj, ub, unV, R, hRo, hub, hun, hm, ?_⟩
      by_cases hp : ub = .param unV
      · rw [ite_eq_left hp]; rw [ite_eq_left (by rw [hp])] at hQ; exact hQ
      · rw [ite_eq_right hp]; rw [ite_eq_right (fun h => hp (by injection h))] at hQ; exact hQ
    · rw [ite_eq_right h1]
      simp only [LkLevel.max.injEq, h1, false_and, ↓reduceIte] at hQ
      c0_hsteps; exact hQ
  | succ _ | imax _ _ | param _ | mvar _ =>
    obtain ⟨tag, objs, sc, hC, htagEq⟩ := sc_liveLevel_ne_zero_ctor hlv (by simp)
    obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hC
    have hev : (lv &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns; simpa using hns
    have htagNe2 : BitVec.ofNat 32 tag ≠ 2#32 := by rw [htagEq]; dsimp only [scLvlTag]; decide
    simp only [reduceCtorEq, ↓reduceIte] at hQ
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hC hm ?_; c0_hsteps; exact hQ

@[expose] def lkScExprIsBvarSoundSpec : Spec [i64, i64] [i32] :=
  fun (e, idx, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (eV : LkExpr) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H e eV ∧ (Eq mObj ⋆ R) m ∧
      Q (if eV = .bvar (roBvarIdx idx) then 1#32 else 0#32, ()) m

theorem lk_sc_expr_is_bvar_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkScExprIsBvarSoundSpec xs m Q X →
      Func.wp Γ lk_sc_expr_is_bvar.body xs m Q X := by
  dsimp [lk_sc_expr_is_bvar]
  rintro ⟨e, idx, ⟨⟩⟩ m Q X ⟨H, mObj, eV, R, hRo, he, hm, hQ⟩
  unfold Func.wp lk_sc_expr_is_bvar_body
  obtain ⟨hne, hev⟩ := ro_liveExpr_ne0_even he
  c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine ro_liveExpr_tag_spec hRo he hm ?_
  cases eV with
  | bvar n =>
    dsimp only [lkExprTag]; rcases he with ⟨np, hC, hnat, _⟩
    c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hC hm ?_
    have hiff := sc_liveNat_eq_box_iff (idx := idx) hRo hnat
    by_cases h : np = ((idx <<< 1) ||| 1#64)
    · have hnEq : n = roBvarIdx idx := hiff.mp h
      rw [ite_eq_left (congrArg LkExpr.bvar hnEq)] at hQ
      wp_unfold; exact ⟨fun _ => hJ _ _ (by wp_unfold; exact hQ), fun hne' => absurd h hne'⟩
    · have hneN : LkExpr.bvar n ≠ .bvar (roBvarIdx idx) := fun heq =>
        h (hiff.mpr (by injection heq))
      rw [ite_eq_right hneN] at hQ
      wp_unfold; exact ⟨fun heq' => absurd heq' h, fun _ => hJ _ _ (by wp_unfold; exact hQ)⟩
  | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    dsimp only [lkExprTag]; simp only [reduceCtorEq, ↓reduceIte] at hQ; c0_hsteps; exact hQ

@[expose] def lkScExprIsSortZeroSoundSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (eV : LkExpr) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H e eV ∧ (Eq mObj ⋆ R) m ∧
      Q (if eV = .sort .zero then 1#32 else 0#32, ()) m

theorem lk_sc_expr_is_sort_zero_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkScExprIsSortZeroSoundSpec xs m Q X →
      Func.wp Γ lk_sc_expr_is_sort_zero.body xs m Q X := by
  dsimp [lk_sc_expr_is_sort_zero]
  rintro ⟨e, ⟨⟩⟩ m Q X ⟨H, mObj, eV, R, hRo, he, hm, hQ⟩
  unfold Func.wp lk_sc_expr_is_sort_zero_body
  obtain ⟨hne, hev⟩ := ro_liveExpr_ne0_even he
  c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine ro_liveExpr_tag_spec hRo he hm ?_
  cases eV with
  | sort u =>
    dsimp only [lkExprTag]; rcases he with ⟨up, hC, hu, _⟩
    c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hC hm ?_
    by_cases hu0 : u = .zero
    · subst hu0; rw [LkLevel.Realizes] at hu; subst hu
      simp only [↓reduceIte] at hQ; c0_hsteps; exact hQ
    · have hne1 : up ≠ 1#64 := sc_liveLevel_ne_one hu hu0
      simp only [LkExpr.sort.injEq, hu0, ↓reduceIte] at hQ; c0_hsteps; exact hQ
  | bvar _ | fvar _ | mvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    dsimp only [lkExprTag]; simp only [reduceCtorEq, ↓reduceIte] at hQ; c0_hsteps; exact hQ

/-- Pure functional predicate matched by `lk_sc_expr_is_const1_lvl`. -/
@[expose] def LkExprIsConst1Lvl (eV : LkExpr) (sz w0 : BitVec 64) (lvlKind : BitVec 32)
    (uOpt : Option LkName) : Prop :=
  ∃ (nm : LkName) (lv : LkLevel),
    eV = .const nm [lv] ∧
    roNameIsStr1Pure (lkNameToRo nm) sz w0 0#64 = true ∧
    ((lvlKind = 0#32 ∧ lv = .succ .zero) ∨
     (lvlKind = 1#32 ∧ ∃ u, uOpt = some u ∧ lv = .param u) ∨
     (lvlKind = 2#32 ∧ ∃ u, uOpt = some u ∧ (lv = .max (.succ .zero) (.param u) ∨ lv = .param u)))

@[expose] def lkScExprIsConst1LvlSoundSpec : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (_pool, e, sz, w0, lvlKind, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (eV : LkExpr) (uOpt : Option LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H e eV ∧
      (lvlKind ≠ 0#32 → ∃ unV, uOpt = some unV ∧ LiveNameIn H uNm unV) ∧
      (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 ↔ LkExprIsConst1Lvl eV sz w0 lvlKind uOpt) → Q (r, ()) m

theorem lk_sc_expr_is_const1_lvl_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hOne : Γ.Has "lk_sc_lvl_is_one" lkScLvlIsOneSoundSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" lkScLvlIsParamSoundSpec)
    (hMax : Γ.Has "lk_sc_lvl_is_max_one_param" lkScLvlIsMaxOneParamSoundSpec) :
    ∀ xs m Q X, lkScExprIsConst1LvlSoundSpec xs m Q X →
      Func.wp Γ lk_sc_expr_is_const1_lvl.body xs m Q X := by
  dsimp [lk_sc_expr_is_const1_lvl]
  rintro ⟨pool, e, sz, w0, lk, uNm, ⟨⟩⟩ m Q X ⟨H, mObj, eV, uOpt, R, hRo, he, hun, hm, hQ⟩
  unfold Func.wp lk_sc_expr_is_const1_lvl_body
  obtain ⟨hne, hev⟩ := ro_liveExpr_ne0_even he
  c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine ro_liveExpr_tag_spec hRo he hm ?_
  cases eV with
  | const nm us =>
    dsimp only [lkExprTag]; rcases he with ⟨np, usp, hC, hnm, hus, _⟩
    c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hC hm ?_
    apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
    refine ⟨H, mObj, nm, R, hRo, hnm, hm, ?_⟩
    by_cases hnmOk : roNameIsStr1Pure (lkNameToRo nm) sz w0 0 = true
    · rw [ite_eq_left hnmOk]; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get1 hRo hC hm ?_
      cases us with
      | nil =>
        rw [LkListRealizes] at hus; subst hus
        have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
        c0_hsteps
        exact hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h), fun ⟨_, _, h, _, _⟩ => by cases h⟩
      | cons lv tl =>
        rcases hus with ⟨lvp, tlp, hCL, hlv, htl⟩
        obtain ⟨hlne, hlns, _⟩ := liveCtor_extract_lt hCL
        have hlev : (usp &&& 1#64) = 0#64 := by unfold isTaggedScalar at hlns; simpa using hlns
        c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine ro_ctor_tag hRo hCL hm ?_; c0_hsteps
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get1 hRo hCL hm ?_
        cases tl with
        | cons _ _ =>
          rcases htl with ⟨_, _, hCT, _, _⟩
          obtain ⟨_, hnt, _⟩ := liveCtor_extract_lt hCT
          have htlNe : tlp ≠ 1#64 := fun h => by rw [h] at hnt; simp [isTaggedScalar] at hnt
          c0_hsteps
          exact hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h), fun ⟨_, _, h, _, _⟩ => by cases h⟩
        | nil =>
          rw [LkListRealizes] at htl; subst htl; c0_hsteps
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get0 hRo hCL hm ?_
          by_cases hlk0 : lk = 0#32
          · subst hlk0; c0_hsteps
            apply wp_call_of_spec; apply hOne; dsimp only [vals, Arg.val, lkScLvlIsOneSoundSpec]
            refine ⟨H, mObj, lv, R, hRo, hlv, hm, ?_⟩
            by_cases h1 : lv = .succ .zero
            · rw [ite_eq_left h1]; exact hQ 1#32 (Or.inr rfl)
                ⟨fun _ => ⟨nm, lv, rfl, hnmOk, Or.inl ⟨rfl, h1⟩⟩, fun _ => rfl⟩
            · rw [ite_eq_right h1]; exact hQ 0#32 (Or.inl rfl)
                ⟨(fun h => by cases h), fun ⟨_, _, heq, _, hc⟩ => by
                  injection heq with _ hl; injection hl with hl1; subst hl1
                  rcases hc with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
                  · exact False.elim (h1 h)
                  · cases h
                  · cases h⟩
          · obtain ⟨unV, huEq, hunLive⟩ := hun hlk0
            by_cases hlk1 : lk = 1#32
            · subst hlk1; c0_hsteps
              apply wp_call_of_spec; apply hPar; dsimp only [vals, Arg.val, lkScLvlIsParamSoundSpec]
              refine ⟨H, mObj, lv, unV, R, hRo, hlv, hunLive, hm, ?_⟩
              by_cases hp : lv = .param unV
              · rw [ite_eq_left hp]; exact hQ 1#32 (Or.inr rfl)
                  ⟨fun _ => ⟨nm, lv, rfl, hnmOk, Or.inr (Or.inl ⟨rfl, unV, huEq, hp⟩)⟩,
                    fun _ => rfl⟩
              · rw [ite_eq_right hp]; exact hQ 0#32 (Or.inl rfl)
                  ⟨(fun h => by cases h), fun ⟨_, _, heq, _, hc⟩ => by
                    injection heq with _ hl; injection hl with hl1; subst hl1
                    rcases hc with ⟨h, _⟩ | ⟨_, u', hu', h⟩ | ⟨h, _⟩
                    · cases h
                    · rw [huEq] at hu'; injection hu' with hu''; subst hu''
                      exact False.elim (hp h)
                    · cases h⟩
            · by_cases hlk2 : lk = 2#32
              · subst hlk2; c0_hsteps
                apply wp_call_of_spec; apply hMax
                dsimp only [vals, Arg.val, lkScLvlIsMaxOneParamSoundSpec]
                refine ⟨H, mObj, lv, unV, R, hRo, hlv, hunLive, hm, ?_⟩
                by_cases hmx : lv = .max (.succ .zero) (.param unV)
                · rw [ite_eq_left hmx]; c0_hsteps
                  exact hQ 1#32 (Or.inr rfl)
                    ⟨fun _ => ⟨nm, lv, rfl, hnmOk, Or.inr (Or.inr ⟨rfl, unV, huEq, Or.inl hmx⟩)⟩,
                      fun _ => rfl⟩
                · rw [ite_eq_right hmx]; c0_hsteps
                  apply wp_call_of_spec; apply hPar
                  dsimp only [vals, Arg.val, lkScLvlIsParamSoundSpec]
                  refine ⟨H, mObj, lv, unV, R, hRo, hlv, hunLive, hm, ?_⟩
                  by_cases hp : lv = .param unV
                  · rw [ite_eq_left hp]; exact hQ 1#32 (Or.inr rfl)
                      ⟨fun _ => ⟨nm, lv, rfl, hnmOk, Or.inr (Or.inr ⟨rfl, unV, huEq, Or.inr hp⟩)⟩,
                        fun _ => rfl⟩
                  · rw [ite_eq_right hp]; exact hQ 0#32 (Or.inl rfl)
                      ⟨(fun h => by cases h), fun ⟨_, _, heq, _, hc⟩ => by
                        injection heq with _ hl; injection hl with hl1; subst hl1
                        rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, u', hu', h | h⟩
                        · cases h
                        · cases h
                        · rw [huEq] at hu'; injection hu' with hu''; subst hu''
                          exact False.elim (hmx h)
                        · rw [huEq] at hu'; injection hu' with hu''; subst hu''
                          exact False.elim (hp h)⟩
              · c0_hsteps; exact hQ 0#32 (Or.inl rfl)
                  ⟨(fun h => by cases h), fun ⟨_, _, _, _, hc⟩ => by
                    rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                    · exact False.elim (hlk0 h)
                    · exact False.elim (hlk1 h)
                    · exact False.elim (hlk2 h)⟩
    · rw [ite_eq_right hnmOk]; c0_hsteps
      exact hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h), fun ⟨nm', _, heq, hok, _⟩ => by
        injection heq with hne _; subst hne; exact False.elim (hnmOk hok)⟩
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    dsimp only [lkExprTag]; c0_hsteps
    exact hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h), fun ⟨_, _, h, _, _⟩ => by cases h⟩

/-! ### Packed-Byte String Decoders & Compound Axiom Predicates (`11` .. `15`) -/

theorem sc_pb_eq :
    packedBytes (3 : BitVec 64).toNat 0x0000000000007145 0 =
      "Eq".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

theorem sc_pb_iff :
    packedBytes (4 : BitVec 64).toNat 0x0000000000666649 0 =
      "Iff".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

theorem sc_pb_nonempty :
    packedBytes (9 : BitVec 64).toNat 0x7974706D656E6F4E 0 =
      "Nonempty".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

theorem sc_pb_refl :
    packedBytes (5 : BitVec 64).toNat 0x000000006C666572 0 =
      "refl".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

theorem sc_pb_intro :
    packedBytes (6 : BitVec 64).toNat 0x0000006F72746E69 0 =
      "intro".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

theorem sc_pb_propext :
    packedBytes (8 : BitVec 64).toNat 0x00747865706F7270 0 =
      "propext".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

theorem sc_pb_sound :
    packedBytes (6 : BitVec 64).toNat 0x000000646E756F73 0 =
      "sound".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

theorem sc_pb_classical :
    packedBytes (10 : BitVec 64).toNat 0x6163697373616C43 0x000000000000006C =
      "Classical".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

theorem sc_pb_choice :
    packedBytes (7 : BitVec 64).toNat 0x00006563696F6863 0 =
      "choice".toUTF8.toList ++ [0] := by
  rw [LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; decide

theorem sc_roNameIsStr1Pure_iff {nm : LkName} {sz w0 w1 : BitVec 64} {s : String}
    (hsz1 : 1 ≤ sz.toNat) (hsz16 : sz.toNat ≤ 16)
    (hpb : packedBytes sz.toNat w0 w1 = s.toUTF8.toList ++ [0]) :
    roNameIsStr1Pure (lkNameToRo nm) sz w0 w1 = true ↔ nm = lkStrName1 s := by
  cases nm with
  | anonymous =>
    simp [lkNameToRo, roNameIsStr1Pure, lkStrName1]
  | num _ _ =>
    simp [lkNameToRo, roNameIsStr1Pure, lkStrName1]
  | str pre seg =>
    cases pre with
    | anonymous =>
      simp only [lkNameToRo, roNameIsStr1Pure, hpb, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq, lkStrName1, LkName.str.injEq, true_and]
      exact ⟨fun ⟨_, h⟩ => List.append_cancel_right h,
        fun h => ⟨⟨hsz1, hsz16⟩, by rw [h]⟩⟩
    | str _ _ | num _ _ =>
      simp [lkNameToRo, roNameIsStr1Pure, lkStrName1]

theorem sc_roNameIsStr2Pure_iff {nm : LkName} {pSz pW0 pW1 sSz sW0 : BitVec 64} {p s : String}
    (hp1 : 1 ≤ pSz.toNat) (hp16 : pSz.toNat ≤ 16)
    (hpbP : packedBytes pSz.toNat pW0 pW1 = p.toUTF8.toList ++ [0])
    (hs1 : 1 ≤ sSz.toNat) (hs16 : sSz.toNat ≤ 16)
    (hpbS : packedBytes sSz.toNat sW0 0#64 = s.toUTF8.toList ++ [0]) :
    roNameIsStr2Pure (lkNameToRo nm) pSz pW0 pW1 sSz sW0 = true ↔ nm = lkStrName2 p s := by
  cases nm with
  | anonymous | num _ _ =>
    simp [lkNameToRo, roNameIsStr2Pure, lkStrName2, lkStrName1]
  | str pre seg =>
    cases pre with
    | anonymous | num _ _ =>
      simp [lkNameToRo, roNameIsStr2Pure, lkStrName2, lkStrName1]
    | str pre2 pseg =>
      cases pre2 with
      | anonymous =>
        simp only [lkNameToRo, roNameIsStr2Pure, hpbP, hpbS, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq, lkStrName2, lkStrName1, LkName.str.injEq, true_and]
        constructor
        · rintro ⟨⟨⟨_, hpEq⟩, _⟩, hsEq⟩
          exact ⟨List.append_cancel_right hpEq, List.append_cancel_right hsEq⟩
        · rintro ⟨hpEq, hsEq⟩
          exact ⟨⟨⟨⟨hp1, hp16⟩, by rw [hpEq]⟩, ⟨hs1, hs16⟩⟩, by rw [hsEq]⟩
      | str _ _ | num _ _ =>
        simp [lkNameToRo, roNameIsStr2Pure, lkStrName2, lkStrName1]

/-- Pure functional predicate matched by `lk_sc_expr_is_quot_mk_app`. -/
@[expose] def LkExprIsQuotMkApp (u : LkName) (aIdx : Nat) (eV : LkExpr) : Prop :=
  eV = .app (.app (.app (.const (lkStrName2 "Quot" "mk") [.param u]) (.bvar 4)) (.bvar 3))
    (.bvar aIdx)

@[expose] def lkScExprIsQuotMkAppSoundSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_pool, e, uNm, aBvar, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (eV : LkExpr) (unV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H e eV ∧ LiveNameIn H uNm unV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → LkExprIsQuotMkApp unV (roBvarIdx aBvar) eV) → Q (r, ()) m

theorem lk_sc_expr_is_quot_mk_app_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hBvar : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarSoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" lkScLvlIsParamSoundSpec) :
    ∀ xs m Q X, lkScExprIsQuotMkAppSoundSpec xs m Q X →
      Func.wp Γ lk_sc_expr_is_quot_mk_app.body xs m Q X := by
  dsimp [lk_sc_expr_is_quot_mk_app]
  rintro ⟨pool, e, uNm, aBvar, ⟨⟩⟩ m Q X ⟨H, mObj, eV, unV, R, hRo, he, hun, hm, hQ⟩
  unfold Func.wp lk_sc_expr_is_quot_mk_app_body
  obtain ⟨hne, hev⟩ := ro_liveExpr_ne0_even he
  c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine ro_liveExpr_tag_spec hRo he hm ?_
  cases eV with
  | app f1V aV =>
    dsimp only [lkExprTag]; rcases he with ⟨f1p, ap, hCe, hf1, ha⟩
    c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hCe hm ?_
    apply wp_call_of_spec; apply hBvar; dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
    refine ⟨H, mObj, aV, R, hRo, ha, hm, ?_⟩
    by_cases haEq : aV = .bvar (roBvarIdx aBvar)
    · subst haEq; simp only [↓reduceIte]; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCe hm ?_
      obtain ⟨hf1ne, hf1ev⟩ := ro_liveExpr_ne0_even hf1
      c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_liveExpr_tag_spec hRo hf1 hm ?_
      cases f1V with
      | app f2V a1V =>
        dsimp only [lkExprTag]; rcases hf1 with ⟨f2p, a1p, hCf1, hf2, ha1⟩
        c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get1 hRo hCf1 hm ?_
        apply wp_call_of_spec; apply hBvar; dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
        refine ⟨H, mObj, a1V, R, hRo, ha1, hm, ?_⟩
        by_cases ha1Eq : a1V = .bvar (roBvarIdx 3)
        · rw [ite_eq_left ha1Eq]; c0_hsteps
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get0 hRo hCf1 hm ?_
          obtain ⟨hf2ne, hf2ev⟩ := ro_liveExpr_ne0_even hf2
          c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine ro_liveExpr_tag_spec hRo hf2 hm ?_
          cases f2V with
          | app hdV a2V =>
            dsimp only [lkExprTag]; rcases hf2 with ⟨hdp, a2p, hCf2, hhd, ha2⟩
            c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get1 hRo hCf2 hm ?_
            apply wp_call_of_spec; apply hBvar; dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
            refine ⟨H, mObj, a2V, R, hRo, ha2, hm, ?_⟩
            by_cases ha2Eq : a2V = .bvar (roBvarIdx 4)
            · rw [ite_eq_left ha2Eq]; c0_hsteps
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ro_ctor_get0 hRo hCf2 hm ?_
              obtain ⟨hhdne, hhdev⟩ := ro_liveExpr_ne0_even hhd
              c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
              refine ro_liveExpr_tag_spec hRo hhd hm ?_
              cases hdV with
              | const nmV usV =>
                dsimp only [lkExprTag]; rcases hhd with ⟨nmp, usp, hChd, hnm, hus, _⟩
                c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ro_ctor_get0 hRo hChd hm ?_
                apply wp_call_of_spec; apply hS2
                dsimp only [vals, Arg.val, lkScNameIsStr2SoundSpec]
                refine ⟨H, mObj, nmV, R, hRo, hnm, hm, ?_⟩
                by_cases hnmOk : roNameIsStr2Pure (lkNameToRo nmV) 5 0x00000000746F7551
                    0 3 0x0000000000006B6D = true
                · rw [ite_eq_left hnmOk]; c0_hsteps
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine ro_ctor_get1 hRo hChd hm ?_
                  cases usV with
                  | nil =>
                    rw [LkListRealizes] at hus; subst hus
                    have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
                    c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                  | cons lvV tlV =>
                    rcases hus with ⟨lvp, tlp, hCls, hlv, htl⟩
                    obtain ⟨hlsne, hlsns, _⟩ := liveCtor_extract_lt hCls
                    have hlsev : (usp &&& 1#64) = 0#64 := by
                      unfold isTaggedScalar at hlsns; simpa using hlsns
                    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                    refine ro_ctor_tag hRo hCls hm ?_; c0_hsteps
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                    refine ro_ctor_get1 hRo hCls hm ?_
                    cases tlV with
                    | cons _ _ =>
                      rcases htl with ⟨_, _, hCtl, _, _⟩
                      obtain ⟨_, htlns, _⟩ := liveCtor_extract_lt hCtl
                      have htlne : tlp ≠ 1#64 := fun h => by
                        rw [h] at htlns; simp [isTaggedScalar] at htlns
                      c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                    | nil =>
                      rw [LkListRealizes] at htl; subst htl; c0_hsteps
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine ro_ctor_get0 hRo hCls hm ?_
                      apply wp_call_of_spec; apply hPar
                      dsimp only [vals, Arg.val, lkScLvlIsParamSoundSpec]
                      refine ⟨H, mObj, lvV, unV, R, hRo, hlv, hun, hm, ?_⟩
                      by_cases hlvEq : lvV = .param unV
                      · subst hlvEq; simp only [↓reduceIte]
                        have hnmEq : nmV = lkStrName2 "Quot" "mk" :=
                          (sc_roNameIsStr2Pure_iff (by decide) (by decide) sc_pb_quot
                            (by decide) (by decide) sc_pb_mk).mp hnmOk
                        have h3 : roBvarIdx 3 = 3 := by decide
                        have h4 : roBvarIdx 4 = 4 := by decide
                        rw [h3] at ha1Eq; rw [h4] at ha2Eq; subst hnmEq ha1Eq ha2Eq
                        exact hQ 1#32 (Or.inr rfl) (fun _ => rfl)
                      · rw [ite_eq_right hlvEq]
                        exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                · rw [ite_eq_right hnmOk]; c0_hsteps
                  exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
              | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
              | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
                dsimp only [lkExprTag]; c0_hsteps
                exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
            · rw [ite_eq_right ha2Eq]; c0_hsteps
              exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
          | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
          | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
            dsimp only [lkExprTag]; c0_hsteps
            exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
        · rw [ite_eq_right ha1Eq]; c0_hsteps
          exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        dsimp only [lkExprTag]; c0_hsteps
        exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    · rw [ite_eq_right haEq]; c0_hsteps
      exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    dsimp only [lkExprTag]; c0_hsteps
    exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)

theorem sc_expr_is_sort_or_ne3 {H : LkHeapMap} {e : BitVec 64} {eV : LkExpr}
    (he : LiveExprIn H e eV) :
    (∃ u up, eV = .sort u ∧
      LkTwoZoneCtor H LkPersistMap.empty e 3 [up] (scalarToBytes i64 eV.data) ∧
      LiveLevelIn H up u) ∨ lkExprTag eV ≠ 3#32 := by
  cases eV with
  | sort u => rcases he with ⟨up, hC, hu, _⟩; exact Or.inl ⟨u, up, rfl, hC, hu⟩
  | _ => exact Or.inr (by dsimp only [lkExprTag]; decide)

theorem sc_expr_is_const_or_ne4 {H : LkHeapMap} {e : BitVec 64} {eV : LkExpr}
    (he : LiveExprIn H e eV) :
    (∃ nm us nmp usp, eV = .const nm us ∧
      LkTwoZoneCtor H LkPersistMap.empty e 4 [nmp, usp] (scalarToBytes i64 eV.data) ∧
      LiveNameIn H nmp nm ∧
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us usp) ∨
    lkExprTag eV ≠ 4#32 := by
  cases eV with
  | const nm us => rcases he with ⟨nmp, usp, hC, hnm, hus, _⟩
                   exact Or.inl ⟨nm, us, nmp, usp, rfl, hC, hnm, hus⟩
  | _ => exact Or.inr (by dsimp only [lkExprTag]; decide)

theorem sc_expr_is_app_or_ne5 {H : LkHeapMap} {e : BitVec 64} {eV : LkExpr}
    (he : LiveExprIn H e eV) :
    (∃ f a fp ap, eV = .app f a ∧
      LkTwoZoneCtor H LkPersistMap.empty e 5 [fp, ap] (scalarToBytes i64 eV.data) ∧
      LiveExprIn H fp f ∧ LiveExprIn H ap a) ∨ lkExprTag eV ≠ 5#32 := by
  cases eV with
  | app f a => rcases he with ⟨fp, ap, hC, hf, ha⟩; exact Or.inl ⟨f, a, fp, ap, rfl, hC, hf, ha⟩
  | _ => exact Or.inr (by dsimp only [lkExprTag]; decide)

theorem sc_expr_is_forallE_or_ne7 {H : LkHeapMap} {e : BitVec 64} {eV : LkExpr}
    (he : LiveExprIn H e eV) :
    (∃ n d b bi np dp bp, eV = .forallE n d b bi ∧
      LkTwoZoneCtor H LkPersistMap.empty e 7 [np, dp, bp]
        (scalarToBytes i64 eV.data ++ [bi.toU8.toNat.toUInt8]) ∧
      LiveNameIn H np n ∧ LiveExprIn H dp d ∧ LiveExprIn H bp b) ∨
    lkExprTag eV ≠ 7#32 := by
  cases eV with
  | forallE n d b bi =>
    rcases he with ⟨np, dp, bp, hC, hn, hd, hb⟩
    exact Or.inl ⟨n, d, b, bi, np, dp, bp, rfl, hC, hn, hd, hb⟩
  | _ => exact Or.inr (by dsimp only [lkExprTag]; decide)

@[expose] def lkScCheckPropextTypeSoundSpec : Spec [i64, i64] [i32] :=
  fun (_pool, ty, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (tyV : LkExpr) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H ty tyV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → LkExprIsPropextType tyV) → Q (r, ()) m

theorem lk_sc_check_propext_type_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hBvar : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarSoundSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" lkScExprIsSortZeroSoundSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" lkScExprIsConst1LvlSoundSpec) :
    ∀ xs m Q X, lkScCheckPropextTypeSoundSpec xs m Q X →
      Func.wp Γ lk_sc_check_propext_type.body xs m Q X := by
  dsimp [lk_sc_check_propext_type]
  rintro ⟨pool, ty, ⟨⟩⟩ m Q X ⟨H, mObj, tyV, R, hRo, hty, hm, hQ⟩
  unfold Func.wp lk_sc_check_propext_type_body
  obtain ⟨hne, hev⟩ := ro_liveExpr_ne0_even hty
  c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine ro_liveExpr_tag_spec hRo hty hm ?_
  rcases sc_expr_is_forallE_or_ne7 hty with
    ⟨n0, d0, b1V, bi0, n0p, d0p, b1p, rfl, hC0, _, hd0, hb1⟩ | hne7
  · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC0 hm ?_
    apply wp_call_of_spec; apply hS0; dsimp only [vals, Arg.val, lkScExprIsSortZeroSoundSpec]
    refine ⟨H, mObj, d0, R, hRo, hd0, hm, ?_⟩
    by_cases hd0Eq : d0 = .sort .zero
    · subst hd0Eq; simp only [↓reduceIte]; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get2 hRo hC0 hm ?_
      obtain ⟨hb1ne, hb1ev⟩ := ro_liveExpr_ne0_even hb1
      c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ro_liveExpr_tag_spec hRo hb1 hm ?_
      rcases sc_expr_is_forallE_or_ne7 hb1 with
        ⟨n1, d1, b2V, bi1, n1p, d1p, b2p, rfl, hC1c, _, hd1, hb2⟩ | hne7
      · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
        dsimp only [vals, Arg.val]; refine ro_ctor_get1 hRo hC1c hm ?_
        apply wp_call_of_spec; apply hS0; dsimp only [vals, Arg.val, lkScExprIsSortZeroSoundSpec]
        refine ⟨H, mObj, d1, R, hRo, hd1, hm, ?_⟩
        by_cases hd1Eq : d1 = .sort .zero
        · subst hd1Eq; simp only [↓reduceIte]; c0_hsteps
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get2 hRo hC1c hm ?_
          obtain ⟨hb2ne, hb2ev⟩ := ro_liveExpr_ne0_even hb2
          c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine ro_liveExpr_tag_spec hRo hb2 hm ?_
          rcases sc_expr_is_forallE_or_ne7 hb2 with
            ⟨n2, diffV, retV, bi2, n2p, diffp, retp, rfl, hC2, _, hdiff, hret⟩ | hne7
          · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
            dsimp only [vals, Arg.val]; refine ro_ctor_get1 hRo hC2 hm ?_
            obtain ⟨hdiffne, hdifffev⟩ := ro_liveExpr_ne0_even hdiff
            c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
            refine ro_liveExpr_tag_spec hRo hdiff hm ?_
            rcases sc_expr_is_app_or_ne5 hdiff with
              ⟨iff1V, a0V, iff1p, a0p, rfl, hCdiff, hiff1, ha0⟩ | hne5
            · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
              dsimp only [vals, Arg.val]; refine ro_ctor_get1 hRo hCdiff hm ?_
              apply wp_call_of_spec; apply hBvar
              dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
              refine ⟨H, mObj, a0V, R, hRo, ha0, hm, ?_⟩
              by_cases ha0Eq : a0V = .bvar (roBvarIdx 0)
              · rw [ite_eq_left ha0Eq]; c0_hsteps
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ro_ctor_get0 hRo hCdiff hm ?_
                obtain ⟨hi1ne, hi1ev⟩ := ro_liveExpr_ne0_even hiff1
                c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                refine ro_liveExpr_tag_spec hRo hiff1 hm ?_
                rcases sc_expr_is_app_or_ne5 hiff1 with
                  ⟨iffcV, a1V, iffcp, a1p, rfl, hCiff1, hiffc, ha1⟩ | hne5
                · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
                  dsimp only [vals, Arg.val]; refine ro_ctor_get1 hRo hCiff1 hm ?_
                  apply wp_call_of_spec; apply hBvar
                  dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
                  refine ⟨H, mObj, a1V, R, hRo, ha1, hm, ?_⟩
                  by_cases ha1Eq : a1V = .bvar (roBvarIdx 1)
                  · rw [ite_eq_left ha1Eq]; c0_hsteps
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                    refine ro_ctor_get0 hRo hCiff1 hm ?_
                    obtain ⟨hicne, hicev⟩ := ro_liveExpr_ne0_even hiffc
                    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                    refine ro_liveExpr_tag_spec hRo hiffc hm ?_
                    rcases sc_expr_is_const_or_ne4 hiffc with
                      ⟨iffNmV, iffUsV, inmp, iusp, rfl, hCiffc, hinm, hius⟩ | hne4
                    · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
                      dsimp only [vals, Arg.val]; refine ro_ctor_get1 hRo hCiffc hm ?_
                      cases iffUsV with
                      | cons _ _ =>
                        rcases hius with ⟨_, _, hCius, _, _⟩
                        obtain ⟨_, hiusns, _⟩ := liveCtor_extract_lt hCius
                        have hiusne : iusp ≠ 1#64 := fun h => by
                          rw [h] at hiusns; simp [isTaggedScalar] at hiusns
                        c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                      | nil =>
                        rw [LkListRealizes] at hius; subst hius; c0_hsteps
                        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                        refine ro_ctor_get0 hRo hCiffc hm ?_
                        apply wp_call_of_spec; apply hS1
                        dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
                        refine ⟨H, mObj, iffNmV, R, hRo, hinm, hm, ?_⟩
                        by_cases hiffOk : roNameIsStr1Pure (lkNameToRo iffNmV)
                            4 0x0000000000666649 0 = true
                        · rw [ite_eq_left hiffOk]; c0_hsteps
                          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                          refine ro_ctor_get2 hRo hC2 hm ?_
                          obtain ⟨hretne, hretev⟩ := ro_liveExpr_ne0_even hret
                          c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                          refine ro_liveExpr_tag_spec hRo hret hm ?_
                          rcases sc_expr_is_app_or_ne5 hret with
                            ⟨eq2V, r1V, eq2p, r1p, rfl, hCret, heq2, hr1⟩ | hne5
                          · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
                            dsimp only [vals, Arg.val]; refine ro_ctor_get1 hRo hCret hm ?_
                            apply wp_call_of_spec; apply hBvar
                            dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
                            refine ⟨H, mObj, r1V, R, hRo, hr1, hm, ?_⟩
                            by_cases hr1Eq : r1V = .bvar (roBvarIdx 1)
                            · rw [ite_eq_left hr1Eq]; c0_hsteps
                              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                              refine ro_ctor_get0 hRo hCret hm ?_
                              obtain ⟨heq2ne, heq2ev⟩ := ro_liveExpr_ne0_even heq2
                              c0_hsteps; apply wp_call_of_spec; apply hTag
                              dsimp only [vals, Arg.val]
                              refine ro_liveExpr_tag_spec hRo heq2 hm ?_
                              rcases sc_expr_is_app_or_ne5 heq2 with
                                ⟨eq1V, r2V, eq1p, r2p, rfl, hCeq2, heq1, hr2⟩ | hne5
                              · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
                                dsimp only [vals, Arg.val]; refine ro_ctor_get1 hRo hCeq2 hm ?_
                                apply wp_call_of_spec; apply hBvar
                                dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
                                refine ⟨H, mObj, r2V, R, hRo, hr2, hm, ?_⟩
                                by_cases hr2Eq : r2V = .bvar (roBvarIdx 2)
                                · rw [ite_eq_left hr2Eq]; c0_hsteps
                                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                  refine ro_ctor_get0 hRo hCeq2 hm ?_
                                  obtain ⟨heq1ne, heq1ev⟩ := ro_liveExpr_ne0_even heq1
                                  c0_hsteps; apply wp_call_of_spec; apply hTag
                                  dsimp only [vals, Arg.val]
                                  refine ro_liveExpr_tag_spec hRo heq1 hm ?_
                                  rcases sc_expr_is_app_or_ne5 heq1 with
                                    ⟨eqcV, s0V, eqcp, s0p, rfl, hCeq1, heqc, hs0⟩ | hne5
                                  · dsimp only [lkExprTag]; c0_hsteps
                                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                    refine ro_ctor_get1 hRo hCeq1 hm ?_
                                    apply wp_call_of_spec; apply hS0
                                    dsimp only [vals, Arg.val, lkScExprIsSortZeroSoundSpec]
                                    refine ⟨H, mObj, s0V, R, hRo, hs0, hm, ?_⟩
                                    by_cases hs0Eq : s0V = .sort .zero
                                    · subst hs0Eq; simp only [↓reduceIte]; c0_hsteps
                                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                      refine ro_ctor_get0 hRo hCeq1 hm ?_
                                      apply wp_call_of_spec; apply hC1
                                      dsimp only [vals, Arg.val, lkScExprIsConst1LvlSoundSpec]
                                      refine ⟨H, mObj, eqcV, none, R, hRo, heqc,
                                        (fun h => absurd rfl h), hm, fun r hr hiff => ?_⟩
                                      refine hQ r hr fun hr1 => ?_
                                      rcases hiff.mp hr1 with ⟨eqNm, eqLv, rfl, heqNm, hc⟩
                                      have heqLv : eqLv = .succ .zero := by
                                        rcases hc with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
                                        · exact h
                                        · cases h
                                        · cases h
                                      have heqNmEq : eqNm = lkStrName1 "Eq" :=
                                        (sc_roNameIsStr1Pure_iff (by decide) (by decide)
                                          sc_pb_eq).mp heqNm
                                      have hiffNmEq : iffNmV = lkStrName1 "Iff" :=
                                        (sc_roNameIsStr1Pure_iff (by decide) (by decide)
                                          sc_pb_iff).mp hiffOk
                                      have hb0 : roBvarIdx 0 = 0 := by decide
                                      have hb1' : roBvarIdx 1 = 1 := by decide
                                      have hb2' : roBvarIdx 2 = 2 := by decide
                                      rw [hb0] at ha0Eq; rw [hb1'] at ha1Eq hr1Eq
                                      rw [hb2'] at hr2Eq
                                      subst heqLv heqNmEq hiffNmEq ha0Eq ha1Eq hr1Eq hr2Eq
                                      exact ⟨n0, n1, n2, bi0, bi1, bi2, rfl⟩
                                    · rw [ite_eq_right hs0Eq]; c0_hsteps
                                      exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                                  · c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                                · rw [ite_eq_right hr2Eq]; c0_hsteps
                                  exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                              · c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                            · rw [ite_eq_right hr1Eq]; c0_hsteps
                              exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                          · c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                        · rw [ite_eq_right hiffOk]; c0_hsteps
                          exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                    · c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                  · rw [ite_eq_right ha1Eq]; c0_hsteps
                    exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                · c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
              · rw [ite_eq_right ha0Eq]; c0_hsteps
                exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
            · c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
          · c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
        · rw [ite_eq_right hd1Eq]; c0_hsteps
          exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
      · c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    · rw [ite_eq_right hd0Eq]; c0_hsteps
      exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  · c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)

@[expose] def lkScCheckChoiceTypeSoundSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, ty, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (tyV : LkExpr) (unV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H ty tyV ∧ LiveNameIn H uNm unV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → LkExprIsChoiceType unV tyV) → Q (r, ()) m

theorem lk_sc_check_choice_type_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" lkScLvlIsParamSoundSpec)
    (hBvar : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarSoundSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" lkScExprIsConst1LvlSoundSpec) :
    ∀ xs m Q X, lkScCheckChoiceTypeSoundSpec xs m Q X →
      Func.wp Γ lk_sc_check_choice_type.body xs m Q X := by
  dsimp [lk_sc_check_choice_type]
  rintro ⟨pool, ty, uNm, ⟨⟩⟩ m Q X ⟨H, mObj, tyV, unV, R, hRo, hty, hun, hm, hQ⟩
  unfold Func.wp lk_sc_check_choice_type_body
  obtain ⟨hne, hev⟩ := ro_liveExpr_ne0_even hty
  c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine ro_liveExpr_tag_spec hRo hty hm ?_
  cases tyV with
  | forallE n0 suV b1V bi0 =>
    dsimp only [lkExprTag]; rcases hty with ⟨n0p, sup, b1p, hC0, _, hsu, hb1⟩
    c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC0 hm ?_
    obtain ⟨hsune, hsuev⟩ := ro_liveExpr_ne0_even hsu
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hsu hm ?_
    cases suV with
    | sort lvV =>
      dsimp only [lkExprTag]; rcases hsu with ⟨lvp, hCsu, hlv, _⟩
      c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCsu hm ?_
      apply wp_call_of_spec; apply hPar; dsimp only [vals, Arg.val, lkScLvlIsParamSoundSpec]
      refine ⟨H, mObj, lvV, unV, R, hRo, hlv, hun, hm, ?_⟩
      by_cases hlvEq : lvV = .param unV
      · subst hlvEq; simp only [↓reduceIte]; c0_hsteps
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get2 hRo hC0 hm ?_
        obtain ⟨hb1ne, hb1ev⟩ := ro_liveExpr_ne0_even hb1
        c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine ro_liveExpr_tag_spec hRo hb1 hm ?_
        cases b1V with
        | forallE n1 dneV retV bi1 =>
          dsimp only [lkExprTag]; rcases hb1 with ⟨n1p, dnep, retp, hC1c, _, hdne, hret⟩
          c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get2 hRo hC1c hm ?_
          apply wp_call_of_spec; apply hBvar; dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
          refine ⟨H, mObj, retV, R, hRo, hret, hm, ?_⟩
          by_cases hretEq : retV = .bvar (roBvarIdx 1)
          · rw [ite_eq_left hretEq]; c0_hsteps
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get1 hRo hC1c hm ?_
            obtain ⟨hdnene, hdneev⟩ := ro_liveExpr_ne0_even hdne
            c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
            refine ro_liveExpr_tag_spec hRo hdne hm ?_
            cases dneV with
            | app necV a0V =>
              dsimp only [lkExprTag]; rcases hdne with ⟨necp, a0p, hCdne, hnec, ha0⟩
              c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ro_ctor_get1 hRo hCdne hm ?_
              apply wp_call_of_spec; apply hBvar
              dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
              refine ⟨H, mObj, a0V, R, hRo, ha0, hm, ?_⟩
              by_cases ha0Eq : a0V = .bvar (roBvarIdx 0)
              · rw [ite_eq_left ha0Eq]; c0_hsteps
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ro_ctor_get0 hRo hCdne hm ?_
                apply wp_call_of_spec; apply hC1
                dsimp only [vals, Arg.val, lkScExprIsConst1LvlSoundSpec]
                refine ⟨H, mObj, necV, some unV, R, hRo, hnec,
                  (fun _ => ⟨unV, rfl, hun⟩), hm, fun r hr hiff => ?_⟩
                refine hQ r hr fun hr1 => ?_
                rcases hiff.mp hr1 with ⟨neNm, neLv, rfl, hneNm, hc⟩
                have hneLv : neLv = .param unV := by
                  rcases hc with ⟨h, _⟩ | ⟨_, u', hu', h⟩ | ⟨h, _⟩
                  · cases h
                  · injection hu' with hu''; subst hu''; exact h
                  · cases h
                have hneNmEq : neNm = lkStrName1 "Nonempty" :=
                  (sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_nonempty).mp hneNm
                have hb0 : roBvarIdx 0 = 0 := by decide
                have hb1' : roBvarIdx 1 = 1 := by decide
                rw [hb0] at ha0Eq; rw [hb1'] at hretEq
                subst hneLv hneNmEq ha0Eq hretEq
                exact ⟨n0, n1, bi0, bi1, rfl⟩
              · rw [ite_eq_right ha0Eq]; c0_hsteps
                exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
            | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
            | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
              dsimp only [lkExprTag]; c0_hsteps
              exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
          · rw [ite_eq_right hretEq]; c0_hsteps
            exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
        | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
          dsimp only [lkExprTag]; c0_hsteps
          exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
      · rw [ite_eq_right hlvEq]; c0_hsteps
        exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    | bvar _ | fvar _ | mvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      dsimp only [lkExprTag]; c0_hsteps
      exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    dsimp only [lkExprTag]; c0_hsteps
    exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)

@[expose] def lkScCheckQuotSoundTypeSoundSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, ty, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (tyV : LkExpr) (unV : LkName) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveExprIn H ty tyV ∧ LiveNameIn H uNm unV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → LkExprIsQuotSoundTypeAny unV tyV) → Q (r, ()) m

private theorem sc_roName_quot {nm : LkName}
    (h : roNameIsStr1Pure (lkNameToRo nm) 5#64 0x00000000746F7551#64 0#64 = true) :
    nm = lkStrName1 "Quot" :=
  (sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_quot).mp h

private theorem sc_roName_eq {nm : LkName}
    (h : roNameIsStr1Pure (lkNameToRo nm) 3#64 0x0000000000007145#64 0#64 = true) :
    nm = lkStrName1 "Eq" :=
  (sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_eq).mp h

theorem lk_sc_check_quot_sound_type_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hPar : Γ.Has "lk_sc_lvl_is_param" lkScLvlIsParamSoundSpec)
    (hBvar : Γ.Has "lk_sc_expr_is_bvar" lkScExprIsBvarSoundSpec)
    (hS0 : Γ.Has "lk_sc_expr_is_sort_zero" lkScExprIsSortZeroSoundSpec)
    (hC1 : Γ.Has "lk_sc_expr_is_const1_lvl" lkScExprIsConst1LvlSoundSpec)
    (hQmk : Γ.Has "lk_sc_expr_is_quot_mk_app" lkScExprIsQuotMkAppSoundSpec) :
    ∀ xs m Q X, lkScCheckQuotSoundTypeSoundSpec xs m Q X →
      Func.wp Γ lk_sc_check_quot_sound_type.body xs m Q X := by
  dsimp [lk_sc_check_quot_sound_type]
  rintro ⟨pool, ty, uNm, ⟨⟩⟩ m Q X ⟨H, mObj, tyV, unV, R, hRo, hty, hun, hm, hQ⟩
  have hZero : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  unfold Func.wp lk_sc_check_quot_sound_type_body
  obtain ⟨hne, hev⟩ := ro_liveExpr_ne0_even hty
  c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine ro_liveExpr_tag_spec hRo hty hm ?_
  rcases sc_expr_is_forallE_or_ne7 hty with
    ⟨n0, suV, b1V, bi0, n0p, sup, b1p, rfl, hC0, _, hsu, hb1⟩ | hne7
  · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get1 hRo hC0 hm ?_
    obtain ⟨hsune, hsuev⟩ := ro_liveExpr_ne0_even hsu
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_liveExpr_tag_spec hRo hsu hm ?_
    rcases sc_expr_is_sort_or_ne3 hsu with ⟨lvV, lvp, rfl, hCsu, hlv⟩ | hne3
    · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
      dsimp only [vals, Arg.val]; refine ro_ctor_get0 hRo hCsu hm ?_
      apply wp_call_of_spec; apply hPar; dsimp only [vals, Arg.val, lkScLvlIsParamSoundSpec]
      refine ⟨H, mObj, lvV, unV, R, hRo, hlv, hun, hm, ?_⟩
      by_cases hlvEq : lvV = .param unV
      · rw [ite_eq_left hlvEq]; subst hlvEq; c0_hsteps
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get2 hRo hC0 hm ?_
        obtain ⟨hb1ne, hb1ev⟩ := ro_liveExpr_ne0_even hb1
        c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine ro_liveExpr_tag_spec hRo hb1 hm ?_
        rcases sc_expr_is_forallE_or_ne7 hb1 with
          ⟨n1, r1V, b2V, bi1, n1p, r1p, b2p, rfl, hC1c, _, hr1, hb2⟩ | hne7
        · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
          dsimp only [vals, Arg.val]; refine ro_ctor_get1 hRo hC1c hm ?_
          obtain ⟨hr1ne, hr1ev⟩ := ro_liveExpr_ne0_even hr1
          c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine ro_liveExpr_tag_spec hRo hr1 hm ?_
          rcases sc_expr_is_forallE_or_ne7 hr1 with
            ⟨nr0, rd0V, r2V, bir0, nr0p, rd0p, r2p, rfl, hCr1, _, hrd0, hr2⟩ | hne7
          · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
            dsimp only [vals, Arg.val]; refine ro_ctor_get1 hRo hCr1 hm ?_
            apply wp_call_of_spec; apply hBvar; dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
            refine ⟨H, mObj, rd0V, R, hRo, hrd0, hm, ?_⟩
            by_cases hrd0Eq : rd0V = .bvar (roBvarIdx 0)
            · rw [ite_eq_left hrd0Eq]; c0_hsteps
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ro_ctor_get2 hRo hCr1 hm ?_
              obtain ⟨hr2ne, hr2ev⟩ := ro_liveExpr_ne0_even hr2
              c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
              refine ro_liveExpr_tag_spec hRo hr2 hm ?_
              rcases sc_expr_is_forallE_or_ne7 hr2 with
                ⟨nr1, rd1V, rs0V, bir1, nr1p, rd1p, rs0p, rfl, hCr2, _, hrd1, hrs0⟩ | hne7
              · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
                dsimp only [vals, Arg.val]; refine ro_ctor_get1 hRo hCr2 hm ?_
                apply wp_call_of_spec; apply hBvar
                dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
                refine ⟨H, mObj, rd1V, R, hRo, hrd1, hm, ?_⟩
                by_cases hrd1Eq : rd1V = .bvar (roBvarIdx 1)
                · rw [ite_eq_left hrd1Eq]; c0_hsteps
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine ro_ctor_get2 hRo hCr2 hm ?_
                  apply wp_call_of_spec; apply hS0
                  dsimp only [vals, Arg.val, lkScExprIsSortZeroSoundSpec]
                  refine ⟨H, mObj, rs0V, R, hRo, hrs0, hm, ?_⟩
                  by_cases hrs0Eq : rs0V = .sort .zero
                  · rw [ite_eq_left hrs0Eq]; subst hrs0Eq; c0_hsteps
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                    refine ro_ctor_get2 hRo hC1c hm ?_
                    clear hne hev hty hC0 hsune hsuev hsu hCsu hlv hb1ne hb1ev hb1 hC1c
                    clear hr1ne hr1ev hr1 hCr1 hrd0 hr2ne hr2ev hr2 hCr2 hrd1 hrs0 hPar hS0
                    obtain ⟨hb2ne, hb2ev⟩ := ro_liveExpr_ne0_even hb2
                    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                    refine ro_liveExpr_tag_spec hRo hb2 hm ?_
                    rcases sc_expr_is_forallE_or_ne7 hb2 with
                      ⟨n2, d2V, b3V, bi2, n2p, d2p, b3p, rfl, hC2, _, hd2, hb3⟩ | hne7
                    · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
                      dsimp only [vals, Arg.val]; refine ro_ctor_get1 hRo hC2 hm ?_
                      apply wp_call_of_spec; apply hBvar
                      dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
                      refine ⟨H, mObj, d2V, R, hRo, hd2, hm, ?_⟩
                      by_cases hd2Eq : d2V = .bvar (roBvarIdx 1)
                      · rw [ite_eq_left hd2Eq]; c0_hsteps
                        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                        refine ro_ctor_get2 hRo hC2 hm ?_
                        obtain ⟨hb3ne, hb3ev⟩ := ro_liveExpr_ne0_even hb3
                        c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                        refine ro_liveExpr_tag_spec hRo hb3 hm ?_
                        rcases sc_expr_is_forallE_or_ne7 hb3 with
                          ⟨n3, d3V, b4V, bi3, n3p, d3p, b4p, rfl, hC3, _, hd3, hb4⟩ | hne7
                        · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
                          dsimp only [vals, Arg.val]; refine ro_ctor_get1 hRo hC3 hm ?_
                          apply wp_call_of_spec; apply hBvar
                          dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
                          refine ⟨H, mObj, d3V, R, hRo, hd3, hm, ?_⟩
                          by_cases hd3Eq : d3V = .bvar (roBvarIdx 2)
                          · rw [ite_eq_left hd3Eq]; c0_hsteps
                            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                            refine ro_ctor_get2 hRo hC3 hm ?_
                            obtain ⟨hb4ne, hb4ev⟩ := ro_liveExpr_ne0_even hb4
                            c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                            refine ro_liveExpr_tag_spec hRo hb4 hm ?_
                            rcases sc_expr_is_forallE_or_ne7 hb4 with
                              ⟨n4, htyV, retV, bi4, n4p, htyp, retp, rfl, hC4, _, hht, hret⟩ | hne7
                            · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
                              dsimp only [vals, Arg.val]; refine ro_ctor_get1 hRo hC4 hm ?_
                              obtain ⟨hhtne, hhtev⟩ := ro_liveExpr_ne0_even hht
                              c0_hsteps; apply wp_call_of_spec; apply hTag
                              dsimp only [vals, Arg.val]; refine ro_liveExpr_tag_spec hRo hht hm ?_
                              rcases sc_expr_is_app_or_ne5 hht with
                                ⟨h1V, ha0V, h1p, ha0p, rfl, hCht, hh1, hha0⟩ | hne5
                              · dsimp only [lkExprTag]; c0_hsteps; apply wp_call_of_spec; apply hGet
                                dsimp only [vals, Arg.val]; refine ro_ctor_get1 hRo hCht hm ?_
                                apply wp_call_of_spec; apply hBvar
                                dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
                                refine ⟨H, mObj, ha0V, R, hRo, hha0, hm, ?_⟩
                                by_cases hha0Eq : ha0V = .bvar (roBvarIdx 0)
                                · rw [ite_eq_left hha0Eq]; c0_hsteps
                                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                  refine ro_ctor_get0 hRo hCht hm ?_
                                  obtain ⟨hh1ne, hh1ev⟩ := ro_liveExpr_ne0_even hh1
                                  c0_hsteps; apply wp_call_of_spec; apply hTag
                                  dsimp only [vals, Arg.val]
                                  refine ro_liveExpr_tag_spec hRo hh1 hm ?_
                                  rcases sc_expr_is_app_or_ne5 hh1 with
                                    ⟨h0V, ha1V, h0p, ha1p, rfl, hCh1, hh0, hha1⟩ | hne5
                                  · dsimp only [lkExprTag]; c0_hsteps
                                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                    refine ro_ctor_get1 hRo hCh1 hm ?_
                                    apply wp_call_of_spec; apply hBvar
                                    dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
                                    refine ⟨H, mObj, ha1V, R, hRo, hha1, hm, ?_⟩
                                    by_cases hha1Eq : ha1V = .bvar (roBvarIdx 1)
                                    · rw [ite_eq_left hha1Eq]; c0_hsteps
                                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                      refine ro_ctor_get0 hRo hCh1 hm ?_
                                      apply wp_call_of_spec; apply hBvar
                                      dsimp only [vals, Arg.val, lkScExprIsBvarSoundSpec]
                                      refine ⟨H, mObj, h0V, R, hRo, hh0, hm, ?_⟩
                                      by_cases hh0Eq : h0V = .bvar (roBvarIdx 2)
                                      · rw [ite_eq_left hh0Eq]; c0_hsteps
                                        apply wp_call_of_spec; apply hGet
                                        dsimp only [vals, Arg.val]
                                        refine ro_ctor_get2 hRo hC4 hm ?_
                                        clear hb2ne hb2ev hb2 hC2 hd2 hb3ne hb3ev hb3 hC3 hd3
                                        clear hb4ne hb4ev hb4 hC4 hhtne hhtev hht hCht hha0
                                        clear hh1ne hh1ev hh1 hCh1 hh0 hha1
                                        obtain ⟨hretne, hretev⟩ := ro_liveExpr_ne0_even hret
                                        c0_hsteps; apply wp_call_of_spec; apply hTag
                                        dsimp only [vals, Arg.val]
                                        refine ro_liveExpr_tag_spec hRo hret hm ?_
                                        rcases sc_expr_is_app_or_ne5 hret with
                                          ⟨eq2V, mkBV, eq2p, mkBp, rfl, hCret, heq2, hmkB⟩ | hne5
                                        · dsimp only [lkExprTag]; c0_hsteps
                                          apply wp_call_of_spec; apply hGet
                                          dsimp only [vals, Arg.val]
                                          refine ro_ctor_get1 hRo hCret hm ?_
                                          apply wp_call_of_spec; apply hQmk
                                          dsimp only [vals, Arg.val, lkScExprIsQuotMkAppSoundSpec]
                                          refine ⟨H, mObj, mkBV, unV, R, hRo, hmkB, hun, hm,
                                            fun rB hrB hB => ?_⟩
                                          rcases hrB with rfl | rfl
                                          · c0_hsteps
                                            exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                                          · have hmkBEq := hB rfl; c0_hsteps
                                            apply wp_call_of_spec; apply hGet
                                            dsimp only [vals, Arg.val]
                                            refine ro_ctor_get0 hRo hCret hm ?_
                                            obtain ⟨heq2ne, heq2ev⟩ := ro_liveExpr_ne0_even heq2
                                            c0_hsteps; apply wp_call_of_spec; apply hTag
                                            dsimp only [vals, Arg.val]
                                            refine ro_liveExpr_tag_spec hRo heq2 hm ?_
                                            rcases sc_expr_is_app_or_ne5 heq2 with
                                              ⟨eq1V, mkAV, eq1p, mkAp, rfl, hCeq2, heq1, hmkA⟩
                                              | hne5
                                            · dsimp only [lkExprTag]; c0_hsteps
                                              apply wp_call_of_spec; apply hGet
                                              dsimp only [vals, Arg.val]
                                              refine ro_ctor_get1 hRo hCeq2 hm ?_
                                              apply wp_call_of_spec; apply hQmk
                                              dsimp only [vals, Arg.val,
                                                lkScExprIsQuotMkAppSoundSpec]
                                              refine ⟨H, mObj, mkAV, unV, R, hRo, hmkA, hun, hm,
                                                fun rA hrA hA => ?_⟩
                                              rcases hrA with rfl | rfl
                                              · c0_hsteps
                                                exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                                              · have hmkAEq := hA rfl; c0_hsteps
                                                apply wp_call_of_spec; apply hGet
                                                dsimp only [vals, Arg.val]
                                                refine ro_ctor_get0 hRo hCeq2 hm ?_
                                                obtain ⟨heq1ne, heq1ev⟩ := ro_liveExpr_ne0_even heq1
                                                c0_hsteps; apply wp_call_of_spec; apply hTag
                                                dsimp only [vals, Arg.val]
                                                refine ro_liveExpr_tag_spec hRo heq1 hm ?_
                                                rcases sc_expr_is_app_or_ne5 heq1 with
                                                  ⟨eqcV, qtV, eqcp, qtp, rfl, hCeq1, heqc, hqt⟩
                                                  | hne5
                                                · dsimp only [lkExprTag]; c0_hsteps
                                                  apply wp_call_of_spec; apply hGet
                                                  dsimp only [vals, Arg.val]
                                                  refine ro_ctor_get1 hRo hCeq1 hm ?_
                                                  obtain ⟨hqtne, hqtev⟩ := ro_liveExpr_ne0_even hqt
                                                  c0_hsteps; apply wp_call_of_spec; apply hTag
                                                  dsimp only [vals, Arg.val]
                                                  refine ro_liveExpr_tag_spec hRo hqt hm ?_
                                                  rcases sc_expr_is_app_or_ne5 hqt with
                                                    ⟨qt1V, qa3V, qt1p, qa3p, rfl, hCqt,
                                                      hqt1, hqa3⟩ | hne5
                                                  · dsimp only [lkExprTag]; c0_hsteps
                                                    apply wp_call_of_spec; apply hGet
                                                    dsimp only [vals, Arg.val]
                                                    refine ro_ctor_get1 hRo hCqt hm ?_
                                                    apply wp_call_of_spec; apply hBvar
                                                    dsimp only [vals, Arg.val,
                                                      lkScExprIsBvarSoundSpec]
                                                    refine ⟨H, mObj, qa3V, R, hRo, hqa3, hm, ?_⟩
                                                    by_cases hqa3Eq : qa3V = .bvar (roBvarIdx 3)
                                                    · rw [ite_eq_left hqa3Eq]; c0_hsteps
                                                      apply wp_call_of_spec; apply hGet
                                                      dsimp only [vals, Arg.val]
                                                      refine ro_ctor_get0 hRo hCqt hm ?_
                                                      obtain ⟨hqt1ne, hqt1ev⟩ :=
                                                        ro_liveExpr_ne0_even hqt1
                                                      c0_hsteps; apply wp_call_of_spec; apply hTag
                                                      dsimp only [vals, Arg.val]
                                                      refine ro_liveExpr_tag_spec hRo hqt1 hm ?_
                                                      rcases sc_expr_is_app_or_ne5 hqt1 with
                                                        ⟨qtcV, qa4V, qtcp, qa4p, rfl, hCqt1,
                                                          hqtc, hqa4⟩ | hne5
                                                      · dsimp only [lkExprTag]; c0_hsteps
                                                        apply wp_call_of_spec; apply hGet
                                                        dsimp only [vals, Arg.val]
                                                        refine ro_ctor_get1 hRo hCqt1 hm ?_
                                                        apply wp_call_of_spec; apply hBvar
                                                        dsimp only [vals, Arg.val,
                                                          lkScExprIsBvarSoundSpec]
                                                        refine ⟨H, mObj, qa4V, R, hRo, hqa4, hm, ?_⟩
                                                        by_cases hqa4Eq : qa4V = .bvar (roBvarIdx 4)
                                                        · rw [ite_eq_left hqa4Eq]; c0_hsteps
                                                          apply wp_call_of_spec; apply hGet
                                                          dsimp only [vals, Arg.val]
                                                          refine ro_ctor_get0 hRo hCqt1 hm ?_
                                                          apply wp_call_of_spec; apply hC1
                                                          dsimp only [vals, Arg.val,
                                                            lkScExprIsConst1LvlSoundSpec]
                                                          refine ⟨H, mObj, qtcV, some unV, R,
                                                            hRo, hqtc, (fun _ => ⟨unV, rfl, hun⟩),
                                                            hm, fun rq hrq hqIff => ?_⟩
                                                          rcases hrq with rfl | rfl
                                                          · c0_hsteps
                                                            exact hQ 0#32 (Or.inl rfl)
                                                              (fun h => by cases h)
                                                          · rcases hqIff.mp rfl with
                                                              ⟨qNm, qLv, rfl, hqNm, hqc⟩
                                                            have hqLv : qLv = .param unV := by
                                                              rcases hqc with
                                                                ⟨h, _⟩ | ⟨_, u', hu', h⟩ | ⟨h, _⟩
                                                              · cases h
                                                              · injection hu' with hu''
                                                                subst hu''; exact h
                                                              · cases h
                                                            have hqNmEq : qNm = lkStrName1 "Quot" :=
                                                              sc_roName_quot hqNm
                                                            clear hretne hretev hret hCret heq2ne
                                                            clear heq2ev heq2 hCeq2 hmkB hmkA heq1ne
                                                            clear heq1ev heq1 hqtne hqtev hqt hCqt
                                                            clear hqa3 hqt1ne hqt1ev hqt1 hCqt1 hqtc
                                                            clear hqa4 hBvar hQmk
                                                            c0_hsteps
                                                            apply wp_call_of_spec; apply hGet
                                                            dsimp only [vals, Arg.val]
                                                            refine ro_ctor_get0 hRo hCeq1 hm ?_
                                                            apply wp_call_of_spec; apply hC1
                                                            dsimp only [vals, Arg.val,
                                                              lkScExprIsConst1LvlSoundSpec]
                                                            refine ⟨H, mObj, eqcV, some unV, R,
                                                              hRo, heqc, (fun _ => ⟨unV, rfl, hun⟩),
                                                              hm, fun re hre heIff => ?_⟩
                                                            refine hQ re hre fun hre1 => ?_
                                                            rcases heIff.mp hre1 with
                                                              ⟨eNm, eLv, rfl, heNm, hec⟩
                                                            have heLv : eLv = .max (.succ .zero)
                                                              (.param unV) ∨ eLv = .param unV := by
                                                              rcases hec with
                                                                ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, u', hu', h⟩
                                                              · cases h
                                                              · cases h
                                                              · injection hu' with hu''
                                                                subst hu''; exact h
                                                            have heNmEq : eNm = lkStrName1 "Eq" :=
                                                              sc_roName_eq heNm
                                                            have hb0 : roBvarIdx 0 = 0 := rfl
                                                            have hb1' : roBvarIdx 1 = 1 := rfl
                                                            have hb2' : roBvarIdx 2 = 2 := rfl
                                                            have hb3' : roBvarIdx 3 = 3 := rfl
                                                            have hb4' : roBvarIdx 4 = 4 := rfl
                                                            unfold LkExprIsQuotMkApp at hmkAEq
                                                            unfold LkExprIsQuotMkApp at hmkBEq
                                                            rw [hb0] at hrd0Eq hha0Eq
                                                            rw [hb1'] at hrd1Eq hd2Eq hha1Eq hmkBEq
                                                            rw [hb2'] at hd3Eq hh0Eq hmkAEq
                                                            rw [hb3'] at hqa3Eq
                                                            rw [hb4'] at hqa4Eq
                                                            subst hqLv hqNmEq heNmEq hrd0Eq hrd1Eq
                                                              hd2Eq hd3Eq hha0Eq hha1Eq hh0Eq
                                                              hmkAEq hmkBEq hqa3Eq hqa4Eq
                                                            exact ⟨eLv, heLv, n0, n1, nr0, nr1,
                                                              n2, n3, n4, bi0, bi1, bir0, bir1,
                                                              bi2, bi3, bi4, rfl⟩
                                                        · rw [ite_eq_right hqa4Eq]; c0_hsteps
                                                          exact hZero
                                                      · c0_hsteps; exact hZero
                                                    · rw [ite_eq_right hqa3Eq]; c0_hsteps
                                                      exact hZero
                                                  · c0_hsteps; exact hZero
                                                · c0_hsteps; exact hZero
                                            · c0_hsteps; exact hZero
                                        · c0_hsteps; exact hZero
                                      · rw [ite_eq_right hh0Eq]; c0_hsteps; exact hZero
                                    · rw [ite_eq_right hha1Eq]; c0_hsteps; exact hZero
                                  · c0_hsteps; exact hZero
                                · rw [ite_eq_right hha0Eq]; c0_hsteps; exact hZero
                              · c0_hsteps; exact hZero
                            · c0_hsteps; exact hZero
                          · rw [ite_eq_right hd3Eq]; c0_hsteps; exact hZero
                        · c0_hsteps; exact hZero
                      · rw [ite_eq_right hd2Eq]; c0_hsteps; exact hZero
                    · c0_hsteps; exact hZero
                  · rw [ite_eq_right hrs0Eq]; c0_hsteps; exact hZero
                · rw [ite_eq_right hrd1Eq]; c0_hsteps; exact hZero
              · c0_hsteps; exact hZero
            · rw [ite_eq_right hrd0Eq]; c0_hsteps; exact hZero
          · c0_hsteps; exact hZero
        · c0_hsteps; exact hZero
      · rw [ite_eq_right hlvEq]; c0_hsteps; exact hZero
    · c0_hsteps; exact hZero
  · c0_hsteps; exact hZero

@[expose] def lkScCheckCanonStd3AxiomSoundSpec : Spec [i64, i64] [i32] :=
  fun (_pool, ci, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (ciV : LkConstInfo) (R : Mem 64 → Prop),
      LkDecodeObjsRo H mObj ∧ LiveCInfoIn H ci ciV ∧ (Eq mObj ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → ∃ av, ciV = .axInfo av ∧ LkAxiomIsCanonStd3Any av) → Q (r, ()) m

theorem lk_sc_check_canon_std3_axiom_sound_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hS1 : Γ.Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec)
    (hS2 : Γ.Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec)
    (hPe : Γ.Has "lk_sc_check_propext_type" lkScCheckPropextTypeSoundSpec)
    (hQs : Γ.Has "lk_sc_check_quot_sound_type" lkScCheckQuotSoundTypeSoundSpec)
    (hCh : Γ.Has "lk_sc_check_choice_type" lkScCheckChoiceTypeSoundSpec) :
    ∀ xs m Q X, lkScCheckCanonStd3AxiomSoundSpec xs m Q X →
      Func.wp Γ lk_sc_check_canon_std3_axiom.body xs m Q X := by
  dsimp [lk_sc_check_canon_std3_axiom]
  rintro ⟨pool, ci, ⟨⟩⟩ m Q X ⟨H, mObj, ciV, R, hRo, hci, hm, hQ⟩
  unfold Func.wp lk_sc_check_canon_std3_axiom_body
  obtain ⟨hci0, hciE⟩ := ro_liveCInfo_ne0_even hci
  cases ciV with
  | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
    rcases hci with ⟨_, hC, _⟩
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hC hm ?_; c0_hsteps
    exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
  | axInfo av =>
    rcases av with ⟨⟨nmV, lpsV, tyV⟩, isu⟩
    rcases hci with ⟨vp, hCi, cvp, hAv, nm, lps, ty, hCv, hnm, hlps, hty⟩
    obtain ⟨hv0, hvns, _⟩ := liveCtor_extract_lt hAv
    have hvE : (vp &&& 1#64) = 0#64 := by unfold isTaggedScalar at hvns; simpa using hvns
    obtain ⟨hcv0, hcvns, _⟩ := liveCtor_extract_lt hCv
    have hcvE : (cvp &&& 1#64) = 0#64 := by unfold isTaggedScalar at hcvns; simpa using hcvns
    c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine ro_ctor_tag hRo hCi hm ?_; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ro_ctor_get0 hRo hCi hm ?_; c0_hsteps
    apply wp_call_of_spec; apply hU8; dsimp only [vals, Arg.val]
    refine ro_ctor_get_u8 hRo hAv hm 0 (by simp) (by simp) (by simp) ?_
    cases isu
    · have hb0 : (BitVec.ofNat 8
          (([if false = true then (1 : UInt8) else 0][0]'(by simp)).toNat)).setWidth 32 = 0#32 :=
        by decide
      rw [hb0]; c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hAv hm ?_; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get0 hRo hCv hm ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get1 hRo hCv hm ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ro_ctor_get2 hRo hCv hm ?_
      apply wp_call_of_spec; apply hS1; dsimp only [vals, Arg.val, lkScNameIsStr1SoundSpec]
      refine ⟨H, mObj, nmV, R, hRo, hnm, hm, ?_⟩
      by_cases hpe : roNameIsStr1Pure (lkNameToRo nmV) 8 0x00747865706F7270 0 = true
      · rw [ite_eq_left hpe]
        cases lpsV with
        | nil =>
          rw [LkListRealizes] at hlps; subst hlps; c0_hsteps
          apply wp_call_of_spec; apply hPe
          dsimp only [vals, Arg.val, lkScCheckPropextTypeSoundSpec]
          refine ⟨H, mObj, tyV, R, hRo, hty, hm, fun r hr hok => hQ r hr fun hr1 => ?_⟩
          have hnmEq : nmV = lkStrName1 "propext" :=
            (sc_roNameIsStr1Pure_iff (by decide) (by decide) sc_pb_propext).mp hpe
          exact ⟨⟨⟨nmV, [], tyV⟩, false⟩, rfl, rfl, Or.inl ⟨hnmEq, rfl, hok hr1⟩⟩
        | cons _ _ =>
          rcases hlps with ⟨_, _, hClp, _, _⟩
          obtain ⟨_, hlpns, _⟩ := liveCtor_extract_lt hClp
          have hlpne : lps ≠ 1#64 := fun h => by rw [h] at hlpns; simp [isTaggedScalar] at hlpns
          c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
      · rw [ite_eq_right hpe]
        cases lpsV with
        | nil =>
          rw [LkListRealizes] at hlps; subst hlps
          have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
          c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
        | cons uV tlV =>
          rcases hlps with ⟨up, tlp, hClp, hu, htl⟩
          obtain ⟨hlp0, hlpns, _⟩ := liveCtor_extract_lt hClp
          have hlpE : (lps &&& 1#64) = 0#64 := by unfold isTaggedScalar at hlpns; simpa using hlpns
          c0_hsteps; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine ro_ctor_tag hRo hClp hm ?_; c0_hsteps
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get1 hRo hClp hm ?_
          cases tlV with
          | cons _ _ =>
            rcases htl with ⟨_, _, hCtl, _, _⟩
            obtain ⟨_, htlns, _⟩ := liveCtor_extract_lt hCtl
            have htlne : tlp ≠ 1#64 := fun h => by rw [h] at htlns; simp [isTaggedScalar] at htlns
            c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
          | nil =>
            rw [LkListRealizes] at htl; subst htl; c0_hsteps
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get0 hRo hClp hm ?_
            by_cases huA : uV = .anonymous
            · subst huA; rw [LkName.Realizes] at hu; subst hu
              have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
              c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
            · have ⟨hu0, huE⟩ : up ≠ 0#64 ∧ (up &&& 1#64) = 0#64 := by
                cases uV with
                | anonymous => exact absurd rfl huA
                | str _ _ | num _ _ =>
                  rcases hu with ⟨_, _, hCu, _, _⟩
                  obtain ⟨h0, hns, _⟩ := liveCtor_extract_lt hCu
                  exact ⟨h0, by unfold isTaggedScalar at hns; simpa using hns⟩
              c0_hsteps; apply wp_call_of_spec; apply hS2
              dsimp only [vals, Arg.val, lkScNameIsStr2SoundSpec]
              refine ⟨H, mObj, nmV, R, hRo, hnm, hm, ?_⟩
              by_cases hqs : roNameIsStr2Pure (lkNameToRo nmV) 5 0x00000000746F7551
                  0 6 0x000000646E756F73 = true
              · rw [ite_eq_left hqs]; c0_hsteps
                apply wp_call_of_spec; apply hQs
                dsimp only [vals, Arg.val, lkScCheckQuotSoundTypeSoundSpec]
                refine ⟨H, mObj, tyV, uV, R, hRo, hty, hu, hm,
                  fun r hr hok => hQ r hr fun hr1 => ?_⟩
                have hnmEq : nmV = lkStrName2 "Quot" "sound" :=
                  (sc_roNameIsStr2Pure_iff (by decide) (by decide) sc_pb_quot
                    (by decide) (by decide) sc_pb_sound).mp hqs
                exact ⟨⟨⟨nmV, [uV], tyV⟩, false⟩, rfl, rfl,
                  Or.inr (Or.inl ⟨uV, huA, hnmEq, rfl, hok hr1⟩)⟩
              · rw [ite_eq_right hqs]; c0_hsteps
                apply wp_call_of_spec; apply hS2
                dsimp only [vals, Arg.val, lkScNameIsStr2SoundSpec]
                refine ⟨H, mObj, nmV, R, hRo, hnm, hm, ?_⟩
                by_cases hch : roNameIsStr2Pure (lkNameToRo nmV) 10 0x6163697373616C43
                    0x000000000000006C 7 0x00006563696F6863 = true
                · rw [ite_eq_left hch]; c0_hsteps
                  apply wp_call_of_spec; apply hCh
                  dsimp only [vals, Arg.val, lkScCheckChoiceTypeSoundSpec]
                  refine ⟨H, mObj, tyV, uV, R, hRo, hty, hu, hm,
                    fun r hr hok => hQ r hr fun hr1 => ?_⟩
                  have hnmEq : nmV = lkStrName2 "Classical" "choice" :=
                    (sc_roNameIsStr2Pure_iff (by decide) (by decide) sc_pb_classical
                      (by decide) (by decide) sc_pb_choice).mp hch
                  exact ⟨⟨⟨nmV, [uV], tyV⟩, false⟩, rfl, rfl,
                    Or.inr (Or.inr ⟨uV, huA, hnmEq, rfl, hok hr1⟩)⟩
                · rw [ite_eq_right hch]; c0_hsteps
                  exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    · have hb1 : (BitVec.ofNat 8
          (([if true = true then (1 : UInt8) else 0][0]'(by simp)).toNat)).setWidth 32 = 1#32 :=
        by decide
      rw [hb1]; c0_hsteps; exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)

/-! ## 2b. `sfCanonΓL1` Direct Lifts for All 15 `lkStd3CleanAxiom_fns` Soundness Specs -/

private theorem sc_sub_filter (p : Fn → Bool) {xs ys : List Fn}
    (h : ys.filter p = xs) : List.Sublist xs ys :=
  h ▸ List.filter_sublist

private abbrev scAxCoreCallees : List Fn :=
  [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_string_size, lk_string_byte_at, lk_name_eq]

private theorem scAxCore_sub_lt : List.Sublist scAxCoreCallees lkCoreFullMod.fns := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_string_size,
      lk_string_byte_at] lkObj_fns :=
    sc_sub_filter (fun f =>
      (["lk_obj_tag", "lk_ctor_get", "lk_ctor_get_uint8",
        "lk_string_size", "lk_string_byte_at"] : List Sym).contains f.name) rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    sc_sub_filter (·.name == "lk_name_eq") rfl
  have h := FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hO hN
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  simpa only [List.nil_append, List.append_nil, List.cons_append] using h

private theorem scSfAx_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (k : Nat) {f : Fn} {S : Spec f.as f.rs}
    (htake : lkStd3CleanAxiom_fns.take (k + 1) = lkStd3CleanAxiom_fns.take k ++ [f])
    (hlive : (((scAxCoreCallees ++ lkStd3CleanAxiom_fns.take k) ++ [f]).map Fn.name).all
      FullWpEmbed.sfIsLiveName = true)
    (hwf : f.Wf)
    (hcalls : Module.checkFnsCallsOk []
      ((scAxCoreCallees ++ lkStd3CleanAxiom_fns.take k).map Fn.sig) [] [f] = true)
    (hnoind : fnNoCallInd f = true) (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSub : List.Sublist ((scAxCoreCallees ++ lkStd3CleanAxiom_fns.take k) ++ [f])
      lkSfRtCoreEnv_fns := by
    have hSc : List.Sublist (lkStd3CleanAxiom_fns.take (k + 1)) lkStd3CleanCache_fns := by
      have h := std3Clean_parts_sub (List.nil_sublist _) (List.take_sublist (k + 1) _)
        (List.nil_sublist _)
      simpa only [List.nil_append, List.append_nil] using h
    have hAll := std3Clean_sub_l1 scAxCore_sub_lt (List.nil_sublist _) hSc
    rw [htake] at hAll; simpa only [List.append_nil, List.append_assoc] using hAll
  exact sfL1_has_of_sub_d2 ro hnd (callees := scAxCoreCallees ++ lkStd3CleanAxiom_fns.take k)
    (f := f) hSub hlive hwf hcalls hnoind hxf hwp

/-- Combined `sfCanonΓL1` exact functional-soundness lift for all `8` `lk_sc_*` entrypoints called
directly by `lkSfV2Std3Src` (`lk_sc_name_is_str1`, `lk_sc_name_is_str2`, `lk_sc_std_quot_tag`,
`lk_sc_lvl_is_param`, `lk_sc_expr_is_bvar`, `lk_sc_expr_is_sort_zero`, `lk_sc_expr_is_const1_lvl`,
`lk_sc_check_canon_std3_axiom`). -/
theorem sfCanonΓL1_has_sc_std3_sound (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_is_str1" lkScNameIsStr1SoundSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_is_str2" lkScNameIsStr2SoundSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_std_quot_tag" lkScStdQuotTagSoundSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_lvl_is_param" lkScLvlIsParamSoundSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_expr_is_bvar" lkScExprIsBvarSoundSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_expr_is_sort_zero" lkScExprIsSortZeroSoundSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_expr_is_const1_lvl" lkScExprIsConst1LvlSoundSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_check_canon_std3_axiom"
      lkScCheckCanonStd3AxiomSoundSpec := by
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  have hU8 := FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd
  have hSz := FullWpL1Env.sfCanonΓL1_has_string_size ro hnd
  have hBy := FullWpL1Env.sfCanonΓL1_has_string_byte_at ro hnd
  have hNeq := UnivArenaDriverWpModeV.sfCanonΓL1_has_name_eq_ro ro hnd
  have h0 := scSfAx_has ro hnd 0 (f := lk_sc_str_eq_packed) rfl (by t_kernel_rfl)
    lk_sc_str_eq_packed_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_str_eq_packed_sound_wp _ hTag hSz hBy xs m Q _ hs)
  have h1 := scSfAx_has ro hnd 1 (f := lk_sc_name_is_str1) rfl (by t_kernel_rfl)
    lk_sc_name_is_str1_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_name_is_str1_sound_wp _ hTag hGet h0 xs m Q _ hs)
  have h2 := scSfAx_has ro hnd 2 (f := lk_sc_name_is_str2) rfl (by t_kernel_rfl)
    lk_sc_name_is_str2_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_name_is_str2_sound_wp _ hTag hGet h0 h1 xs m Q _ hs)
  have h3 := scSfAx_has ro hnd 3 (f := lk_sc_std_quot_tag) rfl (by t_kernel_rfl)
    lk_sc_std_quot_tag_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_std_quot_tag_sound_wp _ hTag hGet h0 h1 xs m Q _ hs)
  have h4 := scSfAx_has ro hnd 4 (f := lk_sc_lvl_is_one) rfl (by t_kernel_rfl)
    lk_sc_lvl_is_one_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_lvl_is_one_sound_wp _ hTag hGet xs m Q _ hs)
  have h5 := scSfAx_has ro hnd 5 (f := lk_sc_lvl_is_param) rfl (by t_kernel_rfl)
    lk_sc_lvl_is_param_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_lvl_is_param_sound_wp _ hTag hGet hNeq xs m Q _ hs)
  have h6 := scSfAx_has ro hnd 6 (f := lk_sc_lvl_is_max_one_param) rfl (by t_kernel_rfl)
    lk_sc_lvl_is_max_one_param_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_lvl_is_max_one_param_sound_wp _ hTag hGet h4 h5 xs m Q _ hs)
  have h7 := scSfAx_has ro hnd 7 (f := lk_sc_expr_is_bvar) rfl (by t_kernel_rfl)
    lk_sc_expr_is_bvar_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_expr_is_bvar_sound_wp _ hTag hGet xs m Q _ hs)
  have h8 := scSfAx_has ro hnd 8 (f := lk_sc_expr_is_sort_zero) rfl (by t_kernel_rfl)
    lk_sc_expr_is_sort_zero_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_expr_is_sort_zero_sound_wp _ hTag hGet xs m Q _ hs)
  have h9 := scSfAx_has ro hnd 9 (f := lk_sc_expr_is_const1_lvl) rfl (by t_kernel_rfl)
    lk_sc_expr_is_const1_lvl_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_expr_is_const1_lvl_sound_wp _ hTag hGet h1 h4 h5 h6 xs m Q _ hs)
  have h10 := scSfAx_has ro hnd 10 (f := lk_sc_expr_is_quot_mk_app) rfl (by t_kernel_rfl)
    lk_sc_expr_is_quot_mk_app_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_expr_is_quot_mk_app_sound_wp _ hTag hGet h7 h2 h5 xs m Q _ hs)
  have h11 := scSfAx_has ro hnd 11 (f := lk_sc_check_propext_type) rfl (by t_kernel_rfl)
    lk_sc_check_propext_type_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_check_propext_type_sound_wp _ hTag hGet h1 h7 h8 h9 xs m Q _ hs)
  have h12 := scSfAx_has ro hnd 12 (f := lk_sc_check_choice_type) rfl (by t_kernel_rfl)
    lk_sc_check_choice_type_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_check_choice_type_sound_wp _ hTag hGet h5 h7 h9 xs m Q _ hs)
  have h13 := scSfAx_has ro hnd 13 (f := lk_sc_check_quot_sound_type) rfl (by t_kernel_rfl)
    lk_sc_check_quot_sound_type_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_check_quot_sound_type_sound_wp _ hTag hGet h5 h7 h8 h9 h10 xs m Q _ hs)
  have h14 := scSfAx_has ro hnd 14 (f := lk_sc_check_canon_std3_axiom) rfl (by t_kernel_rfl)
    lk_sc_check_canon_std3_axiom_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_sc_check_canon_std3_axiom_sound_wp _ hTag hGet hU8 h1 h2 h11 h13 h12 xs m Q _ hs)
  exact ⟨h1, h2, h3, h5, h7, h8, h9, h14⟩

end

/-! ## 3. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 LkNameNotStdQuot
#assert_std3 LkExprIsQuotSoundTypeAny
#assert_std3 LkAxiomIsCanonStd3Any
#assert_std3 lkAxiomIsCanonStd3_of_any_438
#assert_std3 sc_liveNat_eq_box_iff
#assert_std3 sc_liveNat_eq_const_iff
#assert_std3 lkDecodeObjsRo_to_upNameAt
#assert_std3 lkScStrEqPackedSoundSpec
#assert_std3 lk_sc_str_eq_packed_sound_wp
#assert_std3 lkScNameIsStr1SoundSpec
#assert_std3 lk_sc_name_is_str1_sound_wp
#assert_std3 lkScNameIsStr2SoundSpec
#assert_std3 lk_sc_name_is_str2_sound_wp
#assert_std3 lkScStdQuotTagSoundSpec
#assert_std3 lk_sc_std_quot_tag_sound_wp
#assert_std3 lkScLvlIsOneSoundSpec
#assert_std3 lk_sc_lvl_is_one_sound_wp
#assert_std3 lkScLvlIsParamSoundSpec
#assert_std3 lk_sc_lvl_is_param_sound_wp
#assert_std3 lkScLvlIsMaxOneParamSoundSpec
#assert_std3 lk_sc_lvl_is_max_one_param_sound_wp
#assert_std3 lkScExprIsBvarSoundSpec
#assert_std3 lk_sc_expr_is_bvar_sound_wp
#assert_std3 lkScExprIsSortZeroSoundSpec
#assert_std3 lk_sc_expr_is_sort_zero_sound_wp
#assert_std3 LkExprIsConst1Lvl
#assert_std3 lkScExprIsConst1LvlSoundSpec
#assert_std3 lk_sc_expr_is_const1_lvl_sound_wp
#assert_std3 sc_pb_eq
#assert_std3 sc_pb_iff
#assert_std3 sc_pb_nonempty
#assert_std3 sc_pb_refl
#assert_std3 sc_pb_intro
#assert_std3 sc_pb_propext
#assert_std3 sc_pb_sound
#assert_std3 sc_pb_classical
#assert_std3 sc_pb_choice
#assert_std3 sc_roNameIsStr1Pure_iff
#assert_std3 sc_roNameIsStr2Pure_iff
#assert_std3 sc_expr_is_sort_or_ne3
#assert_std3 sc_expr_is_const_or_ne4
#assert_std3 sc_expr_is_app_or_ne5
#assert_std3 sc_expr_is_forallE_or_ne7
#assert_std3 LkExprIsQuotMkApp
#assert_std3 lkScExprIsQuotMkAppSoundSpec
#assert_std3 lk_sc_expr_is_quot_mk_app_sound_wp
#assert_std3 lkScCheckPropextTypeSoundSpec
#assert_std3 lk_sc_check_propext_type_sound_wp
#assert_std3 lkScCheckChoiceTypeSoundSpec
#assert_std3 lk_sc_check_choice_type_sound_wp
#assert_std3 lkScCheckQuotSoundTypeSoundSpec
#assert_std3 lk_sc_check_quot_sound_type_sound_wp
#assert_std3 lkScCheckCanonStd3AxiomSoundSpec
#assert_std3 lk_sc_check_canon_std3_axiom_sound_wp
#assert_std3 sfCanonΓL1_has_sc_std3_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpSc
