/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Real-C0 `LocalCtx` Ext-WPs & Core `SfAlgLctxStateAt` Transitions
(`SingleFile/UnivAlgLctxWpFreshCore`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) core foundation for Wave-E3
`SF-E3-AlgLctx` directly against REAL compiled C0 bodies in `lkSfRtLiveMod` / `lkSfFullMod`
(ZERO mocks, ZERO `Env.override` shadowing!):

1. **Real Compiled C0 WPs over `lkDecExtCoreSpec` (`7` `LocalCtx` C0 bodies):**
   `lk_ngen_next_ext_wp`, `lk_ldecl_mk_cdecl_ext_wp`, `lk_ldecl_mk_ldecl_ext_wp`,
   `lk_lctx_mk_cdecl_ext_wp`, `lk_lctx_mk_ldecl_ext_wp`, `lk_lctx_mk_cdecl_fresh_ext_wp`,
   and `lk_lctx_mk_ldecl_fresh_ext_wp`.
2. **Explicit-Witness `SfAlgLctxStateAt` & Exact `LkRcInv` Transitions:**
   `sfaSt_inc_spec`, `sfaSt_dec_spec`, `sfaSt_dec_nonfree_spec`, `sfaSt_repack_insert_nonExpr`,
   `sfaSt_repack_insert_expr`, `sfaSt_nameMkNum_box_spec`, and full `sfaSt_ngenNext_spec`
   (handling both normal increment and `UINT_MAX` prefix rotation with OOM rollback!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  hiding LkLiveObjAtH LkHeapNoDanglingH LkHeapMpzWf LiveFootprint
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLctxWpFreshCore leaked arch imports: {arch.toList}"

public section

theorem lkAllocCtorRegionSpec_mono_f {rt : BitVec 64} {tag no ss : BitVec 32}
    {m : Mem 64} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkAllocCtorRegionSpec (rt, tag, no, ss, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkAllocCtorRegionSpec (rt, tag, no, ss, ()) m Q2 X2 := by
  dsimp only [lkAllocCtorRegionSpec] at h ⊢
  by_cases hbad : lkMaxCtorTag < tag.toNat ∨ lkMaxCtorNumObjs < no.toNat ∨
      lkMaxCtorScalarsSize < ss.toNat
  · rw [ite_eq_left hbad] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hbad] at h ⊢
    rcases h with ⟨regs, live, rm, R, hm, hk⟩
    exact ⟨regs, live, rm, R, hm, fun p m' hp => himp _ _ (hk p m' hp)⟩

theorem lkCtorSetSpec_mono_f {o v : BitVec 64} {i : BitVec 32} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkCtorSetSpec (o, i, v, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCtorSetSpec (o, i, v, ()) m Q2 X2 := by
  rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

theorem lkCtorSetU8Spec_mono_f {o : BitVec 64} {off v : BitVec 32} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkCtorSetU8Spec (o, off, v, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCtorSetU8Spec (o, off, v, ()) m Q2 X2 := by
  rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

theorem lkCtorSetU64Spec_mono_f {o v : BitVec 64} {off : BitVec 32} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkCtorSetU64Spec (o, off, v, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCtorSetU64Spec (o, off, v, ()) m Q2 X2 := by
  rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

theorem lkNameHashSpec_mono_f {n : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkNameHashSpec (n, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkNameHashSpec (n, ()) m Q2 X2 := by
  dsimp only [lkNameHashSpec] at h ⊢
  by_cases hs : isTaggedScalar n = true
  · rw [ite_eq_left hs] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hs] at h ⊢
    rcases h with ⟨hh, R, hm, hq⟩; exact ⟨hh, R, hm, himp _ _ hq⟩

theorem dec_ext_scalar_f {rt o : BitVec 64} (hs : isTaggedScalar o = true)
    (m0 : Mem 64) (P : Post [i32]) (E : XPost) (hp : P (0#32, ()) m0) :
    lkDecExtCoreSpec (rt, o, ()) m0 P E := by
  left; right; dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_left (Or.inr hs)]; exact hp

theorem lkBox_isTaggedScalar_f (n : BitVec 64) : isTaggedScalar (lkBox n) = true := by
  unfold isTaggedScalar lkBox
  have h : (((n <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => simp
    | succ _ => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
  rw [h]; decide

theorem lkUnbox_lkBox_small_f {n : BitVec 64} (hle : n.toNat ≤ lkMaxSmallNat) :
    lkUnbox (lkBox n) = n := by
  unfold lkMaxSmallNat at hle
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold lkUnbox lkBox
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h1bit : (1#64 : BitVec 64).getLsbD (1 + i) = false := by
    rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : 1 + i ≠ 0))]
  rw [h1bit, Bool.or_false]
  by_cases h63 : i < 63
  · simp; omega
  · have h63eq : i = 63 := by omega
    rw [h63eq]; simp only [show ¬ (1 + 63 < 64) by decide]
    symm
    rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (by omega : n.toNat < 2 ^ 63)]; rfl

theorem lkBox_liveNat_f (H : LkHeapMap) {n : BitVec 64} (hle : n.toNat ≤ lkMaxSmallNat) :
    LiveNatIn H (lkBox n) n.toNat := by
  left; left; refine ⟨hle, ?_⟩; unfold lkBox; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lkBox_numHashPartAt_f {n : BitVec 64} (hle : n.toNat ≤ lkMaxSmallNat) (m : Mem 64) :
    lkNameNumHashPartAt (lkBox n) (lkNameNumHashPart n.toNat) m := by
  unfold lkNameNumHashPartAt lkNameNumHashPart
  rw [ite_eq_left (lkBox_isTaggedScalar_f n), lkUnbox_lkBox_small_f hle,
    ite_eq_left (by have := n.isLt; omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem liveNameIn_ne_zero_f {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1
  | num _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1

theorem liveNameIn_liveObjAt_f {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

theorem liveNameIn_hashAt_f {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (h : LiveNameIn H p nm) :
    lkNameHashAt p nm.hash m := by
  unfold lkNameHashAt
  cases nm with
  | anonymous => rw [h, ite_eq_left (by decide)]; rfl
  | str pre s =>
    rcases h with ⟨pp, sp, hc, _, _⟩
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    obtain ⟨_, F, _, _, _, hm⟩ := liveCtor_sep hinv hc
    have hbytes : ∀ v : BitVec 64,
        bytes (p + BitVec.ofNat 64 (8 + [pp, sp].length * 8)) (scalarToBytes i64 v) =
        cell64 (p + 24#64) v := fun _ => rfl
    rw [hbytes] at hm; exact ⟨_, by fperm hm⟩
  | num pre k =>
    rcases h with ⟨pp, np, hc, _, _⟩
    rw [ite_eq_right (by rw [hc.2.1]; decide)]
    obtain ⟨_, F, _, _, _, hm⟩ := liveCtor_sep hinv hc
    have hbytes : ∀ v : BitVec 64,
        bytes (p + BitVec.ofNat 64 (8 + [pp, np].length * 8)) (scalarToBytes i64 v) =
        cell64 (p + 24#64) v := fun _ => rfl
    rw [hbytes] at hm; exact ⟨_, by fperm hm⟩

theorem lkCtorRegion_split1_f {p : BitVec 64} {off cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hle : off + 1 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (region (p + BitVec.ofNat 64 off) (cap - off) ⋆ F) m) :
    ∃ wb : BitVec 8,
      (cell (t := i8) (p + BitVec.ofNat 64 off) wb ⋆
       region (p + BitVec.ofNat 64 (off + 1)) (cap - (off + 1)) ⋆ F) m := by
  have hsp : region (p + BitVec.ofNat 64 off) (cap - off) =
      (region (p + BitVec.ofNat 64 off) 1 ⋆
       region (p + BitVec.ofNat 64 (off + 1)) (cap - (off + 1))) := by
    rw [region_split_at (a := 1) (by omega) (by omega), addr_off_add]
    have hsub : cap - off - 1 = cap - (off + 1) := by omega
    rw [hsub]
  rw [hsp] at hm
  obtain ⟨wb, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (by fperm hm : (region (p + BitVec.ofNat 64 off) 1 ⋆
      (region (p + BitVec.ofNat 64 (off + 1)) (cap - (off + 1)) ⋆ F)) m))
  exact ⟨wb, by fperm hm1⟩

theorem cell_i8_eq_bytes_f (p : BitVec 64) (b : BitVec 8) :
    bytes p [b.toNat.toUInt8] = cell (t := i8) p b := by
  funext mx
  have hb := b.isLt
  have htb : Int.toBytes 1 b.toInt = [b.toNat.toUInt8] := by
    change [UInt8.ofNat (b.toInt % 256).toNat] = [UInt8.ofNat b.toNat]
    congr 2; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  change (bytes p [b.toNat.toUInt8] mx) = (Eq ((Int.toBytes 1 b.toInt).At p) mx)
  rw [htb]; rfl

theorem ctor_pay_atPtr_2_u64 (p c0 c1 v : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1] (scalarToBytes i64 v)).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) v ⋆
     region (p + 32#64) (cap - 32)) := by
  funext m
  have hlen8 : (scalarToBytes i64 v).length = 8 := scalarToBytes_length i64 v
  have hbytes : bytes (p + 24#64) (scalarToBytes i64 v) = cell64 (p + 24#64) v := rfl
  simp only [LkObjPayload.atPtr, array64, List.length_cons, List.length_nil, hlen8]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8) = p + 24#64 from rfl,
    show p + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8 + 8) = p + 32#64 from rfl, hbytes, sep_emp,
    show 8 + (0 + 1 + 1) * 8 + 8 = 32 from rfl, sep_assoc]

theorem ctor_pay_atPtr_1_u64 (p c0 v : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0] (scalarToBytes i64 v)).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) v ⋆ region (p + 24#64) (cap - 24)) := by
  funext m
  have hlen8 : (scalarToBytes i64 v).length = 8 := scalarToBytes_length i64 v
  have hbytes : bytes (p + 16#64) (scalarToBytes i64 v) = cell64 (p + 16#64) v := rfl
  simp only [LkObjPayload.atPtr, array64, List.length_singleton, hlen8]
  rw [show p + BitVec.ofNat 64 (8 + 1 * 8) = p + 16#64 from rfl,
    show p + BitVec.ofNat 64 (8 + 1 * 8 + 8) = p + 24#64 from rfl, hbytes, sep_emp]

theorem ctor_pay_atPtr_4_u8 (p c0 c1 c2 c3 : BitVec 64) (b : BitVec 8) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1, c2, c3] [b.toNat.toUInt8]).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) c2 ⋆
     cell64 (p + 32#64) c3 ⋆ cell (t := i8) (p + 40#64) b ⋆ region (p + 41#64) (cap - 41)) := by
  funext m
  simp only [LkObjPayload.atPtr, array64, List.length_cons, List.length_nil]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show p + BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1 + 1) * 8) = p + 40#64 from rfl,
    show p + BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1 + 1) * 8 + (0 + 1)) = p + 41#64 from rfl,
    cell_i8_eq_bytes_f, sep_emp]
  simp only [show 8 + (0 + 1 + 1 + 1 + 1) * 8 + (0 + 1) = 41 from rfl, sep_assoc]

theorem ctor_pay_atPtr_5_0 (p c0 c1 c2 c3 c4 : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0, c1, c2, c3, c4] []).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) c2 ⋆
     cell64 (p + 32#64) c3 ⋆ cell64 (p + 40#64) c4 ⋆ region (p + 48#64) (cap - 48)) := by
  funext m
  simp only [LkObjPayload.atPtr, array64, List.length_cons, List.length_nil, bytes_nil]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show p + 32#64 + 8 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
    show p + BitVec.ofNat 64 (8 + (0 + 1 + 1 + 1 + 1 + 1) * 8 + 0) = p + 48#64 from rfl]
  simp only [show 8 + (0 + 1 + 1 + 1 + 1 + 1) * 8 + 0 = 48 from rfl, sep_emp, sep_assoc]

theorem lkIncRcN_fields_f (h : LeanObjHdr) (n : Nat) :
    (lkIncRcN h n).tag = h.tag ∧ (lkIncRcN h n).other = h.other ∧ (lkIncRcN h n).csSz = h.csSz := by
  unfold lkIncRcN
  by_cases h1 : n = 0 ∨ h.rc = 0#32
  · rw [ite_eq_left h1]; exact ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : h.rc.toNat < 2 ^ 31
    · rw [ite_eq_left h2]
      by_cases h3 : h.rc.toNat + n < 2 ^ 31 <;> simp [h3]
    · rw [ite_eq_right h2]
      by_cases h3 : h.rc.toNat ≤ lkRcSticky.toNat
      · rw [ite_eq_left h3]; exact ⟨rfl, rfl, rfl⟩
      · rw [ite_eq_right h3]
        by_cases h4 : n < h.rc.toNat - lkRcSticky.toNat <;> simp [h4]

theorem lkDecRc1_fields_f (h : LeanObjHdr) :
    (lkDecRc1 h).tag = h.tag ∧ (lkDecRc1 h).other = h.other ∧ (lkDecRc1 h).csSz = h.csSz := by
  unfold lkDecRc1
  by_cases h1 : 1 < h.rc.toNat ∧ h.rc.toNat < 2 ^ 31
  · rw [ite_eq_left h1]; exact ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : lkRcStickyDrop.toNat < h.rc.toNat ∧ h.rc.toNat < 0xFFFFFFFF <;> simp [h2]

theorem lkIncRcN_stuck_f (h : LeanObjHdr) (n : Nat) (hsk : h.rc = lkRcStuckSt) :
    lkIncRcN h n = h := by
  unfold lkIncRcN
  split
  · rfl
  · rename_i h1
    rw [hsk]
    rw [ite_eq_right (by decide : ¬ lkRcStuckSt.toNat < 2 ^ 31),
      ite_eq_left (by decide : lkRcStuckSt.toNat ≤ lkRcSticky.toNat)]

theorem lkDecRc1_stuck_f (h : LeanObjHdr) (hsk : h.rc = lkRcStuckSt) :
    lkDecRc1 h = h := by
  unfold lkDecRc1; rw [hsk]
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]

theorem lkIncRcN_gt_step_f {h : LeanObjHdr} {n : Nat} (hgt : lkRcGt n h.rc) :
    lkRcGt (n + 1) (lkIncRcN h 1).rc := by
  rcases hgt with ⟨hlt, hub⟩ | hsk
  · have hne0 : h.rc ≠ 0#32 := fun heq => by rw [heq] at hlt; simp at hlt
    unfold lkIncRcN; rw [ite_eq_right (by simp [hne0]), ite_eq_left hub]
    by_cases hsm : h.rc.toNat + 1 < 2 ^ 31
    · rw [ite_eq_left hsm]; left; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [ite_eq_right hsm]; exact Or.inr rfl
  · rw [lkIncRcN_stuck_f h 1 hsk]; exact Or.inr hsk

theorem lkIncRcN_gt_one_of_st_f {h : LeanObjHdr}
    (hst : h.rc = lkRcStuckSt ∨ (1 ≤ h.rc.toNat ∧ h.rc.toNat < 2 ^ 31)) :
    lkRcGt 1 (lkIncRcN h 1).rc := by
  rcases hst with hsk | ⟨h1, hub⟩
  · rw [lkIncRcN_stuck_f h 1 hsk]; exact Or.inr hsk
  · exact lkIncRcN_gt_step_f (n := 0) (Or.inl ⟨by omega, hub⟩)

theorem lkIncRcN_not_lastRef_of_st_f {h : LeanObjHdr}
    (hst : h.rc = lkRcStuckSt ∨ (1 ≤ h.rc.toNat ∧ h.rc.toNat < 2 ^ 31)) :
    lkRcIsLastRef (lkIncRcN h 1).rc = false := by
  rcases lkIncRcN_gt_one_of_st_f hst with ⟨hgt, hub⟩ | hsk
  · unfold lkRcIsLastRef lkRcLastMt
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨fun heq => by have := congrArg BitVec.toNat heq; simp at this; omega,
      fun heq => by have := congrArg BitVec.toNat heq; simp at this; omega⟩
  · rw [hsk]; decide

theorem lkDecRc1_incRcN_gt_f {h : LeanObjHdr} {n : Nat} (hgt : lkRcGt n h.rc) :
    lkRcGt n (lkDecRc1 (lkIncRcN h 1)).rc :=
  lkRcGt_of_decRc1 (lkIncRcN_gt_step_f hgt)

theorem bv64_off0_fr (p : BitVec 64) :
    p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
theorem bv64_off1_fr (p : BitVec 64) :
    p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_off2_fr (p : BitVec 64) :
    p + 8#64 + ((2 : BitVec 32).setWidth 64 <<< 3) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_off3_fr (p : BitVec 64) :
    p + 8#64 + ((3 : BitVec 32).setWidth 64 <<< 3) = p + 32#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_off4_fr (p : BitVec 64) :
    p + 8#64 + ((4 : BitVec 32).setWidth 64 <<< 3) = p + 40#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_sc16_fr (p : BitVec 64) :
    p + 8#64 + (16 : BitVec 32).setWidth 64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_sc32_fr (p : BitVec 64) :
    p + 8#64 + (32 : BitVec 32).setWidth 64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl

/-! ## 1. Real Compiled C0 WPs over `lkDecExtCoreSpec` (`7` `LocalCtx` C0 Bodies) -/

@[expose] def lkNgenNextExtSpec : Spec [i64, i64] [i64] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (pfx idx : BitVec 64) (R : Mem 64 → Prop),
      (lkNameGenMem ng pfx idx ⋆ R) m ∧
      if idx = 0xFFFFFFFF#64 then
        lkIncSpec (pfx, ()) m
          (fun () m1 =>
            lkNameMkNumExtSpec (rt, pfx, lkBox 0xFFFFFFFF#64, ()) m1
              (fun (np, ()) m2 =>
                if np = 0#64 then Q (0#64, ()) m2
                else
                  lkIncSpec (np, ()) m2
                    (fun () m3 =>
                      lkNameMkNumExtSpec (rt, np, lkBox 0#64, ()) m3
                        (fun (r, ()) m4 =>
                          if r = 0#64 then
                            lkDecExtCoreSpec (rt, np, ()) m4
                              (fun _ m5 => Q (0#64, ()) m5) (fun _ _ _ _ => False)
                          else
                            lkDecExtCoreSpec (rt, pfx, ()) m4
                              (fun _ m5 =>
                                ∃ (oldP oldI : BitVec 64) (R5 : Mem 64 → Prop),
                                  (lkNameGenMem ng oldP oldI ⋆ R5) m5 ∧
                                  ∀ m6, (lkNameGenMem ng np 1#64 ⋆ R5) m6 → Q (r, ()) m6)
                              (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
      else
        lkIncSpec (pfx, ()) m
          (fun () m1 =>
            lkNameMkNumExtSpec (rt, pfx, lkBox idx, ()) m1
              (fun (r, ()) m2 =>
                if r = 0#64 then Q (0#64, ()) m2
                else
                  ∃ (oldP oldI : BitVec 64) (R2 : Mem 64 → Prop),
                    (lkNameGenMem ng oldP oldI ⋆ R2) m2 ∧
                    ∀ m3, (lkNameGenMem ng oldP (idx + 1#64) ⋆ R2) m3 → Q (r, ()) m3)
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)

@[expose] def lkLdeclMkCdeclExtSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, idx, fid, uname, ty, bi, ()) m Q _ =>
    lkAllocCtorRegionSpec (rt, 0#32, 4#32, 1#32, ()) m
      (fun (o, ()) m1 =>
        if o = 0#64 then
          lkDecExtCoreSpec (rt, idx, ()) m1
            (fun _ m2 => lkDecExtCoreSpec (rt, fid, ()) m2
              (fun _ m3 => lkDecExtCoreSpec (rt, uname, ()) m3
                (fun _ m4 => lkDecExtCoreSpec (rt, ty, ()) m4
                  (fun _ m5 => Q (0#64, ()) m5) (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)
        else
          lkCtorSetSpec (o, 0#32, idx, ()) m1
            (fun () m2 => lkCtorSetSpec (o, 1#32, fid, ()) m2
              (fun () m3 => lkCtorSetSpec (o, 2#32, uname, ()) m3
                (fun () m4 => lkCtorSetSpec (o, 3#32, ty, ()) m4
                  (fun () m5 => lkCtorSetU8Spec (o, 32#32, bi &&& 3#32, ()) m5
                    (fun () m6 => Q (o, ()) m6) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

@[expose] def lkLdeclMkLdeclExtSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, idx, fid, uname, ty, val, ()) m Q _ =>
    lkAllocCtorRegionSpec (rt, 1#32, 5#32, 0#32, ()) m
      (fun (o, ()) m1 =>
        if o = 0#64 then
          lkDecExtCoreSpec (rt, idx, ()) m1
            (fun _ m2 => lkDecExtCoreSpec (rt, fid, ()) m2
              (fun _ m3 => lkDecExtCoreSpec (rt, uname, ()) m3
                (fun _ m4 => lkDecExtCoreSpec (rt, ty, ()) m4
                  (fun _ m5 => lkDecExtCoreSpec (rt, val, ()) m5
                    (fun _ m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)
        else
          lkCtorSetSpec (o, 0#32, idx, ()) m1
            (fun () m2 => lkCtorSetSpec (o, 1#32, fid, ()) m2
              (fun () m3 => lkCtorSetSpec (o, 2#32, uname, ()) m3
                (fun () m4 => lkCtorSetSpec (o, 3#32, ty, ()) m4
                  (fun () m5 => lkCtorSetSpec (o, 4#32, val, ()) m5
                    (fun () m6 => Q (o, ()) m6) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

@[expose] def lkLctxMkCdeclExtSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, lctx, fid, uname, ty, bi, ()) m Q _ =>
    if lctx = 0#64 ∨ fid = 0#64 ∨ uname = 0#64 ∨ ty = 0#64 then
      Q (0#64, ()) m
    else
      ∃ (idxNum : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 (lctx + 8#64) idxNum ⋆ R0) m ∧
        if (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true then
          Q (0#64, ()) m
        else
          lkIncSpec (fid, ()) m
            (fun () m1 => lkIncSpec (uname, ()) m1
              (fun () m2 => lkIncSpec (ty, ()) m2
                (fun () m3 =>
                  lkLdeclMkCdeclExtSpec (rt, lkBox idxNum, fid, uname, ty, bi, ()) m3
                    (fun (decl, ()) m4 =>
                      if decl = 0#64 then Q (0#64, ()) m4
                      else
                        lkAllocCtorRegionSpec (rt, 0#32, 2#32, 8#32, ()) m4
                          (fun (node, ()) m5 =>
                            if node = 0#64 then
                              lkDecExtCoreSpec (rt, decl, ()) m5
                                (fun _ m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False)
                            else
                              lkNameHashSpec (fid, ()) m5
                                (fun (h, ()) m6 =>
                                  lkIncSpec (decl, ()) m6
                                    (fun () m7 =>
                                      lkCtorSetSpec (node, 0#32, decl, ()) m7
                                        (fun () m8 =>
                                          ∃ (head8 : BitVec 64) (R8 : Mem 64 → Prop),
                                            (cell64 lctx head8 ⋆ R8) m8 ∧
                                            lkCtorSetSpec (node, 1#32, head8, ()) m8
                                              (fun () m9 =>
                                                lkCtorSetU64Spec (node, 16#32, h, ()) m9
                                                  (fun () m10 =>
                                                    ∃ (h10 i10 p10 : BitVec 64)
                                                      (R10 : Mem 64 → Prop),
                                                      (lkLocalCtxMem lctx h10 i10 p10 ⋆ R10) m10 ∧
                                                      ∀ m11,
                                                        (lkLocalCtxMem lctx node
                                                          (idxNum + 1#64) p10 ⋆ R10) m11 →
                                                        Q (decl, ()) m11)
                                                  (fun _ _ _ _ => False))
                                              (fun _ _ _ _ => False))
                                        (fun _ _ _ _ => False))
                                    (fun _ _ _ _ => False))
                                (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)

@[expose] def lkLctxMkLdeclExtSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, lctx, fid, uname, ty, val, ()) m Q _ =>
    if lctx = 0#64 ∨ fid = 0#64 ∨ uname = 0#64 ∨ ty = 0#64 ∨ val = 0#64 then
      Q (0#64, ()) m
    else
      ∃ (idxNum : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 (lctx + 8#64) idxNum ⋆ R0) m ∧
        if (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true then
          Q (0#64, ()) m
        else
          lkIncSpec (fid, ()) m
            (fun () m1 => lkIncSpec (uname, ()) m1
              (fun () m2 => lkIncSpec (ty, ()) m2
                (fun () m3 => lkIncSpec (val, ()) m3
                  (fun () m4 =>
                    lkLdeclMkLdeclExtSpec (rt, lkBox idxNum, fid, uname, ty, val, ()) m4
                      (fun (decl, ()) m5 =>
                        if decl = 0#64 then Q (0#64, ()) m5
                        else
                          lkAllocCtorRegionSpec (rt, 0#32, 2#32, 8#32, ()) m5
                            (fun (node, ()) m6 =>
                              if node = 0#64 then
                                lkDecExtCoreSpec (rt, decl, ()) m6
                                  (fun _ m7 => Q (0#64, ()) m7) (fun _ _ _ _ => False)
                              else
                                lkNameHashSpec (fid, ()) m6
                                  (fun (h, ()) m7 =>
                                    lkIncSpec (decl, ()) m7
                                      (fun () m8 =>
                                        lkCtorSetSpec (node, 0#32, decl, ()) m8
                                          (fun () m9 =>
                                            ∃ (head9 : BitVec 64) (R9 : Mem 64 → Prop),
                                              (cell64 lctx head9 ⋆ R9) m9 ∧
                                              lkCtorSetSpec (node, 1#32, head9, ()) m9
                                                (fun () m10 =>
                                                  lkCtorSetU64Spec (node, 16#32, h, ()) m10
                                                    (fun () m11 =>
                                                      ∃ (h11 i11 p11 : BitVec 64)
                                                        (R11 : Mem 64 → Prop),
                                                        (lkLocalCtxMem lctx h11 i11 p11 ⋆
                                                          R11) m11 ∧
                                                        ∀ m12,
                                                          (lkLocalCtxMem lctx node
                                                            (idxNum + 1#64) p11 ⋆ R11) m12 →
                                                          Q (decl, ()) m12)
                                                    (fun _ _ _ _ => False))
                                                (fun _ _ _ _ => False))
                                          (fun _ _ _ _ => False))
                                      (fun _ _ _ _ => False))
                                  (fun _ _ _ _ => False))
                            (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)

@[expose] def lkLctxMkCdeclFreshExtSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, lctx, ng, uname, ty, bi, ()) m Q _ =>
    if lctx = 0#64 ∨ ng = 0#64 then
      Q (0#64, ()) m
    else
      lkNgenNextExtSpec (rt, ng, ()) m
        (fun (fid, ()) m1 =>
          if fid = 0#64 then Q (0#64, ()) m1
          else
            lkIncSpec (fid, ()) m1
              (fun () m2 =>
                lkExprMkFVarExtSpec (rt, fid, ()) m2
                  (fun (fv, ()) m3 =>
                    if fv = 0#64 then
                      lkDecExtCoreSpec (rt, fid, ()) m3
                        (fun _ m4 => Q (0#64, ()) m4) (fun _ _ _ _ => False)
                    else
                      lkLctxMkCdeclExtSpec (rt, lctx, fid, uname, ty, bi, ()) m3
                        (fun (decl, ()) m4 =>
                          if decl = 0#64 then
                            lkDecExtCoreSpec (rt, fv, ()) m4
                              (fun _ m5 =>
                                lkDecExtCoreSpec (rt, fid, ()) m5
                                  (fun _ m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False)
                          else
                            lkDecExtCoreSpec (rt, decl, ()) m4
                              (fun _ m5 =>
                                lkDecExtCoreSpec (rt, fid, ()) m5
                                  (fun _ m6 => Q (fv, ()) m6) (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)

@[expose] def lkLctxMkLdeclFreshExtSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, lctx, ng, uname, ty, val, ()) m Q _ =>
    if lctx = 0#64 ∨ ng = 0#64 then
      Q (0#64, ()) m
    else
      lkNgenNextExtSpec (rt, ng, ()) m
        (fun (fid, ()) m1 =>
          if fid = 0#64 then Q (0#64, ()) m1
          else
            lkIncSpec (fid, ()) m1
              (fun () m2 =>
                lkExprMkFVarExtSpec (rt, fid, ()) m2
                  (fun (fv, ()) m3 =>
                    if fv = 0#64 then
                      lkDecExtCoreSpec (rt, fid, ()) m3
                        (fun _ m4 => Q (0#64, ()) m4) (fun _ _ _ _ => False)
                    else
                      lkLctxMkLdeclExtSpec (rt, lctx, fid, uname, ty, val, ()) m3
                        (fun (decl, ()) m4 =>
                          if decl = 0#64 then
                            lkDecExtCoreSpec (rt, fv, ()) m4
                              (fun _ m5 =>
                                lkDecExtCoreSpec (rt, fid, ()) m5
                                  (fun _ m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False)
                          else
                            lkDecExtCoreSpec (rt, decl, ()) m4
                              (fun _ m5 =>
                                lkDecExtCoreSpec (rt, fid, ()) m5
                                  (fun _ m6 => Q (fv, ()) m6) (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)

theorem lkNgenNextExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkNgenNextExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkNgenNextExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, ng, ⟨⟩⟩; rcases h with ⟨pfx, idx, R, hm, hbr⟩
  refine ⟨pfx, idx, R, hm, ?_⟩
  by_cases hmax : idx = 0xFFFFFFFF#64
  · rw [ite_eq_left hmax] at hbr ⊢
    refine lkIncSpec_mono hbr fun () m1 h1 =>
      lkNameMkNumExtSpec_mono h1 fun (np, ()) m2 h2 => ?_; dsimp only at h2 ⊢
    by_cases hnp0 : np = 0#64
    · rw [ite_eq_left hnp0] at h2 ⊢; exact himp _ _ h2
    · rw [ite_eq_right hnp0] at h2 ⊢
      refine lkIncSpec_mono h2 fun () m3 h3 =>
        lkNameMkNumExtSpec_mono h3 fun (r, ()) m4 h4 => ?_; dsimp only at h4 ⊢
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0] at h4 ⊢; exact lkDecExtCoreSpec_mono h4 fun _ m5 h5 => himp _ _ h5
      · rw [ite_eq_right hr0] at h4 ⊢
        refine lkDecExtCoreSpec_mono h4 fun _ m5 ⟨op, oi, R5, hm5, hk⟩ =>
          ⟨op, oi, R5, hm5, fun m6 hm6 => himp _ _ (hk m6 hm6)⟩
  · rw [ite_eq_right hmax] at hbr ⊢
    refine lkIncSpec_mono hbr fun () m1 h1 =>
      lkNameMkNumExtSpec_mono h1 fun (r, ()) m2 h2 => ?_; dsimp only at h2 ⊢
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at h2 ⊢; exact himp _ _ h2
    · rw [ite_eq_right hr0] at h2 ⊢
      rcases h2 with ⟨op, oi, R2, hm2, hk⟩
      exact ⟨op, oi, R2, hm2, fun m3 hm3 => himp _ _ (hk m3 hm3)⟩

theorem lkLdeclMkCdeclExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLdeclMkCdeclExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLdeclMkCdeclExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, idx, fid, uname, ty, bi, ⟨⟩⟩
  dsimp only [lkLdeclMkCdeclExtSpec] at h ⊢
  refine lkAllocCtorRegionSpec_mono_f h fun (o, ()) m1 h1 => ?_
  by_cases ho0 : o = 0#64
  · rw [ite_eq_left ho0] at h1 ⊢
    exact lkDecExtCoreSpec_mono h1 fun _ m2 h2 => lkDecExtCoreSpec_mono h2 fun _ m3 h3 =>
      lkDecExtCoreSpec_mono h3 fun _ m4 h4 => lkDecExtCoreSpec_mono h4 fun _ m5 h5 => himp _ _ h5
  · rw [ite_eq_right ho0] at h1 ⊢
    exact lkCtorSetSpec_mono_f h1 fun () m2 h2 => lkCtorSetSpec_mono_f h2 fun () m3 h3 =>
      lkCtorSetSpec_mono_f h3 fun () m4 h4 => lkCtorSetSpec_mono_f h4 fun () m5 h5 =>
        lkCtorSetU8Spec_mono_f h5 fun () m6 h6 => himp _ _ h6

theorem lkLdeclMkLdeclExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLdeclMkLdeclExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLdeclMkLdeclExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, idx, fid, uname, ty, val, ⟨⟩⟩
  dsimp only [lkLdeclMkLdeclExtSpec] at h ⊢
  refine lkAllocCtorRegionSpec_mono_f h fun (o, ()) m1 h1 => ?_
  by_cases ho0 : o = 0#64
  · rw [ite_eq_left ho0] at h1 ⊢
    exact lkDecExtCoreSpec_mono h1 fun _ m2 h2 => lkDecExtCoreSpec_mono h2 fun _ m3 h3 =>
      lkDecExtCoreSpec_mono h3 fun _ m4 h4 => lkDecExtCoreSpec_mono h4 fun _ m5 h5 =>
        lkDecExtCoreSpec_mono h5 fun _ m6 h6 => himp _ _ h6
  · rw [ite_eq_right ho0] at h1 ⊢
    exact lkCtorSetSpec_mono_f h1 fun () m2 h2 => lkCtorSetSpec_mono_f h2 fun () m3 h3 =>
      lkCtorSetSpec_mono_f h3 fun () m4 h4 => lkCtorSetSpec_mono_f h4 fun () m5 h5 =>
        lkCtorSetSpec_mono_f h5 fun () m6 h6 => himp _ _ h6

theorem lkLctxMkCdeclExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLctxMkCdeclExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLctxMkCdeclExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, lctx, fid, uname, ty, bi, ⟨⟩⟩
  dsimp only [lkLctxMkCdeclExtSpec] at h ⊢
  by_cases hb : lctx = 0#64 ∨ fid = 0#64 ∨ uname = 0#64 ∨ ty = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hb] at h ⊢
    rcases h with ⟨idxNum, R0, hm0, hbr⟩; refine ⟨idxNum, R0, hm0, ?_⟩
    by_cases hov : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true
    · rw [ite_eq_left hov] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right hov] at hbr ⊢
      refine lkIncSpec_mono hbr fun () m1 h1 => lkIncSpec_mono h1 fun () m2 h2 =>
        lkIncSpec_mono h2 fun () m3 h3 => lkLdeclMkCdeclExtSpec_mono h3 fun (decl, ()) m4 h4 => ?_
      by_cases hd0 : decl = 0#64
      · rw [ite_eq_left hd0] at h4 ⊢; exact himp _ _ h4
      · rw [ite_eq_right hd0] at h4 ⊢
        refine lkAllocCtorRegionSpec_mono_f h4 fun (node, ()) m5 h5 => ?_
        by_cases hn0 : node = 0#64
        · rw [ite_eq_left hn0] at h5 ⊢; exact lkDecExtCoreSpec_mono h5 fun _ m6 h6 => himp _ _ h6
        · rw [ite_eq_right hn0] at h5 ⊢
          exact lkNameHashSpec_mono_f h5 fun (hh, ()) m6 h6 =>
            lkIncSpec_mono h6 fun () m7 h7 =>
              lkCtorSetSpec_mono_f h7 fun () m8 ⟨h8, R8, hm8, hs8⟩ =>
              ⟨h8, R8, hm8, lkCtorSetSpec_mono_f hs8 fun () m9 h9 =>
                lkCtorSetU64Spec_mono_f h9 fun () m10 ⟨h10, i10, p10, R10, hm10, hk⟩ =>
                  ⟨h10, i10, p10, R10, hm10, fun m11 hm11 => himp _ _ (hk m11 hm11)⟩⟩

theorem lkLctxMkLdeclExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLctxMkLdeclExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLctxMkLdeclExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, lctx, fid, uname, ty, val, ⟨⟩⟩
  dsimp only [lkLctxMkLdeclExtSpec] at h ⊢
  by_cases hb : lctx = 0#64 ∨ fid = 0#64 ∨ uname = 0#64 ∨ ty = 0#64 ∨ val = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hb] at h ⊢
    rcases h with ⟨idxNum, R0, hm0, hbr⟩; refine ⟨idxNum, R0, hm0, ?_⟩
    by_cases hov : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true
    · rw [ite_eq_left hov] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right hov] at hbr ⊢
      refine lkIncSpec_mono hbr fun () m1 h1 => lkIncSpec_mono h1 fun () m2 h2 =>
        lkIncSpec_mono h2 fun () m3 h3 => lkIncSpec_mono h3 fun () m4 h4 =>
          lkLdeclMkLdeclExtSpec_mono h4 fun (decl, ()) m5 h5 => ?_
      by_cases hd0 : decl = 0#64
      · rw [ite_eq_left hd0] at h5 ⊢; exact himp _ _ h5
      · rw [ite_eq_right hd0] at h5 ⊢
        refine lkAllocCtorRegionSpec_mono_f h5 fun (node, ()) m6 h6 => ?_
        by_cases hn0 : node = 0#64
        · rw [ite_eq_left hn0] at h6 ⊢; exact lkDecExtCoreSpec_mono h6 fun _ m7 h7 => himp _ _ h7
        · rw [ite_eq_right hn0] at h6 ⊢
          exact lkNameHashSpec_mono_f h6 fun (hh, ()) m7 h7 =>
            lkIncSpec_mono h7 fun () m8 h8 =>
              lkCtorSetSpec_mono_f h8 fun () m9 ⟨h9, R9, hm9, hs9⟩ =>
              ⟨h9, R9, hm9, lkCtorSetSpec_mono_f hs9 fun () m10 h10 =>
                lkCtorSetU64Spec_mono_f h10 fun () m11 ⟨h11, i11, p11, R11, hm11, hk⟩ =>
                  ⟨h11, i11, p11, R11, hm11, fun m12 hm12 => himp _ _ (hk m12 hm12)⟩⟩

theorem lk_ngen_next_ext_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMkNum : Γ.Has "lk_name_mk_num" lkNameMkNumExtSpec) :
    ∀ xs m Q X, lkNgenNextExtSpec xs m Q X → Func.wp Γ lk_ngen_next.body xs m Q X := by
  dsimp [lk_ngen_next]; rintro ⟨rt, ng, ⟨⟩⟩ m Q X ⟨pfx, idx, R, hm, hbr⟩
  unfold lkNameGenMem at hm; unfold Func.wp lk_ngen_next_body
  by_cases hmax : idx = 0xFFFFFFFF#64
  · rw [ite_eq_left hmax] at hbr; subst hmax
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine lkIncSpec_mono hbr fun () m1 h1 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMkNum; dsimp only [vals, Arg.val]
          refine lkNameMkNumExtSpec_mono h1 fun (np, ()) m2 h2 => ?_; dsimp only at h2
          by_cases hnp0 : np = 0#64
          · rw [ite_eq_left hnp0] at h2; subst hnp0; sym => fsteps
          · rw [ite_eq_right hnp0] at h2
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine lkIncSpec_mono h2 fun () m3 h3 => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hMkNum; dsimp only [vals, Arg.val]
                  refine lkNameMkNumExtSpec_mono h3 fun (r, ()) m4 h4 => ?_; dsimp only at h4
                  by_cases hr0 : r = 0#64
                  · rw [ite_eq_left hr0] at h4; subst hr0
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      exact lkDecExtCoreSpec_mono h4 fun _ m5 hQ5 => by sym => fsteps
                  · rw [ite_eq_right hr0] at h4
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkDecExtCoreSpec_mono h4 fun _ m5 ⟨oldP, oldI, R5, hm5, hQ5⟩ => ?_
                      unfold lkNameGenMem at hm5; clear hBox hInc hDec hMkNum hm R
                      sym => fsteps; tactic =>
                        rename_i hm6; unfold lkNameGenMem; framecalc using hm6
  · rw [ite_eq_right hmax] at hbr
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine lkIncSpec_mono hbr fun () m1 h1 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMkNum; dsimp only [vals, Arg.val]
          refine lkNameMkNumExtSpec_mono h1 fun (r, ()) m2 h2 => ?_; dsimp only at h2
          by_cases hr0 : r = 0#64
          · rw [ite_eq_left hr0] at h2; subst hr0; sym => fsteps
          · rw [ite_eq_right hr0] at h2
            rcases h2 with ⟨oldP, oldI, R2, hm2, hQ2⟩
            unfold lkNameGenMem at hm2; clear hBox hInc hDec hMkNum hm R
            sym => fsteps; tactic => rename_i hm3; unfold lkNameGenMem; framecalc using hm3

theorem lk_ldecl_mk_cdecl_ext_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkLdeclMkCdeclExtSpec xs m Q X → Func.wp Γ lk_ldecl_mk_cdecl.body xs m Q X := by
  dsimp [lk_ldecl_mk_cdecl]; rintro ⟨rt, idx, fid, uname, ty, bi, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ldecl_mk_cdecl_body; dsimp only [lkLdeclMkCdeclExtSpec] at hspec
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine lkAllocCtorRegionSpec_mono_f hspec fun (o, ()) m1 h1 => ?_
  by_cases ho0 : o = 0#64
  · rw [ite_eq_left ho0] at h1; subst ho0
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono h1 fun _ m2 h2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono h2 fun _ m3 h3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecExtCoreSpec_mono h3 fun _ m4 h4 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            exact lkDecExtCoreSpec_mono h4 fun _ m5 hQ5 => by sym => fsteps
  · rw [ite_eq_right ho0] at h1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
      refine lkCtorSetSpec_mono_f h1 fun () m2 h2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
        refine lkCtorSetSpec_mono_f h2 fun () m3 h3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
          refine lkCtorSetSpec_mono_f h3 fun () m4 h4 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
            refine lkCtorSetSpec_mono_f h4 fun () m5 h5 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val]
              exact lkCtorSetU8Spec_mono_f h5 fun () m6 hQ6 => by sym => fsteps

theorem lk_ldecl_mk_ldecl_ext_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkLdeclMkLdeclExtSpec xs m Q X → Func.wp Γ lk_ldecl_mk_ldecl.body xs m Q X := by
  dsimp [lk_ldecl_mk_ldecl]; rintro ⟨rt, idx, fid, uname, ty, val, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ldecl_mk_ldecl_body; dsimp only [lkLdeclMkLdeclExtSpec] at hspec
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine lkAllocCtorRegionSpec_mono_f hspec fun (o, ()) m1 h1 => ?_
  by_cases ho0 : o = 0#64
  · rw [ite_eq_left ho0] at h1; subst ho0
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono h1 fun _ m2 h2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono h2 fun _ m3 h3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecExtCoreSpec_mono h3 fun _ m4 h4 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecExtCoreSpec_mono h4 fun _ m5 h5 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              exact lkDecExtCoreSpec_mono h5 fun _ m6 hQ6 => by sym => fsteps
  · rw [ite_eq_right ho0] at h1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
      refine lkCtorSetSpec_mono_f h1 fun () m2 h2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
        refine lkCtorSetSpec_mono_f h2 fun () m3 h3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
          refine lkCtorSetSpec_mono_f h3 fun () m4 h4 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
            refine lkCtorSetSpec_mono_f h4 fun () m5 h5 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
              exact lkCtorSetSpec_mono_f h5 fun () m6 hQ6 => by sym => fsteps

theorem lk_lctx_mk_cdecl_ext_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hNameHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMkCdecl : Γ.Has "lk_ldecl_mk_cdecl" lkLdeclMkCdeclExtSpec) :
    ∀ xs m Q X, lkLctxMkCdeclExtSpec xs m Q X → Func.wp Γ lk_lctx_mk_cdecl.body xs m Q X := by
  dsimp [lk_lctx_mk_cdecl]; rintro ⟨rt, lctx, fid, uname, ty, bi, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_mk_cdecl_body; dsimp only [lkLctxMkCdeclExtSpec] at hspec
  by_cases hb : lctx = 0#64 ∨ fid = 0#64 ∨ uname = 0#64 ∨ ty = 0#64
  · rw [ite_eq_left hb] at hspec
    rcases hb with rfl | rfl | rfl | rfl
    · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · by_cases h2 : fid = 0#64
        · subst h2; sym => fsteps
        · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · by_cases h2 : fid = 0#64
        · subst h2; sym => fsteps
        · by_cases h3 : uname = 0#64
          · subst h3; sym => fsteps
          · sym => fsteps
  · rw [ite_eq_right hb] at hspec
    have hl0 : lctx ≠ 0#64 := fun h => hb (Or.inl h)
    have hf0 : fid ≠ 0#64 := fun h => hb (Or.inr (Or.inl h))
    have hu0 : uname ≠ 0#64 := fun h => hb (Or.inr (Or.inr (Or.inl h)))
    have ht0 : ty ≠ 0#64 := fun h => hb (Or.inr (Or.inr (Or.inr h)))
    rcases hspec with ⟨idxNum, R0, hm0, hbr⟩; clear hb
    by_cases hov : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true
    · rw [ite_eq_left hov] at hbr; sym => fsteps
    · rw [ite_eq_right hov] at hbr
      have hultF : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = false :=
        Bool.eq_false_iff.mpr hov
      clear hov
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono hbr fun () m1 h1 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
          refine lkIncSpec_mono h1 fun () m2 h2 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            refine lkIncSpec_mono h2 fun () m3 h3 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hMkCdecl; dsimp only [vals, Arg.val]
                refine lkLdeclMkCdeclExtSpec_mono h3 fun (decl, ()) m4 h4 => ?_
                by_cases hd0 : decl = 0#64
                · rw [ite_eq_left hd0] at h4; subst hd0; sym => fsteps
                · rw [ite_eq_right hd0] at h4
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
                    refine lkAllocCtorRegionSpec_mono_f h4 fun (node, ()) m5 h5 => ?_
                    by_cases hn0 : node = 0#64
                    · rw [ite_eq_left hn0] at h5; subst hn0
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        exact lkDecExtCoreSpec_mono h5 fun _ m6 hQ6 => by sym => fsteps
                    · rw [ite_eq_right hn0] at h5
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hNameHash; dsimp only [vals, Arg.val]
                        refine lkNameHashSpec_mono_f h5 fun (hh, ()) m6 h6 => ?_
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                          refine lkIncSpec_mono h6 fun () m7 h7 => ?_
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
                            refine lkCtorSetSpec_mono_f h7 fun () m8 ⟨h8, R8, hm8, hs8⟩ => ?_
                            clear hm0 R0 hl0 hf0 hu0 ht0 hultF hd0 hn0
                            sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
                              refine lkCtorSetSpec_mono_f hs8 fun () m9 h9 => ?_
                              sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val]
                                refine lkCtorSetU64Spec_mono_f h9
                                  fun () m10 ⟨h10, i10, p10, R10, hm10, hQ10⟩ => ?_
                                unfold lkLocalCtxMem at hm10
                                clear hm8 R8 hBox hInc hDec hAlloc hSet hSetU64 hNameHash hMkCdecl
                                sym => fsteps; tactic =>
                                  rename_i hm11; unfold lkLocalCtxMem; framecalc using hm11

theorem lk_lctx_mk_ldecl_ext_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hNameHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMkLdecl : Γ.Has "lk_ldecl_mk_ldecl" lkLdeclMkLdeclExtSpec) :
    ∀ xs m Q X, lkLctxMkLdeclExtSpec xs m Q X → Func.wp Γ lk_lctx_mk_ldecl.body xs m Q X := by
  dsimp [lk_lctx_mk_ldecl]; rintro ⟨rt, lctx, fid, uname, ty, val, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_mk_ldecl_body; dsimp only [lkLctxMkLdeclExtSpec] at hspec
  by_cases hb : lctx = 0#64 ∨ fid = 0#64 ∨ uname = 0#64 ∨ ty = 0#64 ∨ val = 0#64
  · rw [ite_eq_left hb] at hspec
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · by_cases h2 : fid = 0#64
        · subst h2; sym => fsteps
        · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · by_cases h2 : fid = 0#64
        · subst h2; sym => fsteps
        · by_cases h3 : uname = 0#64
          · subst h3; sym => fsteps
          · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · by_cases h2 : fid = 0#64
        · subst h2; sym => fsteps
        · by_cases h3 : uname = 0#64
          · subst h3; sym => fsteps
          · by_cases h4 : ty = 0#64
            · subst h4; sym => fsteps
            · sym => fsteps
  · rw [ite_eq_right hb] at hspec
    have hl0 : lctx ≠ 0#64 := fun h => hb (Or.inl h)
    have hf0 : fid ≠ 0#64 := fun h => hb (Or.inr (Or.inl h))
    have hu0 : uname ≠ 0#64 := fun h => hb (Or.inr (Or.inr (Or.inl h)))
    have ht0 : ty ≠ 0#64 := fun h => hb (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hv0 : val ≠ 0#64 := fun h => hb (Or.inr (Or.inr (Or.inr (Or.inr h))))
    rcases hspec with ⟨idxNum, R0, hm0, hbr⟩; clear hb
    by_cases hov : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true
    · rw [ite_eq_left hov] at hbr; sym => fsteps
    · rw [ite_eq_right hov] at hbr
      have hultF : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = false :=
        Bool.eq_false_iff.mpr hov
      clear hov
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono hbr fun () m1 h1 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
          refine lkIncSpec_mono h1 fun () m2 h2 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            refine lkIncSpec_mono h2 fun () m3 h3 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine lkIncSpec_mono h3 fun () m4 h4 => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hMkLdecl; dsimp only [vals, Arg.val]
                  refine lkLdeclMkLdeclExtSpec_mono h4 fun (decl, ()) m5 h5 => ?_
                  by_cases hd0 : decl = 0#64
                  · rw [ite_eq_left hd0] at h5; subst hd0; sym => fsteps
                  · rw [ite_eq_right hd0] at h5
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
                      refine lkAllocCtorRegionSpec_mono_f h5 fun (node, ()) m6 h6 => ?_
                      by_cases hn0 : node = 0#64
                      · rw [ite_eq_left hn0] at h6; subst hn0
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          exact lkDecExtCoreSpec_mono h6 fun _ m7 hQ7 => by sym => fsteps
                      · rw [ite_eq_right hn0] at h6
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hNameHash; dsimp only [vals, Arg.val]
                          refine lkNameHashSpec_mono_f h6 fun (hh, ()) m7 h7 => ?_
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                            refine lkIncSpec_mono h7 fun () m8 h8 => ?_
                            sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
                              refine lkCtorSetSpec_mono_f h8 fun () m9 ⟨h9, R9, hm9, hs9⟩ => ?_
                              clear hm0 R0 hl0 hf0 hu0 ht0 hv0 hultF hd0 hn0
                              sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
                                refine lkCtorSetSpec_mono_f hs9 fun () m10 h10 => ?_
                                sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val]
                                  refine lkCtorSetU64Spec_mono_f h10
                                    fun () m11 ⟨h11, i11, p11, R11, hm11, hQ11⟩ => ?_
                                  unfold lkLocalCtxMem at hm11
                                  clear hm9 R9 hBox hInc hDec hAlloc hSet hSetU64 hNameHash hMkLdecl
                                  sym => fsteps; tactic =>
                                    rename_i hm12; unfold lkLocalCtxMem; framecalc using hm12

theorem lk_lctx_mk_cdecl_fresh_ext_wp (Γ : Env)
    (hNext : Γ.Has "lk_ngen_next" lkNgenNextExtSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hFVar : Γ.Has "lk_expr_mk_fvar" lkExprMkFVarExtSpec)
    (hMkC : Γ.Has "lk_lctx_mk_cdecl" lkLctxMkCdeclExtSpec) :
    ∀ xs m Q X, lkLctxMkCdeclFreshExtSpec xs m Q X →
      Func.wp Γ lk_lctx_mk_cdecl_fresh.body xs m Q X := by
  dsimp [lk_lctx_mk_cdecl_fresh]; rintro ⟨rt, lctx, ng, uname, ty, bi, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_mk_cdecl_fresh_body; dsimp only [lkLctxMkCdeclFreshExtSpec] at hspec
  by_cases hb : lctx = 0#64 ∨ ng = 0#64
  · rw [ite_eq_left hb] at hspec
    rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right hb] at hspec
    have hl0 : lctx ≠ 0#64 := fun h => hb (Or.inl h)
    have hn0 : ng ≠ 0#64 := fun h => hb (Or.inr h)
    clear hb
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hNext; dsimp only [vals, Arg.val]
      refine lkNgenNextExtSpec_mono hspec fun (fid, ()) m1 h1 => ?_
      by_cases hf0 : fid = 0#64
      · rw [ite_eq_left hf0] at h1; subst hf0; sym => fsteps
      · rw [ite_eq_right hf0] at h1
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
          refine lkIncSpec_mono h1 fun () m2 h2 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hFVar; dsimp only [vals, Arg.val]
            refine lkExprMkFVarExtSpec_mono h2 fun (fv, ()) m3 h3 => ?_
            by_cases hfv0 : fv = 0#64
            · rw [ite_eq_left hfv0] at h3; subst hfv0
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                exact lkDecExtCoreSpec_mono h3 fun _ m4 hQ4 => by sym => fsteps
            · rw [ite_eq_right hfv0] at h3
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hMkC; dsimp only [vals, Arg.val]
                refine lkLctxMkCdeclExtSpec_mono h3 fun (decl, ()) m4 h4 => ?_
                by_cases hd0 : decl = 0#64
                · rw [ite_eq_left hd0] at h4; subst hd0
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                    refine lkDecExtCoreSpec_mono h4 fun _ m5 h5 => ?_
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      exact lkDecExtCoreSpec_mono h5 fun _ m6 hQ6 => by sym => fsteps
                · rw [ite_eq_right hd0] at h4
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                    refine lkDecExtCoreSpec_mono h4 fun _ m5 h5 => ?_
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine dec_ext_scalar_f (by decide : isTaggedScalar 1#64 = true) m5 _ _ ?_
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        exact lkDecExtCoreSpec_mono h5 fun _ m6 hQ6 => by sym => fsteps

theorem lk_lctx_mk_ldecl_fresh_ext_wp (Γ : Env)
    (hNext : Γ.Has "lk_ngen_next" lkNgenNextExtSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hFVar : Γ.Has "lk_expr_mk_fvar" lkExprMkFVarExtSpec)
    (hMkL : Γ.Has "lk_lctx_mk_ldecl" lkLctxMkLdeclExtSpec) :
    ∀ xs m Q X, lkLctxMkLdeclFreshExtSpec xs m Q X →
      Func.wp Γ lk_lctx_mk_ldecl_fresh.body xs m Q X := by
  dsimp [lk_lctx_mk_ldecl_fresh]; rintro ⟨rt, lctx, ng, uname, ty, val, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_mk_ldecl_fresh_body; dsimp only [lkLctxMkLdeclFreshExtSpec] at hspec
  by_cases hb : lctx = 0#64 ∨ ng = 0#64
  · rw [ite_eq_left hb] at hspec
    rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right hb] at hspec
    have hl0 : lctx ≠ 0#64 := fun h => hb (Or.inl h)
    have hn0 : ng ≠ 0#64 := fun h => hb (Or.inr h)
    clear hb
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hNext; dsimp only [vals, Arg.val]
      refine lkNgenNextExtSpec_mono hspec fun (fid, ()) m1 h1 => ?_
      by_cases hf0 : fid = 0#64
      · rw [ite_eq_left hf0] at h1; subst hf0; sym => fsteps
      · rw [ite_eq_right hf0] at h1
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
          refine lkIncSpec_mono h1 fun () m2 h2 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hFVar; dsimp only [vals, Arg.val]
            refine lkExprMkFVarExtSpec_mono h2 fun (fv, ()) m3 h3 => ?_
            by_cases hfv0 : fv = 0#64
            · rw [ite_eq_left hfv0] at h3; subst hfv0
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                exact lkDecExtCoreSpec_mono h3 fun _ m4 hQ4 => by sym => fsteps
            · rw [ite_eq_right hfv0] at h3
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hMkL; dsimp only [vals, Arg.val]
                refine lkLctxMkLdeclExtSpec_mono h3 fun (decl, ()) m4 h4 => ?_
                by_cases hd0 : decl = 0#64
                · rw [ite_eq_left hd0] at h4; subst hd0
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                    refine lkDecExtCoreSpec_mono h4 fun _ m5 h5 => ?_
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      exact lkDecExtCoreSpec_mono h5 fun _ m6 hQ6 => by sym => fsteps
                · rw [ite_eq_right hd0] at h4
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                    refine lkDecExtCoreSpec_mono h4 fun _ m5 h5 => ?_
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine dec_ext_scalar_f (by decide : isTaggedScalar 1#64 = true) m5 _ _ ?_
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        exact lkDecExtCoreSpec_mono h5 fun _ m6 hQ6 => by sym => fsteps

/-! ## 2. Explicit-Witness `SfAlgLctxStateAt` & Exact `LkRcInv` Transitions -/

/-- Explicit-witness body of `SfAlgLctxInvAt` pinning `(dyn, cs, R_pin, ngPfx, ngIdx)` across
multi-step C0 allocation chains (`SfAlgLctxInvAt ↔ LkExtFramed A F ∧ ∃ ..., SfAlgLctxStateAt ...`).
-/
@[expose] def SfAlgLctxStateAt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (ng : LkNameGenModel) (dyn : SfTcDyn) (cs : SfTcCaches)
    (R_pin : BitVec 64 → Nat) (ngPfx ngIdx : BitVec 64)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p
  LkExtFramed A F ∧
  (∀ p, cs.bufLive p = none ∨ A p = none) ∧
  LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapTcWf cfg.base.M H ∧
  LkHeapMpzWf H ∧ LkHeapMpzBoundWf H ∧
  (∀ p o, H p = some o → LkObjCsSzWf o) ∧
  LkRcInv H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
  (∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env R q) p → LkLiveObjAtH H p) ∧
  SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs ∧
  dyn.fl.toNat ≤ k ∧
  SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ ∧
  SfFVarStorePrefCoh InBound bud env oc lkenv lps v fvSt Δ ∧
  VLCtx.FVarsNodup Δ.entries ∧
  LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries ∧
  LiveLpsIn H dyn.lpP lps ∧
  (dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP) ∧
  LiveNameIn H ngPfx ng.pfx ∧
  ngIdx.toNat = ng.nextIdx ∧ ng.nextIdx ≤ lkNgenUintMax ∧
  LkHeapFVarsFreshForGen ng H ∧
  LkVLCtxFreshForGen ng Δ ∧
  LkFVarStoreFreshForGen ng fvSt ∧
  (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
   lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
     cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
     dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
   cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
   cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
   lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
   cs.mem cfg.base.st ⋆
   cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
   lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
   SfUnifiedHooksMem cfg Ψ ⋆ F) m

theorem SfAlgLctxStateAt.pack {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
    H R A F Δ lps k m}
    (h : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A F
      Δ lps k m) :
    SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m :=
  ⟨h.1, dyn, cs, R_pin, ngPfx, ngIdx, h.2⟩

theorem SfAlgLctxInvAt.unpack {InBound bud env oc lkenv v okV cfg Ψ fvSt ng H R A F Δ lps k m}
    (h : SfAlgLctxInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng H (R, A, F) Δ lps k m) :
    ∃ dyn cs R_pin ngPfx ngIdx,
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m :=
  let ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, hrest⟩ := h
  ⟨dyn, cs, R_pin, ngPfx, ngIdx, hFr, hrest⟩

theorem sfaSt_inc_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin ngPfx
    ngIdx H R A F Δ lps k o m} {Q : Post []} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A F
      Δ lps k m)
    (ho : LkLiveObjAtH H o)
    (hQ : ∀ m', LkHeapExt H (H.incAtN o 1) →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx (H.incAtN o 1) (rcAdd1 R o) A F
        Δ lps k m' → Q () m') :
    lkIncSpec (o, ()) m Q X := by
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  have hle := lkHeapLe_of_incAtN H o 1
  have hext : LkHeapExt H (H.incAtN o 1) := by
    refine ⟨hle, fun p op op' n hp hp' hgt => ?_⟩
    unfold LkHeapMap.incAtN at hp'
    cases hoH : H o with
    | none => rw [hoH] at hp'; dsimp only at hp'; rw [hp] at hp'; cases hp'; exact hgt
    | some oo =>
      rw [hoH] at hp'; dsimp only at hp'; by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'; subst hp'
        rw [hoH] at hp; cases hp
        exact (lkIncRcN_gt_step_f hgt).imp (fun ⟨hlt, hub⟩ => ⟨by dsimp only; omega, hub⟩) id
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'; rw [hp] at hp'; cases hp'; exact hgt
  have hleB : H.incAtN o 1 ⊆_heap H := fun p op' _ hp' => by
    unfold LkHeapMap.incAtN at hp'; cases hoH : H o with
    | none => rw [hoH] at hp'; dsimp only at hp'; exact ⟨op', hp', rfl, rfl, rfl, rfl⟩
    | some oo =>
      rw [hoH] at hp'; dsimp only at hp'; by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'; subst hp'
        exact ⟨oo, hoH, rfl, (lkIncRcN_fields_f oo.hdr 1).1.symm,
          (lkIncRcN_fields_f oo.hdr 1).2.1.symm, (lkIncRcN_fields_f oo.hdr 1).2.2.symm⟩
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'; exact ⟨op', hp', rfl, rfl, rfl, rfl⟩
  have hsum : (fun p => (rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p) +
      rcFull cfg.R_env (rcAdd1 R o) p) =
      rcAdd1 (fun p => (rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env R p) o := by funext p; simp only [rcFull, rcAdd1]; omega
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN o 1) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hRlive' : ∀ p, rcSupp (fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q +
      R_pin q) + rcFull cfg.R_env (rcAdd1 R o) q) p →
      LkLiveObjAtH (H.incAtN o 1) p := fun p hp => by
    rw [hsum] at hp; unfold rcSupp rcAdd1 at hp
    by_cases hpo : p = o
    · subst hpo; exact hup p ho
    · rw [ite_eq_right hpo, Nat.add_zero] at hp; exact hup p (hRlive p hp)
  have hwf' : LkHeapWf (H.incAtN o 1) := fun p op hp =>
    let ⟨o0, ho0, _⟩ := hleB p op trivial hp; hwfH p o0 ho0
  have hnd' : LkHeapNoDanglingH (H.incAtN o 1) := fun p op hp c hc =>
    let ⟨o0, ho0, hpay, _⟩ := hleB p op trivial hp; hup c (hndH p o0 ho0 c (hpay ▸ hc))
  have hmpz' : LkHeapMpzWf (H.incAtN o 1) := fun p op a s d ls c hp hpay =>
    let ⟨o0, ho0, hp0, _⟩ := hleB p op trivial hp; hmpz p o0 a s d ls c ho0 (hp0 ▸ hpay)
  have hmpzB' : LkHeapMpzBoundWf (H.incAtN o 1) := fun p op a s d ls c hp hpay =>
    let ⟨o0, ho0, hp0, _⟩ := hleB p op trivial hp; hmpzB p o0 a s d ls c ho0 (hp0 ▸ hpay)
  refine lkTwoZoneExt_inc_step (by fperm hmem) ho fun m' hm' => hQ m' hext ?_
  have hfpPE : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hndH fun p hp =>
      hRlive p (by simp only [rcSupp, rcFull] at hp ⊢; omega)
  have hmEnv := sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
    (fun p hp => hRlive p (by simp only [rcSupp, rcFull] at hp ⊢; omega))
    hle.to_on hx) (by fperm hm' : (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer
      lkenv ⋆ _) m')
  exact ⟨hFr, hdisj, hwf', hnd', lkHeapTcWf_incAtN htc o 1, hmpz', hmpzB',
    lkObjCsSzWf_incAtN hcs0 o 1, hsum ▸ lkRcInv_inc hrc o, hRlive',
    sfUnifiedCachesWf_mono_on hndH
      (fun q hq => hRlive q (by simp only [rcSupp, rcFull] at hq ⊢; omega))
      hle.to_on hcs, hfl, hcompat, hpref, hndV,
    liveVLCtxChainWfCastB_mono_on hle (heapClosed_true H) trivial hch, liveLpsIn_mono hle hlp,
    hrlp.imp id (fun hhr => heapReach_of_heapLeOn hfpPE hle.to_on (fun _ h => TwoZoneReach.root h)
      dyn.lpP hhr),
    liveNameIn_mono hle hngPfx, hngIdx, hngLe,
    lkHeapFVarsFreshForGen_of_sub hfvFr (fun _ _ he => liveExprIn_mono hleB he),
    hvlFr, hstFr, by fperm hmEnv⟩

private theorem sfaSt_stuck_incAtN_c {H : LkHeapMap} {x q : BitVec 64} {o : LkHeapObj}
    (hq : H q = some o) (hsk : o.hdr.rc = lkRcStuckSt) : (H.incAtN x 1) q = some o := by
  unfold LkHeapMap.incAtN; cases hx : H x with
  | none => exact hq
  | some ox =>
    by_cases hqx : q = x
    · subst hqx; rw [hx] at hq; cases hq; simp [LkHeapMap.insert, lkIncRcN_stuck_f o.hdr 1 hsk]
    · simp [LkHeapMap.insert, hqx, hq]

private theorem lkDecChildOomPost_and_stuck {H0 Hcur Hq : LkHeapMap} {Q : List (BitVec 64)}
    {c : BitVec 64} {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hSt : ∀ q o, H0 q = some o → o.hdr.rc = lkRcStuckSt → Hcur q = some o)
    (himp : ∀ H1 Q1 Hq1, P1 H1 Q1 Hq1 →
      (∀ q o, H0 q = some o → o.hdr.rc = lkRcStuckSt → H1 q = some o) → P2 H1 Q1 Hq1)
    (h : LkDecChildOomPost Hcur Hq LkPersistMap.empty Q c P1) :
    LkDecChildOomPost Hcur Hq LkPersistMap.empty Q c P2 := by
  dsimp only [LkDecChildOomPost] at h ⊢
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hskip] at h ⊢; exact himp _ _ _ h hSt
  · rw [ite_eq_right hskip] at h ⊢; simp only [LkPersistMap.empty] at h ⊢
    cases hc : Hcur c with
    | none => rw [hc] at h; exact False.elim h
    | some eo =>
      rw [hc] at h; dsimp only at h ⊢
      by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
      · rw [ite_eq_left hlast] at h ⊢
        have hne : ∀ q o, H0 q = some o → o.hdr.rc = lkRcStuckSt → q ≠ c := fun q o hq hsk heq => by
          subst heq; have := hSt q o hq hsk; rw [this] at hc; cases hc
          rw [hsk] at hlast; simp [lkRcIsLastRef, lkRcStuckSt, lkRcLastMt] at hlast
        exact ⟨himp _ _ _ h.1 (fun q o hq hsk => by
            simp [LkHeapMap.erase, hne q o hq hsk, hSt q o hq hsk]),
          himp _ _ _ h.2 (fun q o hq hsk => by
            simp [LkHeapMap.insert, hne q o hq hsk, hSt q o hq hsk])⟩
      · rw [ite_eq_right hlast] at h ⊢
        exact himp _ _ _ h fun q o hq hsk => by
          unfold LkHeapMap.decSharedAt; rw [hc]
          by_cases hqc : q = c
          · subst hqc; have hEq := hSt q o hq hsk; rw [hEq] at hc; cases hc
            simp [LkHeapMap.insert, lkDecRc1_stuck_f eo.hdr hsk]
          · simp [LkHeapMap.insert, hqc, hSt q o hq hsk]

private theorem lkDecChildrenOomPost_and_stuck {H0 : LkHeapMap} :
    ∀ (cs : List (BitVec 64)) {Hcur Hq : LkHeapMap} {Q : List (BitVec 64)}
      {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      (∀ q o, H0 q = some o → o.hdr.rc = lkRcStuckSt → Hcur q = some o) →
      (∀ H1 Q1 Hq1, P1 H1 Q1 Hq1 →
        (∀ q o, H0 q = some o → o.hdr.rc = lkRcStuckSt → H1 q = some o) → P2 H1 Q1 Hq1) →
      LkDecChildrenOomPost LkPersistMap.empty Hcur Q Hq cs P1 →
      LkDecChildrenOomPost LkPersistMap.empty Hcur Q Hq cs P2
  | [], _, _, _, _, _, hSt, himp, h => himp _ _ _ h hSt
  | _ :: cs, _, _, _, _, _, hSt, himp, h =>
      lkDecChildOomPost_and_stuck hSt
        (fun _ _ _ h1 hSt1 => lkDecChildrenOomPost_and_stuck cs hSt1 himp h1) h

private theorem lkWorklistDropOomSafe_and_stuck {H0 : LkHeapMap} {P : LkHeapMap → Prop} :
    ∀ (steps : Nat) {cur : BitVec 64} {eo : LkHeapObj} {Hcur Hq : LkHeapMap} {Q : List (BitVec 64)},
      (∀ q o, H0 q = some o → o.hdr.rc = lkRcStuckSt → Hcur q = some o) →
      LkWorklistDropOomSafe LkPersistMap.empty P steps cur eo Hcur Q Hq →
      LkWorklistDropOomSafe LkPersistMap.empty
        (fun H' => P H' ∧ ∀ q o, H0 q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o)
        steps cur eo Hcur Q Hq
  | 0, _, _, _, _, _, hSt, h =>
      lkDecChildrenOomPost_and_stuck _ hSt (fun _ _ _ ⟨hQ, hHq, hp⟩ hSt1 => ⟨hQ, hHq, hp, hSt1⟩) h
  | n + 1, _, _, _, _, _, hSt, h =>
      lkDecChildrenOomPost_and_stuck _ hSt (fun _ _ _ hbr hSt1 =>
        hbr.elim (fun ⟨hQ, hHq, hp⟩ => Or.inl ⟨hQ, hHq, hp, hSt1⟩)
          (fun ⟨Q', nxt, o1, hQ, hHq, hw⟩ =>
            Or.inr ⟨Q', nxt, o1, hQ, hHq, lkWorklistDropOomSafe_and_stuck n hSt1 hw⟩)) h

/-- Full OOM-safe `lk_dec` transition on `SfAlgLctxStateAt` also exposing exact stuck-object
preservation (`∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o`)! -/
theorem sfaSt_dec_stuck_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin ngPfx
    ngIdx H R A F Δ lps k o m} {Q : Post [i32]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 R o) A F Δ lps k m)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o) →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H' R A F Δ lps k m' → Q (r, ()) m') :
    lkDecExtCoreSpec (cfg.base.rt, o, ()) m Q X := by
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  let R_tot : BitVec 64 → Nat :=
    fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env R q
  have hsum : (fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env (rcAdd1 R o) q) = rcAdd1 R_tot o := by
    funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
  rw [hsum] at hrc hRlive
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  have hmTZ : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      Frest) m := by dsimp only [Frest]; fperm hmem
  have hRtotLive : ∀ p, rcSupp R_tot p → LkLiveObjAtH H p := fun p hp =>
    hRlive p (rcSupp_sub_add1 R_tot o p hp)
  have hRepack : ∀ {H' : LkHeapMap} {m' : Mem 64},
      LkHeapWf H' → LkHeapNoDanglingH H' → LkRcInv H' R_tot →
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
        o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
        o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap) →
      LkHeapLeOn (HeapReach H (rcSupp R_tot)) H H' →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m' →
      LkHeapLeOn (sfRcReach cfg H R) H H' ∧
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H' R A F Δ lps k m' := by
    intro H' m' hwf' hnd' hrc' hsub' hleTot hm'
    have hleBack : H' ⊆_heap H := fun p op' _ hp' =>
      let ⟨o0, ho0, hp1, ht1, ho1, hcs1, _⟩ := hsub' p op' hp'
      ⟨o0, ho0, hp1.symm, ht1.symm, ho1.symm, hcs1.symm⟩
    have hleRc : LkHeapLeOn (sfRcReach cfg H R) H H' :=
      LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, rcFull, R_tot] at hq ⊢; omega) hleTot
    have hRlive' : ∀ p, rcSupp R_tot p → LkLiveObjAtH H' p := fun p hp =>
      (hRtotLive p hp).elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨op, hop⟩ =>
        let ⟨op', hop', _⟩ := hleTot p op (TwoZoneReach.root hp) hop; Or.inr (Or.inr ⟨op', hop'⟩)
    have hleCs : LkHeapLeOn (HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))) H H' :=
      LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, rcFull, R_tot] at hq ⊢; omega) hleTot
    have hheadR : HeapReach H (rcSupp R_tot) dyn.head :=
      TwoZoneReach.root (by
        simp only [rcSupp, R_tot, rcUnit, ↓reduceIte]; omega)
    have hngR : HeapReach H (rcSupp R_tot) ngPfx :=
      TwoZoneReach.root (by
        simp only [rcSupp, R_tot, rcUnit, ↓reduceIte]; omega)
    have hlePE : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) H H' :=
      LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, rcFull, R_tot] at hq ⊢; omega) hleTot
    have hfpPE : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
      liveFootprint_reach hndH fun q hq =>
        hRtotLive q (by simp only [rcSupp, rcFull, R_tot] at hq ⊢; omega)
    have hlp' : LiveLpsIn H' dyn.lpP lps := by
      rcases hrlp with h1 | hhr
      · cases lps with
        | nil => exact hlp
        | cons _ _ =>
          rcases hlp with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
      · exact liveLpsIn_mono_on hlePE (heapClosed_reach H _) hhr hlp
    have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
      LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, rcFull, R_tot] at hq ⊢; omega) hleTot
    have hmEnv := sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun q hq => hRtotLive q (by simp only [rcSupp, rcFull, R_tot] at hq ⊢; omega))
      hleEnv hx) (by dsimp only [Frest] at hm'; fperm hm' :
        (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m')
    refine ⟨hleRc, hFr, hdisj, hwf', hnd',
      ⟨fun p op' a s d ls c hp' hpay => let ⟨o0, ho0, hp1, _⟩ := hsub' p op' hp'
        htc.1 p o0 a s d ls c ho0 (hp1 ▸ hpay),
       hnd', fun p e he => htc.2.2 p e (liveExprIn_mono hleBack he)⟩,
      (fun p op' a s d ls c hp' hpay => let ⟨o0, ho0, hp1, _⟩ := hsub' p op' hp'
        hmpz p o0 a s d ls c ho0 (hp1 ▸ hpay)),
      (fun p op' a s d ls c hp' hpay => let ⟨o0, ho0, hp1, _⟩ := hsub' p op' hp'
        hmpzB p o0 a s d ls c ho0 (hp1 ▸ hpay)),
      (fun p op' hp' objs sc hpay => let ⟨o0, ho0, hp1, _, _, hcs1, hcap1⟩ := hsub' p op' hp'
        by rw [hcs1, hcap1]; exact hcs0 p o0 ho0 objs sc (hp1 ▸ hpay)),
      hrc', hRlive',
      sfUnifiedCachesWf_mono_on hndH
        (fun q hq => hRtotLive q (by simp only [rcSupp, R_tot] at hq ⊢; omega)) hleCs hcs,
      hfl, hcompat, hpref, hndV,
      liveVLCtxChainWfCastB_mono_on hleTot (heapClosed_reach H _) hheadR hch, hlp',
      hrlp.imp id (fun hhr => heapReach_of_heapLeOn hfpPE hlePE (fun _ h => TwoZoneReach.root h)
        dyn.lpP hhr),
      liveNameIn_mono_on hleTot (heapClosed_reach H _) hngR hngPfx, hngIdx, hngLe,
      lkHeapFVarsFreshForGen_of_sub hfvFr (fun _ _ he => liveExprIn_mono hleBack he),
      hvlFr, hstFr, by fperm hmEnv⟩
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · have hnf : LkDecNonFreeAt H o := hskip.elim Or.inl (Or.inr ∘ Or.inl)
    have hEq : H.decSharedAt o = H := by
      unfold LkHeapMap.decSharedAt; cases ho : H o with
      | none => rfl
      | some eo =>
        rcases hskip with rfl | hsc
        · exact False.elim ((hwfH 0#64 eo ho).1 rfl)
        · rw [(hwfH o eo ho).2] at hsc; cases hsc
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hmTZ hnf fun m' hm' => ?_
    rw [hEq] at hm'
    obtain ⟨hleRc, hInv'⟩ := hRepack hwfH hndH (lkRcInv_weaken_R (rc_le_add1 R_tot o) hrc)
      (fun _ o0 ho => ⟨o0, ho, rfl, rfl, rfl, rfl, rfl⟩) (LkHeapLeOn.refl _ H) hm'
    exact hQ 0#32 H m' hleRc (fun _ _ hq _ => hq) hInv'
  · have hoLive : LkLiveObjAtH H o := hRlive o (rcAdd1_self_pos R_tot o)
    obtain ⟨eo, heo⟩ : ∃ eo, H o = some eo := by
      rcases hoLive with rfl | hsc | h
      · exact absurd (Or.inl rfl) hskip
      · exact absurd (Or.inr hsc) hskip
      · exact h
    obtain ⟨addrs, hacc⟩ := hrc
    by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
    · have hdrop0 := lkRcAcc_drop_oom_safe hwfH hndH hacc heo hlast
      have hSt0 : ∀ q o0, H q = some o0 → o0.hdr.rc = lkRcStuckSt → (H.erase o) q = some o0 :=
        fun q o0 hq hsk => by
          have hqo : q ≠ o := fun heq => by
            subst heq; rw [heo] at hq; cases hq; rw [hsk] at hlast
            simp [lkRcIsLastRef, lkRcStuckSt, lkRcLastMt] at hlast
          simp [LkHeapMap.erase, hqo, hq]
      have hdrop := lkWorklistDropOomSafe_and_stuck _ hSt0 hdrop0
      refine lkTwoZoneExt_dec_free_step hExtFr hmTZ heo hlast hdrop
        fun H' m' ⟨⟨hwf', hnd', hrc', hsub', hleTot⟩, hSt'⟩ hm' => ?_
      obtain ⟨hleRc, hInv'⟩ := hRepack hwf' hnd' hrc' hsub' hleTot hm'
      exact hQ 1#32 H' m' hleRc hSt' hInv'
    · have hnf : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      have hle := lkHeapLe_of_decSharedAt H o
      have hsubD : ∀ p o', (H.decSharedAt o) p = some o' → ∃ o0, H p = some o0 ∧
          o'.pay = o0.pay ∧ o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
          o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap := fun p o' hp' => by
        unfold LkHeapMap.decSharedAt at hp'; rw [heo] at hp'
        by_cases hpo : p = o
        · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'; subst hp'
          exact ⟨eo, heo, rfl, (lkDecRc1_fields_f eo.hdr).1, (lkDecRc1_fields_f eo.hdr).2.1,
            (lkDecRc1_fields_f eo.hdr).2.2, rfl⟩
        · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'
          exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
      have hwfD : LkHeapWf (H.decSharedAt o) := fun p o' hp' =>
        let ⟨o0, ho0, _⟩ := hsubD p o' hp'; hwfH p o0 ho0
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt o) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have hndD : LkHeapNoDanglingH (H.decSharedAt o) := fun p o' hp' c hc =>
        let ⟨o0, ho0, hpay, _⟩ := hsubD p o' hp'; hup c (hndH p o0 ho0 c (hpay ▸ hc))
      refine lkTwoZoneExt_dec_nonfree_step hExtFr hmTZ (Or.inr (Or.inr ⟨eo, heo, hnf⟩))
        fun m' hm' => ?_
      obtain ⟨hleRc, hInv'⟩ := hRepack hwfD hndD ⟨addrs, lkRcAcc_dec_shared hacc heo hnf⟩
        hsubD hle.to_on hm'
      exact hQ 0#32 (H.decSharedAt o) m' hleRc
        (fun q o0 hq hsk => by
          unfold LkHeapMap.decSharedAt; rw [heo]
          by_cases hqo : q = o
          · subst hqo; rw [heo] at hq; cases hq
            simp [LkHeapMap.insert, lkDecRc1_stuck_f eo.hdr hsk]
          · simp [LkHeapMap.insert, hqo, hq]) hInv'

/-- Wrapper around `sfaSt_dec_stuck_spec` omitting stuck-preservation. -/
theorem sfaSt_dec_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
    H R A F Δ lps k o m} {Q : Post [i32]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 R o) A F Δ lps k m)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H' R A F Δ lps k m' → Q (r, ()) m') :
    lkDecExtCoreSpec (cfg.base.rt, o, ()) m Q X :=
  sfaSt_dec_stuck_spec hm fun r H' m' hle _ hm' => hQ r H' m' hle hm'

/-- Exact non-freeing `lk_dec` transition on `SfAlgLctxStateAt`: leaves exact `H.decSharedAt o`
(so caller knows the exact post-heap on `decl.rc = 2 → 1`, `fid.rc = 3 → 2`, and `old_p`!). -/
theorem sfaSt_dec_nonfree_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin
    ngPfx ngIdx H R A F Δ lps k o m} {Q : Post [i32]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 R o) A F Δ lps k m)
    (hnf : LkDecNonFreeAt H o)
    (hQ : ∀ m',
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx (H.decSharedAt o) R A F Δ lps k m' →
      Q (0#32, ()) m') :
    lkDecExtCoreSpec (cfg.base.rt, o, ()) m Q X := by
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  let R_tot : BitVec 64 → Nat :=
    fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env R q
  have hsum : (fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env (rcAdd1 R o) q) = rcAdd1 R_tot o := by
    funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
  rw [hsum] at hrc hRlive
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  have hmTZ : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      Frest) m := by dsimp only [Frest]; fperm hmem
  have hRtotLive : ∀ p, rcSupp R_tot p → LkLiveObjAtH H p := fun p hp =>
    hRlive p (rcSupp_sub_add1 R_tot o p hp)
  have hle := lkHeapLe_of_decSharedAt H o
  have hleB : H.decSharedAt o ⊆_heap H := fun p op' _ hp' => by
    unfold LkHeapMap.decSharedAt at hp'; cases hoH : H o with
    | none => rw [hoH] at hp'; dsimp only at hp'; exact ⟨op', hp', rfl, rfl, rfl, rfl⟩
    | some oo =>
      rw [hoH] at hp'; dsimp only at hp'; by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'; subst hp'
        exact ⟨oo, hoH, rfl, (lkDecRc1_fields_f oo.hdr).1.symm,
          (lkDecRc1_fields_f oo.hdr).2.1.symm, (lkDecRc1_fields_f oo.hdr).2.2.symm⟩
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'; exact ⟨op', hp', rfl, rfl, rfl, rfl⟩
  have hwfD : LkHeapWf (H.decSharedAt o) := fun p op hp =>
    let ⟨o0, ho0, _⟩ := hleB p op trivial hp; hwfH p o0 ho0
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt o) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hndD : LkHeapNoDanglingH (H.decSharedAt o) := fun p op hp c hc =>
    let ⟨o0, ho0, hpay, _⟩ := hleB p op trivial hp; hup c (hndH p o0 ho0 c (hpay ▸ hc))
  have hmpzD : LkHeapMpzWf (H.decSharedAt o) := fun p op a s d ls c hp hpay =>
    let ⟨o0, ho0, hp0, _⟩ := hleB p op trivial hp; hmpz p o0 a s d ls c ho0 (hp0 ▸ hpay)
  have hmpzBD : LkHeapMpzBoundWf (H.decSharedAt o) := fun p op a s d ls c hp hpay =>
    let ⟨o0, ho0, hp0, _⟩ := hleB p op trivial hp; hmpzB p o0 a s d ls c ho0 (hp0 ▸ hpay)
  have hrcD : LkRcInv (H.decSharedAt o) R_tot := by
    obtain ⟨addrs, hacc⟩ := hrc
    rcases hnf with rfl | hsc | ⟨eo, heo, hnl⟩
    · have hEq : H.decSharedAt 0#64 = H := by
        unfold LkHeapMap.decSharedAt; cases h0 : H 0#64 with
        | none => rfl | some eo0 => exact False.elim ((hwfH 0#64 eo0 h0).1 rfl)
      rw [hEq]; exact ⟨addrs, lkRcAcc_weaken_R (rc_le_add1 R_tot 0#64) hacc⟩
    · have hEq : H.decSharedAt o = H := by
        unfold LkHeapMap.decSharedAt; cases h0 : H o with
        | none => rfl | some eo0 => rw [(hwfH o eo0 h0).2] at hsc; cases hsc
      rw [hEq]; exact ⟨addrs, lkRcAcc_weaken_R (rc_le_add1 R_tot o) hacc⟩
    · exact ⟨addrs, lkRcAcc_dec_shared hacc heo hnl⟩
  refine lkTwoZoneExt_dec_nonfree_step hExtFr hmTZ hnf fun m' hm' => hQ m' ?_
  have hfpPE : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hndH fun q hq =>
      hRtotLive q (by simp only [rcSupp, rcFull, R_tot] at hq ⊢; omega)
  have hmEnv := sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
    (fun q hq => hRtotLive q (by simp only [rcSupp, rcFull, R_tot] at hq ⊢; omega))
    hle.to_on hx) (by dsimp only [Frest] at hm'; fperm hm' :
      (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m')
  exact ⟨hFr, hdisj, hwfD, hndD, lkHeapTcWf_decSharedAt htc o, hmpzD, hmpzBD,
    lkObjCsSzWf_decSharedAt hcs0 o, hrcD, (fun q hq => hup q (hRtotLive q hq)),
    sfUnifiedCachesWf_mono_on hndH
      (fun q hq => hRtotLive q (by simp only [rcSupp, R_tot] at hq ⊢; omega))
      hle.to_on hcs, hfl, hcompat, hpref, hndV,
    liveVLCtxChainWfCastB_mono_on hle (heapClosed_true H) trivial hch,
    liveLpsIn_mono hle hlp,
    hrlp.imp id (fun hhr => heapReach_of_heapLeOn hfpPE hle.to_on (fun _ h => TwoZoneReach.root h)
      dyn.lpP hhr),
    liveNameIn_mono hle hngPfx, hngIdx, hngLe,
    lkHeapFVarsFreshForGen_of_sub hfvFr (fun _ _ he => liveExprIn_mono hleB he),
    hvlFr, hstFr, by fperm hmEnv⟩

theorem sfaSt_repack_insert_nonExpr {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
    H R' A F Δ lps k p} {eo : LkHeapObj} {m' : Mem 64}
    (hFr : LkExtFramed A F) (hdisj : ∀ q, cs.bufLive q = none ∨ A q = none)
    (hwfH : LkHeapWf H) (hndH : LkHeapNoDanglingH H) (htc : LkHeapTcWf cfg.base.M H)
    (hmpz : LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hcs0 : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hfresh : H p = none) (hp0 : p ≠ 0#64) (hpNs : isTaggedScalar p = false)
    (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c)
    (hchLive : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c)
    (heoCs : LkObjCsSzWf eo)
    (hnotExpr : ∀ eE : LkExpr, ¬ LiveExprIn (H.insert p eo) p eE)
    (hrc' : LkRcInv (H.insert p eo) (fun q => (rcUnit dyn.head q + rcUnit ngPfx q +
      sfTcCachesMapRc cs q + R_pin q) + rcFull cfg.R_env R' q))
    (hRlive' : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + rcUnit ngPfx r + sfTcCachesMapRc cs r +
      R_pin r) + rcFull cfg.R_env R' r) q → LkLiveObjAtH (H.insert p eo) q)
    (hR0live : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + rcUnit ngPfx r + sfTcCachesMapRc cs r +
      R_pin r) + cfg.R_env r) q → LkLiveObjAtH H q)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs)
    (hfl : dyn.fl.toNat ≤ k)
    (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hpref : SfFVarStorePrefCoh InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP)
    (hngPfx : LiveNameIn H ngPfx ng.pfx) (hngIdx : ngIdx.toNat = ng.nextIdx)
    (hngLe : ng.nextIdx ≤ lkNgenUintMax)
    (hfvFr : LkHeapFVarsFreshForGen ng H) (hvlFr : LkVLCtxFreshForGen ng Δ)
    (hstFr : LkFVarStoreFreshForGen ng fvSt)
    (hm' : (LkTwoZoneExtInv cfg.base.rt (H.insert p eo) LkPersistMap.empty
      (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m') :
    LkHeapExt H (H.insert p eo) ∧
    SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx (H.insert p eo) R' A F Δ lps k m' := by
  have hext := lkHeapExt_of_alloc (obj := eo) hfresh
  have hle := hext.1
  have hfpPE : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hndH fun q hq =>
      hR0live q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
  have hmEnv := sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
    (fun q hq => hR0live q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega))
    hle.to_on hx) (by fperm hm' : (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer
      lkenv ⋆ _) m')
  refine ⟨hext, hFr, hdisj, lkHeapWf_insert_fresh_lctx hwfH hp0 hpNs,
    lkHeapNoDanglingH_insert_fresh_lctx hndH hfresh hchLive,
    lkHeapTcWf_insert_nonExpr_lctx htc hfresh hp0 hpNs hnm hchLive hnotExpr,
    lkHeapMpzWf_insert_nonMpz_lctx hmpz hnm, lkHeapMpzBoundWf_insert_nonMpz_lctx hmpzB hnm,
    lkObjCsSzWf_insert_fresh_lctx hcs0 heoCs, hrc', hRlive',
    sfUnifiedCachesWf_mono_on hndH
      (fun q hq => hR0live q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hle.to_on hcs,
    hfl, hcompat, hpref, hndV,
    liveVLCtxChainWfCastB_mono_on hle (heapClosed_true H) trivial hch,
    liveLpsIn_mono hle hlp,
    hrlp.imp id (fun hhr => heapReach_of_heapLeOn hfpPE hle.to_on (fun _ h => TwoZoneReach.root h)
      dyn.lpP hhr),
    liveNameIn_mono hle hngPfx, hngIdx, hngLe,
    lkHeapFVarsFreshForGen_of_sub hfvFr
      (fun _ _ he => (liveExprIn_insert_fresh_nonExpr hndH hfresh hp0 hpNs hnotExpr he).2),
    hvlFr, hstFr, by fperm hmEnv⟩

theorem sfaSt_repack_insert_expr {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
    H R' A F Δ lps k p} {eo : LkHeapObj} {eNew : LkExpr} {m' : Mem 64}
    (hFr : LkExtFramed A F) (hdisj : ∀ q, cs.bufLive q = none ∨ A q = none)
    (hwfH : LkHeapWf H) (hndH : LkHeapNoDanglingH H) (htc : LkHeapTcWf cfg.base.M H)
    (hmpz : LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hcs0 : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hfresh : H p = none) (hp0 : p ≠ 0#64) (hpNs : isTaggedScalar p = false)
    (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c)
    (hchLive : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c)
    (heoCs : LkObjCsSzWf eo)
    (heNew : LiveExprIn (H.insert p eo) p eNew)
    (hmdNew : lkMDataDepth eNew ≤ cfg.base.M) (hempNew : LkExprEmptyMData eNew)
    (hfrNew : ∀ j, lkExprNoFVar (lkNgenAt ng j) eNew)
    (hrc' : LkRcInv (H.insert p eo) (fun q => (rcUnit dyn.head q + rcUnit ngPfx q +
      sfTcCachesMapRc cs q + R_pin q) + rcFull cfg.R_env R' q))
    (hRlive' : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + rcUnit ngPfx r + sfTcCachesMapRc cs r +
      R_pin r) + rcFull cfg.R_env R' r) q → LkLiveObjAtH (H.insert p eo) q)
    (hR0live : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + rcUnit ngPfx r + sfTcCachesMapRc cs r +
      R_pin r) + cfg.R_env r) q → LkLiveObjAtH H q)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs)
    (hfl : dyn.fl.toNat ≤ k)
    (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hpref : SfFVarStorePrefCoh InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP)
    (hngPfx : LiveNameIn H ngPfx ng.pfx) (hngIdx : ngIdx.toNat = ng.nextIdx)
    (hngLe : ng.nextIdx ≤ lkNgenUintMax)
    (hfvFr : LkHeapFVarsFreshForGen ng H) (hvlFr : LkVLCtxFreshForGen ng Δ)
    (hstFr : LkFVarStoreFreshForGen ng fvSt)
    (hm' : (LkTwoZoneExtInv cfg.base.rt (H.insert p eo) LkPersistMap.empty
      (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m') :
    LkHeapExt H (H.insert p eo) ∧
    SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx (H.insert p eo) R' A F Δ lps k m' := by
  have hext := lkHeapExt_of_alloc (obj := eo) hfresh
  have hle := hext.1
  have hfpPE : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hndH fun q hq =>
      hR0live q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
  have hmEnv := sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
    (fun q hq => hR0live q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega))
    hle.to_on hx) (by fperm hm' : (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer
      lkenv ⋆ _) m')
  have hfvFr' : LkHeapFVarsFreshForGen ng (H.insert p eo) := fun q eE he j => by
    rcases liveExprIn_insert_fresh_expr hwfH hndH hfresh hp0 hpNs heNew he with
      ⟨_, rfl⟩ | ⟨_, he0⟩
    · exact hfrNew j
    · exact hfvFr q eE he0 j
  refine ⟨hext, hFr, hdisj, lkHeapWf_insert_fresh_lctx hwfH hp0 hpNs,
    lkHeapNoDanglingH_insert_fresh_lctx hndH hfresh hchLive,
    lkHeapTcWf_insert_expr_lctx hwfH htc hfresh hp0 hpNs hnm hchLive heNew hmdNew hempNew,
    lkHeapMpzWf_insert_nonMpz_lctx hmpz hnm, lkHeapMpzBoundWf_insert_nonMpz_lctx hmpzB hnm,
    lkObjCsSzWf_insert_fresh_lctx hcs0 heoCs, hrc', hRlive',
    sfUnifiedCachesWf_mono_on hndH
      (fun q hq => hR0live q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hle.to_on hcs,
    hfl, hcompat, hpref, hndV,
    liveVLCtxChainWfCastB_mono_on hle (heapClosed_true H) trivial hch,
    liveLpsIn_mono hle hlp,
    hrlp.imp id (fun hhr => heapReach_of_heapLeOn hfpPE hle.to_on (fun _ h => TwoZoneReach.root h)
      dyn.lpP hhr),
    liveNameIn_mono hle hngPfx, hngIdx, hngLe, hfvFr', hvlFr, hstFr, by fperm hmEnv⟩

/-- `lk_name_mk_num(rt, pre, lkBox kBv)` transition also exposing exact stuck-object preservation
on BOTH OOM and success! -/
theorem sfaSt_nameMkNum_box_stuck_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin
    ngPfx ngIdx H R A F Δ lps k m} {pre kBv : BitVec 64} {preN : LkName}
    {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 R pre) A F Δ lps k m)
    (hpre : LiveNameIn H pre preN) (hkLe : kBv.toNat ≤ lkMaxSmallNat)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o) →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
        (if r = 0#64 then R else rcAdd1 R r) A F Δ lps k m' →
      (r ≠ 0#64 → H r = none ∧ LkHeapExt H H' ∧ LiveNameIn H' r (.num preN kBv.toNat) ∧
        ∃ eo, H' r = some eo ∧ eo.hdr.rc = 1#32 ∧ eo.pay.children = [pre, lkBox kBv] ∧
          ∀ q, q ≠ r → H' q = H q) →
      Q (r, ()) m') :
    lkNameMkNumExtSpec (cfg.base.rt, pre, lkBox kBv, ()) m Q X := by
  have hinv := hm.pack.to_liveHeapInv
  have hpreAt := liveNameIn_hashAt_f hinv hpre
  have hnumAt := lkBox_numHashPartAt_f hkLe m
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  let Frest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ F
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ :=
    lkTwoZoneExt_unpack_mh (by dsimp only [Frest]; fperm hmem :
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m)
  refine ⟨preN.hash, lkNameNumHashPart kBv.toNat, regs, live, rm, R0, hpreAt, hnumAt, hmU,
    fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    have hm1St : SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H (rcAdd1 R pre) A F
        Δ lps k m1 :=
      ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hpref, hndV,
        hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr,
        by dsimp only [Frest] at hm1Ext; fperm hm1Ext⟩
    refine sfaSt_dec_stuck_spec hm1St fun _ H1 m2 hle1 hSt1 hm2St =>
      dec_ext_scalar_f (lkBox_isTaggedScalar_f kBv) m2 _ _ ?_
    exact hQ 0#64 H1 m2 hle1 hSt1 (by rw [ite_eq_left rfl]; exact hm2St) fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h32, hcapEq, hliveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have hHashEq : lkMixHash preN.hash (lkNameNumHashPart kBv.toNat) =
        (LkName.num preN kBv.toNat).hash := rfl
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 2 2 8, cap := cap,
        pay := .ctor [pre, lkBox kBv] (scalarToBytes i64 (LkName.num preN kBv.toNat).hash) }
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
      lkCtorObj_wf_cs_lctx 2 [pre, lkBox kBv]
        (scalarToBytes i64 (LkName.num preN kBv.toNat).hash) cap
        (by decide) (by simp [lkMaxCtorNumObjs])
        (by rw [scalarToBytes_length]; decide)
        (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl];
            simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32)
        hcapLt
        (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl];
            simp [lkCtorAlignedSize, lkCtorRawSize, lkAlign8])
    have hm'Pay : (MultiHeapInv cfg.base.rt regs' (live.insert p cap) ⋆
        lkRtMetaMem cfg.base.rt
          { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [ctor_pay_atPtr_2_u64, ← hHashEq]; fperm hm'
    obtain ⟨hfresh, hm'Ext⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns heoRc
      hliveNone heoWf rfl hm'Pay
    let R_tot : BitVec 64 → Nat :=
      fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env R q
    have hRtotLive : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
      hRlive q (by simp only [rcSupp, rcFull, rcAdd1, R_tot] at hq ⊢; omega)
    have hpreLive : LkLiveObjAtH H pre := liveNameIn_liveObjAt_f hpre
    have hbxLive : LkLiveObjAtH H (lkBox kBv) := Or.inr (Or.inl (lkBox_isTaggedScalar_f kBv))
    have hpreNe : pre ≠ p := lkLiveObjAt_ne_of_fresh hfresh hp0 hns hpreLive
    have hbxNe : lkBox kBv ≠ p := lkLiveObjAt_ne_of_fresh hfresh hp0 hns hbxLive
    obtain ⟨addrs, hacc⟩ := hrc
    have haccP : LkRcAcc H addrs (rcAddList R_tot [pre, lkBox kBv]) := by
      refine ⟨hacc.1, hacc.2.1, fun q o hq => ?_⟩
      have hqNeBx : q ≠ lkBox kBv := fun heq => by
        subst heq; have := (hwfH _ o hq).2; rw [lkBox_isTaggedScalar_f] at this; cases this
      have hcnt : [pre, lkBox kBv].count q = (if q = pre then 1 else 0) := by
        by_cases hqp : q = pre
        · subst hqp; simp [Ne.symm hqNeBx]
        · simp [Ne.symm hqNeBx, hqp, Ne.symm hqp]
      have hEq : rcAddList R_tot [pre, lkBox kBv] q =
          (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull cfg.R_env (rcAdd1 R pre) q := by
        simp only [rcAddList, R_tot, rcFull, rcAdd1, hcnt]; omega
      rw [hEq]; exact hacc.2.2 q o hq
    have hrcP : LkRcInv (H.insert p eo) (rcAdd1 R_tot p) :=
      ⟨p :: addrs, lkRcAcc_alloc_steal_list haccP hndH hRtotLive hp0 hns hfresh rfl rfl
        fun c hc => by simp at hc; rcases hc with rfl | rfl <;> assumption⟩
    have hsumP : (fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env (rcAdd1 R p) q) = rcAdd1 R_tot p := by
      funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
    have hle := lkHeapLe_of_alloc (obj := eo) hfresh
    have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hRlive' : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + rcUnit ngPfx r +
        sfTcCachesMapRc cs r + R_pin r) + rcFull cfg.R_env (rcAdd1 R p) r) q →
        LkLiveObjAtH (H.insert p eo) q := by
      intro q hq; rw [hsumP] at hq; unfold rcSupp rcAdd1 at hq
      by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
      · rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hup q (hRtotLive q hq)
    have hnotE : ∀ eE : LkExpr, ¬ LiveExprIn (H.insert p eo) p eE :=
      not_liveExprIn_of_other_ne (by simp [LkHeapMap.insert] : (H.insert p eo) p = some eo)
        fun eE ht => by
          change (lkMkCtorHdr 2 2 8).tag.toNat = (Core.ProofsCoreAlgCommon.lkExprTag eE).toNat at ht
          cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag, lkMkCtorHdr] at ht
          change (lkMkCtorHdr 2 2 8).other.toNat ≠ lkExprNumObjFields (.mvar _)
          simp [lkMkCtorHdr, lkExprNumObjFields]
    obtain ⟨hext, hSt'⟩ := sfaSt_repack_insert_nonExpr hFr hdisj hwfH hndH htc hmpz hmpzB hcs0
      hfresh hp0 hns (fun _ _ _ _ _ hc => by cases hc)
      (fun c hc => by simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc; rcases hc with rfl | rfl <;> assumption)
      heoCs hnotE (hsumP.symm ▸ hrcP) hRlive'
      (fun q hq => hRtotLive q (by simp only [rcSupp, rcFull, R_tot] at hq ⊢; omega))
      hcs hfl hcompat hpref hndV hch hlp hrlp hngPfx hngIdx hngLe hfvFr hvlFr hstFr
      (by dsimp only [Frest] at hm'Ext; fperm hm'Ext)
    have hNm : LiveNameIn (H.insert p eo) p (.num preN kBv.toNat) :=
      ⟨pre, lkBox kBv, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNameIn_mono hle hpre, lkBox_liveNat_f (H.insert p eo) hkLe⟩
    exact hQ p (H.insert p eo) m' hle.to_on
      (fun q o0 hq _ => by
        have hqp : q ≠ p := fun heq => by subst heq; rw [hfresh] at hq; cases hq
        simp [LkHeapMap.insert, hqp, hq])
      (by rw [ite_eq_right hp0]; exact hSt') fun _ =>
      ⟨hfresh, hext, hNm, eo, by simp [LkHeapMap.insert], rfl, rfl, fun q hq => by
        simp [LkHeapMap.insert, hq]⟩

theorem sfaSt_nameMkNum_box_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin
    ngPfx ngIdx H R A F Δ lps k m} {pre kBv : BitVec 64} {preN : LkName}
    {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 R pre) A F Δ lps k m)
    (hpre : LiveNameIn H pre preN) (hkLe : kBv.toNat ≤ lkMaxSmallNat)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
        (if r = 0#64 then R else rcAdd1 R r) A F Δ lps k m' →
      (r ≠ 0#64 → H r = none ∧ LkHeapExt H H' ∧ LiveNameIn H' r (.num preN kBv.toNat) ∧
        ∃ eo, H' r = some eo ∧ eo.hdr.rc = 1#32 ∧ eo.pay.children = [pre, lkBox kBv] ∧
          ∀ q, q ≠ r → H' q = H q) →
      Q (r, ()) m') :
    lkNameMkNumExtSpec (cfg.base.rt, pre, lkBox kBv, ()) m Q X :=
  sfaSt_nameMkNum_box_stuck_spec hm hpre hkLe fun r H' m' hle _ hm' hok => hQ r H' m' hle hm' hok

/-- Full `lk_ngen_next(rt, st + 24)` transition on `SfAlgLctxStateAt` also exposing exact
stuck-object preservation on OOM (`fid = 0#64`)! -/
theorem sfaSt_ngenNext_stuck_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin ngPfx
    ngIdx H R A F Δ lps k m} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H R A F Δ lps k m)
    (hQ : ∀ fid H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (fid = 0#64 →
        (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o) ∧
        SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H' R A F Δ lps k m') →
      (fid ≠ 0#64 → ∃ ngPfx' ngIdx',
        H fid = none ∧ LkHeapExt H H' ∧
        LiveNameIn H' fid (lkNgenNextPure ng).1 ∧
        SfAlgLctxStateAt cfg Ψ fvSt (lkNgenNextPure ng).2 dyn cs R_pin ngPfx' ngIdx'
          H' (rcAdd1 R fid) A F Δ lps k m' ∧
        ∃ eo boxK, H' fid = some eo ∧ eo.hdr.rc = 1#32 ∧
          eo.pay.children = [ngPfx', boxK] ∧ isTaggedScalar boxK = true ∧
          (ngPfx' = ngPfx ∨
            (H ngPfx' = none ∧ ngPfx' ≠ fid ∧ ∃ onp boxM,
              H' ngPfx' = some onp ∧ lkRcGt 1 onp.hdr.rc ∧
              onp.pay.children = [ngPfx, boxM] ∧ isTaggedScalar boxM = true)) ∧
          (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o)) →
      Q (fid, ()) m') :
    lkNgenNextExtSpec (cfg.base.rt, cfg.base.st + 24#64, ()) m Q X := by
  have hmCopy := hm
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  have hngPfxLive : LkLiveObjAtH H ngPfx := liveNameIn_liveObjAt_f hngPfx
  refine ⟨ngPfx, ngIdx, _, by fperm hmem, ?_⟩
  by_cases hmax : ngIdx = 0xFFFFFFFF#64
  · rw [ite_eq_left hmax]
    have hidxMax : ng.nextIdx = lkNgenUintMax := by rw [← hngIdx, hmax]; rfl
    have hnext1 : (lkNgenNextPure ng).1 = .num (.num ng.pfx lkNgenUintMax) 0 := by
      unfold lkNgenNextPure; simp [hidxMax]
    have hnext2 : (lkNgenNextPure ng).2 = ⟨.num ng.pfx lkNgenUintMax, 1⟩ := by
      unfold lkNgenNextPure; simp [hidxMax]
    refine sfaSt_inc_spec hmCopy hngPfxLive fun m1 hext1 hm1 => ?_
    have hngPfx1 : LiveNameIn (H.incAtN ngPfx 1) ngPfx ng.pfx := liveNameIn_mono hext1.1 hngPfx
    refine sfaSt_nameMkNum_box_stuck_spec hm1 hngPfx1 (by unfold lkMaxSmallNat; decide)
      fun np H2 m2 hle12 hSt12 hm2 hnpOk => ?_; dsimp only
    have hSt02 : ∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H2 q = some o := fun q o hq hsk =>
      hSt12 q o (sfaSt_stuck_incAtN_c hq hsk) hsk
    have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
      LkHeapLeOn.trans hext1.1.to_on
        (LkHeapLeOn.anti (heapReach_of_heapLeOn
          (liveFootprint_reach hndH fun q hq =>
            hRlive q (by unfold rcSupp at hq ⊢; dsimp only; omega))
          hext1.1.to_on fun _ h => TwoZoneReach.root h) hle12)
    by_cases hnp0 : np = 0#64
    · rw [ite_eq_left hnp0]; rw [ite_eq_left hnp0] at hm2
      exact hQ 0#64 H2 m2 hle02 (fun _ => ⟨hSt02, hm2⟩) fun h => absurd rfl h
    · rw [ite_eq_right hnp0]; rw [ite_eq_right hnp0] at hm2
      obtain ⟨hnpFr1, hext12, hnpNm, eoNp, hH2np, hnpRc1, hnpCh, hH2oth⟩ := hnpOk hnp0
      have hext02 : LkHeapExt H H2 := LkHeapExt.trans hext1 hext12
      refine sfaSt_inc_spec hm2 (liveNameIn_liveObjAt_f hnpNm) fun m3 hext23 hm3 => ?_
      have hext03 : LkHeapExt H (H2.incAtN np 1) := LkHeapExt.trans hext02 hext23
      have hnpNm3 : LiveNameIn (H2.incAtN np 1) np (.num ng.pfx lkNgenUintMax) :=
        liveNameIn_mono hext23.1 hnpNm
      refine sfaSt_nameMkNum_box_stuck_spec hm3 hnpNm3 (by unfold lkMaxSmallNat; decide)
        fun r H4 m4 hle34 hSt34 hm4 hrOk => ?_; dsimp only
      have hSt04 : ∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H4 q = some o := fun q o hq hsk =>
        hSt34 q o (sfaSt_stuck_incAtN_c (hSt02 q o hq hsk) hsk) hsk
      have hfp0 : LiveFootprint H (sfRcReach cfg H R) :=
        liveFootprint_reach hndH fun q hq =>
          hRlive q (by unfold rcSupp at hq ⊢; dsimp only; omega)
      have hle04 : LkHeapLeOn (sfRcReach cfg H R) H H4 :=
        LkHeapLeOn.trans hext03.1.to_on (LkHeapLeOn.anti (fun q hq =>
          heapReach_mono_root (fun x hx => by simp only [rcSupp, rcFull, rcAdd1] at hx ⊢; omega) q
            (heapReach_of_heapLeOn hfp0 hext03.1.to_on (fun _ h => TwoZoneReach.root h) q hq))
          hle34)
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hm4
        refine sfaSt_dec_stuck_spec hm4 fun _ H5 m5 hle45 hSt45 hm5 => ?_
        have hle05 : LkHeapLeOn (sfRcReach cfg H R) H H5 :=
          LkHeapLeOn.trans hle04
            (LkHeapLeOn.anti
              (heapReach_of_heapLeOn hfp0 hle04 fun _ h => TwoZoneReach.root h) hle45)
        exact hQ 0#64 H5 m5 hle05 (fun _ => ⟨fun q o hq hsk => hSt45 q o (hSt04 q o hq hsk) hsk,
          hm5⟩) fun h => absurd rfl h
      · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hm4
        obtain ⟨hrFr3, hext34, hrNm, eoR, hH4r, hrRc1, hrCh, hH4oth⟩ := hrOk hr0
        have hext04 : LkHeapExt H H4 := LkHeapExt.trans hext03 hext34
        have hrFr0 : H r = none := by
          cases h0 : H r with
          | none => rfl
          | some o0 => obtain ⟨o3, ho3, _⟩ := hext03.1 r o0 trivial h0; rw [hrFr3] at ho3; cases ho3
        have hnpNeR : np ≠ r := fun h => by
          subst h; obtain ⟨o3, ho3, _⟩ := hext23.1 np eoNp trivial hH2np
          rw [hrFr3] at ho3; cases ho3
        have hH4np : H4 np = some { eoNp with hdr := lkIncRcN eoNp.hdr 1 } := by
          have h3 : (H2.incAtN np 1) np = some { eoNp with hdr := lkIncRcN eoNp.hdr 1 } := by
            simp [LkHeapMap.incAtN, hH2np, LkHeapMap.insert]
          exact (hH4oth np hnpNeR).trans h3
        have hnpGt1 : lkRcGt 1 (lkIncRcN eoNp.hdr 1).rc :=
          lkIncRcN_gt_one_of_st_f (Or.inr (by rw [hnpRc1]; decide))
        -- Check non-freeing `lk_dec(rt, ngPfx)` and exact `LkHeapExt H (H4.decSharedAt ngPfx)`!
        have hngDec : LkDecNonFreeAt H4 ngPfx ∧ LkHeapExt H (H4.decSharedAt ngPfx) ∧
            (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → (H4.decSharedAt ngPfx) q = some o) := by
          rcases hngPfxLive with rfl | hsc | ⟨oNg, hoNg⟩
          · have hEq : H4.decSharedAt 0#64 = H4 := by
              unfold LkHeapMap.decSharedAt; cases h4 : H4 0#64 with
              | none => rfl | some eo0 => exact False.elim ((hm4.2.2.1 0#64 eo0 h4).1 rfl)
            refine ⟨Or.inl rfl, hEq.symm ▸ hext04, fun q o hq _ => ?_⟩
            rw [hEq]
            have hqNeNp : q ≠ np := fun h => by
              subst h; obtain ⟨o1, ho1, _⟩ := hext1.1 q o trivial hq; rw [hnpFr1] at ho1; cases ho1
            have hqNeR : q ≠ r := fun h => by subst h; rw [hrFr0] at hq; cases hq
            have h1q : (H.incAtN 0#64 1) q = some o := by
              unfold LkHeapMap.incAtN; cases h00 : H 0#64 with
              | none => exact hq | some o00 => exact False.elim ((hwfH 0#64 o00 h00).1 rfl)
            have h2q : H2 q = some o := (hH2oth q hqNeNp).trans h1q
            have h3q : (H2.incAtN np 1) q = some o := by
              unfold LkHeapMap.incAtN; rw [hH2np]; simp [LkHeapMap.insert, hqNeNp, h2q]
            exact (hH4oth q hqNeR).trans h3q
          · have hEq : H4.decSharedAt ngPfx = H4 := by
              unfold LkHeapMap.decSharedAt; cases h4 : H4 ngPfx with
              | none => rfl | some eo0 => rw [(hm4.2.2.1 ngPfx eo0 h4).2] at hsc; cases hsc
            refine ⟨Or.inr (Or.inl hsc), hEq.symm ▸ hext04, fun q o hq _ => ?_⟩
            rw [hEq]
            have hqNeNg : q ≠ ngPfx := fun h => by subst h; rw [(hwfH q o hq).2] at hsc; cases hsc
            have hqNeNp : q ≠ np := fun h => by
              subst h; obtain ⟨o1, ho1, _⟩ := hext1.1 q o trivial hq; rw [hnpFr1] at ho1; cases ho1
            have hqNeR : q ≠ r := fun h => by subst h; rw [hrFr0] at hq; cases hq
            have h1q : (H.incAtN ngPfx 1) q = some o := by
              unfold LkHeapMap.incAtN; cases h00 : H ngPfx with
              | none => exact hq | some o00 => simp [LkHeapMap.insert, hqNeNg, hq]
            have h2q : H2 q = some o := (hH2oth q hqNeNp).trans h1q
            have h3q : (H2.incAtN np 1) q = some o := by
              unfold LkHeapMap.incAtN; rw [hH2np]; simp [LkHeapMap.insert, hqNeNp, h2q]
            exact (hH4oth q hqNeR).trans h3q
          · have hngNeNp : ngPfx ≠ np := fun h => by
              subst h; obtain ⟨o1, ho1, _⟩ := hext1.1 ngPfx oNg trivial hoNg
              rw [hnpFr1] at ho1; cases ho1
            have hngNeR : ngPfx ≠ r := fun h => by subst h; rw [hrFr0] at hoNg; cases hoNg
            have hH4ng : H4 ngPfx = some { oNg with hdr := lkIncRcN oNg.hdr 1 } := by
              have h1 : (H.incAtN ngPfx 1) ngPfx = some { oNg with hdr := lkIncRcN oNg.hdr 1 } := by
                simp [LkHeapMap.incAtN, hoNg, LkHeapMap.insert]
              have h2 : H2 ngPfx = some { oNg with hdr := lkIncRcN oNg.hdr 1 } :=
                (hH2oth ngPfx hngNeNp).trans h1
              have h3 : (H2.incAtN np 1) ngPfx = some { oNg with hdr := lkIncRcN oNg.hdr 1 } := by
                unfold LkHeapMap.incAtN; rw [hH2np]; simp [LkHeapMap.insert, hngNeNp, h2]
              exact (hH4oth ngPfx hngNeR).trans h3
            have hrcNgNf : lkRcIsLastRef (lkIncRcN oNg.hdr 1).rc = false := by
              obtain ⟨_, hacc0⟩ := hrc
              exact lkIncRcN_not_lastRef_of_st_f
                ((hacc0.2.2 ngPfx oNg hoNg).imp id fun ⟨_, hpos, hub⟩ => ⟨hpos, hub⟩)
            have hrcBack : ∀ n, lkRcGt n oNg.hdr.rc →
                lkRcGt n (lkDecRc1 (lkIncRcN oNg.hdr 1)).rc := fun _ hgt =>
              lkDecRc1_incRcN_gt_f hgt
            refine ⟨Or.inr (Or.inr ⟨_, hH4ng, hrcNgNf⟩),
              ⟨LkHeapLe.trans hext04.1 (lkHeapLe_of_decSharedAt H4 ngPfx),
                fun q o o' n hq hq' hgt => by
                  unfold LkHeapMap.decSharedAt at hq'; rw [hH4ng] at hq'
                  by_cases hqng : q = ngPfx
                  · subst hqng; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq'
                    subst hq'; rw [hoNg] at hq; cases hq; exact hrcBack n hgt
                  · simp only [LkHeapMap.insert, hqng, ↓reduceIte] at hq'
                    exact hext04.2 q o o' n hq hq' hgt⟩,
              fun q o hq hsk => by
                unfold LkHeapMap.decSharedAt; rw [hH4ng]
                by_cases hqng : q = ngPfx
                · subst hqng; simp only [LkHeapMap.insert, ↓reduceIte]; rw [hoNg] at hq; cases hq
                  rw [lkIncRcN_stuck_f oNg.hdr 1 hsk, lkDecRc1_stuck_f oNg.hdr hsk]
                · simp only [LkHeapMap.insert, hqng, ↓reduceIte]
                  have hqNeNp : q ≠ np := fun h => by
                    subst h; obtain ⟨o1, ho1, _⟩ := hext1.1 q o trivial hq
                    rw [hnpFr1] at ho1; cases ho1
                  have hqNeR : q ≠ r := fun h => by subst h; rw [hrFr0] at hq; cases hq
                  have h1q : (H.incAtN ngPfx 1) q = some o := by
                    unfold LkHeapMap.incAtN; rw [hoNg]; simp [LkHeapMap.insert, hqng, hq]
                  have h2q : H2 q = some o := (hH2oth q hqNeNp).trans h1q
                  have h3q : (H2.incAtN np 1) q = some o := by
                    unfold LkHeapMap.incAtN; rw [hH2np]; simp [LkHeapMap.insert, hqNeNp, h2q]
                  exact (hH4oth q hqNeR).trans h3q⟩
        -- Direct non-freeing `lk_dec(rt, ngPfx)` while `lkNameGenMem` is framed, then update cell!
        rcases hm4 with ⟨hFr4, hdisj4, hwf4, hnd4, htc4, hmpz4, hmpzB4, hcs04, hrc4, hRlive4,
          hcs4, hfl4, hcompat4, hpref4, hndV4, hch4, hlp4, hrlp4, hngPfx4, hngIdx4, hngLe4, hfvFr4,
          hvlFr4, hstFr4, hmem4⟩
        let R_tot5 : BitVec 64 → Nat :=
          fun q => (rcUnit dyn.head q + rcUnit np q + sfTcCachesMapRc cs q + R_pin q) +
            rcFull cfg.R_env (rcAdd1 R r) q
        have hsum4 :
            (fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
              rcFull cfg.R_env (rcAdd1 (rcAdd1 R np) r) q) = rcAdd1 R_tot5 ngPfx := by
          funext q; dsimp only [R_tot5]; simp only [rcUnit, rcFull, rcAdd1]; omega
        let Frest4 : Mem 64 → Prop :=
          (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
            cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
            dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
           cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
           cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
           lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
           cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
           lkEnvLiveMemVerCov H4 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
           SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
        have hExtFr4 : LkExtFramed (allocMapUnion cs.bufLive A) Frest4 := sfu_extFramed hFr4 hcs4
        refine lkTwoZoneExt_dec_nonfree_step hExtFr4 (by dsimp only [Frest4]; fperm hmem4)
          hngDec.1 fun m5 hm5 =>
          ⟨ngPfx, ngIdx,
           LkTwoZoneExtInv cfg.base.rt (H4.decSharedAt ngPfx) LkPersistMap.empty
             (allocMapUnion cs.bufLive A) ⋆
           lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
             cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
             dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
           cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
           cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
           cs.mem cfg.base.st ⋆
           cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
           lkEnvLiveMemVerCov H4 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
           SfUnifiedHooksMem cfg Ψ ⋆ F,
           by dsimp only [Frest4] at hm5; fperm hm5, fun m6 hm6 => ?_⟩
        let H5 := H4.decSharedAt ngPfx
        have hle45 := lkHeapLe_of_decSharedAt H4 ngPfx
        have hleB45 : H5 ⊆_heap H4 := fun p op' _ hp' => by
          unfold H5 LkHeapMap.decSharedAt at hp'; cases hoH : H4 ngPfx with
          | none => rw [hoH] at hp'; dsimp only at hp'; exact ⟨op', hp', rfl, rfl, rfl, rfl⟩
          | some oo =>
            rw [hoH] at hp'; dsimp only at hp'; by_cases hpo : p = ngPfx
            · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'
              subst hp'
              exact ⟨oo, hoH, rfl, (lkDecRc1_fields_f oo.hdr).1.symm,
                (lkDecRc1_fields_f oo.hdr).2.1.symm, (lkDecRc1_fields_f oo.hdr).2.2.symm⟩
            · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'
              exact ⟨op', hp', rfl, rfl, rfl, rfl⟩
        have hwf5 : LkHeapWf H5 := fun p op hp =>
          let ⟨o0, ho0, _⟩ := hleB45 p op trivial hp; hwf4 p o0 ho0
        have hup45 : ∀ q, LkLiveObjAtH H4 q → LkLiveObjAtH H5 q := fun q hq =>
          hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
            let ⟨oq', hoq', _⟩ := hle45 q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
        have hnd5 : LkHeapNoDanglingH H5 := fun p op hp c hc =>
          let ⟨o0, ho0, hpay, _⟩ := hleB45 p op trivial hp; hup45 c (hnd4 p o0 ho0 c (hpay ▸ hc))
        have hmpz5 : LkHeapMpzWf H5 := fun p op a s d ls c hp hpay =>
          let ⟨o0, ho0, hp0, _⟩ := hleB45 p op trivial hp; hmpz4 p o0 a s d ls c ho0 (hp0 ▸ hpay)
        have hmpzB5 : LkHeapMpzBoundWf H5 := fun p op a s d ls c hp hpay =>
          let ⟨o0, ho0, hp0, _⟩ := hleB45 p op trivial hp; hmpzB4 p o0 a s d ls c ho0 (hp0 ▸ hpay)
        have hRtot5Live4 : ∀ q, rcSupp R_tot5 q → LkLiveObjAtH H4 q := fun q hq =>
          hRlive4 q (by rw [hsum4]; exact rcSupp_sub_add1 R_tot5 ngPfx q hq)
        have hrc5 : LkRcInv H5 R_tot5 := by
          rw [hsum4] at hrc4; obtain ⟨addrs, hacc4⟩ := hrc4
          rcases hngDec.1 with h0 | hsc | ⟨eo, heo, hnl⟩
          · have hEq : H5 = H4 := by
              unfold H5 LkHeapMap.decSharedAt; rw [h0]; cases h40 : H4 0#64 with
              | none => rfl | some eo0 => exact False.elim ((hwf4 0#64 eo0 h40).1 rfl)
            rw [hEq]; exact ⟨addrs, lkRcAcc_weaken_R (rc_le_add1 R_tot5 ngPfx) hacc4⟩
          · have hEq : H5 = H4 := by
              unfold H5 LkHeapMap.decSharedAt; cases h40 : H4 ngPfx with
              | none => rfl | some eo0 => rw [(hwf4 ngPfx eo0 h40).2] at hsc; cases hsc
            rw [hEq]; exact ⟨addrs, lkRcAcc_weaken_R (rc_le_add1 R_tot5 ngPfx) hacc4⟩
          · exact ⟨addrs, lkRcAcc_dec_shared hacc4 heo hnl⟩
        have hfpPE4 : LiveFootprint H4 (HeapReach H4 (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
          liveFootprint_reach hnd4 fun q hq =>
            hRtot5Live4 q (by simp only [rcSupp, rcFull, R_tot5] at hq ⊢; omega)
        have hmEnv5 := sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hnd4
          (fun q hq => hRtot5Live4 q (by simp only [rcSupp, rcFull, R_tot5] at hq ⊢; omega))
          hle45.to_on hx) (by fperm hm6 : (lkEnvLiveMemVerCov H4 cfg.R_env cfg.base.envP
            cfg.base.envVer lkenv ⋆ _) m6)
        have hH5r : H5 r = some eoR := by
          unfold H5 LkHeapMap.decSharedAt
          cases h4ng : H4 ngPfx with
          | none => exact hH4r
          | some o4ng =>
            have hrNeNg : r ≠ ngPfx := by
              rcases hngPfxLive with rfl | hsc | ⟨oNg, hoNg⟩
              · exact False.elim ((hwf4 0#64 o4ng h4ng).1 rfl)
              · rw [(hwf4 ngPfx o4ng h4ng).2] at hsc; cases hsc
              · intro heq; subst heq; rw [hrFr0] at hoNg; cases hoNg
            simp [LkHeapMap.insert, hrNeNg, hH4r]
        have hH5np : H5 np = some { eoNp with hdr := lkIncRcN eoNp.hdr 1 } := by
          unfold H5 LkHeapMap.decSharedAt
          cases h4ng : H4 ngPfx with
          | none => exact hH4np
          | some o4ng =>
            have hnpNeNg : np ≠ ngPfx := by
              rcases hngPfxLive with rfl | hsc | ⟨oNg, hoNg⟩
              · exact False.elim ((hwf4 0#64 o4ng h4ng).1 rfl)
              · rw [(hwf4 ngPfx o4ng h4ng).2] at hsc; cases hsc
              · intro heq; subst heq
                obtain ⟨o1, ho1, _⟩ := hext1.1 np oNg trivial hoNg; rw [hnpFr1] at ho1; cases ho1
            simp [LkHeapMap.insert, hnpNeNg, hH4np]
        have hSt5 : SfAlgLctxStateAt cfg Ψ fvSt (lkNgenNextPure ng).2 dyn cs R_pin np 1#64
            H5 (rcAdd1 R r) A F Δ lps k m6 :=
          ⟨hFr4, hdisj4, hwf5, hnd5, lkHeapTcWf_decSharedAt htc4 ngPfx, hmpz5, hmpzB5,
            lkObjCsSzWf_decSharedAt hcs04 ngPfx, hrc5, (fun q hq => hup45 q (hRtot5Live4 q hq)),
            sfUnifiedCachesWf_mono_on hnd4
              (fun q hq => hRtot5Live4 q (by simp only [rcSupp, R_tot5] at hq ⊢; omega))
              hle45.to_on hcs4,
            hfl4, hcompat4, hpref4, hndV4,
            liveVLCtxChainWfCastB_mono_on hle45 (heapClosed_true H4) trivial hch4,
            liveLpsIn_mono hle45 hlp4,
            hrlp4.imp id (fun hhr => heapReach_of_heapLeOn hfpPE4 hle45.to_on
              (fun _ h => TwoZoneReach.root h) dyn.lpP hhr),
            hnext2 ▸ liveNameIn_mono hle45 (liveNameIn_mono hext34.1 hnpNm3),
            by rw [hnext2]; rfl, lkNgenNextPure_le hngLe,
            lkHeapFVarsFreshForGen_step (lkHeapFVarsFreshForGen_of_sub hfvFr4 fun _ _ he =>
              liveExprIn_mono hleB45 he),
            lkVLCtxFreshForGen_step hvlFr4,
            fun id d hd => lkNameFreshForGen_step (hstFr4 id d hd),
            by fperm hmEnv5⟩
        have hnpFr0 : H np = none := by
          cases h0 : H np with
          | none => rfl
          | some o0 =>
            obtain ⟨o1, ho1, _⟩ := hext1.1 np o0 trivial h0; rw [hnpFr1] at ho1; cases ho1
        exact hQ r H5 m6 hngDec.2.1.1.to_on (fun h => absurd h hr0) fun _ =>
          ⟨np, 1#64, hrFr0, hngDec.2.1, hnext1 ▸ liveNameIn_mono hle45 hrNm, hSt5, eoR, lkBox 0#64,
            hH5r, hrRc1, hrCh, lkBox_isTaggedScalar_f 0#64,
            Or.inr ⟨hnpFr0, hnpNeR, _, lkBox 0xFFFFFFFF#64, hH5np, hnpGt1, hnpCh,
              lkBox_isTaggedScalar_f 0xFFFFFFFF#64⟩, hngDec.2.2⟩
  · rw [ite_eq_right hmax]
    have hidxLt : ng.nextIdx < lkNgenUintMax := by
      have hne : ng.nextIdx ≠ lkNgenUintMax := fun heq => hmax (by
        apply BitVec.eq_of_toNat_eq; rw [hngIdx, heq]; rfl)
      omega
    have hnext1 : (lkNgenNextPure ng).1 = .num ng.pfx ng.nextIdx := by
      unfold lkNgenNextPure; simp [Nat.ne_of_lt hidxLt]
    have hnext2 : (lkNgenNextPure ng).2 = ⟨ng.pfx, ng.nextIdx + 1⟩ := by
      unfold lkNgenNextPure; simp [Nat.ne_of_lt hidxLt]
    have hidxSmall : ngIdx.toNat ≤ lkMaxSmallNat := by
      rw [hngIdx]; unfold lkNgenUintMax at hidxLt; unfold lkMaxSmallNat; omega
    refine sfaSt_inc_spec hmCopy hngPfxLive fun m1 hext1 hm1 => ?_
    have hngPfx1 : LiveNameIn (H.incAtN ngPfx 1) ngPfx ng.pfx := liveNameIn_mono hext1.1 hngPfx
    refine sfaSt_nameMkNum_box_stuck_spec hm1 hngPfx1 hidxSmall
      fun r H2 m2 hle12 hSt12 hm2 hrOk => ?_
    dsimp only
    have hSt02 : ∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H2 q = some o := fun q o hq hsk =>
      hSt12 q o (sfaSt_stuck_incAtN_c hq hsk) hsk
    have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
      LkHeapLeOn.trans hext1.1.to_on
        (LkHeapLeOn.anti (heapReach_of_heapLeOn
          (liveFootprint_reach hndH fun q hq =>
            hRlive q (by unfold rcSupp at hq ⊢; dsimp only; omega))
          hext1.1.to_on fun _ h => TwoZoneReach.root h) hle12)
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hm2
      exact hQ 0#64 H2 m2 hle02 (fun _ => ⟨hSt02, hm2⟩) fun h => absurd rfl h
    · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hm2
      obtain ⟨hrFr1, hext12, hrNm, eoR, hH2r, hrRc1, hrCh, hH2oth⟩ := hrOk hr0
      have hext02 : LkHeapExt H H2 := LkHeapExt.trans hext1 hext12
      have hrFr0 : H r = none := by
        cases h0 : H r with
        | none => rfl
        | some o0 => obtain ⟨o1, ho1, _⟩ := hext1.1 r o0 trivial h0; rw [hrFr1] at ho1; cases ho1
      rcases hm2 with ⟨hFr2, hdisj2, hwf2, hnd2, htc2, hmpz2, hmpzB2, hcs02, hrc2, hRlive2, hcs2,
        hfl2, hcompat2, hpref2, hndV2, hch2, hlp2, hrlp2, hngPfx2, hngIdx2, hngLe2, hfvFr2, hvlFr2,
        hstFr2, hmem2⟩
      refine ⟨ngPfx, ngIdx,
        LkTwoZoneExtInv cfg.base.rt H2 LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
        lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
          cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
          dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        lkEnvLiveMemVerCov H2 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
        SfUnifiedHooksMem cfg Ψ ⋆ F,
        by fperm hmem2, fun m3 hm3 => ?_⟩
      have hidxAdd : (ngIdx + 1#64).toNat = (lkNgenNextPure ng).2.nextIdx := by
        rw [hnext2, BitVec.toNat_add, hngIdx]
        change (ng.nextIdx + 1) % 2 ^ 64 = ng.nextIdx + 1
        rw [Nat.mod_eq_of_lt]; unfold lkNgenUintMax at hidxLt; omega
      have hSt3 : SfAlgLctxStateAt cfg Ψ fvSt (lkNgenNextPure ng).2 dyn cs R_pin ngPfx
          (ngIdx + 1#64) H2 (rcAdd1 R r) A F Δ lps k m3 :=
        ⟨hFr2, hdisj2, hwf2, hnd2, htc2, hmpz2, hmpzB2, hcs02, hrc2, hRlive2, hcs2, hfl2,
          hcompat2, hpref2, hndV2, hch2, hlp2, hrlp2, hnext2 ▸ hngPfx2, hidxAdd,
          lkNgenNextPure_le hngLe, lkHeapFVarsFreshForGen_step hfvFr2,
          lkVLCtxFreshForGen_step hvlFr2,
          fun id d hd => lkNameFreshForGen_step (hstFr2 id d hd), by fperm hm3⟩
      have hstuck : ∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H2 q = some o := by
        intro q o hq hsk
        have hqNeR : q ≠ r := fun heq => by subst heq; rw [hrFr0] at hq; cases hq
        refine (hH2oth q hqNeR).trans ?_
        unfold LkHeapMap.incAtN; cases ho : H ngPfx with
        | none => exact hq
        | some oNg =>
          by_cases hqng : q = ngPfx
          · subst hqng; rw [ho] at hq; cases hq
            simp [LkHeapMap.insert, lkIncRcN_stuck_f o.hdr 1 hsk]
          · simp [LkHeapMap.insert, hqng, hq]
      exact hQ r H2 m3 hext02.1.to_on (fun h => absurd h hr0) fun _ =>
        ⟨ngPfx, ngIdx + 1#64, hrFr0, hext02, by rw [hnext1, ← hngIdx]; exact hrNm, hSt3, eoR,
          lkBox ngIdx, hH2r, hrRc1, hrCh, lkBox_isTaggedScalar_f ngIdx, Or.inl rfl, hstuck⟩

/-- Full `lk_ngen_next(rt, st + 24)` transition on `SfAlgLctxStateAt` (delegating to
`sfaSt_ngenNext_stuck_spec`). -/
theorem sfaSt_ngenNext_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
    H R A F Δ lps k m} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H R A F Δ lps k m)
    (hQ : ∀ fid H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (fid = 0#64 → SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H' R A F Δ lps k m') →
      (fid ≠ 0#64 → ∃ ngPfx' ngIdx', H fid = none ∧ LkHeapExt H H' ∧
        LiveNameIn H' fid (lkNgenNextPure ng).1 ∧
        SfAlgLctxStateAt cfg Ψ fvSt (lkNgenNextPure ng).2 dyn cs R_pin ngPfx' ngIdx'
          H' (rcAdd1 R fid) A F Δ lps k m' ∧
        ∃ eo boxK, H' fid = some eo ∧ eo.hdr.rc = 1#32 ∧ eo.pay.children = [ngPfx', boxK] ∧
          isTaggedScalar boxK = true ∧
          (ngPfx' = ngPfx ∨ (H ngPfx' = none ∧ ngPfx' ≠ fid ∧ ∃ onp boxM,
            H' ngPfx' = some onp ∧ lkRcGt 1 onp.hdr.rc ∧ onp.pay.children = [ngPfx, boxM] ∧
            isTaggedScalar boxM = true)) ∧
          (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o)) →
      Q (fid, ()) m') :
    lkNgenNextExtSpec (cfg.base.rt, cfg.base.st + 24#64, ()) m Q X :=
  sfaSt_ngenNext_stuck_spec hm fun fid H' m' hle hOom hOk =>
    hQ fid H' m' hle (fun h0 => (hOom h0).2) hOk

end

#assert_std3 lkAllocCtorRegionSpec_mono_f
#assert_std3 lkCtorSetSpec_mono_f
#assert_std3 lkCtorSetU8Spec_mono_f
#assert_std3 lkCtorSetU64Spec_mono_f
#assert_std3 lkNameHashSpec_mono_f
#assert_std3 dec_ext_scalar_f
#assert_std3 lkBox_isTaggedScalar_f
#assert_std3 lkUnbox_lkBox_small_f
#assert_std3 lkBox_liveNat_f
#assert_std3 lkBox_numHashPartAt_f
#assert_std3 liveNameIn_ne_zero_f
#assert_std3 liveNameIn_liveObjAt_f
#assert_std3 liveNameIn_hashAt_f
#assert_std3 lkCtorRegion_split1_f
#assert_std3 cell_i8_eq_bytes_f
#assert_std3 ctor_pay_atPtr_2_u64
#assert_std3 ctor_pay_atPtr_1_u64
#assert_std3 ctor_pay_atPtr_4_u8
#assert_std3 ctor_pay_atPtr_5_0
#assert_std3 lkIncRcN_fields_f
#assert_std3 lkDecRc1_fields_f
#assert_std3 lkIncRcN_stuck_f
#assert_std3 lkDecRc1_stuck_f
#assert_std3 lkIncRcN_gt_step_f
#assert_std3 lkIncRcN_gt_one_of_st_f
#assert_std3 lkIncRcN_not_lastRef_of_st_f
#assert_std3 lkDecRc1_incRcN_gt_f
#assert_std3 bv64_off0_fr
#assert_std3 bv64_off1_fr
#assert_std3 bv64_off2_fr
#assert_std3 bv64_off3_fr
#assert_std3 bv64_off4_fr
#assert_std3 bv64_sc16_fr
#assert_std3 bv64_sc32_fr
#assert_std3 lkNgenNextExtSpec
#assert_std3 lkLdeclMkCdeclExtSpec
#assert_std3 lkLdeclMkLdeclExtSpec
#assert_std3 lkLctxMkCdeclExtSpec
#assert_std3 lkLctxMkLdeclExtSpec
#assert_std3 lkLctxMkCdeclFreshExtSpec
#assert_std3 lkLctxMkLdeclFreshExtSpec
#assert_std3 lkNgenNextExtSpec_mono
#assert_std3 lkLdeclMkCdeclExtSpec_mono
#assert_std3 lkLdeclMkLdeclExtSpec_mono
#assert_std3 lkLctxMkCdeclExtSpec_mono
#assert_std3 lkLctxMkLdeclExtSpec_mono
#assert_std3 lk_ngen_next_ext_wp
#assert_std3 lk_ldecl_mk_cdecl_ext_wp
#assert_std3 lk_ldecl_mk_ldecl_ext_wp
#assert_std3 lk_lctx_mk_cdecl_ext_wp
#assert_std3 lk_lctx_mk_ldecl_ext_wp
#assert_std3 lk_lctx_mk_cdecl_fresh_ext_wp
#assert_std3 lk_lctx_mk_ldecl_fresh_ext_wp
#assert_std3 SfAlgLctxStateAt
#assert_std3 SfAlgLctxStateAt.pack
#assert_std3 SfAlgLctxInvAt.unpack
#assert_std3 sfaSt_inc_spec
#assert_std3 sfaSt_dec_stuck_spec
#assert_std3 sfaSt_dec_spec
#assert_std3 sfaSt_dec_nonfree_spec
#assert_std3 sfaSt_repack_insert_nonExpr
#assert_std3 sfaSt_repack_insert_expr
#assert_std3 sfaSt_nameMkNum_box_stuck_spec
#assert_std3 sfaSt_nameMkNum_box_spec
#assert_std3 sfaSt_ngenNext_stuck_spec
#assert_std3 sfaSt_ngenNext_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
