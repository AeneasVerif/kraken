/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D Unified `Runtime`/`Core` Externs & Exact `LkRcAcc` Transitions
(`SingleFile/UnivTcCicUnifiedWpCore`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) discharge of:

1. **Unified Operational Primitives on `SfUnifiedTcInvAt`**:
   - `sfu_extFramed`, `sfu_objs_mem`, `sfu_split_multiHeap`, `sfu_weaken_R`,
     `sfu_repack_mono`, `sfu_repack_dropPost`,
   - `sfu_lk_inc_spec` / `sfu_inc_ok` (`(R, A, F) → (rcAdd1 R o, A, F)`),
   - `sfu_dec_scalar_ok` (`1#64` no-op),
   - `sfu_lk_dec_spec` / `sfu_dec_drop_ok` (unconditional OOM-safe `lk_dec` via
     `lk_dec_ext_uncond_wp` + `lkRcAcc_drop_oom_safe`: `(rcAdd1 R o, A, F) → (R, A, F)`,
     ZERO `LkDecDropSafe`, ZERO `delCap`, ZERO `SfMapEvictSafe`!).
2. **All `15` `Runtime`/`Core` Externs of `TcLowerCicInvH`**:
   - `sfu_inc_ok`, `sfu_dec_scalar_ok`, `sfu_dec_drop_ok`, `sfu_hasLooseBvars_ok`, `sfu_hasFvar_ok`,
     `sfu_natSizeInBytes_ok`, `sfu_getAppFn_ok`, `sfu_tag_ok`, `sfu_tag_lit_ok`, `sfu_ctorGet_ok`,
     `sfu_ctorGet_litNat_ok`, `sfu_normZero_ok`, `sfu_levelEq_ok`, `sfu_levelEquiv_world_ok`,
     `sfu_levelEquiv_zone_ok`, `sfu_levelMkSucc_ok` (stealing `rcAdd1 R u` via
     `lkRcAcc_alloc_steal1` + OOM `sfu_lk_dec_spec`!), `sfu_exprMkSort_ok` (stealing `rcAdd1 R u`),
     `sfu_exprEqv_ok` (19-rule `IsDefEqCastB`), and `sfu_litEq_ok`.
3. **All `10` Companion `SF-2a1` Runtime/Core Externs**:
   - `sfu_nameEq_ok`, `sfu_stringEq_ok`, `sfu_natBeq_ok`, `sfu_natToU64Sat_ok`, `sfu_exprData_ok`,
     `sfu_exprBinderInfo_ok`, `sfu_exprGetAppNumArgs_ok`, `sfu_listHead_ok`, `sfu_listTail_ok`,
     `sfu_box_ok`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalMain
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open scoped LeanQbe.T.FC

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicUnifiedWpCore leaked arch imports: {arch.toList}"

private theorem bv8_sw32_eq_ofNat_iff_u (b : BitVec 8) {n : Nat} (hn : n < 256) :
    b.setWidth 32 = BitVec.ofNat 32 n ↔ b.toNat = n := by
  have hb := b.isLt
  constructor
  · intro h
    have htn := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at htn
    exact htn
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt (by omega)]

private theorem bv8_sw32_disj11_u {b : BitVec 8}
    (h : b.toNat = 0 ∨ b.toNat = 3 ∨ b.toNat = 2 ∨ b.toNat = 7 ∨ b.toNat = 4 ∨ b.toNat = 6 ∨
      b.toNat = 9 ∨ b.toNat = 10 ∨ b.toNat = 1 ∨ b.toNat = 11 ∨ b.toNat = 5) :
    b.setWidth 32 = 0#32 ∨ b.setWidth 32 = 3#32 ∨ b.setWidth 32 = 2#32 ∨ b.setWidth 32 = 7#32 ∨
    b.setWidth 32 = 4#32 ∨ b.setWidth 32 = 6#32 ∨ b.setWidth 32 = 9#32 ∨ b.setWidth 32 = 10#32 ∨
    b.setWidth 32 = 1#32 ∨ b.setWidth 32 = 11#32 ∨ b.setWidth 32 = 5#32 := by
  have mk : ∀ {n : Nat}, n < 256 → b.toNat = n → b.setWidth 32 = BitVec.ofNat 32 n :=
    fun hn heq => (bv8_sw32_eq_ofNat_iff_u b hn).mpr heq
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (mk (by decide) h)
  · exact Or.inr (Or.inl (mk (by decide) h))
  · exact Or.inr (Or.inr (Or.inl (mk (by decide) h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (mk (by decide) h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (mk (by decide) h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (mk (by decide) h))))))))))

private theorem lkHeapSub_liveExpr_back {H H' : LkHeapMap}
    (hsub : ∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
      o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
      o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap) :
    ∀ {p e}, LiveExprIn H' p e → LiveExprIn H p e := by
  have hleBack : H' ⊆_heap H := fun p o' _ hp =>
    let ⟨o0, ho0, hp1, ht1, ho1, hcs1, _⟩ := hsub p o' hp
    ⟨o0, ho0, hp1.symm, ht1.symm, ho1.symm, hcs1.symm⟩
  exact fun _ _ he => liveExprIn_mono hleBack he

private theorem lkHeapTcWf_of_sub {M : Nat} {H H' : LkHeapMap}
    (htc : LkHeapTcWf M H) (hnd' : LkHeapNoDanglingH H')
    (hsub : ∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
      o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
      o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap) :
    LkHeapTcWf M H' :=
  ⟨fun p o' a s d ls c hp' hpay =>
      let ⟨o0, ho0, hpayEq, _⟩ := hsub p o' hp'
      htc.1 p o0 a s d ls c ho0 (hpayEq ▸ hpay),
   hnd', fun p e he => htc.2.2 p e (lkHeapSub_liveExpr_back hsub he)⟩

private theorem lkHeapMpzWf_of_sub {H H' : LkHeapMap}
    (hmpz : LkHeapMpzWf H)
    (hsub : ∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
      o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
      o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap) :
    LkHeapMpzWf H' := fun p o' a s d ls c hp' hpay =>
  let ⟨o0, ho0, hpayEq, _⟩ := hsub p o' hp'
  hmpz p o0 a s d ls c ho0 (hpayEq ▸ hpay)

private theorem lkHeapMpzBoundWf_of_sub {H H' : LkHeapMap}
    (hmpzB : LkHeapMpzBoundWf H)
    (hsub : ∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
      o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
      o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap) :
    LkHeapMpzBoundWf H' := fun p o' a s d ls c hp' hpay =>
  let ⟨o0, ho0, hpayEq, _⟩ := hsub p o' hp'
  hmpzB p o0 a s d ls c ho0 (hpayEq ▸ hpay)

private theorem lkObjCsSzWf_of_sub {H H' : LkHeapMap}
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hsub : ∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
      o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
      o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap) :
    ∀ p o', H' p = some o' → LkObjCsSzWf o' := fun p o' hp' objs sc hpay => by
  obtain ⟨o0, ho0, hpayEq, _, _, hcsEq, hcapEq⟩ := hsub p o' hp'
  rw [hcsEq, hcapEq]; exact hcs p o0 ho0 objs sc (hpayEq ▸ hpay)

private theorem lkHeapMpzWf_incAtN_u {H : LkHeapMap} (h : LkHeapMpzWf H) (x : BitVec 64) :
    LkHeapMpzWf (H.incAtN x 1) := by
  intro p o a s d ls c hp hpay
  unfold LkHeapMap.incAtN at hp
  cases hx : H x with
  | none => rw [hx] at hp; exact h p o a s d ls c hp hpay
  | some ox =>
    rw [hx] at hp; by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      exact h p ox a s d ls c hx hpay
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact h p o a s d ls c hp hpay

private theorem lkHeapMpzBoundWf_incAtN_u {H : LkHeapMap} (h : LkHeapMpzBoundWf H) (x : BitVec 64) :
    LkHeapMpzBoundWf (H.incAtN x 1) := by
  intro p o a s d ls c hp hpay
  unfold LkHeapMap.incAtN at hp
  cases hx : H x with
  | none => rw [hx] at hp; exact h p o a s d ls c hp hpay
  | some ox =>
    rw [hx] at hp; by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      exact h p ox a s d ls c hx hpay
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact h p o a s d ls c hp hpay

private theorem lkHeapWf_incAtN_u {H : LkHeapMap} (h : LkHeapWf H) (x : BitVec 64) :
    LkHeapWf (H.incAtN x 1) := by
  intro p o hp; unfold LkHeapMap.incAtN at hp
  cases hx : H x with
  | none => rw [hx] at hp; exact h p o hp
  | some ox =>
    rw [hx] at hp; by_cases hpx : p = x
    · subst hpx; exact h p ox hx
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact h p o hp

private theorem lkHeapNoDanglingH_incAtN_u {H : LkHeapMap} (h : LkHeapNoDanglingH H)
    (x : BitVec 64) : LkHeapNoDanglingH (H.incAtN x 1) := by
  have hle := lkHeapLe_of_incAtN H x 1
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN x 1) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      let ⟨o', ho', _⟩ := hle q o trivial ho; Or.inr (Or.inr ⟨o', ho'⟩)
  intro p o hp c hc; unfold LkHeapMap.incAtN at hp
  cases hx : H x with
  | none => rw [hx] at hp; exact hup c (h p o hp c hc)
  | some ox =>
    rw [hx] at hp; by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      exact hup c (h p ox hx c hc)
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact hup c (h p o hp c hc)

private theorem lkHeapWf_decSharedAt_u {H : LkHeapMap} (h : LkHeapWf H) (x : BitVec 64) :
    LkHeapWf (H.decSharedAt x) := by
  intro p o hp; unfold LkHeapMap.decSharedAt at hp
  cases hx : H x with
  | none => rw [hx] at hp; exact h p o hp
  | some ox =>
    rw [hx] at hp; by_cases hpx : p = x
    · subst hpx; exact h p ox hx
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact h p o hp

private theorem lkHeapNoDanglingH_decSharedAt_u {H : LkHeapMap} (h : LkHeapNoDanglingH H)
    (x : BitVec 64) : LkHeapNoDanglingH (H.decSharedAt x) := by
  have hle := lkHeapLe_of_decSharedAt H x
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt x) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      let ⟨o', ho', _⟩ := hle q o trivial ho; Or.inr (Or.inr ⟨o', ho'⟩)
  intro p o hp c hc; unfold LkHeapMap.decSharedAt at hp
  cases hx : H x with
  | none => rw [hx] at hp; exact hup c (h p o hp c hc)
  | some ox =>
    rw [hx] at hp; by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      exact hup c (h p ox hx c hc)
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact hup c (h p o hp c hc)

private theorem lkHeapMpzWf_decSharedAt_u {H : LkHeapMap} (h : LkHeapMpzWf H) (x : BitVec 64) :
    LkHeapMpzWf (H.decSharedAt x) := by
  intro p o a s d ls c hp hpay; unfold LkHeapMap.decSharedAt at hp
  cases hx : H x with
  | none => rw [hx] at hp; exact h p o a s d ls c hp hpay
  | some ox =>
    rw [hx] at hp; by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      exact h p ox a s d ls c hx hpay
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact h p o a s d ls c hp hpay

private theorem lkHeapMpzBoundWf_decSharedAt_u {H : LkHeapMap} (h : LkHeapMpzBoundWf H)
    (x : BitVec 64) : LkHeapMpzBoundWf (H.decSharedAt x) := by
  intro p o a s d ls c hp hpay; unfold LkHeapMap.decSharedAt at hp
  cases hx : H x with
  | none => rw [hx] at hp; exact h p o a s d ls c hp hpay
  | some ox =>
    rw [hx] at hp; by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      exact h p ox a s d ls c hx hpay
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact h p o a s d ls c hp hpay

private theorem liveExprIn_hdr_tag_u {H : LkHeapMap} {e : BitVec 64} {eE : LkExpr}
    (he : LiveExprIn H e eE) :
    ∃ o : LkHeapObj, H e = some o ∧ o.hdr.tag.toNat = (lkExprTag eE).toNat := by
  have ext : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty e tag objs sc →
      ∃ o, H e = some o ∧ o.hdr.tag.toNat = tag := fun hc => by
    rcases hc with ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
    · exact ⟨o, ho, ht⟩
    · cases hp
  cases eE with
  | bvar _ => rcases he with ⟨_, hc, _, _⟩; exact ext hc
  | fvar _ | mvar _ | lit _ => rcases he with ⟨_, hc, _⟩; exact ext hc
  | sort _ => rcases he with ⟨_, hc, _, _⟩; exact ext hc
  | const _ _ => rcases he with ⟨_, _, hc, _, _, _⟩; exact ext hc
  | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _, _⟩; exact ext hc
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact ext hc
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact ext hc

private theorem ctor1_u64_wf_cs_u (c0 val : BitVec 64) (tag : Nat) (htag : tag ≤ lkMaxCtorTag)
    {cap : Nat} (h24 : 24 ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag 1 8, cap := cap, pay := .ctor [c0] (scalarToBytes i64 val) }
    eo.pay.Wf eo.hdr eo.cap ∧ LkObjCsSzWf eo ∧ eo.hdr.rc ≠ 0#32 ∧
      eo.hdr.tag.toNat = tag ∧ eo.hdr.other.toNat = 1 := by
  dsimp only
  have hlt256 : tag < 256 := Nat.lt_of_le_of_lt htag (by decide)
  have hlen8 : (scalarToBytes i64 val).length = 8 := scalarToBytes_length i64 val
  have htagN : (lkMkCtorHdr tag 1 8).tag.toNat = tag := by
    unfold lkMkCtorHdr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
  have hothN : (lkMkCtorHdr tag 1 8).other.toNat = 1 := by unfold lkMkCtorHdr; rfl
  have hcsN : (lkMkCtorHdr tag 1 8).csSz.toNat = 24 := by unfold lkMkCtorHdr; rfl
  have hrcNe : (lkMkCtorHdr tag 1 8).rc ≠ 0#32 := by
    unfold lkMkCtorHdr; exact (by decide : (1#32 : BitVec 32) ≠ 0#32)
  refine ⟨⟨by rw [htagN]; exact htag, by simp [hothN],
      by unfold lkMaxCtorNumObjs; simp only [List.length_singleton]; decide,
      by rw [List.length_singleton, hlen8]; omega,
      hcap⟩,
    fun objs sc hpay => by cases hpay; simp [hcsN, hlen8]; exact h24,
    hrcNe, htagN, hothN⟩

private theorem lkExprSortData_eq_u {uE : LkLevel} (hb : uE.DepthBounded) :
    lkExprSortData uE.data = (LkExpr.sort uE).data := by
  have hi := lkLevel_data_invariant uE hb
  dsimp only [lkExprSortData, LkExpr.data]
  rw [hi.1, hi.2.1]; cases uE.structHasMVar <;> cases uE.structHasParam <;> rfl

private theorem ctor1_u64_pay_atPtr_u (p c0 val : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0] (scalarToBytes i64 val)).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) val ⋆ region (p + 24#64) (cap - 24)) := by
  funext m
  have hlen8 : (scalarToBytes i64 val).length = 8 := scalarToBytes_length i64 val
  have hbytes : bytes (p + 16#64) (scalarToBytes i64 val) = cell64 (p + 16#64) val := rfl
  simp only [LkObjPayload.atPtr, array64, List.length_singleton, hlen8]
  rw [show p + BitVec.ofNat 64 (8 + 1 * 8) = p + 16#64 from rfl,
    show p + BitVec.ofNat 64 (8 + 1 * 8 + 8) = p + 24#64 from rfl, hbytes, sep_emp]

private theorem extract_binder_info_cell_u {H : LkHeapMap} {rt e np tp bp : BitVec 64}
    {o : LkHeapObj} {d : BitVec 64} {bi : LkBinderInfo} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (ho : H e = some o)
    (hpay : o.pay = .ctor [np, tp, bp] (scalarToBytes i64 d ++ [bi.toU8.toNat.toUInt8])) :
    ∃ R, (LeanObjHdr.bytesRep.atPtr e o.hdr ⋆ cell (t := i8) (e + 40#64) bi.toU8 ⋆ R) m := by
  obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
  dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj; dsimp only [LkObjPayload.atPtr] at hobj
  have hlen8 : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 _
  have h1 := eq_append_At (e + 32#64) (scalarToBytes i64 d) [bi.toU8.toNat.toUInt8]
    (by rw [hlen8]; exact (by decide : 8 + 1 ≤ 2 ^ 64))
  have hcell8 : bytes (e + 40#64) [bi.toU8.toNat.toUInt8] = cell (t := i8) (e + 40#64) bi.toU8 := by
    funext mx
    have hb := bi.toU8.isLt
    have htb : Int.toBytes 1 bi.toU8.toInt = [bi.toU8.toNat.toUInt8] := by
      change [UInt8.ofNat (bi.toU8.toInt % 256).toNat] = [UInt8.ofNat bi.toU8.toNat]
      congr 2; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    change (bytes (e + 40#64) [bi.toU8.toNat.toUInt8] mx) =
      (Eq ((Int.toBytes 1 bi.toU8.toInt).At (e + 40#64)) mx)
    rw [htb]; rfl
  rw [show e + BitVec.ofNat 64 (8 + [np, tp, bp].length * 8) = e + 32#64 from rfl,
    show bytes (e + 32#64) (scalarToBytes i64 d ++ [bi.toU8.toNat.toUInt8]) =
      (bytes (e + 32#64) (scalarToBytes i64 d) ⋆
       bytes (e + 32#64 + BitVec.ofNat 64 (scalarToBytes i64 d).length) [bi.toU8.toNat.toUInt8])
      from h1,
    hlen8, show e + 32#64 + 8#64 = e + 40#64 by rw [BitVec.add_assoc]; rfl, hcell8] at hobj
  exact ⟨_, by fperm hobj⟩

private theorem lkLiveObjAt_eq_H (H : LkHeapMap) (p : BitVec 64) :
    LkLiveObjAt H p ↔ LkLiveObjAtH H p := Iff.rfl

private theorem lkHeapWf_insert_fresh {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hwf : LkHeapWf H) (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false) :
    LkHeapWf (H.insert p eo) := fun q o hq => by
  by_cases hqp : q = p
  · subst hqp; exact ⟨hp0, hns⟩
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q o hq

private theorem lkHeapNoDanglingH_insert_fresh {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hnd : LkHeapNoDanglingH H) (hfresh : H p = none)
    (hch : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c) :
    LkHeapNoDanglingH (H.insert p eo) := by
  have hle := lkHeapLe_of_alloc (obj := eo) hfresh
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      let ⟨o', ho', _⟩ := hle q o trivial ho; Or.inr (Or.inr ⟨o', ho'⟩)
  intro q o hq c hc
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
    exact hup c (hch c hc)
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hup c (hnd q o hq c hc)

private theorem lkHeapMpzWf_insert_nonMpz {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hmpz : LkHeapMpzWf H) (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c) :
    LkHeapMpzWf (H.insert p eo) := fun q o a s d ls c hq hpay => by
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
    exact absurd hpay (hnm a s d ls c)
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpz q o a s d ls c hq hpay

private theorem lkHeapMpzBoundWf_insert_nonMpz {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hmpzB : LkHeapMpzBoundWf H) (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c) :
    LkHeapMpzBoundWf (H.insert p eo) := fun q o a s d ls c hq hpay => by
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
    exact absurd hpay (hnm a s d ls c)
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpzB q o a s d ls c hq hpay

private theorem lkObjCsSzWf_insert_fresh {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o) (heo : LkObjCsSzWf eo) :
    ∀ q o, (H.insert p eo) q = some o → LkObjCsSzWf o := fun q o hq => by
  by_cases hqp : q = p
  · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
    exact heo
  · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hcs q o hq

public section

/-! ## 1. Unified Operational Primitives on `SfUnifiedTcInvAt` -/

/-- Framing witness for `allocMapUnion cs.bufLive A` against `cs.mem st ⋆ F` and rest of state. -/
theorem sfu_extFramed {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {fvSt H A F lps}
    {cs : SfTcCaches} {R_pin : BitVec 64 → Nat} {G : Mem 64 → Prop}
    (hFr : LkExtFramed A F)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs) :
    LkExtFramed (allocMapUnion cs.bufLive A) (G ⋆ cs.mem cfg.base.st ⋆ F) := by
  have h1 := lkExtFramed_union (sfUnifiedCachesWf_extFramed (st := cfg.base.st) hcs) hFr
  have h2 := lkExtFramed_sep_right (P := G) h1
  intro p c hp m hm
  exact h2 p c hp m (by fperm hm)

/-- Extract `lkHeapObjsMem H addrs` and object payload WF directly from `SfUnifiedTcInvAt`. -/
theorem sfu_objs_mem {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    ∃ (addrs : List (BitVec 64)) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
      (∀ p o, H p = some o → o.pay.Wf o.hdr o.cap) ∧ (lkHeapObjsMem H addrs ⋆ F0) m := by
  rcases hm with ⟨_, dyn, cs, R_pin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  exact lkTwoZoneExt_objs_mem (by fperm hmem)

/-- Split `MultiHeapInv cfg.base.rt regs live ⋆ Eq mR` out of `SfUnifiedTcInvAt` for read-only
`MultiHeap`-allocating Core specs (`lk_expr_eqv`, `lk_level_eq`, `lk_level_normalizes_to_zero`),
with exact repack after any `SameRegionsGeom regs regs'` step! -/
theorem sfu_split_multiHeap {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (addrs : List (BitVec 64))
      (mR : Mem 64) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
      (∀ p o, H p = some o → o.pay.Wf o.hdr o.cap) ∧
      (MultiHeapInv cfg.base.rt regs live ⋆ Eq mR) m ∧
      (lkHeapObjsMem H addrs ⋆ F0) mR ∧
      (∀ regs' m', (MultiHeapInv cfg.base.rt regs' live ⋆ Eq mR) m' →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m') := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let Rest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.2.2
  have h1 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.2.1) ⋆ Rest) m := by dsimp only [Rest]; fperm hmem
  rcases sep_pure_l.mp h1 with ⟨_, h1'⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm h1' :
    (LkZoneCoreInv cfg.base.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive Fr.2.1) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ Rest)) m)
  let F0 : Mem 64 → Prop :=
    lkRtMetaMem cfg.base.rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ Rest
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW; dsimp only [F0]; fperm hmW :
    (MultiHeapInv cfg.base.rt w.regs w.live ⋆ (lkHeapObjsMem H w.addrs ⋆ F0)) m)
  refine ⟨w.regs, w.live, w.addrs, mR, F0, w.nd, w.domH,
    fun p o hp => (w.objWf p o (Or.inl hp)).2.2.2.2.2.1,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR, fun regs' m' hm' => ?_⟩
  have h2 := sep_mono_r (fun _ hx => hx ▸ hmR) hm'
  let w' : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
      (allocMapUnion cs.bufLive Fr.2.1) 0 := { w with regs := regs' }
  have hcore := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆ Rest)
    (by dsimp only [LkZoneCoreData.mem, w', F0] at h2 ⊢; fperm h2)
  have htz : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.2.1) ⋆ Rest) m' :=
    sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
  exact ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, by dsimp only [Rest] at htz; fperm htz⟩

/-- Monotonic weakening of caller RC multiset `R2 ≤ R1` inside `SfUnifiedTcInvAt`. -/
theorem sfu_weaken_R {InBound bud env oc lkenv v okV cfg Ψ fvSt H R1 R2 A F Δ lps k m}
    (hle : ∀ p, R2 p ≤ R1 p)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R1, A, F) Δ lps k m) :
    SfUnifiedTcInvAt cfg Ψ fvSt H (R2, A, F) Δ lps k m := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let R_pin' : BitVec 64 → Nat := fun p => R_pin p + (R1 p - R2 p)
  have hsum :
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin' p) + rcFull cfg.R_env R2 p) =
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + rcFull cfg.R_env R1 p) := by
    funext p; dsimp only [R_pin', rcFull]; have := hle p; omega
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin' q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id (heapReach_mono_root (fun q hq => by
      unfold rcSupp R_pin' at *; dsimp only at *; omega) dyn.lpP)
  exact ⟨hFr, dyn, cs, R_pin', hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0,
    hsum ▸ hrc, hsum ▸ hRlive, sfUnifiedCachesWf_mono_Rpin (fun p => Nat.le_add_right _ _) hcs,
    hfl, hcompat, hndV, hch, hlp, hrlp', hmem⟩

/-- Repack `SfUnifiedTcInvAt` across any monotonic heap extension `H ⊆_heap H'` with updated `R'`
and `LkRcInv`. -/
theorem sfu_repack_mono {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H H' R' A F Δ lps k}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat} {m' : Mem 64}
    (hFr : LkExtFramed A F) (hdisjA : ∀ p, cs.bufLive p = none ∨ A p = none)
    (hle : H ⊆_heap H') (hwfH' : LkHeapWf H') (hndH' : LkHeapNoDanglingH H')
    (htc' : LkHeapTcWf cfg.base.M H') (hmpz' : LkHeapMpzWf H') (hmpzB' : LkHeapMpzBoundWf H')
    (hcs0' : ∀ p o, H' p = some o → LkObjCsSzWf o)
    (hndH : LkHeapNoDanglingH H)
    (hRlive : ∀ p, rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env R' q) p → LkLiveObjAtH H' p)
    (hR0live : ∀ p, rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
      cfg.R_env q) p → LkLiveObjAtH H p)
    (hrc' : LkRcInv H' (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
      rcFull cfg.R_env R' p))
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs)
    (hfl : dyn.fl.toNat ≤ k)
    (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP)
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m') :
    SfUnifiedTcInvAt cfg Ψ fvSt H' (R', A, F) Δ lps k m' := by
  have hcs' : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H' R_pin cs :=
    sfUnifiedCachesWf_mono_on hndH
      (fun p hp => hR0live p (by unfold rcSupp at hp ⊢; dsimp only at hp ⊢; omega))
      hle.to_on hcs
  have hch' : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H' dyn.head Δ.entries :=
    liveVLCtxChainWfCastB_mono_on hle (heapClosed_true H) trivial hch
  have hlp' : LiveLpsIn H' dyn.lpP lps := liveLpsIn_mono hle hlp
  have hfpPinEnv : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hndH fun p hp =>
      hR0live p (by unfold rcSupp at hp ⊢; dsimp only at hp ⊢; omega)
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      heapReach_of_heapLeOn hfpPinEnv hle.to_on (fun _ hp => TwoZoneReach.root hp) dyn.lpP hhr
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun p hp => hR0live p (by unfold rcSupp at hp ⊢; dsimp only at hp ⊢; omega)) hle.to_on hx)
      (by fperm hm')
  exact ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH', hndH', htc', hmpz', hmpzB', hcs0', hrc', hRlive,
    hcs', hfl, hcompat, hndV, hch', hlp', hrlp', by fperm hmEnv⟩

/-- Repack `SfUnifiedTcInvAt` across any freeing `LkRcDropPost H R_tot H'` transition
(preserving all caches, lctx, lparams, and env via `LkHeapLeOn (HeapReach H (rcSupp R_tot))`)! -/
theorem sfu_repack_dropPost {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H H' R A F Δ lps k}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat} {m' : Mem 64}
    (hFr : LkExtFramed A F) (hdisjA : ∀ p, cs.bufLive p = none ∨ A p = none)
    (hndH : LkHeapNoDanglingH H) (htc : LkHeapTcWf cfg.base.M H)
    (hmpz : LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hcs0 : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hRlive : ∀ p, rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env R q) p → LkLiveObjAtH H p)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs)
    (hfl : dyn.fl.toNat ≤ k)
    (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP)
    (hPost : LkRcDropPost H
      (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) + rcFull cfg.R_env R q) H')
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m') :
    LkHeapLeOn (sfRcReach cfg H R) H H' ∧ SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' := by
  let R_tot : BitVec 64 → Nat :=
    fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) + rcFull cfg.R_env R q
  obtain ⟨hwf', hnd', hrc', hsub', hleTot⟩ := hPost
  have hleRc : LkHeapLeOn (sfRcReach cfg H R) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega) hleTot
  have hRlive' : ∀ p, rcSupp R_tot p → LkLiveObjAtH H' p := fun p hp =>
    (hRlive p hp).elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      let ⟨o', ho', _⟩ := hleTot p o (TwoZoneReach.root hp) ho; Or.inr (Or.inr ⟨o', ho'⟩)
  have hleCs : LkHeapLeOn (HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; omega) hleTot
  have hcs' := sfUnifiedCachesWf_mono_on hndH
    (fun q hq => hRlive q (by unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; omega)) hleCs hcs
  have hheadR : HeapReach H (rcSupp R_tot) dyn.head :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_tot]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hch' := liveVLCtxChainWfCastB_mono_on hleTot (heapClosed_reach H _) hheadR hch
  have hlePinEnv : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; unfold rcFull; omega) hleTot
  have hfpPinEnv : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hndH fun q hq =>
      hRlive q (by unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; unfold rcFull; omega)
  have hlp' : LiveLpsIn H' dyn.lpP lps := by
    rcases hrlp with h1 | hhr
    · cases lps with
      | nil => exact hlp
      | cons _ _ => rcases hlp with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact liveLpsIn_mono_on hlePinEnv (heapClosed_reach H _) hhr hlp
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      heapReach_of_heapLeOn hfpPinEnv hlePinEnv (fun _ hp => TwoZoneReach.root hp) dyn.lpP hhr
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot]; unfold rcFull; omega) hleTot
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun q hq => hRlive q (by unfold rcSupp at hq ⊢; dsimp only [R_tot]; unfold rcFull; omega))
      hleEnv hx) (by fperm hm')
  exact ⟨hleRc, hFr, dyn, cs, R_pin, hdisjA, hwf', hnd', lkHeapTcWf_of_sub htc hnd' hsub',
    lkHeapMpzWf_of_sub hmpz hsub', lkHeapMpzBoundWf_of_sub hmpzB hsub',
    lkObjCsSzWf_of_sub hcs0 hsub', hrc', hRlive', hcs', hfl, hcompat, hndV, hch', hlp', hrlp',
    by fperm hmEnv⟩

/-- Exact `lk_inc` spec transition on `SfUnifiedTcInvAt`: `(R, A, F) → (rcAdd1 R o, A, F)` with
`H ⊆_heap H.incAtN o 1`! -/
theorem sfu_lk_inc_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k o m}
    {Q : Post []} {X : XPost}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (ho : LkLiveObjAtH H o)
    (hQ : ∀ m', H ⊆_heap H.incAtN o 1 →
      SfUnifiedTcInvAt cfg Ψ fvSt (H.incAtN o 1) (rcAdd1 R o, A, F) Δ lps k m' → Q () m') :
    lkIncSpec (o, ()) m Q X := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  have hle := lkHeapLe_of_incAtN H o 1
  have hsum :
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env (rcAdd1 R o) p) =
      rcAdd1 (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env R p) o := by
    funext p; simp only [rcFull, rcAdd1]; omega
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN o 1) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hRlive' : ∀ p, rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env (rcAdd1 R o) q) p → LkLiveObjAtH (H.incAtN o 1) p := fun p hp => by
    rw [hsum] at hp; unfold rcSupp rcAdd1 at hp
    by_cases hpo : p = o
    · subst hpo; exact hup p ho
    · rw [ite_eq_right hpo, Nat.add_zero] at hp; exact hup p (hRlive p hp)
  refine lkTwoZoneExt_inc_step (by fperm hmem) ho fun m' hm' => hQ m' hle ?_
  exact sfu_repack_mono hFr hdisjA hle (lkHeapWf_incAtN_u hwfH o)
    (lkHeapNoDanglingH_incAtN_u hndH o) (lkHeapTcWf_incAtN htc o 1)
    (lkHeapMpzWf_incAtN_u hmpz o) (lkHeapMpzBoundWf_incAtN_u hmpzB o)
    (lkObjCsSzWf_incAtN hcs0 o 1) hndH hRlive'
    (fun q hq => hRlive q (by unfold rcSupp rcFull at *; dsimp only at *; omega))
    (hsum ▸ lkRcInv_inc hrc o) hcs hfl hcompat hndV hch hlp hrlp (by fperm hm')

/-- **Unconditional OOM-Safe Exact `lk_dec` Spec Transition (`sfu_lk_dec_spec`)**:
Drops ANY caller-owned pointer `o` from `(rcAdd1 R o, A, F)` → `(R, A, F)` via `lkDecExtCoreSpec`
(`lk_dec_ext_uncond_wp`) + `lkRcAcc_drop_oom_safe`, preserving `LkHeapLeOn (sfRcReach cfg H R)`
with **ZERO `LkDecDropSafe`, ZERO `delCap`, ZERO `SfMapEvictSafe`!** -/
theorem sfu_lk_dec_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k o m}
    {Q : Post [i32]} {X : XPost}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (rcAdd1 R o, A, F) Δ lps k m)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q (r, ()) m') :
    lkDecExtCoreSpec (cfg.base.rt, o, ()) m Q X := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let R_tot : BitVec 64 → Nat :=
    fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) + rcFull cfg.R_env R q
  have hsum :
      (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env (rcAdd1 R o) q) = rcAdd1 R_tot o := by
    funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
  rw [hsum] at hrc hRlive
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  have hmTZ : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      Frest) m := by dsimp only [Frest]; fperm hmem
  have hRtotLive : ∀ p, rcSupp R_tot p → LkLiveObjAtH H p := fun p hp =>
    hRlive p (rcSupp_sub_add1 R_tot o p hp)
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
    exact hQ 0#32 H m' (LkHeapLeOn.refl _ H)
      ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0,
        lkRcInv_weaken_R (rc_le_add1 R_tot o) hrc, hRtotLive,
        hcs, hfl, hcompat, hndV, hch, hlp, hrlp, by dsimp only [Frest] at hm'; fperm hm'⟩
  · have hoLive : LkLiveObjAtH H o := hRlive o (rcAdd1_self_pos R_tot o)
    obtain ⟨eo, heo⟩ : ∃ eo, H o = some eo := by
      rcases hoLive with rfl | hsc | h
      · exact absurd (Or.inl rfl) hskip
      · exact absurd (Or.inr hsc) hskip
      · exact h
    obtain ⟨addrs, hacc⟩ := hrc
    by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
    · have hdrop := lkRcAcc_drop_oom_safe hwfH hndH hacc heo hlast
      refine lkTwoZoneExt_dec_free_step hExtFr hmTZ heo hlast hdrop fun H' m' hPost hm' => ?_
      obtain ⟨hleRc, hInv'⟩ := sfu_repack_dropPost hFr hdisjA hndH htc hmpz hmpzB hcs0 hRtotLive
        hcs hfl hcompat hndV hch hlp hrlp hPost (by dsimp only [Frest] at hm'; fperm hm')
      exact hQ 1#32 H' m' hleRc hInv'
    · have hnf : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      have hle := lkHeapLe_of_decSharedAt H o
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt o) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      refine lkTwoZoneExt_dec_nonfree_step hExtFr hmTZ (Or.inr (Or.inr ⟨eo, heo, hnf⟩))
        fun m' hm' => ?_
      exact hQ 0#32 (H.decSharedAt o) m' hle.to_on
        (sfu_repack_mono hFr hdisjA hle (lkHeapWf_decSharedAt_u hwfH o)
          (lkHeapNoDanglingH_decSharedAt_u hndH o) (lkHeapTcWf_decSharedAt htc o)
          (lkHeapMpzWf_decSharedAt_u hmpz o) (lkHeapMpzBoundWf_decSharedAt_u hmpzB o)
          (lkObjCsSzWf_decSharedAt hcs0 o) hndH (fun q hq => hup q (hRtotLive q hq))
          (fun q hq => hRtotLive q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; unfold rcFull; omega))
          ⟨addrs, lkRcAcc_dec_shared hacc heo hnf⟩ hcs hfl hcompat hndV hch hlp hrlp
          (by dsimp only [Frest] at hm'; fperm hm'))

/-! ## 2. All `15` `Runtime`/`Core` Externs of `TcLowerCicInvH` -/

/-- Extern 1 (`inc_ok`): real compiled `lk_inc` advances `(R, A, F) → (rcAdd1 R o, A, F)`. -/
theorem sfu_inc_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k o m} {Q : Post []}
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (ho : LkLiveObjAtH H o)
    (hQ : ∀ H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (rcAdd1 R o, A, F) Δ lps k m' → Q () m') :
    Γ "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False) :=
  hInc _ _ _ _ (sfu_lk_inc_spec hm ho fun m' hle hm' => hQ _ m' hle hm')

/-- Extern 2 (`dec_scalar_ok`): real compiled `lk_dec` on tagged scalar `1#64` is a no-op. -/
theorem sfu_dec_scalar_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env} {fvSt H Fr Δ lps k m}
    {Q : Post [i32]} (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → Q r m') :
    Γ "lk_dec" t2 [i32] (cfg.base.rt, 1#64, ()) m Q (fun _ _ _ _ => False) := by
  apply hDec; left; right
  dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
  exact hQ (0#32, ()) m hm

/-- Extern 3 (`dec_drop_ok`): unconditional OOM-safe real compiled `lk_dec` via `LkRcAcc`
(`(rcAdd1 R o, A, F) → (R, A, F)`, ZERO `LkDecDropSafe`, ZERO `delCap`, ZERO `SfMapEvictSafe`!). -/
theorem sfu_dec_drop_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env} {fvSt H R A F Δ lps k o m}
    {Q : Post [i32]} (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (rcAdd1 R o, A, F) Δ lps k m)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q (r, ()) m') :
    Γ "lk_dec" t2 [i32] (cfg.base.rt, o, ()) m Q (fun _ _ _ _ => False) :=
  hDec _ _ _ _ (sfu_lk_dec_spec hm hQ)

/-- Extern 4 (`hasLooseBvars_ok`): real compiled `lk_expr_has_loose_bvars` discharges `lkExprLC`. -/
theorem sfu_hasLooseBvars_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e eE m}
    {Q : Post [i32]} (hSpec : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r = 0#32 → lkDataLooseBVarRange eE.data = 0) → Q (r, ()) m') :
    Γ "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkExprHasLooseBVarsSpec, lkExprDataSpec]
  obtain ⟨hdr, R, hmR⟩ := lkLiveHeapInv_extract_expr_data hm.to_liveHeapInv he
  refine ⟨hdr, eE.data, R, hmR, hQ _ m hm fun hr0 => ?_⟩
  by_cases hz : lkDataLooseBVarRange eE.data = 0
  · exact hz
  · rw [ite_eq_left hz] at hr0; cases hr0

/-- Extern 5 (`hasFvar_ok`): real compiled `lk_expr_has_fvar`. -/
theorem sfu_hasFvar_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e eE m}
    {Q : Post [i32]} (hSpec : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      r = (if lkDataHasFVar eE.data then 1#32 else 0#32) → Q (r, ()) m') :
    Γ "lk_expr_has_fvar" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkExprHasFVarSpec, lkExprDataSpec]
  obtain ⟨hdr, R, hmR⟩ := lkLiveHeapInv_extract_expr_data hm.to_liveHeapInv he
  exact ⟨hdr, eE.data, R, hmR, hQ _ m hm rfl⟩

/-- Extern 6 (`natSizeInBytes_ok`): real compiled `lk_nat_size_in_bytes`. -/
theorem sfu_natSizeInBytes_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k n nV m}
    {Q : Post t1} (hSpec : Γ.Has "lk_nat_size_in_bytes" lkNatSizeInBytesSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hn : LiveNatIn H n nV)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      r = lkNatSizeInBytes nV → Q (r, ()) m') :
    Γ "lk_nat_size_in_bytes" t1 t1 (n, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkNatSizeInBytesSpec]
  have htc : LkHeapTcWf cfg.base.M H := by
    rcases hm with ⟨_, _, _, _, _, _, _, htc, _⟩; exact htc
  obtain ⟨R, hR⟩ := lkLiveHeapInv_to_natMem hm.to_liveHeapInv htc.1 hn
  exact ⟨nV, R, hR, hQ (lkNatSizeInBytes nV) m hm rfl⟩

/-- Extern 7 (`getAppFn_ok`): real compiled `lk_expr_get_app_fn`. -/
theorem sfu_getAppFn_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e eE m}
    {Q : Post t1} (hSpec : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      LiveExprIn H r (lkExprAppHead eE) → Q (r, ()) m') :
    Γ "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkExprGetAppFnSpec]
  obtain ⟨hd, hSp, hHd⟩ := lkLiveHeapInv_to_appSpineMem hm.to_liveHeapInv he
  exact ⟨hd, lkExprAppNumArgs eE, hSp, hQ hd m hm hHd⟩

/-- Extern 8 (`tag_ok` on `LiveExprIn`): real compiled `lk_obj_tag` across all `12` ctors. -/
theorem sfu_tag_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e eE m}
    {Q : Post [i32]} (hSpec : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ t m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (t = 3#32 → ∃ uE, eE = .sort uE) →
      (t = 10#32 → ∃ md ch, eE = .mdata md ch) →
      (t = 6#32 → ∃ nm dom b bi, eE = .lam nm dom b bi) →
      (t = 7#32 → ∃ nm dom b bi, eE = .forallE nm dom b bi) →
      (t = 8#32 → ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
      (t = 5#32 → ∃ f a, eE = .app f a) →
      (t = 11#32 → ∃ sn idx pe, eE = .proj sn idx pe) →
      (t = 4#32 → ∃ nm us, eE = .const nm us) →
      (t = 1#32 → ∃ id, eE = .fvar id) →
      (t = 9#32 → ∃ l, eE = .lit l) →
      ((t = 0#32 ∨ t = 3#32 ∨ t = 2#32 ∨ t = 7#32 ∨ t = 4#32 ∨ t = 6#32 ∨
        t = 9#32 ∨ t = 10#32 ∨ t = 1#32 ∨ t = 11#32 ∨ t = 5#32) ∨
        ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
      Q (t, ()) m') :
    Γ "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkObjTagSpec]
  rw [ite_eq_right (by simp [(UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).2.1])]
  obtain ⟨o, ho, ht⟩ := liveExprIn_hdr_tag_u he
  obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_hdr hm.to_liveHeapInv ho
  have toN : ∀ {n : Nat}, n < 256 → o.hdr.tag.setWidth 32 = BitVec.ofNat 32 n →
      (lkExprTag eE).toNat = n := fun hn heq => ht ▸ (bv8_sw32_eq_ofNat_iff_u o.hdr.tag hn).mp heq
  refine ⟨o.hdr, R, hR, hQ (o.hdr.tag.setWidth 32) m hm
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, _, _, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, _, _, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, _, _, _, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, _, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, rfl⟩)
    (by
      cases eE with
      | letE nm ty val b nd => exact Or.inr ⟨nm, ty, val, b, nd, rfl⟩
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | forallE _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        exact Or.inl (bv8_sw32_disj11_u (by simp [ht, lkExprTag])))⟩

/-- Extern 9 (`tag_lit_ok` on `LiveLitIn`): real compiled `lk_obj_tag` for `Nat`/`String` lits. -/
theorem sfu_tag_lit_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k l lE m}
    {Q : Post [i32]} (hSpec : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hl : LiveLitIn H l lE)
    (hQ : ∀ t m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (t = 0#32 → ∃ n, lE = .natVal n) → (t = 1#32 → ∃ s, lE = .strVal s) → Q (t, ()) m') :
    Γ "lk_obj_tag" t1 [i32] (l, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkObjTagSpec]
  cases lE with
  | natVal n =>
    rcases hl with ⟨_, ⟨_, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · rw [ite_eq_right (by simp [hns])]
      obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_hdr hm.to_liveHeapInv ho
      have h0 : o.hdr.tag.setWidth 32 = 0#32 :=
        (bv8_sw32_eq_ofNat_iff_u o.hdr.tag (by decide)).mpr ht
      exact ⟨o.hdr, R, hR, hQ _ m hm (fun _ => ⟨n, rfl⟩) (fun h => by rw [h0] at h; cases h)⟩
    · cases hp
  | strVal s =>
    rcases hl with ⟨_, ⟨_, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · rw [ite_eq_right (by simp [hns])]
      obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_hdr hm.to_liveHeapInv ho
      have h1 : o.hdr.tag.setWidth 32 = 1#32 :=
        (bv8_sw32_eq_ofNat_iff_u o.hdr.tag (by decide)).mpr ht
      exact ⟨o.hdr, R, hR, hQ _ m hm (fun h => by rw [h1] at h; cases h) (fun _ => ⟨s, rfl⟩)⟩
    · cases hp

/-- Extern 10 (`ctorGet_ok` on `LiveExprIn`): real compiled `lk_ctor_get` across all `12` fields
with exact `HeapClosed H S → S o → S val` child closure! -/
theorem sfu_ctorGet_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k o eE idx m}
    {Q : Post t1} (hSpec : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H o eE) (hidx : idx.toNat < lkExprNumObjFields eE)
    (hQ : ∀ val m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (∀ {S}, HeapClosed H S → S o → S val) →
      (idx = 0#32 → ∀ uE, eE = .sort uE → LiveLevelIn H val uE) →
      (idx = 0#32 → ∀ l, eE = .lit l → LiveLitIn H val l) →
      (idx = 1#32 → ∀ md ch, eE = .mdata md ch → LiveExprIn H val ch) →
      (idx = 0#32 → ∀ f a, eE = .app f a → LiveExprIn H val f) →
      (idx = 1#32 → ∀ f a, eE = .app f a → LiveExprIn H val a) →
      (idx = 1#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val b) →
      (idx = 2#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val ve) →
      (idx = 3#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val b) →
      (idx = 0#32 → ∀ sn i pe, eE = .proj sn i pe → LiveNameIn H val sn) →
      (idx = 1#32 → ∀ sn i pe, eE = .proj sn i pe → LiveNatIn H val i) →
      (idx = 2#32 → ∀ sn i pe, eE = .proj sn i pe → LiveExprIn H val pe) →
      Q (val, ()) m') :
    Γ "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False) := by
  have hctor : ∃ tag objs sc, LkTwoZoneCtor H LkPersistMap.empty o tag objs sc ∧
      objs.length = lkExprNumObjFields eE := by
    cases eE <;>
      first
      | (rcases he with ⟨_, hc, _⟩; exact ⟨_, _, _, hc, rfl⟩)
      | (rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, _, hc, rfl⟩)
      | (rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, _, hc, rfl⟩)
      | (rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, _, hc, rfl⟩)
  obtain ⟨tag, objs, sc, hc, hlen⟩ := hctor
  have hi : idx.toNat < objs.length := hlen ▸ hidx
  have hinv := hm.to_liveHeapInv
  rcases hc with ⟨h0, hns, ⟨obj, hobj, htag, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · have hwfH := hm.to_heapWf
    obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_ctor_field hinv hobj hpay hi
    have hclVal : ∀ {S}, HeapClosed H S → S o → S (objs[idx.toNat]'hi) := fun hcl hSo =>
      hcl o _ hSo (Or.inl ⟨tag, objs, sc, ⟨h0, hns, Or.inl ⟨obj, hobj, htag, hoth, hpay⟩⟩,
        List.getElem_mem hi⟩)
    have hgetDet : ∀ {t' objs' sc'}, LkTwoZoneCtor H LkPersistMap.empty o t' objs' sc' →
        objs' = objs := fun hc' => by
      rcases hc' with ⟨_, _, ⟨obj', hobj', _, _, hpay'⟩ | ⟨_, hp', _⟩⟩
      · rw [hobj] at hobj'; injection hobj' with hEq; subst hEq
        rw [hpay] at hpay'; injection hpay' with hO _; exact hO.symm
      · cases hp'
    apply hSpec; dsimp only [lkCtorGetSpec]
    refine ⟨objs[idx.toNat]'hi, R, hR, hQ _ m hm hclVal
      (fun hi0 uE hE => by
        subst hE; rcases he with ⟨up, hc', hu, _⟩
        have hEq := hgetDet hc'; subst hEq; subst hi0; exact hu)
      (fun hi0 l hE => by
        subst hE; rcases he with ⟨lp, hc', hl⟩
        have hEq := hgetDet hc'; subst hEq; subst hi0; exact hl)
      (fun hi1 md ch hE => by
        subst hE; rcases he with ⟨mp, cp, hc', _, hch⟩
        have hEq := hgetDet hc'; subst hEq; subst hi1; exact hch)
      (fun hi0 f a hE => by
        subst hE; rcases he with ⟨fp, ap, hc', hf, _⟩
        have hEq := hgetDet hc'; subst hEq; subst hi0; exact hf)
      (fun hi1 f a hE => by
        subst hE; rcases he with ⟨fp, ap, hc', _, ha⟩
        have hEq := hgetDet hc'; subst hEq; subst hi1; exact ha)
      (fun hi1 nm d b bi hE => by
        subst hE; rcases he with ⟨np, dp, bp, hc', _, hd, _⟩
        have hEq := hgetDet hc'; subst hEq; subst hi1; exact hd)
      (fun hi2 nm d b bi hE => by
        subst hE; rcases he with ⟨np, dp, bp, hc', _, _, hb⟩
        have hEq := hgetDet hc'; subst hEq; subst hi2; exact hb)
      (fun hi2 nm ty ve b nd hE => by
        subst hE; rcases he with ⟨np, tp, vp, bp, hc', _, _, hve, _⟩
        have hEq := hgetDet hc'; subst hEq; subst hi2; exact hve)
      (fun hi3 nm ty ve b nd hE => by
        subst hE; rcases he with ⟨np, tp, vp, bp, hc', _, _, _, hb⟩
        have hEq := hgetDet hc'; subst hEq; subst hi3; exact hb)
      (fun hi0 sn i pe hE => by
        subst hE; rcases he with ⟨sp, ip, ep, hc', hsn, _, _⟩
        have hEq := hgetDet hc'; subst hEq; subst hi0; exact hsn)
      (fun hi1 sn i pe hE => by
        subst hE; rcases he with ⟨sp, ip, ep, hc', _, hi', _⟩
        have hEq := hgetDet hc'; subst hEq; subst hi1; exact hi')
      (fun hi2 sn i pe hE => by
        subst hE; rcases he with ⟨sp, ip, ep, hc', _, _, hpe⟩
        have hEq := hgetDet hc'; subst hEq; subst hi2; exact hpe)⟩
  · cases hp

/-- Extern 11 (`ctorGet_litNat_ok`): real compiled `lk_ctor_get(l, 0)` on `LiveLitIn (.natVal)`. -/
theorem sfu_ctorGet_litNat_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k l n m}
    {Q : Post t1} (hSpec : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hl : LiveLitIn H l (.natVal n))
    (hQ : ∀ nv m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → LiveNatIn H nv n → Q (nv, ()) m') :
    Γ "lk_ctor_get" [i64, i32] t1 (l, 0#32, ()) m Q (fun _ _ _ _ => False) := by
  rcases hl with ⟨nv, ⟨_, _, ⟨obj, hobj, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hnv⟩
  · obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_ctor_field hm.to_liveHeapInv hobj hpay (idx := 0#32)
      (by simp)
    apply hSpec; dsimp only [lkCtorGetSpec]
    exact ⟨nv, R, hR, hQ nv m hm hnv⟩
  · cases hp

/-- Extern 12 (`normZero_ok`): real compiled `lk_level_normalizes_to_zero`. -/
theorem sfu_normZero_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k u uE m}
    {Q : Post [i32]} (hSpec : Γ.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hu : LiveLevelIn H u uE)
    (hQ : ∀ z m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (z ≠ 2#32 → z ≠ 0#32 → ∀ u', lkLevelToVLevel lps uE = some u' → u'.IsZero) → Q (z, ()) m') :
    Γ "lk_level_normalizes_to_zero" t2 [i32] (cfg.base.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLevelNormalizesToZeroSpec, lkLevelIsAlwaysZeroSpec]
  obtain ⟨regs, live, addrs, mR, F0, _, hdom, hwfO, hLift, hR, hRepack⟩ := sfu_split_multiHeap hm
  refine ⟨LiveNatIn H, uE, regs, live, mR, hLift,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hR hu, fun res regs' m' _ hm' hres => ?_⟩
  refine hQ res m' (hRepack regs' m' hm') fun hne2 hne0 u' htr => ?_
  rcases hres with rfl | rfl
  · cases hz : uE.isAlwaysZero with
    | true => exact lkLevel_isAlwaysZero_toVLevel hz htr
    | false => rw [hz] at hne0; exact absurd rfl hne0
  · exact absurd rfl hne2

/-- Extern 13a (`levelEq_ok`): real compiled `lk_level_eq`. -/
theorem sfu_levelEq_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k u1 u2 lu1 lu2 m}
    {Q : Post [i32]} (hSpec : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hu1 : LiveLevelIn H u1 lu1) (hu2 : LiveLevelIn H u2 lu2)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps lu1 = some l1 → lkLevelToVLevel lps lu2 = some l2 → l1.Equiv l2) →
      Q (r, ()) m') :
    Γ "lk_level_eq" t4 [i32] (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLevelEqSpec]
  have hwfH := hm.to_heapWf
  have htc : LkHeapTcWf cfg.base.M H := by
    rcases hm with ⟨_, _, _, _, _, _, _, htc, _⟩; exact htc
  obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, hRepack⟩ := sfu_split_multiHeap hm
  have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO htc.1 hR
  refine ⟨LiveNatIn H, lu1, lu2, regs, live, mR, hLift, hNC, lkLevelMemDet_of_nat_det hNC.2,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hR hu1,
    lkHeapObjsMem_to_levelMemAt hdom hwfO hR hu2, fun res regs' m' _ hm' hres => ?_⟩
  refine hQ res m' (hRepack regs' m' hm') fun hne2 hne0 l1 l2 hl1 hl2 => ?_
  rcases hres with rfl | rfl
  · cases hb : (lu1 == lu2) with
    | true =>
      have heq := beq_iff_eq.mp hb; subst heq
      rw [hl1] at hl2; injection hl2 with heql; subst heql; exact VLevel.equiv_refl _
    | false => rw [hb] at hne0; exact absurd rfl hne0
  · exact absurd rfl hne2

/-- Extern 13b (`levelEquiv_world_ok`): real compiled `lk_level_is_equivalent` over any
`LkBaseWorld`. -/
theorem sfu_levelEquiv_world_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k u1 u2 lu1 lu2 m} {Q : Post [i32]}
    (hSpec : Γ.Has "lk_level_is_equivalent" lkLevelIsEquivalentSpec)
    (_hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    {WSt : Type} (W : LkBaseWorld cfg.base.rt cfg.base.pool WSt)
    (ops : LkLevelWorldOps W) (hLt : LkLevelNormLtOk W) (hCan : LkLevelCanonOps W)
    (s0 : WSt) (ext : AllocMap) (Fw : Mem 64 → Prop)
    (hRealDet : ∀ s p l1 l2, W.RealL s l1 p → W.RealL s l2 p → l1 = l2)
    (hs1 : lkLevelSize lu1 < 2 ^ 60) (hs2 : lkLevelSize lu2 < 2 ^ 60)
    (hW0 : (W.Inv s0 ext ⋆ Fw) m)
    (hr1 : W.RealL s0 lu1 u1) (hr2 : W.RealL s0 lu2 u2)
    (hRepack : ∀ s' m', W.Step s0 s' → (W.Inv s' ext ⋆ Fw) m' →
      SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m')
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps lu1 = some l1 → lkLevelToVLevel lps lu2 = some l2 → l1.Equiv l2) →
      Q (r, ()) m') :
    Γ "lk_level_is_equivalent" t4 [i32] (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLevelIsEquivalentSpec, lkLevelIsEquivalentSpec438]
  refine ⟨WSt, W, ops, hLt, hCan, s0, ext, lu1, lu2, Fw, hRealDet, hs1, hs2, hW0, hr1, hr2,
    fun r s' m' hle hm' hres => hQ r m' (hRepack s' m' hle hm') fun hne2 hne0 l1 l2 hl1 hl2 => ?_⟩
  rcases hres with rfl | rfl
  · cases hb : ((lu1 == lu2) || (lkLevelNormalizeLex lu1 == lkLevelNormalizeLex lu2) ||
        (lkLevelIsGeqBool lu1 lu2 && lkLevelIsGeqBool lu2 lu1)) with
    | true => exact lkLevelEquivBool_sound hb hl1 hl2
    | false => rw [hb] at hne0; exact absurd rfl hne0
  · exact absurd rfl hne2

/-- Extern 13c (`levelEquiv_zone_ok`): real compiled `lk_level_is_equivalent` wired directly via
`lkTwoZoneExpWorld`! -/
theorem sfu_levelEquiv_zone_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k u1 u2 lu1 lu2 m} {Q : Post [i32]}
    (hSpec : Γ.Has "lk_level_is_equivalent" lkLevelIsEquivalentSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hImm : ∃ mZ mB, mZ.union mB = m ∧ mZ.inter mB = ∅ ∧ LkZoneImmortalFull cfg.base.rt H mZ ∧
      (∀ mZ' m', mZ'.union mB = m' → mZ'.inter mB = ∅ → LkZoneImmortalFull cfg.base.rt H mZ' →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m'))
    (hu1 : LiveLevelIn H u1 lu1) (hu2 : LiveLevelIn H u2 lu2)
    (he1 : lkLevelIsExplicit lu1) (he2 : lkLevelIsExplicit lu2)
    (hdb1 : lu1.DepthBounded) (hdb2 : lu2.DepthBounded)
    (hs1 : lkLevelSize lu1 < 2 ^ 60) (hs2 : lkLevelSize lu2 < 2 ^ 60)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps lu1 = some l1 → lkLevelToVLevel lps lu2 = some l2 → l1.Equiv l2) →
      Q (r, ()) m') :
    Γ "lk_level_is_equivalent" t4 [i32] (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q
      (fun _ _ _ _ => False) := by
  have hwfH := hm.to_heapWf
  obtain ⟨mZ, mB, hu, hd, hZ, hRep⟩ := hImm
  let W := lkTwoZoneExpWorld cfg.base.rt cfg.base.pool H
  exact sfu_levelEquiv_world_ok hSpec hm W (lkTwoZoneExpLevelWorldOps cfg.base.rt cfg.base.pool H)
    (lkTwoZoneExp_normLtOk cfg.base.rt cfg.base.pool H)
    (lkTwoZoneExp_canonOps cfg.base.rt cfg.base.pool H) () AllocMap.empty (Eq mB)
    (fun _ _ _ _ ha hb => liveLevelIn_func hwfH ha.1 hb.1) hs1 hs2
    (sep_iff.mpr ⟨mZ, mB, hu, hd, ⟨rfl, hZ⟩, rfl⟩) ⟨hu1, he1, hdb1⟩ ⟨hu2, he2, hdb2⟩
    (fun _ m' _ hm' => by
      obtain ⟨mZ', mB', hu', hd', ⟨_, hZ'⟩, hmB'⟩ := sep_iff.mp hm'; subst hmB'
      exact hRep mZ' m' hu' hd' hZ') hQ

/-- Extern 14 (`levelMkSucc_ok`, ZERO `LkDecDropSafe`!): real compiled `lk_level_mk_succ`
(`lkLevelMkSuccExtSpec`) steals caller's `+1` ref on `u` (`(rcAdd1 R u, A, F)`):
- on depth overflow or OOM (`r = 0#64`): drops `u` via `sfu_lk_dec_spec` → `(R, A, F)` with
  `LkHeapLeOn (sfRcReach cfg H R) H H'`,
- on success (`r ≠ 0#64`): steals `u` into fresh `rc = 1` node `r` via `lkRcAcc_alloc_steal1`
  → `(rcAdd1 R r, A, F)` with `H ⊆_heap H'` and `LiveLevelIn H' r (.succ uE)`! -/
theorem sfu_levelMkSucc_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k u uE m}
    {Q : Post t1} (hSpec : Γ.Has "lk_level_mk_succ" lkLevelMkSuccExtSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (rcAdd1 R u, A, F) Δ lps k m)
    (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelIn H' r (.succ uE) ∧ (LkLevel.succ uE).DepthBounded) →
      Q (r, ()) m') :
    Γ "lk_level_mk_succ" t2 t1 (cfg.base.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  apply hSpec; dsimp only [lkLevelMkSuccExtSpec]
  refine ⟨uE.data, lkLiveHeapInv_extract_level_data hinv hu, ?_⟩
  by_cases hbig : lkLevelMaxDepth < lkLvlDataDepth uE.data + 1
  · rw [ite_eq_left hbig]
    exact sfu_lk_dec_spec hm fun _ H' m' hle hm' =>
      hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hm') fun h => absurd rfl h
  · rw [ite_eq_right hbig]
    have hdbSucc : (LkLevel.succ uE).DepthBounded := by
      have hi := lkLevel_data_invariant uE hdb
      change uE.structDepth + 1 ≤ lkLevelMaxDepth
      rw [← hi.2.2]; exact Nat.le_of_not_lt hbig
    rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
      hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
    let Frest : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ :=
      lkTwoZoneExt_unpack_mh (by dsimp only [Frest]; fperm hmem :
        (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m)
    refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
    · have hm1Ext := hKeep regs m1 (sameRegionsGeom_refl regs) hm1
      have hm1Inv : SfUnifiedTcInvAt cfg Ψ fvSt H (rcAdd1 R u, A, F) Δ lps k m1 :=
        ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
          hcs, hfl, hcompat, hndV, hch, hlp, hrlp, by dsimp only [Frest] at hm1Ext; fperm hm1Ext⟩
      exact sfu_lk_dec_spec hm1Inv fun _ H' m2 hle hm2 =>
        hQ 0#64 H' m2 hle (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
    · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h24, hcapEq, hliveNone, hm'⟩
      have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 1 1 8, cap := cap,
          pay := .ctor [u] (scalarToBytes i64 (lkLevelSuccData uE.data)) }
      obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
        ctor1_u64_wf_cs_u u (lkLevelSuccData uE.data) 1 (by decide) h24 hcapLt
      have hm'Pay : (MultiHeapInv cfg.base.rt regs' (live.insert p cap) ⋆
          lkRtMetaMem cfg.base.rt
            { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
        dsimp only [eo]; rw [ctor1_u64_pay_atPtr_u]; fperm hm'
      obtain ⟨hfresh, hm'Ext⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns heoRc
        hliveNone heoWf rfl hm'Pay
      have hle := lkHeapLe_of_alloc (obj := eo) hfresh
      let R_tot : BitVec 64 → Nat :=
        fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) + rcFull cfg.R_env R q
      have hsumU :
          (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
            rcFull cfg.R_env (rcAdd1 R u) q) = rcAdd1 R_tot u := by
        funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
      have hsumP :
          (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
            rcFull cfg.R_env (rcAdd1 R p) q) = rcAdd1 R_tot p := by
        funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
      obtain ⟨addrs, hacc⟩ := hrc
      have huLive : LkLiveObjAtH H u := liveLevelIn_liveObjAt hu
      have huNe : u ≠ p := lkLiveObjAt_ne_of_fresh hfresh hp0 hns huLive
      have hRtotLive : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
        hRlive q (hsumU.symm ▸ rcSupp_sub_add1 R_tot u q hq)
      have hrc' : LkRcInv (H.insert p eo) (rcAdd1 R_tot p) :=
        ⟨p :: addrs, lkRcAcc_alloc_steal1 (hsumU ▸ hacc) hndH hRtotLive hp0 hns hfresh
          rfl rfl huNe⟩
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have hRlive' : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + sfTcCachesMapRc cs r + R_pin r) +
          rcFull cfg.R_env (rcAdd1 R p) r) q → LkLiveObjAtH (H.insert p eo) q := fun q hq => by
        rw [hsumP] at hq; unfold rcSupp rcAdd1 at hq
        by_cases hqp : q = p
        · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
        · rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hup q (hRtotLive q hq)
      have htc' : LkHeapTcWf cfg.base.M (H.insert p eo) := by
        refine lkHeapTcWf_of_fresh_insert htc hfresh hp0 hns (fun _ _ _ _ _ hc => by cases hc)
          (fun c hc => by simp only [eo, LkObjPayload.children, List.mem_singleton] at hc; subst hc
                          exact huLive)
          (fun e he => ?_)
        obtain ⟨obj, hobj, htag⟩ := liveExprIn_hdr_tag_u he
        simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hobj; subst hobj
        have ht1 : (lkExprTag e).toNat = 1 := by rw [← htag, heoTag]
        cases e <;> simp [lkExprTag] at ht1; exact ⟨Nat.zero_le _, trivial⟩
      have hInv' := sfu_repack_mono hFr hdisjA hle (lkHeapWf_insert_fresh hwfH hp0 hns)
        (lkHeapNoDanglingH_insert_fresh hndH hfresh fun c hc => by
          simp only [eo, LkObjPayload.children, List.mem_singleton] at hc; subst hc; exact huLive)
        htc' (lkHeapMpzWf_insert_nonMpz hmpz fun _ _ _ _ _ hc => by cases hc)
        (lkHeapMpzBoundWf_insert_nonMpz hmpzB fun _ _ _ _ _ hc => by cases hc)
        (lkObjCsSzWf_insert_fresh hcs0 heoCs) hndH hRlive'
        (fun q hq => hRtotLive q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; unfold rcFull; omega))
        (hsumP.symm ▸ hrc') hcs hfl hcompat hndV hch hlp hrlp
        (by dsimp only [Frest] at hm'Ext; fperm hm'Ext)
      have hsuccReal : LiveLevelIn (H.insert p eo) p (.succ uE) :=
        ⟨u, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
          liveLevelIn_mono hle hu⟩
      exact hQ p (H.insert p eo) m' hle.to_on (by rw [ite_eq_right hp0]; exact hInv')
        fun _ => ⟨hle, hsuccReal, hdbSucc⟩

/-- Extern 15 (`exprMkSort_ok`, ZERO `LkDecDropSafe`!): real compiled `lk_expr_mk_sort`
(`lkExprMkSortExtSpec`) steals caller's `+1` ref on `u` (`(rcAdd1 R u, A, F)`):
- on OOM (`r = 0#64`): drops `u` via `sfu_lk_dec_spec` → `(R, A, F)` with
  `LkHeapLeOn (sfRcReach cfg H R) H H'`,
- on success (`r ≠ 0#64`): steals `u` into fresh `rc = 1` node `r` via `lkRcAcc_alloc_steal1`
  → `(rcAdd1 R r, A, F)` with `H ⊆_heap H'` and `LiveExprIn H' r (.sort uE)`! -/
theorem sfu_exprMkSort_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k u uE m}
    {Q : Post t1} (hSpec : Γ.Has "lk_expr_mk_sort" lkExprMkSortExtSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (rcAdd1 R u, A, F) Δ lps k m)
    (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    Γ "lk_expr_mk_sort" t2 t1 (cfg.base.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  have hLAt := lkLiveHeapInv_extract_level_data hm.to_liveHeapInv hu
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let Frest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ F
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ :=
    lkTwoZoneExt_unpack_mh (by dsimp only [Frest]; fperm hmem :
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m)
  apply hSpec; dsimp only [lkExprMkSortExtSpec]
  refine ⟨uE.data, regs, live, rm, R0, hLAt, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 (sameRegionsGeom_refl regs) hm1
    have hm1Inv : SfUnifiedTcInvAt cfg Ψ fvSt H (rcAdd1 R u, A, F) Δ lps k m1 :=
      ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
        hcs, hfl, hcompat, hndV, hch, hlp, hrlp, by dsimp only [Frest] at hm1Ext; fperm hm1Ext⟩
    exact sfu_lk_dec_spec hm1Inv fun _ H' m2 hle hm2 =>
      hQ 0#64 H' m2 hle (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h24, hcapEq, hliveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 3 1 8, cap := cap,
        pay := .ctor [u] (scalarToBytes i64 (lkExprSortData uE.data)) }
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
      ctor1_u64_wf_cs_u u (lkExprSortData uE.data) 3 (by decide) h24 hcapLt
    have hm'Pay : (MultiHeapInv cfg.base.rt regs' (live.insert p cap) ⋆
        lkRtMetaMem cfg.base.rt
          { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [ctor1_u64_pay_atPtr_u]; fperm hm'
    obtain ⟨hfresh, hm'Ext⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns heoRc
      hliveNone heoWf rfl hm'Pay
    have hle := lkHeapLe_of_alloc (obj := eo) hfresh
    let R_tot : BitVec 64 → Nat :=
      fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) + rcFull cfg.R_env R q
    have hsumU :
        (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull cfg.R_env (rcAdd1 R u) q) = rcAdd1 R_tot u := by
      funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
    have hsumP :
        (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull cfg.R_env (rcAdd1 R p) q) = rcAdd1 R_tot p := by
      funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
    obtain ⟨addrs, hacc⟩ := hrc
    have huLive : LkLiveObjAtH H u := liveLevelIn_liveObjAt hu
    have huNe : u ≠ p := lkLiveObjAt_ne_of_fresh hfresh hp0 hns huLive
    have hRtotLive : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
      hRlive q (hsumU.symm ▸ rcSupp_sub_add1 R_tot u q hq)
    have hrc' : LkRcInv (H.insert p eo) (rcAdd1 R_tot p) :=
      ⟨p :: addrs, lkRcAcc_alloc_steal1 (hsumU ▸ hacc) hndH hRtotLive hp0 hns hfresh
        rfl rfl huNe⟩
    have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hRlive' : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + sfTcCachesMapRc cs r + R_pin r) +
        rcFull cfg.R_env (rcAdd1 R p) r) q → LkLiveObjAtH (H.insert p eo) q := fun q hq => by
      rw [hsumP] at hq; unfold rcSupp rcAdd1 at hq
      by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
      · rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hup q (hRtotLive q hq)
    have htc' : LkHeapTcWf cfg.base.M (H.insert p eo) := by
      refine lkHeapTcWf_of_fresh_insert htc hfresh hp0 hns (fun _ _ _ _ _ hc => by cases hc)
        (fun c hc => by simp only [eo, LkObjPayload.children, List.mem_singleton] at hc; subst hc
                        exact huLive)
        (fun e he => ?_)
      obtain ⟨obj, hobj, htag⟩ := liveExprIn_hdr_tag_u he
      simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hobj; subst hobj
      have ht3 : (lkExprTag e).toNat = 3 := by rw [← htag, heoTag]
      cases e <;> simp [lkExprTag] at ht3; exact ⟨Nat.zero_le _, trivial⟩
    have hInv' := sfu_repack_mono hFr hdisjA hle (lkHeapWf_insert_fresh hwfH hp0 hns)
      (lkHeapNoDanglingH_insert_fresh hndH hfresh fun c hc => by
        simp only [eo, LkObjPayload.children, List.mem_singleton] at hc; subst hc; exact huLive)
      htc' (lkHeapMpzWf_insert_nonMpz hmpz fun _ _ _ _ _ hc => by cases hc)
      (lkHeapMpzBoundWf_insert_nonMpz hmpzB fun _ _ _ _ _ hc => by cases hc)
      (lkObjCsSzWf_insert_fresh hcs0 heoCs) hndH hRlive'
      (fun q hq => hRtotLive q (by
      unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; unfold rcFull; omega))
      (hsumP.symm ▸ hrc') hcs hfl hcompat hndV hch hlp hrlp
      (by dsimp only [Frest] at hm'Ext; fperm hm'Ext)
    have hsortReal : LiveExprIn (H.insert p eo) p (.sort uE) :=
      ⟨u, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth,
        by dsimp only [eo]; rw [lkExprSortData_eq_u hdb]⟩⟩, liveLevelIn_mono hle hu, hdb⟩
    exact hQ p (H.insert p eo) m' hle.to_on (by rw [ite_eq_right hp0]; exact hInv')
      fun _ => ⟨hle, hsortReal⟩

/-- Extern 16 (`exprEqv_ok`): real compiled `lk_expr_eqv` establishes BOTH syntactic `aE.eqv bE`
AND 19-rule `IsDefEqCastB` symmetrically (from either `HasTypeCastB a' A` OR `HasTypeCastB b' A`)!
-/
theorem sfu_exprEqv_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k a b aE bE m}
    {Q : Post [i32]} (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hSpec : Γ.Has "lk_expr_eqv" lkExprEqvSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → aE.eqv bE = true ∧
        ∀ a' b' A,
          denVOfHC InBound bud env oc lkenv lps v H Δ a a' →
          denVOfHC InBound bud env oc lkenv lps v H Δ b b' →
          (HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A ∨
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' A) →
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' A) →
      Q (r, ()) m') :
    Γ "lk_expr_eqv" t4 [i32] (cfg.base.rt, cfg.base.pool, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkExprEqvSpec]
  have hwfH := hm.to_heapWf
  have htc : LkHeapTcWf cfg.base.M H := by
    rcases hm with ⟨_, _, _, _, _, _, _, htc, _⟩; exact htc
  obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hwfO, hLift, hR, hRepack⟩ := sfu_split_multiHeap hm
  have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO htc.1 hR
  have hDetR : LkExprMemDet (LiveNatIn H) (fun _ _ => False) mR :=
    lkExprMemDet_of_no_nonmissing_syntax hNC.2
      (fun p md e' k s hExpr hMem => hNoSyn p md e' k s (lkExprMemAt_lift_b hLift hExpr) hMem)
  refine ⟨LiveNatIn H, fun _ _ => False, aE, bE, regs, live, mR, hLift, hNC,
    lkIntPairCompat_false mR, lkLevelMemDet_of_nat_det hNC.2, hDetR,
    lkHeapObjsMem_to_exprMemAt hdom hwfO hR ha (htc.2.2 a aE ha).2,
    lkHeapObjsMem_to_exprMemAt hdom hwfO hR hb (htc.2.2 b bE hb).2,
    fun res regs' m' _ hm' hres => ?_⟩
  refine hQ res m' (hRepack regs' m' hm') fun hne2 hne0 => ?_
  have heqv : aE.eqv bE = true := by
    rcases hres with rfl | rfl
    · cases h : aE.eqv bE with
      | true => rfl
      | false => rw [h] at hne0; exact absurd rfl hne0
    · exact absurd rfl hne2
  refine ⟨heqv, fun a' b' A ⟨aE', ha', _, hcohA, htra⟩ ⟨bE', hb', _, hcohB, htrb⟩ hT => ?_⟩
  have heqa := liveExprIn_func hwfH ha ha'; subst heqa
  have heqb := liveExprIn_func hwfH hb hb'; subst heqb
  rcases hT with haT | hbT
  · have htrbA := trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htrb
    exact hMeta.castMeta.metaCast.tr_defeq (p := a) trivial (VLCtxDefEqCastB.refl Δ)
      htra htrbA (hcohA.top _ _ htra htrbA) haT
  · have htraB := trExprS_of_eqv heqv htra
    exact .symm (hMeta.castMeta.metaCast.tr_defeq (p := b) trivial (VLCtxDefEqCastB.refl Δ)
      htrb htraB (hcohB.top _ _ htrb htraB) hbT)

/-- Extern 17 (`litEq_ok`): real compiled `lk_lit_eq`. -/
theorem sfu_litEq_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k l1 l2 v1 v2 m}
    {Q : Post [i32]} (hSpec : Γ.Has "lk_lit_eq" lkLitEqSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (h1 : LiveLitIn H l1 v1) (h2 : LiveLitIn H l2 v2)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r ≠ 0#32 → v1 = v2) → Q (r, ()) m') :
    Γ "lk_lit_eq" t3 [i32] (cfg.base.pool, l1, l2, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLitEqSpec]
  have hwfH := hm.to_heapWf
  have htc : LkHeapTcWf cfg.base.M H := by
    rcases hm with ⟨_, _, _, _, _, _, _, htc, _⟩; exact htc
  by_cases heq : l1 = l2
  · rw [ite_eq_left heq]; subst heq; exact hQ 1#32 m hm fun _ => liveLitIn_func hwfH h1 h2
  · rw [ite_eq_right heq]
    obtain ⟨addrs, F0, hnd, hdom, hwfO, hObjsM⟩ := sfu_objs_mem hm
    have hLit1 := lkHeapObjsMem_to_literalMemAt hdom hwfO hObjsM h1
    have hLit2 := lkHeapObjsMem_to_literalMemAt hdom hwfO hObjsM h2
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO htc.1 hObjsM
    cases v1 <;> cases v2
    · rename_i n1 n2
      rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, hn1⟩
      rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, hn2⟩
      refine ⟨hns1, hns2, hdr1, hdr2, np1, np2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_left ht1]
      dsimp only [lkNatBeqSpec]
      obtain ⟨Rnp, hRnp⟩ := hNC.1 np1 np2 n1 n2 hn1 hn2
      refine ⟨n1, n2, Rnp, hRnp, ?_⟩
      by_cases hne : n1 = n2
      · subst hne; exact hQ _ m hm fun _ => rfl
      · rw [ite_eq_right hne, ite_eq_right (by intro hc; exact hc rfl)]
        exact hQ 0#32 m hm fun hc => absurd rfl hc
    · rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, _⟩
      rcases hLit2 with ⟨hns2, hdr2, sp2, R2, ht2, hm2, _⟩
      refine ⟨hns1, hns2, hdr1, hdr2, np1, sp2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_left (by rw [ht1, ht2]; decide)]
      exact hQ 0#32 m hm fun hc => absurd rfl hc
    · rcases hLit1 with ⟨hns1, hdr1, sp1, R1, ht1, hm1, _⟩
      rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, _⟩
      refine ⟨hns1, hns2, hdr1, hdr2, sp1, np2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_left (by rw [ht1, ht2]; decide)]
      exact hQ 0#32 m hm fun hc => absurd rfl hc
    · rename_i s1 s2
      rcases hLit1 with ⟨hns1, hdr1, sp1, R1, ht1, hm1, hs1⟩
      rcases hLit2 with ⟨hns2, hdr2, sp2, R2, ht2, hm2, hs2⟩
      refine ⟨hns1, hns2, hdr1, hdr2, sp1, sp2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_right (by rw [ht1]; decide)]
      dsimp only [lkStringEqSpec]
      by_cases hsp : sp1 = sp2
      · rw [ite_eq_left hsp]; subst hsp
        have hsEq : s1 = s2 := by
          rcases hs1 with ⟨hl1, _, hms1⟩; rcases hs2 with ⟨hl2, _, hms2⟩
          have hlenEq : s1.length = s2.length := by
            have hbv := congrArg BitVec.toNat (upCell64_det
              (⟨_, by fperm hms1⟩ : UpCell64 m (sp1 + 8#64) (BitVec.ofNat 64 (s1.length + 1)))
              (⟨_, by fperm hms2⟩ : UpCell64 m (sp1 + 8#64) (BitVec.ofNat 64 (s2.length + 1))))
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hbv; omega
          apply List.ext_getElem hlenEq; intro i hi1 hi2
          obtain ⟨_, ha⟩ := bytes_get_cell hi1 (by omega)
            (by fperm hms1 : (bytes (sp1 + 32#64) s1 ⋆ _) m)
          obtain ⟨_, hb⟩ := bytes_get_cell hi2 (by omega)
            (by fperm hms2 : (bytes (sp1 + 32#64) s2 ⋆ _) m)
          have h8 := loadVal_cell (t := i8) (by decide) ha
          have h8' := loadVal_cell (t := i8) (by decide) hb
          rw [h8] at h8'; exact UInt8.eq_of_toBitVec_eq (Option.some.inj h8')
        subst hsEq; exact hQ 1#32 m hm fun _ => rfl
      · rw [ite_eq_right hsp]
        refine ⟨s1, s2, hs1, hs2, hQ _ m hm fun hne => ?_⟩
        cases hbe : (s1 == s2) with
        | true => rw [beq_iff_eq.mp hbe]
        | false => rw [hbe] at hne; exact absurd rfl hne

/-! ## 3. All `10` Companion `SF-2a1` Runtime/Core Externs on `SfUnifiedTcInvAt` -/

theorem sfu_nameEq_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k a b n1 n2 m}
    {Q : Post [i32]} (hSpec : Γ.Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (h1 : LiveNameIn H a n1) (h2 : LiveNameIn H b n2)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      r = (if n1 == n2 then 1#32 else 0#32) → Q (r, ()) m') :
    Γ "lk_name_eq" t3 [i32] (cfg.base.pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [Core.ProofsCoreAlgName.lkNameEqSpec]
  have hwfH := hm.to_heapWf
  have htc : LkHeapTcWf cfg.base.M H := by
    rcases hm with ⟨_, _, _, _, _, _, _, htc, _⟩; exact htc
  obtain ⟨addrs, F0, hnd, hdom, hwfO, hObjsM⟩ := sfu_objs_mem hm
  have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO htc.1 hObjsM
  exact ⟨LiveNatIn H, n1, n2, hNC, lkNameMemAt_det_of_wf hwfH,
    lkHeapObjsMem_to_nameMemAt hdom hwfO hObjsM h1,
    lkHeapObjsMem_to_nameMemAt hdom hwfO hObjsM h2, hQ _ m hm rfl⟩

theorem sfu_stringEq_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k a b s1 s2 m}
    {Q : Post [i32]} (hSpec : Γ.Has "lk_string_eq" lkStringEqSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (h1 : LiveStrIn H a s1) (h2 : LiveStrIn H b s2)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      r = (if s1 == s2 then 1#32 else 0#32) → Q (r, ()) m') :
    Γ "lk_string_eq" t2 [i32] (a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkStringEqSpec]
  by_cases heq : a = b
  · rw [ite_eq_left heq]; subst heq
    have hsEq := liveStrIn_func hm.to_heapWf h1 h2; subst hsEq
    exact hQ 1#32 m hm (by simp)
  · rw [ite_eq_right heq]
    obtain ⟨addrs, F0, _, hdom, hwfO, hObjsM⟩ := sfu_objs_mem hm
    exact ⟨s1, s2, lkHeapObjsMem_to_stringMemAt hdom hwfO hObjsM h1,
      lkHeapObjsMem_to_stringMemAt hdom hwfO hObjsM h2, hQ _ m hm rfl⟩

theorem sfu_natBeq_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k a b n1 n2 m}
    {Q : Post t1} (hSpec : Γ.Has "lk_nat_beq" lkNatBeqSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (h1 : LiveNatIn H a n1) (h2 : LiveNatIn H b n2)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      r = (if n1 = n2 then 1#64 else 0#64) → Q (r, ()) m') :
    Γ "lk_nat_beq" t3 t1 (cfg.base.pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkNatBeqSpec]
  have htc : LkHeapTcWf cfg.base.M H := by
    rcases hm with ⟨_, _, _, _, _, _, _, htc, _⟩; exact htc
  obtain ⟨addrs, F0, hnd, hdom, hwfO, hObjsM⟩ := sfu_objs_mem hm
  have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hm.to_heapWf hwfO htc.1 hObjsM
  obtain ⟨R, hR⟩ := hNC.1 a b n1 n2 h1 h2
  exact ⟨n1, n2, R, hR, hQ _ m hm rfl⟩

theorem sfu_natToU64Sat_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k a n m}
    {Q : Post t1} (hSpec : Γ.Has "lk_nat_to_u64_sat" lkNatToU64SatSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hn : LiveNatIn H a n)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      r = lkNatToU64Sat n → Q (r, ()) m') :
    Γ "lk_nat_to_u64_sat" t1 t1 (a, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkNatToU64SatSpec]
  rcases hn with (⟨hsm, ha⟩ | ⟨_, o, mpA, mpS, mpD, ls, lc, ho, _, hpay, hmpD, hsz, hpos,
      htop, hval⟩) | ⟨_, _, _, _, hpers, _⟩
  · have hsc : isTaggedScalar a = true := by
      rw [ha]; unfold isTaggedScalar lkBox
      have h1 : (((BitVec.ofNat 64 n <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        cases j with
        | zero => simp
        | succ r =>
          have hr : (1#64 : BitVec 64).getLsbD (r + 1) = false := by simp [BitVec.getLsbD_one]
          simp [BitVec.getLsbD_and, hr]
      rw [h1]; rfl
    rw [ite_eq_left hsc]
    have hlt63 : n < 2 ^ 63 := Nat.lt_of_le_of_lt hsm (by decide)
    have hunb : lkUnbox a = lkNatToU64Sat n := by
      unfold lkNatToU64Sat; rw [ite_eq_left (Nat.lt_trans hlt63 (by decide)), ha]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      unfold lkUnbox lkBox
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_one]
      by_cases hj63 : j + 1 < 64
      · simp [show 1 + j < 64 by omega]
      · have hj63eq : j = 63 := by omega
        subst hj63eq
        simp only [show ¬ (63 + 1 < 64) by decide, BitVec.getLsbD_ofNat]
        change false = Nat.testBit n 63
        unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt63]; rfl
    exact hQ (lkUnbox a) m hm hunb
  · rw [ite_eq_right (by simp [(hm.to_heapWf a o ho).2])]
    have hwfPay : o.pay.Wf o.hdr o.cap := by
      obtain ⟨_, _, _, _, hwfO, _⟩ := sfu_objs_mem hm; exact hwfO a o ho
    obtain ⟨R, hR⟩ := lkLiveHeapInv_obj_sep hm.to_liveHeapInv ho
    exact ⟨o, mpA, mpS, mpD, ls, lc, R, hpay, hwfPay, hmpD, hsz, hpos, htop, hR,
      hQ _ m hm (by rw [hval])⟩
  · cases hpers

theorem sfu_exprData_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e eE m}
    {Q : Post t1} (hSpec : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ d m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → d = eE.data → Q (d, ()) m') :
    Γ "lk_expr_data" t1 t1 (e, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkExprDataSpec]
  obtain ⟨hdr, R, hmR⟩ := lkLiveHeapInv_extract_expr_data hm.to_liveHeapInv he
  exact ⟨hdr, eE.data, R, hmR, hQ eE.data m hm rfl⟩

theorem sfu_exprBinderInfo_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e eE m}
    {Q : Post [i32]} (hSpec : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (∀ nm ty b bi, eE = .lam nm ty b bi → r = bi.toU8.setWidth 32) →
      (∀ nm ty b bi, eE = .forallE nm ty b bi → r = bi.toU8.setWidth 32) → Q (r, ()) m') :
    Γ "lk_expr_binder_info" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkExprBinderInfoSpec]
  refine ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).2.1, ?_⟩
  cases eE with
  | lam _ _ _ bi =>
    rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _, _, _⟩
    · obtain ⟨R, hR⟩ := extract_binder_info_cell_u hm.to_liveHeapInv ho hpay
      refine ⟨o.hdr, R, ?_⟩
      rw [ite_eq_left (Or.inl (BitVec.eq_of_toNat_eq (by rw [ht]; rfl)))]
      exact ⟨bi.toU8, hR, hQ _ m hm (fun _ _ _ _ h => by cases h; rfl)
        (fun _ _ _ _ h => by cases h)⟩
    · cases hp
  | forallE _ _ _ bi =>
    rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _, _, _⟩
    · obtain ⟨R, hR⟩ := extract_binder_info_cell_u hm.to_liveHeapInv ho hpay
      refine ⟨o.hdr, R, ?_⟩
      rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq (by rw [ht]; rfl)))]
      exact ⟨bi.toU8, hR, hQ _ m hm (fun _ _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h; rfl)⟩
    · cases hp
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | letE _ _ _ _ _ | lit _
  | mdata _ _ | proj _ _ _ =>
    obtain ⟨o, ho, ht⟩ := liveExprIn_hdr_tag_u he
    obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_hdr hm.to_liveHeapInv ho
    have hne67 : ¬ (o.hdr.tag = 6#8 ∨ o.hdr.tag = 7#8) := by
      rintro (h | h) <;> (have h' := congrArg BitVec.toNat h; simp [ht, lkExprTag] at h')
    refine ⟨o.hdr, R, ?_⟩
    rw [ite_eq_right hne67]
    exact ⟨hR, hQ 0#32 m hm (fun _ _ _ _ hc => by cases hc) (fun _ _ _ _ hc => by cases hc)⟩

theorem sfu_exprGetAppNumArgs_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e eE m}
    {Q : Post t1} (hSpec : Γ.Has "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      r = BitVec.ofNat 64 (lkExprAppNumArgs eE) → Q (r, ()) m') :
    Γ "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkExprGetAppNumArgsSpec]
  obtain ⟨hd, hSp, _⟩ := lkLiveHeapInv_to_appSpineMem hm.to_liveHeapInv he
  exact ⟨hd, lkExprAppNumArgs eE, hSp, hQ _ m hm rfl⟩

theorem sfu_listHead_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k l} {α : Type} {x : α} {xs : List α}
    {Rel : α → BitVec 64 → Prop} {m : Mem 64} {Q : Post t1}
    (hSpec : Γ.Has "lk_list_head" lkListHeadSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hl : LkListRealizes H LkPersistMap.empty Rel (x :: xs) l)
    (hQ : ∀ h m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → Rel x h → Q (h, ()) m') :
    Γ "lk_list_head" t1 t1 (l, ()) m Q (fun _ _ _ _ => False) := by
  rcases hl with ⟨hd, tl, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hhd, _⟩
  · obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_ctor_field hm.to_liveHeapInv ho hpay (idx := 0#32)
      (by simp)
    apply hSpec; dsimp only [lkListHeadSpec]
    exact ⟨hd, R, by simpa using hR, hQ hd m hm hhd⟩
  · cases hp

theorem sfu_listTail_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k l} {α : Type} {x : α} {xs : List α}
    {Rel : α → BitVec 64 → Prop} {m : Mem 64} {Q : Post t1}
    (hSpec : Γ.Has "lk_list_tail" lkListTailSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hl : LkListRealizes H LkPersistMap.empty Rel (x :: xs) l)
    (hQ : ∀ t m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      LkListRealizes H LkPersistMap.empty Rel xs t → Q (t, ()) m') :
    Γ "lk_list_tail" t1 t1 (l, ()) m Q (fun _ _ _ _ => False) := by
  rcases hl with ⟨hd, tl, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, _, htl⟩
  · obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_ctor_field hm.to_liveHeapInv ho hpay (idx := 1#32)
      (by simp)
    apply hSpec; dsimp only [lkListTailSpec]
    have h16 : l + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) = l + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [h16] at hR
    exact ⟨tl, R, hR, hQ tl m hm htl⟩
  · cases hp

theorem sfu_box_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k n m} {Q : Post t1}
    (hSpec : Γ.Has "lk_box" lkBoxSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → r = lkBox n → Q (r, ()) m') :
    Γ "lk_box" t1 t1 (n, ()) m Q (fun _ _ _ _ => False) :=
  hSpec _ _ _ _ (hQ (lkBox n) m hm rfl)

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfu_extFramed
#assert_std3 sfu_objs_mem
#assert_std3 sfu_split_multiHeap
#assert_std3 sfu_weaken_R
#assert_std3 sfu_repack_mono
#assert_std3 sfu_repack_dropPost
#assert_std3 sfu_lk_inc_spec
#assert_std3 sfu_lk_dec_spec
#assert_std3 sfu_inc_ok
#assert_std3 sfu_dec_scalar_ok
#assert_std3 sfu_dec_drop_ok
#assert_std3 sfu_hasLooseBvars_ok
#assert_std3 sfu_hasFvar_ok
#assert_std3 sfu_natSizeInBytes_ok
#assert_std3 sfu_getAppFn_ok
#assert_std3 sfu_tag_ok
#assert_std3 sfu_tag_lit_ok
#assert_std3 sfu_ctorGet_ok
#assert_std3 sfu_ctorGet_litNat_ok
#assert_std3 sfu_normZero_ok
#assert_std3 sfu_levelEq_ok
#assert_std3 sfu_levelEquiv_world_ok
#assert_std3 sfu_levelEquiv_zone_ok
#assert_std3 sfu_levelMkSucc_ok
#assert_std3 sfu_exprMkSort_ok
#assert_std3 sfu_exprEqv_ok
#assert_std3 sfu_litEq_ok
#assert_std3 sfu_nameEq_ok
#assert_std3 sfu_stringEq_ok
#assert_std3 sfu_natBeq_ok
#assert_std3 sfu_natToU64Sat_ok
#assert_std3 sfu_exprData_ok
#assert_std3 sfu_exprBinderInfo_ok
#assert_std3 sfu_exprGetAppNumArgs_ok
#assert_std3 sfu_listHead_ok
#assert_std3 sfu_listTail_ok
#assert_std3 sfu_box_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
