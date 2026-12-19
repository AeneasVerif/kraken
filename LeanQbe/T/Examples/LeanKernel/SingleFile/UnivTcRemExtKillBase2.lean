/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 `SfZeroAlgRemExt` Elimination: Verbatim Unmodified-`SfAssemblyInvH` Discharges
(`SingleFile/UnivTcRemExtKillBase2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) verbatim `0`-`Γrem` discharges directly
on unmodified `SfAssemblyInvH` / `SfAssemblyInvH4a` inside zero-shadowing `sfFullCompiledTcEnv Ψ`:

1. `sfRemExtKill_nameIsNatOp_ok` (`SfZeroAlgWhnfRemExt.nameIsNatOp_ok`, all 16 opcodes!),
2. `sfRemExtKill_lctxValidateFvars_struct_ok` (`SfAssemblyStructAlgExt.lctxValidateFvars_ok`),
3. `sfRemExtKill_validateFvars_infer_ok` (`SfAssemblyInferAlgExt.validateFvars_ok`),
4. `sfRemExtKill_u64VecAlloc_grow_struct_ok` (`SfAssemblyStructAlgExt.u64VecAlloc_grow_ok`),
5. `sfRemExtKill_u64VecAlloc_grow_infer_ok` (`SfAssemblyInferAlgExt.u64VecAlloc_grow_ok`),
6. `sfRemExtKill_isBoolTrue_typed_ok` (typed `lk_tc_is_bool_true` on unmodified `SfAssemblyInvH`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_hdr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (isTaggedScalar_false_and1 liveExpr_objTag_ctor liveCtor_objTag liveCtor_ctorGet)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
  (liveVLCtxChainWfCastB_to_chainAt_full)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
  (TcFrame u64VecFrame objVecFrame)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
  (TcFrameOps u64VecFrameF objVecFrameF)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase (ListRel)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs (allocMapAdd)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (lkAlg_liveName_isStr1 lkAlg_liveStr_eqU64Le)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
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
    throwError "SingleFile.UnivTcRemExtKillBase2 leaked arch imports: {arch.toList}"

/-! ## 4. FIVE New `0`-`Γrem` Verbatim Discharges Directly on Unmodified `SfAssemblyInvH` -/

private theorem ui8_eq_of_sw32_r (b c : UInt8) (w : BitVec 32)
    (h1 : b.toBitVec.setWidth 32 = w) (h2 : c.toBitVec.setWidth 32 = w) : b = c := by
  have hbv : b.toBitVec = c.toBitVec := BitVec.eq_of_toNat_eq (by
    have h := congrArg BitVec.toNat (h1.trans h2.symm)
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := b.toBitVec.isLt; omega),
      Nat.mod_eq_of_lt (by have := c.toBitVec.isLt; omega)] at h; exact h)
  cases b; cases c; exact congrArg UInt8.ofBitVec hbv

private theorem bytesMatch_dec_r {bs : List UInt8} {len : Nat} {w0 w1 : BitVec 64}
    {s : String} (hs : s.toUTF8.data.toList.length = len)
    (hchk : (List.range len).all (fun i =>
      (s.toUTF8.data.toList.getD i 0).toBitVec.setWidth 32 ==
        lkU64LeWant (BitVec.ofNat 64 i) w0 w1) = true)
    (h : lkBytesMatchU64Le bs len w0 w1) : bs = s.toUTF8.toList := by
  rw [byteArray_toList_eq_data_toList]
  rcases h with ⟨hlen, hb⟩
  apply List.ext_getElem (hlen.trans hs.symm)
  intro i hi1 hi2
  have hmem : i ∈ List.range len := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp hchk i hmem
  rw [beq_iff_eq] at hall
  have hget : s.toUTF8.data.toList.getD i 0 = s.toUTF8.data.toList[i]'hi2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl
  rw [hget] at hall
  exact ui8_eq_of_sw32_r _ _ _ (hb i (by omega)) hall

private theorem lkNatOpTable_sem_r {pbs bs : List UInt8} (hpNat : pbs = "Nat".toUTF8.toList)
    {l w0 w1 : BitVec 64} {c : BitVec 32} (hmem : (l, w0, w1, c) ∈ lkNatOpTable)
    (hmatch : lkBytesMatchU64Le bs l.toNat w0 w1) :
    let nm := LkName.str (.str .anonymous pbs) bs
    (c = 1#32 → nm = lkStrName2 "Nat" "succ") ∧
    (c = 2#32 ∨ c = 3#32 ∨ c = 4#32 ∨ c = 5#32 ∨ c = 6#32 ∨ c = 7#32 ∨
     c = 11#32 ∨ c = 12#32 ∨ c = 13#32 ∨ c = 15#32 → LkNatBinOpMatch c nm) ∧
    (c = 8#32 → nm = lkStrName2 "Nat" "pow") ∧
    (c = 9#32 ∨ c = 10#32 → LkNatPredMatch c nm) ∧
    (c = 14#32 → nm = lkStrName2 "Nat" "shiftLeft") := by
  have hEq : ∀ s : String, s.toUTF8.data.toList.length = l.toNat →
      (List.range l.toNat).all (fun i =>
        (s.toUTF8.data.toList.getD i 0).toBitVec.setWidth 32 ==
          lkU64LeWant (BitVec.ofNat 64 i) w0 w1) = true →
      LkName.str (.str .anonymous pbs) bs = lkStrName2 "Nat" s := fun s hs hc => by
    rw [hpNat, bytesMatch_dec_r hs hc hmatch]; rfl
  simp only [lkNatOpTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨fun _ => hEq "succ" (by decide) (by decide), ?_, ?_, ?_, ?_⟩ <;>
      intro h <;> (rcases h with h | h | h | h | h | h | h | h | h | h <;> cases h)
  · refine ⟨(fun h => by cases h), (fun _ => Or.inl ⟨rfl, hEq "add" (by decide) (by decide)⟩),
      (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩
  · refine ⟨(fun h => by cases h),
      (fun _ => Or.inr (Or.inl ⟨rfl, hEq "sub" (by decide) (by decide)⟩)),
      (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩
  · refine ⟨(fun h => by cases h),
      (fun _ => Or.inr (Or.inr (Or.inl ⟨rfl, hEq "mul" (by decide) (by decide)⟩))),
      (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩
  · refine ⟨(fun h => by cases h),
      (fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEq "div" (by decide) (by decide)⟩)))),
      (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩
  · refine ⟨(fun h => by cases h),
      (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hEq "mod" (by decide) (by decide)⟩))))),
      (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩
  · refine ⟨(fun h => by cases h),
      (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hEq "gcd" (by decide) (by decide)⟩)))))),
      (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩
  · refine ⟨(fun h => by cases h),
      (fun h => by rcases h with h | h | h | h | h | h | h | h | h | h <;> cases h),
      (fun _ => hEq "pow" (by decide) (by decide)),
      (fun h => by rcases h with h | h <;> cases h), (fun h => by cases h)⟩
  · refine ⟨(fun h => by cases h),
      (fun h => by rcases h with h | h | h | h | h | h | h | h | h | h <;> cases h),
      (fun h => by cases h), (fun _ => Or.inl ⟨rfl, hEq "beq" (by decide) (by decide)⟩),
      (fun h => by cases h)⟩
  · refine ⟨(fun h => by cases h),
      (fun h => by rcases h with h | h | h | h | h | h | h | h | h | h <;> cases h),
      (fun h => by cases h), (fun _ => Or.inr ⟨rfl, hEq "ble" (by decide) (by decide)⟩),
      (fun h => by cases h)⟩
  · refine ⟨(fun h => by cases h),
      (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hEq "land" (by decide) (by decide)⟩))))))),
      (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩
  · refine ⟨(fun h => by cases h),
      (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hEq "lor" (by decide) (by decide)⟩)))))))),
      (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩
  · refine ⟨(fun h => by cases h),
      (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hEq "xor" (by decide) (by decide)⟩))))))))),
      (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩
  · refine ⟨(fun h => by cases h),
      (fun h => by rcases h with h | h | h | h | h | h | h | h | h | h <;> cases h),
      (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun _ => hEq "shiftLeft" (by decide) (by decide))⟩
  · refine ⟨(fun h => by cases h),
      (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, hEq "shiftRight" (by decide) (by decide)⟩))))))))),
      (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩
  · refine ⟨(fun h => by cases h),
      (fun h => by rcases h with h | h | h | h | h | h | h | h | h | h <;> cases h),
      (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩

private theorem region_sep_unpack_r {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ F) m) : ∃ bs : List UInt8, bs.length = n ∧ (bytes p bs ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨bs, hlen, hAt⟩, hF⟩ := sep_iff.mp hm
  exact ⟨bs, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hAt.symm, hF⟩⟩

private theorem array64_eq_bytes64_r (p : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) : array64 p xs = bytes p (bytes64 xs) := by
  induction xs generalizing p with
  | nil => simp [array64, bytes64, bytes_nil]
  | cons x xs ih =>
    have hmul : 8 * xs.length + 8 ≤ 2 ^ 64 := by
      rw [List.length_cons, Nat.mul_succ] at h; exact h
    rw [array64_cons, ih (p + 8) (by omega)]
    have hsp := bytes_append_split p (Int.toBytes 8 x.toInt) (bytes64 xs) 8
      (Int.toBytes_length 8 x.toInt)
      (by rw [List.length_append, Int.toBytes_length, bytes64_length]; omega)
    rw [show bytes64 (x :: xs) = Int.toBytes 8 x.toInt ++ bytes64 xs from rfl, hsp]; rfl

private theorem u64VecMem_unpack_bytes_r {p : BitVec 64} {capB : Nat} {xs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} (h8 : 8 * xs.length ≤ capB) (hcap : capB < 2 ^ 64)
    (hm : (UnivTcDefEqStructWpBase.u64VecMem p capB xs ⋆ F) m) :
    ∃ tl : List UInt8, (bytes64 xs ++ tl).length = capB ∧ (bytes p (bytes64 xs ++ tl) ⋆ F) m := by
  unfold UnivTcDefEqStructWpBase.u64VecMem at hm
  obtain ⟨tl, htlLen, hm1⟩ := region_sep_unpack_r (by fperm hm :
    (region (p + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
     (array64 p xs ⋆ F)) m)
  refine ⟨tl, by rw [List.length_append, bytes64_length, htlLen]; omega, ?_⟩
  have h1 : (bytes p (bytes64 xs) ⋆ bytes (p + BitVec.ofNat 64 (8 * xs.length)) tl ⋆ F) m := by
    rw [array64_eq_bytes64_r p xs (by omega)] at hm1; fperm hm1
  have hmg := bytes_append_split p (bytes64 xs) tl (8 * xs.length) (bytes64_length xs)
    (by rw [List.length_append, bytes64_length, htlLen]; omega)
  rw [hmg]; fperm h1

private theorem bytes_pack_u64VecMem_r {p : BitVec 64} {capB : Nat} {xs : List (BitVec 64)}
    {bs : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (h8 : 8 * xs.length ≤ capB) (hcap : capB < 2 ^ 64) (hlen : bs.length = capB)
    (hpre : bs.take (8 * xs.length) = bytes64 xs) (hm : (bytes p bs ⋆ F) m) :
    (UnivTcDefEqStructWpBase.u64VecMem p capB xs ⋆ F) m := by
  have hsp : bs = bytes64 xs ++ bs.drop (8 * xs.length) := by
    rw [← hpre, List.take_append_drop]
  rw [hsp, bytes_append_split p (bytes64 xs) (bs.drop (8 * xs.length)) (8 * xs.length)
    (bytes64_length xs) (by rw [← hsp, hlen]; omega)] at hm
  have hreg : (region (p + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
      (array64 p xs ⋆ F)) m := by
    rw [← array64_eq_bytes64_r p xs (by omega)] at hm
    have hdLen : (bs.drop (8 * xs.length)).length = capB - 8 * xs.length := by
      rw [List.length_drop, hlen]
    exact sep_mono (fun _ hb => hdLen ▸ bytes_to_region hb) (by fperm hm)
  unfold UnivTcDefEqStructWpBase.u64VecMem; fperm hreg

private theorem lkTcStateLiveCert_has_st_r {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : ⟨nm, as, bs, S, false⟩ ∈ lkTcStateClosedSpecs) :
    (sfFullCompiledTcEnv Ψ).Has nm S := by
  have h1 := lkTcStateFullCert_lift_ext (Ψ := Ψ) (Γalg := fun _ _ _ _ _ _ _ => False)
    (List.mem_append_right _ h)
  intro xs m Q X hs
  rcases h1 xs m Q X hs with hAsm | hFalse
  · exact Or.inl hAsm
  · exact False.elim hFalse

public section

/-- **Verbatim Discharge 1 (`nameIsNatOp_ok`):**
Discharges `SfZeroAlgWhnfRemExt.nameIsNatOp_ok` (ALL 16 `Nat.*` opcodes!) **100% VERBATIM** on
unmodified `SfAssemblyInvH` directly inside zero-shadowing `sfFullCompiledTcEnv Ψ` (`0` extra
hyps, `0` `Γrem`!)! -/
theorem sfRemExtKill_nameIsNatOp_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k fnm nm m}
    {Q : Post [i32]}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (hnm : LiveNameIn H fnm nm)
    (hQ : ∀ op, (op = 1#32 → nm = lkStrName2 "Nat" "succ") →
      (op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
       op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 15#32 → LkNatBinOpMatch op nm) →
      (op = 8#32 → nm = lkStrName2 "Nat" "pow") →
      (op = 9#32 ∨ op = 10#32 → LkNatPredMatch op nm) →
      (op = 14#32 → nm = lkStrName2 "Nat" "shiftLeft") → Q (op, ()) m) :
    sfFullCompiledTcEnv Ψ "lk_name_is_nat_op" [i64] [i32] (fnm, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv := sfAssemblyInvH_to_liveHeapInv hm
  apply sfAssemblyCore_lift_full (sfAssemblyCore_extraCompiledSpecs Ψ).has_nameIsNatOp
  dsimp only [lkNameIsNatOpSpec]
  have h0 : Q (0#32, ()) m :=
    hQ 0#32 (fun h => by cases h)
      (fun h => by rcases h with h | h | h | h | h | h | h | h | h | h <;> cases h)
      (fun h => by cases h) (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
  cases nm with
  | anonymous => rw [hnm, ite_eq_left (by decide)]; exact h0
  | num _ _ =>
    rcases hnm with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    exact liveCtor_objTag hinv hc (by decide)
      (by dsimp only; rw [ite_eq_left (by decide)]; exact h0)
  | str pre bs =>
    rcases hnm with ⟨pp, sp, hc, hpre, hs⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    refine liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGet hinv hc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
      refine lkAlg_liveName_isStr1 hinv hpre (by decide) fun isN hN => ?_; dsimp only
      by_cases hN0 : isN = 0#32
      · rw [ite_eq_left hN0]; exact h0
      · rw [ite_eq_right hN0]
        obtain ⟨pbs, rfl, hpm⟩ := hN hN0
        have hpNat : pbs = "Nat".toUTF8.toList :=
          bytesMatch_dec_r (s := "Nat") (by decide) (by decide) hpm
        refine liveCtor_ctorGet hinv hc (i := 1) (v := sp) (by simp) (by decide) rfl ?_; dsimp only
        suffices ∀ tbl : List (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32),
            (∀ x ∈ tbl, x ∈ lkNatOpTable) → lkStrMatchChain sp tbl Q m from
          this lkNatOpTable fun _ h => h
        intro tbl; induction tbl with
        | nil => intro _; exact h0
        | cons hd tl ih =>
          rcases hd with ⟨l, w0, w1, c⟩; intro hall
          have hmem := hall (l, w0, w1, c) List.mem_cons_self
          have hll : l.toNat + 1 < 2 ^ 64 := by
            simp only [lkNatOpTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with
              ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
              ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
              ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
          dsimp only [lkStrMatchChain]
          refine lkAlg_liveStr_eqU64Le hinv hs hll fun r hr => ?_; dsimp only
          by_cases hr0 : r ≠ 0#32
          · rw [ite_eq_left hr0]
            have hsem := lkNatOpTable_sem_r hpNat hmem (hr hr0)
            exact hQ c hsem.1 hsem.2.1 hsem.2.2.1 hsem.2.2.2.1 hsem.2.2.2.2
          · rw [ite_eq_right hr0]
            exact ih fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem lctxValidateFvars_raw_ok_r {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k num fvars m}
    {ptrs : List (BitVec 64)} {Rf : Mem 64 → Prop} {Q : Post [i32]}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (hnum : num ≠ 0#64 → fvars ≠ 0#64 →
      ptrs.length = num.toNat ∧ ptrs.length * 8 < 2 ^ 64 ∧ (array64 fvars ptrs ⋆ Rf) m ∧
      ∀ (i : Nat) (hi : i < ptrs.length), ∃ eE, LiveExprIn H ptrs[i] eE)
    (hQ : ∀ ok m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' → Q (ok, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_validate_fvars" [i64, i64, i64] [i32]
      (cfg.base.tc + 8#64, num, fvars, ()) m Q (fun _ _ _ _ => False) := by
  have hmOrig := hm
  have hinv := sfAssemblyInvH_to_liveHeapInv hm
  have hwf := sfAssemblyInvH_to_heapWf hm
  rcases hm with ⟨_, _, ⟨dyn, _, _, _, _, _, _, _, _, htc, _, _, _, _, _, _, _, _, hndV, hch,
    _, _, _, _, hmem⟩, _, _⟩
  apply sfAssemblyCore_lift_full (sfAssemblyCore_extraCompiledSpecs Ψ).has_validateFvars
  dsimp only [lkLctxValidateFvarsSpec]
  rw [ite_eq_right cfg.base.tc8Ne]
  by_cases hn0 : num = 0#64
  · rw [ite_eq_left hn0]; exact hQ 1#32 m hmOrig
  · rw [ite_eq_right hn0]
    by_cases hf0 : fvars = 0#64
    · rw [ite_eq_left hf0]; exact hQ 0#32 m hmOrig
    · rw [ite_eq_right hf0]
      obtain ⟨hlen, hfit, harr, hlive⟩ := hnum hn0 hf0
      refine ⟨ptrs, Rf, hlen, hfit, harr, ?_⟩
      obtain ⟨nodes, hchainAt, _⟩ := liveVLCtxChainWfCastB_to_chainAt_full hinv hndV hch
      have hlcMem : ∃ Rlc,
          (lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆ Rlc) m := by
        unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
      obtain ⟨Rlc, hRlc⟩ := hlcMem
      suffices ∀ (xs : List (BitVec 64)), (∀ p ∈ xs, ∃ eE, LiveExprIn H p eE) →
          lkLctxValidateFvarsList (cfg.base.tc + 8#64) xs m Q from
        this ptrs fun p hp =>
          let ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hp; hEq ▸ hlive i hi
      intro xs; induction xs with
      | nil => intro _; exact hQ 1#32 m hmOrig
      | cons p rest ih =>
        intro hall
        obtain ⟨eE, he⟩ := hall p List.mem_cons_self
        have hrest : ∀ q ∈ rest, ∃ eE, LiveExprIn H q eE :=
          fun q hq => hall q (List.mem_cons_of_mem _ hq)
        dsimp only [lkLctxValidateFvarsList, lkLctxFindDeclFvarSpec]
        obtain ⟨hp0, hpNs, eo, heo⟩ := UnivTcCicRuntimeWpBase.liveExprIn_heap_some he
        rw [ite_eq_right (fun h => by
          rcases h with h1 | h2 | h3
          · exact cfg.base.tc8Ne h1
          · exact hp0 h2
          · rw [hpNs] at h3; cases h3)]
        obtain ⟨Rh, hRh⟩ := lkLiveHeapInv_extract_hdr hinv heo
        refine ⟨eo.hdr, Rh, hRh, ?_⟩
        by_cases ht1 : eo.hdr.tag ≠ 1#8
        · rw [ite_eq_left ht1, ite_eq_left rfl]; exact hQ 0#32 m hmOrig
        · rw [ite_eq_right ht1]
          have htag1 : eo.hdr.tag = 1#8 := Decidable.of_not_not ht1
          have hfv : ∃ fid fidp, eE = .fvar fid ∧
              LkTwoZoneCtor H LkPersistMap.empty p 1 [fidp]
                (scalarToBytes i64 (LkExpr.fvar fid).data) ∧
              LiveNameIn H fidp fid := by
            have htagE : ∀ {t os sc}, LkTwoZoneCtor H LkPersistMap.empty p t os sc → t = 1 := by
              intro t os sc hc0
              rcases hc0 with ⟨_, _, ⟨o1, ho1, ht, _, _⟩ | ⟨_, hp', _⟩⟩
              · rw [heo] at ho1; cases ho1; rw [← ht, htag1]; rfl
              · cases hp'
            cases eE with
            | fvar fid => rcases he with ⟨fidp, hc, hfid⟩; exact ⟨fid, fidp, rfl, hc, hfid⟩
            | bvar _ | mvar _ | sort _ | lit _ =>
              rcases he with ⟨_, hc, _⟩; exact absurd (htagE hc) (by decide)
            | const _ _ | app _ _ | mdata _ _ =>
              rcases he with ⟨_, _, hc, _⟩; exact absurd (htagE hc) (by decide)
            | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
              rcases he with ⟨_, _, _, hc, _⟩; exact absurd (htagE hc) (by decide)
            | letE _ _ _ _ _ =>
              rcases he with ⟨_, _, _, _, hc, _⟩; exact absurd (htagE hc) (by decide)
          obtain ⟨fid, fidp, _, hfc, hfid⟩ := hfv
          obtain ⟨Rf1, hcell1⟩ := liveCtor_field_cell64 hinv hfc (i := 0) (by simp)
          refine ⟨fidp, Rf1, hcell1, ?_⟩
          have hfidNe : fidp ≠ 0#64 := by
            cases fid with
            | anonymous => rw [hfid]; decide
            | str _ _ | num _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
          dsimp only [lkLctxFindDeclSpec]
          rw [ite_eq_right (fun h => h.elim cfg.base.tc8Ne hfidNe)]
          refine ⟨LiveNatIn H, fid, dyn.head, dyn.numIdx, cfg.base.pool, nodes, Rlc,
            lkNatPairCompat_of_liveHeapInv hinv htc.1, lkNameMemAt_det_of_wf hwf,
            liveNameIn_to_lkNameMemAt hinv hfid, hRlc, hchainAt, ?_⟩
          by_cases hd0 : lkLctxChainLookup fid.hash fid nodes = 0#64
          · rw [ite_eq_left hd0]; exact hQ 0#32 m hmOrig
          · rw [ite_eq_right hd0]; exact ih hrest

/-- **Verbatim Discharge 2 (`lctxValidateFvars_ok` in `SfAssemblyStructAlgExt`):**
Discharges `SfAssemblyStructAlgExt.lctxValidateFvars_ok` **100% VERBATIM** on unmodified
`SfAssemblyInvH` directly inside zero-shadowing `sfFullCompiledTcEnv Ψ` (`0` extra hyps,
`0` `Γrem`!)! -/
theorem sfRemExtKill_lctxValidateFvars_struct_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H FrBase Fr Δ lps k num fvars cap} {ptrs : List (BitVec 64)} {m : Mem 64} {Q : Post [i32]}
    (hof : objVecFrameF sfAssemblyFrameOps FrBase fvars cap ptrs Fr)
    (hnum : num.toNat = ptrs.length)
    (hfvs : ∀ (i : Nat) (hi : i < ptrs.length), ∃ fid, LiveExprIn H ptrs[i] (.fvar fid))
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (hQ : ∀ ok m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' → Q (ok, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_validate_fvars" [i64, i64, i64] [i32]
      (cfg.base.tc + 8#64, num, fvars, ()) m Q (fun _ _ _ _ => False) := by
  have hfit := UnivTcDefEqStructCastBWpBase.objVecFrameF_fit hof
  by_cases hf0 : fvars = 0#64
  · exact lctxValidateFvars_raw_ok_r (ptrs := ptrs) (Rf := fun _ => True) hm
      (fun _ hne => absurd hf0 hne) hQ
  · have h1 := hof.1; dsimp only [objVecFrame, sfAssemblyFrameOps] at h1
    rw [ite_eq_right hf0] at h1
    obtain ⟨_, capB, _, _, _, hfrEq⟩ := h1
    have hmA : ∃ Rf, (array64 fvars ptrs ⋆ Rf) m := by
      rcases hm with ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hmem⟩, _, _⟩
      rw [hfrEq] at hmem; dsimp only [TcFrame.pushAlloc, UnivTcDefEqStructWpBase.u64VecMem] at hmem
      exact ⟨_, by fperm hmem⟩
    obtain ⟨Rf, hRf⟩ := hmA
    exact lctxValidateFvars_raw_ok_r (ptrs := ptrs) (Rf := Rf) hm
      (fun _ _ => ⟨hnum.symm, by omega, hRf, fun i hi => let ⟨fid, h⟩ := hfvs i hi; ⟨.fvar fid, h⟩⟩)
      hQ

/-- **Verbatim Discharge 3 (`validateFvars_ok` in `SfAssemblyInferAlgExt`):**
Discharges `SfAssemblyInferAlgExt.validateFvars_ok` **100% VERBATIM** on unmodified
`SfAssemblyInvH4a` directly inside zero-shadowing `sfFullCompiledTcEnv Ψ` (`0` extra hyps,
`0` `Γrem`!)! -/
theorem sfRemExtKill_validateFvars_infer_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H Fr ext head P Δ lps k fd fs fc fCapB fvPtrs fvs m} {Q : Post [i32]}
    (hm : SfAssemblyInvH4a cfg Ψ H
      (sfFrUpd4a Fr ext head (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
      Δ lps k m)
    (hrel : ListRel (LiveExprIn H) fvPtrs fvs)
    (hQ : ∀ r m', SfAssemblyInvH4a cfg Ψ H
      (sfFrUpd4a Fr ext head (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P))
      Δ lps k m' → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_validate_fvars" [i64, i64, i64] [i32]
      (cfg.base.tc + 8#64, fs, fd, ()) m Q (fun _ _ _ _ => False) := by
  have hEx : fs ≠ 0#64 → fd ≠ 0#64 →
      fvPtrs.length = fs.toNat ∧ fvPtrs.length * 8 < 2 ^ 64 ∧
      ∃ Rf, (array64 fd fvPtrs ⋆ Rf) m := by
    intro hfs0 hfd0
    have hsp := sfAssemblyInvH_sep_P.mp hm
    obtain ⟨_, _, _, _, _, hvp⟩ := sep_iff.mp hsp
    obtain ⟨_, _, _, _, hv, _⟩ := sep_iff.mp hvp
    by_cases hfc0 : fc = 0#64
    · simp only [UnivTcInferCoreWpDefs.u64VecMem, hfc0, ↓reduceIte] at hv
      exact absurd hv.1 hfd0
    · simp only [UnivTcInferCoreWpDefs.u64VecMem, hfc0, ↓reduceIte] at hv
      rcases hv with ⟨_, _, hlen, hszLe, hcapMax, _, _, hcapB, hfit, _⟩
      refine ⟨hlen, by omega, ?_⟩
      obtain ⟨m1, m2, hu, hd, _, hvp2⟩ := sep_iff.mp hsp
      obtain ⟨mV, mP, huV, hdV, hv2, _⟩ := sep_iff.mp hvp2
      simp only [UnivTcInferCoreWpDefs.u64VecMem, hfc0, ↓reduceIte] at hv2
      obtain ⟨mA, mR, huA, hdA, hA, _⟩ := sep_iff.mp hv2.2.2.2.2.2.2.2.2.2
      exact ⟨Eq mR ⋆ Eq mP ⋆ Eq m1, by
        have h1 : (array64 fd fvPtrs ⋆ Eq mR) mV := sep_iff.mpr ⟨mA, mR, huA, hdA, hA, rfl⟩
        have h2 : ((array64 fd fvPtrs ⋆ Eq mR) ⋆ Eq mP) m2 :=
          sep_iff.mpr ⟨mV, mP, huV, hdV, h1, rfl⟩
        have h3 : (Eq m1 ⋆ ((array64 fd fvPtrs ⋆ Eq mR) ⋆ Eq mP)) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h2⟩
        fperm h3⟩
  have hlive : ∀ (i : Nat) (hi : i < fvPtrs.length), ∃ eE, LiveExprIn H fvPtrs[i] eE := by
    suffices ∀ {ps : List (BitVec 64)} {es : List LkExpr}, ListRel (LiveExprIn H) ps es →
        ∀ (i : Nat) (hi : i < ps.length), ∃ eE, LiveExprIn H ps[i] eE from this hrel
    intro ps es hr; induction hr with
    | nil => intro _ hi; cases hi
    | cons h1 _ ih =>
      intro i hi; cases i with
      | zero => exact ⟨_, h1⟩
      | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)
  by_cases hfs0 : fs = 0#64
  · exact lctxValidateFvars_raw_ok_r (ptrs := fvPtrs) (Rf := emp) hm
      (fun h => absurd hfs0 h) hQ
  · by_cases hfd0 : fd = 0#64
    · exact lctxValidateFvars_raw_ok_r (ptrs := fvPtrs) (Rf := emp) hm
        (fun _ h => absurd hfd0 h) hQ
    · obtain ⟨hlen, hfit, Rf, hRf⟩ := hEx hfs0 hfd0
      exact lctxValidateFvars_raw_ok_r (ptrs := fvPtrs) (Rf := Rf) hm
        (fun _ _ => ⟨hlen, hfit, hRf, hlive⟩) hQ

/-- **Verbatim Discharge 4 (`u64VecAlloc_grow_ok` in `SfAssemblyStructAlgExt`):**
Discharges `SfAssemblyStructAlgExt.u64VecAlloc_grow_ok` (BOTH fresh `data = 0#64` AND
byte-copying grow `data ≠ 0#64`!) **100% VERBATIM** on unmodified `SfAssemblyInvH` directly
inside zero-shadowing `sfFullCompiledTcEnv Ψ` (`0` extra hyps, `0` `Γrem`!)! -/
theorem sfRemExtKill_u64VecAlloc_grow_struct_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H FrBase Fr Δ lps k data cap ncap xs m} {Q : Post [i64]}
    (hof : objVecFrameF sfAssemblyFrameOps FrBase data cap xs Fr)
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (hnc0 : ncap ≠ 0#64) (hxsLe : xs.length ≤ ncap.toNat)
    (h8nc : 8 * ncap.toNat < 2 ^ 64)
    (hQ : ∀ raw m',
      ((raw = 0#64 ∧ SfAssemblyInvH cfg Ψ H Fr Δ lps k m') ∨
       (raw ≠ 0#64 ∧ ∃ Fr', objVecFrameF sfAssemblyFrameOps FrBase raw ncap xs Fr' ∧
         SfAssemblyInvH cfg Ψ H Fr' Δ lps k m')) → Q (raw, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]
      (cfg.base.rt, data, ncap, ()) m Q (fun _ _ _ _ => False) := by
  have hmOrig := hm
  apply lkTcStateLiveCert_has_st_r (by
    dsimp only [lkTcStateClosedSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  dsimp only [lkTcU64VecAllocSpec]
  by_cases hbig : (0x01000000#64 : BitVec 64).ult ncap = true
  · rw [ite_eq_left hbig]; exact hQ 0#64 m (Or.inl ⟨rfl, hmOrig⟩)
  · rw [ite_eq_right hbig]
    have hncLeMax : ncap.toNat ≤ 0x01000000 := by
      have hf := Bool.eq_false_iff.mpr hbig
      simp only [BitVec.ult, decide_eq_false_iff_not] at hf
      have h1 : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      omega
    have hshl : (ncap <<< (3 : Nat)).toNat = 8 * ncap.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    have hshlNe : ncap <<< (3 : Nat) ≠ 0#64 := fun h => hnc0 (BitVec.eq_of_toNat_eq (by
      have := congrArg BitVec.toNat h; rw [hshl] at this
      simp only [BitVec.toNat_ofNat] at this; change ncap.toNat = 0; omega))
    rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz,
      hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩, hw, hp⟩
    have hHeadEq : ∀ h, Fr.headPin = some h → h = dyn.head := fun h hh => by
      obtain ⟨R0, hR0⟩ := hp h hh
      exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
        (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
    let P_tc : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ
    by_cases hd0 : data = 0#64
    · rw [ite_eq_left hd0]
      have hof1 := hof.1; dsimp only [objVecFrame, sfAssemblyFrameOps] at hof1
      rw [ite_eq_left hd0] at hof1; rcases hof1 with ⟨hxsNil, _, hfrEq⟩
      subst hxsNil
      refine lkTwoZoneExt_malloc_buf (F := P_tc ⋆ Fr.tcFr.mem)
        (by dsimp only [P_tc]; fperm hmem) fun raw m' hres => ?_
      rcases hres with ⟨rfl, hm'⟩ |
        ⟨newCap, hraw0, _, hnewLe, _, h16, _, hfit, hrawNone, _, hm'⟩
      · refine hQ 0#64 m' (Or.inl ⟨rfl, ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA,
          hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc,
          hLu, hlp, hng, by dsimp only [P_tc] at hm'; fperm hm'⟩, hw, fun h hh => ?_⟩⟩)
        rw [hHeadEq h hh]; dsimp only [P_tc] at hm'; unfold lkTypeCheckerMem lkLocalCtxMem at hm'
        exact ⟨_, by fperm hm'⟩
      · have hCsNone : cs.bufLive raw = none := by
          cases hc : cs.bufLive raw with
          | none => rfl
          | some c => unfold allocMapUnion at hrawNone; rw [hc] at hrawNone; cases hrawNone
        have hANone : Fr.tcFr.allocs raw = none := by
          unfold allocMapUnion at hrawNone; rwa [hCsNone] at hrawNone
        have hANoneBase : FrBase.tcFr.allocs raw = none := by rwa [← hfrEq]
        have hdisj' :
            ∀ p, cs.bufLive p = none ∨ (FrBase.tcFr.allocs.insert raw newCap) p = none := by
          intro p; by_cases hpR : p = raw
          · subst hpR; exact Or.inl hCsNone
          · rw [AllocMap.insert_ne _ hpR, ← hfrEq]; exact hdisjA p
        have hUnionEq : allocMapUnion cs.bufLive (FrBase.tcFr.allocs.insert raw newCap) =
            (allocMapUnion cs.bufLive Fr.tcFr.allocs).insert raw newCap := by
          funext q; unfold allocMapUnion; by_cases hq : q = raw
          · subst hq; rw [hCsNone, AllocMap.insert_self, AllocMap.insert_self]
          · rw [AllocMap.insert_ne _ hq, AllocMap.insert_ne _ hq, hfrEq]
        let Fr' : SfAssemblyFrame :=
          ⟨FrBase.tcFr.pushAlloc raw newCap (UnivTcDefEqStructWpBase.u64VecMem raw newCap []),
           FrBase.headPin⟩
        have hFr'Pin : Fr'.headPin = Fr.headPin := by
          have h2 := hof.2; rw [h2]; rfl
        have hof' : objVecFrameF sfAssemblyFrameOps FrBase raw ncap [] Fr' := by
          refine ⟨?_, rfl⟩
          dsimp only [objVecFrame, sfAssemblyFrameOps, Fr']; rw [ite_eq_right hraw0]
          exact ⟨hANoneBase, newCap, by omega, by omega, Nat.zero_le _, rfl⟩
        have hmVec : (UnivTcDefEqStructWpBase.u64VecMem raw newCap [] ⋆
            (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
              (allocMapUnion cs.bufLive Fr'.tcFr.allocs) ⋆ P_tc ⋆ FrBase.tcFr.mem)) m' := by
          dsimp only [Fr', TcFrame.pushAlloc]; rw [hUnionEq, ← hfrEq]
          unfold UnivTcDefEqStructWpBase.u64VecMem
          simp only [array64, List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
          fperm hm'
        refine hQ raw m' (Or.inr ⟨hraw0, Fr', hof', ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm,
          hdisj', hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch,
          hLc, hLu, hlp, hng, by
            dsimp only [Fr', TcFrame.pushAlloc, P_tc] at hmVec ⊢; fperm hmVec⟩,
          hw, fun h hh => ?_⟩⟩)
        rw [hFr'Pin] at hh; rw [hHeadEq h hh]; dsimp only [P_tc] at hmVec
        unfold lkTypeCheckerMem lkLocalCtxMem at hmVec; exact ⟨_, by fperm hmVec⟩
    · rw [ite_eq_right hd0]
      have hof1 := hof.1; dsimp only [objVecFrame, sfAssemblyFrameOps] at hof1
      rw [ite_eq_right hd0] at hof1
      obtain ⟨hBaseNone, capB, hcapGe, hcapLt, hxsCap, hfrEq⟩ := hof1
      have hCsNone : cs.bufLive data = none := by
        rcases hdisjA data with h1 | h2
        · exact h1
        · rw [hfrEq] at h2; simp [TcFrame.pushAlloc] at h2
      have hdisjBase : ∀ p, cs.bufLive p = none ∨ FrBase.tcFr.allocs p = none := fun p => by
        by_cases hpD : p = data
        · subst hpD; exact Or.inl hCsNone
        · rcases hdisjA p with h1 | h2
          · exact Or.inl h1
          · rw [hfrEq] at h2; dsimp only [TcFrame.pushAlloc] at h2
            rw [AllocMap.insert_ne _ hpD] at h2; exact Or.inr h2
      have hExtNone : allocMapUnion cs.bufLive FrBase.tcFr.allocs data = none := by
        unfold allocMapUnion; rw [hCsNone, hBaseNone]
      have hUnionEq : allocMapUnion cs.bufLive Fr.tcFr.allocs =
          (allocMapUnion cs.bufLive FrBase.tcFr.allocs).insert data capB := by
        rw [hfrEq]; funext q; unfold allocMapUnion; dsimp only [TcFrame.pushAlloc]
        by_cases hq : q = data
        · subst hq; rw [hCsNone, AllocMap.insert_self, AllocMap.insert_self]
        · rw [AllocMap.insert_ne _ hq, AllocMap.insert_ne _ hq]
      obtain ⟨tl, htlLen, hmBs⟩ := u64VecMem_unpack_bytes_r (by omega) hcapLt
        (by rw [hfrEq] at hmem; dsimp only [TcFrame.pushAlloc] at hmem
            dsimp only [P_tc]; fperm hmem :
          (UnivTcDefEqStructWpBase.u64VecMem data capB xs ⋆
            (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
              (allocMapUnion cs.bufLive (FrBase.tcFr.allocs.insert data capB)) ⋆
              P_tc ⋆ FrBase.tcFr.mem)) m)
      have hUnionEq0 : allocMapUnion cs.bufLive (FrBase.tcFr.allocs.insert data capB) =
          (allocMapUnion cs.bufLive FrBase.tcFr.allocs).insert data capB := by
        rw [← hUnionEq, hfrEq]; rfl
      rw [hUnionEq0] at hmBs
      refine lkTwoZoneExt_realloc_buf_max hd0 hshlNe htlLen hExtNone (by fperm hmBs)
        fun raw m' hres => ?_
      rcases hres with ⟨rfl, hm'⟩ |
        ⟨newCap, bs', hraw0, _, hnewLe, _, h16, _, hfit, hrawNone, hbs'Len, htake, hm'⟩
      · have hmVec := bytes_pack_u64VecMem_r (xs := xs) (by omega) hcapLt htlLen
          (by rw [List.take_append_of_le_length (by rw [bytes64_length]; exact Nat.le_refl _),
                  List.take_of_length_le (by rw [bytes64_length]; exact Nat.le_refl _)])
          (by fperm hm' : (bytes data (bytes64 xs ++ tl) ⋆ _) m')
        rw [← hUnionEq0] at hmVec
        refine hQ 0#64 m' (Or.inl ⟨rfl, ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA,
          hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc,
          hLu, hlp, hng, by rw [hfrEq]; dsimp only [TcFrame.pushAlloc, P_tc] at hmVec ⊢
                            fperm hmVec⟩, hw, fun h hh => ?_⟩⟩)
        rw [hHeadEq h hh]; dsimp only [P_tc] at hmVec
        unfold lkTypeCheckerMem lkLocalCtxMem at hmVec
        exact ⟨_, by fperm hmVec⟩
      · have hCsNoneR : cs.bufLive raw = none := by
          cases hc : cs.bufLive raw with
          | none => rfl
          | some c => unfold allocMapUnion at hrawNone; rw [hc] at hrawNone; cases hrawNone
        have hBaseNoneR : FrBase.tcFr.allocs raw = none := by
          unfold allocMapUnion at hrawNone; rwa [hCsNoneR] at hrawNone
        have hdisj' :
            ∀ p, cs.bufLive p = none ∨ (FrBase.tcFr.allocs.insert raw newCap) p = none := by
          intro p; by_cases hpR : p = raw
          · subst hpR; exact Or.inl hCsNoneR
          · rw [AllocMap.insert_ne _ hpR]; exact hdisjBase p
        have hUnionEq' : allocMapUnion cs.bufLive (FrBase.tcFr.allocs.insert raw newCap) =
            (allocMapUnion cs.bufLive FrBase.tcFr.allocs).insert raw newCap := by
          funext q; unfold allocMapUnion; by_cases hq : q = raw
          · subst hq; rw [hCsNoneR, AllocMap.insert_self, AllocMap.insert_self]
          · rw [AllocMap.insert_ne _ hq, AllocMap.insert_ne _ hq]
        have hpre : bs'.take (8 * xs.length) = bytes64 xs := by
          have hmin : 8 * xs.length ≤ min capB (ncap <<< (3 : Nat)).toNat := by
            rw [hshl]; omega
          have h1 := congrArg (List.take (8 * xs.length)) htake
          rw [List.take_take, List.take_take, Nat.min_eq_left hmin] at h1
          rw [h1, List.take_append_of_le_length (by rw [bytes64_length]; exact Nat.le_refl _),
            List.take_of_length_le (by rw [bytes64_length]; exact Nat.le_refl _)]
        have hmVec := bytes_pack_u64VecMem_r (xs := xs) (by rw [hshl] at hnewLe; omega)
          (by omega) hbs'Len hpre (by fperm hm' : (bytes raw bs' ⋆ _) m')
        let Fr' : SfAssemblyFrame :=
          ⟨FrBase.tcFr.pushAlloc raw newCap (UnivTcDefEqStructWpBase.u64VecMem raw newCap xs),
           FrBase.headPin⟩
        have hFr'Pin : Fr'.headPin = Fr.headPin := by rw [hof.2]; rfl
        have hof' : objVecFrameF sfAssemblyFrameOps FrBase raw ncap xs Fr' := by
          refine ⟨?_, rfl⟩
          dsimp only [objVecFrame, sfAssemblyFrameOps, Fr']; rw [ite_eq_right hraw0]
          exact ⟨hBaseNoneR, newCap, by rw [hshl] at hnewLe; exact hnewLe, by omega, hxsLe, rfl⟩
        refine hQ raw m' (Or.inr ⟨hraw0, Fr', hof', ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm,
          hdisj', hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch,
          hLc, hLu, hlp, hng, by
            dsimp only [Fr', TcFrame.pushAlloc, P_tc] at hmVec ⊢; rw [hUnionEq']; fperm hmVec⟩,
          hw, fun h hh => ?_⟩⟩)
        rw [hFr'Pin] at hh; rw [hHeadEq h hh]; dsimp only [P_tc] at hmVec
        unfold lkTypeCheckerMem lkLocalCtxMem at hmVec; exact ⟨_, by fperm hmVec⟩

/-- **Verbatim Discharge 5 (`u64VecAlloc_grow_ok` in `SfAssemblyInferAlgExt`):**
Discharges `SfAssemblyInferAlgExt.u64VecAlloc_grow_ok` **100% VERBATIM** on unmodified
`SfAssemblyInvH4a` directly inside zero-shadowing `sfFullCompiledTcEnv Ψ` (`0` extra hyps,
`0` `Γrem`!)! -/
theorem sfRemExtKill_u64VecAlloc_grow_infer_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H Fr extBase head P Δ lps k data sz cap capB ptrs ncap m} {Q : Post [i64]}
    (hnone : cap ≠ 0#64 → extBase data = none)
    (hm : SfAssemblyInvH4a cfg Ψ H
      (sfFrUpd4a Fr (allocMapAdd extBase data cap capB) head
        (UnivTcInferCoreWpDefs.u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m)
    (hcapLt : cap.toNat < ncap.toNat) (hnc8 : ncap.toNat * 8 < 2 ^ 64)
    (hQ : ∀ raw m',
      (raw = 0#64 → SfAssemblyInvH4a cfg Ψ H
        (sfFrUpd4a Fr (allocMapAdd extBase data cap capB) head
          (UnivTcInferCoreWpDefs.u64VecMem data sz cap capB ptrs ⋆ P)) Δ lps k m') →
      (raw ≠ 0#64 → ∃ newCapB, ncap.toNat * 8 ≤ newCapB ∧
        newCapB ≤ max capB (allocCap (ncap.toNat * 8)) ∧ 16 ≤ newCapB ∧ newCapB % 16 = 0 ∧
        extBase raw = none ∧
        SfAssemblyInvH4a cfg Ψ H
          (sfFrUpd4a Fr (allocMapAdd extBase raw ncap newCapB) head
            (UnivTcInferCoreWpDefs.u64VecMem raw sz ncap newCapB ptrs ⋆ P)) Δ lps k m') →
      Q (raw, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]
      (cfg.base.rt, data, ncap, ()) m Q (fun _ _ _ _ => False) := by
  have hmOrig := hm
  apply lkTcStateLiveCert_has_st_r (by
    dsimp only [lkTcStateClosedSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  dsimp only [lkTcU64VecAllocSpec]
  by_cases hbig : (0x01000000#64 : BitVec 64).ult ncap = true
  · rw [ite_eq_left hbig]; exact hQ 0#64 m (fun _ => hmOrig) (fun h => absurd rfl h)
  · rw [ite_eq_right hbig]
    have hncLeMax : ncap.toNat ≤ 0x01000000 := by
      have hf := Bool.eq_false_iff.mpr hbig
      simp only [BitVec.ult, decide_eq_false_iff_not] at hf
      have h1 : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      omega
    have hnc0 : ncap ≠ 0#64 := fun h => by subst h; simp at hcapLt
    have hshl : (ncap <<< (3 : Nat)).toNat = ncap.toNat * 8 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    have hshlNe : ncap <<< (3 : Nat) ≠ 0#64 := fun h => hnc0 (BitVec.eq_of_toNat_eq (by
      have := congrArg BitVec.toNat h; rw [hshl] at this
      simp only [BitVec.toNat_ofNat] at this; change ncap.toNat = 0; omega))
    rcases hm with ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz,
      hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩, hw, hp⟩
    dsimp only [sfEmbed4a, sfFrUpd4a] at hdisjA hmem
    have hHeadEq : head = dyn.head := by
      obtain ⟨R0, hR0⟩ := hp head rfl
      exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
        (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
    let P_tc : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ
    by_cases hc0 : cap = 0#64
    · subst hc0
      have hvecP : (UnivTcInferCoreWpDefs.u64VecMem data sz 0#64 capB ptrs ⋆
          (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
            (allocMapUnion cs.bufLive (allocMapAdd extBase data 0#64 capB)) ⋆ P_tc ⋆
            P ⋆ Fr.1.mem)) m := by dsimp only [P_tc]; fperm hmem
      obtain ⟨_, _, _, _, hv0, _⟩ := sep_iff.mp hvecP
      simp only [UnivTcInferCoreWpDefs.u64VecMem, ↓reduceIte] at hv0
      rcases hv0 with ⟨rfl, rfl, rfl, _⟩
      rw [ite_eq_left rfl]
      dsimp only [allocMapAdd] at hdisjA hmem; rw [ite_eq_left rfl] at hdisjA hmem
      have hmClean : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
          (allocMapUnion cs.bufLive extBase) ⋆ (P_tc ⋆ P ⋆ Fr.1.mem)) m := by
        have h1 : (emp ⋆ (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
            (allocMapUnion cs.bufLive extBase) ⋆ (P_tc ⋆ P ⋆ Fr.1.mem))) m := by
          refine sep_mono (P := UnivTcInferCoreWpDefs.u64VecMem 0#64 0#64 0#64 capB [])
            (fun _ h => by
              simp only [UnivTcInferCoreWpDefs.u64VecMem, ↓reduceIte] at h; exact h.2.2.2)
            (by dsimp only [P_tc]; fperm hmem)
        rwa [emp_sep] at h1
      refine lkTwoZoneExt_malloc_buf hmClean fun raw m' hres => ?_
      rcases hres with ⟨rfl, hm'⟩ |
        ⟨newCap, hraw0, hrawAl, hnewLe, hnewEq, h16, hcapAl, hfit, hrawNone, _, hm'⟩
      · refine hQ 0#64 m' (fun _ => ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, ?_,
          hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc,
          hLu, hlp, hng, ?_⟩, hw, fun h hh => ?_⟩) (fun h => absurd rfl h)
        · dsimp only [sfEmbed4a, sfFrUpd4a, allocMapAdd]; rw [ite_eq_left rfl]; exact hdisjA
        · dsimp only [sfEmbed4a, sfFrUpd4a, allocMapAdd, P_tc] at hm' ⊢
          rw [ite_eq_left rfl]
          have h1 : (UnivTcInferCoreWpDefs.u64VecMem 0#64 0#64 0#64 capB [] ⋆
              (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive extBase) ⋆
                P_tc ⋆ P ⋆ Fr.1.mem)) m' := by
            rw [show UnivTcInferCoreWpDefs.u64VecMem 0#64 0#64 0#64 capB [] = emp by
              funext m0; simp [UnivTcInferCoreWpDefs.u64VecMem]]
            rw [emp_sep]; dsimp only [P_tc]; fperm hm'
          dsimp only [P_tc] at h1; fperm h1
        · cases hh; rw [hHeadEq]; dsimp only [P_tc] at hm'
          unfold lkTypeCheckerMem lkLocalCtxMem at hm'; exact ⟨_, by fperm hm'⟩
      · have hCsNone : cs.bufLive raw = none := by
          cases hc : cs.bufLive raw with
          | none => rfl
          | some c => unfold allocMapUnion at hrawNone; rw [hc] at hrawNone; cases hrawNone
        have hExtNone : extBase raw = none := by
          unfold allocMapUnion at hrawNone; rwa [hCsNone] at hrawNone
        have hdisj' :
            ∀ p, cs.bufLive p = none ∨ (allocMapAdd extBase raw ncap newCap) p = none := by
          intro p; dsimp only [allocMapAdd]; rw [ite_eq_right hnc0]
          by_cases hpR : p = raw
          · subst hpR; exact Or.inl hCsNone
          · rw [AllocMap.insert_ne _ hpR]; exact hdisjA p
        have hUnionEq : allocMapUnion cs.bufLive (allocMapAdd extBase raw ncap newCap) =
            (allocMapUnion cs.bufLive extBase).insert raw newCap := by
          funext q; unfold allocMapUnion allocMapAdd; rw [ite_eq_right hnc0]
          by_cases hq : q = raw
          · subst hq; rw [hCsNone, AllocMap.insert_self, AllocMap.insert_self]
          · rw [AllocMap.insert_ne _ hq, AllocMap.insert_ne _ hq]
        have hvec' : (UnivTcInferCoreWpDefs.u64VecMem raw 0#64 ncap newCap [] ⋆
            (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
              (allocMapUnion cs.bufLive (allocMapAdd extBase raw ncap newCap)) ⋆
              P_tc ⋆ P ⋆ Fr.1.mem)) m' := by
          rw [hUnionEq]
          refine sep_mono (P := region raw newCap) (fun _ hr => ?_) (by fperm hm')
          simp only [UnivTcInferCoreWpDefs.u64VecMem, hnc0, ↓reduceIte]
          refine ⟨hraw0, hrawAl, rfl, Nat.zero_le _, hncLeMax, h16, hcapAl,
            by rw [hshl] at hnewLe; exact hnewLe, hfit, ?_⟩
          simp only [array64, show (0#64 : BitVec 64) * 8#64 = 0#64 by decide, BitVec.add_zero,
            show (0#64 : BitVec 64).toNat * 8 = 0 by decide, Nat.sub_zero, emp_sep]
          exact hr
        refine hQ raw m' (fun h => absurd h hraw0) fun _ =>
          ⟨newCap, by rw [hshl] at hnewLe; exact hnewLe,
            by rw [hnewEq, hshl]; exact Nat.le_max_right _ _, h16, hcapAl, hExtNone,
            ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj', hwfH, hndH, htc, hmpz, hmpzB,
              hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng,
              by dsimp only [sfEmbed4a, sfFrUpd4a, P_tc] at hvec' ⊢; fperm hvec'⟩, hw,
              fun h hh => by
                cases hh; rw [hHeadEq]; dsimp only [P_tc] at hvec'
                unfold lkTypeCheckerMem lkLocalCtxMem at hvec'; exact ⟨_, by fperm hvec'⟩⟩⟩
    · have hvecP : (UnivTcInferCoreWpDefs.u64VecMem data sz cap capB ptrs ⋆
          (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
            (allocMapUnion cs.bufLive (allocMapAdd extBase data cap capB)) ⋆ P_tc ⋆
            P ⋆ Fr.1.mem)) m := by dsimp only [P_tc]; fperm hmem
      obtain ⟨mV, mRest, huV, hdV, hv0, hRest⟩ := sep_iff.mp hvecP
      simp only [UnivTcInferCoreWpDefs.u64VecMem, hc0, ↓reduceIte] at hv0
      rcases hv0 with ⟨hd0, _, hlenP, hszLe, _, h16Old, _, hcapBGe, hfitOld, hvMem⟩
      rw [ite_eq_right hd0]
      have hBaseNone := hnone hc0
      dsimp only [allocMapAdd] at hdisjA hmem; rw [ite_eq_right hc0] at hdisjA hmem
      have hCsNone : cs.bufLive data = none := by
        rcases hdisjA data with h1 | h2
        · exact h1
        · rw [AllocMap.insert_self] at h2; cases h2
      have hdisjBase : ∀ p, cs.bufLive p = none ∨ extBase p = none := fun p => by
        by_cases hpD : p = data
        · subst hpD; exact Or.inl hCsNone
        · rcases hdisjA p with h1 | h2
          · exact Or.inl h1
          · rw [AllocMap.insert_ne _ hpD] at h2; exact Or.inr h2
      have hExtNone : allocMapUnion cs.bufLive extBase data = none := by
        unfold allocMapUnion; rw [hCsNone, hBaseNone]
      have hUnionEq : allocMapUnion cs.bufLive (extBase.insert data capB) =
          (allocMapUnion cs.bufLive extBase).insert data capB := by
        funext q; unfold allocMapUnion; by_cases hq : q = data
        · subst hq; rw [hCsNone, AllocMap.insert_self, AllocMap.insert_self]
        · rw [AllocMap.insert_ne _ hq, AllocMap.insert_ne _ hq]
      have hmulSz : data + sz * 8#64 = data + BitVec.ofNat 64 (8 * ptrs.length) := by
        rw [hlenP]; congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
          Nat.mul_comm]
      have hvMem' : UnivTcDefEqStructWpBase.u64VecMem data capB ptrs mV := by
        unfold UnivTcDefEqStructWpBase.u64VecMem
        rw [hmulSz, show sz.toNat * 8 = 8 * ptrs.length by omega] at hvMem; exact hvMem
      obtain ⟨tl, htlLen, hmBs⟩ := u64VecMem_unpack_bytes_r (by omega) (by omega)
        (sep_iff.mpr ⟨mV, mRest, huV, hdV, hvMem', hRest⟩)
      dsimp only [allocMapAdd] at hmBs; rw [ite_eq_right hc0, hUnionEq] at hmBs
      refine lkTwoZoneExt_realloc_buf_max hd0 hshlNe htlLen hExtNone (by fperm hmBs)
        fun raw m' hres => ?_
      rcases hres with ⟨rfl, hm'⟩ |
        ⟨newCap, bs', hraw0, hrawAl, hnewLe, hmaxCap, h16, hcapAl, hfit, hrawNone, hbs'Len,
          htake, hm'⟩
      · have hmVec := bytes_pack_u64VecMem_r (xs := ptrs) (by omega) (by omega) htlLen
          (by rw [List.take_append_of_le_length (by rw [bytes64_length]; exact Nat.le_refl _),
                  List.take_of_length_le (by rw [bytes64_length]; exact Nat.le_refl _)])
          (by fperm hm' : (bytes data (bytes64 ptrs ++ tl) ⋆ _) m')
        have hmV4a : (UnivTcInferCoreWpDefs.u64VecMem data sz cap capB ptrs ⋆
            (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
              (allocMapUnion cs.bufLive (allocMapAdd extBase data cap capB)) ⋆
              P_tc ⋆ P ⋆ Fr.1.mem)) m' := by
          dsimp only [allocMapAdd]; rw [ite_eq_right hc0, hUnionEq]
          refine sep_mono (P := UnivTcDefEqStructWpBase.u64VecMem data capB ptrs) (fun _ h => ?_)
            (by fperm hmVec)
          simp only [UnivTcInferCoreWpDefs.u64VecMem, hc0, ↓reduceIte]
          have hAl : data.toNat % 16 = 0 := by
            have := (sep_iff.mp hvecP).choose_spec.choose_spec.2.2.1
            simp only [UnivTcInferCoreWpDefs.u64VecMem, hc0, ↓reduceIte] at this; exact this.2.1
          have hCMax : cap.toNat ≤ 0x01000000 := by omega
          have hCAl : capB % 16 = 0 := by
            have := (sep_iff.mp hvecP).choose_spec.choose_spec.2.2.1
            simp only [UnivTcInferCoreWpDefs.u64VecMem, hc0, ↓reduceIte] at this
            exact this.2.2.2.2.2.2.1
          refine ⟨hd0, hAl, hlenP, hszLe, hCMax, h16Old, hCAl, hcapBGe, hfitOld, ?_⟩
          unfold UnivTcDefEqStructWpBase.u64VecMem at h
          rwa [hmulSz, show sz.toNat * 8 = 8 * ptrs.length by omega]
        refine hQ 0#64 m' (fun _ => ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, ?_,
          hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc,
          hLu, hlp, hng, by dsimp only [sfEmbed4a, sfFrUpd4a, P_tc] at hmV4a ⊢; fperm hmV4a⟩,
          hw, fun h hh => by
            cases hh; rw [hHeadEq]; dsimp only [P_tc] at hmV4a
            unfold lkTypeCheckerMem lkLocalCtxMem at hmV4a; exact ⟨_, by fperm hmV4a⟩⟩)
          (fun h => absurd rfl h)
        dsimp only [sfEmbed4a, sfFrUpd4a, allocMapAdd]; rw [ite_eq_right hc0]; exact hdisjA
      · have hCsNoneR : cs.bufLive raw = none := by
          cases hc : cs.bufLive raw with
          | none => rfl
          | some c => unfold allocMapUnion at hrawNone; rw [hc] at hrawNone; cases hrawNone
        have hBaseNoneR : extBase raw = none := by
          unfold allocMapUnion at hrawNone; rwa [hCsNoneR] at hrawNone
        have hdisj' :
            ∀ p, cs.bufLive p = none ∨ (allocMapAdd extBase raw ncap newCap) p = none := by
          intro p; dsimp only [allocMapAdd]; rw [ite_eq_right hnc0]
          by_cases hpR : p = raw
          · subst hpR; exact Or.inl hCsNoneR
          · rw [AllocMap.insert_ne _ hpR]; exact hdisjBase p
        have hUnionEq' : allocMapUnion cs.bufLive (allocMapAdd extBase raw ncap newCap) =
            (allocMapUnion cs.bufLive extBase).insert raw newCap := by
          funext q; unfold allocMapUnion allocMapAdd; rw [ite_eq_right hnc0]
          by_cases hq : q = raw
          · subst hq; rw [hCsNoneR, AllocMap.insert_self, AllocMap.insert_self]
          · rw [AllocMap.insert_ne _ hq, AllocMap.insert_ne _ hq]
        have hpre : bs'.take (8 * ptrs.length) = bytes64 ptrs := by
          have hmin : 8 * ptrs.length ≤ min capB (ncap <<< (3 : Nat)).toNat := by
            rw [hshl]; omega
          have h1 := congrArg (List.take (8 * ptrs.length)) htake
          rw [List.take_take, List.take_take, Nat.min_eq_left hmin] at h1
          rw [h1, List.take_append_of_le_length (by rw [bytes64_length]; exact Nat.le_refl _),
            List.take_of_length_le (by rw [bytes64_length]; exact Nat.le_refl _)]
        have hmVec := bytes_pack_u64VecMem_r (xs := ptrs) (by rw [hshl] at hnewLe; omega)
          (by omega) hbs'Len hpre (by fperm hm' : (bytes raw bs' ⋆ _) m')
        have hmulSzR : raw + sz * 8#64 = raw + BitVec.ofNat 64 (8 * ptrs.length) := by
          rw [hlenP]; congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
            Nat.mul_comm]
        have hmV4a : (UnivTcInferCoreWpDefs.u64VecMem raw sz ncap newCap ptrs ⋆
            (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
              (allocMapUnion cs.bufLive (allocMapAdd extBase raw ncap newCap)) ⋆
              P_tc ⋆ P ⋆ Fr.1.mem)) m' := by
          rw [hUnionEq']
          refine sep_mono (P := UnivTcDefEqStructWpBase.u64VecMem raw newCap ptrs) (fun _ h => ?_)
            (by fperm hmVec)
          simp only [UnivTcInferCoreWpDefs.u64VecMem, hnc0, ↓reduceIte]
          refine ⟨hraw0, hrawAl, hlenP, by omega, hncLeMax, h16, hcapAl,
            by rw [hshl] at hnewLe; exact hnewLe, hfit, ?_⟩
          unfold UnivTcDefEqStructWpBase.u64VecMem at h
          rwa [hmulSzR, show sz.toNat * 8 = 8 * ptrs.length by omega]
        refine hQ raw m' (fun h => absurd h hraw0) fun _ =>
          ⟨newCap, by rw [hshl] at hnewLe; exact hnewLe,
            by rw [hshl] at hmaxCap; exact hmaxCap, h16, hcapAl, hBaseNoneR,
            ⟨fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj', hwfH, hndH, htc, hmpz, hmpzB,
              hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng,
              by dsimp only [sfEmbed4a, sfFrUpd4a, P_tc] at hmV4a ⊢; fperm hmV4a⟩, hw,
              fun h hh => by
                cases hh; rw [hHeadEq]; dsimp only [P_tc] at hmV4a
                unfold lkTypeCheckerMem lkLocalCtxMem at hmV4a; exact ⟨_, by fperm hmV4a⟩⟩⟩

/-- **Typed `isBoolTrue` Discharge on Unmodified `SfAssemblyInvH` (`0` `Γrem`!):**
Real compiled `lk_tc_is_bool_true` directly inside zero-shadowing `sfFullCompiledTcEnv Ψ` on
unmodified `SfAssemblyInvH`! Notice `∃ A, HasTypeCastB ... e' A` is strictly necessary because
compiled `lk_tc_is_bool_true` does not check `us = []` (see `obstruct_isBoolTrue_untyped_us` in
`UnivTcRemExtKillSnap`). -/
theorem sfRemExtKill_isBoolTrue_typed_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k e e' m} {Q : Post [i32]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (hQ : ∀ r m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' →
      (r ≠ 0#32 → (∃ A, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A) →
        e' = vBoolCtor true) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_is_bool_true" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv := sfAssemblyInvH_to_liveHeapInv hm
  obtain ⟨eE, he, _, _, htr⟩ := hd
  apply lkTcStateLiveCert_has_st_r (by
    dsimp only [lkTcStateClosedSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  dsimp only [lkTcIsBoolTrueSpec]
  refine liveExpr_objTag_ctor hinv he fun t _ _ h4 _ _ => ?_; dsimp only
  by_cases ht4 : t ≠ 4#32
  · rw [ite_eq_left ht4]; exact hQ 0#32 m hm fun h _ => absurd rfl h
  · rw [ite_eq_right ht4]; obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not ht4)
    rcases he with ⟨nmp, usp, hc, hnm, _, _⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_; dsimp only
    cases nm with
    | anonymous => rw [hnm, ite_eq_left (by decide)]; exact hQ 0#32 m hm fun h _ => absurd rfl h
    | num _ _ =>
      rcases hnm with ⟨_, _, hnc, _, _⟩
      rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
      exact liveCtor_objTag hinv hnc (by decide)
        (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ 0#32 m hm fun h _ => absurd rfl h)
    | str pre bs =>
      rcases hnm with ⟨pp, sp, hnc, hpre, hs⟩
      rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
      refine liveCtor_objTag hinv hnc (by decide) (by
        dsimp only; rw [ite_eq_right (by decide)]
        refine liveCtor_ctorGet hinv hnc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
        refine lkAlg_liveName_isStr1 hinv hpre (by decide) fun isB hB => ?_; dsimp only
        by_cases hb0 : isB = 0#32
        · rw [ite_eq_left hb0]; exact hQ 0#32 m hm fun h _ => absurd rfl h
        · rw [ite_eq_right hb0]; obtain ⟨pbs, rfl, hpm⟩ := hB hb0
          refine liveCtor_ctorGet hinv hnc (i := 1) (v := sp) (by simp) (by decide) rfl ?_
          dsimp only
          refine lkAlg_liveStr_eqU64Le hinv hs (by decide) fun r hr =>
            hQ r m hm fun hr0 ⟨A, heT⟩ => ?_
          cases htr with
          | const _ =>
            have h1 := bytesMatch_dec_r (s := "Bool") (by decide) (by decide) hpm
            have h2 := bytesMatch_dec_r (s := "true") (by decide) (by decide) (hr hr0)
            have hnmEq : lkNameToVName (.str (.str .anonymous pbs) bs) = vNameBoolTrue := by
              rw [h1, h2]; rfl
            rw [hnmEq] at heT ⊢; rw [hMeta.bool_true_no_us heT]; rfl)

end


/-! ## 2. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfRemExtKill_nameIsNatOp_ok
#assert_std3 sfRemExtKill_lctxValidateFvars_struct_ok
#assert_std3 sfRemExtKill_validateFvars_infer_ok
#assert_std3 sfRemExtKill_u64VecAlloc_grow_struct_ok
#assert_std3 sfRemExtKill_u64VecAlloc_grow_infer_ok
#assert_std3 sfRemExtKill_isBoolTrue_typed_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase2
