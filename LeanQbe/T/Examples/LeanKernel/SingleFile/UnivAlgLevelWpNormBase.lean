/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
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
# Wave-E3 Real-Compiled Level Constructors & `finish_max` (`SingleFile/UnivAlgLevelWpNormBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) real compiled C0 WP proofs on
`LkTwoZoneExtInv` + exact `LkTempState` (ZERO `LkBaseWorld`!) for:

1. **Buffer Realloc & Grow Helpers:** `lkTwoZoneExt_realloc_any` and exact `LkTwoZoneExtInv`
   buffer-grow lemmas (`lkTwoZoneExt_grow_{realloc,U64Plus2,FramesPlus2,FramesEq}_wp`).
2. **Stealing Binary Level Constructors:** `lk_level_mk_max_raw_ext_wp` &
   `lk_level_mk_imax_raw_ext_wp` (`lkDecExtCoreSpec`), plus `lkTempState_mk_succ_step` &
   `lkTempState_mk_bin_step`.
3. **Allocating Level Helpers:** `lk_level_add_offset_twoZone_wp` and
   `lk_level_mk_imax_aux_twoZone_wp`.
4. **In-Place Sort, Subsumption, Dedup & Build:** `lk_level_finish_max_twoZone_wp` (exact RC
   tracking on `res`, ZERO `LkBaseWorld`, ZERO `lkLevelSize < 2^60`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase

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
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (liveCtor_objTag liveCtor_ctorGet)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLevelWpNormBase leaked arch imports: {arch.toList}"

local fc_simp_set! wpN := [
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

private theorem bv64_add1_n {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := bv64_add_nat h
private theorem bv64_sub1_n {a : BitVec 64} (h : 0 < a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 := bv64_sub1 h
private theorem bv64_ule_t_n {a b : BitVec 64} (h : a.toNat ≤ b.toNat) :
    a.ule b = true := by simp [BitVec.ule, h]

/-! ## 1. `LkTwoZoneExtInv` Realloc & Grow Helpers (Zero `LkBaseWorld`) -/

/-- General `c0MheapReallocSpec` wrapper on `LkTwoZoneExtInv` for any tracked non-null scratch
buffer `p` (`ext p = some oldCap`, `0 < oldCap`, `newSz ≠ 0#64`). -/
theorem lkTwoZoneExt_realloc_any {rt p newSz : BitVec 64} {oldCap : Nat} {bs : List UInt8}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hp0 : p ≠ 0#64) (hnsz0 : newSz ≠ 0#64) (hcapPos : 0 < oldCap)
    (hext : ext p = some oldCap) (hbsLen : bs.length = oldCap)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ bytes p bs ⋆ F) m)
    (hQ : ∀ np m',
      ((np = 0#64 ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ bytes p bs ⋆ F) m') ∨
       (∃ newCap bs', np ≠ 0#64 ∧ newSz.toNat ≤ newCap ∧ newCap < 2 ^ 64 ∧
         np.toNat + newCap < 2 ^ 64 ∧ (AllocMap.erase ext p) np = none ∧
         bs'.length = newCap ∧
         bs'.take (min oldCap newSz.toNat) = bs.take (min oldCap newSz.toNat) ∧
         (LkTwoZoneExtInv rt H LkPersistMap.empty
           (AllocMap.insert (AllocMap.erase ext p) np newCap) ⋆ bytes np bs' ⋆ F) m')) →
      Q (np, ()) m') :
    c0MheapReallocSpec (rt, p, newSz, ()) m Q X := by
  have heq : ext = AllocMap.insert (AllocMap.erase ext p) p oldCap := by
    funext q; by_cases h : q = p
    · subst h; simp [AllocMap.insert, hext]
    · simp [AllocMap.insert, AllocMap.erase, h]
  have hnone : AllocMap.erase ext p p = none := by simp [AllocMap.erase]
  rw [heq] at hm
  refine lkTwoZoneExt_realloc_buf hp0 hnsz0 hcapPos hbsLen hnone hm fun np m' hres => hQ np m' ?_
  rcases hres with ⟨rfl, hm'⟩ | ⟨newCap, bs', hnp0, hle, _, _, hfit, hnpNone, hlen, htk, hm'⟩
  · exact Or.inl ⟨rfl, heq ▸ hm'⟩
  · exact Or.inr ⟨newCap, bs', hnp0, hle, by omega, hfit, hnpNone, hlen, htk, hm'⟩

theorem lkTwoZoneExt_grow_realloc_wp {Γ : Env} {rt ptr nc sz : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {stride rawCap : Nat} {ws : List (BitVec 64)} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {onOomNull : Expr Val Cont [i64]} {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hp0 : ptr ≠ 0#64) (hrawPos : 0 < rawCap) (hext : ext ptr = some rawCap)
    (husedLe : 8 * ws.length ≤ stride * nc.toNat) (htot : 8 * ws.length + tail.length = rawCap)
    (hszVal : sz.toNat = stride * nc.toNat) (hszPos : 0 < sz.toNat)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ bytes ptr (bytes64 ws ++ tail) ⋆ F) m)
    (hNull : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      bytes ptr (bytes64 ws ++ tail) ⋆ F) m' → wp Γ Q X onOomNull m')
    (hOk : ∀ np newCap tail' m', np ≠ 0#64 → AllocMap.erase ext ptr np = none →
      stride * nc.toNat ≤ newCap → newCap < 2 ^ 64 → 8 * ws.length + tail'.length = newCap →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert
        (AllocMap.erase ext ptr) np newCap) ⋆
        bytes np (bytes64 ws ++ tail') ⋆ F) m' → wp Γ Q X (onOk nc np) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
      (Arg.var rt, Arg.var ptr, Arg.var sz, ()) fun np =>
      nCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun cz =>
      Expr.jnz (Arg.var cz) onOomNull (onOk nc np.1)) m := by
  have hbsLen : (bytes64 ws ++ tail).length = rawCap := by
    rw [List.length_append, bytes64_length]; omega
  have hszNe : sz ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; change sz.toNat = 0 at this; omega
  refine wpCall hRealloc <| lkTwoZoneExt_realloc_any hp0 hszNe hrawPos hext hbsLen hm
    fun np m' hres => ?_
  rcases hres with ⟨rfl, hm'⟩ | ⟨newCap, bs', hnp0, hnewLe, hnewLt, _, hnone', hbsLen', hpre', hm'⟩
  · fsimp [wpN]; exact jnz_p rfl (hNull m' hm')
  · dsimp only [vals, Arg.val] at hnewLe hpre' hnone' hm'
    rw [bytes_u64_realloc_eq hpre' (by omega) (by omega)] at hm'
    fsimp [wpN]; exact jnz_np hnp0 (hOk np newCap (bs'.drop (8 * ws.length)) m' hnp0 hnone'
      (by omega) hnewLt (by simp [List.length_drop, hbsLen']; omega) hm')

theorem lkTwoZoneExt_growU64Plus2_wp {Γ : Env} {rt fPtr aPtr pcap pPtr idx : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {fCap aCap pRawCap : Nat}
    {ws : List (BitVec 64)} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {onOomBound onOomNull : Expr Val Cont [i64]}
    {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hfresh : Alloc3Fresh ext fPtr aPtr pPtr) (hlen : ws.length = idx.toNat)
    (hcapPos : 0 < pcap.toNat) (hcapLe : pcap.toNat ≤ 0x01000000) (hidxLe : idx.toNat ≤ pcap.toNat)
    (hrawGe : 8 * pcap.toNat ≤ pRawCap) (hrawLt : pRawCap < 2 ^ 64)
    (htot : 8 * ws.length + tail.length = pRawCap)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
      bytes pPtr (bytes64 ws ++ tail) ⋆ F) m) (hBound : wp Γ Q X onOomBound m)
    (hNull : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
      bytes pPtr (bytes64 ws ++ tail) ⋆ F) m' → wp Γ Q X onOomNull m')
    (hOk : ∀ pcap' pPtr' pRawCap' tail' m', Alloc3Fresh ext fPtr aPtr pPtr' →
      idx.toNat + 2 ≤ pcap'.toNat → 0 < pcap'.toNat → pcap'.toNat ≤ 0x01000000 →
      8 * pcap'.toNat ≤ pRawCap' → pRawCap' < 2 ^ 64 →
      8 * ws.length + tail'.length = pRawCap' → 16 ≤ tail'.length →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 ws ++ tail') ⋆ F) m' → wp Γ Q X (onOk pcap' pPtr') m') :
    wp Γ Q X (eGrowU64Plus2 rt pcap pPtr idx onOomBound onOomNull onOk) m := by
  have hadd2 := bv64_add2 (a := idx) (by omega)
  by_cases hneed : pcap.toNat < idx.toNat + 2
  · have hnc := bv64_shl1_add2 hcapLe
    fsimp [wpN]; refine jnz_t (bv64_ult_t (by omega))
      (jnz_f (bv64_ule_f (a := (pcap <<< (1 : Nat)) + (2 : BitVec 64)) (b := pcap) (by omega)) ?_)
    by_cases hbig : 0x01000000 < 2 * pcap.toNat + 2
    · exact jnz_t (bv64_ult_t (by change 0x01000000 < _; omega)) hBound
    · refine jnz_f (bv64_ult_f (by change ¬ 0x01000000 < _; omega)) <|
        lkTwoZoneExt_grow_realloc_wp (stride := 8) hRealloc hfresh.2.2.1 (by omega)
          (allocMap3_lookup hfresh).2.2 (by omega) htot
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hm hNull
          fun np newCap tail' m' hnp0 hnone hnewGe hnewLt htot' hm' => by
            obtain ⟨hfr', heq'⟩ := allocMap3_realloc_p (newCap := newCap) hfresh hnp0 hnone
            rw [heq'] at hm'
            exact hOk _ np newCap tail' m' hfr' (by omega) (by omega) (by omega) hnewGe hnewLt
              htot' (by omega) hm'
  · fsimp [wpN]; exact jnz_f (bv64_ult_f (by omega))
      (hOk pcap pPtr pRawCap tail m hfresh (by omega) hcapPos hcapLe hrawGe hrawLt htot
        (by omega) hm)

theorem lkTwoZoneExt_growFramesPlus2_wp {Γ : Env} {rt fcap fPtr ftop aPtr pPtr : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {fRawCap aCap pCap : Nat}
    {ws : List (BitVec 64)} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {onOom : Expr Val Cont [i64]}
    {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hfresh : Alloc3Fresh ext fPtr aPtr pPtr) (hlen : ws.length = 4 * ftop.toNat)
    (hcapPos : 0 < fcap.toNat) (hcapLe : fcap.toNat ≤ 0x01000000) (htopLe : ftop.toNat ≤ fcap.toNat)
    (hrawGe : 32 * fcap.toNat ≤ fRawCap) (hrawLt : fRawCap < 2 ^ 64)
    (htot : 8 * ws.length + tail.length = fRawCap)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fRawCap aPtr aCap pPtr pCap) ⋆
      bytes fPtr (bytes64 ws ++ tail) ⋆ F) m)
    (hOom : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fRawCap aPtr aCap pPtr pCap) ⋆
      bytes fPtr (bytes64 ws ++ tail) ⋆ F) m' → wp Γ Q X onOom m')
    (hOk : ∀ fcap' fPtr' fRawCap' tail' m', Alloc3Fresh ext fPtr' aPtr pPtr →
      ftop.toNat + 2 ≤ fcap'.toNat → 0 < fcap'.toNat → fcap'.toNat ≤ 0x01000000 →
      32 * fcap'.toNat ≤ fRawCap' → fRawCap' < 2 ^ 64 →
      8 * ws.length + tail'.length = fRawCap' → 64 ≤ tail'.length →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr' fRawCap' aPtr aCap pPtr pCap) ⋆
        bytes fPtr' (bytes64 ws ++ tail') ⋆ F) m' → wp Γ Q X (onOk fcap' fPtr') m') :
    wp Γ Q X (eGrowFramesPlus2 rt fcap fPtr ftop onOom onOk) m := by
  have hadd2 := bv64_add2 (a := ftop) (by omega)
  by_cases hneed : fcap.toNat < ftop.toNat + 2
  · have hnc := bv64_shl1_add2 hcapLe
    fsimp [wpN]; refine jnz_t (bv64_ult_t (by omega))
      (jnz_f (bv64_ule_f (a := (fcap <<< (1 : Nat)) + (2 : BitVec 64)) (b := fcap) (by omega)) ?_)
    by_cases hbig : 0x01000000 < 2 * fcap.toNat + 2
    · exact jnz_t (bv64_ult_t (by change 0x01000000 < _; omega)) (hOom m hm)
    · refine jnz_f (bv64_ult_f (by change ¬ 0x01000000 < _; omega)) ?_
      have hsz := bv64_mul32 (c := (fcap <<< (1 : Nat)) + (2 : BitVec 64)) (by omega)
      exact lkTwoZoneExt_grow_realloc_wp (stride := 32) hRealloc hfresh.1 (by omega)
        (allocMap3_lookup hfresh).1 (by omega) htot hsz (by omega) hm hOom
        fun np newCap tail' m' hnp0 hnone hnewGe hnewLt htot' hm' => by
          obtain ⟨hfr', heq'⟩ := allocMap3_realloc_f (newCap := newCap) hfresh hnp0 hnone
          rw [heq'] at hm'
          exact hOk _ np newCap tail' m' hfr' (by omega) (by omega) (by omega) hnewGe hnewLt
            htot' (by omega) hm'
  · fsimp [wpN]; exact jnz_f (bv64_ult_f (by omega))
      (hOk fcap fPtr fRawCap tail m hfresh (by omega) hcapPos hcapLe hrawGe hrawLt htot
        (by omega) hm)

theorem lkTwoZoneExt_growFramesEq_wp {Γ : Env} {rt fcap fPtr ftop aPtr pPtr : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {fRawCap aCap pCap : Nat}
    {ws : List (BitVec 64)} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {onOom : Expr Val Cont [i64]}
    {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hfresh : Alloc3Fresh ext fPtr aPtr pPtr) (hlen : ws.length = 4 * ftop.toNat)
    (hcapPos : 0 < fcap.toNat) (hcapLe : fcap.toNat ≤ 0x01000000) (htopLe : ftop.toNat ≤ fcap.toNat)
    (hrawGe : 32 * fcap.toNat ≤ fRawCap) (hrawLt : fRawCap < 2 ^ 64)
    (htot : 8 * ws.length + tail.length = fRawCap)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fRawCap aPtr aCap pPtr pCap) ⋆
      bytes fPtr (bytes64 ws ++ tail) ⋆ F) m)
    (hOom : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fRawCap aPtr aCap pPtr pCap) ⋆
      bytes fPtr (bytes64 ws ++ tail) ⋆ F) m' → wp Γ Q X onOom m')
    (hOk : ∀ fcap' fPtr' fRawCap' tail' m', Alloc3Fresh ext fPtr' aPtr pPtr →
      ftop.toNat + 1 ≤ fcap'.toNat → 0 < fcap'.toNat → fcap'.toNat ≤ 0x01000000 →
      32 * fcap'.toNat ≤ fRawCap' → fRawCap' < 2 ^ 64 →
      8 * ws.length + tail'.length = fRawCap' → 32 ≤ tail'.length →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr' fRawCap' aPtr aCap pPtr pCap) ⋆
        bytes fPtr' (bytes64 ws ++ tail') ⋆ F) m' → wp Γ Q X (onOk fcap' fPtr') m') :
    wp Γ Q X (eGrowFramesEq rt fcap fPtr ftop onOom onOk) m := by
  by_cases heq : ftop = fcap
  · have hnc := bv64_shl1 hcapLe; fsimp [wpN]
    refine jnz_p heq (jnz_f (bv64_ule_f (a := fcap <<< (1 : Nat)) (b := fcap) (by omega)) ?_)
    by_cases hbig : 0x01000000 < 2 * fcap.toNat
    · exact jnz_t (bv64_ult_t (by change 0x01000000 < _; omega)) (hOom m hm)
    · refine jnz_f (bv64_ult_f (by change ¬ 0x01000000 < _; omega)) ?_
      have hsz := bv64_mul32 (c := fcap <<< (1 : Nat)) (by omega)
      exact lkTwoZoneExt_grow_realloc_wp (stride := 32) hRealloc hfresh.1 (by omega)
        (allocMap3_lookup hfresh).1 (by omega) htot hsz (by omega) hm hOom
        fun np newCap tail' m' hnp0 hnone hnewGe hnewLt htot' hm' => by
          obtain ⟨hfr', heq'⟩ := allocMap3_realloc_f (newCap := newCap) hfresh hnp0 hnone
          rw [heq'] at hm'
          exact hOk _ np newCap tail' m' hfr' (by omega) (by omega) (by omega) hnewGe hnewLt
            htot' (by omega) hm'
  · have hlt : ftop.toNat < fcap.toNat :=
      Nat.lt_of_le_of_ne htopLe fun h => heq (BitVec.eq_of_toNat_eq h)
    fsimp [wpN]; exact jnz_np heq
      (hOk fcap fPtr fRawCap tail m hfresh (by omega) hcapPos hcapLe hrawGe hrawLt htot
        (by omega) hm)

/-! ## 2. Stealing Binary Level Ctors (`mk_max_raw`, `mk_imax_raw`) & `LkTempState` Steps -/

@[expose] def lkLevelMkBinExtSpec (tag : Nat) (seed : BitVec 64) : Spec [i64, i64, i64] [i64] :=
  fun (rt, u, v, ()) m Q _ =>
    ∃ (ud vd : BitVec 64),
      lkLevelDataAt u ud m ∧
      lkLevelDataAt v vd m ∧
      if lkLevelMaxDepth < Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 then
        lkDecExtCoreSpec (rt, u, ()) m
          (fun _ m1 =>
            lkDecExtCoreSpec (rt, v, ()) m1 (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
      else
        ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
          (∀ m1, MultiMayOom regs 32 →
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
            lkDecExtCoreSpec (rt, u, ()) m1
              (fun _ m2 =>
                lkDecExtCoreSpec (rt, v, ()) m2
                  (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False)) ∧
          (∀ p m',
            (∃ (regs' : List RegionEntry) (cap : Nat),
              SameRegionsGeom regs regs' ∧
              p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
              32 ≤ cap ∧ cap = allocCap 32 ∧ live p = none ∧
              (MultiHeapInv rt regs' (live.insert p cap) ⋆
               lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
               LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 2 8) ⋆
               cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) v ⋆
               cell64 (p + 24#64) (lkLevelBinData seed ud vd) ⋆
               region (p + 32#64) (cap - 32) ⋆ R) m') →
            Q (p, ()) m')

@[expose] def lkLevelMkMaxRawExtSpec : Spec [i64, i64, i64] [i64] :=
  lkLevelMkBinExtSpec 2 2251#64

@[expose] def lkLevelMkIMaxRawExtSpec : Spec [i64, i64, i64] [i64] :=
  lkLevelMkBinExtSpec 3 2267#64

private theorem bv64_max_shift40_n (ud vd : BitVec 64) :
    let du := ud >>> (40 : BitVec 64)
    let dv := vd >>> (40 : BitVec 64)
    let md := if du.toNat > dv.toNat then du else dv
    (md + 1#64).toNat = Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 := by
  dsimp only
  have hu : (ud >>> (40 : Nat)).toNat < 2 ^ 24 := by
    rw [BitVec.toNat_ushiftRight]; have := ud.isLt; omega
  have hv : (vd >>> (40 : Nat)).toNat < 2 ^ 24 := by
    rw [BitVec.toNat_ushiftRight]; have := vd.isLt; omega
  unfold lkLvlDataDepth Nat.max
  change ((if (ud >>> (40 : Nat)).toNat > (vd >>> (40 : Nat)).toNat
      then ud >>> (40 : Nat) else vd >>> (40 : Nat)) + 1#64).toNat = _
  by_cases h : (ud >>> (40 : Nat)).toNat > (vd >>> (40 : Nat)).toNat
  · simp only [h, ↓reduceIte]
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [h, ↓reduceIte]
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_or_bit_and1_n (a b : BitVec 64) (s : Nat) (hs : s < 64) :
    (((((a ||| b) >>> s) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) =
      ((((a >>> s) &&& 1#64) == 1#64) || (((b >>> s) &&& 1#64) == 1#64)) := by
  have hb : ∀ x : BitVec 64, (((x >>> s) &&& 1#64) == 1#64) = x.getLsbD s := fun x => by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    constructor
    · intro h
      have h0 := congrArg (fun v : BitVec 64 => v.getLsbD 0) h
      simpa [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hs] using h0
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
      cases i with
      | zero => simp [hs, h]
      | succ k => simp [BitVec.getLsbD_and]
  rw [hb a, hb b]
  have h1 : (((((a ||| b) >>> s) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) =
      ((a ||| b).getLsbD s) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    constructor
    · intro h
      have h0 := congrArg (fun v : BitVec 32 => v.getLsbD 0) h
      simpa [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hs] using h0
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
      cases i with
      | zero => simpa [hs] using h
      | succ k => simp [BitVec.getLsbD_and]
  rw [h1, BitVec.getLsbD_or]

theorem lk_level_mk_max_raw_ext_wp (Γ : Env)
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkLevelMkMaxRawExtSpec xs m Q X → Func.wp Γ lk_level_mk_max_raw.body xs m Q X := by
  dsimp [lk_level_mk_max_raw]; rintro ⟨rt, u, v, ⟨⟩⟩ m Q X ⟨ud, vd, hAtU, hAtV, hbr⟩
  unfold Func.wp lk_level_mk_max_raw_body
  let du := ud >>> (40 : BitVec 64); let dv := vd >>> (40 : BitVec 64)
  let md := if du.toNat > dv.toNat then du else dv
  have hdp_tn := bv64_max_shift40_n ud vd
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
    refine lkLevelDataSpec_of_at hAtU ?_
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
      refine lkLevelDataSpec_of_at hAtV ?_
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
          (fun x m0 => x = md ∧ m = m0) ?_ ?_
        · rintro _J x _ ⟨hx, rfl⟩
          have hx_tn : (x + 1#64).toNat =
              Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 := by rw [hx]; exact hdp_tn
          by_cases hgt : lkLevelMaxDepth < Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1
          · rw [ite_eq_left hgt] at hbr
            have hult : (0xFFFFFF#64 : BitVec 64).ult (x + 1#64) = true := by
              unfold BitVec.ult; unfold lkLevelMaxDepth at hgt
              exact decide_eq_true (by rw [hx_tn]; change 16777215 < _; omega)
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecExtCoreSpec_mono hbr fun _ m1 hdec2 => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                exact lkDecExtCoreSpec_mono hdec2 fun _ _ _ => by sym => fsteps
          · rw [ite_eq_right hgt] at hbr; rcases hbr with ⟨regs, live, rm, R, hm, hOom, hQ⟩
            have hult : (0xFFFFFF#64 : BitVec 64).ult (x + 1#64) = false := by
              unfold BitVec.ult; unfold lkLevelMaxDepth at hgt
              exact decide_eq_false (by rw [hx_tn]; change ¬ (16777215 < _); omega)
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hMkData
                  dsimp only [vals, Arg.val, lkLevelMkDataSpec]
                  have hdata_eq :
                      lkLevelMkData (lkMixHash 2251#64 (lkMixHash (ud &&& 0xFFFFFFFF#64)
                        (vd &&& 0xFFFFFFFF#64))) (x + 1#64).toNat
                        (((((ud ||| vd) >>>
                          (32 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)
                        (((((ud ||| vd) >>>
                          (33 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) =
                      lkLevelBinData 2251#64 ud vd := by
                    unfold lkLevelBinData lkLvlDataHash lkLvlDataHasMVar lkLvlDataHasParam
                    rw [hx_tn]
                    change lkLevelMkData _ _
                      (((((ud ||| vd) >>> (32 : Nat)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)
                      (((((ud ||| vd) >>> (33 : Nat)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) = _
                    rw [bv64_or_bit_and1_n ud vd 32 (by decide),
                      bv64_or_bit_and1_n ud vd 33 (by decide)]
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hAlloc
                    dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                    rw [ite_eq_right
                      (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                    refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                    rcases hres with ⟨rfl, hoom, hm1⟩ |
                        ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, _, hnone,
                          hm1⟩
                    · sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hdec2 => ?_
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          exact lkDecExtCoreSpec_mono hdec2 fun _ _ _ => by clear hQ; sym => fsteps
                    · have hcap_ge : 32 ≤ cap := hal_le
                      let rm' : LkRtMeta :=
                        { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                      change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                        lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆
                        array64 (p + 8#64) [1#64, 1#64] ⋆ region (p + 24#64) (cap - 24) ⋆
                          R) m1 at hm1
                      obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24)
                        (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                          lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆
                          array64 (p + 8#64) [1#64, 1#64] ⋆ R)
                        (by omega) (by omega) (by fperm hm1)
                      simp only [array64, sep_emp] at hm2
                      rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at hm2
                      let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                        lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆
                        region (p + 32#64) (cap - 32) ⋆ R
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                        have ha0 : p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
                          change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
                        refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) wd ⋆ FKeep,
                          by rw [ha0]; dsimp only [FKeep]; fperm hm2, fun m2 hm3 => ?_⟩
                        rw [ha0] at hm3
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hSet
                          dsimp only [vals, Arg.val, lkCtorSetSpec]
                          have ha1 : p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p +
                            16#64 := by
                            rw [BitVec.add_assoc]; rfl
                          refine ⟨1#64, cell64 (p + 8#64) u ⋆ cell64 (p + 24#64) wd ⋆ FKeep,
                            by rw [ha1]; fperm hm3, fun m3 hm4 => ?_⟩
                          rw [ha1] at hm4
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hSetU64
                            dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                            have ha2 : p + 8#64 + ((16 : BitVec 32).setWidth 64) = p + 24#64 := by
                              rw [BitVec.add_assoc]; rfl
                            refine ⟨wd, cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) v ⋆ FKeep,
                              by rw [ha2]; fperm hm4, fun m4 hm5 => ?_⟩
                            rw [ha2] at hm5
                            sym => fsteps; tactic =>
                              refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                hnone, ?_⟩
                              rw [← hdata_eq]; dsimp only [FKeep] at hm5; fperm hm5
        · intro J hJ
          by_cases hgt : du.toNat > dv.toNat
          · have hult : dv.ult du = true := by unfold BitVec.ult; simp [hgt]
            exact FC.Head.head_wp_cmp_ugt rfl rfl
              ⟨fun _ => hJ du m ⟨by simp [md, hgt], rfl⟩,
               fun hf => absurd (hult.symm.trans hf) (by decide)⟩
          · have hult : dv.ult du = false := by unfold BitVec.ult; simp [hgt]
            exact FC.Head.head_wp_cmp_ugt rfl rfl
              ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
               fun _ => hJ dv m ⟨by simp [md, hgt], rfl⟩⟩

theorem lk_level_mk_imax_raw_ext_wp (Γ : Env)
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkLevelMkIMaxRawExtSpec xs m Q X →
      Func.wp Γ lk_level_mk_imax_raw.body xs m Q X := by
  dsimp [lk_level_mk_imax_raw]; rintro ⟨rt, u, v, ⟨⟩⟩ m Q X ⟨ud, vd, hAtU, hAtV, hbr⟩
  unfold Func.wp lk_level_mk_imax_raw_body
  let du := ud >>> (40 : BitVec 64); let dv := vd >>> (40 : BitVec 64)
  let md := if du.toNat > dv.toNat then du else dv
  have hdp_tn := bv64_max_shift40_n ud vd
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
    refine lkLevelDataSpec_of_at hAtU ?_
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
      refine lkLevelDataSpec_of_at hAtV ?_
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
          (fun x m0 => x = md ∧ m = m0) ?_ ?_
        · rintro _J x _ ⟨hx, rfl⟩
          have hx_tn : (x + 1#64).toNat =
              Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 := by rw [hx]; exact hdp_tn
          by_cases hgt : lkLevelMaxDepth < Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1
          · rw [ite_eq_left hgt] at hbr
            have hult : (0xFFFFFF#64 : BitVec 64).ult (x + 1#64) = true := by
              unfold BitVec.ult; unfold lkLevelMaxDepth at hgt
              exact decide_eq_true (by rw [hx_tn]; change 16777215 < _; omega)
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecExtCoreSpec_mono hbr fun _ m1 hdec2 => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                exact lkDecExtCoreSpec_mono hdec2 fun _ _ _ => by sym => fsteps
          · rw [ite_eq_right hgt] at hbr; rcases hbr with ⟨regs, live, rm, R, hm, hOom, hQ⟩
            have hult : (0xFFFFFF#64 : BitVec 64).ult (x + 1#64) = false := by
              unfold BitVec.ult; unfold lkLevelMaxDepth at hgt
              exact decide_eq_false (by rw [hx_tn]; change ¬ (16777215 < _); omega)
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hMkData
                  dsimp only [vals, Arg.val, lkLevelMkDataSpec]
                  have hdata_eq :
                      lkLevelMkData (lkMixHash 2267#64 (lkMixHash (ud &&& 0xFFFFFFFF#64)
                        (vd &&& 0xFFFFFFFF#64))) (x + 1#64).toNat
                        (((((ud ||| vd) >>>
                          (32 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)
                        (((((ud ||| vd) >>>
                          (33 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) =
                      lkLevelBinData 2267#64 ud vd := by
                    unfold lkLevelBinData lkLvlDataHash lkLvlDataHasMVar lkLvlDataHasParam
                    rw [hx_tn]
                    change lkLevelMkData _ _
                      (((((ud ||| vd) >>> (32 : Nat)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)
                      (((((ud ||| vd) >>> (33 : Nat)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) = _
                    rw [bv64_or_bit_and1_n ud vd 32 (by decide),
                      bv64_or_bit_and1_n ud vd 33 (by decide)]
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hAlloc
                    dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                    rw [ite_eq_right
                      (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                    refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                    rcases hres with ⟨rfl, hoom, hm1⟩ |
                        ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, _, hnone,
                          hm1⟩
                    · sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hdec2 => ?_
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          exact lkDecExtCoreSpec_mono hdec2 fun _ _ _ => by clear hQ; sym => fsteps
                    · have hcap_ge : 32 ≤ cap := hal_le
                      let rm' : LkRtMeta :=
                        { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                      change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                        lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 2 8) ⋆
                        array64 (p + 8#64) [1#64, 1#64] ⋆ region (p + 24#64) (cap - 24) ⋆
                          R) m1 at hm1
                      obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24)
                        (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                          lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 2 8) ⋆
                          array64 (p + 8#64) [1#64, 1#64] ⋆ R)
                        (by omega) (by omega) (by fperm hm1)
                      simp only [array64, sep_emp] at hm2
                      rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at hm2
                      let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                        lkRtMetaMem rt rm' ⋆ LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 2 8) ⋆
                        region (p + 32#64) (cap - 32) ⋆ R
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                        have ha0 : p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
                          change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
                        refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) wd ⋆ FKeep,
                          by rw [ha0]; dsimp only [FKeep]; fperm hm2, fun m2 hm3 => ?_⟩
                        rw [ha0] at hm3
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hSet
                          dsimp only [vals, Arg.val, lkCtorSetSpec]
                          have ha1 : p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p +
                            16#64 := by
                            rw [BitVec.add_assoc]; rfl
                          refine ⟨1#64, cell64 (p + 8#64) u ⋆ cell64 (p + 24#64) wd ⋆ FKeep,
                            by rw [ha1]; fperm hm3, fun m3 hm4 => ?_⟩
                          rw [ha1] at hm4
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hSetU64
                            dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                            have ha2 : p + 8#64 + ((16 : BitVec 32).setWidth 64) = p + 24#64 := by
                              rw [BitVec.add_assoc]; rfl
                            refine ⟨wd, cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) v ⋆ FKeep,
                              by rw [ha2]; fperm hm4, fun m4 hm5 => ?_⟩
                            rw [ha2] at hm5
                            sym => fsteps; tactic =>
                              refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                hnone, ?_⟩
                              rw [← hdata_eq]; dsimp only [FKeep] at hm5; fperm hm5
        · intro J hJ
          by_cases hgt : du.toNat > dv.toNat
          · have hult : dv.ult du = true := by unfold BitVec.ult; simp [hgt]
            exact FC.Head.head_wp_cmp_ugt rfl rfl
              ⟨fun _ => hJ du m ⟨by simp [md, hgt], rfl⟩,
               fun hf => absurd (hult.symm.trans hf) (by decide)⟩
          · have hult : dv.ult du = false := by unfold BitVec.ult; simp [hgt]
            exact FC.Head.head_wp_cmp_ugt rfl rfl
              ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
               fun _ => hJ dv m ⟨by simp [md, hgt], rfl⟩⟩

private theorem ctor1_u64_pay_atPtr_n (p f0 d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [f0] (scalarToBytes i64 d)).atPtr p cap =
    (cell64 (p + 8#64) f0 ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) := by
  funext mx; dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_nil,
    show p + BitVec.ofNat 64 (8 + [f0].length * 8) = p + 16#64 from rfl,
    show bytes (p + 16#64) (scalarToBytes i64 d) = cell64 (p + 16#64) d from rfl,
    show (scalarToBytes i64 d).length = 8 from scalarToBytes_length _ _,
    show 8 + [f0].length * 8 + 8 = 24 from rfl]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem ctor2_u64_pay_atPtr_n (p f0 f1 d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [f0, f1] (scalarToBytes i64 d)).atPtr p cap =
    (cell64 (p + 8#64) f0 ⋆ cell64 (p + 16#64) f1 ⋆ cell64 (p + 24#64) d ⋆
      region (p + 32#64) (cap - 32)) := by
  funext mx; dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_cons, array64_nil,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + BitVec.ofNat 64 (8 + [f0, f1].length * 8) = p + 24#64 from rfl,
    show bytes (p + 24#64) (scalarToBytes i64 d) = cell64 (p + 24#64) d from rfl,
    show (scalarToBytes i64 d).length = 8 from scalarToBytes_length _ _,
    show 8 + [f0, f1].length * 8 + 8 = 32 from rfl]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem ctor1_u64_wf_n (f0 d : BitVec 64) (tag : Nat) {cap : Nat}
    (htag : tag ≤ lkMaxCtorTag) (hcapLo : 24 ≤ cap) (hcapHi : cap ≤ 2 ^ 64) :
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag 1 8, cap := cap, pay := .ctor [f0] (scalarToBytes i64 d) }
    eo.pay.Wf eo.hdr eo.cap ∧ LkObjCsSzWf eo ∧
      eo.hdr.rc = 1#32 ∧ eo.hdr.tag.toNat = tag ∧ eo.hdr.other.toNat = 1 := by
  dsimp only
  have hlen : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 d
  have htEq : (lkMkCtorHdr tag 1 8).tag.toNat = tag := by
    dsimp only [lkMkCtorHdr, lkMaxCtorTag] at htag ⊢; rw [BitVec.toNat_ofNat]; omega
  have hoth : (lkMkCtorHdr tag 1 8).other.toNat = 1 := by dsimp only [lkMkCtorHdr]; decide
  have hcs : (lkMkCtorHdr tag 1 8).csSz.toNat = 24 := by
    dsimp only [lkMkCtorHdr, lkCtorAlignedSize, lkAlign8, lkCtorRawSize]; decide
  refine ⟨⟨by rw [htEq]; exact htag, by rw [hoth]; rfl,
    by dsimp only [List.length_cons, List.length_nil, lkMaxCtorNumObjs]; omega, ?_, hcapHi⟩,
    ?_, rfl, htEq, hoth⟩
  · dsimp only [List.length_cons, List.length_nil]; rw [hlen]; omega
  · intro objs' sc' heq; injection heq with h1 h2; subst h1; subst h2
    dsimp only [List.length_cons, List.length_nil]; rw [hlen, hcs]; omega

private theorem ctor2_u64_wf_n (f0 f1 d : BitVec 64) (tag : Nat) {cap : Nat}
    (htag : tag ≤ lkMaxCtorTag) (hcapLo : 32 ≤ cap) (hcapHi : cap ≤ 2 ^ 64) :
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag 2 8, cap := cap, pay := .ctor [f0, f1] (scalarToBytes i64 d) }
    eo.pay.Wf eo.hdr eo.cap ∧ LkObjCsSzWf eo ∧
      eo.hdr.rc = 1#32 ∧ eo.hdr.tag.toNat = tag ∧ eo.hdr.other.toNat = 2 := by
  dsimp only
  have hlen : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 d
  have htEq : (lkMkCtorHdr tag 2 8).tag.toNat = tag := by
    dsimp only [lkMkCtorHdr, lkMaxCtorTag] at htag ⊢; rw [BitVec.toNat_ofNat]; omega
  have hoth : (lkMkCtorHdr tag 2 8).other.toNat = 2 := by dsimp only [lkMkCtorHdr]; decide
  have hcs : (lkMkCtorHdr tag 2 8).csSz.toNat = 32 := by
    dsimp only [lkMkCtorHdr, lkCtorAlignedSize, lkAlign8, lkCtorRawSize]; decide
  refine ⟨⟨by rw [htEq]; exact htag, by rw [hoth]; rfl,
    by dsimp only [List.length_cons, List.length_nil, lkMaxCtorNumObjs]; omega, ?_, hcapHi⟩,
    ?_, rfl, htEq, hoth⟩
  · dsimp only [List.length_cons, List.length_nil]; rw [hlen]; omega
  · intro objs' sc' heq; injection heq with h1 h2; subst h1; subst h2
    dsimp only [List.length_cons, List.length_nil]; rw [hlen, hcs]; omega

theorem lkTempState_mk_succ_step {rt u : BitVec 64} {lu : LkLevel}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {H : LkHeapMap} {T : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempState H0 R0 H (rcAdd1 T u)) (hu : LiveLevelIn H u lu)
    (hExtFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m',
      LkHeapLeOn (LkProtected H0 H T) H H' →
      LkTempState H0 R0 H' (if r = 0#64 then T else rcAdd1 T r) →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelIn H' r (.succ lu)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkLevelMkSuccExtSpec (rt, u, ()) m Q X := by
  have hLH := lkTwoZoneExt_to_liveHeapInv hm (lkTempState_objWf_csSz hs)
  refine ⟨lu.data, lkLiveHeapInv_extract_level_data hLH hu, ?_⟩
  by_cases hbig : lkLevelMaxDepth < lkLvlDataDepth lu.data + 1
  · rw [ite_eq_left hbig]
    exact lkTempState_dec hs hExtFr hm fun _ H' m' hs' hle' hm' =>
      hQ 0#64 H' m' hle' (by simp [hs']) (fun h => absurd rfl h) hm'
  · rw [ite_eq_right hbig]
    obtain ⟨regs, live, rm, R0m, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
    refine ⟨regs, live, rm, R0m, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
    · exact lkTempState_dec hs hExtFr (hKeep regs m1 (SameRegionsGeom.refl regs) hm1)
        fun _ H' m2 hs' hle' hm2 =>
          hQ 0#64 H' m2 hle' (by simp [hs']) (fun h => absurd rfl h) hm2
    · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h24, hcapEq, hliveNone, hm'⟩
      have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 1 1 8, cap := cap,
          pay := .ctor [u] (scalarToBytes i64 (lkLevelSuccData lu.data)) }
      obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
        ctor1_u64_wf_n u (lkLevelSuccData lu.data) 1 (by decide) h24 hcapLt
      have hm'Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
          lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0m) m' := by
        dsimp only [eo]; rw [ctor1_u64_pay_atPtr_n]; fperm hm'
      obtain ⟨hfresh, hm'Ext⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns
        (by rw [heoRc]; decide) hliveNone heoWf rfl hm'Pay
      have hrcEq : rcAdd1 T u = rcAdd T (rcList eo.pay.children) := by
        dsimp only [eo, LkObjPayload.children]
        rw [rcList_cons, rcList_nil, rcAdd_rcAdd1_right, rcAdd_zero_right]
      have hlvl : LkTempLvlObj eo :=
        ⟨heoCs, Or.inl ⟨rfl, u, scalarToBytes i64 (lkLevelSuccData lu.data), rfl,
          scalarToBytes_length _ _⟩⟩
      obtain ⟨hs', hle⟩ := lkTempState_alloc_steal (hrcEq ▸ hs) hp0 hns hfresh heoRc hlvl
      have hpLive : LiveLevelIn (H.insert p eo) p (.succ lu) :=
        ⟨u, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
          liveLevelIn_mono hle hu⟩
      exact hQ p (H.insert p eo) m' hle.to_on (by rw [ite_eq_right hp0]; exact hs')
        (fun _ => ⟨hle, hpLive⟩) hm'Ext

theorem lkTempState_mk_bin_step {rt u v : BitVec 64} {lu lv : LkLevel}
    {tag : Nat} {seed : BitVec 64} (htag : tag = 2 ∨ tag = 3)
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {H : LkHeapMap} {T : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempState H0 R0 H (rcAdd1 (rcAdd1 T u) v))
    (hu : LiveLevelIn H u lu) (hv : LiveLevelIn H v lv)
    (hExtFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m',
      LkHeapLeOn (LkProtected H0 H T) H H' →
      LkTempState H0 R0 H' (if r = 0#64 then T else rcAdd1 T r) →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        (tag = 2 → seed = 2251#64 → LiveLevelIn H' r (.max lu lv)) ∧
        (tag = 3 → seed = 2267#64 → LiveLevelIn H' r (.imax lu lv))) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkLevelMkBinExtSpec tag seed (rt, u, v, ()) m Q X := by
  have hLH := lkTwoZoneExt_to_liveHeapInv hm (lkTempState_objWf_csSz hs)
  have hdrop2 : ∀ m1, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m1 →
      lkDecExtCoreSpec (rt, u, ()) m1
        (fun _ m2 => lkDecExtCoreSpec (rt, v, ()) m2
          (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) := fun m1 hm1 => by
    have hsSw : LkTempState H0 R0 H (rcAdd1 (rcAdd1 T v) u) := by rwa [rcAdd1_comm]
    exact lkTempState_dec hsSw hExtFr hm1 fun _ H1 m2 hs1 hle1 hm2 =>
      lkTempState_dec hs1 hExtFr hm2 fun _ H2 m3 hs2 hle2 hm3 => by
        have hle1T : LkHeapLeOn (LkProtected H0 H T) H H1 :=
          LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T (rc_le_add1 T v) hp) hle1
        have hsub12 : ∀ p, LkProtected H0 H T p → LkProtected H0 H1 T p := fun p hp =>
          hp.elim Or.inl fun hR =>
            Or.inr (heapReach_of_heapLeOn
              (liveFootprint_reach hs.2.2.1 fun q hq => hs.2.2.2.1 q
                (rcSupp_sub_add1 _ v q (rcSupp_sub_add1 T u q hq)))
              (LkHeapLeOn.anti (fun _ h => Or.inr h) hle1T)
              (fun _ hr => TwoZoneReach.root hr) p hR)
        exact hQ 0#64 H2 m3 (LkHeapLeOn.trans hle1T (LkHeapLeOn.anti hsub12 hle2))
          (by simp [hs2]) (fun h => absurd rfl h) hm3
  refine ⟨lu.data, lv.data, lkLiveHeapInv_extract_level_data hLH hu,
    lkLiveHeapInv_extract_level_data hLH hv, ?_⟩
  by_cases hbig : lkLevelMaxDepth < Nat.max (lkLvlDataDepth lu.data) (lkLvlDataDepth lv.data) + 1
  · rw [ite_eq_left hbig]; exact hdrop2 m hm
  · rw [ite_eq_right hbig]
    obtain ⟨regs, live, rm, R0m, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
    refine ⟨regs, live, rm, R0m, hmU,
      fun m1 _ hm1 => hdrop2 m1 (hKeep regs m1 (SameRegionsGeom.refl regs) hm1),
      fun p m' hres => ?_⟩
    rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h32, hcapEq, hliveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have htagLe : tag ≤ lkMaxCtorTag := by rcases htag with rfl | rfl <;> decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag 2 8, cap := cap,
        pay := .ctor [u, v] (scalarToBytes i64 (lkLevelBinData seed lu.data lv.data)) }
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
      ctor2_u64_wf_n u v (lkLevelBinData seed lu.data lv.data) tag htagLe h32 hcapLt
    have hm'Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0m) m' := by
      dsimp only [eo]; rw [ctor2_u64_pay_atPtr_n]; fperm hm'
    obtain ⟨hfresh, hm'Ext⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns
      (by rw [heoRc]; decide) hliveNone heoWf rfl hm'Pay
    have hrcEq : rcAdd1 (rcAdd1 T u) v = rcAdd T (rcList eo.pay.children) := by
      dsimp only [eo, LkObjPayload.children]
      rw [rcList_cons, rcList_cons, rcList_nil, rcAdd_rcAdd1_right, rcAdd_rcAdd1_right,
        rcAdd_zero_right, rcAdd1_comm]
    have hlvl : LkTempLvlObj eo := by
      refine ⟨heoCs, Or.inr ⟨?_, u, v, scalarToBytes i64 (lkLevelBinData seed lu.data lv.data),
        rfl, scalarToBytes_length _ _⟩⟩
      rcases htag with rfl | rfl
      · left; rfl
      · right; rfl
    obtain ⟨hs', hle⟩ := lkTempState_alloc_steal (hrcEq ▸ hs) hp0 hns hfresh heoRc hlvl
    refine hQ p (H.insert p eo) m' hle.to_on (by rw [ite_eq_right hp0]; exact hs')
      (fun _ => ⟨hle, fun ht hs1 => ?_, fun ht hs1 => ?_⟩) hm'Ext
    · subst ht; subst hs1
      exact ⟨u, v, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLevelIn_mono hle hu, liveLevelIn_mono hle hv⟩
    · subst ht; subst hs1
      exact ⟨u, v, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLevelIn_mono hle hu, liveLevelIn_mono hle hv⟩

/-! ## 3. `lk_level_add_offset` & `lk_level_mk_imax_aux` on `LkTempState` -/

private theorem liveLevelIn_ne_zero_n {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : p ≠ 0#64 := by
  cases u with
  | zero => rw [h]; decide
  | succ _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | max _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1
  | imax _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1
  | param _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | mvar _ => rcases h with ⟨_, hc, _⟩; exact hc.1

private theorem liveLevelIn_zero_iff_n {H : LkHeapMap} (_hwf : LkHeapWf H)
    {p : BitVec 64} {u : LkLevel} (h : LiveLevelIn H p u) :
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

@[expose] def lkLevelAddOffsetTwoZoneSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, u, k, ()) m Q _ =>
    ∃ (H0 H : LkHeapMap) (R0 T : BitVec 64 → Nat) (lu : LkLevel) (ext : AllocMap)
      (F : Mem 64 → Prop),
      LkTempState H0 R0 H T ∧ LkExtFramed ext F ∧ LiveLevelIn H u lu ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m',
        LkHeapLeOn (LkProtected H0 H T) H H' →
        LkTempState H0 R0 H' (if r = 0#64 then T else rcAdd1 T r) →
        (r ≠ 0#64 → LiveLevelIn H' r (lu.addOffset k.toNat)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

theorem lk_level_add_offset_twoZone_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccExtSpec) :
    ∀ xs m Q X, lkLevelAddOffsetTwoZoneSpec xs m Q X →
      Func.wp Γ lk_level_add_offset.body xs m Q X := by
  dsimp [lk_level_add_offset]
  rintro ⟨rt, u0, k, ⟨⟩⟩ m0 Q X ⟨H0, H1, R0, T, lu0, ext, F, hs1, hExtFr, hu0, hm0, hQ0⟩
  unfold Func.wp lk_level_add_offset_body
  have hu0Live : LkLiveObjAtH H1 u0 := liveLevelIn_liveObjAt hu0
  refine wpCall hInc <| lkTwoZoneExt_inc_step hm0 hu0Live fun m1 hm1 => ?_
  obtain ⟨hs2, hle12⟩ := lkTempState_inc hs1 hu0Live
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkHeapMap)
    (fun st => (st.1, st.2.1, ())) (fun st => k.toNat - st.2.1.toNat)
    (fun st => st.2.1.toNat ≤ k.toNat ∧
      LkHeapLeOn (LkProtected H0 H1 T) H1 st.2.2 ∧
      LkTempState H0 R0 st.2.2 (rcAdd1 T st.1) ∧
      LiveLevelIn st.2.2 st.1 (lu0.addOffset st.2.1.toNat))
    (fun st => LkTwoZoneExtInv rt st.2.2 LkPersistMap.empty ext ⋆ F) emp
    (fun _L hL => hL (u0, 0#64, H1.incAtN u0 1) m1
      ⟨Nat.zero_le _, hle12.to_on, hs2, liveLevelIn_mono hle12 hu0⟩ (by rw [sep_emp]; exact hm1))
    fun _L ⟨acc, i, Hc⟩ m2 ⟨hile, hle1c, hsc, hacc⟩ hm2 ih => ?_
  rw [sep_emp] at hm2; dsimp only [Blocks.get] at hile hle1c hsc hacc ⊢
  by_cases hlt : i.toNat < k.toNat
  · have hlt' := bv64_ult_t hlt
    fsimp [wpN]; refine ⟨fun _ => wpCall hMkSucc <|
      lkTempState_mk_succ_step hsc hacc hExtFr hm2 fun r H' m3 hle' hs' hres hm3 => ?_,
      fun h => by rw [hlt'] at h; cases h⟩
    have hle1' : LkHeapLeOn (LkProtected H0 H1 T) H1 H' :=
      lkHeapLeOn_protected_trans hs1 hle1c hle'
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hs'; clear ih; fsimp [wpN]
      exact ⟨fun _ => hQ0 0#64 H' m3 hle1' (by simp [hs']) (fun h => absurd rfl h) hm3,
        fun h => absurd rfl h⟩
    · rw [ite_eq_right hr0] at hs'
      have hi1 := bv64_add1_n (a := i) (by have := k.isLt; omega)
      fsimp [wpN]
      exact ⟨fun h => absurd h hr0, fun _ => ih (r, i + 1#64, H') m3
        (by dsimp only; rw [hi1]; omega)
        ⟨by dsimp only; rw [hi1]; omega, hle1', hs',
          by dsimp only; rw [hi1]; exact (hres hr0).2⟩
        (by rw [sep_emp]; exact hm3)⟩
  · have hlt' := bv64_ult_f hlt
    rw [show i.toNat = k.toNat by omega] at hacc; clear ih
    have haccNe0 : acc ≠ 0#64 := liveLevelIn_ne_zero_n hacc
    fsimp [wpN]; exact ⟨(fun h => by rw [hlt'] at h; cases h), fun _ =>
      hQ0 acc Hc m2 hle1c (by rw [ite_eq_right haccNe0]; exact hsc) (fun _ => hacc) hm2⟩

@[expose] def lkLevelMkIMaxAuxTwoZoneSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, u1, u2, ()) m Q _ =>
    ∃ (H0 H : LkHeapMap) (R0 T : BitVec 64 → Nat) (lu1 lu2 : LkLevel) (ext : AllocMap)
      (F : Mem 64 → Prop),
      LkTempState H0 R0 H T ∧ LkExtFramed ext F ∧ LiveLevelIn H u1 lu1 ∧ LiveLevelIn H u2 lu2 ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m',
        LkHeapLeOn (LkProtected H0 H T) H H' →
        LkTempState H0 R0 H' (if r = 0#64 then T else rcAdd1 T r) →
        (r ≠ 0#64 → LiveLevelIn H' r (lkMkIMaxAux lu1 lu2)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

theorem lk_level_mk_imax_aux_twoZone_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hMkIMax : Γ.Has "lk_level_mk_imax_raw" lkLevelMkIMaxRawExtSpec) :
    ∀ xs m Q X, lkLevelMkIMaxAuxTwoZoneSpec xs m Q X →
      Func.wp Γ lk_level_mk_imax_aux.body xs m Q X := by
  dsimp [lk_level_mk_imax_aux]
  rintro ⟨rt, pool, u1, u2, ⟨⟩⟩ m0 Q X
    ⟨H0, H, R0, T, lu1, lu2, ext, F, hs, hExtFr, hu1, hu2, hm0, hQ0⟩
  unfold Func.wp lk_level_mk_imax_aux_body
  have hwf := hs.2.1; have hcs := lkTempState_objWf_csSz hs
  have hmpzB := lkTempState_mpzBound hs
  have hLH := lkTwoZoneExt_to_liveHeapInv hm0 hcs
  have hincRet : ∀ {p : BitVec 64} {lp : LkLevel} {m1 : Mem 64},
      LiveLevelIn H p lp → lp = lkMkIMaxAux lu1 lu2 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m1 →
      wp Γ Q X (Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var p, ())
        fun _ => Expr.ret (Arg.var p, ())) m1 := by
    intro p lp m1 hp hlp hm1
    have hpLive := liveLevelIn_liveObjAt hp; have hpNe0 := liveLevelIn_ne_zero_n hp
    refine wpCall hInc <| lkTwoZoneExt_inc_step hm1 hpLive fun m2 hm2 => ?_
    obtain ⟨hs', hle'⟩ := lkTempState_inc hs hpLive
    fsimp [wpN]
    exact hQ0 p (H.incAtN p 1) m2 hle'.to_on (by rw [ite_eq_right hpNe0]; exact hs')
      (fun _ => hlp ▸ liveLevelIn_mono hle' hp) hm2
  by_cases hu2Z : u2 = 1#64
  · have hlu2Z : lu2 = .zero := (liveLevelIn_zero_iff_n hwf hu2).1.mp hu2Z
    subst hu2Z; fsimp [wpN]
    exact ⟨fun _ => hQ0 1#64 H m0 (LkHeapLeOn.refl _ H)
      (by rw [ite_eq_right (by decide)]
          have hinc := (lkTempState_inc hs (liveLevelIn_liveObjAt hu2)).1
          have hnone : H 1#64 = none := by
            cases h : H 1#64 with
            | none => rfl
            | some o => exact False.elim (by have := (hwf 1#64 o h).2; revert this; decide)
          have heqH : H.incAtN 1#64 1 = H := by unfold LkHeapMap.incAtN; rw [hnone]
          rwa [heqH] at hinc)
      (fun _ => by unfold lkMkIMaxAux; simp [hlu2Z]; rfl) hm0, fun h => absurd rfl h⟩
  · have hlu2NZ : (lu2 == .zero) = false :=
      beq_false_of_ne fun h => hu2Z ((liveLevelIn_zero_iff_n hwf hu2).1.mpr h)
    fsimp [wpN]; refine ⟨fun h => absurd h hu2Z, fun _ => ?_⟩
    by_cases hu1Z : u1 = 1#64
    · have hlu1Z : lu1 = .zero := (liveLevelIn_zero_iff_n hwf hu1).1.mp hu1Z
      subst hu1Z
      exact ⟨fun _ => hincRet hu2 (by unfold lkMkIMaxAux; simp [hlu2NZ, hlu1Z]) hm0,
        fun h => absurd rfl h⟩
    · have hlu1NZ : lu1 ≠ .zero := fun h => hu1Z ((liveLevelIn_zero_iff_n hwf hu1).1.mpr h)
      have hlu1NZb : (lu1 == .zero) = false := beq_false_of_ne hlu1NZ
      have hand1 := (isTaggedScalar_false_iff_and1_eq u1).mp
        (Bool.eq_false_iff.mpr fun h => hlu1NZ ((liveLevelIn_zero_iff_n hwf hu1).2.mp h))
      refine ⟨fun h => absurd h hu1Z, fun _ => ?_⟩
      refine wp_join_state0 (α := Unit) (fun _ m' => m0 = m' ∧ (lu1 == .succ .zero) = false) ?_ ?_
      · rintro _J _ _ ⟨rfl, hnot1⟩
        refine wpCall hEq <| lkTwoZoneExt_level_eq hmpzB hm0 hu1 hu2 fun res m1 hm1 hres => ?_
        rcases hres with rfl | rfl
        · cases hb : (lu1 == lu2) with
          | true =>
            fsimp [wpN]
            exact ⟨fun h => absurd h (by decide), fun _ => ⟨fun _ =>
              hincRet hu1 (by unfold lkMkIMaxAux; simp [hlu2NZ, hlu1NZb, hnot1, hb]) hm1,
              fun h => absurd h (by decide)⟩⟩
          | false =>
            fsimp [wpN]
            refine ⟨fun h => absurd h (by decide), fun _ => ⟨fun h => absurd rfl h, fun _ => ?_⟩⟩
            have hu1L := liveLevelIn_liveObjAt hu1
            refine wpCall hInc <| lkTwoZoneExt_inc_step hm1 hu1L fun m2 hm2 => ?_
            obtain ⟨hs1, hle1⟩ := lkTempState_inc hs hu1L
            have hu2' := liveLevelIn_mono hle1 hu2
            have hu2L := liveLevelIn_liveObjAt hu2'
            refine wpCall hInc <| lkTwoZoneExt_inc_step hm2 hu2L fun m3 hm3 => ?_
            obtain ⟨hs2, hle2⟩ := lkTempState_inc hs1 hu2L
            have hle12 : H ⊆_heap ((H.incAtN u1 1).incAtN u2 1) := LkHeapLe.trans hle1 hle2
            refine wpCall hMkIMax <| lkTempState_mk_bin_step (tag := 3) (seed := 2267#64)
              (Or.inr rfl) hs2 (liveLevelIn_mono hle12 hu1) (liveLevelIn_mono hle12 hu2)
              hExtFr hm3 fun r H' m4 hle' hs' hres' hm4 => ?_
            have hleTot : LkHeapLeOn (LkProtected H0 H T) H H' :=
              lkHeapLeOn_protected_trans hs hle12.to_on hle'
            exact hQ0 r H' m4 hleTot hs' (fun hr0 => by
              have hEqIM : lkMkIMaxAux lu1 lu2 = .imax lu1 lu2 := by
                unfold lkMkIMaxAux; simp [hlu2NZ, hlu1NZb, hnot1, hb]
              rw [hEqIM]; exact (hres' hr0).2.2 rfl rfl) hm4
        · fsimp [wpN]
          exact ⟨fun _ => hQ0 0#64 H m1 (LkHeapLeOn.refl _ H) (by simp [hs])
            (fun h => absurd rfl h) hm1, fun h => absurd rfl h⟩
      · intro J hJ; fsimp [wpN]
        refine ⟨fun _ => wpCall hTag <| lkTwoZoneExt_level_tag hcs hm0 hu1 ?_,
          fun h => absurd hand1 h⟩
        cases lu1 with
        | zero => exact absurd rfl hlu1NZ
        | succ u1' =>
          rcases hu1 with ⟨up1, hc1, hup1⟩
          fsimp [wpN]
          refine ⟨fun _ => wpCall hGet <| lkCtorGetSpec_xfree _ _ _ _ _
            (liveCtor_ctorGet hLH hc1 (i := 0) (v := up1) (by simp) (by decide) rfl ?_),
            fun h => absurd rfl h⟩
          by_cases hup1Z : up1 = 1#64
          · have hu1'Z := (liveLevelIn_zero_iff_n hwf hup1).1.mp hup1Z
            subst hup1Z; fsimp [wpN]
            exact ⟨fun _ => hincRet hu2 (by unfold lkMkIMaxAux; simp [hlu2NZ, hu1'Z]) hm0,
              fun h => absurd rfl h⟩
          · have hnot1 : (LkLevel.succ u1' == .succ .zero) = false := beq_false_of_ne fun h => by
              injection h with h'; exact hup1Z ((liveLevelIn_zero_iff_n hwf hup1).1.mpr h')
            fsimp [wpN]
            exact ⟨fun h => absurd h hup1Z, fun _ => hJ () m0 ⟨rfl, hnot1⟩⟩
        | max _ _ | imax _ _ | param _ | mvar _ =>
          fsimp [wpN]
          exact ⟨(fun h => by cases h), fun _ => hJ () m0 ⟨rfl,
            beq_false_of_ne (fun h => by cases h)⟩⟩

/-! ## 4. `lk_level_finish_max` on `LkTempState` (Zero `LkBaseWorld`) -/

private theorem lkLevelNormLtLex_zero_lt_n {u v : LkLevel}
    (hu : u.getLevelOffset = .zero) (hv : v.getLevelOffset ≠ .zero) :
    lkLevelNormLtLex u v = true := by
  unfold lkLevelNormLtLex; conv => lhs; unfold lkLevelNormLtLexCore
  have hne : (u.getLevelOffset == v.getLevelOffset) = false :=
    beq_false_of_ne (by rw [hu]; exact hv.symm)
  dsimp only; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : u.getLevelOffset = .zero := hu
  generalize u.getLevelOffset = bu at h1 ⊢; subst h1
  cases hvb : v.getLevelOffset with
  | zero => exact absurd hvb hv
  | succ _ => exact absurd hvb (lkLevel_getLevelOffset_ne_succ v _)
  | param _ | mvar _ | max _ _ | imax _ _ => simp [lkLevelCtorRank]

private theorem lkLevelNormLtLex_eq_base_n {u v : LkLevel}
    (hb : u.getLevelOffset = v.getLevelOffset) :
    lkLevelNormLtLex u v = decide (u.getOffset < v.getOffset) := by
  unfold lkLevelNormLtLex; conv => lhs; unfold lkLevelNormLtLexCore; simp [hb]

private def LkSortedN (xs : List LkLevel) : Prop :=
  xs.Pairwise (fun a b => lkLevelNormLtLex b a = false)

private theorem lkInsertSortedLex_mem_n {x y : LkLevel} {xs : List LkLevel} :
    y ∈ lkInsertSortedLex x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [lkInsertSortedLex]
  | cons z zs ih =>
    unfold lkInsertSortedLex; split
    · simp
    · simp only [List.mem_cons, ih]; exact or_left_comm

private theorem lkInsertSortedLex_sorted_n {x : LkLevel} {xs : List LkLevel}
    (hs : LkSortedN xs) : LkSortedN (lkInsertSortedLex x xs) := by
  induction xs with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    rw [LkSortedN, List.pairwise_cons] at hs; unfold lkInsertSortedLex; split
    · rename_i hlt; rw [LkSortedN, List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hs⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact lkLevelNormLtLex_asymm hlt
      · by_cases hzx : lkLevelNormLtLex z x = true
        · have h := lkLevelNormLtLex_trans hzx hlt; rw [hs.1 z hzy] at h; cases h
        · exact Bool.eq_false_iff.mpr hzx
    · rename_i hge; have hgef := Bool.eq_false_iff.mpr hge
      rw [LkSortedN, List.pairwise_cons]
      refine ⟨fun z hz => (lkInsertSortedLex_mem_n.mp hz).elim (fun h => h ▸ hgef) (hs.1 z),
        ih hs.2⟩

private theorem lkSortLevelsLex_sorted_n (xs : List LkLevel) : LkSortedN (lkSortLevelsLex xs) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons _ _ ih => exact lkInsertSortedLex_sorted_n ih

private theorem lkInsertSortedLex_comm_n (x y : LkLevel) (zs : List LkLevel) :
    lkInsertSortedLex x (lkInsertSortedLex y zs) = lkInsertSortedLex y
      (lkInsertSortedLex x zs) := by
  induction zs with
  | nil =>
    by_cases hxy : x = y
    · subst hxy; rfl
    · rcases lkLevelNormLtLex_total hxy with hlt | hgt
      · simp [lkInsertSortedLex, hlt, lkLevelNormLtLex_asymm hlt]
      · simp [lkInsertSortedLex, hgt, lkLevelNormLtLex_asymm hgt]
  | cons z zs ih =>
    unfold lkInsertSortedLex
    by_cases hxz : lkLevelNormLtLex x z = true
    · by_cases hyz : lkLevelNormLtLex y z = true
      · simp only [hxz, hyz, ↓reduceIte, lkInsertSortedLex]
        by_cases hxy : x = y
        · subst hxy; rfl
        · rcases lkLevelNormLtLex_total hxy with hlt | hgt
          · simp [hlt, lkLevelNormLtLex_asymm hlt]
          · simp [hgt, lkLevelNormLtLex_asymm hgt]
      · have hyzf := Bool.eq_false_iff.mpr hyz
        have hxy : lkLevelNormLtLex x y = true := by
          by_cases heq : y = z; · subst heq; exact hxz
          · rcases lkLevelNormLtLex_total heq with h1 | h2
            · rw [hyzf] at h1; cases h1
            · exact lkLevelNormLtLex_trans hxz h2
        simp [hxz, hyzf, lkLevelNormLtLex_asymm hxy, lkInsertSortedLex]
    · have hxzf := Bool.eq_false_iff.mpr hxz
      by_cases hyz : lkLevelNormLtLex y z = true
      · have hyx : lkLevelNormLtLex y x = true := by
          by_cases heq : x = z; · subst heq; exact hyz
          · rcases lkLevelNormLtLex_total heq with h1 | h2
            · rw [hxzf] at h1; cases h1
            · exact lkLevelNormLtLex_trans hyz h2
        simp [hxzf, hyz, lkLevelNormLtLex_asymm hyx, lkInsertSortedLex]
      · simp [hxzf, Bool.eq_false_iff.mpr hyz, lkInsertSortedLex, ih]

private theorem lkSortLevelsLex_append_singleton_n (xs : List LkLevel) (x : LkLevel) :
    lkSortLevelsLex (xs ++ [x]) = lkInsertSortedLex x (lkSortLevelsLex xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.cons_append, lkSortLevelsLex, ih]
    exact lkInsertSortedLex_comm_n y x _

private theorem lkInsertSortedLex_eq_split_n (x : LkLevel) :
    ∀ (pref suff : List LkLevel),
      (∀ y ∈ pref, lkLevelNormLtLex x y = false) → (∀ y ∈ suff, lkLevelNormLtLex x y = true) →
      lkInsertSortedLex x (pref ++ suff) = pref ++ x :: suff
  | [], [], _, _ => rfl
  | [], s :: _, _, hsuff => by simp [lkInsertSortedLex, hsuff s List.mem_cons_self]
  | p :: ps, suff, hpref, hsuff => by
    simp only [List.cons_append, lkInsertSortedLex, hpref p List.mem_cons_self,
      Bool.false_eq_true, ↓reduceIte]
    exact congrArg (p :: ·)
      (lkInsertSortedLex_eq_split_n x ps suff (fun y hy => hpref y
        (List.mem_cons_of_mem _ hy)) hsuff)

private theorem lkSortedN_le_of_last {pref : List LkLevel} {last x : LkLevel}
    (hs : LkSortedN (pref ++ [last])) (hx : lkLevelNormLtLex x last = false) :
    ∀ y ∈ pref ++ [last], lkLevelNormLtLex x y = false := by
  intro y hy; rcases List.mem_append.mp hy with h1 | h2
  · have hly : lkLevelNormLtLex last y = false := by
      rw [LkSortedN, List.pairwise_append] at hs; exact hs.2.2 y h1 last (List.mem_singleton_self _)
    by_cases hxy : lkLevelNormLtLex x y = true
    · by_cases hxl : x = last
      · subst hxl; rw [hly] at hxy; cases hxy
      · rcases lkLevelNormLtLex_total hxl with hlt | hgt
        · rw [hx] at hlt; cases hlt
        · have := lkLevelNormLtLex_trans hgt hxy; rw [hly] at this; cases this
    · exact Bool.eq_false_iff.mpr hxy
  · simp at h2; subst h2; exact hx

private theorem lkDedupMaxArgs_zero_prefix_n :
    ∀ (zs : List LkLevel) (zLast : LkLevel) (rest : List LkLevel),
      (∀ a ∈ zs, a.getLevelOffset = .zero) → zLast.getLevelOffset = .zero →
      (∀ b ∈ rest, b.getLevelOffset ≠ .zero) →
      lkDedupMaxArgs (zs ++ zLast :: rest) = zLast :: lkDedupMaxArgs rest
  | [], _, [], _, _, _ => rfl
  | [], zLast, r :: _, _, hz, hrest => by
    have hne : zLast.getLevelOffset ≠ r.getLevelOffset := by
      rw [hz]; exact (hrest r List.mem_cons_self).symm
    simp [lkDedupMaxArgs, beq_false_of_ne hne]
  | z :: zs, zLast, rest, hzs, hz, hrest => by
    have hza := hzs z List.mem_cons_self
    cases zs with
    | nil =>
      simp only [List.nil_append, List.cons_append, lkDedupMaxArgs, hza, hz, beq_self_eq_true,
        ↓reduceIte]
      exact lkDedupMaxArgs_zero_prefix_n [] zLast rest (fun _ h => by simp at h) hz hrest
    | cons z2 zs' =>
      have hz2 := hzs z2 (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [List.cons_append, lkDedupMaxArgs, hza, hz2, beq_self_eq_true, ↓reduceIte]
      exact lkDedupMaxArgs_zero_prefix_n (z2 :: zs') zLast rest
        (fun a ha => hzs a (List.mem_cons_of_mem _ ha)) hz hrest

private theorem lkDedupMaxArgs_any_offset_ge_n :
    ∀ (xs : List LkLevel) (k : Nat), LkSortedN xs →
      (lkDedupMaxArgs xs).any (fun y => decide (y.getOffset ≥ k)) =
        xs.any (fun y => decide (y.getOffset ≥ k))
  | [], _, _ | [_], _, _ => rfl
  | x :: y :: rest, k, hs => by
    have hs2 : LkSortedN (y :: rest) := (List.pairwise_cons.mp hs).2
    have hyx : lkLevelNormLtLex y x = false := (List.pairwise_cons.mp hs).1 y List.mem_cons_self
    unfold lkDedupMaxArgs
    by_cases hbb : x.getLevelOffset = y.getLevelOffset
    · simp only [hbb, beq_self_eq_true, ↓reduceIte]
      rw [lkDedupMaxArgs_any_offset_ge_n (y :: rest) k hs2]
      rw [lkLevelNormLtLex_eq_base_n hbb.symm] at hyx
      have hle : x.getOffset ≤ y.getOffset := by simp at hyx; omega
      simp only [List.any_cons]
      by_cases hxk : k ≤ x.getOffset
      · simp [hxk, Nat.le_trans hxk hle]
      · simp [hxk]
    · simp only [beq_false_of_ne hbb, Bool.false_eq_true, ↓reduceIte, List.any_cons]
      rw [lkDedupMaxArgs_any_offset_ge_n (y :: rest) k hs2]; rfl

private theorem lkDedupMaxArgs_head_base_n :
    ∀ (x : LkLevel) (xs : List LkLevel),
      ∃ h tl, lkDedupMaxArgs (x :: xs) = h :: tl ∧ h.getLevelOffset = x.getLevelOffset
  | x, [] => ⟨x, [], rfl, rfl⟩
  | x, y :: rest => by
    unfold lkDedupMaxArgs; by_cases hbb : x.getLevelOffset = y.getLevelOffset
    · simp only [hbb, beq_self_eq_true, ↓reduceIte]
      obtain ⟨h, tl, heq, hb⟩ := lkDedupMaxArgs_head_base_n y rest; exact ⟨h, tl, heq, hb⟩
    · simp only [beq_false_of_ne hbb, Bool.false_eq_true, ↓reduceIte]; exact ⟨x, _, rfl, rfl⟩

private theorem lkSortedN_drop {xs : List LkLevel} (hs : LkSortedN xs) (k : Nat) :
    LkSortedN (xs.drop k) := by
  have h := List.take_append_drop k xs; rw [← h, LkSortedN, List.pairwise_append] at hs
  exact hs.2.1

private theorem lkSortedN_nonZero_from {ys : List LkLevel} {fn : Nat}
    (hs : LkSortedN ys) (hfn : fn < ys.length) (hne : ys[fn].getLevelOffset ≠ .zero) :
    ∀ y ∈ ys.drop fn, y.getLevelOffset ≠ .zero := by
  have hs' := lkSortedN_drop hs fn
  rw [List.drop_eq_getElem_cons hfn, LkSortedN, List.pairwise_cons] at hs'
  intro y hy; rw [List.drop_eq_getElem_cons hfn, List.mem_cons] at hy
  rcases hy with rfl | hy'
  · exact hne
  · intro hz; have hlt := lkLevelNormLtLex_zero_lt_n hz hne; rw [hs'.1 y hy'] at hlt; cases hlt

private theorem lkDropSubsumed_eq_dedup_drop_n {ys : List LkLevel} {fn : Nat} {subsumed : Bool}
    (hs : LkSortedN ys) (hfnLe : fn ≤ ys.length)
    (hzeros : ∀ k (hk : k < fn), (ys[k]'(by omega)).getLevelOffset = .zero)
    (hfirstNon : ∀ (h : fn < ys.length), ys[fn].getLevelOffset ≠ .zero)
    (hsub : subsumed =
      if hpos : 0 < fn then
        (ys.drop fn).any (fun y => decide (y.getOffset ≥ (ys[fn - 1]'(by omega)).getOffset))
      else false) :
    let start := if subsumed then fn else if 0 < fn then fn - 1 else 0
    lkDropSubsumedExplicit (lkDedupMaxArgs ys) = lkDedupMaxArgs (ys.drop start) ∧
    (start + 1 < ys.length → ∀ k, start ≤ k → ∀ (hk2 : k < ys.length), ys[k] ≠ .zero) := by
  dsimp only; by_cases hfn0 : fn = 0
  · subst hfn0; have hsubF : subsumed = false := by simpa using hsub
    subst hsubF; simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, List.drop_zero]
    cases ys with
    | nil => exact ⟨rfl, fun h => by simp at h⟩
    | cons y rest =>
      have hyne := hfirstNon (Nat.zero_lt_succ _)
      obtain ⟨h, tl, hdd, hhb⟩ := lkDedupMaxArgs_head_base_n y rest
      have hne0 : (h.getLevelOffset == .zero) = false := beq_false_of_ne (hhb.symm ▸ hyne)
      refine ⟨by rw [hdd]; simp [lkDropSubsumedExplicit, hne0], fun _ k _ hk2 hz => ?_⟩
      exact lkSortedN_nonZero_from hs (Nat.zero_lt_succ _) hyne ((y :: rest)[k]'hk2)
        (List.getElem_mem hk2) (by rw [hz]; rfl)
  · have hpos : 0 < fn := Nat.pos_of_ne_zero hfn0
    have hfn1Lt : fn - 1 < ys.length := by omega
    let zLast := ys[fn - 1]'hfn1Lt
    have hzLast : zLast.getLevelOffset = .zero := hzeros (fn - 1) (by omega)
    have hrestNZ : ∀ b ∈ ys.drop fn, b.getLevelOffset ≠ .zero := by
      by_cases hlt : fn < ys.length
      · exact lkSortedN_nonZero_from hs hlt (hfirstNon hlt)
      · rw [List.drop_eq_nil_of_le (by omega)]; intro _ h; simp at h
    have hsplit : ys = ys.take (fn - 1) ++ zLast :: ys.drop fn := by
      have h1 := (List.take_append_drop (fn - 1) ys).symm
      rwa [List.drop_eq_getElem_cons hfn1Lt, show fn - 1 + 1 = fn by omega] at h1
    have hzs : ∀ a ∈ ys.take (fn - 1), a.getLevelOffset = .zero := fun a ha => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      have hk1 : k < fn - 1 := by rw [List.length_take] at hk; omega
      rw [List.getElem_take]; exact hzeros k (by omega)
    have hddAll : lkDedupMaxArgs ys = zLast :: lkDedupMaxArgs (ys.drop fn) := by
      conv => lhs; rw [hsplit]
      exact lkDedupMaxArgs_zero_prefix_n (ys.take (fn - 1)) zLast (ys.drop fn) hzs hzLast hrestNZ
    have hany := lkDedupMaxArgs_any_offset_ge_n (ys.drop fn) zLast.getOffset (lkSortedN_drop hs fn)
    have hsubEq : subsumed = (ys.drop fn).any (fun y => decide
      (y.getOffset ≥ zLast.getOffset)) := by
      simpa [hpos, zLast] using hsub
    cases hsb : subsumed with
    | true =>
      simp only [↓reduceIte]
      have hanyT : (lkDedupMaxArgs (ys.drop fn)).any
          (fun y => decide (y.getOffset ≥ zLast.getOffset)) = true := by rw [hany, ← hsubEq, hsb]
      refine ⟨by rw [hddAll]; simp [lkDropSubsumedExplicit, hzLast, hanyT],
        fun _ k hk1 hk2 hz => ?_⟩
      have hk' : k - fn < (ys.drop fn).length := by rw [List.length_drop]; omega
      have heq : (ys.drop fn)[k - fn]'hk' = ys[k]'hk2 := by rw [List.getElem_drop]; congr 1; omega
      exact hrestNZ _ (heq ▸ List.getElem_mem hk') (by rw [hz]; rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hpos]
      have hanyF : (lkDedupMaxArgs (ys.drop fn)).any
          (fun y => decide (y.getOffset ≥ zLast.getOffset)) = false := by rw [hany, ← hsubEq, hsb]
      have hdrop1 : ys.drop (fn - 1) = zLast :: ys.drop fn := by
        rw [List.drop_eq_getElem_cons hfn1Lt, show fn - 1 + 1 = fn by omega]
      have hdd1 : lkDedupMaxArgs (ys.drop (fn - 1)) = zLast :: lkDedupMaxArgs (ys.drop fn) := by
        rw [hdrop1]; exact lkDedupMaxArgs_zero_prefix_n [] zLast (ys.drop fn)
          (fun _ h => by simp at h) hzLast hrestNZ
      refine ⟨by rw [hddAll, hdd1]; simp [lkDropSubsumedExplicit, hzLast, hanyF],
        fun hgt k hk1 hk2 hz => ?_⟩
      by_cases hkf : fn ≤ k
      · have hk' : k - fn < (ys.drop fn).length := by rw [List.length_drop]; omega
        have heq : (ys.drop fn)[k - fn]'hk' = ys[k]'hk2 := by rw [List.getElem_drop]; congr 1; omega
        exact hrestNZ _ (heq ▸ List.getElem_mem hk') (by rw [hz]; rfl)
      · have hkeq : k = fn - 1 := by omega
        subst hkeq; have hfnLt : fn < ys.length := by omega
        have hk' : 0 < (ys.drop fn).length := by rw [List.length_drop]; omega
        have heq : (ys.drop fn)[0]'hk' = ys[fn]'hfnLt := by rw [List.getElem_drop]; simp
        have hnotge : ¬ ys[fn].getOffset ≥ zLast.getOffset := by
          have := List.any_eq_false.mp (hsubEq.symm.trans hsb) ys[fn] (heq ▸ List.getElem_mem hk')
          simpa using this
        have hzo : zLast.getOffset = 0 := by change (ys[fn - 1]).getOffset = 0; rw [hz]; rfl
        omega

private def lkOptMaxN : Option LkLevel → LkLevel → LkLevel
  | none, t => t | some a, t => .max a t
private def lkFoldOptN : Option LkLevel → List LkLevel → LkLevel
  | none, xs => lkMkNaryMax xs | some a, xs => xs.foldl LkLevel.max a
private theorem lkFoldOptN_singleton (acc : Option LkLevel) (t : LkLevel) :
    lkFoldOptN acc [t] = lkOptMaxN acc t := by cases acc <;> rfl
private theorem lkFoldOptN_cons_ne_nil (acc : Option LkLevel) (t : LkLevel) {xs : List LkLevel}
    (_ : xs ≠ []) : lkFoldOptN acc (t :: xs) = lkFoldOptN (some (lkOptMaxN acc t)) xs := by
  cases acc <;> rfl
private theorem lkLevel_addOffset_ne_zero_n {u : LkLevel} (h : u ≠ .zero) (k : Nat) :
    u.addOffset k ≠ .zero := by cases k with | zero => exact h | succ _ => intro hc; cases hc
private theorem lkLevel_addOffset_add_n (u : LkLevel) (a b : Nat) :
    (u.addOffset a).addOffset b = u.addOffset (a + b) := by
  induction b with
  | zero => simp [LkLevel.addOffset]
  | succ b ih => simp [LkLevel.addOffset, ih]
private theorem lkLevel_addOffset_base_sum_n (u : LkLevel) (k : Nat) :
    u.getLevelOffset.addOffset (k + u.getOffset) = u.addOffset k := by
  rw [Nat.add_comm, ← lkLevel_addOffset_add_n, lkLevel_addOffset_getOffset]

private theorem load_word_step_n {base idx : BitVec 64} {ws : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} {P : BitVec 64 → Prop}
    (hk : idx.toNat < ws.length) (hfit : 8 * ws.length < 2 ^ 64)
    (hm : (F ⋆ bytes base (bytes64 ws)) m) (hP : P (ws[idx.toNat]'hk)) :
    ∃ v, loadVal m i64 (base + idx * 8#64) = some v ∧ P v := by
  have hm' : (bytes base (bytes64 ws ++ []) ⋆ F) m := by simp only [List.append_nil]; fperm hm
  exact lkU64LoadAt hk (by simp; omega) hm' hP

private theorem store_word_step_n {base idx w : BitVec 64} {ws : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Mem 64 → Prop}
    (hk : idx.toNat < ws.length) (hfit : 8 * ws.length < 2 ^ 64)
    (hm : (F ⋆ bytes base (bytes64 ws)) m)
    (hQ : ∀ m', (F ⋆ bytes base (bytes64 (ws.set idx.toNat w))) m' → Q m') :
    storeOk m i64 (base + idx * 8#64) ∧ Q (storeMem m i64 (base + idx * 8#64) w) := by
  have hm' : (bytes base (bytes64 ws ++ []) ⋆ F) m := by simp only [List.append_nil]; fperm hm
  have hsp := bytes64_split_word hk (by simp; omega) hm'
  have haddr : base + idx * 8#64 = base + BitVec.ofNat 64 (8 * idx.toNat) := by
    change base + idx * (8 : BitVec 64) = _
    rw [Core.ProofsCoreAlgLevel.bv64_mul8_eq idx (by omega)]
  have hsp' : (cell64 (base + BitVec.ofNat 64 (8 * idx.toNat)) (ws[idx.toNat]'hk) ⋆
      (bytes base (bytes64 (ws.take idx.toNat)) ⋆
        bytes (base + BitVec.ofNat 64 (8 * (idx.toNat + 1)))
          (bytes64 (ws.drop (idx.toNat + 1)) ++ []) ⋆ F)) m := by fperm hsp
  refine store_cell64_step _ w hsp' haddr fun m' hm1 => hQ m' ?_
  have hmg := bytes64_merge_word (base := base) (ws := ws) (k := idx.toNat) (v := w) (tail := [])
    (F := F) hk (by simp; omega) (by fperm hm1)
  simp only [List.append_nil] at hmg; fperm hmg

private theorem list_set_middle_n {α : Type} (l r : List α) (x y : α) :
    (l ++ x :: r).set l.length y = l ++ y :: r := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]

private theorem list_perm_split_insert_n {α : Type} (pL pR suff : List α) (x : α) :
    (pL ++ x :: pR ++ suff).Perm (pL ++ pR ++ x :: suff) := by
  have h1 : (pL ++ x :: pR ++ suff) = pL ++ (x :: pR) ++ suff := by
    simp [List.append_assoc]
  have h2 : (pL ++ pR ++ x :: suff) = pL ++ (pR ++ [x]) ++ suff := by
    simp [List.append_assoc]
  rw [h1, h2]
  exact ((List.Perm.refl pL).append (List.perm_append_singleton x pR).symm).append
    (List.Perm.refl _)

private theorem lkSortLevelsLex_take_step_n {lvls : List LkLevel} {i : Nat} (hi : i < lvls.length) :
    lkSortLevelsLex (lvls.take (i + 1)) =
      lkInsertSortedLex (lvls[i]'hi) (lkSortLevelsLex (lvls.take i)) := by
  rw [List.take_succ_eq_append_getElem hi, lkSortLevelsLex_append_singleton_n]

private theorem lkLevel_take1_sort_n (lvls : List LkLevel) :
    lkSortLevelsLex (lvls.take 1) ++ lvls.drop 1 = lvls := by cases lvls <;> rfl

/-- Temporary-handle multiset for `lk_level_finish_max`'s dedup loop (`res` owned iff `some`). -/
private abbrev lkFmT (T : BitVec 64 → Nat) (accOpt : Option LkLevel) (res : BitVec 64) :
    BitVec 64 → Nat :=
  match accOpt with | none => T | some _ => rcAdd1 T res

/-- Two-zone exact-RC specification of `lk_level_finish_max(rt, pool, lvlsPtr, n, extraK)`:
takes BORROWED protected array `lvlsPtr[0..n-1]`, permutes in-place,
  returns OWNED `r` (`rcAdd1 T r`)
or `0#64` on depth overflow / OOM (ZERO `LkBaseWorld`, ZERO `lkLevelSize < 2^60`!). -/
@[expose] def lkLevelFinishMaxTwoZoneSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, lvlsPtr, n, extraK, ()) m Q _ =>
    ∃ (H0 H : LkHeapMap) (R0 T : BitVec 64 → Nat) (ext : AllocMap)
      (lvls : List LkLevel) (ptrs : List (BitVec 64)) (F : Mem 64 → Prop),
      LkTempState H0 R0 H T ∧
      LkExtFramed ext (region lvlsPtr (8 * ptrs.length) ⋆ F) ∧
      ptrs.length = n.toNat ∧ lvls.length = n.toNat ∧ 8 * ptrs.length < 2 ^ 64 ∧
      extraK.toNat < 2 ^ 60 ∧
      (∀ k (hkp : k < ptrs.length) (hkl : k < lvls.length),
        LiveLevelIn H (ptrs[k]'hkp) (lvls[k]'hkl) ∧ LkProtected H0 H T (ptrs[k]'hkp)) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ bytes lvlsPtr (bytes64 ptrs) ⋆ F) m ∧
      ∀ r H' ptrs' m',
        LkHeapLeOn (LkProtected H0 H T) H H' →
        LkTempState H0 R0 H' (if r = 0#64 then T else rcAdd1 T r) →
        ptrs'.length = ptrs.length → ptrs'.Perm ptrs →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ bytes lvlsPtr (bytes64 ptrs') ⋆ F) m' →
        (r ≠ 0#64 → LiveLevelIn H' r (lkFinishMaxLex lvls extraK.toNat)) →
        Q (r, ()) m'

private def fmKLetN {ts : List Ty} (v : Tup Val ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := s) _ k => if h : s = ts then k (h ▸ v) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def fmKJnzEN : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ f => f | _ => .ret (.imm 0, ())
private def fmKGrpB0N {ts : List Ty} (J : Cont ts) (x : Tup Val ts) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) b _ =>
    if h : s = [ts] then Blocks.get (h ▸ b (h ▸ (J, ()))) .here x else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def fmPostSortExprN (rt pool lvlsPtr n extraK : BitVec 64) : Expr Val Cont [i64] :=
  lk_level_finish_max_body Val Cont (rt, pool, lvlsPtr, n, extraK, ())
  |> fmKGrpB0N (ts := [i64]) (fun _ _ => True) (0#64, ())
  |> fmKLetN (ts := [Ty.bool]) (false, ()) |> fmKJnzEN
private def fmDedupExprN (rt pool lvlsPtr n extraK start : BitVec 64) : Expr Val Cont [i64] :=
  fmPostSortExprN rt pool lvlsPtr n extraK
  |> fmKGrpB0N (ts := [i64]) (fun _ _ => True) (0#64, ())
  |> fmKGrpB0N (ts := []) (fun _ _ => True) ()
  |> fmKGrpB0N (ts := [i32]) (fun _ _ => True) (0#32, ())
  |> fmKGrpB0N (ts := [i64]) (fun _ _ => True) (start, ())

private theorem lkExtFramed_of_region_bytes {ext : AllocMap} {p : BitVec 64} {n : Nat}
    {ws : List (BitVec 64)} {F : Mem 64 → Prop} (hlen : ws.length = n)
    (hFr : LkExtFramed ext (region p (8 * n) ⋆ F)) :
    LkExtFramed ext (bytes p (bytes64 ws) ⋆ F) := fun q c hqc mPF hmPF =>
  hFr q c hqc mPF (sep_mono (fun _ hb => by
    rw [show 8 * n = (bytes64 ws).length by rw [bytes64_length, hlen]]
    exact bytes_to_region hb) hmPF)

private def lkFmResOk (accOpt : Option LkLevel) (res : BitVec 64) : Prop :=
  match accOpt with | none => res = 1#64 | some _ => True

/-- Drop `res` (owned iff `accOpt = some _`, scalar `1#64` if `accOpt = none`) cleanly on OOM. -/
private theorem lkFm_dec_res_step {rt res : BitVec 64} {H0 H : LkHeapMap}
    {R0 T : BitVec 64 → Nat} {ext : AllocMap} {accOpt : Option LkLevel}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hs : LkTempState H0 R0 H (lkFmT T accOpt res))
    (hres : lkFmResOk accOpt res)
    (hExtFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkTempState H0 R0 H' T → LkHeapLeOn (LkProtected H0 H T) H H' →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, res, ()) m Q X := by
  cases accOpt with
  | none =>
    dsimp only [lkFmT] at hs; subst hres
    have hnone : H 1#64 = none := by
      cases h : H 1#64 with
      | none => rfl
      | some o => exact False.elim (by have := (hs.2.1 1#64 o h).2; revert this; decide)
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inr (Or.inl (by decide))) fun m' hm' => ?_
    have hd : H.decSharedAt 1#64 = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
    exact hQ 0#32 H m' hs (LkHeapLeOn.refl _ H) (hd ▸ hm')
  | some _ =>
    dsimp only [lkFmT] at hs
    exact lkTempState_dec hs hExtFr hm hQ

private theorem lk_level_finish_max_dedup_tz_wp {Γ : Env}
    {rt pool lvlsPtr n extraK start : BitVec 64} {H0 H1 : LkHeapMap} {R0 T : BitVec 64 → Nat}
    {ext : AllocMap} {lvls ys : List LkLevel} {ptrsS : List (BitVec 64)}
    {F : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAddOff : Γ.Has "lk_level_add_offset" lkLevelAddOffsetTwoZoneSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetLiveSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hMkMax : Γ.Has "lk_level_mk_max_raw" lkLevelMkMaxRawExtSpec)
    (hs1 : LkTempState H0 R0 H1 T) (hExtFr : LkExtFramed ext (bytes lvlsPtr (bytes64 ptrsS) ⋆ F))
    (hllen0 : lvls.length = n.toNat) (hysEq : ys = lkSortLevelsLex lvls)
    (hysLen : ys.length = n.toNat) (hptrsSLen : ptrsS.length = n.toNat)
    (hfitS : 8 * ptrsS.length < 2 ^ 64) (hexK : extraK.toNat < 2 ^ 60)
    (hysRealAt : ∀ k (hk : k < n.toNat),
      LiveLevelIn H1 (ptrsS[k]'(by omega)) (ys[k]'(by omega)) ∧
      LkProtected H0 H1 T (ptrsS[k]'(by omega)))
    (hdropEq : lkDropSubsumedExplicit (lkDedupMaxArgs ys) = lkDedupMaxArgs (ys.drop start.toNat))
    (hdropNz : start.toNat + 1 < ys.length →
      ∀ k, start.toNat ≤ k → ∀ (hk : k < ys.length), ys[k] ≠ .zero)
    (hgeZero : n.toNat ≤ start.toNat → n.toNat = 0)
    (hm1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆ F) m1)
    (hFinishQ : ∀ r H' m', LkHeapLeOn (LkProtected H0 H1 T) H1 H' →
      LkTempState H0 R0 H' (if r = 0#64 then T else rcAdd1 T r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆ F) m' →
      (r ≠ 0#64 → LiveLevelIn H' r (lkFinishMaxLex lvls extraK.toNat)) →
      Q (r, ()) m') :
    wp Γ Q X (fmDedupExprN rt pool lvlsPtr n extraK start) m1 := by
  dsimp only [fmDedupExprN, fmPostSortExprN, fmKGrpB0N, fmKLetN, fmKJnzEN,
    lk_level_finish_max_body, Blocks.get, ↓reduceDIte]
  have hLH1 := lkTwoZoneExt_to_liveHeapInv (sep_h3 hm1) (lkTempState_objWf_csSz hs1)
  by_cases hstGe : n.toNat ≤ start.toNat
  · have hn0 : n.toNat = 0 := hgeZero hstGe
    have hlvlsNil : lvls = [] := List.eq_nil_of_length_eq_zero (by omega)
    fsimp [wpN]; refine jnz_t (bv64_ule_t_n hstGe) ?_
    refine wpCall hAddOff ⟨H0, H1, R0, T, .zero, ext, bytes lvlsPtr (bytes64 ptrsS) ⋆ F,
      hs1, hExtFr, rfl, sep_h3 hm1, fun r H' m' hle' hs' hrL hm' => ?_⟩
    exact hFinishQ r H' m' hle' hs' (sep_uh3 hm') (fun hr0 => by
      simpa [hlvlsNil, lkFinishMaxLex_nil] using hrL hr0)
  · have hstLt : start.toNat < n.toNat := by omega
    have hst1 := bv64_add1_n (a := start) (by omega)
    have hlvlsNe : lvls ≠ [] := fun h => by subst h; simp at hllen0; omega
    fsimp [wpN]; refine jnz_f (bv64_ule_f hstGe) ?_
    refine load_word_step_n (idx := start) (by omega) hfitS (by fperm hm1) ?_
    refine wpCall hGLOff ⟨rt, H1, ys[start.toNat]'(by omega), hLH1, (hysRealAt start.toNat hstLt).1,
      fun prev0 hprev0 hclPrev0 => ?_⟩
    have hprev0Prot : LkProtected H0 H1 T prev0 :=
      hclPrev0 (LkProtected H0 H1 T) (lkProtected_closed hs1) (hysRealAt start.toNat hstLt).2
    refine load_word_step_n (idx := start) (by omega) hfitS (by fperm hm1) ?_
    refine wpCall hGOff <|
      lkTwoZoneExt_level_get_offset (sep_h3 hm1) (hysRealAt start.toNat hstLt).1 ?_
    refine wp_while_record (ts := [i64, i64, i64, i64])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × LkLevel × Option LkLevel × LkHeapMap)
      (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()))
      (fun st => n.toNat - st.2.2.2.1.toNat)
      (fun st =>
        let (prev, prevK, res, idx, prevLvl, accOpt, Hc) := st
        start.toNat + 1 ≤ idx.toNat ∧ idx.toNat ≤ n.toNat ∧
        LkHeapLeOn (LkProtected H0 H1 T) H1 Hc ∧
        LkTempState H0 R0 Hc (lkFmT T accOpt res) ∧
        prevLvl ∈ ys ∧ (start.toNat + 1 < n.toNat → prevLvl ≠ .zero) ∧
        LiveLevelIn Hc prev prevLvl.getLevelOffset ∧ LkProtected H0 Hc T prev ∧
        prevK = BitVec.ofNat 64 prevLvl.getOffset ∧
        (match accOpt with | none => res = 1#64 | some a => a ≠ .zero ∧ LiveLevelIn Hc res a) ∧
        lkFoldOptN accOpt
          ((lkDedupMaxArgs (prevLvl :: ys.drop idx.toNat)).map
            (fun x => x.addOffset extraK.toNat)) =
          lkFinishMaxLex lvls extraK.toNat)
      (fun st => LkTwoZoneExtInv rt st.2.2.2.2.2.2 LkPersistMap.empty ext ⋆
        bytes lvlsPtr (bytes64 ptrsS) ⋆ F) emp
      (fun _ hL4 => hL4 (prev0, BitVec.ofNat 64 (ys[start.toNat]'(by omega)).getOffset,
          1#64, start + 1#64, ys[start.toNat]'(by omega), none, H1) m1
        ⟨by rw [hst1]; exact Nat.le_refl _, by rw [hst1]; omega, LkHeapLeOn.refl _ H1, hs1,
          List.getElem_mem (by omega),
          fun hgt => hdropNz (by omega) start.toNat (Nat.le_refl _) (by omega),
          hprev0, hprev0Prot, rfl, rfl, by
            dsimp only [lkFoldOptN]
            rw [hst1, ← List.drop_eq_getElem_cons (by omega), ← hdropEq, hysEq,
              ← lkFinishMaxLex_eq_of_ne_nil hlvlsNe]⟩
        (by rw [sep_emp]; exact hm1))
      fun _ ⟨prev, prevK, res, idx, prevLvl, accOpt, Hc⟩ m2
        ⟨hidxGe, hidxLe, hle1c, hsc, hprevMem, hprevNz, hprevReal, hprevProt, hprevKEq, hresInv,
          hfoldInv⟩ hm2 ih4 => ?_
    rw [sep_emp] at hm2; dsimp only at hm2; dsimp only [Blocks.get] at ⊢
    have hprevOff : extraK.toNat + prevLvl.getOffset < 2 ^ 64 := by
      have h1 : prevLvl.getOffset < 2 ^ 60 := by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hprevMem
        exact liveLevelIn_getOffset_lt_2_60 (lkTwoZoneExt_align16 (sep_h3 hm1))
          (hysRealAt j (by omega)).1
      omega
    have htotK : (extraK + prevK).toNat = extraK.toNat + prevLvl.getOffset := by
      rw [hprevKEq, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : prevLvl.getOffset < 2 ^ 64), Nat.mod_eq_of_lt hprevOff]
    have hTle : ∀ p, T p ≤ lkFmT T accOpt res p := fun p => by
      cases accOpt with | none => exact Nat.le_refl _ | some _ => exact rc_le_add1 T res p
    have hSub1c : ∀ p, LkProtected H0 H1 T p → LkProtected H0 Hc T p := fun p hp =>
      hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
        (liveFootprint_reach hs1.2.2.1 hs1.2.2.2.1)
        (LkHeapLeOn.anti (fun _ h => Or.inr h) hle1c)
        (fun _ hr => TwoZoneReach.root hr) p hR)
    have hresTriv : lkFmResOk accOpt res := by
      cases accOpt with | none => exact hresInv | some _ => trivial
    by_cases hidxLt : idx.toNat < n.toNat
    · let curLvl := ys[idx.toNat]'(by omega)
      have hcurMem : curLvl ∈ ys := List.getElem_mem (by omega)
      have hcurLive : LiveLevelIn Hc (ptrsS[idx.toNat]'(by omega)) curLvl :=
        liveLevelIn_mono_protected hs1 hle1c (hysRealAt idx.toNat hidxLt).2
          (hysRealAt idx.toNat hidxLt).1
      have hcurProt : LkProtected H0 Hc T (ptrsS[idx.toNat]'(by omega)) :=
        hSub1c _ (hysRealAt idx.toNat hidxLt).2
      have hidx1 := bv64_add1_n (a := idx) (by omega)
      have hdropSplit : ys.drop idx.toNat = curLvl :: ys.drop (idx.toNat + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hLHc := lkTwoZoneExt_to_liveHeapInv (sep_h3 hm2) (lkTempState_objWf_csSz hsc)
      fsimp [wpN]; refine jnz_t (bv64_ult_t hidxLt) ?_
      refine load_word_step_n (idx := idx) (by omega) hfitS (by fperm hm2) ?_
      refine wpCall hGLOff ⟨rt, Hc, curLvl, hLHc, hcurLive, fun curr hcurr hclCurr => ?_⟩
      have hcurrProt : LkProtected H0 Hc T curr :=
        hclCurr (LkProtected H0 Hc T) (fun p q hp he =>
          hp.elim (fun h0 => Or.inl ((lkTempState_rev_H0 hsc).2 p q h0 he))
            (fun hR => Or.inr (TwoZoneReach.step hR he))) hcurProt
      refine wpCall hGOff <| lkTwoZoneExt_level_get_offset (sep_h3 hm2) hcurLive ?_
      refine wpCall hEq <| lkTwoZoneExt_level_eq (lkTempState_mpzBound hsc) (sep_h3 hm2)
        hcurr hprevReal fun eq m3 hm3 heq => ?_
      have hm3' : (LkTwoZoneExtInv rt Hc LkPersistMap.empty ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆
        F) m3 :=
        sep_uh3 hm3
      rcases heq with rfl | rfl
      · fsimp [wpN]; refine jnz_np (by split <;> decide) ?_
        refine wp_join_state (ts := [i64, i64, i64])
          (α := BitVec 64 × BitVec 64 × BitVec 64 × Option LkLevel × LkHeapMap)
          (fun st => (st.1, st.2.1, st.2.2.1, ()))
          (fun st m4 =>
            let (pr', prk', r', ao', H') := st
            LkHeapLeOn (LkProtected H0 H1 T) H1 H' ∧
            LkTempState H0 R0 H' (lkFmT T ao' r') ∧
            LiveLevelIn H' pr' curLvl.getLevelOffset ∧ LkProtected H0 H' T pr' ∧
            prk' = BitVec.ofNat 64 curLvl.getOffset ∧
            (match ao' with | none => r' = 1#64 | some a => a ≠ .zero ∧ LiveLevelIn H' r' a) ∧
            lkFoldOptN ao'
              ((lkDedupMaxArgs (curLvl :: ys.drop (idx.toNat + 1))).map
                (fun x => x.addOffset extraK.toNat)) =
              lkFinishMaxLex lvls extraK.toNat ∧
            (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆ F) m4)
          ?_ ?_
        · rintro _ ⟨pr', prk', r', ao', H'⟩ m4 ⟨hle', hs', hpr', hprP', hprk', hr', hfl', hm4⟩
          dsimp only [Blocks.get]; fsimp [wpN]
          exact ih4 (pr', prk', r', idx + 1#64, curLvl, ao', H') m4
            (by dsimp only; rw [hidx1]; omega)
            ⟨by rw [hidx1]; omega, by rw [hidx1]; omega, hle', hs', hcurMem,
              fun _ => hdropNz (by omega) idx.toNat (by omega) (by omega),
              hpr', hprP', hprk', hr', by rw [hidx1]; exact hfl'⟩
            (by rw [sep_emp]; exact hm4)
        · intro Jstep hJstep
          cases hbe : (curLvl.getLevelOffset == prevLvl.getLevelOffset) with
          | true =>
            have hbeSym : (prevLvl.getLevelOffset == curLvl.getLevelOffset) = true := by
              rw [beq_iff_eq] at hbe ⊢; exact hbe.symm
            have hbeEq : curLvl.getLevelOffset = prevLvl.getLevelOffset := beq_iff_eq.mp hbe
            fsimp [wpN]; simp only [hbeEq, ↓reduceIte]; refine jnz_ne_t (by decide) ?_
            have hfl' : lkFoldOptN accOpt
                ((lkDedupMaxArgs (curLvl :: ys.drop (idx.toNat + 1))).map
                  (fun x => x.addOffset extraK.toNat)) = lkFinishMaxLex lvls extraK.toNat := by
              rw [hdropSplit] at hfoldInv; simpa [lkDedupMaxArgs, hbeSym] using hfoldInv
            exact hJstep (curr, BitVec.ofNat 64 curLvl.getOffset, res, accOpt, Hc) m3
              ⟨hle1c, hsc, hcurr, hcurrProt, rfl, hresInv, hfl', hm3'⟩
          | false =>
            have hbeSym : (prevLvl.getLevelOffset == curLvl.getLevelOffset) = false := by
              rw [beq_eq_false_iff_ne] at hbe ⊢; exact Ne.symm hbe
            have hbeNe : curLvl.getLevelOffset ≠ prevLvl.getLevelOffset :=
              beq_eq_false_iff_ne.mp hbe
            fsimp [wpN]; simp only [hbeNe, ↓reduceIte]; refine jnz_ne_f rfl ?_
            refine wpCall hAddOff ⟨H0, Hc, R0, lkFmT T accOpt res, prevLvl.getLevelOffset, ext,
              bytes lvlsPtr (bytes64 ptrsS) ⋆ F, hsc, hExtFr, hprevReal, sep_h3 hm3',
              fun term H2 m4 hleC2 hs2 htermL hm4 => ?_⟩
            have hleC2T : LkHeapLeOn (LkProtected H0 Hc T) Hc H2 :=
              LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T hTle hp) hleC2
            have hle12 : LkHeapLeOn (LkProtected H0 H1 T) H1 H2 :=
              LkHeapLeOn.trans hle1c (LkHeapLeOn.anti hSub1c hleC2T)
            have hSubC2 : ∀ p, LkProtected H0 Hc T p → LkProtected H0 H2 T p := fun p hp =>
              hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
                (liveFootprint_reach hsc.2.2.1 fun q hq => hsc.2.2.2.1 q
                  (Nat.lt_of_lt_of_le hq (hTle q)))
                (LkHeapLeOn.anti (fun _ h => Or.inr h) hleC2T)
                (fun _ hr => TwoZoneReach.root hr) p hR)
            by_cases hterm0 : term = 0#64
            · subst hterm0; rw [ite_eq_left rfl] at hs2; clear ih4; fsimp [wpN]
              refine jnz_p rfl <| wpCall hDec <|
                lkFm_dec_res_step hs2 hresTriv hExtFr hm4 fun _ H3 m5 hs3 hle23 hm5 => ?_
              have hle13 : LkHeapLeOn (LkProtected H0 H1 T) H1 H3 :=
                LkHeapLeOn.trans hle12 (LkHeapLeOn.anti (fun p hp => hSubC2 p (hSub1c p hp)) hle23)
              exact hFinishQ 0#64 H3 m5 hle13 (by simp [hs3]) (sep_uh3 hm5) (fun h => absurd rfl h)
            · rw [ite_eq_right hterm0] at hs2
              have htermReal := htermL hterm0
              dsimp only [Arg.val] at htermReal
              rw [htotK, lkLevel_addOffset_base_sum_n] at htermReal
              let termLvl := prevLvl.addOffset extraK.toNat
              have htermNz : termLvl ≠ .zero :=
                lkLevel_addOffset_ne_zero_n (hprevNz (by omega)) extraK.toNat
              have hflNext : lkFoldOptN (some (lkOptMaxN accOpt termLvl))
                  ((lkDedupMaxArgs (curLvl :: ys.drop (idx.toNat + 1))).map
                    (fun x => x.addOffset extraK.toNat)) = lkFinishMaxLex lvls extraK.toNat := by
                rw [hdropSplit] at hfoldInv
                simp only [lkDedupMaxArgs, hbeSym, Bool.false_eq_true, ↓reduceIte,
                  List.map_cons] at hfoldInv
                have hne : ((lkDedupMaxArgs (curLvl :: ys.drop (idx.toNat + 1))).map
                    (fun x => x.addOffset extraK.toNat)) ≠ [] := fun h =>
                  lkDedupMaxArgs_ne_nil (by simp) (List.map_eq_nil_iff.mp h)
                rwa [← lkFoldOptN_cons_ne_nil accOpt termLvl hne]
              have hcurr2 : LiveLevelIn H2 curr curLvl.getLevelOffset :=
                liveLevelIn_mono_protected hsc hleC2 (lkProtected_mono_T hTle hcurrProt) hcurr
              have hcurrProt2 : LkProtected H0 H2 T curr := hSubC2 curr hcurrProt
              fsimp [wpN]; refine jnz_np hterm0 ?_
              refine wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap) (fun st => st.1)
                (fun st m5 =>
                  LkHeapLeOn (LkProtected H0 H2 T) H2 st.2 ∧
                  LkTempState H0 R0 st.2 (rcAdd1 T st.1) ∧
                  lkOptMaxN accOpt termLvl ≠ .zero ∧
                  LiveLevelIn st.2 st.1 (lkOptMaxN accOpt termLvl) ∧
                  (LkTwoZoneExtInv rt st.2 LkPersistMap.empty ext ⋆
                    bytes lvlsPtr (bytes64 ptrsS) ⋆ F) m5)
                (fun _ ⟨r', H3⟩ m5 ⟨hle23, hs3, hnz', hr', hm5⟩ =>
                  have hle13 : LkHeapLeOn (LkProtected H0 H1 T) H1 H3 :=
                    LkHeapLeOn.trans hle12 (LkHeapLeOn.anti (fun p hp => hSubC2 p
                      (hSub1c p hp)) hle23)
                  have hSub23 : ∀ p, LkProtected H0 H2 T p → LkProtected H0 H3 T p := fun p hp =>
                    hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
                      (liveFootprint_reach hs2.2.2.1 fun q hq => hs2.2.2.2.1 q
                        (rcSupp_sub_add1 _ term q (Nat.lt_of_lt_of_le hq (hTle q))))
                      (LkHeapLeOn.anti (fun _ h => Or.inr h) hle23)
                      (fun _ hr => TwoZoneReach.root hr) p hR)
                  have hcurr3 : LiveLevelIn H3 curr curLvl.getLevelOffset :=
                    liveLevelIn_mono_on hle23
                      (fun p q hp he => hp.elim (fun h0 => Or.inl
                        ((lkTempState_rev_H0 hs2).2 p q h0 he))
                        (fun hR => Or.inr (TwoZoneReach.step hR he))) hcurrProt2 hcurr2
                  hJstep (curr, BitVec.ofNat 64 curLvl.getOffset, r',
                      some (lkOptMaxN accOpt termLvl), H3) m5
                    ⟨hle13, hs3, hcurr3, hSub23 curr hcurrProt2, rfl, ⟨hnz', hr'⟩, hflNext, hm5⟩) ?_
              intro Jres hJres
              cases accOpt with
              | none =>
                subst hresInv; fsimp [wpN]
                exact jnz_p rfl (hJres (term, H2) m4 ⟨LkHeapLeOn.refl _ H2, hs2, htermNz, htermReal,
                  sep_uh3 hm4⟩)
              | some a =>
                rcases hresInv with ⟨haNz, haReal⟩
                have haReal2 : LiveLevelIn H2 res a :=
                  liveLevelIn_mono_protected hsc hleC2 (lkProtected_of_T
                    (rcAdd1_self_pos T res)) haReal
                have hresNe1 : res ≠ 1#64 :=
                  fun h => haNz ((liveLevelIn_zero_iff_n hs2.2.1 haReal2).1.mp h)
                fsimp [wpN]; refine jnz_np hresNe1 ?_
                refine wpCall hMkMax <| lkTempState_mk_bin_step (tag := 2) (seed := 2251#64)
                  (Or.inl rfl) hs2 haReal2 htermReal hExtFr hm4
                  fun r H3 m5 hle23 hs3 hres3 hm5 => ?_
                by_cases hr0 : r = 0#64
                · subst hr0; rw [ite_eq_left rfl] at hs3; clear ih4; fsimp [wpN]
                  have hle13 : LkHeapLeOn (LkProtected H0 H1 T) H1 H3 :=
                    LkHeapLeOn.trans hle12 (LkHeapLeOn.anti (fun p hp => hSubC2 p
                      (hSub1c p hp)) hle23)
                  exact jnz_p rfl (hFinishQ 0#64 H3 m5 hle13 (by simp [hs3]) (sep_uh3 hm5)
                    (fun h => absurd rfl h))
                · rw [ite_eq_right hr0] at hs3; fsimp [wpN]
                  exact jnz_np hr0 (hJres (r, H3) m5 ⟨hle23, hs3, (fun h => by cases h),
                    (hres3 hr0).2.1 rfl rfl, sep_uh3 hm5⟩)
      · fsimp [wpN]
        refine jnz_p rfl <| wpCall hDec <|
          lkFm_dec_res_step hsc hresTriv hExtFr hm3 fun _ H2 m4 hs2 hleC2 hm4 =>
            hFinishQ 0#64 H2 m4 (LkHeapLeOn.trans hle1c (LkHeapLeOn.anti hSub1c hleC2))
              (by simp [hs2]) (sep_uh3 hm4) (fun h => absurd rfl h)
    · have hdropNil : ys.drop idx.toNat = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdropNil] at hfoldInv
      simp only [lkDedupMaxArgs, List.map_cons, List.map_nil, lkFoldOptN_singleton] at hfoldInv
      fsimp [wpN]; refine jnz_f (bv64_ult_f hidxLt) ?_
      refine wpCall hAddOff ⟨H0, Hc, R0, lkFmT T accOpt res, prevLvl.getLevelOffset, ext,
        bytes lvlsPtr (bytes64 ptrsS) ⋆ F, hsc, hExtFr, hprevReal, sep_h3 hm2,
        fun lastTerm H2 m3 hleC2 hs2 hltL hm3 => ?_⟩
      have hleC2T : LkHeapLeOn (LkProtected H0 Hc T) Hc H2 :=
        LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T hTle hp) hleC2
      have hle12 : LkHeapLeOn (LkProtected H0 H1 T) H1 H2 :=
        LkHeapLeOn.trans hle1c (LkHeapLeOn.anti hSub1c hleC2T)
      have hSubC2 : ∀ p, LkProtected H0 Hc T p → LkProtected H0 H2 T p := fun p hp =>
        hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
          (liveFootprint_reach hsc.2.2.1 fun q hq => hsc.2.2.2.1 q
            (Nat.lt_of_lt_of_le hq (hTle q)))
          (LkHeapLeOn.anti (fun _ h => Or.inr h) hleC2T)
          (fun _ hr => TwoZoneReach.root hr) p hR)
      by_cases hlt0 : lastTerm = 0#64
      · subst hlt0; rw [ite_eq_left rfl] at hs2; fsimp [wpN]
        refine jnz_p rfl <| wpCall hDec <|
          lkFm_dec_res_step hs2 hresTriv hExtFr hm3 fun _ H3 m4 hs3 hle23 hm4 =>
            hFinishQ 0#64 H3 m4
              (LkHeapLeOn.trans hle12 (LkHeapLeOn.anti (fun p hp => hSubC2 p (hSub1c p hp)) hle23))
              (by simp [hs3]) (sep_uh3 hm4) (fun h => absurd rfl h)
      · rw [ite_eq_right hlt0] at hs2
        have hltReal := hltL hlt0
        dsimp only [Arg.val] at hltReal; rw [htotK, lkLevel_addOffset_base_sum_n] at hltReal
        fsimp [wpN]; refine jnz_np hlt0 ?_
        cases accOpt with
        | none =>
          subst hresInv
          exact jnz_p rfl (hFinishQ lastTerm H2 m3 hle12 (by rw [ite_eq_right hlt0]; exact hs2)
            (sep_uh3 hm3) (fun _ => by simpa [lkOptMaxN, ← hfoldInv] using hltReal))
        | some a =>
          rcases hresInv with ⟨haNz, haReal⟩
          have haReal2 : LiveLevelIn H2 res a :=
            liveLevelIn_mono_protected hsc hleC2 (lkProtected_of_T (rcAdd1_self_pos T res)) haReal
          have hresNe1 : res ≠ 1#64 :=
            fun h => haNz ((liveLevelIn_zero_iff_n hs2.2.1 haReal2).1.mp h)
          refine jnz_np hresNe1 <| wpCall hMkMax <| lkTempState_mk_bin_step (tag := 2)
            (seed := 2251#64) (Or.inl rfl) hs2 haReal2 hltReal hExtFr hm3
            fun r H3 m4 hle23 hs3 hres3 hm4 =>
              hFinishQ r H3 m4
                (LkHeapLeOn.trans hle12 (LkHeapLeOn.anti (fun p hp => hSubC2 p
                  (hSub1c p hp)) hle23))
                hs3 (sep_uh3 hm4) (fun hr0 => by
                  simpa [lkOptMaxN, ← hfoldInv] using (hres3 hr0).2.1 rfl rfl)

private theorem lk_level_finish_max_post_sort_tz_wp {Γ : Env}
    {rt pool lvlsPtr n extraK : BitVec 64} {H0 H1 : LkHeapMap} {R0 T : BitVec 64 → Nat}
    {ext : AllocMap} {lvls ys : List LkLevel} {ptrsS : List (BitVec 64)}
    {F : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAddOff : Γ.Has "lk_level_add_offset" lkLevelAddOffsetTwoZoneSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetLiveSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hMkMax : Γ.Has "lk_level_mk_max_raw" lkLevelMkMaxRawExtSpec)
    (hs1 : LkTempState H0 R0 H1 T) (hExtFr : LkExtFramed ext (bytes lvlsPtr (bytes64 ptrsS) ⋆ F))
    (hllen0 : lvls.length = n.toNat) (hysEq : ys = lkSortLevelsLex lvls)
    (hysLen : ys.length = n.toNat) (hptrsSLen : ptrsS.length = n.toNat)
    (hfitS : 8 * ptrsS.length < 2 ^ 64) (hexK : extraK.toNat < 2 ^ 60) (hysSorted : LkSortedN ys)
    (hysRealAt : ∀ k (hk : k < n.toNat),
      LiveLevelIn H1 (ptrsS[k]'(by omega)) (ys[k]'(by omega)) ∧
      LkProtected H0 H1 T (ptrsS[k]'(by omega)))
    (hm1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆ F) m1)
    (hFinishQ : ∀ r H' m', LkHeapLeOn (LkProtected H0 H1 T) H1 H' →
      LkTempState H0 R0 H' (if r = 0#64 then T else rcAdd1 T r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆ F) m' →
      (r ≠ 0#64 → LiveLevelIn H' r (lkFinishMaxLex lvls extraK.toNat)) →
      Q (r, ()) m') :
    wp Γ Q X (fmPostSortExprN rt pool lvlsPtr n extraK) m1 := by
  dsimp only [fmPostSortExprN, fmKGrpB0N, fmKLetN, fmKJnzEN, lk_level_finish_max_body,
    Blocks.get, ↓reduceDIte]
  have hLH1 := lkTwoZoneExt_to_liveHeapInv (sep_h3 hm1) (lkTempState_objWf_csSz hs1)
  have hal1 := lkTwoZoneExt_align16 (sep_h3 hm1)
  refine wp_while_record_pure (ts := [i64]) (α := BitVec 64)
    (fun fn => (fn, ())) (fun fn => n.toNat - fn.toNat)
    (fun fn => fn.toNat ≤ n.toNat ∧
      ∀ k, k < fn.toNat → ∀ (hk : k < ys.length), (ys[k]'hk).getLevelOffset = .zero)
    (fun _ hL => hL 0#64 ⟨Nat.zero_le _, fun _ hk _ => by simp at hk⟩)
    fun _ fn ⟨hfnLe, hzeros⟩ ihFn => ?_
  dsimp only [Blocks.get]
  refine wp_join_state0 (α := Unit)
    (fun _ m' => m1 = m' ∧
      ∀ (h : fn.toNat < n.toNat), (ys[fn.toNat]'(by omega)).getLevelOffset ≠ .zero) ?_ ?_
  · rintro _ _ _ ⟨rfl, hfirstNon⟩
    refine wp_join_state1 (t := i32) (α := Bool) (fun b => if b then 1#32 else 0#32)
      (fun sub m' => m1 = m' ∧
        sub = if hpos : 0 < fn.toNat then
          (ys.drop fn.toNat).any
            (fun y => decide (y.getOffset ≥ (ys[fn.toNat - 1]'(by omega)).getOffset))
        else false) ?_ ?_
    · rintro _ sub _ ⟨rfl, hsubEq⟩
      dsimp only [Blocks.get]
      let startNat := if sub then fn.toNat else if 0 < fn.toNat then fn.toNat - 1 else 0
      refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
        (fun st m' => m1 = m' ∧ st.toNat = startNat) ?_ ?_
      · rintro _ start _ ⟨rfl, hstartEq⟩
        have hdropSpec := lkDropSubsumed_eq_dedup_drop_n hysSorted (by omega)
          (fun k hk => hzeros k hk (by omega)) (fun h => hfirstNon (by omega)) hsubEq
        have hdropEq : lkDropSubsumedExplicit (lkDedupMaxArgs ys) =
            lkDedupMaxArgs (ys.drop start.toNat) := by rw [hstartEq]; exact hdropSpec.1
        have hdropNz : start.toNat + 1 < ys.length →
            ∀ k, start.toNat ≤ k → ∀ (hk : k < ys.length), ys[k] ≠ .zero := by
          rw [hstartEq]; exact hdropSpec.2
        have hgeZero : n.toNat ≤ start.toNat → n.toNat = 0 := fun hstGe => by
          by_cases hfn0 : fn.toNat = 0
          · have hsubF : sub = false := by simpa [hfn0] using hsubEq
            dsimp [startNat] at hstartEq; simp [hfn0, hsubF] at hstartEq; omega
          · have hpos : 0 < fn.toNat := Nat.pos_of_ne_zero hfn0
            cases hsb : sub
            · dsimp [startNat] at hstartEq; simp [hsb, hpos] at hstartEq; omega
            · have hany : (ys.drop fn.toNat).any
                  (fun y => decide (y.getOffset ≥ (ys[fn.toNat - 1]'(by omega)).getOffset)) =
                  true := by simpa [hpos, hsb] using hsubEq.symm
              have hne : ys.drop fn.toNat ≠ [] := fun h => by simp [h] at hany
              have hlt : fn.toNat < ys.length :=
                if h : fn.toNat < ys.length then h
                else absurd (List.drop_eq_nil_of_le (by omega)) hne
              dsimp [startNat] at hstartEq; simp [hsb] at hstartEq; omega
        exact lk_level_finish_max_dedup_tz_wp (pool := pool) hDec hAddOff hEq hGLOff hGOff hMkMax
          hs1 hExtFr hllen0 hysEq hysLen hptrsSLen hfitS hexK hysRealAt hdropEq hdropNz hgeZero
          hm1 hFinishQ
      · intro Jstart hJstart
        cases sub with
        | true => fsimp [wpN]; exact jnz_ne_t (by decide) (hJstart fn m1 ⟨rfl, by simp [startNat]⟩)
        | false =>
          fsimp [wpN]; refine jnz_ne_f rfl ?_
          refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
            (fun st m' => m1 = m' ∧ st.toNat = startNat)
            (fun _ st m' h => hJstart st m' h) fun Jst2 hJst2 => ?_
          by_cases hfnPos : 0 < fn.toNat
          · have hfnm1 := bv64_sub1_n hfnPos
            fsimp [wpN]; refine jnz_t (bv64_ult_t (by change 0 < fn.toNat; omega)) ?_
            exact hJst2 (fn - 1#64) m1 ⟨rfl, by simp [startNat, hfnPos, hfnm1]⟩
          · fsimp [wpN]; refine jnz_f (bv64_ult_f (by change ¬ 0 < fn.toNat; omega)) ?_
            exact hJst2 0#64 m1 ⟨rfl, by simp [startNat, hfnPos]⟩
    · intro Jsub hJsub
      by_cases hfnPos : 0 < fn.toNat
      · have hfnm1 := bv64_sub1_n hfnPos
        have hfn1Off : (ys[fn.toNat - 1]'(by omega)).getOffset < 2 ^ 60 :=
          liveLevelIn_getOffset_lt_2_60 hal1 (hysRealAt (fn.toNat - 1) (by omega)).1
        let maxExp := (ys[fn.toNat - 1]'(by omega)).getOffset
        fsimp [wpN]; refine jnz_t (bv64_ult_t (by change 0 < fn.toNat; omega)) ?_
        refine load_word_step_n (idx := fn - 1#64) (by omega) hfitS (by fperm hm1) ?_
        refine wpCall hGOff <| lkTwoZoneExt_level_get_offset (sep_h3 hm1)
          (by simpa [hfnm1] using (hysRealAt (fn.toNat - 1) (by omega)).1) ?_
        refine wp_while_record_pure (ts := [i32, i64]) (α := Bool × BitVec 64)
          (fun st => (if st.1 then 1#32 else 0#32, st.2, ())) (fun st => n.toNat - st.2.toNat)
          (fun st => fn.toNat ≤ st.2.toNat ∧ st.2.toNat ≤ n.toNat ∧
            (st.1 || (ys.drop st.2.toNat).any (fun y => decide (y.getOffset ≥ maxExp))) =
              (ys.drop fn.toNat).any (fun y => decide (y.getOffset ≥ maxExp)))
          (fun _ hL3 => hL3 (false, fn) ⟨Nat.le_refl _, hfnLe, rfl⟩)
          fun _ ⟨sb, sIdx⟩ ⟨hsGe, hsLe, hsInv⟩ ihS => ?_
        dsimp only [Blocks.get]
        by_cases hsLt : sIdx.toNat < n.toNat
        · cases sb with
          | true =>
            clear ihS; fsimp [wpN]; refine jnz_t (bv64_ult_t hsLt) (jnz_np (by decide) ?_)
            exact hJsub true m1 ⟨rfl, by simp only [hfnPos, ↓reduceDIte]; simpa using hsInv⟩
          | false =>
            have hs1' := bv64_add1_n (a := sIdx) (by omega)
            have hsOff := liveLevelIn_getOffset_lt_2_60 hal1 (hysRealAt sIdx.toNat hsLt).1
            have hdropS : ys.drop sIdx.toNat =
                (ys[sIdx.toNat]'(by omega)) :: ys.drop (sIdx.toNat + 1) :=
              List.drop_eq_getElem_cons (by omega)
            fsimp [wpN]; refine jnz_t (bv64_ult_t hsLt) (jnz_p rfl ?_)
            refine wp_join_state1 (t := i32) (α := Bool) (fun b => if b then 1#32 else 0#32)
              (fun sb' m' => m1 = m' ∧
                (sb' || (ys.drop (sIdx.toNat + 1)).any (fun y => decide (y.getOffset ≥ maxExp))) =
                  (ys.drop fn.toNat).any (fun y => decide (y.getOffset ≥ maxExp)))
              (fun _ sb' _ ⟨rfl, hinv'⟩ => by
                fsimp [wpN]; dsimp only at hsGe hsLe
                exact ihS (sb', sIdx + 1#64) (by dsimp only; rw [hs1']; omega)
                  ⟨by dsimp only; rw [hs1']; omega, by dsimp only; rw [hs1']; omega,
                    by dsimp only; rw [hs1']; exact hinv'⟩)
              fun Jsn hJsn => ?_
            refine load_word_step_n (idx := sIdx) (by omega) hfitS (by fperm hm1) ?_
            refine wpCall hGOff <| lkTwoZoneExt_level_get_offset (sep_h3 hm1)
              (hysRealAt sIdx.toNat hsLt).1 ?_
            by_cases hge : maxExp ≤ (ys[sIdx.toNat]'(by omega)).getOffset
            · have hule : (BitVec.ofNat 64 maxExp).ule
                  (BitVec.ofNat 64 (ys[sIdx.toNat]'(by omega)).getOffset) = true :=
                bv64_ule_t_n (by
                  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hge)
              fsimp [wpN]; refine jnz_t hule ?_
              exact hJsn true m1 ⟨rfl, by
                rw [hdropS, List.any_cons] at hsInv; simpa [hge] using hsInv⟩
            · have hule : (BitVec.ofNat 64 maxExp).ule
                  (BitVec.ofNat 64 (ys[sIdx.toNat]'(by omega)).getOffset) = false :=
                bv64_ule_f (by
                  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hge)
              fsimp [wpN]; refine jnz_f hule ?_
              exact hJsn false m1 ⟨rfl, by
                rw [hdropS, List.any_cons] at hsInv; simpa [hge] using hsInv⟩
        · clear ihS
          have hdropNil : ys.drop sIdx.toNat = [] := List.drop_eq_nil_of_le (by omega)
          fsimp [wpN]; refine jnz_f (bv64_ult_f hsLt) ?_
          exact hJsub sb m1 ⟨rfl, by simp only [hfnPos, ↓reduceDIte]; simpa [hdropNil] using hsInv⟩
      · fsimp [wpN]; refine jnz_f (bv64_ult_f (by change ¬ 0 < fn.toNat; omega)) ?_
        exact hJsub false m1 ⟨rfl, by simp [hfnPos]⟩
  · intro Jaf hJaf
    by_cases hfnLt : fn.toNat < n.toNat
    · fsimp [wpN]; refine jnz_t (bv64_ult_t hfnLt) ?_
      refine load_word_step_n (idx := fn) (by omega) hfitS (by fperm hm1) ?_
      refine wpCall hGLOff ⟨rt, H1, ys[fn.toNat]'(by omega), hLH1, (hysRealAt fn.toNat hfnLt).1,
        fun bp hbp _ => ?_⟩
      by_cases hbp1 : bp = 1#64
      · have hzero := (liveLevelIn_zero_iff_n hs1.2.1 hbp).1.mp hbp1
        have hfn1 := bv64_add1_n (a := fn) (by omega)
        fsimp [wpN]; refine jnz_p hbp1 ?_
        exact ihFn (fn + 1#64) (by rw [hfn1]; omega) ⟨by rw [hfn1]; omega, fun k hk hk2 => by
          rw [hfn1] at hk; by_cases hklt : k < fn.toNat
          · exact hzeros k hklt hk2
          · have hkeq : k = fn.toNat := by omega
            subst hkeq; exact hzero⟩
      · have hnz : (ys[fn.toNat]'(by omega)).getLevelOffset ≠ .zero := fun h =>
          hbp1 ((liveLevelIn_zero_iff_n hs1.2.1 hbp).1.mpr h)
        clear ihFn; fsimp [wpN]; exact jnz_np hbp1 (hJaf () m1 ⟨rfl, fun _ => hnz⟩)
    · clear ihFn; fsimp [wpN]
      exact jnz_f (bv64_ult_f hfnLt) (hJaf () m1 ⟨rfl, fun h => absurd h hfnLt⟩)

theorem lk_level_finish_max_twoZone_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAddOff : Γ.Has "lk_level_add_offset" lkLevelAddOffsetTwoZoneSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetLiveSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hMkMax : Γ.Has "lk_level_mk_max_raw" lkLevelMkMaxRawExtSpec)
    (hNormLt : Γ.Has "lk_level_norm_lt" lkLevelNormLtSpec) :
    ∀ xs m Q X, lkLevelFinishMaxTwoZoneSpec xs m Q X →
      Func.wp Γ lk_level_finish_max.body xs m Q X := by
  dsimp [lk_level_finish_max]
  rintro ⟨rt, pool, lvlsPtr, n, extraK, ⟨⟩⟩ m0 Q X
    ⟨H0, H1, R0, T, ext, lvls, ptrs0, F, hs1, hExtFrReg, hplen0, hllen0, hfit0, hexK, hreal0,
      hm0, hQ0⟩
  unfold Func.wp lk_level_finish_max_body
  let origPairs := lvls.zip ptrs0
  have horigLen : origPairs.length = n.toNat := by simp [origPairs, hllen0, hplen0]
  have horigFst : origPairs.map Prod.fst = lvls := List.map_fst_zip (by omega)
  have horigSnd : origPairs.map Prod.snd = ptrs0 := List.map_snd_zip (by omega)
  have horigReal : ∀ e ∈ origPairs, LiveLevelIn H1 e.2 e.1 ∧ LkProtected H0 H1 T e.2 := by
    intro e he; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have hk' : k < n.toNat := by omega
    simpa [origPairs] using hreal0 k (by omega) (by omega)
  have hmpzB1 := lkTempState_mpzBound hs1
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (LkLevel × BitVec 64))
    (fun st => (st.1, ())) (fun st => n.toNat - st.1.toNat)
    (fun st => st.2.Perm origPairs ∧
      st.2.map Prod.fst = lkSortLevelsLex (lvls.take st.1.toNat) ++ lvls.drop st.1.toNat)
    (fun st => LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      bytes lvlsPtr (bytes64 (st.2.map Prod.snd)) ⋆ F) emp
    (fun _ hL => hL (1#64, origPairs) m0
      ⟨List.Perm.refl _, by rw [horigFst]; exact (lkLevel_take1_sort_n lvls).symm⟩
      (by rw [sep_emp, horigSnd]; exact hm0))
    fun _ ⟨i, cur⟩ m1 ⟨hperm1, hmap1⟩ hm1 ih1 => ?_
  rw [sep_emp] at hm1; dsimp only at hm1 hperm1 hmap1; dsimp only [Blocks.get] at ⊢
  have hcurLen : cur.length = n.toNat := hperm1.length_eq.trans horigLen
  have hcurReal : ∀ e ∈ cur, LiveLevelIn H1 e.2 e.1 ∧ LkProtected H0 H1 T e.2 :=
    fun e he => horigReal e (hperm1.subset he)
  have hfitCur : 8 * (cur.map Prod.snd).length < 2 ^ 64 := by rw [List.length_map, hcurLen]; omega
  by_cases hiLt : i.toNat < n.toNat
  · have hiCur : i.toNat < (cur.map Prod.snd).length := by rw [List.length_map]; omega
    fsimp [wpN]; refine jnz_t (bv64_ult_t hiLt) ?_
    refine load_word_step_n hiCur hfitCur (by fperm hm1) ?_
    rw [List.getElem_map]
    let keyPair := cur[i.toNat]'(by omega)
    let pref0 := cur.take i.toNat; let suff0 := cur.drop (i.toNat + 1)
    have hcurSplit : cur = pref0 ++ keyPair :: suff0 := by
      have h := (List.take_append_drop i.toNat cur).symm
      rwa [List.drop_eq_getElem_cons (by omega)] at h
    have hpref0Len : pref0.length = i.toNat := List.length_take_of_le (by omega)
    have hlenS : (lkSortLevelsLex (lvls.take i.toNat)).length = i.toNat := by
      rw [lkSortLevelsLex_length, List.length_take_of_le (by omega)]
    have hpref0Fst : pref0.map Prod.fst = lkSortLevelsLex (lvls.take i.toNat) := by
      have h1 := congrArg (List.take i.toNat) hmap1
      rw [← List.map_take, List.take_append_of_le_length (by omega)] at h1
      simpa [pref0, List.take_of_length_le (Nat.le_of_eq hlenS)] using h1
    have hkeyFst : keyPair.1 = lvls[i.toNat]'(by omega) := by
      have h1 : (cur.map Prod.fst)[i.toNat]'(by rw [List.length_map]; omega) =
          (lkSortLevelsLex (lvls.take i.toNat) ++ lvls.drop i.toNat)[i.toNat]'(by
            rw [← hmap1, List.length_map]; omega) := by simp only [hmap1]
      rw [List.getElem_map, List.getElem_append_right (by omega), List.getElem_drop] at h1
      simpa [keyPair, show i.toNat + (i.toNat - (lkSortLevelsLex (lvls.take i.toNat)).length) =
        i.toNat by omega] using h1
    have hsuff0Fst : suff0.map Prod.fst = lvls.drop (i.toNat + 1) := by
      have h1 := congrArg (List.drop (i.toNat + 1)) hmap1
      rw [← List.map_drop, List.drop_append,
        List.drop_eq_nil_of_le (as := lkSortLevelsLex (lvls.take i.toNat)) (by omega),
        List.nil_append, List.drop_drop] at h1
      simpa [suff0, show i.toNat + (i.toNat + 1 - (lkSortLevelsLex (lvls.take i.toNat)).length) =
        i.toNat + 1 by omega] using h1
    refine wp_join_state1 (t := i64)
      (α := BitVec 64 × List (LkLevel × BitVec 64) × List (LkLevel × BitVec 64) × BitVec 64)
      (fun st => st.1)
      (fun st m2 =>
        let (j, pL, pR, hole) := st
        pL.length = j.toNat ∧ pL ++ pR = pref0 ∧
        (∀ e ∈ pL, lkLevelNormLtLex keyPair.1 e.1 = false) ∧
        (∀ e ∈ pR, lkLevelNormLtLex keyPair.1 e.1 = true) ∧
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
          bytes lvlsPtr (bytes64 (pL.map Prod.snd ++ hole :: pR.map Prod.snd ++
            suff0.map Prod.snd)) ⋆
          F) m2) ?_ ?_
    · rintro _ ⟨j, pL, pR, hole⟩ m2 ⟨hpLLen, hLR, hAllLe, hAllGt, hm2⟩
      dsimp only [Blocks.get]
      let ws2 := pL.map Prod.snd ++ hole :: pR.map Prod.snd ++ suff0.map Prod.snd
      have hws2Len : ws2.length = n.toNat := by
        have hlen := congrArg List.length hLR; simp only [List.length_append, hpref0Len] at hlen
        have hcs := congrArg List.length hcurSplit
        simp only [List.length_append, List.length_cons, hpref0Len, hcurLen] at hcs
        simp only [ws2, List.length_append, List.length_cons, List.length_map]; omega
      have hjLt : j.toNat < ws2.length := by
        have hlen := congrArg List.length hLR; simp only [List.length_append, hpref0Len] at hlen
        omega
      have hws2Set : ws2.set j.toNat keyPair.2 = (pL ++ keyPair :: pR ++ suff0).map Prod.snd := by
        have h1 : ws2 = pL.map Prod.snd ++ hole :: (pR.map Prod.snd ++ suff0.map Prod.snd) := by
          simp only [ws2, List.append_assoc, List.cons_append]
        rw [h1, show j.toNat = (pL.map Prod.snd).length by rw [List.length_map, hpLLen],
          list_set_middle_n]
        simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
      fsimp [wpN]; refine store_word_step_n hjLt (by omega) (by fperm hm2) fun m3 hm3 => ?_
      rw [hws2Set] at hm3
      have hi1 := bv64_add1_n (a := i) (by omega)
      let cur' := pL ++ keyPair :: pR ++ suff0
      have hperm' : cur'.Perm origPairs := by
        have h1 := list_perm_split_insert_n pL pR suff0 keyPair
        rw [hLR, ← hcurSplit] at h1; exact h1.trans hperm1
      have hmap' : cur'.map Prod.fst =
          lkSortLevelsLex (lvls.take (i + 1#64).toNat) ++ lvls.drop (i + 1#64).toNat := by
        rw [hi1, lkSortLevelsLex_take_step_n (by omega), ← hpref0Fst, ← hLR, ← hkeyFst, ← hsuff0Fst]
        have hins := lkInsertSortedLex_eq_split_n keyPair.1 (pL.map Prod.fst) (pR.map Prod.fst)
          (fun y hy => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy; exact hAllLe e he)
          (fun y hy => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy; exact hAllGt e he)
        simp only [cur', List.map_append, List.map_cons, List.append_assoc, List.cons_append]
        rw [hins]; simp only [List.append_assoc, List.cons_append]
      exact ih1 (i + 1#64, cur') m3 (by dsimp only; rw [hi1]; omega)
        ⟨hperm', hmap'⟩ (by rw [sep_emp]; fperm hm3)
    · intro Jpost hJpost
      refine wp_while_record (ts := [i64])
        (α := BitVec 64 × List (LkLevel × BitVec 64) × List (LkLevel × BitVec 64) × BitVec 64)
        (fun st => (st.1, ())) (fun st => st.1.toNat)
        (fun st => st.2.1.length = st.1.toNat ∧ st.2.1 ++ st.2.2.1 = pref0 ∧
          ∀ e ∈ st.2.2.1, lkLevelNormLtLex keyPair.1 e.1 = true)
        (fun st => LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
          bytes lvlsPtr (bytes64 (st.2.1.map Prod.snd ++ st.2.2.2 :: st.2.2.1.map Prod.snd ++
            suff0.map Prod.snd)) ⋆ F) emp
        (fun _ hL2 => hL2 (i, pref0, [], keyPair.2) m1
          ⟨hpref0Len, List.append_nil _, fun _ h => by simp at h⟩
          (by rw [sep_emp]; simpa [hcurSplit, List.map_append, List.map_cons,
                List.append_assoc] using hm1))
        fun _ ⟨j, pL, pR, hole⟩ m2 ⟨hpLLen, hLR, hAllGt⟩ hm2 ih2 => ?_
      rw [sep_emp] at hm2; dsimp only at hm2 hpLLen hLR hAllGt; dsimp only [Blocks.get] at ⊢
      let ws2 := pL.map Prod.snd ++ hole :: pR.map Prod.snd ++ suff0.map Prod.snd
      have hws2Len : ws2.length = n.toNat := by
        have hlen := congrArg List.length hLR; simp only [List.length_append, hpref0Len] at hlen
        have hcs := congrArg List.length hcurSplit
        simp only [List.length_append, List.length_cons, hpref0Len, hcurLen] at hcs
        simp only [ws2, List.length_append, List.length_cons, List.length_map]; omega
      have hjLe : j.toNat ≤ i.toNat := by
        have hlen := congrArg List.length hLR; simp only [List.length_append, hpref0Len] at hlen
        omega
      by_cases hj0 : j.toNat = 0
      · have hpLNil : pL = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hpLNil; clear ih2; fsimp [wpN]
        refine jnz_f (bv64_ult_f (by change ¬ 0 < j.toNat; omega)) ?_
        exact hJpost (j, [], pR, hole) m2 ⟨hpLLen, hLR, fun _ h => by simp at h, hAllGt, hm2⟩
      · have hjPos : 0 < j.toNat := Nat.pos_of_ne_zero hj0
        have hjm1 := bv64_sub1_n hjPos
        obtain ⟨pInit, prevPair, hpLEq⟩ :=
          list_exists_snoc (xs := pL) (fun h => by simp [h] at hpLLen; omega)
        have hpInitLen : pInit.length = j.toNat - 1 := by
          rw [hpLEq, List.length_append, List.length_singleton] at hpLLen; omega
        have hprevMem : prevPair ∈ cur := by
          rw [hcurSplit]; apply List.mem_append_left; rw [← hLR, hpLEq]; simp
        have hkeyMem : keyPair ∈ cur := by rw [hcurSplit]; simp
        have hws2Prev : ws2[(j - 1#64).toNat]'(by omega) = prevPair.2 := by
          have h1 : ws2 = pInit.map Prod.snd ++
              prevPair.2 :: (hole :: pR.map Prod.snd ++ suff0.map Prod.snd) := by
            simp only [ws2, hpLEq, List.map_append, List.map_singleton, List.append_assoc,
              List.cons_append, List.nil_append]
          have hidx : (j - 1#64).toNat = (pInit.map Prod.snd).length := by
            rw [hjm1, List.length_map, hpInitLen]
          simp only [h1, hidx, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
        fsimp [wpN]; refine jnz_t (bv64_ult_t (by change 0 < j.toNat; omega)) ?_
        have hm2w : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ bytes lvlsPtr (bytes64 ws2) ⋆
          F) m2 := hm2
        refine load_word_step_n (ws := ws2) (idx :=
          j - 1#64) (by omega) (by omega) (by fperm hm2w) ?_
        rw [hws2Prev]
        refine wpCall hNormLt <| lkTwoZoneExt_level_norm_lt hmpzB1 (sep_h3 hm2w)
          (hcurReal keyPair hkeyMem).1 (hcurReal prevPair hprevMem).1 fun lt m3 hm3 hlt => ?_
        have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ bytes lvlsPtr (bytes64 ws2) ⋆
          F) m3 :=
          sep_uh3 hm3
        rcases hlt with rfl | rfl
        · cases hcmp : lkLevelNormLtLex keyPair.1 prevPair.1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]; clear ih2; fsimp [wpN]
            refine jnz_np (by decide) (jnz_p rfl ?_)
            have hprefSorted : LkSortedN (pL.map Prod.fst) := by
              have hs : LkSortedN (pref0.map Prod.fst) := by
                rw [hpref0Fst]; exact lkSortLevelsLex_sorted_n _
              rw [← hLR, List.map_append, LkSortedN, List.pairwise_append] at hs; exact hs.1
            have hAllLe : ∀ e ∈ pL, lkLevelNormLtLex keyPair.1 e.1 = false := by
              have h1 := lkSortedN_le_of_last (pref := pInit.map Prod.fst) (last := prevPair.1)
                (by simpa [hpLEq, List.map_append] using hprefSorted) hcmp
              intro e he
              exact h1 e.1 (by
                simpa [hpLEq, List.map_append] using List.mem_map_of_mem (f := Prod.fst) he)
            exact hJpost (j, pL, pR, hole) m3 ⟨hpLLen, hLR, hAllLe, hAllGt, hm3'⟩
          | true =>
            simp only [↓reduceIte]; fsimp [wpN]
            refine jnz_np (by decide) (jnz_np (by decide) ?_)
            refine load_word_step_n (ws := ws2) (idx := j - 1#64) (by omega) (by omega)
              (by fperm hm3') ?_
            rw [hws2Prev]
            refine store_word_step_n (ws := ws2) (idx := j) (by omega) (by omega) (by fperm hm3')
              fun m4 hm4 => ?_
            have hws2Shift : ws2.set j.toNat prevPair.2 =
                pInit.map Prod.snd ++ prevPair.2 :: (prevPair :: pR).map Prod.snd ++
                  suff0.map Prod.snd := by
              have h1 : ws2 = pL.map Prod.snd ++ hole :: (pR.map Prod.snd ++
                suff0.map Prod.snd) := by
                simp only [ws2, List.append_assoc, List.cons_append]
              rw [h1, show j.toNat = (pL.map Prod.snd).length by rw [List.length_map, hpLLen],
                list_set_middle_n, hpLEq]
              simp only [List.map_append, List.map_cons, List.map_nil,
                List.append_assoc, List.cons_append, List.nil_append]
            rw [hws2Shift] at hm4
            exact ih2 (j - 1#64, pInit, prevPair :: pR, prevPair.2) m4
              (by dsimp only; rw [hjm1]; omega)
              ⟨by rw [hjm1]; exact hpInitLen,
                by rw [← hLR, hpLEq]; simp only [List.append_assoc, List.cons_append,
                  List.nil_append],
                fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hcmp) (hAllGt e)⟩
              (by rw [sep_emp]; fperm hm4)
        · clear ih2 ih1; fsimp [wpN]
          refine jnz_p rfl <| store_word_step_n (ws := ws2) (idx := j) (by omega) (by omega)
            (by fperm hm3') fun m4 hm4 => ?_
          let curOom := pL ++ keyPair :: pR ++ suff0
          have hws2Oom : ws2.set j.toNat keyPair.2 = curOom.map Prod.snd := by
            have h1 : ws2 = pL.map Prod.snd ++ hole :: (pR.map Prod.snd ++ suff0.map Prod.snd) := by
              simp only [ws2, List.append_assoc, List.cons_append]
            rw [h1, show j.toNat = (pL.map Prod.snd).length by rw [List.length_map, hpLLen],
              list_set_middle_n]
            simp only [curOom, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
          rw [hws2Oom] at hm4
          have hpermOom : curOom.Perm origPairs := by
            have h1 := list_perm_split_insert_n pL pR suff0 keyPair
            rw [hLR, ← hcurSplit] at h1; exact h1.trans hperm1
          exact hQ0 0#64 H1 (curOom.map Prod.snd) m4 (LkHeapLeOn.refl _ H1) (by simp [hs1])
            (by rw [List.length_map, hpermOom.length_eq, horigLen, hplen0])
            (by rw [← horigSnd]; exact hpermOom.map Prod.snd)
            (by fperm hm4) (fun h => absurd rfl h)
  · clear ih1
    have hysEq : cur.map Prod.fst = lkSortLevelsLex lvls := by
      have hge : lvls.length ≤ i.toNat := by omega
      rw [hmap1, List.take_of_length_le hge, List.drop_of_length_le hge, List.append_nil]
    let ys := lkSortLevelsLex lvls; let ptrsS := cur.map Prod.snd
    have hysLen : ys.length = n.toNat := by dsimp only [ys]; rw [← hysEq, List.length_map, hcurLen]
    have hptrsSLen : ptrsS.length = n.toNat := by rw [List.length_map, hcurLen]
    have hptrsSPerm : ptrsS.Perm ptrs0 := by rw [← horigSnd]; exact hperm1.map Prod.snd
    have hysRealAt : ∀ k (hk : k < n.toNat),
        LiveLevelIn H1 (ptrsS[k]'(by omega)) (ys[k]'(by omega)) ∧
        LkProtected H0 H1 T (ptrsS[k]'(by omega)) := fun k hk => by
      have h1 := hcurReal (cur[k]'(by omega)) (List.getElem_mem (by omega))
      have h2 : ys[k]'(by omega) = (cur[k]'(by omega)).1 := by
        simp only [ys, ← hysEq, List.getElem_map]
      rw [h2]; simpa [ptrsS, List.getElem_map] using h1
    have hExtFrS : LkExtFramed ext (bytes lvlsPtr (bytes64 ptrsS) ⋆ F) :=
      lkExtFramed_of_region_bytes (by omega) hExtFrReg
    fsimp [wpN]; refine jnz_f (bv64_ult_f hiLt) ?_
    exact lk_level_finish_max_post_sort_tz_wp (pool := pool) hDec hAddOff hEq hGLOff hGOff hMkMax
      hs1 hExtFrS hllen0 rfl hysLen hptrsSLen hfitCur hexK (lkSortLevelsLex_sorted_n lvls)
      hysRealAt hm1 fun r H' m' hle' hs' hm' hrL =>
        hQ0 r H' ptrsS m' hle' hs' (by omega) hptrsSPerm hm' hrL

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkTwoZoneExt_realloc_any
#assert_std3 lkTwoZoneExt_grow_realloc_wp
#assert_std3 lkTwoZoneExt_growU64Plus2_wp
#assert_std3 lkTwoZoneExt_growFramesPlus2_wp
#assert_std3 lkTwoZoneExt_growFramesEq_wp
#assert_std3 lkLevelMkBinExtSpec
#assert_std3 lkLevelMkMaxRawExtSpec
#assert_std3 lkLevelMkIMaxRawExtSpec
#assert_std3 lk_level_mk_max_raw_ext_wp
#assert_std3 lk_level_mk_imax_raw_ext_wp
#assert_std3 lkTempState_mk_succ_step
#assert_std3 lkTempState_mk_bin_step
#assert_std3 lkLevelAddOffsetTwoZoneSpec
#assert_std3 lk_level_add_offset_twoZone_wp
#assert_std3 lkLevelMkIMaxAuxTwoZoneSpec
#assert_std3 lk_level_mk_imax_aux_twoZone_wp
#assert_std3 lkLevelFinishMaxTwoZoneSpec
#assert_std3 lk_level_finish_max_twoZone_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase
