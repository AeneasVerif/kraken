/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.LeanLCNF.Runtime.Ref.BigNumMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Reachable-MPZ Part 3c (`SingleFile/UnivMpzBoundLePart3c`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) 100%-unconditional discharge
of ALL remaining `22/22` Nat / Binop / String / Predicate fields of Part 3/4 (`TcMsExprOps`) over
`SfTcMemSafeInvAtMemReach cfg Ψ` inside closed zero-mock `sfMpzBoundLeCompiledEnv Ψ`, including
100%-unconditional `natSucc_ok`, `reduceNatBinop_strict_ok`, AND `#153/153`
`reduceNatBinop_checked_ok` (ZERO boundary hypotheses)!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3c

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.LeanLCNF.Runtime.Ref (limbLenNat)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters (lkLitHashAt)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open LeanQbe.T.Examples.LeanKernel.Env.Spec hiding lkWhnfCtxMem
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState (liveCtor_objTag)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
    liveExprIn_ne_zero liveExprIn_liveObjAtH liveFootprint_reach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  hiding LkHeapMpzWf liveExprIn_lkObjTagSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerTop
  (lkNatBinOpValid lkReduceNatBinopInvalidOpSpec sfTcMemSafeCompiledEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Architecture-Free Guard -/

meta section
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLePart3c leaked arch imports: {arch.toList}"
end

local macro "mem_extra_idx" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 1. Nat, MPZ, Lit-Ctor, & Strict-Subheap Private Helpers -/

private theorem limbLenNat_le_one_3c {n : Nat} (hlt : n < 2 ^ 64) : limbLenNat n ≤ 1 := by
  unfold limbLenNat
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [ite_eq_right hn0]
    have hlog : n.log2 < 64 := (Nat.log2_lt hn0).mpr hlt
    omega

private theorem nat_lt_pow64_limbLenNat_3c (n : Nat) : n < 2 ^ (64 * limbLenNat n) := by
  unfold limbLenNat
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [ite_eq_right hn0]
    have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have h2 : n.log2 + 1 ≤ 64 * (n.log2 / 64 + 1) := by omega
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

private theorem limbsVal_lt_pow64_3c : ∀ (ls : List (BitVec 64)),
    limbsVal ls < 2 ^ (64 * ls.length)
  | [] => by simp [limbsVal]
  | w :: ws => by
    simp only [limbsVal, List.length_cons]
    have hw := w.isLt
    have ih := limbsVal_lt_pow64_3c ws
    have hpow : 2 ^ (64 * (ws.length + 1)) = 2 ^ 64 * 2 ^ (64 * ws.length) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]
    have h1 : w.toNat + 2 ^ 64 * limbsVal ws < 2 ^ 64 + 2 ^ 64 * limbsVal ws := by omega
    have h2 : 2 ^ 64 + 2 ^ 64 * limbsVal ws = 2 ^ 64 * (limbsVal ws + 1) := by omega
    have h3 : 2 ^ 64 * (limbsVal ws + 1) ≤ 2 ^ 64 * 2 ^ (64 * ws.length) :=
      Nat.mul_le_mul_left _ ih
    omega

private theorem limbLenNat_le_of_lt_pow64_3c {n k : Nat} (hlt : n < 2 ^ (64 * k)) :
    limbLenNat n ≤ k := by
  unfold limbLenNat
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [ite_eq_right hn0]
    have hlog : n.log2 < 64 * k := (Nat.log2_lt hn0).mpr hlt
    omega

private theorem limbLenNat_mono_3c {a b : Nat} (hle : a ≤ b) : limbLenNat a ≤ limbLenNat b :=
  limbLenNat_le_of_lt_pow64_3c (Nat.lt_of_le_of_lt hle (nat_lt_pow64_limbLenNat_3c b))

private theorem nat_lt_pow_8_sizeInBytes_3c {n : Nat} (hle : limbLenNat n ≤ lkMaxMpzLimbs) :
    n < 2 ^ (8 * (lkNatSizeInBytes n).toNat) := by
  unfold lkNatSizeInBytes
  by_cases hsm : n ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm]
    have h1 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [h1]; unfold lkMaxSmallNat at hsm; omega
  · rw [ite_eq_right hsm]
    have hmod : (BitVec.ofNat 64 (limbLenNat n * 8)).toNat = limbLenNat n * 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hle; omega)]
    rw [hmod]
    have h8 : 8 * (limbLenNat n * 8) = 64 * limbLenNat n := by omega
    rw [h8]; exact nat_lt_pow64_limbLenNat_3c n

private theorem lk_nat_size_in_bytes_ext_mem :
    ⟨"lk_nat_size_in_bytes", [i64], [i64]⟩ ∈ lkTcFullRecMod.externs :=
  lkTcFullRec_ext_mem_by_any _ (by decide)

private theorem lk_tc_check_nat_size_ext_mem :
    ⟨"lk_tc_check_nat_size", [i64, i64], [i32]⟩ ∈ lkTcFullRecMod.externs :=
  lkTcFullRec_ext_mem_by_any _ (by decide)

private theorem lk_dec_ext_mem :
    ⟨"lk_dec", [i64, i64], [i32]⟩ ∈ lkTcFullRecMod.externs :=
  lkTcFullRec_ext_mem_by_any _ (by decide)

private theorem lkBox_isTaggedScalar_3c (n : BitVec 64) : isTaggedScalar (lkBox n) = true := by
  unfold isTaggedScalar lkBox; simp only [bne_iff_ne, ne_eq]
  intro h; have h0 := congrArg (fun x => x.getLsbD 0) h; simp at h0

private theorem lkUnbox_lkBox_3c {n : Nat} (hle : n ≤ lkMaxSmallNat) :
    (lkUnbox (lkBox (BitVec.ofNat 64 n))).toNat = n := by
  have hMod : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
  rw [lkBox_unbox_small _ (by rw [hMod]; exact hle), hMod]

private theorem msReach_to_mpzWf_delta {cfg rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) :
    UnivTcDefEqDeltaWpBase.LkHeapMpzWf H := fun p o a s d ls c hp hpay => by
  have hlt := msReach_to_mpzBound hm p o a s d ls c hp hpay
  unfold lkMaxMpzLimbs at hlt; omega

private theorem heapReach_trans_eq_3c {H : LkHeapMap} {S : BitVec 64 → Prop} {a b : BitVec 64}
    (ha : HeapReach H S a) (hb : HeapReach H (fun p => p = a) b) : HeapReach H S b := by
  induction hb with
  | root hr => subst hr; exact ha
  | step _ hedge ih => exact TwoZoneReach.step ih hedge

private theorem ms_liveName_isStr1_ro {rt : BitVec 64} {H : LkHeapMap} {nm len w0 : BitVec 64}
    {n : LkName} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hn : LiveNameIn H nm n) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32, Q (r, ()) m) :
    lkCps lkNameIsStr1Spec (nm, len, w0, ()) Q m :=
  lkAlg_liveName_isStr1 hinv hn hlen fun r _ => hQ r

private theorem ms_liveStr_eqU64Le_ro {rt : BitVec 64} {H : LkHeapMap} {s len w0 w1 : BitVec 64}
    {bs : List UInt8} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hs : LiveStrIn H s bs) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32, Q (r, ()) m) :
    lkCps lkStrEqU64LeSpec (s, len, w0, w1, ()) Q m :=
  lkAlg_liveStr_eqU64Le hinv hs hlen fun r _ => hQ r

private theorem liveExprIn_of_strictSub_3c {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    {p : BitVec 64} {e : LkExpr} (hSub : LkHeapStrictSub H H_real roots)
    (hr : HeapReach H_real roots p) (he : LiveExprIn H_real p e) : LiveExprIn H p e :=
  liveExprIn_mono_on (fun q o hrq hq => ⟨o, hSub.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩)
    (heapClosed_reach H_real roots) hr he

private theorem liveNatIn_of_strictSub_3c {H H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    {p : BitVec 64} {n : Nat} (hSub : LkHeapStrictSub H H_real roots)
    (hr : HeapReach H_real roots p) (hn : LiveNatIn H_real p n) : LiveNatIn H p n :=
  liveNatIn_mono_on (fun q o hrq hq => ⟨o, hSub.2.2.2 q o hrq hq, rfl, rfl, rfl, rfl⟩) hr hn

private theorem lkUtf8CodePoints_lt_pow64 : ∀ (bs : List UInt8) (cp : Nat),
    cp ∈ lkUtf8CodePoints bs → cp < 2 ^ 64 := by
  intro bs
  suffices ∀ (len : Nat) (bs : List UInt8), bs.length = len →
      ∀ cp ∈ lkUtf8CodePoints bs, cp < 2 ^ 64 from this bs.length bs rfl
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro bs hlen cp hcp
    cases bs with
    | nil => simp [lkUtf8CodePoints] at hcp
    | cons b0 rest =>
      have hb0 : b0.toNat < 256 := b0.toNat_lt
      unfold lkUtf8CodePoints at hcp
      split at hcp
      · rcases List.mem_cons.mp hcp with rfl | htl
        · omega
        · exact ih rest.length (by simp at hlen; omega) rest rfl cp htl
      · split at hcp
        · cases rest with
          | nil => simp at hcp; omega
          | cons b1 r1 =>
            dsimp only at hcp; split at hcp
            · rcases List.mem_cons.mp hcp with rfl | htl
              · have h1 : (b0 &&& 0x1F).toNat < 256 := (b0 &&& 0x1F).toNat_lt
                have h2 : (b1 &&& 0x3F).toNat < 256 := (b1 &&& 0x3F).toNat_lt
                have h3 : (((b0 &&& 0x1F).toNat) <<< 6) ||| (b1 &&& 0x3F).toNat < 2 ^ 16 := by
                  have ha : ((b0 &&& 0x1F).toNat) <<< 6 < 2 ^ 16 := by
                    rw [Nat.shiftLeft_eq]; omega
                  exact Nat.or_lt_two_pow ha (by omega)
                omega
              · exact ih r1.length (by simp at hlen; omega) r1 rfl cp htl
            · rcases List.mem_cons.mp hcp with rfl | htl
              · omega
              · exact ih (b1 :: r1).length (by simp at hlen ⊢; omega) (b1 :: r1) rfl cp htl
        · split at hcp
          · cases rest with
            | nil =>
              rcases List.mem_cons.mp hcp with rfl | htl
              · omega
              · simp [lkUtf8CodePoints] at htl
            | cons b1 r1 =>
              cases r1 with
              | nil =>
                rcases List.mem_cons.mp hcp with rfl | htl
                · omega
                · exact ih [b1].length (by simp at hlen ⊢; omega) [b1] rfl cp htl
              | cons b2 r2 =>
                dsimp only at hcp; split at hcp
                · rcases List.mem_cons.mp hcp with rfl | htl
                  · have ha : ((b0 &&& 0x0F).toNat) <<< 12 < 2 ^ 24 := by
                      have := (b0 &&& 0x0F).toNat_lt; rw [Nat.shiftLeft_eq]; omega
                    have hb : ((b1 &&& 0x3F).toNat) <<< 6 < 2 ^ 24 := by
                      have := (b1 &&& 0x3F).toNat_lt; rw [Nat.shiftLeft_eq]; omega
                    have hc : (b2 &&& 0x3F).toNat < 2 ^ 24 := by
                      have := (b2 &&& 0x3F).toNat_lt; omega
                    have hor := Nat.or_lt_two_pow (Nat.or_lt_two_pow ha hb) hc
                    omega
                  · exact ih r2.length (by simp at hlen ⊢; omega) r2 rfl cp htl
                · rcases List.mem_cons.mp hcp with rfl | htl
                  · omega
                  · exact ih (b1 :: b2 :: r2).length (by simp at hlen ⊢; omega)
                      (b1 :: b2 :: r2) rfl cp htl
          · split at hcp
            · cases rest with
              | nil =>
                rcases List.mem_cons.mp hcp with rfl | htl
                · omega
                · simp [lkUtf8CodePoints] at htl
              | cons b1 r1 =>
                cases r1 with
                | nil =>
                  rcases List.mem_cons.mp hcp with rfl | htl
                  · omega
                  · exact ih [b1].length (by simp at hlen ⊢; omega) [b1] rfl cp htl
                | cons b2 r2 =>
                  cases r2 with
                  | nil =>
                    rcases List.mem_cons.mp hcp with rfl | htl
                    · omega
                    · exact ih [b1, b2].length (by simp at hlen ⊢; omega) [b1, b2] rfl cp htl
                  | cons b3 r3 =>
                    dsimp only at hcp; split at hcp
                    · rename_i hcond
                      rcases List.mem_cons.mp hcp with rfl | htl
                      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; omega
                      · exact ih r3.length (by simp at hlen ⊢; omega) r3 rfl cp htl
                    · rcases List.mem_cons.mp hcp with rfl | htl
                      · omega
                      · exact ih (b1 :: b2 :: b3 :: r3).length (by simp at hlen ⊢; omega)
                          (b1 :: b2 :: b3 :: r3) rfl cp htl
            · rcases List.mem_cons.mp hcp with rfl | htl
              · omega
              · exact ih rest.length (by simp at hlen; omega) rest rfl cp htl

private theorem lkStrLitToCtorPure_natsBound (bs : List UInt8) :
    LkExprNatsBound (lkStrLitToCtorPure bs) := by
  unfold lkStrLitToCtorPure
  have hConst0 : ∀ s1 s2, LkExprNatsBound (.const (lkStrName2 s1 s2) []) := fun _ _ =>
    ⟨trivial, fun _ h => nomatch h⟩
  have hChar : LkExprNatsBound (.const (lkStrName1 "Char") []) := ⟨trivial, fun _ h => nomatch h⟩
  have hNil : LkExprNatsBound (.app (.const (lkStrName2 "List" "nil") [.zero])
      (.const (lkStrName1 "Char") [])) :=
    ⟨⟨trivial, fun u hu => by simp at hu; subst hu; trivial⟩, hChar⟩
  have hCons : LkExprNatsBound (.app (.const (lkStrName2 "List" "cons") [.zero])
      (.const (lkStrName1 "Char") [])) :=
    ⟨⟨trivial, fun u hu => by simp at hu; subst hu; trivial⟩, hChar⟩
  have hOfNat : LkExprNatsBound (.const (lkStrName2 "Char" "ofNat") []) := hConst0 _ _
  have hFold : ∀ (cps : List Nat), (∀ cp ∈ cps, cp < 2 ^ 64) →
      LkExprNatsBound (cps.foldr
        (fun cp acc => .app (.app (.app (.const (lkStrName2 "List" "cons") [.zero])
            (.const (lkStrName1 "Char") []))
          (.app (.const (lkStrName2 "Char" "ofNat") []) (.lit (.natVal cp)))) acc)
        (.app (.const (lkStrName2 "List" "nil") [.zero]) (.const (lkStrName1 "Char") []))) := by
    intro cps; induction cps with
    | nil => intro _; exact hNil
    | cons cp rest ih =>
      intro hall
      have hcp : limbLenNat cp < lkMaxMpzLimbs := by
        have h1 := limbLenNat_le_one_3c (hall cp List.mem_cons_self)
        unfold lkMaxMpzLimbs; omega
      exact ⟨⟨hCons, ⟨hOfNat, hcp⟩⟩, ih fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩
  exact ⟨hConst0 _ _, hFold (lkUtf8CodePoints bs) (lkUtf8CodePoints_lt_pow64 bs)⟩

private theorem lkEnvLiveMemCov_of_strictSub_3c {H0 H_real : LkHeapMap}
    {R_env R_tot : BitVec 64 → Nat} {envP : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (hSub : LkHeapStrictSub H0 H_real (rcSupp R_tot))
    (hRsub : ∀ p, rcSupp R_env p → rcSupp R_tot p)
    (hEnv : lkEnvLiveMemCov H_real R_env envP lkenv m) :
    lkEnvLiveMemCov H0 R_env envP lkenv m := by
  have hleBack : LkHeapLeOn (HeapReach H_real (rcSupp R_tot)) H_real H0 :=
    fun p o hr hp => ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hcl := heapClosed_reach H_real (rcSupp R_tot)
  have hreachBack : ∀ p, HeapReach H_real (rcSupp R_env) p → HeapReach H0 (rcSupp R_env) p := by
    intro p hr
    induction hr with
    | root h => exact TwoZoneReach.root h
    | step hr0 he ih =>
      have hr0T : HeapReach H_real (rcSupp R_tot) _ := heapReach_mono_root hRsub _ hr0
      refine TwoZoneReach.step ih ?_
      rcases he with ⟨tag, objs, sc, hc, hmem⟩ | ⟨es, hc, hmem⟩
      · rcases hc with ⟨h0, hns, ⟨o, ho, htag, hpay, hcs⟩ | ⟨_, hp, _⟩⟩
        · exact Or.inl ⟨tag, objs, sc,
            ⟨h0, hns, Or.inl ⟨o, hSub.2.2.2 _ o hr0T ho, htag, hpay, hcs⟩⟩, hmem⟩
        · cases hp
      · rcases hc with ⟨h0, hns, ⟨o, cap, ho, hpay⟩ | ⟨_, _, _, hp, _⟩⟩
        · exact Or.inr ⟨es, ⟨h0, hns, Or.inl ⟨o, cap, hSub.2.2.2 _ o hr0T ho, hpay⟩⟩, hmem⟩
        · cases hp
  rcases hEnv with ⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    hqi, htl, hsl, hcn, hsnd, hcmp, hmE⟩
  refine ⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots, hqi, htl, hsl, hcn,
    fun ent hent hocc => ?_, fun nm ci hfind => ?_, hmE⟩
  · obtain ⟨hRn, hRc, nm, ci, hnm, hh, hci, hcnm, hfind⟩ := hsnd ent hent hocc
    exact ⟨hreachBack _ hRn, hreachBack _ hRc, nm, ci,
      liveNameIn_mono_on hleBack hcl (heapReach_mono_root hRsub _ hRn) hnm, hh,
      liveCInfoIn_mono_on hleBack hcl (heapReach_mono_root hRsub _ hRc) hci, hcnm, hfind⟩
  · obtain ⟨ent, hent, hocc, hnm, hh, hci⟩ := hcmp nm ci hfind
    obtain ⟨hRn, hRc, _⟩ := hsnd ent hent hocc
    exact ⟨ent, hent, hocc,
      liveNameIn_mono_on hleBack hcl (heapReach_mono_root hRsub _ hRn) hnm, hh,
      liveCInfoIn_mono_on hleBack hcl (heapReach_mono_root hRsub _ hRc) hci⟩

private theorem ctor_obj_wf_cs_3c {tag nObj nSc cap : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (ht : tag ≤ lkMaxCtorTag) (ho : objs.length = nObj)
    (hon : nObj ≤ lkMaxCtorNumObjs) (hs : sc.length = nSc) (hSc8 : nSc % 8 = 0)
    (hcsLt : 8 + nObj * 8 + nSc < 65536) (hge : 8 + nObj * 8 + nSc ≤ cap) (hle : cap ≤ 2 ^ 64) :
    (LkObjPayload.ctor objs sc).Wf (lkMkCtorHdr tag nObj nSc) cap ∧
    LkObjCsSzWf ⟨lkMkCtorHdr tag nObj nSc, cap, .ctor objs sc⟩ ∧
    (lkMkCtorHdr tag nObj nSc).rc = 1#32 ∧ (lkMkCtorHdr tag nObj nSc).rc ≠ 0#32 ∧
    (lkMkCtorHdr tag nObj nSc).tag.toNat = tag ∧ (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
  have ht256 : tag < 256 := Nat.lt_of_le_of_lt ht (by decide)
  have ho256 : nObj < 256 := Nat.lt_of_le_of_lt hon (by decide)
  have hal : lkCtorAlignedSize nObj nSc = 8 + nObj * 8 + nSc := by
    unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; omega
  have h1 : (lkMkCtorHdr tag nObj nSc).tag.toNat = tag := by
    simp [lkMkCtorHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht256]
  have h2 : (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
    simp [lkMkCtorHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho256]
  have h3 : (lkMkCtorHdr tag nObj nSc).csSz.toNat = 8 + nObj * 8 + nSc := by
    simp only [lkMkCtorHdr, hal, ite_eq_left hcsLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcsLt]
  refine ⟨⟨h1.symm ▸ ht, h2.trans ho.symm, ho.symm ▸ hon, by rw [ho, hs]; exact hge, hle⟩,
    fun _ _ hp => by
      cases hp; exact ⟨by rw [ho, hs, h3]; exact Nat.le_refl _, by rw [h3]; exact hge⟩,
    rfl, by simp [lkMkCtorHdr], h1, h2⟩

private theorem pay_ctor1_3c (p a : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [a] []).atPtr p cap =
      (cell64 (p + 8#64) a ⋆ region (p + 16#64) (cap - 16)) := by
  simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, array64_cons, array64_nil,
    bytes_nil, sep_emp, show 8 + 1 * 8 + 0 = 16 from rfl]

private theorem pay_ctor1_u64_3c (p a v : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [a] (scalarToBytes i64 v)).atPtr p cap =
      (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) v ⋆ region (p + 24#64) (cap - 24)) := by
  have hlen : (scalarToBytes i64 v).length = 8 := by rw [scalarToBytes_length]; rfl
  simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, hlen, array64_cons, array64_nil,
    sep_emp, show p + BitVec.ofNat 64 (8 + 1 * 8) = p + 16#64 from rfl,
    show 8 + 1 * 8 + 8 = 24 from rfl]
  rfl

private theorem liveExprIn_no_emptySc_3c {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    {objs : List (BitVec 64)} (hpay : eo.pay = .ctor objs []) (e : LkExpr)
    (he : LiveExprIn (H.insert p eo) p e) : False := by
  have hne : ∀ tag os sc, LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p tag os sc →
      sc ≠ [] → False := fun tag os sc hc hsc => by
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hpe, _⟩⟩
    · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho
      subst ho; rw [hpay] at hp; cases hp; exact hsc rfl
    · cases hpe
  have hlen8 : ∀ v : BitVec 64, scalarToBytes i64 v ≠ [] := fun v h => by
    have := congrArg List.length h; rw [scalarToBytes_length] at this; cases this
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact hne _ _ _ hc (hlen8 _)
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact hne _ _ _ hc (hlen8 _)
  | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact hne _ _ _ hc (by intro h; simp at h)
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact hne _ _ _ hc (hlen8 _)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact hne _ _ _ hc (by intro h; simp at h)

private theorem lkAlgLe_lit_mk_nat_3c {M : Nat} {rt val : BitVec 64} {n : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgHeapInvLe M H (rcAdd1 R val)) (hn : LiveNatIn H val n)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLitIn H' r (.natVal n)) → Q (r, ()) m') :
    lkLitMkExtSpec 0 (rt, val, ()) m Q X := by
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgLe_dec hFr hSt hm1Ext fun _ H' m' hle' _ hSt' hm' =>
      hQ 0#64 H' m' hle' (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h16, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj := { hdr := lkMkCtorHdr 0 1 0, cap := cap, pay := .ctor [val] [] }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_3c (tag := 0) (nObj := 1) (nSc := 0) (cap := cap) (objs := [val]) (sc := [])
        (by decide) rfl (by decide) rfl (by decide) (by decide) h16 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor1_3c]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hlit : LiveLitIn (H.insert p eo) p (.natVal n) :=
      ⟨val, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNatIn_mono hle0 hn⟩
    have hStL : LkAlgHeapInvLe M H (rcAddList R [val]) := by simpa [rcAddList] using hSt
    have hnLive : LkLiveObjAtH H val := by
      rcases hn with (⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp', _⟩
      · exact Or.inr (Or.inl (lkBox_isTaggedScalar_3c _))
      · exact Or.inr (Or.inr ⟨_, ho⟩)
      · cases hp'
    obtain ⟨_, hSt'⟩ := lkAlgLe_insert_fresh_steal hStL hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by simp at hc; subst hc; exact hnLive)
      fun e he => False.elim (liveExprIn_no_emptySc_3c (eo := eo) rfl e he)
    exact hQ p (H.insert p eo) m' hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle0, hlit⟩

private theorem lkAlgLe_expr_mk_lit_3c {M : Nat} {rt lit : BitVec 64} {l : LkLiteral}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgHeapInvLe M H (rcAdd1 R lit)) (hl : LiveLitIn H lit l)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.lit l)) → Q (r, ()) m') :
    lkExprMkLitExtSpec (rt, lit, ()) m Q X := by
  have hAt : lkLitHashAt lit l.hash m := lkTwoZoneExt_liveLit_to_hashAt_le hm hSt.2.2.2.2.1 hl
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨l.hash, regs, live, rm, R0, hAt, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgLe_dec hFr hSt hm1Ext fun _ H' m' hle' _ hSt' hm' =>
      hQ 0#64 H' m' hle' (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hpNs, h24, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 9 1 8, cap := cap,
        pay := .ctor [lit] (scalarToBytes i64 (LkExpr.lit l).data) }
    obtain ⟨heoWf, heoCs, heoRc1, heoRcNe, heoTag, heoOth⟩ :=
      ctor_obj_wf_cs_3c (tag := 9) (nObj := 1) (nSc := 8) (cap := cap) (objs := [lit])
        (sc := scalarToBytes i64 (LkExpr.lit l).data)
        (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) (by decide) h24 hcapLt
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [pay_ctor1_u64_3c, ← lkExprLitData_eq_data l]; fperm hm1
    obtain ⟨hfresh, hmExt⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hpNs heoRcNe
      hnone heoWf rfl hm1Pay
    have hle0 := lkHeapLe_of_alloc (obj := eo) hfresh
    have hexpr : LiveExprIn (H.insert p eo) p (.lit l) :=
      ⟨lit, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLitIn_mono hle0 hl⟩
    have hStL : LkAlgHeapInvLe M H (rcAddList R [lit]) := by simpa [rcAddList] using hSt
    have hlLive : LkLiveObjAtH H lit := by
      cases l with
      | natVal _ | strVal _ =>
        rcases hl with ⟨_, hc, _⟩
        exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩)) (fun ⟨_, hp, _⟩ => nomatch hp)
    obtain ⟨_, hSt'⟩ := lkAlgLe_insert_fresh_steal hStL hp0 hpNs hfresh heoRc1 rfl
      (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by simp at hc; subst hc; exact hlLive)
      fun e he => by
        have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
          by_cases hqp : q = p
          · subst hqp; exact ⟨hp0, hpNs⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
        have heq := liveExprIn_func hwf' he hexpr; subst heq; exact ⟨Nat.zero_le _, trivial⟩
    exact hQ p (H.insert p eo) m' hle0.to_on
      (by rw [ite_eq_right hp0]; exact hSt') hmExt fun _ => ⟨hle0, hexpr⟩

public section

/-! ## 2. Pure / Read-Only Nat & Predicate Ops (`8` Ops) -/

/-- Part 3c (`toProjIdx_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_toProjIdx_ok {cfg rawBase extInv Ψ H R A F d k idxP n m} {Q : Post [i64]}
    (_hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (_hn : LiveNatIn H idxP n)
    (hQ : ∀ idx, Q (idx, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_to_proj_idx" [i64] [i64] (idxP, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hToProj
  exact hQ _

/-- Part 3c (`natSizeInBytes_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_natSizeInBytes_ok {cfg rawBase extInv Ψ H R A F d k n nV m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (hn : LiveNatIn H n nV)
    (hQ : nV < 2 ^ (8 * (lkNatSizeInBytes nV).toNat) → Q (lkNatSizeInBytes nV, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_nat_size_in_bytes" [i64] [i64] (n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_totalTerm (sfMs_has_algExt Ψ).1
  have hinv := msReach_to_liveHeapInv hm
  have hmpzB := msReach_to_mpzBound hm
  have hmpzLe : LkHeapMpzBoundLe H := fun p o a s d ls c hp hpay =>
    Nat.le_of_lt (hmpzB p o a s d ls c hp hpay)
  obtain ⟨R0, hR0⟩ := liveNatIn_to_lkNatMemLe_reach hinv hmpzLe hn
  have hlenLe : limbLenNat nV ≤ lkMaxMpzLimbs := by
    by_cases hsm : nV ≤ lkMaxSmallNat
    · have h1 := limbLenNat_le_one_3c (n := nV) (by unfold lkMaxSmallNat at hsm; omega)
      unfold lkMaxMpzLimbs; omega
    · rcases hn with (⟨hle, _⟩ | ⟨_, e, mpA, mpS, mpD, ls, lc, hHp, _, hpay, _, _, _, _,
          hval⟩) | ⟨_, _, _, _, hp', _⟩
      · exact absurd hle hsm
      · have hlen := hmpzLe n e mpA mpS mpD ls lc hHp hpay
        have hlt := limbsVal_lt_pow64_3c ls
        rw [hval] at hlt
        exact Nat.le_trans (limbLenNat_le_of_lt_pow64_3c hlt) hlen
      · cases hp'
  exact ⟨nV, R0, hR0, hQ (nat_lt_pow_8_sizeInBytes_3c hlenLe)⟩

/-- Part 3c (`checkNatSize_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_checkNatSize_ok {cfg rawBase extInv Ψ H R A F d k nb m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (hQ : ∀ r m', SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m' → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_check_nat_size" [i64, i64] [i32] (cfg.tc, nb, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hChkNat
  dsimp only [lkTcCheckNatSizeSpec]
  have hmax : ∃ R0, (cell64 (cfg.tc + 112#64) cfg.natMax ⋆ R0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hR0⟩ := hmax
  refine ⟨cfg.natMax, R0, hR0, ?_⟩
  by_cases hov : cfg.natMax.ult nb = true
  · rw [ite_eq_left hov]
    exact msReach_setErr0_sameH hm (by decide) fun m' hm' => hQ 0#32 m' hm'
  · rw [ite_eq_right hov]; exact hQ 1#32 m hm

/-- Part 3c (`natToU64Sat_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_natToU64Sat_ok {cfg rawBase extInv Ψ H R A F d k n nV m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (hn : LiveNatIn H n nV)
    (hQ : ∀ r, (nV < 2 ^ 64 → r.toNat = nV) → Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_nat_to_u64_sat" [i64] [i64] (n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.natToU64Sat_has
  dsimp only [lkNatToU64SatSpec]
  have hinv := msReach_to_liveHeapInv hm
  rcases hn with (⟨hle, rfl⟩ | ⟨_, e, mpA, mpS, mpD, ls, lc, hHp, _, hpay, hmd, hms, hpos, htop,
      hval⟩) | ⟨_, _, _, _, hp', _⟩
  · rw [ite_eq_left (lkBox_isTaggedScalar_3c _)]
    exact hQ (lkUnbox (lkBox (BitVec.ofNat 64 nV))) fun _ => lkUnbox_lkBox_3c hle
  · obtain ⟨hpayWf, hns⟩ : e.pay.Wf e.hdr e.cap ∧ isTaggedScalar n = false := by
      rcases hinv with ⟨F0, hsep⟩
      obtain ⟨_, _, _, _, hcore, _⟩ := sep_iff.mp hsep
      rcases hcore with ⟨_, _, _, _, _, _, hobj, _⟩
      have ho := hobj n e hHp; exact ⟨ho.2.2.2.2.2.1, ho.2.1⟩
    rw [ite_eq_right (by simp [hns])]
    obtain ⟨R0, hmE⟩ := lkLiveHeapInv_obj_sep hinv hHp
    refine ⟨e, mpA, mpS, mpD, ls, lc, R0, hpay, hpayWf, hmd, hms, hpos, htop, hmE, ?_⟩
    rw [hval]
    exact hQ (lkNatToU64Sat nV) fun hlt => by
      unfold lkNatToU64Sat; rw [ite_eq_left hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · cases hp'

/-- Part 3c (`natBeq_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_natBeq_ok {cfg rawBase extInv Ψ H R A F d k a nA b nB m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (ha : LiveNatIn H a nA) (hb : LiveNatIn H b nB) (hQ : ∀ r, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_nat_beq" [i64, i64, i64] [i64] (cfg.pool, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_natBeqRo
  exact liveNatIn_lkNatBeqRoSpec (msReach_to_liveHeapInv hm) (msReach_to_mpzWf_delta hm) ha hb
    (hQ _)

/-- Part 3c (`exprToNatVal_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_exprToNatVal_ok {cfg rawBase extInv Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r, (r ≠ 0#64 → ∃ n, LiveNatIn H r n ∧ RcReachMs cfg.R_env R H r) → Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_to_nat_val" [i64] [i64] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algNatRec Ψ).2.1
  have hwf := msReach_to_heapWf hm
  refine ⟨cfg.rt, H, eE, msReach_to_liveHeapInv hm, he, fun val hval => hQ val fun hv0 => ?_⟩
  obtain ⟨n, hnat, hscOrR, hcase⟩ := hval hv0
  refine ⟨n, hnat, ?_⟩
  rcases hscOrR with hsc | hreach
  · rcases hcase with rfl | ⟨rfl, rfl⟩
    · rcases he with ⟨lp, hcE, np, hcL, hnp⟩
      have hnpEq : np = val := by
        rcases hnat with (⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, hHp, _⟩) | ⟨_, _, _, _, hp2, _⟩
        · rcases hnp with (⟨_, rfl⟩ | ⟨hgt1, _⟩) | ⟨_, _, _, _, hp1, _⟩
          · rfl
          · omega
          · cases hp1
        · rw [(hwf _ _ hHp).2] at hsc; cases hsc
        · cases hp2
      subst hnpEq
      exact rcReachMs_child_ctor (rcReachMs_child_ctor hRe hcE (by simp)) hcL (by simp)
    · rcases he with ⟨nmp, usp, hcE, _, hus, _⟩
      have hus1 : usp = 1#64 := hus
      have hval1 : val = 1#64 := by
        rcases hnat with (⟨_, rfl⟩ | ⟨hgt, _⟩) | ⟨hgt, _⟩
        · rfl
        · omega
        · omega
      rw [hval1, ← hus1]
      exact rcReachMs_child_ctor hRe hcE (by simp)
  · exact heapReach_trans_eq_3c hRe hreach

/-- Part 3c (`getCountArg_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_getCountArg_ok {cfg rawBase extInv Ψ H R A F d k n nV m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (hn : LiveNatIn H n nV)
    (hQ : ∀ kOut H' m', LkHeapExt H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' R A F d k m' →
      (kOut ≠ 0xFFFFFFFFFFFFFFFF#64 → kOut.toNat = nV) → Q (kOut, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_get_count_arg" [i64, i64] [i64] (cfg.tc, n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_getCountArg
  dsimp only [lkTcGetCountArgSpec]
  by_cases h0 : (n &&& 1#64) = 0#64
  · rw [ite_eq_left h0]
    exact msReach_setErr0_sameH hm (by decide) fun m' hm' =>
      hQ _ H m' (LkHeapExt.refl H) hm' fun h => absurd rfl h
  · rw [ite_eq_right h0]
    by_cases hov : (0xFFFFFFFF#64 : BitVec 64).ult (n >>> (1 : Nat)) = true
    · rw [ite_eq_left hov]
      exact msReach_setErr0_sameH hm (by decide) fun m' hm' =>
        hQ _ H m' (LkHeapExt.refl H) hm' fun h => absurd rfl h
    · rw [ite_eq_right hov]
      have hwf := msReach_to_heapWf hm
      refine hQ (n >>> (1 : Nat)) H m (LkHeapExt.refl H) hm fun _ => ?_
      rcases hn with (⟨hle, rfl⟩ | ⟨_, _, _, _, _, _, _, hHp, _⟩) | ⟨_, _, _, _, hp', _⟩
      · exact lkUnbox_lkBox_3c hle
      · have hns := (hwf _ _ hHp).2
        unfold isTaggedScalar at hns; simp only [bne_eq_false_iff_eq] at hns
        exact absurd hns h0
      · cases hp'

/-- Part 3c (`nameIsNatOp_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_nameIsNatOp_ok {cfg rawBase extInv Ψ H R A F d k nm nmN m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ op, Q (op, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_name_is_nat_op" [i64] [i32] (nm, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_nameIsNatOp
  exact lkAlg_liveName_isNatOp (msReach_to_liveHeapInv hm) hnm fun op _ _ => hQ op

/-! ## 3. Unconditional `natSucc`, `reduceNatBinop_strict`, & `#153` `reduceNatBinop_checked` -/

/-- Part 3c (`natSucc_ok`, 100% unconditional!) over `SfTcMemSafeInvAtMemReachEx` inside
`sfMpzBoundLeCompiledEnv Ψ`! -/
theorem msReach_natSucc_ok {cfg rawBase extInv Ψ H R A F d k v n m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hv : LiveNatIn H v n) (_hRv : RcReachMs cfg.R_env R H v)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      ((SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H'
          (if r = 0#64 then R else rcAdd1 R r) A F d k m' ∧
        (r ≠ 0#64 → ∃ n', LiveNatIn H' r n')) ∨
       (r ≠ 0#64 ∧ ∀ {Γ' : Env} {cont onOk : BitVec 32 → Mem 64 → Prop},
         (∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m0 P,
           sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) →
           Γ' ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False)) →
         (∀ ec H'' m'', MsStep cfg.R_env R H' H'' →
           SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H'' R A F d k m'' → cont ec m'') →
         cCall1 Γ' "lk_nat_size_in_bytes" [i64] i64 (r, ()) (fun nb =>
           cCall1 Γ' "lk_tc_check_nat_size" [i64, i64] i32 (cfg.tc, nb, ()) (fun okS m2 =>
             if okS = 0#32 then
               mRd32 (cfg.tc + 72#64) (fun ec => cDec Γ' cfg.rt r (cont ec)) m2
             else onOk okS m2)) m')) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_nat_succ" [i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, v, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algNatRec Ψ).1
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let R_tot0 := fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q
  have hLe0 : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
  have hvR := liveNatIn_mono (lkHeapStrictSub_le hSub) hv
  refine lkAlg_natSucc_twoZoneExt hmpzLe hvR hmem fun p H_real' m' hStep _ hm' => ?_
  obtain ⟨hle, hLe', _⟩ := lkAlgHeapInvLe_of_freshMpzStep hLe0 hStep
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hLe'.1 hnd hLive hB0 (fun _ h => h) hle.to_on
    hLe'.2.2.2.2.1
  by_cases hStrict : p = 0#64 ∨ limbLenNat (n + 1) ≠ lkMaxMpzLimbs
  · let R_tot' := if p = 0#64 then R_tot0 else rcAdd1 R_tot0 p
    have hB' : LkHeapMpzBoundWfOnReach H_real' (rcSupp R_tot') := by
      dsimp only [R_tot']; by_cases hp0 : p = 0#64
      · rw [ite_eq_left hp0]; exact hBbase
      · rw [ite_eq_right hp0]
        have hne : limbLenNat (n + 1) ≠ lkMaxMpzLimbs := hStrict.resolve_left hp0
        have hlt : limbLenNat (n + 1) < lkMaxMpzLimbs := by
          have hleM : limbLenNat (n + 1) ≤ lkMaxMpzLimbs := by
            rcases (hStep.2 hp0).1 with (⟨hsm, _⟩ | ⟨_, eo, ma, ms, md, ls, lc, hHp, _, hpay,
                _, _, _, _, hval⟩) | ⟨_, _, _, _, hp', _⟩
            · have h1 := limbLenNat_le_one_3c (n := n + 1) (by unfold lkMaxSmallNat at hsm; omega)
              unfold lkMaxMpzLimbs; omega
            · have hlenE := hLe'.2.2.2.2.1 p eo ma ms md ls lc hHp hpay
              have hltE := limbsVal_lt_pow64_3c ls; rw [hval] at hltE
              exact Nat.le_trans (limbLenNat_le_of_lt_pow64_3c hltE) hlenE
            · cases hp'
          omega
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveNatIn_natsBound_mpzOnReach hLe'.1 hLe'.2.2.2.2.1 (hStep.2 hp0).1 hlt)
    let H'_sub := lkHeapReachPart H_real' (rcSupp R_tot')
    have hSub' := lkHeapReachPart_strictSub hB'
    have hEqR := ms_rcAdd1_ite_eq (fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q) cfg.R_env R p
    have hst' : MsStep cfg.R_env R H H'_sub :=
      lkHeapStrictSub_msStep hSub hle.to_on (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot']; split
        · dsimp only [R_tot0]; omega
        · unfold rcAdd1; dsimp only [R_tot0]; omega)
    exact hQ p H'_sub m' hst'
      (Or.inl ⟨msReachEx_repack_le (fun hle0 h => extMono hle0 h) hmF hAF hFr hmExt hmEnv hRaw
        hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx
        hle.to_on (by rw [hEqR]; exact hLe') (by rw [hEqR]; exact hSub') hm',
        fun hp0 => ⟨n + 1, liveNatIn_of_strictSub_3c hSub'
          (TwoZoneReach.root (by dsimp [R_tot']; rw [ite_eq_right hp0]; exact rcAdd1_self_pos _ p))
          (hStep.2 hp0).1⟩⟩)
  · have hp0 : p ≠ 0#64 := fun h => hStrict (Or.inl h)
    have hMaxEq : limbLenNat (n + 1) = lkMaxMpzLimbs :=
      Classical.not_not.mp fun h => hStrict (Or.inr h)
    let H1_exp := lkHeapReachPart H_real' (rcSupp R_tot0)
    have hSub1 := lkHeapReachPart_strictSub hBbase
    have hst01 : MsStep cfg.R_env R H H1_exp :=
      lkHeapStrictSub_msStep hSub hle.to_on
        (fun q hq => by unfold rcSupp at hq ⊢; dsimp [R_tot0]; omega)
    refine hQ p H1_exp m' hst01 (Or.inr ⟨hp0, fun {Γ' cont onOk} hΓ' hCont => ?_⟩)
    dsimp only [cCall1, cCall]
    refine ⟨_, hΓ' (ex := ⟨"lk_nat_size_in_bytes", [i64], [i64]⟩) lk_nat_size_in_bytes_ext_mem
      _ _ _ ?_, fun _ _ h => h⟩
    apply sfMpzBoundLe_lift_totalTerm (sfMs_has_algExt Ψ).1
    have hinv' := lkTwoZoneExt_to_liveHeapInv hm' hLe'.2.2.2.2.2.1
    obtain ⟨Rsz, hRsz⟩ := liveNatIn_to_lkNatMemLe_reach hinv' hLe'.2.2.2.2.1 (hStep.2 hp0).1
    refine ⟨n + 1, Rsz, hRsz, ?_⟩
    dsimp only [cCall1, cCall]
    refine ⟨_, hΓ' (ex := ⟨"lk_tc_check_nat_size", [i64, i64], [i32]⟩)
      lk_tc_check_nat_size_ext_mem _ _ _ ?_, fun _ _ h => h⟩
    apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hChkNat
    dsimp only [lkTcCheckNatSizeSpec]
    have hMaxCell : ∃ Rmax, (cell64 (cfg.tc + 112#64) cfg.natMax ⋆ Rmax) m' := by
      unfold msTcFixedMem lkTypeCheckerMem at hm'; exact ⟨_, by fperm hm'⟩
    obtain ⟨Rmax, hRmax⟩ := hMaxCell
    have hult : cfg.natMax.ult (lkNatSizeInBytes (n + 1)) = true := by
      apply BitVec.ult_iff_toNat_lt.mpr
      exact Nat.lt_trans cfg.natMaxLt (nat_sizeInBytes_gt_of_maxLimbs_reach hMaxEq)
    refine ⟨cfg.natMax, Rmax, hRmax, ?_⟩; rw [ite_eq_left hult]
    let DiagRest (H0 : LkHeapMap) : Mem 64 → Prop :=
      LkTwoZoneExtInv cfg.rt H0 LkPersistMap.empty (allocMapUnion A_base A) ⋆
      cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
      cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
      cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
      cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
      cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
      cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      Eq mEnv ⋆ Eq mExt ⋆ Eq mF
    have hmDiag : (lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
        DiagRest H_real') m' := by
      dsimp only [DiagRest, A_base]; unfold msTcFixedMem lkTypeCheckerMem at hm'; fperm hm'
    have hAfterErr : ∀ (dyn2 : SfTcDyn) (m2 : Mem 64),
        dyn2.head = dyn.head → dyn2.numIdx = dyn.numIdx → dyn2.er = dyn.er →
        dyn2.lpP = dyn.lpP → dyn2.recD = dyn.recD → dyn2.maxRecD = dyn.maxRecD →
        dyn2.fl = dyn.fl → dyn2.pad = dyn.pad →
        dyn2.d1 = dyn.d1 → dyn2.d2 = dyn.d2 → dyn2.dn = dyn.dn →
        (dyn2.err = 0#32 → dyn2.d1 = 0#64 ∧ dyn2.d2 = 0#64 ∧ dyn2.dn = 0#64) →
        (lkKernelDiagMem (cfg.tc + 72#64) dyn2.err dyn2.pad dyn2.d1 dyn2.d2 dyn2.dn ⋆
          DiagRest H_real') m2 →
        (if (0#32 : BitVec 32) = 0#32 then
          mRd32 (cfg.tc + 72#64) (fun ec => cDec Γ' cfg.rt p (cont ec)) m2
        else onOk 0#32 m2) := by
      intro dyn2 m2 hh hni her hlp2 hrd hmrd hfl2 hpad hd1_2 hd2_2 hdn_2 herr2 hm2
      rw [ite_eq_left rfl]
      have hRd : ∃ Rrd, (cell (t := i32) (cfg.tc + 72#64) dyn2.err ⋆ Rrd) m2 := by
        unfold lkKernelDiagMem at hm2; exact ⟨_, by fperm hm2⟩
      obtain ⟨Rrd, hRrd⟩ := hRd
      refine ⟨dyn2.err, Rrd, hRrd, ?_⟩
      dsimp only [cDec, cCall1, cCall]
      refine ⟨_, hΓ' (ex := ⟨"lk_dec", [i64, i64], [i32]⟩) lk_dec_ext_mem _ _ _ ?_,
        fun _ _ h => h⟩
      apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt
      have hm2U : (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty (allocMapUnion A_base A) ⋆
          (msTcFixedMem cfg dyn2 ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m2 := by
        dsimp only [DiagRest] at hm2; unfold msTcFixedMem lkTypeCheckerMem
        rw [hh, hni, her, hlp2, hrd, hmrd, hfl2]; fperm hm2
      have hExtFr2 := msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn2)
        (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
      have hLe1 : LkAlgHeapInvLe cfg.M H_real' (rcAdd1 R_tot0 p) := by
        rw [ite_eq_right hp0] at hLe'; exact hLe'
      refine lkAlgLe_dec hExtFr2 hLe1 hm2U fun _ H_real2 m3 hle12 _ hLe2 hm3 => ?_
      have hLocEq : msLocRc dyn2 cs R_pin ngPfx = msLocRc dyn cs R_pin ngPfx := by
        funext q; unfold msLocRc diagRc; rw [hh, hd1_2, hd2_2, hdn_2]
      have hLive1 : ∀ q, rcSupp R_tot0 q → LkLiveObjAtH H_real' q := fun q hq =>
        hLe1.2.2.2.2.2.2.2 q (Nat.lt_of_lt_of_le hq (rc_le_add1 R_tot0 p q))
      have hB2 := lkHeapMpzBoundWfOnReach_of_leOn hLe2.1 hLe1.2.1 hLive1 hBbase
        (fun _ h => h) hle12 hLe2.2.2.2.2.1
      have hle02 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real H_real2 :=
        hle.to_on.trans (hle12.anti (fun _ h => heapReach_mono_le_sub hle _ h))
      let H2_exp := lkHeapReachPart H_real2 (rcSupp R_tot0)
      have hSub2 := lkHeapReachPart_strictSub hB2
      have hst12 : MsStep cfg.R_env R H1_exp H2_exp :=
        lkHeapStrictSub_msStep hSub1 hle12
          (fun q hq => by unfold rcSupp at hq ⊢; dsimp [R_tot0]; omega)
      have hm3Fin : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H2_exp R A F d k m3 := by
        have hLe2' : LkAlgHeapInvLe cfg.M H_real2
            (fun q => (msLocRc dyn2 cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q) := by
          rw [hLocEq]; exact hLe2
        have hSub2' : LkHeapStrictSub H2_exp H_real2
            (rcSupp (fun q => (msLocRc dyn2 cs R_pin ngPfx q + R_ext q) +
              rcFull cfg.R_env R q)) := by
          rw [hLocEq]; exact hSub2
        have hLive2' : ∀ q, rcSupp
            (fun p => (msLocRc dyn2 cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) q →
            LkLiveObjAtH H_real q := by rw [hLocEq]; exact hLive
        have hle02' : LkHeapLeOn (HeapReach H_real (rcSupp
            (fun p => (msLocRc dyn2 cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p)))
            H_real H_real2 := by
          rw [hLocEq]; exact hle02
        exact msReachEx_repack_le (dyn := dyn2) (fun hle0 h => extMono hle0 h) hmF hAF hFr
          hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive2' hcsWf
          (by rw [hfl2]; exact hfl) herr2 hlen (by rw [hh]; exact hch) (by rw [hlp2]; exact hlp)
          hng hngIdx hle02' hLe2' hSub2' hm3
      exact hCont dyn2.err H2_exp m3 hst12 hm3Fin
    refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, DiagRest H_real', hmDiag, ?_⟩
    by_cases herr : dyn.err ≠ 0#32
    · rw [ite_eq_left herr]
      exact hAfterErr dyn m' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl herr0 hmDiag
    · rw [ite_eq_right herr]
      intro m1 hm1; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      have herrEq : dyn.err = 0#32 := Classical.not_not.mp herr
      obtain ⟨hd1_0, hd2_0, hdn_0⟩ := herr0 herrEq
      exact hAfterErr { dyn with err := 16#32 } m1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun h => by dsimp only at h; exact absurd h (by decide))
        (by simpa [hd1_0, hd2_0, hdn_0] using hm1)

/-- Part 3c (`reduceNatBinop_strict_ok`, ALL `op : BitVec 32` — both valid `2..15` AND invalid!)
over `SfTcMemSafeInvAtMemReachEx` inside `sfMpzBoundLeCompiledEnv Ψ`! -/
theorem msReach_reduceNatBinop_strict_all_ok {cfg rawBase extInv Ψ H R A F d k op v1 n1 v2 n2 m}
    {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hv1 : LiveNatIn H v1 n1) (_hRv1 : RcReachMs cfg.R_env R H v1)
    (hv2 : LiveNatIn H v2 n2) (_hRv2 : RcReachMs cfg.R_env R H v2)
    (hStrict : lkNatBinOpStrictOk op n1 n2)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32) → ∃ n, rE = .lit (.natVal n))) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
      (cfg.rt, cfg.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False) := by
  by_cases hVal : lkNatBinOpValid op
  · apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.1
    refine msReach_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
      fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
    let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
    have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
    have hv1R := liveNatIn_mono (lkHeapStrictSub_le hSub) hv1
    have hv2R := liveNatIn_mono (lkHeapStrictSub_le hSub) hv2
    refine ⟨cfg.M, H_real, R_tot0, n1, n2, ext, F_rest, hFr, hSt, hv1R, hv2R, hmTZ,
      fun res H' m' hle hSt' _ hm' _ hres => ?_⟩
    have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
      (fun _ h => h) hle hSt'.2.2.2.2.1
    have hB' : LkHeapMpzBoundWfOnReach H'
        (rcSupp (if res = 0#64 then R_tot0 else rcAdd1 R_tot0 res)) := by
      by_cases hr0 : res = 0#64
      · rw [ite_eq_left hr0]; exact hBbase
      · rw [ite_eq_right hr0]
        obtain ⟨_, _, hArith, hPred⟩ := hres hr0
        by_cases hop : op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
            op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32
        · have hlt : limbLenNat (lkNatBinOpEval op n1 n2) < lkMaxMpzLimbs := by
            have hleM : limbLenNat (lkNatBinOpEval op n1 n2) ≤ lkMaxMpzLimbs := by
              rcases hArith hop with ⟨lp, _, np, _, hnat⟩
              rcases hnat with (⟨hsm, _⟩ | ⟨_, eo, ma, ms, md, ls, lc, hHp, _, hpay,
                  _, _, _, _, hval⟩) | ⟨_, _, _, _, hp', _⟩
              · have h1 := limbLenNat_le_one_3c (n := lkNatBinOpEval op n1 n2)
                  (by unfold lkMaxSmallNat at hsm; omega)
                unfold lkMaxMpzLimbs; omega
              · have hlenE := hSt'.2.2.2.2.1 np eo ma ms md ls lc hHp hpay
                have hltE := limbsVal_lt_pow64_3c ls; rw [hval] at hltE
                exact Nat.le_trans (limbLenNat_le_of_lt_pow64_3c hltE) hlenE
              · cases hp'
            have hne : limbLenNat (lkNatBinOpEval op n1 n2) ≠ lkMaxMpzLimbs := by
              unfold lkNatBinOpStrictOk at hStrict
              have h1Nb := liveNatIn_to_natsBound hSub.2.1 hv1
              have h2Nb := liveNatIn_to_natsBound hSub.2.1 hv2
              rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hStrict (Or.inl rfl)
              · exact fun hEq => by
                  have h1 := limbLenNat_mono_3c (Nat.sub_le n1 n2)
                  simp [lkNatBinOpEval] at hEq; omega
              · exact hStrict (Or.inr (Or.inl rfl))
              · exact fun hEq => by
                  have h1 := limbLenNat_mono_3c (Nat.div_le_self n1 n2)
                  simp [lkNatBinOpEval] at hEq; omega
              · exact fun hEq => by
                  have h1 := limbLenNat_mono_3c (Nat.mod_le n1 n2)
                  simp [lkNatBinOpEval] at hEq; omega
              · exact fun hEq => by
                  simp [lkNatBinOpEval] at hEq
                  by_cases h10 : n1 = 0
                  · subst h10; simp at hEq; omega
                  · have h1 := limbLenNat_mono_3c (Nat.gcd_le_left n2 (Nat.pos_of_ne_zero h10))
                    omega
              · exact hStrict (Or.inr (Or.inr (Or.inl rfl)))
              · exact fun hEq => by
                  simp [lkNatBinOpEval] at hEq
                  have h1 := limbLenNat_mono_3c (Nat.and_le_left (n := n1) (m := n2)); omega
              · exact fun hEq => by
                  simp [lkNatBinOpEval] at hEq
                  have hlt1 := nat_lt_pow64_limbLenNat_3c n1
                  have hlt2 := nat_lt_pow64_limbLenNat_3c n2
                  have hltM : n1 ||| n2 < 2 ^ (64 * max (limbLenNat n1) (limbLenNat n2)) :=
                    Nat.or_lt_two_pow
                      (Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega)
                        (Nat.mul_le_mul_left 64 (Nat.le_max_left _ _))))
                      (Nat.lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega)
                        (Nat.mul_le_mul_left 64 (Nat.le_max_right _ _))))
                  have := limbLenNat_le_of_lt_pow64_3c hltM; omega
              · exact fun hEq => by
                  simp [lkNatBinOpEval] at hEq
                  have hlt1 := nat_lt_pow64_limbLenNat_3c n1
                  have hlt2 := nat_lt_pow64_limbLenNat_3c n2
                  have hltM : n1 ^^^ n2 < 2 ^ (64 * max (limbLenNat n1) (limbLenNat n2)) :=
                    Nat.xor_lt_two_pow
                      (Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega)
                        (Nat.mul_le_mul_left 64 (Nat.le_max_left _ _))))
                      (Nat.lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega)
                        (Nat.mul_le_mul_left 64 (Nat.le_max_right _ _))))
                  have := limbLenNat_le_of_lt_pow64_3c hltM; omega
              · exact hStrict (Or.inr (Or.inr (Or.inr rfl)))
              · exact fun hEq => by
                  simp [lkNatBinOpEval] at hEq
                  have h1 := limbLenNat_mono_3c (Nat.shiftRight_le n1 n2); omega
            omega
          exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
            (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hArith hop) trivial hlt)
        · have hp : op = 9#32 ∨ op = 10#32 := by
            rcases hVal with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl <;>
              first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; exact hop (by simp))
          have hP := hPred hp
          exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
            (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hP trivial
              (by split <;> exact ⟨trivial, fun _ h => nomatch h⟩))
    obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep res H' m' hle hSt' hB' hm'
    refine hQ res H'_sub m' hst hm' fun hr0 => ?_
    obtain ⟨_, _, hArith, hPred⟩ := hres hr0
    by_cases hop : op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
        op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32
    · exact ⟨.lit (.natVal (lkNatBinOpEval op n1 n2)),
        liveExprIn_of_strictSub_3c hSub'
          (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ res)) (hArith hop),
        fun _ => ⟨_, rfl⟩⟩
    · have hp : op = 9#32 ∨ op = 10#32 := by
        rcases hVal with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; exact hop (by simp))
      exact ⟨_, liveExprIn_of_strictSub_3c hSub'
        (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ res)) (hPred hp),
        fun h234 => by rcases hp with rfl | rfl <;> rcases h234 with h | h | h <;> cases h⟩
  · exact Or.inl (Or.inr ⟨rfl, rfl, rfl, hVal,
      hQ 0#64 H m (msStep_refl _ _ _) (by rw [ite_eq_left rfl]; exact hm)
        (fun h => absurd rfl h)⟩)

/-- **100% Unconditional `#153/153` (`reduceNatBinop_checked_ok`)** over
`SfTcMemSafeInvAtMemReachEx` directly inside `sfMpzBoundLeCompiledEnv Ψ`! -/
theorem msReach_reduceNatBinop_checked_compiled_ok {cfg rawBase extInv Ψ H R A F d k op v1 n1 v2
    n2 m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hv1 : LiveNatIn H v1 n1) (hRv1 : RcReachMs cfg.R_env R H v1)
    (hv2 : LiveNatIn H v2 n2) (hRv2 : RcReachMs cfg.R_env R H v2)
    (h24 : op = 2#32 ∨ op = 4#32)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      ((SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H'
          (if r = 0#64 then R else rcAdd1 R r) A F d k m' ∧
        (r ≠ 0#64 → ∃ n, LiveExprIn H' r (.lit (.natVal n)))) ∨
       (r ≠ 0#64 ∧ ∀ {Γ' : Env} {cont onOk : BitVec 32 → Mem 64 → Prop},
         (∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs → ∀ x m0 P,
           sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False) →
           Γ' ex.name ex.as ex.rs x m0 P (fun _ _ _ _ => False)) →
         (∀ ec H'' m'', MsStep cfg.R_env R H' H'' →
           SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H'' R A F d k m'' → cont ec m'') →
         cGet Γ' r 0#32 (fun lit =>
           cGet Γ' lit 0#32 (fun rnat =>
             cCall1 Γ' "lk_nat_size_in_bytes" [i64] i64 (rnat, ()) (fun nb =>
               cCall1 Γ' "lk_tc_check_nat_size" [i64, i64] i32 (cfg.tc, nb, ()) (fun okS m4 =>
                 if okS = 0#32 then
                   mRd32 (cfg.tc + 72#64) (fun ec => cDec Γ' cfg.rt r (cont ec)) m4
                 else onOk okS m4)))) m')) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
      (cfg.rt, cfg.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False) :=
  sfMpzBoundLe_lift_memSafe (fun _ _ _ _ h => h) _ _ _ _
    (msReachEx_reduceNatBinop_checked_all_ok (extInv := extInv) (fun hle h => extMono hle h)
      (fun h => extFramed h) hm hv1 hRv1 hv2 hRv2 h24 fun r H' m' hst hbr =>
      hQ r H' m' hst (hbr.imp id fun ⟨hr0, hOv⟩ =>
        ⟨hr0, fun hΓ' hCont =>
          hOv (fun hex x m0 P hg => hΓ' hex x m0 P (Or.inl hg)) hCont⟩))

/-! ## 4. Nat/Str Literal-to-Ctor & Kernel Predicate Ops (`11` Ops) -/

/-- Part 3c (`isNatZero_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_isNatZero_ok {cfg rawBase extInv Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_nat_zero" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hNatZ
  have hinv := msReach_to_liveHeapInv hm
  dsimp only [lkTcIsNatZeroSpec, lkCps]
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv he ?_; dsimp only
  cases eE with
  | lit l =>
    have h9 : BitVec.ofNat 32 (lkExprTag (LkExpr.lit l)) = 9#32 := rfl
    rw [h9, ite_eq_left rfl]
    rcases he with ⟨lp, hc, hl⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    cases l with
    | natVal n =>
      rcases hl with ⟨np, hlc, _⟩
      refine liveCtor_objTag hinv hlc (by decide) ?_; dsimp only; rw [ite_eq_left rfl]
      refine liveCtor_ctorGetSpec hinv hlc (i := 0) (by simp) (by decide) ?_
      exact hQ _
    | strVal _ =>
      rcases hl with ⟨_, hlc, _⟩
      refine liveCtor_objTag hinv hlc (by decide) ?_; dsimp only
      rw [ite_eq_right (by decide)]; exact hQ 0#32
  | const nm us =>
    have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide), ite_eq_left rfl]
    rcases he with ⟨nmp, usp, hc, hnm, _, _⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    refine lkAlg_liveName_isNatOp hinv hnm fun op _ _ => ?_; dsimp only
    by_cases hop : op = 16#32
    · rw [ite_eq_left hop]
      exact liveCtor_ctorGetSpec hinv hc (i := 1) (by simp) (by decide) (hQ _)
    · rw [ite_eq_right hop]; exact hQ 0#32
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    split
    · rename_i h9; dsimp only [lkExprTag] at h9; exact absurd h9 (by decide)
    · split
      · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)
      · exact hQ 0#32

/-- Part 3c (`isNatSucc_ok`) over `SfTcMemSafeInvAtMemReachEx` inside
`sfMpzBoundLeCompiledEnv Ψ`! -/
theorem msReach_isNatSucc_ok {cfg rawBase extInv Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_nat_succ" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := sfMsIsNatSuccLeSpec) (by mem_extra_idx 39)
  have hinv := msReach_to_liveHeapInv hm
  have hptrs : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ R0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hR0⟩ := hptrs
  refine ⟨cfg.st, cfg.rt, cfg.pool, R0, hR0, ?_⟩
  dsimp only [lkCps]
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv he ?_; dsimp only
  cases eE with
  | lit l =>
    have h9 : BitVec.ofNat 32 (lkExprTag (LkExpr.lit l)) = 9#32 := rfl
    rw [h9, ite_eq_left rfl]
    rcases he with ⟨lp, hc, hl⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    cases l with
    | strVal _ =>
      rcases hl with ⟨_, hlc, _⟩
      refine liveCtor_objTag hinv hlc (by decide) ?_; dsimp only
      rw [ite_eq_right (by decide)]
      exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
        fun h => absurd rfl h
    | natVal n =>
      rcases hl with ⟨np, hlc, hn⟩
      refine liveCtor_objTag hinv hlc (by decide) ?_; dsimp only; rw [ite_eq_left rfl]
      refine liveCtor_ctorGetSpec hinv hlc (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      by_cases hv1 : np = 1#64
      · rw [ite_eq_left hv1]
        exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
          fun h => absurd rfl h
      · rw [ite_eq_right hv1]
        refine msReach_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
          fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
        let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
        have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
        have hnNb := liveNatIn_to_natsBound hSub.2.1 hn
        have hnSubNb : limbLenNat (n - 1) < lkMaxMpzLimbs :=
          Nat.lt_of_le_of_lt (limbLenNat_mono_3c (Nat.sub_le n 1)) hnNb
        have hnR := liveNatIn_mono (lkHeapStrictSub_le hSub) hn
        have h1Live : LiveNatIn H_real 3#64 1 := Or.inl (Or.inl ⟨by decide, rfl⟩)
        refine lkAlg_natSub_twoZoneExt hSt.2.2.2.2.1 hnR h1Live hmTZ
          fun pred H1 m1 hStep _ hm1 => ?_
        obtain ⟨hle1, hSt1, _⟩ := lkAlgHeapInvLe_of_freshMpzStep hSt hStep
        have hBbase1 := lkHeapMpzBoundWfOnReach_of_leOn hSt1.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
          (fun _ h => h) hle1.to_on hSt1.2.2.2.2.1
        dsimp only
        by_cases hp0 : pred = 0#64
        · rw [ite_eq_left hp0]; rw [ite_eq_left hp0] at hSt1
          obtain ⟨H1_sub, hst1, _, hm1Mem⟩ := hRep 0#64 H1 m1 hle1.to_on
            (by rw [ite_eq_left rfl]; exact hSt1) (by rw [ite_eq_left rfl]; exact hBbase1) hm1
          rw [ite_eq_left rfl] at hm1Mem
          exact msReach_setErr0_sameH hm1Mem (by decide) fun m2 hm2 =>
            hQ 0#64 H1_sub m2 hst1 (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
        · rw [ite_eq_right hp0]; rw [ite_eq_right hp0] at hSt1
          have hpredL := (hStep.2 hp0).1
          refine lkAlgLe_lit_mk_nat_3c (X := fun _ _ _ _ => False) hFr hSt1 hpredL hm1
            fun plit H2 m2 hle2 hSt2 hm2 hplit => ?_
          have hle12 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real H2 := by
            have hfp := liveFootprint_reach hSt.2.1 hSt.2.2.2.2.2.2.2
            have hsub := heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle1.to_on
              (fun _ hq => TwoZoneReach.root hq)
            exact hle1.to_on.trans (hle2.anti hsub)
          have hBbase2 := lkHeapMpzBoundWfOnReach_of_leOn hSt2.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
            (fun _ h => h) hle12 hSt2.2.2.2.2.1
          dsimp only
          by_cases hpl0 : plit = 0#64
          · rw [ite_eq_left hpl0]; rw [ite_eq_left hpl0] at hSt2
            obtain ⟨H2_sub, hst2, _, hm2Mem⟩ := hRep 0#64 H2 m2 hle12
              (by rw [ite_eq_left rfl]; exact hSt2) (by rw [ite_eq_left rfl]; exact hBbase2) hm2
            rw [ite_eq_left rfl] at hm2Mem
            exact msReach_setErr0_sameH hm2Mem (by decide) fun m3 hm3 =>
              hQ 0#64 H2_sub m3 hst2 (by rw [ite_eq_left rfl]; exact hm3) fun h => absurd rfl h
          · rw [ite_eq_right hpl0]; rw [ite_eq_right hpl0] at hSt2
            refine lkAlgLe_expr_mk_lit_3c (X := fun _ _ _ _ => False) hFr hSt2 (hplit hpl0).2 hm2
              fun pe H3 m3 hle3 hSt3 hm3 hpe => ?_
            have hle123 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real H3 := by
              have hfp := liveFootprint_reach hSt.2.1 hSt.2.2.2.2.2.2.2
              have hsub := heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle12
                (fun _ hq => TwoZoneReach.root hq)
              exact hle12.trans (hle3.anti hsub)
            have hBbase3 := lkHeapMpzBoundWfOnReach_of_leOn hSt3.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
              (fun _ h => h) hle123 hSt3.2.2.2.2.1
            dsimp only
            by_cases hpe0 : pe = 0#64
            · rw [ite_eq_left hpe0]; rw [ite_eq_left hpe0] at hSt3
              obtain ⟨H3_sub, hst3, _, hm3Mem⟩ := hRep 0#64 H3 m3 hle123
                (by rw [ite_eq_left rfl]; exact hSt3) (by rw [ite_eq_left rfl]; exact hBbase3) hm3
              rw [ite_eq_left rfl] at hm3Mem
              exact msReach_setErr0_sameH hm3Mem (by decide) fun m4 hm4 =>
                hQ 0#64 H3_sub m4 hst3 (by rw [ite_eq_left rfl]; exact hm4) fun h => absurd rfl h
            · rw [ite_eq_right hpe0]
              have hB3 : LkHeapMpzBoundWfOnReach H3
                  (rcSupp (if pe = 0#64 then R_tot0 else rcAdd1 R_tot0 pe)) := by
                rw [ite_eq_right hpe0]
                exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase3
                  (liveExprIn_natsBound_mpzOnReach hSt3.1 hSt3.2.2.2.2.1 (hpe hpe0).2 trivial
                    hnSubNb)
              obtain ⟨H3_sub, hst3, hSub3, hm3Mem⟩ := hRep pe H3 m3 hle123 hSt3 hB3 hm3
              exact hQ pe H3_sub m3 hst3 hm3Mem fun _ =>
                ⟨.lit (.natVal (n - 1)), liveExprIn_of_strictSub_3c hSub3
                  (TwoZoneReach.root (by rw [ite_eq_right hpe0]; exact rcAdd1_self_pos _ pe))
                  (hpe hpe0).2⟩
  | app fnE argE =>
    have h5 : BitVec.ofNat 32 (lkExprTag (LkExpr.app fnE argE)) = 5#32 := rfl
    rw [h5, ite_eq_right (by decide), ite_eq_left rfl]
    rcases he with ⟨fp, ap, hc, hfn, harg⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv hfn ?_; dsimp only
    cases fnE with
    | const nm us =>
      have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
      rw [h4, ite_eq_left rfl]
      rcases hfn with ⟨nmp, usp, hcFn, hnm, _, _⟩
      refine liveCtor_ctorGetSpec hinv hcFn (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      refine lkAlg_liveName_isNatOp hinv hnm fun op _ _ => ?_; dsimp only
      by_cases hop : op = 1#32
      · rw [ite_eq_left hop]
        refine liveCtor_ctorGetSpec hinv hcFn (i := 1) (by simp) (by decide) ?_
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        by_cases hus : (usp &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hus]
          refine liveCtor_ctorGetSpec hinv hc (i := 1) (by simp) (by decide) ?_
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          have hapNe : ap ≠ 0#64 := liveExprIn_ne_zero harg
          refine msReach_lk_inc_spec hm (fun hle h => extMono hle h) (liveExprIn_liveObjAtH harg)
            fun H8 m8 hext8 hm8 =>
            hQ ap H8 m8 (msStep_of_heapExt hext8) (by rw [ite_eq_right hapNe]; exact hm8)
              fun _ => ⟨argE, liveExprIn_mono hext8.1 harg⟩
        · rw [ite_eq_right hus]
          exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
            fun h => absurd rfl h
      · rw [ite_eq_right hop]
        exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
          fun h => absurd rfl h
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      split
      · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)
      · exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
          fun h => absurd rfl h
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    split
    · rename_i h9; dsimp only [lkExprTag] at h9; exact absurd h9 (by decide)
    · split
      · rename_i h5; dsimp only [lkExprTag] at h5; exact absurd h5 (by decide)
      · exact hQ 0#64 H m (msStep_refl cfg.R_env R H) (by rw [ite_eq_left rfl]; exact hm)
          fun h => absurd rfl h

/-- Part 3c (`natLitToCtor_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_natLitToCtor_ok {cfg rawBase extInv Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_nat_lit_to_ctor" [i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, e, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkNatLitToCtorLeSpec) (by mem_extra_idx 30)
  refine msReach_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  have heNb := liveExprIn_to_natsBound hSub.2.1 he
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) he
  refine ⟨cfg.M, H_real, R_tot0, eE, ext, F_rest, hFr, hSt, heR, hmTZ,
    fun r H' m' hle hSt' hm' hres => ?_⟩
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
    (fun _ h => h) hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      obtain ⟨_, _, n, heEq, h0 | hpos⟩ := hres hr0
      · have hNb : LkExprNatsBound (.const (lkStrName2 "Nat" "zero") []) :=
          ⟨trivial, fun _ h => nomatch h⟩
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 h0.2 trivial hNb)
      · have hnNb : limbLenNat (n - 1) < lkMaxMpzLimbs := by
          rcases heEq with rfl | ⟨rfl, _⟩
          · exact Nat.lt_of_le_of_lt (limbLenNat_mono_3c (Nat.sub_le n 1)) heNb
          · exact absurd hpos.1 (Nat.lt_irrefl 0)
        have hNb : LkExprNatsBound
            (.app (.const (lkStrName2 "Nat" "succ") []) (.lit (.natVal (n - 1)))) :=
          ⟨⟨trivial, fun _ h => nomatch h⟩, hnNb⟩
        exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
          (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hpos.2 ⟨trivial, trivial⟩ hNb)
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle hSt' hB' hm'
  refine hQ r H'_sub m' hst hm' fun hr0 => ?_
  obtain ⟨_, _, n, _, h0 | hpos⟩ := hres hr0
  · exact ⟨_, liveExprIn_of_strictSub_3c hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) h0.2⟩
  · exact ⟨_, liveExprIn_of_strictSub_3c hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) hpos.2⟩

/-- Part 3c (`isStrOfList_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_isStrOfList_ok {cfg rawBase extInv Ψ H R A F d k s sE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (hs : LiveExprIn H s sE)
    (hQ : ∀ r, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_is_str_oflist_app" [i64] [i32] (s, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hStrOfList
  have hinv := msReach_to_liveHeapInv hm
  dsimp only [lkIsStrOfListAppSpec, lkCps]
  have hsNe : s ≠ 0#64 := liveExprIn_ne_zero hs
  have hsNs : (s &&& 1#64) = 0#64 := by
    have hns := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hs).2.1
    unfold isTaggedScalar at hns; simpa using hns
  rw [ite_eq_right (by intro h; rcases h with h0 | h1; exact hsNe h0; exact h1 hsNs)]
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv hs ?_; dsimp only
  cases sE with
  | app fnE argE =>
    have h5 : BitVec.ofNat 32 (lkExprTag (LkExpr.app fnE argE)) = 5#32 := rfl
    rw [h5, ite_eq_right (by decide)]
    rcases hs with ⟨fp, _, hc, hfn, _⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    have hfNe : fp ≠ 0#64 := liveExprIn_ne_zero hfn
    have hfNs : (fp &&& 1#64) = 0#64 := by
      have hns := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hfn).2.1
      unfold isTaggedScalar at hns; simpa using hns
    rw [ite_eq_right (by intro h; rcases h with h0 | h1; exact hfNe h0; exact h1 hfNs)]
    refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv hfn ?_; dsimp only
    cases fnE with
    | const nm us =>
      have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
      rw [h4, ite_eq_right (by decide)]
      rcases hfn with ⟨nmp, usp, hcFn, hnm, _, _⟩
      refine liveCtor_ctorGetSpec hinv hcFn (i := 1) (by simp) (by decide) ?_
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      by_cases hus : (usp &&& 1#64) = 0#64
      · rw [ite_eq_left hus]; exact hQ 0#32
      · rw [ite_eq_right hus]
        refine liveCtor_ctorGetSpec hinv hcFn (i := 0) (by simp) (by decide) ?_
        simp only [List.getElem_cons_zero]
        cases nm with
        | anonymous =>
          have hnm1 : nmp = 1#64 := hnm
          subst hnm1; rw [ite_eq_left (by decide)]; exact hQ 0#32
        | str pre bs =>
          rcases hnm with ⟨prep, sp, hcNm, hpre, hbs⟩
          have hnmEv : (nmp &&& 1#64) = 0#64 := by
            have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
          rw [ite_eq_right (by simp [hnmEv])]
          refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
          rw [ite_eq_right (by decide)]
          refine liveCtor_ctorGetSpec hinv hcNm (i := 0) (by simp) (by decide) ?_
          simp only [List.getElem_cons_zero]
          refine ms_liveName_isStr1_ro hinv hpre (by decide) fun isS => ?_; dsimp only
          by_cases hS0 : isS = 0#32
          · rw [ite_eq_left hS0]; exact hQ 0#32
          · rw [ite_eq_right hS0]
            refine liveCtor_ctorGetSpec hinv hcNm (i := 1) (by simp) (by decide) ?_
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            exact ms_liveStr_eqU64Le_ro hinv hbs (by decide) hQ
        | num _ _ =>
          rcases hnm with ⟨_, _, hcNm, _, _⟩
          have hnmEv : (nmp &&& 1#64) = 0#64 := by
            have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
          rw [ite_eq_right (by simp [hnmEv])]
          refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
          rw [ite_eq_left (by decide)]; exact hQ 0#32
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      split
      · exact hQ 0#32
      · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ 0#32
    · rename_i h5; dsimp only [lkExprTag] at h5; exact absurd h5 (by decide)

/-- Part 3c (`strLitToCtor_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_strLitToCtor_ok {cfg rawBase extInv Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r)
        A F d k m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_str_lit_to_ctor" [i64, i64] [i64] (cfg.rt, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkStrLitToCtorLeSpec) (by mem_extra_idx 31)
  refine msReach_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_real ext R_loc F_rest hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) he
  refine ⟨H_real, eE, ext, F_rest, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1, heR, hFr, hmTZ,
    fun r H' m' hFr' hm' hr => ?_⟩
  have hle := lkFreshRcOk_to_heapLe hFr'
  have hEqR : (fun p => R_tot0 p + (if r = 0#64 then [] else [r]).count p) =
      (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r) := by
    funext p; by_cases hr0 : r = 0#64
    · simp [hr0]
    · rw [ite_eq_right hr0, ite_eq_right hr0]; unfold rcAdd1
      by_cases hpr : p = r <;> simp [hpr, Ne.symm]
  have hSt' : LkAlgHeapInvLe cfg.M H' (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r) :=
    hEqR ▸ lkAlgLe_freshRcOk_to_algLe hSt hFr'
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0
    (fun _ h => h) hle.to_on hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      obtain ⟨bs, _, hlive⟩ := hr hr0
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hlive
          (hSt'.2.2.1 r _ hlive).2 (lkStrLitToCtorPure_natsBound bs))
  obtain ⟨H'_sub, hst, hSub', hm'⟩ := hRep r H' m' hle.to_on hSt' hB' hm'
  exact hQ r H'_sub m' hst hm' fun hr0 =>
    let ⟨bs, _, hlive⟩ := hr hr0
    ⟨lkStrLitToCtorPure bs, liveExprIn_of_strictSub_3c hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) hlive⟩

/-- Part 3c (`isEagerReduce_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_isEagerReduce_ok {cfg rawBase extInv Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_eager_reduce" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hIsEager
  have hinv := msReach_to_liveHeapInv hm
  dsimp only [lkTcIsEagerReduceSpec, lkCps]
  obtain ⟨hd, hsp, hhd⟩ := liveExprIn_appSpine hinv he
  refine ⟨hd, (lkExprAppDecomp eE).2.length, hsp, ?_⟩; dsimp only
  by_cases hn2 : BitVec.ofNat 64 (lkExprAppDecomp eE).2.length ≠ 2#64
  · rw [ite_eq_left hn2]; exact hQ 0#32
  · rw [ite_eq_right hn2]
    refine ⟨hd, (lkExprAppDecomp eE).2.length, hsp, ?_⟩
    refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv hhd ?_; dsimp only
    cases hdec : (lkExprAppDecomp eE).1 with
    | const nm us =>
      rw [hdec] at hhd
      have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
      rw [h4, ite_eq_right (by decide)]
      rcases hhd with ⟨nmp, _, hcFn, hnm, _, _⟩
      refine liveCtor_ctorGetSpec hinv hcFn (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      cases nm with
      | anonymous =>
        have hnm1 : nmp = 1#64 := hnm; subst hnm1; rw [ite_eq_left (by decide)]; exact hQ 0#32
      | str pre bs =>
        rcases hnm with ⟨prep, sp, hcNm, _, hbs⟩
        have hnmEv : (nmp &&& 1#64) = 0#64 := by
          have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
        rw [ite_eq_right (by simp [hnmEv])]
        refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
        rw [ite_eq_right (by decide)]
        refine liveCtor_ctorGetSpec hinv hcNm (i := 0) (by simp) (by decide) ?_
        simp only [List.getElem_cons_zero]
        by_cases hpre0 : (prep &&& 1#64) = 0#64
        · rw [ite_eq_left hpre0]; exact hQ 0#32
        · rw [ite_eq_right hpre0]
          refine liveCtor_ctorGetSpec hinv hcNm (i := 1) (by simp) (by decide) ?_
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          exact ms_liveStr_eqU64Le_ro hinv hbs (by decide) hQ
      | num _ _ =>
        rcases hnm with ⟨_, _, hcNm, _, _⟩
        have hnmEv : (nmp &&& 1#64) = 0#64 := by
          have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
        rw [ite_eq_right (by simp [hnmEv])]
        refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
        rw [ite_eq_left (by decide)]; exact hQ 0#32
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      split
      · exact hQ 0#32
      · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)

/-- Part 3c (`isBoolTrue_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_isBoolTrue_ok {cfg rawBase extInv Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_bool_true" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hBoolT
  have hinv := msReach_to_liveHeapInv hm
  dsimp only [lkTcIsBoolTrueSpec, lkCps]
  refine UnivTcDefEqDeltaWpBase.liveExprIn_lkObjTagSpec hinv he ?_; dsimp only
  cases eE with
  | const nm us =>
    have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide)]
    rcases he with ⟨nmp, _, hc, hnm, _, _⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    cases nm with
    | anonymous =>
      have hnm1 : nmp = 1#64 := hnm; subst hnm1; rw [ite_eq_left (by decide)]; exact hQ 0#32
    | str pre bs =>
      rcases hnm with ⟨prep, sp, hcNm, hpre, hbs⟩
      have hnmEv : (nmp &&& 1#64) = 0#64 := by
        have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
      rw [ite_eq_right (by simp [hnmEv])]
      refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
      rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGetSpec hinv hcNm (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      refine ms_liveName_isStr1_ro hinv hpre (by decide) fun isB => ?_; dsimp only
      by_cases hB0 : isB = 0#32
      · rw [ite_eq_left hB0]; exact hQ 0#32
      · rw [ite_eq_right hB0]
        refine liveCtor_ctorGetSpec hinv hcNm (i := 1) (by simp) (by decide) ?_
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact ms_liveStr_eqU64Le_ro hinv hbs (by decide) hQ
    | num _ _ =>
      rcases hnm with ⟨_, _, hcNm, _, _⟩
      have hnmEv : (nmp &&& 1#64) = 0#64 := by
        have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
      rw [ite_eq_right (by simp [hnmEv])]
      refine liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
      rw [ite_eq_left (by decide)]; exact hQ 0#32
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ 0#32
    · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)

/-- Part 3c (`isQuotName_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_isQuotName_ok {cfg rawBase extInv Ψ H R A F d k nm nmN m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ r, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_quot_name" [i64] [i32] (nm, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.2.2.2
  exact lkAlg_isQuotName_live (msReach_to_liveHeapInv hm) hnm fun r _ _ _ => hQ r

/-- Part 3c (`isCtorApp_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_isCtorApp_ok {cfg rawBase extInv Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_constructor_app" [i64, i64] [i32] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.2.2.1
  have hinv := msReach_to_liveHeapInv hm
  have hmpzB := msReach_to_mpzBound hm
  rcases hm with ⟨_, _, mEnv, H_real, _, _, _, _, _, _, _, _, _, _, _, _, _, hmEnv, _, hSub,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  have hTcSt : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆ R0) m := by
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨Fe, hCovM⟩ : ∃ Fe,
      (lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆ Fe) m :=
    ⟨_, sep_mono (P := Eq mEnv) (fun _ h => h ▸ hmEnv.1) (by fperm hmem)⟩
  have hEnv : ∃ Fe', (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆ Fe') m :=
    ⟨Fe, sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem
      (lkEnvLiveMemCov_of_strictSub_3c hSub
        (fun q hq => by unfold rcSupp at hq ⊢; unfold rcFull; dsimp only; omega) h.1)) hCovM⟩
  have hPow : ∀ (cap : BitVec 64) (Rc : Mem 64 → Prop),
      (cell64 (cfg.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
    intro cap Rc hcap hc0
    obtain ⟨mE, mR, huE, hdE, hCov, _⟩ := sep_iff.mp hCovM
    rcases lkEnvLiveMemCov_to_liveMem hCov.1 with ⟨_, es, cE, len, tomb, ver, up, qi, tl, sl,
      _, _, _, _, _, _, hmE⟩
    unfold lkEnvStructMem at hmE
    obtain ⟨Re, hcapE⟩ : ∃ Re, (cell64 (cfg.envP + 8#64) cE ⋆ Re) mE := ⟨_, by fperm hmE⟩
    have hcapM : (cell64 (cfg.envP + 8#64) cE ⋆ (Re ⋆ Eq mR)) m := by
      have h0 := sep_iff.mpr ⟨mE, mR, huE, hdE, hcapE, rfl⟩; fperm h0
    have heq : cap = cE :=
      Option.some.inj ((loadVal_cell64 hcap).symm.trans (loadVal_cell64 hcapM))
    subst heq; exact hCov.2.2 cap Re hcapE hc0
  exact lkAlg_isCtorApp_live hinv hmpzB hTcSt hEnv hPow he fun r _ _ => hQ r

/-- Part 3c (`isDelta_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_isDelta_ok {cfg rawBase extInv Ψ H R A F d k e eE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ ci, (ci ≠ 0#64 → (∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs cfg.R_env R H ci) ∧
      ∃ nm us, lkExprGetAppFn eE = .const nm us) → Q (ci, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_delta" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_isDelta
  exact msReach_isDelta_spec hm he fun ci hci => hQ ci fun hci0 =>
    let ⟨dv, nm, us, hciL, hRci, hfn⟩ := hci hci0
    ⟨⟨.defnInfo dv, hciL, hRci⟩, ⟨nm, us, hfn⟩⟩

/-- Part 3c (`nameEq_ok`) over `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_nameEq_ok {cfg rawBase extInv Ψ H R A F d k a nmA b nmB m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (ha : LiveNameIn H a nmA) (hb : LiveNameIn H b nmB) (hQ : ∀ r, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_name_eq" [i64, i64, i64] [i32] (cfg.pool, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_nameEq
  exact liveNameIn_lkNameEqSpec (msReach_to_liveHeapInv hm) (msReach_to_mpzWf_delta hm) ha hb
    (hQ _)

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 msReach_toProjIdx_ok
#assert_std3 msReach_natSizeInBytes_ok
#assert_std3 msReach_checkNatSize_ok
#assert_std3 msReach_natToU64Sat_ok
#assert_std3 msReach_natBeq_ok
#assert_std3 msReach_exprToNatVal_ok
#assert_std3 msReach_getCountArg_ok
#assert_std3 msReach_nameIsNatOp_ok
#assert_std3 msReach_natSucc_ok
#assert_std3 msReach_reduceNatBinop_strict_all_ok
#assert_std3 msReach_reduceNatBinop_checked_compiled_ok
#assert_std3 msReach_isNatZero_ok
#assert_std3 msReach_isNatSucc_ok
#assert_std3 msReach_natLitToCtor_ok
#assert_std3 msReach_isStrOfList_ok
#assert_std3 msReach_strLitToCtor_ok
#assert_std3 msReach_isEagerReduce_ok
#assert_std3 msReach_isBoolTrue_ok
#assert_std3 msReach_isQuotName_ok
#assert_std3 msReach_isCtorApp_ok
#assert_std3 msReach_isDelta_ok
#assert_std3 msReach_nameEq_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3c
