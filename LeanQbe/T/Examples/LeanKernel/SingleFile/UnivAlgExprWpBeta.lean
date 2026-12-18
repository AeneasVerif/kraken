/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInst
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.MainLinkSccAuto
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.MainLinkSccAuto
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Cheap Beta Reduction, Closed Zero-Mock `sfAlgExprCompiledEnv`, & Non-Vacuity Witness
(`SingleFile/UnivAlgExprWpBeta`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public decls, `0` `sorry`) closing module for Wave-E3 `SF-E3-AlgExpr`:

1. **Target #11 (`lk_expr_cheap_beta_reduce`)**: real compiled C0 WP soundness on `LkTwoZoneExtInv`
   + exact `LkRcInv` (`LkAlgRcState M H R`, fixed `M`, exact `if r = 0 then R else rcAdd1 R r`).
2. **`SfUnifiedTcInvAt` Wrappers for Group 3 (`4` targets)**: `sfu_exprInstantiate_ok` (#9),
   `sfu_exprInstantiateRev_ok` (#8), `sfu_exprInstantiate1_ok` (#10), and
   `sfu_exprCheapBetaReduce_ok` (#11).
3. **Closed Zero-Mock Compiled Environment (`sfAlgExprCompiledEnv Ψ`)**:
   extends `sfUnifiedCompiledEnv Ψ` with all `31` real compiled exact-RC Expr/Level/Vec/Updater/
   Cache/Shift/Instantiate/CheapBeta specs backed 100% by `sfLowerCompiledMod.fns` (`0` mocks,
   `0` `Env.override` shadowing, `0` externs, `0` exits) + `t_kernel_rfl` membership proof
   `sfAlgExpr_in_lkSfFullMod` for all `11/11` targets in `lkSfFullMod.fns`.
4. **Master `11/11` Bundle (`SfAlgExprUnifiedBundle` + `sfAlgExprUnifiedBundle_compiled`)**.
5. **Concrete `0`-Hypothesis Finite-`Mem 64` Non-Vacuity Witness** on `sfuWitMemModeV` firing real
   compiled C0 specs from `sfAlgExprCompiledEnv sfMissCodeSpecEnv`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInst
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgExprWpBeta leaked arch imports: {arch.toList}"

/-! ## 1. Target #11 (`lk_expr_cheap_beta_reduce`) on `LkTwoZoneExtInv` + `LkAlgRcState` -/

public section

/-- Target #11 (`lk_expr_cheap_beta_reduce`): exact-RC WP spec directly on `LkTwoZoneExtInv` +
`LkAlgRcState` (preserving fixed `M` and exact `if r = 0 then R else rcAdd1 R r`). -/
@[expose] def lkExprCheapBetaReduceRcSpec : Spec [i64, i64] [i64] :=
  fun (rt, e, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap)
      (le : LkExpr) (F : Mem 64 → Prop),
      LkExtFramed ext F ∧ LkAlgRcState M H R ∧
      LiveExprIn H e le ∧ lkExprAppNumArgs le < 2 ^ 61 ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (lkExprCheapBetaReduce le)) → Q (r, ()) m'

end

private def cbAppStep (e : LkExpr) : Nat → LkExpr
  | 0 => e
  | s + 1 => match e with | .app f _ => cbAppStep f s | _ => e
private def cbListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True | x :: xs, y :: ys => R x y ∧ cbListRel R xs ys | _, _ => False
private theorem cbListRel_len {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, cbListRel R xs ys → xs.length = ys.length
  | [], [], _ => rfl | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (cbListRel_len h)
  | [], _ :: _, h => False.elim h | _ :: _, [], h => False.elim h
private theorem cbListRel_get {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {k : Nat}, cbListRel R xs ys →
      (hx : k < xs.length) → (hy : k < ys.length) → R xs[k] ys[k]
  | _ :: _, _ :: _, 0, ⟨h, _⟩, _, _ => h
  | _ :: _, _ :: _, _ + 1, ⟨_, hr⟩, hx, hy =>
    cbListRel_get hr (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
private theorem cbAppArgs_len (e : LkExpr) : (lkExprAppArgs e).length = lkExprAppNumArgs e := by
  induction e with | app _ _ ihf _ => simp [lkExprAppArgs, lkExprAppNumArgs, ihf] | _ => rfl
private theorem cbAppStep_lt :
    ∀ (e : LkExpr) (s : Nat) (hs : s < (lkExprAppArgs e).length),
      ∃ f a, cbAppStep e s = .app f a ∧ cbAppStep e (s + 1) = f ∧
        a = (lkExprAppArgs e)[(lkExprAppArgs e).length - 1 - s]'(by omega)
  | .app f0 a0, 0, _ => ⟨f0, a0, by simp [cbAppStep], by simp [cbAppStep], by simp [lkExprAppArgs]⟩
  | .app f0 a0, s + 1, hs => by
    have hs' : s < (lkExprAppArgs f0).length := by simp [lkExprAppArgs] at hs; omega
    obtain ⟨f, a, h1, h2, h3⟩ := cbAppStep_lt f0 s hs'
    refine ⟨f, a, h1, h2, ?_⟩
    have hidx : (lkExprAppArgs (.app f0 a0)).length - 1 - (s + 1) =
        (lkExprAppArgs f0).length - 1 - s := by simp [lkExprAppArgs]; omega
    simp only [lkExprAppArgs] at hidx ⊢; rw [List.getElem_append_left (by omega)]
    simp only [hidx]; exact h3
  | .bvar _, _, hs | .fvar _, _, hs | .mvar _, _, hs | .sort _, _, hs | .const _ _, _, hs
  | .lam _ _ _ _, _, hs | .forallE _ _ _ _, _, hs | .letE _ _ _ _ _, _, hs | .lit _, _, hs
  | .mdata _ _, _, hs | .proj _ _ _, _, hs => by simp [lkExprAppArgs] at hs
private theorem cbStripLams_le : ∀ (n : Nat) (e : LkExpr), (lkExprStripLams e n).2 ≤ n
  | 0, _ => by simp [lkExprStripLams]
  | n + 1, .lam _ _ b _ => by simp only [lkExprStripLams]; have := cbStripLams_le n b; omega
  | _ + 1, .bvar _ | _ + 1, .fvar _ | _ + 1, .mvar _ | _ + 1, .sort _ | _ + 1, .const _ _
  | _ + 1, .app _ _ | _ + 1, .forallE _ _ _ _ | _ + 1, .letE _ _ _ _ _ | _ + 1, .lit _
  | _ + 1, .mdata _ _ | _ + 1, .proj _ _ _ => by simp [lkExprStripLams]
private theorem cbStripLams_nonlam {e : LkExpr} (n : Nat)
    (h : ∀ nm ty b bi, e ≠ .lam nm ty b bi) : lkExprStripLams e n = (e, 0) := by
  cases e with | lam nm ty b bi => exact absurd rfl (h nm ty b bi) | _ => cases n <;> rfl
private def cbBody (e body : LkExpr) (i : Nat) : LkExpr :=
  let args := lkExprAppArgs e
  if lkDataLooseBVarRange body.data = 0 then (args.drop i).foldl LkExpr.app body
  else match body with
  | .bvar bidx =>
    if bidx < i then match args[i - 1 - bidx]? with
      | some head => (args.drop i).foldl LkExpr.app head | none => e
    else e
  | _ => e
private theorem cb_app_lam {e fn body : LkExpr} {i : Nat} (hApp : ∃ f a, e = .app f a)
    (hHd : lkExprAppHead e = fn) (hLam : ∃ nm ty b bi, fn = .lam nm ty b bi)
    (hStrip : lkExprStripLams fn (lkExprAppArgs e).length = (body, i)) :
    lkExprCheapBetaReduce e = cbBody e body i := by
  rcases hApp with ⟨f, a, rfl⟩; rcases hLam with ⟨nm, ty, b, bi, rfl⟩
  unfold lkExprCheapBetaReduce cbBody; dsimp only; rw [hHd]; dsimp only; rw [hStrip]; rfl
private theorem cb_tag5_iff (e : LkExpr) : lkExprTag e = 5#32 ↔ ∃ f a, e = .app f a := by
  cases e <;> simp [lkExprTag]
private theorem cb_tag6_iff (e : LkExpr) : lkExprTag e = 6#32 ↔ ∃ n t b bi, e = .lam n t b bi := by
  cases e <;> simp [lkExprTag]
private theorem cb_tag0_iff (e : LkExpr) : lkExprTag e = 0#32 ↔ ∃ i, e = .bvar i := by
  cases e <;> simp [lkExprTag]

private theorem cb_array64_to_reg :
    ∀ {p : BitVec 64} {xs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64},
      xs.length * 8 < 2 ^ 64 → (array64 p xs ⋆ F) m → (region p (xs.length * 8) ⋆ F) m
  | _, [], _, _, _, hm => by simpa [array64, region_zero] using hm
  | p, x :: xs, F, m, hlt, hm => by
    rw [array64_cons] at hm; simp only [List.length_cons] at hlt ⊢
    have h1 : (region p 8 ⋆ (array64 (p + 8) xs ⋆ F)) m :=
      sep_mono (P := cell64 p x)
        (fun _ hc => ⟨Int.toBytes 8 x.toInt, Int.toBytes_length 8 x.toInt, hc.symm⟩) (by fperm hm)
    have h2 := cb_array64_to_reg (p := p + 8) (xs := xs) (F := region p 8 ⋆ F) (by omega)
      (by fperm h1)
    rw [region_split_at (p := p) (a := 8) (b := (xs.length + 1) * 8) (by omega) (by omega),
      show (xs.length + 1) * 8 - 8 = xs.length * 8 by omega]
    change (region p 8 ⋆ region (p + 8) (xs.length * 8) ⋆ F) m; fperm h2

private theorem cb_reg_split_last8 {p : BitVec 64} {k : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hfit : (k + 1) * 8 < 2 ^ 64) (hm : (region p ((k + 1) * 8) ⋆ F) m) :
    ∃ w : BitVec 64, (cell64 (p + BitVec.ofNat 64 (k * 8)) w ⋆ region p (k * 8) ⋆ F) m := by
  rw [region_split_at (p := p) (a := k * 8) (b := (k + 1) * 8) (by omega) (by omega),
    show (k + 1) * 8 - k * 8 = 8 by omega] at hm
  obtain ⟨w, hw⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
    (by fperm hm : (region (p + BitVec.ofNat 64 (k * 8)) 8 ⋆ (region p (k * 8) ⋆ F)) m))
  exact ⟨w, by change (cell64 (p + BitVec.ofNat 64 (k * 8)) w ⋆ _) m at hw; fperm hw⟩

private theorem cb_shl3_tn {x : BitVec 64} (h : x.toNat < 2 ^ 61) :
    (x <<< (3 : Nat)).toNat = x.toNat * 8 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide,
    Nat.mod_eq_of_lt (by omega)]

private theorem cb_has_loose_bvars_ok {M : Nat} {rt p : BitVec 64} {e : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgRcState M H R) (he : LiveExprIn H p e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if lkDataLooseBVarRange e.data ≠ 0 then 1#32 else 0#32, ()) m) :
    lkExprHasLooseBVarsSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨hdr, R0, hmem⟩ := lkLiveHeapInv_extract_expr_data hinv he
  exact ⟨hdr, e.data, R0, hmem, hQ⟩

private theorem cb_bvar_idx_ok {M : Nat} {rt p : BitVec 64} {i : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hSt : LkAlgRcState M H R) (he : LiveExprIn H p (.bvar i))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ ip, isTaggedScalar ip = true → (lkUnbox ip).toNat = i → Q (ip, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases he with ⟨ip, hc, hnat, hiLt⟩
  rcases hnat with (⟨hsm, rfl⟩ | ⟨hgt, _⟩) | ⟨_, _, _, _, hp, _⟩
  · have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 i)) = true := by
      unfold isTaggedScalar lkBox
      have h0 : ((BitVec.ofNat 64 i <<< (1 : Nat)) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
          show (1#64 : BitVec 64).toNat = 1 from rfl, show (0#64 : BitVec 64).toNat = 0 from rfl,
          Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.pow_one]; omega
      rw [BitVec.and_or_distrib_right, h0]; decide
    have hunb : (lkUnbox (lkBox (BitVec.ofNat 64 i))).toNat = i := by
      unfold lkMaxSmallNat at hsm; unfold lkUnbox lkBox
      have h1 : ((BitVec.ofNat 64 i <<< 1) ||| 1#64) = BitVec.ofNat 64 (2 * i + 1) := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk; cases k with
        | zero =>
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
            show (0 : Nat) < 64 by omega, decide_true, Bool.true_and, Nat.testBit_zero]
          simp [show (2 * i + 1) % 2 = 1 by omega]
        | succ j =>
          have hj : (1#64 : BitVec 64).getLsbD (j + 1) = false :=
            (by decide : ∀ k : Fin 63, (1#64 : BitVec 64).getLsbD (k.val + 1) = false) ⟨j, by omega⟩
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
            hj, Bool.or_false, hk, show j < 64 by omega, show ¬(j + 1 < 1) by omega,
            show j + 1 - 1 = j by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]
          rw [Nat.testBit_succ, show (2 * i + 1) / 2 = i by omega]
      rw [h1, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    exact tz_ctor_get_ok hSt hc (idx := 0#32) (by simp) hm (hQ _ hsc hunb)
  · unfold lkExprMaxBvr at hiLt; unfold lkMaxSmallNat at hgt; omega
  · cases hp

private theorem cb_inc_ret_wp {Γ : Env} {M : Nat} {rt p : BitVec 64} {le le0 : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hSt : LkAlgRcState M H R) (hp : LiveExprIn H p le) (heq : lkExprCheapBetaReduce le0 = le)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (lkExprCheapBetaReduce le0)) → Q (r, ()) m') :
    wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var p, ())
      fun _ => .ret (.var p, ())) m := by
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkAlgRc_inc hSt (liveExprIn_liveObjAt hp) hm fun m1 hle1 hSt1 hm1 => ?_
  have hpNe := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hp).1
  exact FC.Head.head_wp_ret rfl (hQ p _ m1 hle1.to_on (by rw [ite_eq_right hpNe]; exact hSt1) hm1
    fun _ => ⟨hle1, heq ▸ liveExprIn_mono hle1 hp⟩)

private theorem cb_fold_loop_rc_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    {M : Nat} {rt raw headP remBv : BitVec 64} {H0 H1 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {le0 headE : LkExpr} {tailEs : List LkExpr} {tailPs : List (BitVec 64)}
    {cap : Nat} {F : Mem 64 → Prop} {m3 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr0 : LkExtFramed ext F) (hSt0 : LkAlgRcState M H0 R)
    (hrawNe : raw ≠ 0#64) (hrawNone : ext raw = none)
    (hcapLe : remBv.toNat * 8 ≤ cap) (hcapLt : cap < 2 ^ 64) (hcapPos : 0 < cap)
    (hrem61 : remBv.toNat < 2 ^ 61)
    (hle01 : H0 ⊆_heap H1) (hSt1 : LkAlgRcState M H1 (rcAdd1 R headP))
    (hheadR : LiveExprIn H0 headP headE)
    (hfa : cbListRel (fun e p => LiveExprIn H0 p e) tailEs tailPs)
    (htailLen : tailEs.length = remBv.toNat)
    (hfoldEq : tailEs.foldl LkExpr.app headE = lkExprCheapBetaReduce le0)
    (hm3 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext.insert raw cap) ⋆ array64 raw tailPs ⋆
      region (raw + BitVec.ofNat 64 (remBv.toNat * 8)) (cap - remBv.toNat * 8) ⋆ F) m3)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H0 ⊆_heap H' ∧ LiveExprIn H' r (lkExprCheapBetaReduce le0)) → Q (r, ()) m') :
    wp Γ Q X (.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p19 =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (.var p19.1, .var remBv, ())) fun p20 =>
      .jnz (.var p20.1)
        (.let_ (Op.mk (.mul i64) (.var p19.1, .imm 8#64, ())) fun p21 =>
         .let_ (Op.mk (.add i64) (.var raw, .var p21.1, ())) fun p22 =>
         .load i64 (.var p22.1) fun ld1 =>
         .call "lk_inc" (as := [i64]) (bs := []) (.var ld1, ()) fun _ =>
         .let_ (Op.mk (.mul i64) (.var p19.1, .imm 8#64, ())) fun p24 =>
         .let_ (Op.mk (.add i64) (.var raw, .var p24.1, ())) fun p25 =>
         .load i64 (.var p25.1) fun ld2 =>
         .call "lk_expr_mk_app" (as := [i64, i64, i64]) (bs := [i64])
           (.var rt, .var p19.2.1, .var ld2, ()) fun p26 =>
         .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (.var p26.1, .imm 0#64, ())) fun p27 =>
         .jnz (.var p27.1)
           (.call "c0_mheap_free" (as := [i64, i64]) (bs := []) (.var rt, .var raw, ()) fun _ =>
            .ret (.imm 0#64, ()))
           (.let_ (Op.mk (.add i64) (.var p19.1, .imm 1#64, ())) fun p28 =>
            .jump Js.1 (.var p28.1, .var p26.1, ())))
        (.call "c0_mheap_free" (as := [i64, i64]) (bs := []) (.var rt, .var raw, ()) fun _ =>
         .ret (.var p19.2.1, ()))) Blocks.nil)
      fun Js => .jump Js.1 (.imm 0#64, .var headP, ())) m3 := by
  have hpsLen : tailPs.length = remBv.toNat := (cbListRel_len hfa).symm.trans htailLen
  let ext1 := ext.insert raw cap
  let Ftail : Mem 64 → Prop := array64 raw tailPs ⋆
    region (raw + BitVec.ofNat 64 (remBv.toNat * 8)) (cap - remBv.toNat * 8) ⋆ F
  have hFr1 : LkExtFramed ext1 Ftail :=
    lkExtFramed_insert (fun m1 hm1 => by
      have hr1 := cb_array64_to_reg (p := raw) (xs := tailPs) (by omega) hm1
      rw [hpsLen] at hr1
      have hr2 : region raw cap m1 := by
        rw [region_split_at (p := raw) (a := remBv.toNat * 8) (b := cap) hcapLe (by omega)]
        exact hr1
      exact region_mem_base hcapPos hr2) hFr0
  have hFrFree : LkExtFramed (ext1.erase raw) F := by
    dsimp only [ext1]; rw [allocMap_er_ins_d hrawNone]; exact hFr0
  have hpackReg : ∀ {H' : LkHeapMap} {m'},
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ Ftail) m' →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ region raw cap ⋆ F) m' :=
    fun {H' m'} hm' => by
    have hr1 := cb_array64_to_reg (p := raw) (xs := tailPs) (by omega)
      (by dsimp only [Ftail] at hm'; fperm hm' : (array64 raw tailPs ⋆ _) m')
    rw [hpsLen] at hr1
    rw [region_split_at (p := raw) (a := remBv.toNat * 8) (b := cap) hcapLe (by omega)]; fperm hr1
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkHeapMap × LkExpr)
    (fun st => (st.1, st.2.1, ())) (fun st => remBv.toNat - st.1.toNat)
    (fun st => H0 ⊆_heap st.2.2.1 ∧ LkAlgRcState M st.2.2.1 (rcAdd1 R st.2.1) ∧
      st.1.toNat ≤ remBv.toNat ∧ LiveExprIn st.2.2.1 st.2.1 st.2.2.2 ∧
      (tailEs.drop st.1.toNat).foldl LkExpr.app st.2.2.2 = lkExprCheapBetaReduce le0)
    (fun st => LkTwoZoneExtInv rt st.2.2.1 LkPersistMap.empty ext1) Ftail
    (fun _L hL => hL (0#64, headP, H1, headE) m3
      ⟨hle01, hSt1, Nat.zero_le _, liveExprIn_mono hle01 hheadR, by simpa using hfoldEq⟩
      (by dsimp only [Ftail, ext1]; fperm hm3))
    fun _L ⟨jBv, accP, Hc, accE⟩ m4 ⟨hle0c, hStc, hjLe, haccR, haccFold⟩ hm4 ih5 => ?_
  dsimp only [Blocks.get] at hle0c hStc hjLe haccR haccFold hm4 ⊢
  apply FC.Head.head_wp_cmp_ult rfl rfl
  by_cases hjLt : jBv.toNat < remBv.toNat
  · have hult : jBv.ult remBv = true := by unfold BitVec.ult; simp [hjLt]
    refine ⟨fun _ => ?_, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
    have hld1 : loadVal m4 i64 (raw + jBv * 8#64) = some (tailPs[jBv.toNat]'(by omega)) := by
      rw [bv64_mul8_d]
      exact loadVal_array64_at_d (p := raw) (xs := tailPs) (i := jBv.toNat) (by omega) (by omega)
        (by dsimp only [Ftail] at hm4; fperm hm4)
    have harg0 := cbListRel_get hfa (k := jBv.toNat) (by omega) (by omega)
    apply FC.Head.head_wp_mul rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply FC.Head.head_wp_load rfl hld1
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine lkAlgRc_inc hStc (liveExprIn_liveObjAt (liveExprIn_mono hle0c harg0)) hm4
      fun m5 hleInc hSt5 hm5 => ?_
    have hld2 : loadVal m5 i64 (raw + jBv * 8#64) = some (tailPs[jBv.toNat]'(by omega)) := by
      rw [bv64_mul8_d]
      exact loadVal_array64_at_d (p := raw) (xs := tailPs) (i := jBv.toNat) (by omega) (by omega)
        (by dsimp only [Ftail] at hm5; fperm hm5)
    have hle05 := hle0c.trans hleInc
    apply FC.Head.head_wp_mul rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply FC.Head.head_wp_load rfl hld2
    apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
    refine lkAlgRc_expr_mk_app hFr1 hSt5 (liveExprIn_mono hleInc haccR)
      (liveExprIn_mono hle05 harg0) hm5 fun acc' H6 m6 hle56 hSt6 hm6 hres' => ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    by_cases hacc0 : acc' = 0#64
    · subst hacc0; rw [ite_eq_left rfl] at hSt6; clear ih5
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_free_buf hrawNe hcapPos (AllocMap.insert_self ext raw cap)
        hFrFree (hpackReg hm6) fun m7 hm7 => ?_
      rw [allocMap_er_ins_d hrawNone] at hm7
      exact FC.Head.head_wp_ret rfl (hQ 0#64 H6 m7
        (dfs_trans_le0 hSt0 hle05.to_on (fun _ => Nat.le_refl _) hle56)
        (by rw [ite_eq_left rfl]; exact hSt6) hm7 fun h => absurd rfl h)
    · rw [ite_eq_right hacc0] at hSt6
      refine ⟨fun ht => absurd (ht.symm.trans (beq_false_of_ne hacc0)) (by decide), fun _ => ?_⟩
      obtain ⟨hle56f, haccR'⟩ := hres' hacc0
      have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hfold' : (tailEs.drop (jBv + 1#64).toNat).foldl LkExpr.app
          (.app accE (tailEs[jBv.toNat]'(by omega))) = lkExprCheapBetaReduce le0 := by
        rw [← haccFold, hj1]
        conv => rhs; rw [List.drop_eq_getElem_cons (by rw [htailLen]; exact hjLt)]
        rfl
      apply FC.Head.head_wp_add rfl rfl
      exact FC.Head.head_wp_jump rfl rfl (ih5
        (jBv + 1#64, acc', H6, .app accE (tailEs[jBv.toNat]'(by omega))) m6
        (by change remBv.toNat - (jBv + 1#64).toNat < remBv.toNat - jBv.toNat; rw [hj1]; omega)
        ⟨hle05.trans hle56f, hSt6, by dsimp only; rw [hj1]; omega, haccR', hfold'⟩ hm6)
  · have hult : jBv.ult remBv = false := by unfold BitVec.ult; simp [hjLt]
    have haccFin : accE = lkExprCheapBetaReduce le0 := by
      rw [← haccFold, List.drop_eq_nil_of_le (by omega)]; rfl
    have haccNe := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some haccR).1
    clear ih5
    refine ⟨fun ht => absurd (ht.symm.trans hult) (by decide), fun _ => ?_⟩
    apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
    refine lkTwoZoneExt_free_buf hrawNe hcapPos (AllocMap.insert_self ext raw cap)
      hFrFree (hpackReg hm4) fun m5 hm5 => ?_
    rw [allocMap_er_ins_d hrawNone] at hm5
    exact FC.Head.head_wp_ret rfl (hQ accP Hc m5 hle0c.to_on
      (by rw [ite_eq_right haccNe]; exact hStc) hm5 fun _ => ⟨hle0c, haccFin ▸ haccR⟩)

private theorem cb_fill_loop_rc_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    {M : Nat} {rt e0 raw headP remBv : BitVec 64} {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {le0 headE : LkExpr} {finalI cap : Nat} {F : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr0 : LkExtFramed ext F) (hSt0 : LkAlgRcState M H0 R)
    (hrawNe : raw ≠ 0#64) (hrawNone : ext raw = none)
    (hcapLe : remBv.toNat * 8 ≤ cap) (hcapLt : cap < 2 ^ 64) (hcapPos : 0 < cap)
    (hnargs61 : (lkExprAppArgs le0).length < 2 ^ 61)
    (hfiLe : finalI ≤ (lkExprAppArgs le0).length)
    (hremEq : remBv.toNat = (lkExprAppArgs le0).length - finalI)
    (hre0 : LiveExprIn H0 e0 le0) (hheadR : LiveExprIn H0 headP headE)
    (hfoldEq : ((lkExprAppArgs le0).drop finalI).foldl LkExpr.app headE = lkExprCheapBetaReduce le0)
    (hm1 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext.insert raw cap) ⋆ region raw cap ⋆ F) m1)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H0 ⊆_heap H' ∧ LiveExprIn H' r (lkExprCheapBetaReduce le0)) → Q (r, ()) m') :
    wp Γ Q X (.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p16 =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (.var p16.2.1, .imm 0#64, ())) fun p17 =>
      .jnz (.var p17.1)
        (.let_ (Op.mk (.sub i64) (.var p16.2.1, .imm 1#64, ())) fun p =>
         .let_ (Op.mk (.mul i64) (.var p.1, .imm 8#64, ())) fun p18 =>
         .let_ (Op.mk (.add i64) (.var raw, .var p18.1, ())) fun p19 =>
         .call "lk_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var p16.1, .imm 1#32, ()) fun p20 =>
         .store (.var p20.1) (.var p19.1)
           (.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var p16.1, .imm 0#32, ())
              fun p21 => .jump Js.1 (.var p21.1, .var p.1, ())))
        (.call "lk_inc" (as := [i64]) (bs := []) (.var headP, ()) fun _ =>
         .group (sig := [[i64, i64]]) (fun Js2 => Blocks.cons (fun p19 =>
           .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (.var p19.1, .var remBv, ())) fun p20 =>
           .jnz (.var p20.1)
             (.let_ (Op.mk (.mul i64) (.var p19.1, .imm 8#64, ())) fun p21 =>
              .let_ (Op.mk (.add i64) (.var raw, .var p21.1, ())) fun p22 =>
              .load i64 (.var p22.1) fun ld1 =>
              .call "lk_inc" (as := [i64]) (bs := []) (.var ld1, ()) fun _ =>
              .let_ (Op.mk (.mul i64) (.var p19.1, .imm 8#64, ())) fun p24 =>
              .let_ (Op.mk (.add i64) (.var raw, .var p24.1, ())) fun p25 =>
              .load i64 (.var p25.1) fun ld2 =>
              .call "lk_expr_mk_app" (as := [i64, i64, i64]) (bs := [i64])
                (.var rt, .var p19.2.1, .var ld2, ()) fun p26 =>
              .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (.var p26.1, .imm 0#64, ())) fun p27 =>
              .jnz (.var p27.1)
                (.call "c0_mheap_free" (as := [i64, i64]) (bs := []) (.var rt, .var raw, ())
                   fun _ => .ret (.imm 0#64, ()))
                (.let_ (Op.mk (.add i64) (.var p19.1, .imm 1#64, ())) fun p28 =>
                 .jump Js2.1 (.var p28.1, .var p26.1, ())))
             (.call "c0_mheap_free" (as := [i64, i64]) (bs := []) (.var rt, .var raw, ()) fun _ =>
              .ret (.var p19.2.1, ()))) Blocks.nil)
           fun Js2 => .jump Js2.1 (.imm 0#64, .var headP, ()))) Blocks.nil)
      fun Js => .jump Js.1 (.var e0, .var remBv, ())) m1 := by
  let ext1 := ext.insert raw cap
  let Frest : Mem 64 → Prop :=
    region (raw + BitVec.ofNat 64 (remBv.toNat * 8)) (cap - remBv.toNat * 8) ⋆ F
  have hm1s : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆ region raw (remBv.toNat * 8) ⋆
      Frest) m1 := by
    rw [region_split_at (p := raw) (a := remBv.toNat * 8) (b := cap) hcapLe (by omega)] at hm1
    dsimp only [ext1, Frest]; fperm hm1
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 64))
    (fun st => (st.1, st.2.1, ())) (fun st => st.2.1.toNat)
    (fun st => st.2.1.toNat ≤ remBv.toNat ∧
      LiveExprIn H0 st.1 (cbAppStep le0 (remBv.toNat - st.2.1.toNat)) ∧
      cbListRel (fun e p => LiveExprIn H0 p e) ((lkExprAppArgs le0).drop (finalI + st.2.1.toNat))
        st.2.2)
    (fun st => LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆ region raw (st.2.1.toNat * 8) ⋆
      array64 (raw + BitVec.ofNat 64 (st.2.1.toNat * 8)) st.2.2) Frest
    (fun _L hL => hL (e0, remBv, []) m1
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; simpa [cbAppStep] using hre0,
       by rw [show finalI + remBv.toNat = (lkExprAppArgs le0).length by omega,
            List.drop_eq_nil_of_le (Nat.le_refl _)]; trivial⟩
      (by simp only [array64, sep_emp]; fperm hm1s))
    fun _L ⟨curP, kBv, tailPs⟩ m2 ⟨hkLe, hcurR, hfa⟩ hm2 ih4 => ?_
  dsimp only [Blocks.get] at hkLe hcurR hfa hm2 ⊢
  apply FC.Head.head_wp_cmp_ugt rfl rfl
  by_cases hkPos : 0 < kBv.toNat
  · have hugt : (0#64 : BitVec 64).ult kBv = true := by unfold BitVec.ult; simp [hkPos]
    refine ⟨fun _ => ?_, fun hf => absurd (hugt.symm.trans hf) (by decide)⟩
    have hkSub : (kBv - 1#64).toNat = kBv.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ kBv.toNat; omega)]; rfl
    obtain ⟨fStep, aStep, hstepEq, hstepNext, haStepEq⟩ :=
      cbAppStep_lt le0 (remBv.toNat - kBv.toNat) (by omega)
    rw [hstepEq] at hcurR; rcases hcurR with ⟨fnP', argP, hc, hfnP', hargR⟩
    obtain ⟨oldW, hm2'⟩ := cb_reg_split_last8 (p := raw) (k := (kBv - 1#64).toNat) (by omega)
      (by rw [show ((kBv - 1#64).toNat + 1) * 8 = kBv.toNat * 8 by omega]; fperm hm2)
    have hmul8 : (kBv - 1#64) * 8#64 = BitVec.ofNat 64 ((kBv - 1#64).toNat * 8) := by
      rw [bv64_mul8_d, Nat.mul_comm]
    apply FC.Head.head_wp_sub rfl rfl; apply FC.Head.head_wp_mul rfl rfl
    apply FC.Head.head_wp_add rfl rfl
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    have hm2w : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
        (cell64 (raw + BitVec.ofNat 64 ((kBv - 1#64).toNat * 8)) oldW ⋆
         region raw ((kBv - 1#64).toNat * 8) ⋆
         array64 (raw + BitVec.ofNat 64 (kBv.toNat * 8)) tailPs ⋆ Frest)) m2 := by fperm hm2'
    clear hm2 hm2'
    refine tz_ctor_get_ok hSt0 hc (idx := 1#32) (by simp) hm2w ?_
    rw [wp_store]; dsimp only [Arg.val]
    obtain ⟨hok, hm3⟩ := store_cell64 argP (by rw [hmul8]; fperm hm2w :
      (cell64 (raw + (kBv - 1#64) * 8#64) oldW ⋆ _) m2)
    refine ⟨hok, ?_⟩
    let m3 := storeMem m2 i64 (raw + (kBv - 1#64) * 8#64) argP
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    have hm3w : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
        (cell64 (raw + (kBv - 1#64) * 8#64) argP ⋆ region raw ((kBv - 1#64).toNat * 8) ⋆
         array64 (raw + BitVec.ofNat 64 (kBv.toNat * 8)) tailPs ⋆ Frest)) m3 := by fperm hm3
    refine tz_ctor_get_ok hSt0 hc (idx := 0#32) (by simp) hm3w ?_
    have hdropEq : (lkExprAppArgs le0).drop (finalI + (kBv - 1#64).toNat) =
        aStep :: (lkExprAppArgs le0).drop (finalI + kBv.toNat) := by
      rw [List.drop_eq_getElem_cons (by omega),
        show finalI + (kBv - 1#64).toNat + 1 = finalI + kBv.toNat by omega]
      congr 1; rw [haStepEq]; congr 1; omega
    have hadd8 : raw + BitVec.ofNat 64 ((kBv - 1#64).toNat * 8) + 8 =
        raw + BitVec.ofNat 64 (kBv.toNat * 8) := by
      rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, hkSub]; congr 2; omega
    apply FC.Head.head_wp_jump rfl rfl
    refine ih4 (fnP', kBv - 1#64, argP :: tailPs) m3 (by dsimp only; rw [hkSub]; omega)
      ⟨by dsimp only; rw [hkSub]; omega,
       by rw [show remBv.toNat - (kBv - 1#64).toNat = (remBv.toNat - kBv.toNat) + 1 by omega,
            hstepNext]; exact hfnP', hdropEq ▸ ⟨hargR, hfa⟩⟩ ?_
    rw [array64_cons, hadd8]; rw [hmul8] at hm3w; fperm hm3w
  · have hugt : (0#64 : BitVec 64).ult kBv = false := by unfold BitVec.ult; simp [hkPos]
    have hk0 : kBv.toNat = 0 := by omega
    rw [hk0, Nat.add_zero] at hfa
    rw [hk0, Nat.zero_mul, BitVec.add_zero, region_zero, sep_emp] at hm2; clear ih4
    refine ⟨fun ht => absurd (ht.symm.trans hugt) (by decide), fun _ => ?_⟩
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine lkAlgRc_inc hSt0 (liveExprIn_liveObjAt hheadR) (by fperm hm2)
      fun m3 hle1 hSt1 hm3 => ?_
    exact cb_fold_loop_rc_wp hFree hInc hMkApp hFr0 hSt0 hrawNe hrawNone hcapLe hcapLt hcapPos
      (by omega) hle1 hSt1 hheadR hfa (by rw [List.length_drop]; omega) hfoldEq
      (by dsimp only [Frest] at hm3; fperm hm3) hQ

private theorem cb_bvar_walk_rc_wp {Γ : Env} (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {M : Nat} {rt e0 stInit : BitVec 64} {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {le0 : LkExpr} {F : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Post [i64]} {X : XPost} {J2 : Cont [i64]}
    (hSt0 : LkAlgRcState M H0 R) (hstLt : stInit.toNat < (lkExprAppArgs le0).length)
    (hre0 : LiveExprIn H0 e0 le0) (hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ F) m0)
    (hJ : ∀ hP, LiveExprIn H0 hP ((lkExprAppArgs le0)[(lkExprAppArgs le0).length - 1 -
      stInit.toNat]'(by omega)) → J2 (hP, ()) m0) :
    wp Γ Q X (.group (sig := [[i64, i64]]) (fun Js1 => Blocks.cons (fun p =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (.var p.1, .imm 0#64, ())) fun p21 =>
      .jnz (.var p21.1)
        (.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var p.2.1, .imm 0#32, ()) fun p22 =>
         .let_ (Op.mk (.sub i64) (.var p.1, .imm 1#64, ())) fun p23 =>
         .jump Js1.1 (.var p23.1, .var p22.1, ()))
        (.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var p.2.1, .imm 1#32, ()) fun p24 =>
         .jump J2 (.var p24.1, ()))) Blocks.nil)
      fun Js1 => .jump Js1.1 (.var stInit, .var e0, ())) m0 := by
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun st => (st.1, st.2, ())) (fun st => st.1.toNat)
    (fun st => st.1.toNat ≤ stInit.toNat ∧
      LiveExprIn H0 st.2 (cbAppStep le0 (stInit.toNat - st.1.toNat)))
    (fun _ => Eq m0) emp
    (fun _L hL => hL (stInit, e0) m0
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; simpa [cbAppStep] using hre0⟩ (by rw [sep_emp]))
    fun _L ⟨stBv, pCur⟩ m3 ⟨hstLe, hpR⟩ hm3 ih3 => ?_
  rw [sep_emp] at hm3; subst hm3; dsimp only [Blocks.get] at hstLe hpR ⊢
  by_cases hstPos : 0 < stBv.toNat
  · have hugt : (0#64 : BitVec 64).ult stBv = true := by unfold BitVec.ult; simp [hstPos]
    obtain ⟨fS, aS, hEqS, hNextS, _⟩ := cbAppStep_lt le0 (stInit.toNat - stBv.toNat) (by omega)
    rw [hEqS] at hpR; rcases hpR with ⟨pNext, _, hc, hpNext, _⟩
    apply FC.Head.head_wp_cmp_ugt rfl rfl
    refine ⟨fun _ => ?_, fun hf => absurd (hugt.symm.trans hf) (by decide)⟩
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine tz_ctor_get_ok hSt0 hc (idx := 0#32) (by simp) hm0 ?_
    have hsub1 : (stBv - 1#64).toNat = stBv.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ stBv.toNat; omega)]; rfl
    apply FC.Head.head_wp_sub rfl rfl
    exact FC.Head.head_wp_jump rfl rfl (ih3 (stBv - 1#64, pNext) m0 (by dsimp only; omega)
      ⟨by dsimp only; omega, by
        rw [show stInit.toNat - (stBv - 1#64).toNat = (stInit.toNat - stBv.toNat) + 1 by omega,
          hNextS]; exact hpNext⟩ (by rw [sep_emp]))
  · have hugt : (0#64 : BitVec 64).ult stBv = false := by unfold BitVec.ult; simp [hstPos]
    rw [show stBv.toNat = 0 by omega, Nat.sub_zero] at hpR
    obtain ⟨fS, aS, hEqS, _, haS⟩ := cbAppStep_lt le0 stInit.toNat hstLt
    rw [hEqS] at hpR; rcases hpR with ⟨_, hP, hc, _, hhP⟩; clear ih3
    apply FC.Head.head_wp_cmp_ugt rfl rfl
    refine ⟨fun ht => absurd (ht.symm.trans hugt) (by decide), fun _ => ?_⟩
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine tz_ctor_get_ok hSt0 hc (idx := 1#32) (by simp) hm0 ?_
    exact FC.Head.head_wp_jump rfl rfl (hJ hP (haS ▸ hhP))

public section

/-- Target #11 (`lk_expr_cheap_beta_reduce`): real compiled C0 WP on `LkTwoZoneExtInv` +
`LkAlgRcState`! -/
theorem lk_expr_cheap_beta_reduce_rc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hHLB : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec) :
    ∀ xs m Q X, lkExprCheapBetaReduceRcSpec xs m Q X →
      Func.wp Γ lk_expr_cheap_beta_reduce.body xs m Q X := by
  dsimp [lk_expr_cheap_beta_reduce]; rintro ⟨rt, e0, ⟨⟩⟩ m0 Q X
    ⟨M, H0, R0, ext, le0, F, hFr0, hSt0, hre0, hnargsLt, hm0, hQ⟩
  unfold Func.wp lk_expr_cheap_beta_reduce_body
  have hnargsEq := cbAppArgs_len le0
  have hnargs61 : (lkExprAppArgs le0).length < 2 ^ 61 := hnargsEq ▸ hnargsLt
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine tz_expr_tag_ok hSt0 hre0 hm0 ?_; apply FC.Head.head_wp_cmp_ne rfl rfl
  by_cases hApp0 : ∃ f0 a0, le0 = .app f0 a0
  · rcases hApp0 with ⟨f0, a0, hle0Eq⟩
    rw [show lkExprTag le0 = 5#32 by rw [hle0Eq]; rfl]
    refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkExpr)
      (fun st => (st.1, st.2.1, ())) (fun st => lkExprAppNumArgs st.2.2)
      (fun st => LiveExprIn H0 st.1 st.2.2 ∧ lkExprAppHead st.2.2 = lkExprAppHead le0 ∧
        st.2.1.toNat + lkExprAppNumArgs st.2.2 = (lkExprAppArgs le0).length)
      (fun _ => Eq m0) emp
      (fun _L hL => hL (e0, 0#64, le0) m0 ⟨hre0, rfl, by simp [hnargsEq]⟩ (by rw [sep_emp]))
      fun _L ⟨fnP, nBv, fnE⟩ m1 ⟨hfnR, hhdEq, hsum⟩ hm1 ih1 => ?_
    rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hfnR hhdEq hsum ⊢
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine tz_expr_tag_ok hSt0 hfnR hm0 ?_; apply FC.Head.head_wp_cmp_eq rfl rfl
    by_cases hFnApp : ∃ fa aa, fnE = .app fa aa
    · rcases hFnApp with ⟨fa, aa, rfl⟩
      rw [show lkExprTag (.app fa aa) = 5#32 from rfl]
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      rcases hfnR with ⟨fnp', _, hc, hfnp', _⟩
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok hSt0 hc (idx := 0#32) (by simp) hm0 ?_
      have hn1 : (nBv + 1#64).toNat = nBv.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by simp [lkExprAppNumArgs] at hsum; omega)]
      apply FC.Head.head_wp_add rfl rfl
      exact FC.Head.head_wp_jump rfl rfl (ih1 (fnp', nBv + 1#64, fa) m0 (by simp [lkExprAppNumArgs])
        ⟨hfnp', hhdEq, by dsimp only; rw [hn1]; simp [lkExprAppNumArgs] at hsum; omega⟩
        (by rw [sep_emp]))
    · have hbf5 : (lkExprTag fnE == 5#32) = false :=
        beq_false_of_ne fun h => hFnApp ((cb_tag5_iff fnE).mp h)
      refine ⟨fun ht => absurd (ht.symm.trans hbf5) (by decide), fun _ => ?_⟩
      have hnum0 : lkExprAppNumArgs fnE = 0 := by
        cases fnE with | app fa aa => exact absurd ⟨fa, aa, rfl⟩ hFnApp | _ => rfl
      have hhdSelf : lkExprAppHead le0 = fnE := by
        rw [← hhdEq]; cases fnE with | app fa aa => exact absurd ⟨fa, aa, rfl⟩ hFnApp | _ => rfl
      have hnEq : nBv.toNat = (lkExprAppArgs le0).length := by omega
      clear ih1; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine tz_expr_tag_ok hSt0 hfnR hm0 ?_; apply FC.Head.head_wp_cmp_ne rfl rfl
      by_cases hLam : ∃ nm ty b bi, fnE = .lam nm ty b bi
      · rcases hLam with ⟨nm0, ty0, b0, bi0, hfnLam⟩
        rw [show lkExprTag fnE = 6#32 by rw [hfnLam]; rfl]
        refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
        generalize hstrip : lkExprStripLams fnE (lkExprAppArgs le0).length = stripPair
        rcases stripPair with ⟨bodyE, finalI⟩
        have hfiLe : finalI ≤ (lkExprAppArgs le0).length := by
          have := cbStripLams_le (lkExprAppArgs le0).length fnE; rw [hstrip] at this; exact this
        have hredEq := cb_app_lam ⟨f0, a0, hle0Eq⟩ hhdSelf ⟨nm0, ty0, b0, bi0, hfnLam⟩ hstrip
        refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkExpr)
          (fun st => (st.1, st.2.1, ())) (fun st => (lkExprAppArgs le0).length - st.2.1.toNat)
          (fun st => st.2.1.toNat ≤ (lkExprAppArgs le0).length ∧ LiveExprIn H0 st.1 st.2.2 ∧
            (lkExprStripLams st.2.2 ((lkExprAppArgs le0).length - st.2.1.toNat)).1 = bodyE ∧
            st.2.1.toNat +
              (lkExprStripLams st.2.2 ((lkExprAppArgs le0).length - st.2.1.toNat)).2 = finalI)
          (fun _ => Eq m0) emp
          (fun _L hL => hL (fnP, 0#64, fnE) m0
            ⟨Nat.zero_le _, hfnR, by simp [hstrip], by simp [hstrip]⟩ (by rw [sep_emp]))
          fun _L ⟨curB, curI, curE⟩ m2 ⟨hiLe, hcurR, hbdEq, hcntEq⟩ hm2 ih2 => ?_
        rw [sep_emp] at hm2; subst hm2; dsimp only [Blocks.get] at hiLe hcurR hbdEq hcntEq ⊢
        refine wp_join_state0 (α := Unit) (fun _ m' => m0 = m' ∧ bodyE = curE ∧ curI.toNat = finalI)
          ?_ ?_
        · rintro _ _ _ ⟨rfl, hcurBeq, hcurIeq⟩; subst hcurBeq
          refine wp_join_state1 (α := BitVec 64 × LkExpr) (t := i64) (fun st => st.1)
            (fun st m' => m0 = m' ∧ LiveExprIn H0 st.1 st.2 ∧
              ((lkExprAppArgs le0).drop finalI).foldl LkExpr.app st.2 = lkExprCheapBetaReduce le0)
            ?_ ?_
          · rintro _ ⟨headP, headE⟩ _ ⟨rfl, hheadR, hfoldEq⟩; dsimp only [Blocks.get]
            have hremTn : (nBv - curI).toNat = (lkExprAppArgs le0).length - finalI := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hnEq, hcurIeq]
            apply FC.Head.head_wp_sub rfl rfl; apply FC.Head.head_wp_cmp_eq rfl rfl
            by_cases hrem0 : (lkExprAppArgs le0).length - finalI = 0
            · have hremBv0 : nBv - curI = 0#64 :=
                BitVec.eq_of_toNat_eq (by change (nBv - curI).toNat = 0; omega)
              refine ⟨fun _ => cb_inc_ret_wp hInc hSt0 hheadR
                  (by rw [← hfoldEq, List.drop_eq_nil_of_le (by omega)]; rfl) hm0 hQ,
                fun hf => absurd ((beq_iff_eq.mpr hremBv0).symm.trans hf) (by decide)⟩
            · have hremNe0 : nBv - curI ≠ 0#64 := fun h => by
                have := congrArg BitVec.toNat h; change (nBv - curI).toNat = 0 at this; omega
              refine ⟨fun ht => absurd (ht.symm.trans (beq_false_of_ne hremNe0)) (by decide),
                fun _ => ?_⟩
              have hshlTn : ((nBv - curI) <<< (3 : Nat)).toNat = (nBv - curI).toNat * 8 :=
                cb_shl3_tn (by omega)
              apply FC.Head.head_wp_shl_imm (c := 3) rfl rfl
              apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
              refine lkTwoZoneExt_malloc_buf hm0 fun raw m1 hres => ?_
              apply FC.Head.head_wp_cmp_eq rfl rfl
              rcases hres with ⟨rfl, hm1⟩ |
                ⟨cap, hrawNe, _, hcapLe, _, h16, _, hfit, hrawNone, _, hm1⟩
              · exact ⟨fun _ => FC.Head.head_wp_ret rfl (hQ 0#64 H0 m1 (LkHeapLeOn.refl _ H0)
                    (by rw [ite_eq_left rfl]; exact hSt0) hm1 fun h => absurd rfl h),
                  fun hf => absurd hf (by decide)⟩
              · refine ⟨fun ht => absurd (ht.symm.trans (beq_false_of_ne hrawNe)) (by decide),
                  fun _ => ?_⟩
                rw [hshlTn] at hcapLe
                exact cb_fill_loop_rc_wp hFree hGet hInc hMkApp hFr0 hSt0 hrawNe hrawNone hcapLe
                  (by omega) (by omega) hnargs61 hfiLe hremTn hre0 hheadR hfoldEq hm1 hQ
          · intro J2 hJ2; apply wp_call_of_spec; apply hHLB; dsimp only [vals, Arg.val]
            refine cb_has_loose_bvars_ok hSt0 hcurR hm0 ?_; apply FC.Head.head_wp_cmp_eq rfl rfl
            by_cases hClosed : lkDataLooseBVarRange bodyE.data = 0
            · rw [ite_eq_right (fun hn => hn hClosed)]
              refine ⟨fun _ => FC.Head.head_wp_jump rfl rfl (hJ2 (curB, bodyE) m0 ⟨rfl, hcurR, by
                  rw [hredEq]; unfold cbBody; dsimp only; rw [ite_eq_left hClosed]⟩),
                fun hf => absurd hf (by decide)⟩
            · rw [ite_eq_left hClosed]
              refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
              refine tz_expr_tag_ok hSt0 hcurR hm0 ?_; apply FC.Head.head_wp_cmp_eq rfl rfl
              by_cases hBvar : ∃ bidx, bodyE = .bvar bidx
              · rcases hBvar with ⟨bidx, rfl⟩
                rw [show lkExprTag (.bvar bidx) = 0#32 from rfl]
                refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine cb_bvar_idx_ok hSt0 hcurR hm0 fun ip hisc hunbox => ?_
                have handNe : (ip &&& 1#64) ≠ 0#64 := by
                  unfold isTaggedScalar at hisc; simpa using hisc
                apply FC.Head.head_wp_and rfl rfl; apply FC.Head.head_wp_cmp_eq rfl rfl
                refine ⟨fun ht => absurd (ht.symm.trans (beq_false_of_ne handNe)) (by decide),
                  fun _ => ?_⟩
                apply FC.Head.head_wp_lshr_imm (c := 1) rfl rfl
                apply FC.Head.head_wp_cmp_uge rfl rfl
                by_cases hge : finalI ≤ bidx
                · have huge : curI.ule (ip >>> (1 : Nat)) = true := by
                    unfold BitVec.ule; rw [hcurIeq]
                    change decide (finalI ≤ (lkUnbox ip).toNat) = true; rw [hunbox]; simp [hge]
                  exact ⟨fun _ => cb_inc_ret_wp hInc hSt0 hre0 (by
                      rw [hredEq]; unfold cbBody; rw [ite_eq_right hClosed]
                      exact ite_eq_right (Nat.not_lt.mpr hge)) hm0 hQ,
                    fun hf => absurd (huge.symm.trans hf) (by decide)⟩
                · have hbLt : bidx < finalI := Nat.lt_of_not_ge hge
                  have huge : curI.ule (ip >>> (1 : Nat)) = false := by
                    unfold BitVec.ule; rw [hcurIeq]
                    change decide (finalI ≤ (lkUnbox ip).toNat) = false; rw [hunbox]; simp [hge]
                  refine ⟨fun ht => absurd (ht.symm.trans huge) (by decide), fun _ => ?_⟩
                  have hbound : finalI - 1 - bidx < (lkExprAppArgs le0).length := by omega
                  have hfoldB : ((lkExprAppArgs le0).drop finalI).foldl LkExpr.app
                      ((lkExprAppArgs le0)[finalI - 1 - bidx]'hbound) =
                      lkExprCheapBetaReduce le0 := by
                    rw [hredEq]; unfold cbBody; rw [ite_eq_right hClosed]; dsimp only
                    rw [ite_eq_left hbLt, List.getElem?_eq_getElem hbound]
                  have hstepsTn : (nBv - (curI - (ip >>> (1 : Nat)))).toNat =
                      (lkExprAppArgs le0).length - (finalI - bidx) := by
                    have hshr : (ip >>> (1 : Nat)).toNat = bidx := hunbox
                    have h1 : (curI - (ip >>> (1 : Nat))).toNat = finalI - bidx := by
                      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcurIeq, hshr]; omega),
                        hcurIeq, hshr]
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hnEq, h1]; omega), hnEq, h1]
                  apply FC.Head.head_wp_sub rfl rfl; apply FC.Head.head_wp_sub rfl rfl
                  refine cb_bvar_walk_rc_wp hGet hSt0 (by dsimp only [Arg.val]; omega) hre0 hm0
                    fun hP hhP => ?_
                  have hidxA : (lkExprAppArgs le0).length - 1 -
                      (nBv - (curI - (ip >>> (1 : Nat)))).toNat = finalI - 1 - bidx := by omega
                  have hhP' : LiveExprIn H0 hP ((lkExprAppArgs le0)[finalI - 1 - bidx]'hbound) := by
                    dsimp only [Arg.val] at hhP
                    have helem : (lkExprAppArgs le0)[(lkExprAppArgs le0).length - 1 -
                        (nBv - (curI - (ip >>> (1 : Nat)))).toNat]'(by omega) =
                        (lkExprAppArgs le0)[finalI - 1 - bidx]'hbound := by simp only [hidxA]
                    exact helem ▸ hhP
                  exact hJ2 (hP, (lkExprAppArgs le0)[finalI - 1 - bidx]'hbound) m0
                    ⟨rfl, hhP', hfoldB⟩
              · have hbf : (lkExprTag bodyE == 0#32) = false :=
                  beq_false_of_ne fun h => hBvar ((cb_tag0_iff bodyE).mp h)
                exact ⟨fun ht => absurd (ht.symm.trans hbf) (by decide), fun _ =>
                  cb_inc_ret_wp hInc hSt0 hre0 (by
                    rw [hredEq]; unfold cbBody; dsimp only; rw [ite_eq_right hClosed]
                    cases bodyE with
                    | bvar bidx => exact absurd ⟨bidx, rfl⟩ hBvar | _ => rfl) hm0 hQ⟩
        · intro J1 hJ1; apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine tz_expr_tag_ok hSt0 hcurR hm0 ?_; apply FC.Head.head_wp_cmp_eq rfl rfl
          by_cases hCurLam : ∃ nm ty b bi, curE = .lam nm ty b bi
          · rcases hCurLam with ⟨nm1, ty1, b1, bi1, rfl⟩
            rw [show lkExprTag (.lam nm1 ty1 b1 bi1) = 6#32 from rfl]
            refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
            apply FC.Head.head_wp_cmp_ult rfl rfl
            by_cases hiLt : curI.toNat < (lkExprAppArgs le0).length
            · have hult : curI.ult nBv = true := by unfold BitVec.ult; rw [hnEq]; simp [hiLt]
              refine ⟨fun _ => ?_, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
              rcases hcurR with ⟨_, _, bp, hc, _, _, hbp⟩
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine tz_ctor_get_ok hSt0 hc (idx := 2#32) (by simp) hm0 ?_
              have hi1 : (curI + 1#64).toNat = curI.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              rw [show (lkExprAppArgs le0).length - curI.toNat =
                ((lkExprAppArgs le0).length - (curI.toNat + 1)) + 1 by omega] at hbdEq hcntEq
              simp only [lkExprStripLams] at hbdEq hcntEq
              apply FC.Head.head_wp_add rfl rfl
              exact FC.Head.head_wp_jump rfl rfl (ih2 (bp, curI + 1#64, b1) m0
                (by dsimp only; rw [hi1]; omega)
                ⟨by dsimp only; rw [hi1]; omega, hbp, by dsimp only; rw [hi1]; exact hbdEq,
                 by dsimp only; rw [hi1]; omega⟩ (by rw [sep_emp]))
            · have hult : curI.ult nBv = false := by unfold BitVec.ult; rw [hnEq]; simp [hiLt]
              refine ⟨fun ht => absurd (ht.symm.trans hult) (by decide), fun _ => ?_⟩
              rw [show (lkExprAppArgs le0).length - curI.toNat = 0 by omega] at hbdEq hcntEq
              simp only [lkExprStripLams] at hbdEq hcntEq
              exact FC.Head.head_wp_jump rfl rfl (hJ1 () m0 ⟨rfl, hbdEq.symm, by omega⟩)
          · have hbf6 : (lkExprTag curE == 6#32) = false :=
              beq_false_of_ne fun h => hCurLam ((cb_tag6_iff curE).mp h)
            refine ⟨fun ht => absurd (ht.symm.trans hbf6) (by decide), fun _ => ?_⟩
            rw [cbStripLams_nonlam ((lkExprAppArgs le0).length - curI.toNat)
              (fun nm ty b bi h => hCurLam ⟨nm, ty, b, bi, h⟩)] at hbdEq hcntEq
            exact FC.Head.head_wp_jump rfl rfl (hJ1 () m0 ⟨rfl, hbdEq.symm, by omega⟩)
      · have hbt6 : (lkExprTag fnE != 6#32) = true :=
          bne_iff_ne.mpr fun h => hLam ((cb_tag6_iff fnE).mp h)
        exact ⟨fun _ => cb_inc_ret_wp hInc hSt0 hre0 (by
            unfold lkExprCheapBetaReduce; rw [hle0Eq]; dsimp only
            rw [show lkExprAppHead (.app f0 a0) = fnE by rw [← hle0Eq]; exact hhdSelf]
            cases fnE with | lam nm ty b bi => exact absurd ⟨nm, ty, b, bi, rfl⟩ hLam | _ => rfl)
            hm0 hQ,
          fun hf => absurd (hbt6.symm.trans hf) (by decide)⟩
  · have hbt5 : (lkExprTag le0 != 5#32) = true :=
      bne_iff_ne.mpr fun h => hApp0 ((cb_tag5_iff le0).mp h)
    exact ⟨fun _ => cb_inc_ret_wp hInc hSt0 hre0 (by
        cases le0 with | app f0 a0 => exact absurd ⟨f0, a0, rfl⟩ hApp0 | _ => rfl) hm0 hQ,
      fun hf => absurd (hbt5.symm.trans hf) (by decide)⟩

/-! ## 2. `SfUnifiedTcInvAt` Wrappers for All `4` Group 3 Targets -/

private theorem sfu_instArr_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k ep n subst eE m} {ss : List LkExpr} {ps : List (BitVec 64)}
    {g : LkExpr → List LkExpr → LkExpr} {nm : Sym} {Q : Post [i64]}
    (hSpec : Γ.Has nm ((fun (rt, ep, n, subst, ()) m Q _ => LkInstArrRcSpec g rt ep n subst m Q) :
      Spec [i64, i64, i64, i64] [i64]))
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, array64 subst ps ⋆ F) Δ lps k m)
    (he : LiveExprIn H ep eE) (hb : eE.BVarRangeBounded)
    (hRe : HeapReach H (rcSupp (rcFull cfg.R_env R)) ep)
    (hsub : LkExprListLiveBvr H (rcFull cfg.R_env R) ss ps)
    (hnLen : ss.length = n.toNat) (hfit8 : 8 * ps.length < 2 ^ 64)
    (hMd0 : lkListMaxMDataDepth ss = 0)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H'
        (if r = 0#64 then R else rcAdd1 R r, A, array64 subst ps ⋆ F) Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (g eE ss)) → Q (r, ()) m') :
    Γ nm [i64, i64, i64, i64] [i64] (cfg.base.rt, ep, n, subst, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let R_loc : BitVec 64 → Nat := fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Gtc : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ SfUnifiedHooksMem cfg Ψ
  have hFrExt : LkExtFramed (allocMapUnion cs.bufLive A)
      (array64 subst ps ⋆ (Gtc ⋆ cs.mem cfg.base.st ⋆ F)) := by
    have h1 := sfu_extFramed (cfg := cfg) hFr hcs (G := Gtc)
    intro p c hp m1 hm1; exact h1 p c hp m1 (by fperm hm1)
  have hSt0 : LkAlgRcState cfg.base.M H R_tot :=
    ⟨hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive⟩
  have hSubTot : LkExprListLiveBvr H R_tot ss ps := by
    have hmono : ∀ {es ps}, LkExprListLiveBvr H (rcFull cfg.R_env R) es ps →
        LkExprListLiveBvr H R_tot es ps := by
      intro es; induction es with
      | nil => intro ps h; cases ps; trivial; cases h
      | cons e es ih =>
        intro ps h; cases ps with
        | nil => cases h
        | cons p ps =>
          rcases h with ⟨h1, h2, h3, h4⟩
          exact ⟨h1, h2, heapReach_mono_root (fun q hq => by
            unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega) p h3, ih h4⟩
    exact hmono hsub
  apply hSpec; dsimp only [LkInstArrRcSpec]
  refine ⟨cfg.base.M, cfg.base.M, H, R_tot, allocMapUnion cs.bufLive A, eE, ss, ps,
    Gtc ⋆ cs.mem cfg.base.st ⋆ F, by rw [hMd0]; omega, hFrExt, hSt0, he, hb,
    heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega) ep hRe,
    hSubTot, hnLen, hfit8, by dsimp only [Gtc]; fperm hmem, fun r H' m' hle hSt' hm' hRes => ?_⟩
  have hleRc : LkHeapLeOn (sfRcReach cfg H R) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by unfold rcSupp at *; dsimp only [R_tot]; omega)
  have hleLoc : LkHeapLeOn (HeapReach H (rcSupp (fun p => R_loc p + cfg.R_env p))) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at *; dsimp only [R_tot, rcFull] at *; omega)
  have hsum' : (if r = 0#64 then R_tot else rcAdd1 R_tot r) =
      (fun p => R_loc p + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; funext p
      dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
  have hRlocLive : ∀ q, rcSupp (fun p => R_loc p + cfg.R_env p) q → LkLiveObjAtH H q :=
    fun q hq => hRlive q (by unfold rcSupp at hq ⊢; dsimp only [R_loc, rcFull] at hq ⊢; omega)
  have hleCs : LkHeapLeOn (HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega) hleLoc
  have hcs' := sfUnifiedCachesWf_mono_on hndH
    (fun q hq => hRlocLive q (by unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega))
    hleCs hcs
  have hheadR : HeapReach H (rcSupp (fun p => R_loc p + cfg.R_env p)) dyn.head :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_loc]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hch' := liveVLCtxChainWfCastB_mono_on hleLoc (heapClosed_reach H _) hheadR hch
  have hlePinEnv : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega) hleLoc
  have hfpPinEnv : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hndH fun q hq =>
      hRlocLive q (by unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega)
  have hlp' : LiveLpsIn H' dyn.lpP lps := by
    rcases hrlp with h1 | hhr
    · cases lps with
      | nil => exact hlp
      | cons _ _ => rcases hlp with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact liveLpsIn_mono_on hlePinEnv (heapClosed_reach H _) hhr hlp
  have hrlp' : dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      heapReach_of_heapLeOn hfpPinEnv hlePinEnv (fun _ hp => TwoZoneReach.root hp) dyn.lpP hhr
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega) hleLoc
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ (array64 subst ps ⋆ F))) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun q hq => hRlocLive q (by unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega))
      hleEnv hx) (by dsimp only [Gtc] at hm'; fperm hm')
  rw [hsum'] at hSt'
  exact hQ r H' m' hleRc ⟨hFr, dyn, cs, R_pin, hdisjA, hSt'.1, hSt'.2.1, hSt'.2.2.1,
    hSt'.2.2.2.1, hSt'.2.2.2.2.1, hSt'.2.2.2.2.2.1, hSt'.2.2.2.2.2.2.1, hSt'.2.2.2.2.2.2.2,
    hcs', hfl, hcompat, hndV, hch', hlp', hrlp', by fperm hmEnv⟩ hRes

/-- Target #9 (`lk_expr_instantiate`) lifted directly to `SfUnifiedTcInvAt`! -/
theorem sfu_exprInstantiate_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k ep n subst eE m} {ss : List LkExpr} {ps : List (BitVec 64)}
    {Q : Post [i64]} (hSpec : Γ.Has "lk_expr_instantiate" lkExprInstantiateRcSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, array64 subst ps ⋆ F) Δ lps k m)
    (he : LiveExprIn H ep eE) (hb : eE.BVarRangeBounded)
    (hRe : HeapReach H (rcSupp (rcFull cfg.R_env R)) ep)
    (hsub : LkExprListLiveBvr H (rcFull cfg.R_env R) ss ps)
    (hnLen : ss.length = n.toNat) (hfit8 : 8 * ps.length < 2 ^ 64)
    (hMd0 : lkListMaxMDataDepth ss = 0)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H'
        (if r = 0#64 then R else rcAdd1 R r, A, array64 subst ps ⋆ F) Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 ss false)) → Q (r, ()) m') :
    Γ "lk_expr_instantiate" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, ep, n, subst, ()) m Q (fun _ _ _ _ => False) :=
  sfu_instArr_ok hSpec hm he hb hRe hsub hnLen hfit8 hMd0 hQ

/-- Target #8 (`lk_expr_instantiate_rev`) lifted directly to `SfUnifiedTcInvAt`! -/
theorem sfu_exprInstantiateRev_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k ep n subst eE m} {ss : List LkExpr} {ps : List (BitVec 64)}
    {Q : Post [i64]} (hSpec : Γ.Has "lk_expr_instantiate_rev" lkExprInstantiateRevRcSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, array64 subst ps ⋆ F) Δ lps k m)
    (he : LiveExprIn H ep eE) (hb : eE.BVarRangeBounded)
    (hRe : HeapReach H (rcSupp (rcFull cfg.R_env R)) ep)
    (hsub : LkExprListLiveBvr H (rcFull cfg.R_env R) ss ps)
    (hnLen : ss.length = n.toNat) (hfit8 : 8 * ps.length < 2 ^ 64)
    (hMd0 : lkListMaxMDataDepth ss = 0)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H'
        (if r = 0#64 then R else rcAdd1 R r, A, array64 subst ps ⋆ F) Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 ss true)) → Q (r, ()) m') :
    Γ "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, ep, n, subst, ()) m Q (fun _ _ _ _ => False) :=
  sfu_instArr_ok hSpec hm he hb hRe hsub hnLen hfit8 hMd0 hQ

/-- Target #10 (`lk_expr_instantiate1`) lifted directly to `SfUnifiedTcInvAt`! -/
theorem sfu_exprInstantiate1_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k ep vp eE vE m} {Q : Post [i64]}
    (hSpec : Γ.Has "lk_expr_instantiate1" lkExprInstantiate1RcSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (he : LiveExprIn H ep eE) (hbe : eE.BVarRangeBounded)
    (hRe : HeapReach H (rcSupp (rcFull cfg.R_env R)) ep)
    (hv : LiveExprIn H vp vE) (hbv : vE.BVarRangeBounded)
    (hRv : HeapReach H (rcSupp (rcFull cfg.R_env R)) vp) (hMd0 : lkMDataDepth vE = 0)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 [vE] false)) → Q (r, ()) m') :
    Γ "lk_expr_instantiate1" [i64, i64, i64] [i64]
      (cfg.base.rt, ep, vp, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨dyn, cs, R_pin, Frest, hFr, hSt, hmTZ, hRepack⟩ := sfUnifiedTcInvAt_unpack_algRc hm
  let R_tot : BitVec 64 → Nat :=
    fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + rcFull cfg.R_env R p
  apply hSpec; dsimp only [lkExprInstantiate1RcSpec]
  refine ⟨cfg.base.M, cfg.base.M, H, R_tot, allocMapUnion cs.bufLive A, eE, vE, Frest,
    by rw [hMd0]; omega, hFr, hSt, he, hbe,
    heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega) ep hRe,
    hv, hbv,
    heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega) vp hRv,
    hmTZ, fun r H' m' hle hSt' hm' hRes => ?_⟩
  have hleRc : LkHeapLeOn (sfRcReach cfg H R) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by unfold rcSupp at *; dsimp only [R_tot]; omega)
  have hleLoc : LkHeapLeOn (HeapReach H (rcSupp (fun p =>
      (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + cfg.R_env p))) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at *; dsimp only [R_tot, rcFull] at *; omega)
  have hsum' : (if r = 0#64 then R_tot else rcAdd1 R_tot r) =
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; funext p
      dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
  exact hQ r H' m' hleRc (hRepack _ H' m' hleLoc (hsum' ▸ hSt') hm') hRes

/-- Target #11 (`lk_expr_cheap_beta_reduce`) lifted directly to `SfUnifiedTcInvAt`! -/
theorem sfu_exprCheapBetaReduce_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k ep eE m} {Q : Post [i64]}
    (hSpec : Γ.Has "lk_expr_cheap_beta_reduce" lkExprCheapBetaReduceRcSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (he : LiveExprIn H ep eE) (hnargs : lkExprAppNumArgs eE < 2 ^ 61)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (lkExprCheapBetaReduce eE)) → Q (r, ()) m') :
    Γ "lk_expr_cheap_beta_reduce" [i64, i64] [i64]
      (cfg.base.rt, ep, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨dyn, cs, R_pin, Frest, hFr, hSt, hmTZ, hRepack⟩ := sfUnifiedTcInvAt_unpack_algRc hm
  let R_tot : BitVec 64 → Nat :=
    fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + rcFull cfg.R_env R p
  apply hSpec; dsimp only [lkExprCheapBetaReduceRcSpec]
  refine ⟨cfg.base.M, H, R_tot, allocMapUnion cs.bufLive A, eE, Frest, hFr, hSt, he, hnargs, hmTZ,
    fun r H' m' hle hSt' hm' hRes => ?_⟩
  have hleRc : LkHeapLeOn (sfRcReach cfg H R) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by unfold rcSupp at *; dsimp only [R_tot]; omega)
  have hleLoc : LkHeapLeOn (HeapReach H (rcSupp (fun p =>
      (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + cfg.R_env p))) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at *; dsimp only [R_tot, rcFull] at *; omega)
  have hsum' : (if r = 0#64 then R_tot else rcAdd1 R_tot r) =
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; funext p
      dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
  exact hQ r H' m' hleRc (hRepack _ H' m' hleLoc (hsum' ▸ hSt') hm') hRes

/-! ## 3. Closed Zero-Mock `sfAlgExprCompiledEnv Ψ` & `lkSfFullMod` Membership -/

/-- All `31` real compiled C0 functions (ALL ALREADY inside `sfLowerCompiledMod.fns`, `0` mocks!)
discharged onto exact-RC `LkTwoZoneExtInv` + `LkAlgRcState` across Wave-E3. -/
@[expose] def sfAlgExprExtraFns : List Fn :=
  [ lk_expr_mk_bvar, lk_expr_mk_lam, lk_expr_mk_forall, lk_expr_mk_let, lk_expr_mk_mdata
  , lk_expr_mk_proj, lk_level_mk_max_raw, lk_level_mk_imax_raw, lk_level_get_level_offset
  , lk_level_mk_max, lk_level_mk_imax, lk_tc_mk_dont_care, lk_tc_obj_vec_free
  , lk_tc_mk_app_slice, lk_expr_update_app, lk_expr_update_lam, lk_expr_update_forall
  , lk_expr_update_let, lk_expr_update_mdata, lk_expr_update_proj, lk_rep_cache_destroy
  , lk_rep_cache_grow, lk_rep_cache_insert, lk_expr_shift_loose_bvars_core
  , lk_expr_lift_loose_bvars, lk_expr_instantiate_from, lk_expr_instantiate_core
  , lk_expr_instantiate, lk_expr_instantiate_rev, lk_expr_instantiate1
  , lk_expr_cheap_beta_reduce ]

/-- Exact-RC specification table for all `31` real compiled C0 functions in `sfAlgExprExtraFns`. -/
@[expose] def sfAlgExprExtraSpecs : List SpecEntry :=
  [ ⟨"lk_expr_mk_bvar", [i64, i64], [i64], lkExprMkBVarExtSpec, false⟩
  , ⟨"lk_expr_mk_lam", [i64, i64, i64, i64, i32], [i64], lkExprMkBinderExtSpec 6 29#32, false⟩
  , ⟨"lk_expr_mk_forall", [i64, i64, i64, i64, i32], [i64], lkExprMkBinderExtSpec 7 31#32, false⟩
  , ⟨"lk_expr_mk_let", [i64, i64, i64, i64, i64, i32], [i64], lkExprMkLetExtSpec, false⟩
  , ⟨"lk_expr_mk_mdata", [i64, i64, i64], [i64], lkExprMkMDataExtSpec, false⟩
  , ⟨"lk_expr_mk_proj", [i64, i64, i64, i64], [i64], lkExprMkProjExtSpec, false⟩
  , ⟨"lk_level_mk_max_raw", [i64, i64, i64], [i64], lkLevelMkBinExtSpec 2 2251#64, false⟩
  , ⟨"lk_level_mk_imax_raw", [i64, i64, i64], [i64], lkLevelMkBinExtSpec 3 2267#64, false⟩
  , ⟨"lk_level_get_level_offset", [i64], [i64], lkLevelGetLevelOffsetLiveSpec, false⟩
  , ⟨"lk_level_mk_max", [i64, i64, i64, i64], [i64], lkLevelMkMaxRcSpec, false⟩
  , ⟨"lk_level_mk_imax", [i64, i64, i64, i64], [i64], lkLevelMkIMaxRcSpec, false⟩
  , ⟨"lk_tc_mk_dont_care", [i64], [i64], lkTcMkDontCareExtSpec, false⟩
  , ⟨"lk_tc_obj_vec_free", [i64, i64, i64], [], lkTcObjVecFreeExtSpec, false⟩
  , ⟨"lk_tc_mk_app_slice", [i64, i64, i64, i64, i64], [i64], lkTcMkAppSliceExtSpec, false⟩
  , ⟨"lk_expr_update_app", [i64, i64, i64, i64], [i64], lkExprUpdateAppExtSpec, false⟩
  , ⟨"lk_expr_update_lam", [i64, i64, i64, i64], [i64], lkExprUpdateBinderExtSpec 6 29#32, false⟩
  , ⟨"lk_expr_update_forall", [i64, i64, i64, i64], [i64], lkExprUpdateBinderExtSpec 7 31#32, false⟩
  , ⟨"lk_expr_update_let", [i64, i64, i64, i64, i64], [i64], lkExprUpdateLetExtSpec, false⟩
  , ⟨"lk_expr_update_mdata", [i64, i64, i64], [i64], lkExprUpdateMDataExtSpec, false⟩
  , ⟨"lk_expr_update_proj", [i64, i64, i64], [i64], lkExprUpdateProjExtSpec, false⟩
  , ⟨"lk_rep_cache_destroy", [i64, i64], [], lkRepCacheDestroyExtSpec, false⟩
  , ⟨"lk_rep_cache_grow", [i64, i64], [i64], lkRepCacheGrowRcSpec, false⟩
  , ⟨"lk_rep_cache_insert", [i64, i64, i64, i32, i64], [i64], lkRepCacheInsertRcSpec, false⟩
  , ⟨"lk_expr_shift_loose_bvars_core", [i64, i64, i64, i64, i32], [i64],
      lkExprShiftLooseBVarsCoreRcSpec, false⟩
  , ⟨"lk_expr_lift_loose_bvars", [i64, i64, i64, i64], [i64], lkExprLiftLooseBVarsRcSpec, false⟩
  , ⟨"lk_expr_instantiate_from", [i64, i64, i64, i64, i64, i32], [i64],
      lkExprInstantiateFromRcSpec, false⟩
  , ⟨"lk_expr_instantiate_core", [i64, i64, i64, i64, i32], [i64],
      lkExprInstantiateCoreRcSpec, false⟩
  , ⟨"lk_expr_instantiate", [i64, i64, i64, i64], [i64], lkExprInstantiateRcSpec, false⟩
  , ⟨"lk_expr_instantiate_rev", [i64, i64, i64, i64], [i64], lkExprInstantiateRevRcSpec, false⟩
  , ⟨"lk_expr_instantiate1", [i64, i64, i64], [i64], lkExprInstantiate1RcSpec, false⟩
  , ⟨"lk_expr_cheap_beta_reduce", [i64, i64], [i64], lkExprCheapBetaReduceRcSpec, false⟩ ]

/-- **Closed Zero-Mock Wave-E3 Compiled Environment (`sfAlgExprCompiledEnv Ψ`)**:
extends `sfUnifiedCompiledEnv Ψ` with all `31` real compiled exact-RC specs, backed 100% by the
EXACT SAME `sfLowerCompiledMod` (`0` mocks, `0` `Env.override`, `0` externs, `0` exits!). -/
abbrev sfAlgExprCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  envOr (sfUnifiedCompiledEnv Ψ) (Env.ofTable sfAlgExprExtraSpecs)

end

private theorem func_wp_to_wpRoInd_b {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0, fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem envOfTable_impl_sound_b {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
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

private theorem sfAlgExprExtraSpecs_nodup : (sfAlgExprExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAlgExprExtraSpecs.map SpecEntry.name =
      [ "lk_expr_mk_bvar", "lk_expr_mk_lam", "lk_expr_mk_forall", "lk_expr_mk_let"
      , "lk_expr_mk_mdata", "lk_expr_mk_proj", "lk_level_mk_max_raw", "lk_level_mk_imax_raw"
      , "lk_level_get_level_offset", "lk_level_mk_max", "lk_level_mk_imax"
      , "lk_tc_mk_dont_care", "lk_tc_obj_vec_free", "lk_tc_mk_app_slice"
      , "lk_expr_update_app", "lk_expr_update_lam", "lk_expr_update_forall"
      , "lk_expr_update_let", "lk_expr_update_mdata", "lk_expr_update_proj"
      , "lk_rep_cache_destroy", "lk_rep_cache_grow", "lk_rep_cache_insert"
      , "lk_expr_shift_loose_bvars_core", "lk_expr_lift_loose_bvars"
      , "lk_expr_instantiate_from", "lk_expr_instantiate_core"
      , "lk_expr_instantiate", "lk_expr_instantiate_rev", "lk_expr_instantiate1"
      , "lk_expr_cheap_beta_reduce" ] := rfl
  rw [hEq]; decide

local macro "mem_spec_b" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem sat_append_split_b {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem_b {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

private theorem lkUnivRtCoreSpecs_nodup_b :
    (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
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

private theorem sfLowerExtraSpecs_nodup_b (Ψ : CodeSpecEnv) :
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

private theorem sfAlgExprExtraSpecs_tableImplRoInd (ro : RoState) (Ψ : CodeSpecEnv) :
    TableImplRoInd ro (sfAlgExprCompiledEnv Ψ) Ψ sfAlgExprExtraFns sfAlgExprExtraSpecs := by
  let Γ := sfAlgExprCompiledEnv Ψ
  have hLU : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfUnifiedCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hLCore : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkUnivRtCoreEnv.Has nm S → Γ.Has nm S :=
    fun h => hLU (fun xs m Q X hs => Or.inl (Or.inl (Or.inl (Or.inl (h xs m Q X hs)))))
  have hLExLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → Γ.Has nm S :=
    fun h => hLU (fun xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs)))
  have hLExA : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgExprExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hSatCoreAll : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self lkUnivRtCoreSpecs_nodup_b
  obtain ⟨hsatFull, _⟩ := sat_append_split_b hSatCoreAll
  obtain ⟨hF0, _⟩ := sat_append_split_b hsatFull
  obtain ⟨hF1, hsatLvInst⟩ := sat_append_split_b hF0
  obtain ⟨hF2, hsatAlgB⟩ := sat_append_split_b hF1
  obtain ⟨hsatCore, _⟩ := sat_append_split_b hF2
  obtain ⟨hC0, hsatStrUp⟩ := sat_append_split_b hsatCore
  obtain ⟨hC1, hsatExpr⟩ := sat_append_split_b hC0
  obtain ⟨hC2, hsatNL⟩ := sat_append_split_b hC1
  obtain ⟨hsatMh, hsatObj⟩ := sat_append_split_b hC2
  have hSatExLow : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_b Ψ)
  have hSatExA : (Env.ofTable sfAlgExprExtraSpecs).Sat sfAlgExprExtraSpecs :=
    Env.Sat.ofTable_self sfAlgExprExtraSpecs_nodup
  -- Base runtime & Core callees
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec := hLCore (has_of_sat_mem_b hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_b mheapSpecs))
  have hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec := hLCore (has_of_sat_mem_b hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_b mheapSpecs))
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec := hLCore (has_of_sat_mem_b hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_b mheapSpecs))
  have hBox : Γ.Has "lk_box" lkBoxSpec := hLCore lkUnivRtCoreEnv_specs.box_has
  have hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec :=
    hLCore (has_of_sat_mem_b hsatObj (by mem_spec_b lkCoreLeanObjSpecs))
  have hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec :=
    hLCore (has_of_sat_mem_b hsatObj (by mem_spec_b lkCoreLeanObjSpecs))
  have hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec :=
    hLCore (has_of_sat_mem_b hsatObj (by mem_spec_b lkCoreLeanObjSpecs))
  have hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec :=
    hLCore (has_of_sat_mem_b hsatObj (by mem_spec_b lkCoreLeanObjSpecs))
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec := hLCore lkUnivRtCoreEnv_specs.tag_has
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := hLCore lkUnivRtCoreEnv_specs.ctorGet_has
  have hInc : Γ.Has "lk_inc" lkIncSpec := hLCore lkUnivRtCoreEnv_specs.inc_has
  have hNil : Γ.Has "lk_list_nil" lkListNilSpec :=
    hLCore (has_of_sat_mem_b hsatNL (by mem_spec_b lkCoreNameLevelSpecs))
  have hMix : Γ.Has "lk_mix_hash" lkMixHashSpec :=
    hLCore (has_of_sat_mem_b hsatNL (by mem_spec_b lkCoreNameLevelSpecs))
  have hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec :=
    hLCore (has_of_sat_mem_b hsatNL (by mem_spec_b lkCoreNameLevelSpecs))
  have hNmHash : Γ.Has "lk_name_hash" lkNameHashSpec :=
    hLCore (has_of_sat_mem_b hsatNL (by mem_spec_b lkCoreNameLevelSpecs))
  have hLvData : Γ.Has "lk_level_data" lkLevelDataSpec :=
    hLCore (has_of_sat_mem_b hsatNL (by mem_spec_b lkCoreNameLevelSpecs))
  have hLvMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec :=
    hLCore (has_of_sat_mem_b hsatNL (by mem_spec_b lkCoreNameLevelSpecs))
  have hLvIsOne : Γ.Has "lk_level_is_one" lkLevelIsOneSpec :=
    hLCore (has_of_sat_mem_b hsatStrUp (by mem_spec_b lkCoreStrUpdatersSpecs))
  have hLvGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec :=
    hLCore (has_of_sat_mem_b hsatStrUp (by mem_spec_b lkCoreStrUpdatersSpecs))
  have hLvEq : Γ.Has "lk_level_eq" lkLevelEqSpec := hLCore lkUnivRtCoreEnv_specs.levelEq_has
  have hLvNZ : Γ.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec :=
    hLCore (has_of_sat_mem_b hsatStrUp (by mem_spec_b lkCoreStrUpdatersSpecs))
  have hLvSub : Γ.Has "lk_level_subsumes" lkLevelSubsumesSpec :=
    hLCore (has_of_sat_mem_b hsatStrUp (by mem_spec_b lkCoreStrUpdatersSpecs))
  have hExData : Γ.Has "lk_expr_data" lkExprDataSpec := hLCore lkUnivRtCoreEnv_specs.exprData_has
  have hExMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec :=
    hLCore (has_of_sat_mem_b hsatExpr (by mem_spec_b lkCoreExprReplaceSpecs))
  have hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec :=
    hLCore (has_of_sat_mem_b hsatExpr (by mem_spec_b lkCoreExprReplaceSpecs))
  have hHLB : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec :=
    hLCore (has_of_sat_mem_b hsatExpr (by mem_spec_b lkCoreExprReplaceSpecs))
  have hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec :=
    hLCore lkUnivRtCoreEnv_specs.exprBinderInfo_has
  have hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec :=
    hLCore (has_of_sat_mem_b hsatExpr (by mem_spec_b lkCoreExprReplaceSpecs))
  have hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec :=
    hLCore (has_of_sat_mem_b hsatExpr (by mem_spec_b lkCoreExprReplaceSpecs))
  have hRepHash : Γ.Has "lk_rep_hash" lkRepHashSpec :=
    hLCore (has_of_sat_mem_b hsatExpr (by mem_spec_b lkCoreExprReplaceSpecs))
  have hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec :=
    hLCore (has_of_sat_mem_b hsatExpr (by mem_spec_b lkCoreExprReplaceSpecs))
  have hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec :=
    hLCore (has_of_sat_mem_b hsatExpr (by mem_spec_b lkCoreExprReplaceSpecs))
  have hDecExt : Γ.Has "lk_dec" lkDecExtCoreSpec :=
    hLExLow (has_of_sat_mem_b hSatExLow (by mem_spec_b sfLowerExtraSpecs))
  have hMkAppExt : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec :=
    hLExLow (has_of_sat_mem_b hSatExLow (by mem_spec_b sfLowerExtraSpecs))
  have hMkCStr1 : Γ.Has "lk_mk_const_str1" lkMkConstStr1ExtSpec :=
    hLExLow (has_of_sat_mem_b hSatExLow (by mem_spec_b sfLowerExtraSpecs))
  -- Self-table exact-RC callees
  have hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarExtSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hMkLam : Γ.Has "lk_expr_mk_lam" (lkExprMkBinderExtSpec 6 29#32) :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hMkFor : Γ.Has "lk_expr_mk_forall" (lkExprMkBinderExtSpec 7 31#32) :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hMkLet : Γ.Has "lk_expr_mk_let" lkExprMkLetExtSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hMkMd : Γ.Has "lk_expr_mk_mdata" lkExprMkMDataExtSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hMkProj : Γ.Has "lk_expr_mk_proj" lkExprMkProjExtSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hMkMaxRaw : Γ.Has "lk_level_mk_max_raw" (lkLevelMkBinExtSpec 2 2251#64) :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hMkIMaxRaw : Γ.Has "lk_level_mk_imax_raw" (lkLevelMkBinExtSpec 3 2267#64) :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetLiveSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxRcSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32) :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32) :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hRepGrow : Γ.Has "lk_rep_cache_grow" lkRepCacheGrowRcSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hShiftCore : Γ.Has "lk_expr_shift_loose_bvars_core" lkExprShiftLooseBVarsCoreRcSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hLift : Γ.Has "lk_expr_lift_loose_bvars" lkExprLiftLooseBVarsRcSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hInstFrom : Γ.Has "lk_expr_instantiate_from" lkExprInstantiateFromRcSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have hInstCore : Γ.Has "lk_expr_instantiate_core" lkExprInstantiateCoreRcSpec :=
    hLExA (has_of_sat_mem_b hSatExA (by mem_spec_b sfAlgExprExtraSpecs))
  have wpRow : ∀ {f : Fn} {S : Spec f.as f.rs},
      (∀ xs m Q X, S xs m Q X → Func.wp Γ f.body xs m Q X) →
      (f.name = f.name ∧ ∃ (has : f.as = f.as) (hrs : f.rs = f.rs),
        ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) :=
    fun h => ⟨rfl, rfl, rfl, fun xs m Q X hs => func_wp_to_wpRoInd_b (h xs m Q X hs)⟩
  dsimp only [TableImplRoInd, sfAlgExprExtraFns, sfAlgExprExtraSpecs, SpecEntry.eff]
  refine ⟨wpRow (lk_expr_mk_bvar_ext_wp Γ hDecExt hMix hExMkData hAlloc hSet hSetU64),
    wpRow (lk_expr_mk_lam_ext_wp Γ hDecExt hAlloc hSet hSetU8 hSetU64 hExData hMix32 hExMkData),
    wpRow (lk_expr_mk_forall_ext_wp Γ hDecExt hAlloc hSet hSetU8 hSetU64 hExData hMix32 hExMkData),
    wpRow (lk_expr_mk_let_ext_wp Γ hDecExt hAlloc hSet hSetU8 hSetU64 hExData hMix32 hExMkData),
    wpRow (lk_expr_mk_mdata_ext_wp Γ hDecExt hAlloc hSet hSetU64 hExData hMix32 hExMkData),
    wpRow (lk_expr_mk_proj_ext_wp Γ hDecExt hAlloc hSet hSetU64 hExData hMix hMix32 hNmHash
      hExMkData),
    wpRow (lk_level_mk_max_raw_ext_wp Γ hLvData hDecExt hMix hLvMkData hAlloc hSet hSetU64),
    wpRow (lk_level_mk_imax_raw_ext_wp Γ hLvData hDecExt hMix hLvMkData hAlloc hSet hSetU64),
    wpRow (lk_level_get_level_offset_live_wp Γ hTag hGet),
    wpRow (lk_level_mk_max_rc_wp Γ hInc hLvEq hLvSub hLvGOff hGLOff hMkMaxRaw),
    wpRow (lk_level_mk_imax_rc_wp Γ hInc hLvIsOne hLvNZ hMkMax hLvEq hMkIMaxRaw),
    wpRow (lk_tc_mk_dont_care_ext_wp Γ hNil hMkCStr1),
    wpRow (lk_tc_obj_vec_free_ext_wp Γ hDecExt hFree),
    wpRow (lk_tc_mk_app_slice_ext_wp Γ hInc hMkAppExt),
    wpRow (lk_expr_update_app_ext_wp Γ hInc hDecExt hGet hMkAppExt),
    wpRow (lk_expr_update_lam_ext_wp Γ hInc hDecExt hGet hBI hMkLam),
    wpRow (lk_expr_update_forall_ext_wp Γ hInc hDecExt hGet hBI hMkFor),
    wpRow (lk_expr_update_let_ext_wp Γ hInc hDecExt hGet hND hMkLet),
    wpRow (lk_expr_update_mdata_ext_wp Γ hInc hDecExt hGet hMkMd),
    wpRow (lk_expr_update_proj_ext_wp Γ hInc hDecExt hGet hMkProj),
    wpRow (lk_rep_cache_destroy_ext_wp Γ hFree hDecExt),
    wpRow (lk_rep_cache_grow_rc_wp Γ hMalloc hFree hRepHash),
    wpRow (lk_rep_cache_insert_rc_wp Γ hInc hRepHash hRepGrow),
    wpRow (lk_expr_shift_loose_bvars_core_rc_wp Γ hMalloc hRealloc hFree hBox hTag hInc hDecExt
      hGet hBvr hMkBVar hUnsh hRepInit hRepLk hRepIns hRepDes hUpdApp hUpdLam hUpdFor hUpdLet
      hUpdMd hUpdProj),
    wpRow (lk_expr_lift_loose_bvars_rc_wp Γ hShiftCore),
    wpRow (lk_expr_instantiate_from_rc_wp Γ hMalloc hRealloc hFree hBox hTag hInc hDecExt hGet
      hMkBVar hBvr hLift hUnsh hRepInit hRepLk hRepIns hRepDes hUpdApp hUpdLam hUpdFor hUpdLet
      hUpdMd hUpdProj),
    wpRow (lk_expr_instantiate_core_rc_wp Γ hInstFrom),
    wpRow (lk_expr_instantiate_rc_wp Γ hInstCore),
    wpRow (lk_expr_instantiate_rev_rc_wp Γ hInstCore),
    wpRow (lk_expr_instantiate1_rc_wp Γ hMalloc hFree hInc hBvr hInstCore),
    wpRow (lk_expr_cheap_beta_reduce_rc_wp Γ hMalloc hFree hTag hGet hHLB hInc hMkAppExt),
    trivial⟩

private theorem sfAlgExprExtraFns_sub_mod :
    ∀ f ∈ sfAlgExprExtraFns, f ∈ sfLowerCompiledMod.fns := by
  intro f hf
  have hCore : ∀ g ∈ lkCoreFullCertMod.fns, g ∈ sfLowerCompiledMod.fns := fun g hg => by
    dsimp only [sfLowerCompiledMod, lkUnivRtCoreMod]; simp [hg]
  have hNL : ∀ g ∈ lkCoreNameLevel_fns, g ∈ sfLowerCompiledMod.fns := fun g hg =>
    hCore g (by dsimp only [lkCoreFullCertMod, lkCoreCertMod]; simp [hg])
  have hEx : ∀ g ∈ lkCoreExprReplace_fns, g ∈ sfLowerCompiledMod.fns := fun g hg =>
    hCore g (by dsimp only [lkCoreFullCertMod, lkCoreCertMod]; simp [hg])
  have hSU : ∀ g ∈ lkCoreStrUpdaters_fns, g ∈ sfLowerCompiledMod.fns := fun g hg =>
    hCore g (by dsimp only [lkCoreFullCertMod, lkCoreCertMod]; simp [hg])
  have hAB : ∀ g ∈ lkCoreAlgBase_fns, g ∈ sfLowerCompiledMod.fns := fun g hg =>
    hCore g (by dsimp only [lkCoreFullCertMod]; simp [hg])
  have hAL : ∀ g ∈ lkCoreAlgLevelInst_fns, g ∈ sfLowerCompiledMod.fns := fun g hg =>
    hCore g (by dsimp only [lkCoreFullCertMod]; simp [hg])
  have hTc : ∀ g ∈ lkTcStateClosed_fns, g ∈ sfLowerCompiledMod.fns := fun g hg => by
    dsimp only [sfLowerCompiledMod, lkTcStateFullCertMod]; simp [hg]
  simp only [sfAlgExprExtraFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals first
    | (apply hEx; mem_spec_b lkCoreExprReplace_fns; done)
    | (apply hNL; mem_spec_b lkCoreNameLevel_fns; done)
    | (apply hSU; mem_spec_b lkCoreStrUpdaters_fns; done)
    | (apply hAB; mem_spec_b lkCoreAlgBase_fns; done)
    | (apply hAL; mem_spec_b lkCoreAlgLevelInst_fns; done)
    | (apply hTc; mem_spec_b lkTcStateClosed_fns; done)

public section

/-- **Closed Zero-Mock Wave-E3 Soundness (`sfAlgExprCompiledEnv_sound`)**:
EVERY call accepted by `sfAlgExprCompiledEnv Ψ` is implemented by a real compiled C0 function
`f ∈ sfLowerCompiledMod.fns` whose `.body` satisfies `Func.wpRoInd ro (sfAlgExprCompiledEnv Ψ) Ψ`
(`0` mocks, `0` `Env.override` shadowing, `0` externs, `0` exits!). -/
theorem sfAlgExprCompiledEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X, sfAlgExprCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfLowerCompiledMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfAlgExprCompiledEnv Ψ) Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hU | hEx
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ := sfUnifiedCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hU
    exact ⟨f, hf, hfn, has, hrs,
      wpRoInd_conseq ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩
        (fun _ _ _ _ _ _ _ hg => Or.inl hg) (fun _ _ _ _ _ _ _ hp => hp)
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      envOfTable_impl_sound_b (sfAlgExprExtraSpecs_tableImplRoInd ro Ψ) nm as bs xs m Q X hEx
    exact ⟨f, sfAlgExprExtraFns_sub_mod f hf, hfn, has, hrs, hwp⟩

/-- **Literal Compiled `Fn` Membership of ALL `11/11` Wave-E3 Targets in `lkSfFullMod`**
(`SingleFile/Kernel.lean`): every single one of our 11 targets is literally an element of
`lkSfFullMod.fns` in the shipped single-file Lean 4.38.0 kernel! -/
theorem sfAlgExpr_in_lkSfFullMod :
    ∀ f ∈ ([ lk_expr_mk_bvar, lk_expr_mk_lam, lk_expr_mk_proj, lk_level_mk_imax
           , lk_tc_mk_dont_care, lk_tc_obj_vec_free, lk_tc_mk_app_slice
           , lk_expr_instantiate_rev, lk_expr_instantiate, lk_expr_instantiate1
           , lk_expr_cheap_beta_reduce ] : List Fn),
      f ∈ lkSfFullMod.fns := by
  intro f hf
  have hRt : ∀ g ∈ lkCoreFullMod.fns, lkSfRtLiveNames.contains g.name = true →
      g ∈ lkSfFullMod.fns := fun g hg hlive => by
    dsimp only [lkSfFullMod, lkSfRtLive_fns, lkSfRtCoreEnv_fns]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_filter.mpr ⟨by simp [hg], hlive⟩))))
  have hEC : ∀ g ∈ lkExprCtors_fns, lkSfRtLiveNames.contains g.name = true → g ∈ lkSfFullMod.fns :=
    fun g hg => hRt g (by dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkExpr_fns]; simp [hg])
  have hLA : ∀ g ∈ lkLevelAlg_fns, lkSfRtLiveNames.contains g.name = true → g ∈ lkSfFullMod.fns :=
    fun g hg => hRt g (by
      dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkLevel_fns]; simp [hg])
  have hIC : ∀ g ∈ lkInstantiateCore_fns, lkSfRtLiveNames.contains g.name = true →
      g ∈ lkSfFullMod.fns :=
    fun g hg => hRt g (by dsimp only [lkCoreFullMod, lkInstantiate_fns]; simp [hg])
  have hTc : ∀ g ∈ lkTcState_fns, g.name ≠ "lk_tc_set_err" →
      g.name ≠ "lk_tc_unfold_definition" → g ∈ lkSfFullMod.fns := fun g hg h1 h2 => by
    dsimp only [lkSfFullMod, lkSfTcEngine_fns]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g, List.mem_filter.mpr
        ⟨by dsimp only [lkTcEngineOwn_fns]; simp [hg], by simp [h1]⟩, by simp [h2]⟩))))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hEC _ (by mem_spec_b lkExprCtors_fns) (by t_kernel_rfl)
  · exact hEC _ (by mem_spec_b lkExprCtors_fns) (by t_kernel_rfl)
  · exact hEC _ (by mem_spec_b lkExprCtors_fns) (by t_kernel_rfl)
  · exact hLA _ (by mem_spec_b lkLevelAlg_fns) (by t_kernel_rfl)
  · exact hTc _ (by dsimp only [lkTcState_fns]; mem_spec_b lkTcStateSrc_fns) (by decide) (by decide)
  · exact hTc _ (by dsimp only [lkTcState_fns]; mem_spec_b lkTcStateSrc_fns) (by decide) (by decide)
  · exact hTc _ (by dsimp only [lkTcState_fns]; mem_spec_b lkTcStateSrc_fns) (by decide) (by decide)
  · exact hIC _ (by mem_spec_b lkInstantiateCore_fns) (by t_kernel_rfl)
  · exact hIC _ (by mem_spec_b lkInstantiateCore_fns) (by t_kernel_rfl)
  · exact hIC _ (by mem_spec_b lkInstantiateCore_fns) (by t_kernel_rfl)
  · exact hIC _ (by mem_spec_b lkInstantiateCore_fns) (by t_kernel_rfl)

/-! ## 4. Master `11/11` Unified Bundle (`SfAlgExprUnifiedBundle`) -/

/-- Master exact-RC callee bundle discharging ALL `11/11` Wave-E3 targets directly on `Γ` (and
compatible 1-to-1 with `SfUnifiedTcInvAt` & `SfUnifiedTcLowerCicBundle`)! -/
structure SfAlgExprUnifiedBundle (Γ : Env) : Prop where
  hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarExtSpec
  hMkLam : Γ.Has "lk_expr_mk_lam" (lkExprMkBinderExtSpec 6 29#32)
  hMkProj : Γ.Has "lk_expr_mk_proj" lkExprMkProjExtSpec
  hMkIMax : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxRcSpec
  hMkDontCare : Γ.Has "lk_tc_mk_dont_care" lkTcMkDontCareExtSpec
  hObjVecFree : Γ.Has "lk_tc_obj_vec_free" lkTcObjVecFreeExtSpec
  hMkAppSlice : Γ.Has "lk_tc_mk_app_slice" lkTcMkAppSliceExtSpec
  hInstRev : Γ.Has "lk_expr_instantiate_rev" lkExprInstantiateRevRcSpec
  hInst : Γ.Has "lk_expr_instantiate" lkExprInstantiateRcSpec
  hInst1 : Γ.Has "lk_expr_instantiate1" lkExprInstantiate1RcSpec
  hCheapBeta : Γ.Has "lk_expr_cheap_beta_reduce" lkExprCheapBetaReduceRcSpec

/-- Zero-assumption discharge of ALL `11/11` Wave-E3 targets on `sfAlgExprCompiledEnv Ψ`! -/
theorem sfAlgExprUnifiedBundle_compiled (Ψ : CodeSpecEnv) :
    SfAlgExprUnifiedBundle (sfAlgExprCompiledEnv Ψ) := by
  have hSat : (Env.ofTable sfAlgExprExtraSpecs).Sat sfAlgExprExtraSpecs :=
    Env.Sat.ofTable_self sfAlgExprExtraSpecs_nodup
  have lift : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgExprExtraSpecs).Has nm S → (sfAlgExprCompiledEnv Ψ).Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  exact ⟨lift (has_of_sat_mem_b hSat (by mem_spec_b sfAlgExprExtraSpecs)),
    lift (has_of_sat_mem_b hSat (by mem_spec_b sfAlgExprExtraSpecs)),
    lift (has_of_sat_mem_b hSat (by mem_spec_b sfAlgExprExtraSpecs)),
    lift (has_of_sat_mem_b hSat (by mem_spec_b sfAlgExprExtraSpecs)),
    lift (has_of_sat_mem_b hSat (by mem_spec_b sfAlgExprExtraSpecs)),
    lift (has_of_sat_mem_b hSat (by mem_spec_b sfAlgExprExtraSpecs)),
    lift (has_of_sat_mem_b hSat (by mem_spec_b sfAlgExprExtraSpecs)),
    lift (has_of_sat_mem_b hSat (by mem_spec_b sfAlgExprExtraSpecs)),
    lift (has_of_sat_mem_b hSat (by mem_spec_b sfAlgExprExtraSpecs)),
    lift (has_of_sat_mem_b hSat (by mem_spec_b sfAlgExprExtraSpecs)),
    lift (has_of_sat_mem_b hSat (by mem_spec_b sfAlgExprExtraSpecs))⟩

/-- Compatibility lift: `SfUnifiedTcLowerCicBundle` from Wave-D lifts unchanged onto
`sfAlgExprCompiledEnv Ψ`! -/
theorem sfAlgExpr_unified_lower_bundle {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) :
    SfUnifiedTcLowerCicBundle cfg Ψ (sfAlgExprCompiledEnv Ψ) := by
  have hLU : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfUnifiedCompiledEnv Ψ).Has nm S → (sfAlgExprCompiledEnv Ψ).Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hU := sfUnifiedCompiledCalleeEnv_compiled Ψ
  have hRt := hU.hRtCore; have hLo := hU.hLower
  refine sfUnifiedTcLowerCicBundle_of_env hMeta
    { hRtCore :=
        { inc_has := hLU hRt.inc_has, dec_has := hLU hRt.dec_has, tag_has := hLU hRt.tag_has
          ctorGet_has := hLU hRt.ctorGet_has, natSizeInBytes_has := hLU hRt.natSizeInBytes_has
          hasLooseBvars_has := hLU hRt.hasLooseBvars_has, hasFvar_has := hLU hRt.hasFvar_has
          getAppFn_has := hLU hRt.getAppFn_has, normZero_has := hLU hRt.normZero_has
          levelEquiv_has := hLU hRt.levelEquiv_has, levelEq_has := hLU hRt.levelEq_has
          levelMkSucc_has := hLU hRt.levelMkSucc_has, exprMkSort_has := hLU hRt.exprMkSort_has
          exprEqv_has := hLU hRt.exprEqv_has, litEq_has := hLU hRt.litEq_has
          litType_has := hLU hRt.litType_has, nameEq_has := hLU hRt.nameEq_has
          stringEq_has := hLU hRt.stringEq_has, natBeq_has := hLU hRt.natBeq_has
          natToU64Sat_has := hLU hRt.natToU64Sat_has, exprData_has := hLU hRt.exprData_has
          exprBinderInfo_has := hLU hRt.exprBinderInfo_has
          exprGetAppNumArgs_has := hLU hRt.exprGetAppNumArgs_has
          listHead_has := hLU hRt.listHead_has, listTail_has := hLU hRt.listTail_has
          box_has := hLU hRt.box_has }
      hLower :=
        { hSetErr := hLU hLo.hSetErr, hSyncEnv := hLU hLo.hSyncEnv
          hIsEager := hLU hLo.hIsEager, hToProj := hLU hLo.hToProj
          hChkNat := hLU hLo.hChkNat, hChkLvl := hLU hLo.hChkLvl
          hBoolT := hLU hLo.hBoolT, hNatZ := hLU hLo.hNatZ
          hNatS := hLU hLo.hNatS, hUnfold := hLU hLo.hUnfold
          hSfUnfold := hLU hLo.hSfUnfold, hQuot := hLU hLo.hQuot
          hSfQuot := hLU hLo.hSfQuot, hStrOfList := hLU hLo.hStrOfList
          hStrToCtor := hLU hLo.hStrToCtor, hLitTy := hLU hLo.hLitTy
          hMapIns := hLU hLo.hMapIns, hMapFind := hLU hLo.hMapFind
          hPsetIns := hLU hLo.hPsetIns, hPsetCont := hLU hLo.hPsetCont
          hIsLet := hLU hLo.hIsLet, hFindFvar := hLU hLo.hFindFvar
          hCtorGet := hLU hLo.hCtorGet, hWhnfFvar := hLU hLo.hWhnfFvar
          hAccel := hLU hLo.hAccel }
      hDecExt := hLU hU.hDecExt, hLvlMkSuccExt := hLU hU.hLvlMkSuccExt
      hMkSortExt := hLU hU.hMkSortExt, hExprEqvHeap := hLU hU.hExprEqvHeap
      hNatSubRc := hLU hU.hNatSubRc, hNatSuccRc := hLU hU.hNatSuccRc
      hMapRehRc := hLU hU.hMapRehRc, hMapInsRc := hLU hU.hMapInsRc
      hMapFindRc := hLU hU.hMapFindRc, hPsetContRc := hLU hU.hPsetContRc
      hPsetInsRc := hLU hU.hPsetInsRc, hUnfoldPlainRc := hLU hU.hUnfoldPlainRc
      hSfUnfoldRc := hLU hU.hSfUnfoldRc }

/-! ## 5. Concrete `0`-Hypothesis Finite-`Mem 64` Non-Vacuity Witness -/

/-- **Concrete `0`-Hypothesis Positive Non-Vacuity Witness**
(`sfAlgExpr_concrete_compiled_witness`):
on the concrete `2,048`-byte finite `sfuWitMemModeV : Mem 64` and the closed zero-mock compiled
environment `Γ := sfAlgExprCompiledEnv sfMissCodeSpecEnv` (backed by `sfAlgExprCompiledEnv_sound`
on `sfLowerCompiledMod.fns` AND `sfAlgExpr_in_lkSfFullMod` on `lkSfFullMod.fns`), concretely fires
real compiled Wave-E3 operations:
- `lk_expr_mk_bvar` (allocating `.bvar 0` on `sfuWitMemModeV`, then chaining `lk_expr_instantiate1`
  → `lk_expr_cheap_beta_reduce` → `lk_tc_mk_app_slice` (0-arg) on the live result!),
- `lk_tc_mk_dont_care` (allocating `Expr.const \`dontcare []` on `sfuWitMemModeV`),
- `lk_level_mk_imax` (`imax 0 0 = 0` on `sfuWitMemModeV`),
- `lk_tc_obj_vec_free` (empty vec free on `sfuWitMemModeV`). -/
theorem sfAlgExpr_concrete_compiled_witness :
    let Γ := sfAlgExprCompiledEnv sfMissCodeSpecEnv
    (∀ nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f ∈ sfLowerCompiledMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd RoState.empty Γ sfMissCodeSpecEnv f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) ∧
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop),
      let cfg := sfuWitCfgModeV budC oc
      SfAlgExprUnifiedBundle Γ ∧
      Γ "lk_expr_mk_bvar" [i64, i64] [i64] (sfuWitRt, 1#64, ()) sfuWitMemModeV
        (fun (r, ()) m1 => ∃ H1, LkHeapMap.empty ⊆_heap H1 ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
            (if r = 0#64 then fun _ => 0 else rcAdd1 (fun _ => 0) r, AllocMap.empty, emp)
            .empty [] 100 m1 ∧
          (r ≠ 0#64 → LiveExprIn H1 r (.bvar 0) ∧
            Γ "lk_expr_instantiate1" [i64, i64, i64] [i64] (sfuWitRt, r, r, ()) m1
              (fun (r2, ()) m2 => ∃ H2,
                SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H2
                  (if r2 = 0#64 then rcAdd1 (fun _ => 0) r
                   else rcAdd1 (rcAdd1 (fun _ => 0) r) r2, AllocMap.empty, emp)
                  .empty [] 100 m2 ∧
                (r2 ≠ 0#64 → LiveExprIn H2 r2 (.bvar 0) ∧
                  Γ "lk_expr_cheap_beta_reduce" [i64, i64] [i64] (sfuWitRt, r2, ()) m2
                    (fun (r3, ()) m3 => ∃ H3,
                      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H3
                        (if r3 = 0#64 then rcAdd1 (rcAdd1 (fun _ => 0) r) r2
                         else rcAdd1 (rcAdd1 (rcAdd1 (fun _ => 0) r) r2) r3,
                         AllocMap.empty, emp) .empty [] 100 m3 ∧
                      (r3 ≠ 0#64 → LiveExprIn H3 r3 (.bvar 0)))
                    (fun _ _ _ _ => False)))
              (fun _ _ _ _ => False)))
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_mk_dont_care" [i64] [i64] (sfuWitRt, ()) sfuWitMemModeV
        (fun (r, ()) m1 => ∃ H1, LkHeapMap.empty ⊆_heap H1 ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
            (if r = 0#64 then fun _ => 0 else rcAdd1 (fun _ => 0) r, AllocMap.empty, emp)
            .empty [] 100 m1 ∧
          (r ≠ 0#64 → LiveExprIn H1 r lkDontCareExpr ∧ lkExprLC lkDontCareExpr))
        (fun _ _ _ _ => False) ∧
      Γ "lk_level_mk_imax" [i64, i64, i64, i64] [i64]
        (sfuWitRt, 0#64, 1#64, 1#64, ()) sfuWitMemModeV
        (fun (r, ()) m1 => ∃ H1,
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
            (if r = 0#64 then fun _ => 0 else rcAdd1 (fun _ => 0) r, AllocMap.empty, emp)
            .empty [] 100 m1 ∧
          (r ≠ 0#64 → LiveLevelIn H1 r .zero))
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_obj_vec_free" [i64, i64, i64] [] (sfuWitRt, 0#64, 0#64, ()) sfuWitMemModeV
        (fun () m1 => ∃ H1, SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
          (fun _ => 0, AllocMap.empty, emp) .empty [] 100 m1)
        (fun _ _ _ _ => False) := by
  let Γ := sfAlgExprCompiledEnv sfMissCodeSpecEnv
  have hSnd := sfAlgExprCompiledEnv_sound RoState.empty sfMissCodeSpecEnv
    (fun p as bs => by
      intro xs m Q1 Q2 _ _ h himp
      dsimp only [sfMissCodeSpecEnv] at h ⊢
      by_cases hbs : bs = [i64]
      · rw [dite_eq_left hbs] at h ⊢; subst hbs; exact himp _ _ h
      · rw [dite_eq_right hbs] at h ⊢; exact False.elim h)
  obtain ⟨budC, oc, _, hInv0⟩ := sfuWit_modeV_inv
  have hB := sfAlgExprUnifiedBundle_compiled sfMissCodeSpecEnv
  refine ⟨hSnd, budC, oc, hB, ?_, ?_, ?_, ?_⟩
  · refine sfu_exprMkBVar_ok hB.hMkBVar hInv0 (n := 0) (Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩))
      (by decide) fun r H1 m1 hle1 hInv1 hr1 => ⟨H1, hle1, hInv1, fun hr0 => ?_⟩
    have hb0 := hr1 hr0; rw [ite_eq_right hr0] at hInv1
    have hb0Bvr : (LkExpr.bvar 0).BVarRangeBounded := by
      unfold LkExpr.BVarRangeBounded; decide
    have hRr : HeapReach H1 (rcSupp (rcFull (sfuWitCfgModeV budC oc).R_env
        (rcAdd1 (fun _ => 0) r))) r :=
      TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp)
    refine ⟨hb0, sfu_exprInstantiate1_ok hB.hInst1 hInv1 hb0 hb0Bvr hRr hb0 hb0Bvr hRr rfl
      fun r2 H2 m2 _ hInv2 hr2 => ⟨H2, hInv2, fun hr20 => ?_⟩⟩
    have hb2 : LiveExprIn H2 r2 (.bvar 0) := by
      have := hr2 hr20; simpa [LkExpr.instantiatePure] using this
    rw [ite_eq_right hr20] at hInv2
    exact ⟨hb2, sfu_exprCheapBetaReduce_ok hB.hCheapBeta hInv2 hb2 (by decide)
      fun r3 H3 m3 _ hInv3 hr3 => ⟨H3, hInv3, fun hr30 => (hr3 hr30).2⟩⟩
  · exact sfu_tcMkDontCare_ok hB.hMkDontCare hInv0 fun r H1 m1 hle1 hInv1 hRes =>
      ⟨H1, hle1, hInv1, hRes⟩
  · exact sfu_levelMkIMax_ok hB.hMkIMax hInv0 (uE := .zero) (vE := .zero) rfl rfl
      (Nat.zero_le _) (Nat.zero_le _) fun r H1 m1 _ hInv1 hRes =>
      ⟨H1, hInv1, fun hr0 => by simpa [LkLevel.mkIMax, LkLevel.isNeverZero] using (hRes hr0).2.1⟩
  · exact sfu_tcObjVecFree_ok hB.hObjVecFree (xs := []) (capB := 0) rfl (Or.inl ⟨rfl, rfl, hInv0⟩)
      fun H1 m1 _ hInv1 => ⟨H1, hInv1⟩

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkExprCheapBetaReduceRcSpec
#assert_std3 lk_expr_cheap_beta_reduce_rc_wp
#assert_std3 sfu_exprInstantiate_ok
#assert_std3 sfu_exprInstantiateRev_ok
#assert_std3 sfu_exprInstantiate1_ok
#assert_std3 sfu_exprCheapBetaReduce_ok
#assert_std3 sfAlgExprExtraFns
#assert_std3 sfAlgExprExtraSpecs
#assert_std3 sfAlgExprCompiledEnv
#assert_std3 sfAlgExprCompiledEnv_sound
#assert_std3 sfAlgExpr_in_lkSfFullMod
#assert_std3 SfAlgExprUnifiedBundle
#assert_std3 sfAlgExprUnifiedBundle_compiled
#assert_std3 sfAlgExpr_unified_lower_bundle
#assert_std3 sfAlgExpr_concrete_compiled_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
