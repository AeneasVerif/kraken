/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInst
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
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inclusive-MPZ Cheap Beta Reduction WP (`SingleFile/UnivMpzBoundLeBeta`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) real compiled C0 WP soundness
proof of `lk_expr_cheap_beta_reduce` over `LkAlgHeapInvLe`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBeta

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
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore hiding LkRcDfsLoopMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInst
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (LkHeapMpzBoundLe LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstAsc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInst
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeBeta leaked arch imports: {arch.toList}"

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore hiding LkRcDfsLoopMem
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

/-! ## 1. Target #11 (`lk_expr_cheap_beta_reduce`) on `LkTwoZoneExtInv` + `LkAlgHeapInvLe` -/

public section

/-- Target #11 (`lk_expr_cheap_beta_reduce`): exact-RC WP spec directly on `LkTwoZoneExtInv` +
`LkAlgHeapInvLe` (preserving fixed `M`, exact `if r = 0 then R else rcAdd1 R r`, and `H ⊆_heap H'`
unconditionally on ALL branches including OOM!). -/
@[expose] def lkExprCheapBetaReduceLeSpec : Spec [i64, i64] [i64] :=
  fun (rt, e, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap)
      (le : LkExpr) (F : Mem 64 → Prop),
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧
      LiveExprIn H e le ∧ lkExprAppNumArgs le < 2 ^ 61 ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', H ⊆_heap H' →
        LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → LiveExprIn H' r (lkExprCheapBetaReduce le)) → Q (r, ()) m'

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
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgHeapInvLe M H R) (he : LiveExprIn H p e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if lkDataLooseBVarRange e.data ≠ 0 then 1#32 else 0#32, ()) m) :
    lkExprHasLooseBVarsSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨hdr, R0, hmem⟩ := lkLiveHeapInv_extract_expr_data hinv he
  exact ⟨hdr, e.data, R0, hmem, hQ⟩

private theorem cb_bvar_idx_ok {M : Nat} {rt p : BitVec 64} {i : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hSt : LkAlgHeapInvLe M H R) (he : LiveExprIn H p (.bvar i))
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
    exact tz_ctor_get_ok_le hSt hc (idx := 0#32) (by simp) hm (hQ _ hsc hunb)
  · unfold lkExprMaxBvr at hiLt; unfold lkMaxSmallNat at hgt; omega
  · cases hp

private theorem cb_inc_ret_wp {Γ : Env} {M : Nat} {rt p : BitVec 64} {le le0 : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hSt : LkAlgHeapInvLe M H R) (hp : LiveExprIn H p le) (heq : lkExprCheapBetaReduce le0 = le)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkExprCheapBetaReduce le0)) → Q (r, ()) m') :
    wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var p, ())
      fun _ => .ret (.var p, ())) m := by
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkAlgLe_inc hSt (liveExprIn_liveObjAt hp) hm fun m1 hle1 hSt1 hm1 => ?_
  have hpNe := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hp).1
  exact FC.Head.head_wp_ret rfl (hQ p _ m1 hle1 (by rw [ite_eq_right hpNe]; exact hSt1) hm1
    fun _ => heq ▸ liveExprIn_mono hle1 hp)

private theorem cb_fold_loop_rc_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    {M : Nat} {rt raw headP remBv : BitVec 64} {H0 H1 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {le0 headE : LkExpr} {tailEs : List LkExpr} {tailPs : List (BitVec 64)}
    {cap : Nat} {F : Mem 64 → Prop} {m3 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr0 : LkExtFramed ext F) (hPinBase : LkPinBase H0 R)
    (hrawNe : raw ≠ 0#64) (hrawNone : ext raw = none)
    (hcapLe : remBv.toNat * 8 ≤ cap) (hcapLt : cap < 2 ^ 64) (hcapPos : 0 < cap)
    (hrem61 : remBv.toNat < 2 ^ 61)
    (hPin01 : LkHeapPin H0 H1) (hSt1 : LkAlgHeapInvLe M H1 (rcAdd1 R headP))
    (hheadR : LiveExprIn H0 headP headE)
    (hfa : cbListRel (fun e p => LiveExprIn H0 p e) tailEs tailPs)
    (htailLen : tailEs.length = remBv.toNat)
    (hfoldEq : tailEs.foldl LkExpr.app headE = lkExprCheapBetaReduce le0)
    (hm3 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext.insert raw cap) ⋆ array64 raw tailPs ⋆
      region (raw + BitVec.ofNat 64 (remBv.toNat * 8)) (cap - remBv.toNat * 8) ⋆ F) m3)
    (hQ : ∀ r H' m', H0 ⊆_heap H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkExprCheapBetaReduce le0)) → Q (r, ()) m') :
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
    (fun st => LkHeapPin H0 st.2.2.1 ∧ LkAlgHeapInvLe M st.2.2.1 (rcAdd1 R st.2.1) ∧
      st.1.toNat ≤ remBv.toNat ∧ LiveExprIn st.2.2.1 st.2.1 st.2.2.2 ∧
      (tailEs.drop st.1.toNat).foldl LkExpr.app st.2.2.2 = lkExprCheapBetaReduce le0)
    (fun st => LkTwoZoneExtInv rt st.2.2.1 LkPersistMap.empty ext1) Ftail
    (fun _L hL => hL (0#64, headP, H1, headE) m3
      ⟨hPin01, hSt1, Nat.zero_le _, liveExprIn_mono hPin01.1 hheadR, by simpa using hfoldEq⟩
      (by dsimp only [Ftail, ext1]; fperm hm3))
    fun _L ⟨jBv, accP, Hc, accE⟩ m4 ⟨hPin0c, hStc, hjLe, haccR, haccFold⟩ hm4 ih5 => ?_
  dsimp only [Blocks.get] at hPin0c hStc hjLe haccR haccFold hm4 ⊢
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
    refine lkAlgLe_inc hStc (liveExprIn_liveObjAt (liveExprIn_mono hPin0c.1 harg0)) hm4
      fun m5 hleInc hSt5 hm5 => ?_
    have hld2 : loadVal m5 i64 (raw + jBv * 8#64) = some (tailPs[jBv.toNat]'(by omega)) := by
      rw [bv64_mul8_d]
      exact loadVal_array64_at_d (p := raw) (xs := tailPs) (i := jBv.toNat) (by omega) (by omega)
        (by dsimp only [Ftail] at hm5; fperm hm5)
    have hPin05 := lkHeapPin_incAtN (tailPs[jBv.toNat]'(by omega)) hPin0c
    apply FC.Head.head_wp_mul rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply FC.Head.head_wp_load rfl hld2
    apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
    refine lkAlgLe_expr_mk_app hFr1 hPinBase hPin05 (fun _ => Nat.le_refl _) hSt5
      (liveExprIn_mono hleInc haccR) (liveExprIn_mono hPin05.1 harg0) hm5
      fun acc' H6 m6 hPin06 _ _ hSt6 hm6 hres' => ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    by_cases hacc0 : acc' = 0#64
    · subst hacc0; rw [ite_eq_left rfl] at hSt6; clear ih5
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_free_buf hrawNe hcapPos (AllocMap.insert_self ext raw cap)
        hFrFree (hpackReg hm6) fun m7 hm7 => ?_
      rw [allocMap_er_ins_d hrawNone] at hm7
      exact FC.Head.head_wp_ret rfl (hQ 0#64 H6 m7 hPin06.1
        (by rw [ite_eq_left rfl]; exact hSt6) hm7 fun h => absurd rfl h)
    · rw [ite_eq_right hacc0] at hSt6
      refine ⟨fun ht => absurd (ht.symm.trans (beq_false_of_ne hacc0)) (by decide), fun _ => ?_⟩
      obtain ⟨_, haccR'⟩ := hres' hacc0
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
        ⟨hPin06, hSt6, by dsimp only; rw [hj1]; omega, haccR', hfold'⟩ hm6)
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
    exact FC.Head.head_wp_ret rfl (hQ accP Hc m5 hPin0c.1
      (by rw [ite_eq_right haccNe]; exact hStc) hm5 fun _ => haccFin ▸ haccR)

private theorem cb_fill_loop_rc_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    {M : Nat} {rt e0 raw headP remBv : BitVec 64} {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {le0 headE : LkExpr} {finalI cap : Nat} {F : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr0 : LkExtFramed ext F) (hPinBase : LkPinBase H0 R) (hSt0 : LkAlgHeapInvLe M H0 R)
    (hrawNe : raw ≠ 0#64) (hrawNone : ext raw = none)
    (hcapLe : remBv.toNat * 8 ≤ cap) (hcapLt : cap < 2 ^ 64) (hcapPos : 0 < cap)
    (hnargs61 : (lkExprAppArgs le0).length < 2 ^ 61)
    (hfiLe : finalI ≤ (lkExprAppArgs le0).length)
    (hremEq : remBv.toNat = (lkExprAppArgs le0).length - finalI)
    (hre0 : LiveExprIn H0 e0 le0) (hheadR : LiveExprIn H0 headP headE)
    (hfoldEq : ((lkExprAppArgs le0).drop finalI).foldl LkExpr.app headE = lkExprCheapBetaReduce le0)
    (hm1 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext.insert raw cap) ⋆ region raw cap ⋆ F) m1)
    (hQ : ∀ r H' m', H0 ⊆_heap H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkExprCheapBetaReduce le0)) → Q (r, ()) m') :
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
    refine tz_ctor_get_ok_le hSt0 hc (idx := 1#32) (by simp) hm2w ?_
    rw [wp_store]; dsimp only [Arg.val]
    obtain ⟨hok, hm3⟩ := store_cell64 argP (by rw [hmul8]; fperm hm2w :
      (cell64 (raw + (kBv - 1#64) * 8#64) oldW ⋆ _) m2)
    refine ⟨hok, ?_⟩
    let m3 := storeMem m2 i64 (raw + (kBv - 1#64) * 8#64) argP
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    have hm3w : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
        (cell64 (raw + (kBv - 1#64) * 8#64) argP ⋆ region raw ((kBv - 1#64).toNat * 8) ⋆
         array64 (raw + BitVec.ofNat 64 (kBv.toNat * 8)) tailPs ⋆ Frest)) m3 := by fperm hm3
    refine tz_ctor_get_ok_le hSt0 hc (idx := 0#32) (by simp) hm3w ?_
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
    refine lkAlgLe_inc hSt0 (liveExprIn_liveObjAt hheadR) (by fperm hm2)
      fun m3 _ hSt1 hm3 => ?_
    exact cb_fold_loop_rc_wp hFree hInc hMkApp hFr0 hPinBase hrawNe hrawNone hcapLe hcapLt hcapPos
      (by omega) (lkHeapPin_incAtN headP (lkHeapPin_refl H0)) hSt1 hheadR hfa
      (by rw [List.length_drop]; omega) hfoldEq
      (by dsimp only [Frest] at hm3; fperm hm3) hQ

private theorem cb_bvar_walk_rc_wp {Γ : Env} (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {M : Nat} {rt e0 stInit : BitVec 64} {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {le0 : LkExpr} {F : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Post [i64]} {X : XPost} {J2 : Cont [i64]}
    (hSt0 : LkAlgHeapInvLe M H0 R) (hstLt : stInit.toNat < (lkExprAppArgs le0).length)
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
    refine tz_ctor_get_ok_le hSt0 hc (idx := 0#32) (by simp) hm0 ?_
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
    refine tz_ctor_get_ok_le hSt0 hc (idx := 1#32) (by simp) hm0 ?_
    exact FC.Head.head_wp_jump rfl rfl (hJ hP (haS ▸ hhP))

public section

/-- Target #11 (`lk_expr_cheap_beta_reduce`): real compiled C0 WP on `LkTwoZoneExtInv` +
`LkAlgHeapInvLe`! -/
theorem lk_expr_cheap_beta_reduce_le_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hHLB : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec) :
    ∀ xs m Q X, lkExprCheapBetaReduceLeSpec xs m Q X →
      Func.wp Γ lk_expr_cheap_beta_reduce.body xs m Q X := by
  dsimp [lk_expr_cheap_beta_reduce]; rintro ⟨rt, e0, ⟨⟩⟩ m0 Q X
    ⟨M, H0, R0', ext, le0, F, hFr0, hSt0', hre0, hnargsLt, hm0, hQ'⟩
  obtain ⟨R0, hR0Le, hPinBase, hSt0, _⟩ := lkPinBase_of_algLe hSt0'
  have hQ : ∀ r H' m', H0 ⊆_heap H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R0 else rcAdd1 R0 r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkExprCheapBetaReduce le0)) → Q (r, ()) m' :=
    fun r H' m' hle hSt' hm' hr => hQ' r H' m' hle
      (lkAlgLe_weaken_R (fun q => by by_cases h : r = 0#64 <;> simp [h, rcAdd1, hR0Le q]) hSt')
      hm' hr
  unfold Func.wp lk_expr_cheap_beta_reduce_body
  have hnargsEq := cbAppArgs_len le0
  have hnargs61 : (lkExprAppArgs le0).length < 2 ^ 61 := hnargsEq ▸ hnargsLt
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine tz_expr_tag_ok_le hSt0 hre0 hm0 ?_; apply FC.Head.head_wp_cmp_ne rfl rfl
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
    refine tz_expr_tag_ok_le hSt0 hfnR hm0 ?_; apply FC.Head.head_wp_cmp_eq rfl rfl
    by_cases hFnApp : ∃ fa aa, fnE = .app fa aa
    · rcases hFnApp with ⟨fa, aa, rfl⟩
      rw [show lkExprTag (.app fa aa) = 5#32 from rfl]
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      rcases hfnR with ⟨fnp', _, hc, hfnp', _⟩
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok_le hSt0 hc (idx := 0#32) (by simp) hm0 ?_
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
      refine tz_expr_tag_ok_le hSt0 hfnR hm0 ?_; apply FC.Head.head_wp_cmp_ne rfl rfl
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
              · exact ⟨fun _ => FC.Head.head_wp_ret rfl (hQ 0#64 H0 m1 (LkHeapLe.refl H0)
                    (by rw [ite_eq_left rfl]; exact hSt0) hm1 fun h => absurd rfl h),
                  fun hf => absurd hf (by decide)⟩
              · refine ⟨fun ht => absurd (ht.symm.trans (beq_false_of_ne hrawNe)) (by decide),
                  fun _ => ?_⟩
                rw [hshlTn] at hcapLe
                exact cb_fill_loop_rc_wp hFree hGet hInc hMkApp hFr0 hPinBase hSt0 hrawNe hrawNone
                  hcapLe (by omega) (by omega) hnargs61 hfiLe hremTn hre0 hheadR hfoldEq hm1 hQ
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
              refine tz_expr_tag_ok_le hSt0 hcurR hm0 ?_; apply FC.Head.head_wp_cmp_eq rfl rfl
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
          refine tz_expr_tag_ok_le hSt0 hcurR hm0 ?_; apply FC.Head.head_wp_cmp_eq rfl rfl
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
              refine tz_ctor_get_ok_le hSt0 hc (idx := 2#32) (by simp) hm0 ?_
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


end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkExprCheapBetaReduceLeSpec
#assert_std3 lk_expr_cheap_beta_reduce_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBeta
