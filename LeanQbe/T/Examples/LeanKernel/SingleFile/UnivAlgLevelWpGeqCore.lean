/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormSub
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
# Wave-E3 Real-Compiled `lk_level_is_geq_core` on `LkTwoZoneExtInv` (`UnivAlgLevelWpGeqCore`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) real compiled C0 WP proof of
`Core/Level.lean:lk_level_is_geq_core` on `LkTwoZoneExtInv` with:
- **ZERO `LkBaseWorld`** (works on ANY finite-RC heap `H`, including freshly normalized `nu`/`nv`!)
- **ZERO `lkLevelSize < 2^60` precondition** (`structDepth < 2^60` comes free from `LkHeapAlign16`!)
- **Read-only heap `H`** (exact `LkTwoZoneExtInv rt H LkPersistMap.empty ext` preservation!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpGeqCore

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
  (lkLevelMemDet_of_nat_det)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (liveCtor_objTag liveCtor_ctorGet)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (LkHeapMpzBoundWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormSub
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLevelWpGeqCore leaked arch imports: {arch.toList}"

local fc_simp_set! wpG := [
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

/-! ## 1. Determinism & Read-Only Constructor Helpers on `LkTwoZoneExtInv` -/

/-- Free determinism of `LiveLevelIn H p` on any `LkTwoZoneExtInv` heap with bounded MPZ. -/
theorem liveLevelIn_det_tz {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {u1 u2 : LkLevel}
    (hmpzB : LkHeapMpzBounded H)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (h1 : LiveLevelIn H p u1) (h2 : LiveLevelIn H p u2) : u1 = u2 := by
  have hwfH := (lkTwoZoneExt_align16 hm).to_heapWf
  obtain ⟨_, _, addrs, mR, hnd, hdom, hwfO, _, hObjs, _⟩ := lkTwoZoneExt_split_ro hm
  have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hmpzB hObjs
  exact lkLevelMemDet_of_nat_det hNC.2 p u1 u2
    (lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs h1)
    (lkHeapObjsMem_to_levelMemAt hdom hwfO hObjs h2)

/-- Direct `lk_ctor_get` extractors on read-only `LkTwoZoneExtInv` for `succ`/`max`/`imax`. -/
theorem lkTwoZoneExt_level_succ_arg_ro {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {u : LkLevel} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.succ u))
    (hQ : ∀ c, LiveLevelIn H c u → Q (c, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases hp with ⟨c, hc, hcL⟩
  exact lkCtorGetSpec_xfree _ _ _ _ _ (liveCtor_ctorGet (lkTwoZoneExt_to_liveHeapInv hm hcs) hc
    (i := 0) (v := c) (by simp) (by decide) rfl (hQ c hcL))

theorem lkTwoZoneExt_level_max_lhs_ro {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {l1 l2 : LkLevel} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.max l1 l2))
    (hQ : ∀ c, LiveLevelIn H c l1 → Q (c, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases hp with ⟨c0, _, hc, hc0, _⟩
  exact lkCtorGetSpec_xfree _ _ _ _ _ (liveCtor_ctorGet (lkTwoZoneExt_to_liveHeapInv hm hcs) hc
    (i := 0) (v := c0) (by simp) (by decide) rfl (hQ c0 hc0))

theorem lkTwoZoneExt_level_max_rhs_ro {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {l1 l2 : LkLevel} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.max l1 l2))
    (hQ : ∀ c, LiveLevelIn H c l2 → Q (c, ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  rcases hp with ⟨_, c1, hc, _, hc1⟩
  exact lkCtorGetSpec_xfree _ _ _ _ _ (liveCtor_ctorGet (lkTwoZoneExt_to_liveHeapInv hm hcs) hc
    (i := 1) (v := c1) (by simp) (by decide) rfl (hQ c1 hc1))

theorem lkTwoZoneExt_level_imax_lhs_ro {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {l1 l2 : LkLevel} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.imax l1 l2))
    (hQ : ∀ c, LiveLevelIn H c l1 → Q (c, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases hp with ⟨c0, _, hc, hc0, _⟩
  exact lkCtorGetSpec_xfree _ _ _ _ _ (liveCtor_ctorGet (lkTwoZoneExt_to_liveHeapInv hm hcs) hc
    (i := 0) (v := c0) (by simp) (by decide) rfl (hQ c0 hc0))

theorem lkTwoZoneExt_level_imax_rhs_ro {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {l1 l2 : LkLevel} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.imax l1 l2))
    (hQ : ∀ c, LiveLevelIn H c l2 → Q (c, ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  rcases hp with ⟨_, c1, hc, _, hc1⟩
  exact lkCtorGetSpec_xfree _ _ _ _ _ (liveCtor_ctorGet (lkTwoZoneExt_to_liveHeapInv hm hcs) hc
    (i := 1) (v := c1) (by simp) (by decide) rfl (hQ c1 hc1))

theorem lkTwoZoneExt_level_param_name_ro {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {nm : LkName} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.param nm))
    (hQ : ∀ c, LiveNameIn H c nm → Q (c, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases hp with ⟨c, hc, hcN⟩
  exact lkCtorGetSpec_xfree _ _ _ _ _ (liveCtor_ctorGet (lkTwoZoneExt_to_liveHeapInv hm hcs) hc
    (i := 0) (v := c) (by simp) (by decide) rfl (hQ c hcN))

theorem lkTwoZoneExt_level_mvar_name_ro {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {nm : LkName} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.mvar nm))
    (hQ : ∀ c, LiveNameIn H c nm → Q (c, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases hp with ⟨c, hc, hcN⟩
  exact lkCtorGetSpec_xfree _ _ _ _ _ (liveCtor_ctorGet (lkTwoZoneExt_to_liveHeapInv hm hcs) hc
    (i := 0) (v := c) (by simp) (by decide) rfl (hQ c hcN))

/-- Read-only two-zone specification of `Core/Level.lean:lk_level_is_geq_core`
(ZERO `LkBaseWorld`, ZERO `lkLevelSize < 2^60`!). -/
@[expose] def lkLevelIsGeqCoreTwoZoneSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, u, v, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (lu lv : LkLevel) (F : Mem 64 → Prop),
      (∀ q o, H q = some o → LkObjCsSzWf o) ∧ LkHeapMpzBounded H ∧
      LiveLevelIn H u lu ∧ LiveLevelIn H v lv ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (res : BitVec 32) (m' : Mem 64),
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
        (res = (if LkLevel.geqCore lu lv then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

theorem lkLevelIsGeqCoreTwoZoneSpec_xfree : lkLevelIsGeqCoreTwoZoneSpec.XFree := by xfree

end

/-! ## 2. Pure Stack Model & 3-Word Buffer Helpers -/

private abbrev gBin64 (op : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    {rs : List Ty} (k : BitVec 64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := op, args := (a, b, ()) } fun p => k p.1
private abbrev gCmp64 (c : CmpOp) (a b : Arg Val i64)
    {rs : List Ty} (k : Val Ty.bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp c i64 Ty.bool (by decide), args := (a, b, ()) }
    fun p => k p.1
private abbrev gCmp32 (c : CmpOp) (a b : Arg Val i32)
    {rs : List Ty} (k : Val Ty.bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp c i32 Ty.bool (by decide), args := (a, b, ()) }
    fun p => k p.1
private abbrev gIdx8 (stk idx : BitVec 64) {rs : List Ty} (k : BitVec 64 → Expr Val Cont rs) :=
  gBin64 (OpCode.mul i64) (Arg.var idx) (Arg.imm 8) fun off =>
    gBin64 (OpCode.add i64) (Arg.var stk) (Arg.var off) k
private abbrev gIdx8Off (stk base d : BitVec 64) {rs : List Ty}
    (k : BitVec 64 → Expr Val Cont rs) :=
  gBin64 (OpCode.add i64) (Arg.var base) (Arg.imm d) fun idx => gIdx8 stk idx k

private theorem bv64_ult_iff_g {a b : BitVec 64} :
    (a.ult b = true ↔ a.toNat < b.toNat) ∧ (a.ult b = false ↔ ¬a.toNat < b.toNat) := by
  unfold BitVec.ult; simp

private theorem bv64_ule_of_nat_g {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = true ↔ a ≤ b) ∧
    ((BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = false ↔ ¬a ≤ b) := by
  unfold BitVec.ule; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem jnzBT {b : Bool} {P Q : Prop} (hb : b = true) (hP : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hP, (fun h => by rw [hb] at h; cases h)⟩

private theorem jnzBF {b : Bool} {P Q : Prop} (hb : b = false) (hQ : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨(fun h => by rw [hb] at h; cases h), fun _ => hQ⟩

private def lkGeqMode1G (u v : LkLevel) : Bool :=
  match v with
  | .imax v1 v2 => LkLevel.geqCore u v1 && LkLevel.geqCore u v2
  | _ => (u.getLevelOffset == v.getLevelOffset || v.getLevelOffset == .zero) &&
      decide (u.getOffset ≥ v.getOffset)

private def lkGeqWork0G (u v : LkLevel) : Nat :=
  match u, v with
  | _, .zero => 1 | u, .max v1 v2 => 2 + lkGeqWork0G u v1 + lkGeqWork0G u v2
  | .max u1 u2, .imax v1 v2 => 5 + lkGeqWork0G u1 (.imax v1 v2) + lkGeqWork0G u2 (.imax v1 v2) +
      lkGeqWork0G (.max u1 u2) v1 + lkGeqWork0G (.max u1 u2) v2
  | .max u1 u2, v => 4 + lkGeqWork0G u1 v + lkGeqWork0G u2 v
  | .imax _ u2, v => 1 + lkGeqWork0G u2 v | .succ u', .succ v' => 1 + lkGeqWork0G u' v'
  | u, .imax v1 v2 => 3 + lkGeqWork0G u v1 + lkGeqWork0G u v2 | _, _ => 2
termination_by sizeOf u + sizeOf v

private def lkGeqWork1G (u v : LkLevel) : Nat :=
  match v with | .imax v1 v2 => 2 + lkGeqWork0G u v1 + lkGeqWork0G u v2 | _ => 1

private abbrev LkGeqFrameG := BitVec 64 × BitVec 64 × BitVec 64 × LkLevel × LkLevel

private def lkTriWordsG : List LkGeqFrameG → List (BitVec 64)
  | [] => [] | (k, u, v, _, _) :: r => k :: u :: v :: lkTriWordsG r

private def lkGeqFrameApplyG (b : Bool) (k : BitVec 64) (u v : LkLevel) : Bool :=
  if k = 0#64 then b && LkLevel.geqCore u v
  else if k = 1#64 then b || LkLevel.geqCore u v else b || lkGeqMode1G u v

private def lkGeqContEvalG (b : Bool) : List LkGeqFrameG → Bool
  | [] => b | (k, _, _, u, v) :: r => lkGeqFrameApplyG (lkGeqContEvalG b r) k u v

private def lkGeqFrameWorkG (f : LkGeqFrameG) : Nat :=
  if f.1 = 2#64 then 1 + lkGeqWork1G f.2.2.2.1 f.2.2.2.2
  else 1 + lkGeqWork0G f.2.2.2.1 f.2.2.2.2

private def lkGeqStackWorkG : List LkGeqFrameG → Nat
  | [] => 0 | f :: r => lkGeqFrameWorkG f + lkGeqStackWorkG r

private def lkGeqStateEvalG (mode val : BitVec 32) (lu lv : LkLevel)
    (st : List LkGeqFrameG) : Bool :=
  lkGeqContEvalG (if mode = 0#32 then LkLevel.geqCore lu lv
    else if mode = 1#32 then lkGeqMode1G lu lv else val != 0#32) st

private def lkGeqStateWorkG (mode : BitVec 32) (lu lv : LkLevel) (st : List LkGeqFrameG) : Nat :=
  (if mode = 0#32 then lkGeqWork0G lu lv else if mode = 1#32 then lkGeqWork1G lu lv else 0) +
    lkGeqStackWorkG st

private theorem lkTriWordsG_length (st : List LkGeqFrameG) :
    (lkTriWordsG st).length = 3 * st.length := by
  induction st with
  | nil => rfl | cons f _ ih => rcases f with ⟨_, _, _, _, _⟩; simp [lkTriWordsG, ih]; omega

private theorem lkTriWordsG_append (s1 s2 : List LkGeqFrameG) :
    lkTriWordsG (s1 ++ s2) = lkTriWordsG s1 ++ lkTriWordsG s2 := by
  induction s1 with
  | nil => rfl
  | cons f _ ih => rcases f with ⟨_, _, _, _, _⟩; simp [lkTriWordsG, ih]

private theorem lkGeqContEvalG_append (b : Bool) (s1 s2 : List LkGeqFrameG) :
    lkGeqContEvalG b (s1 ++ s2) = lkGeqContEvalG (lkGeqContEvalG b s2) s1 := by
  induction s1 with
  | nil => rfl | cons f _ ih => rcases f with ⟨_, _, _, _, _⟩; simp [lkGeqContEvalG, ih]

private theorem lkGeqStackWorkG_append (s1 s2 : List LkGeqFrameG) :
    lkGeqStackWorkG (s1 ++ s2) = lkGeqStackWorkG s1 + lkGeqStackWorkG s2 := by
  induction s1 with
  | nil => simp [lkGeqStackWorkG] | cons _ _ ih => simp [lkGeqStackWorkG, ih, Nat.add_assoc]

private theorem lkGeqWork0G_pos (u v : LkLevel) : 0 < lkGeqWork0G u v := by
  unfold lkGeqWork0G; cases u <;> cases v <;> simp <;> omega

private theorem lkGeqCore_zero_r_g (u : LkLevel) : LkLevel.geqCore u .zero = true := by
  unfold LkLevel.geqCore; cases u <;> simp

private theorem lkGeqCore_self_g (u : LkLevel) : LkLevel.geqCore u u = true := by
  unfold LkLevel.geqCore; simp

private theorem lkLevel_max_depth_lt_g {a b : LkLevel} (h :
  (LkLevel.max a b).structDepth < 2 ^ 64) :
    a.structDepth < 2 ^ 64 ∧ b.structDepth < 2 ^ 64 := by
  simp only [LkLevel.structDepth] at h
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_succ_lt h),
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_succ_lt h)⟩

private theorem lkLevel_imax_depth_lt_g {a b : LkLevel}
    (h : (LkLevel.imax a b).structDepth < 2 ^ 64) :
    a.structDepth < 2 ^ 64 ∧ b.structDepth < 2 ^ 64 := by
  simp only [LkLevel.structDepth] at h
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_succ_lt h),
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_succ_lt h)⟩

private theorem lkGeq_step_max_r_g {u v1 v2 : LkLevel} (hne : (u == .max v1 v2) = false) :
    LkLevel.geqCore u (.max v1 v2) = (LkLevel.geqCore u v1 && LkLevel.geqCore u v2) ∧
    lkGeqWork0G u v1 + (1 + lkGeqWork0G u v2) < lkGeqWork0G u (.max v1 v2) :=
  ⟨by (conv => lhs; unfold LkLevel.geqCore); rw [hne]; rfl,
   by (conv => rhs; unfold lkGeqWork0G); cases u <;> omega⟩

private theorem lkGeq_step_max_l_g {u1 u2 v : LkLevel} (hne : (.max u1 u2 == v) = false)
    (hnz : v ≠ .zero) (hnm : ∀ v1 v2, v ≠ .max v1 v2) :
    LkLevel.geqCore (.max u1 u2) v =
      ((LkLevel.geqCore u1 v || LkLevel.geqCore u2 v) || lkGeqMode1G (.max u1 u2) v) ∧
    lkGeqWork0G u1 v + (1 + lkGeqWork1G (.max u1 u2) v + (1 + lkGeqWork0G u2 v)) <
      lkGeqWork0G (.max u1 u2) v := by
  cases v with | zero => exact absurd rfl hnz | max v1 v2 => exact absurd rfl (hnm v1 v2) | _ =>
    exact ⟨by (conv => lhs; unfold LkLevel.geqCore); rw [hne]; rfl,
      by (conv => rhs; unfold lkGeqWork0G); dsimp only [lkGeqWork1G]; omega⟩

private theorem lkGeq_step_imax_l_g {u1 u2 v : LkLevel} (hne : (.imax u1 u2 == v) = false)
    (hnz : v ≠ .zero) (hnm : ∀ v1 v2, v ≠ .max v1 v2) :
    LkLevel.geqCore (.imax u1 u2) v = LkLevel.geqCore u2 v ∧
    lkGeqWork0G u2 v < lkGeqWork0G (.imax u1 u2) v := by
  cases v with | zero => exact absurd rfl hnz | max v1 v2 => exact absurd rfl (hnm v1 v2) | _ =>
    exact ⟨by (conv => lhs; unfold LkLevel.geqCore); rw [hne]; rfl,
      by (conv => rhs; unfold lkGeqWork0G); omega⟩

private theorem lkGeq_step_succ_succ_g {u' v' : LkLevel}
    (hne : (LkLevel.succ u' == LkLevel.succ v') = false) :
    LkLevel.geqCore (.succ u') (.succ v') = LkLevel.geqCore u' v' ∧
    lkGeqWork0G u' v' < lkGeqWork0G (.succ u') (.succ v') :=
  ⟨by (conv => lhs; unfold LkLevel.geqCore); rw [hne]; rfl,
   by (conv => rhs; unfold lkGeqWork0G); omega⟩

private theorem lkGeq_step_fallback_g {u v : LkLevel} (hne : (u == v) = false)
    (hnz : v ≠ .zero) (hnmv : ∀ v1 v2, v ≠ .max v1 v2) (hnmu : ∀ u1 u2, u ≠ .max u1 u2)
    (hniu : ∀ u1 u2, u ≠ .imax u1 u2) (hns : ∀ u' v', u = .succ u' → v ≠ .succ v') :
    LkLevel.geqCore u v = lkGeqMode1G u v ∧ lkGeqWork1G u v < lkGeqWork0G u v := by
  cases u with
  | max a b => exact absurd rfl (hnmu a b) | imax a b => exact absurd rfl (hniu a b)
  | succ u' =>
    cases v with
    | zero => exact absurd rfl hnz | max a b => exact absurd rfl (hnmv a b)
    | succ v' => exact absurd rfl (hns u' v' rfl)
    | _ =>
      exact ⟨by (conv => lhs; unfold LkLevel.geqCore); rw [hne]; rfl,
        by (conv => rhs; unfold lkGeqWork0G); dsimp only [lkGeqWork1G]; omega⟩
  | _ =>
    cases v with | zero => exact absurd rfl hnz | max a b => exact absurd rfl (hnmv a b) | _ =>
      exact ⟨by (conv => lhs; unfold LkLevel.geqCore); rw [hne]; rfl,
        by (conv => rhs; unfold lkGeqWork0G); dsimp only [lkGeqWork1G]; omega⟩

private theorem lkGeq_not_max_g {u : LkLevel} (h : u = .zero ∨ lkLevelTag u ≠ 2#32) :
    ∀ a b, u ≠ .max a b := fun _ _ e => by subst e; rcases h with h1 | h2; cases h1; exact h2 rfl

private theorem lkGeq_not_imax_g {u : LkLevel} (h : u = .zero ∨ lkLevelTag u ≠ 3#32) :
    ∀ a b, u ≠ .imax a b := fun _ _ e => by subst e; rcases h with h1 | h2; cases h1; exact h2 rfl

private theorem lkTriAddrG (stk k : BitVec 64) (hk : k.toNat < 2 ^ 59) :
    stk + (k * (3 : BitVec 64)) * (8 : BitVec 64) = stk + BitVec.ofNat 64 (24 * k.toNat) ∧
    stk + (k * (3 : BitVec 64) + 1#64) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (24 * k.toNat + 8) ∧
    stk + (k * (3 : BitVec 64) + 2#64) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (24 * k.toNat + 16) := by
  have h3 : (k * (3 : BitVec 64)).toNat = 3 * k.toNat := by
    rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have h31 := bv64_add_nat (a := k * (3 : BitVec 64)) (n := 1) (by rw [h3]; omega); rw [h3] at h31
  have h32 := bv64_add_nat (a := k * (3 : BitVec 64)) (n := 2) (by rw [h3]; omega); rw [h3] at h32
  exact
    ⟨by rw [Core.ProofsCoreAlgLevel.bv64_mul8_eq _ (by rw [h3]; omega), h3]
        congr 1; congr 1; omega,
     by rw [Core.ProofsCoreAlgLevel.bv64_mul8_eq _ (by rw [h31]; omega), h31]
        congr 1; congr 1; omega,
     by rw [Core.ProofsCoreAlgLevel.bv64_mul8_eq _ (by rw [h32]; omega), h32]
        congr 1; congr 1; omega⟩

private theorem lkTriSlotEqG (stk k pu pv : BitVec 64) (lu lv : LkLevel)
    (st : List LkGeqFrameG) (tl : List UInt8) (hfit : 24 * (st.length + 1) + tl.length ≤ 2 ^ 64) :
    bytes stk (bytes64 (lkTriWordsG (st ++ [(k, pu, pv, lu, lv)])) ++ tl) =
      (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) k ⋆
       cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) pu ⋆
       cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) pv ⋆
       (bytes stk (bytes64 (lkTriWordsG st)) ⋆
        bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) tl)) := by
  have hw := lkTriWordsG_length st
  have h1 : bytes64 (lkTriWordsG (st ++ [(k, pu, pv, lu, lv)])) ++ tl =
      bytes64 (lkTriWordsG st) ++ (Int.toBytes 8 k.toInt ++ (Int.toBytes 8 pu.toInt ++
        (Int.toBytes 8 pv.toInt ++ tl))) := by
    rw [lkTriWordsG_append]; simp [lkTriWordsG, bytes64, List.append_assoc]
  rw [h1, bytes_append_split stk _ _ (24 * st.length) (by rw [bytes64_length, hw]; omega)
      (by simp [bytes64_length, hw, Int.toBytes_length]; omega),
    bytes_append_split _ _ _ 8 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length]; omega),
    bytes_append_split _ _ _ 8 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length]; omega),
    bytes_append_split _ _ _ 8 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length]; omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add,
    show 24 * st.length + 8 + 8 = 24 * st.length + 16 by omega,
    show 24 * st.length + 16 + 8 = 24 * (st.length + 1) by omega]
  change (bytes stk _ ⋆ (cell64 _ k ⋆ (cell64 _ pu ⋆ (cell64 _ pv ⋆ bytes _ tl)))) = _; sep_perm

private theorem bytes_pop8_g {a : BitVec 64} {tl : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (h8 : 8 ≤ tl.length) (hfit : tl.length ≤ 2 ^ 64) (hm : (bytes a tl ⋆ F) m) :
    ∃ v, (bytes (a + BitVec.ofNat 64 8) (tl.drop 8) ⋆ (cell64 a v ⋆ F)) m := by
  rw [bytes_prefix a tl 8 h8 hfit, sep_assoc] at hm
  obtain ⟨v, h⟩ := sep_ex_l.mp (sep_mono (fun _ => bytes8_to_cell64 (by simp; omega)) hm)
  change (cell64 a v ⋆ _) m at h; exact ⟨v, (by fperm h)⟩

private theorem lkTriPushPrepG {stk : BitVec 64} {st : List LkGeqFrameG} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64}
    (htail24 : 24 ≤ tail.length) (hfit : 24 * st.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 (lkTriWordsG st) ++ tail) ⋆ F) m) :
    ∃ v0 v1 v2 : BitVec 64,
      (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) v0 ⋆
        cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) v1 ⋆
        cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) v2 ⋆
        (bytes stk (bytes64 (lkTriWordsG st)) ⋆
         bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) (tail.drop 24) ⋆ F)) m := by
  have hw := lkTriWordsG_length st
  rw [bytes_append_split stk _ _ (24 * st.length) (by rw [bytes64_length, hw]; omega)
      (by rw [List.length_append, bytes64_length, hw]; omega)] at hm
  obtain ⟨v0, h1⟩ := bytes_pop8_g (by omega) (by omega)
    (by fperm hm : (bytes (stk + BitVec.ofNat 64 (24 * st.length)) tail ⋆
      (bytes stk (bytes64 (lkTriWordsG st)) ⋆ F)) m)
  obtain ⟨v1, h2⟩ := bytes_pop8_g (by simp; omega) (by simp; omega) h1
  obtain ⟨v2, h3⟩ := bytes_pop8_g (by simp; omega) (by simp; omega) h2; refine ⟨v0, v1, v2, ?_⟩
  simp only [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 24 * st.length + 8 + 8 = 24 * st.length + 16 by omega,
    show 24 * st.length + 16 + 8 = 24 * (st.length + 1) by omega] at h3; fperm h3

private theorem lkTriPushFinishG {stk k pu pv : BitVec 64} {lu lv : LkLevel}
    {st : List LkGeqFrameG} {tl : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hfit : 24 * (st.length + 1) + tl.length ≤ 2 ^ 64)
    (hm : (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) k ⋆
      cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) pu ⋆
      cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) pv ⋆
      (bytes stk (bytes64 (lkTriWordsG st)) ⋆
       bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) tl ⋆ F)) m) :
    (bytes stk (bytes64 (lkTriWordsG (st ++ [(k, pu, pv, lu, lv)])) ++ tl) ⋆ F) m := by
  rw [lkTriSlotEqG stk k pu pv lu lv st tl hfit]; fperm hm

private theorem lkTriPushFinishG_w {stk k pu pv : BitVec 64} {lu lv : LkLevel}
    {st : List LkGeqFrameG} {tl : List UInt8} {Wp F : Mem 64 → Prop} {m : Mem 64}
    (hfit : 24 * (st.length + 1) + tl.length ≤ 2 ^ 64)
    (hm : (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) k ⋆
      cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) pu ⋆
      cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) pv ⋆
      (bytes stk (bytes64 (lkTriWordsG st)) ⋆
       bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) tl ⋆ (Wp ⋆ F))) m) :
    (Wp ⋆ (bytes stk (bytes64 (lkTriWordsG (st ++ [(k, pu, pv, lu, lv)])) ++ tl) ⋆ F)) m := by
  have h := lkTriPushFinishG (lu := lu) (lv := lv) hfit hm; fperm h

private theorem lkTriPopPrepG {stk top : BitVec 64} {st : List LkGeqFrameG} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64}
    (htopZ : top ≠ 0#64) (hlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 59)
    (hfit : 24 * st.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 (lkTriWordsG st) ++ tail) ⋆ F) m) :
    ∃ (stInit : List LkGeqFrameG) (k pu pv : BitVec 64) (lu lv : LkLevel),
      st = stInit ++ [(k, pu, pv, lu, lv)] ∧ (top - 1#64).toNat = stInit.length ∧
      24 * stInit.length + (Int.toBytes 8 k.toInt ++ Int.toBytes 8 pu.toInt ++
        Int.toBytes 8 pv.toInt ++ tail).length = 24 * st.length + tail.length ∧
      (cell64 (stk + BitVec.ofNat 64 (24 * stInit.length)) k ⋆
        cell64 (stk + BitVec.ofNat 64 (24 * stInit.length + 8)) pu ⋆
        cell64 (stk + BitVec.ofNat 64 (24 * stInit.length + 16)) pv ⋆
        (bytes stk (bytes64 (lkTriWordsG stInit)) ⋆
         bytes (stk + BitVec.ofNat 64 (24 * (stInit.length + 1))) tail ⋆ F)) m ∧
      (bytes stk (bytes64 (lkTriWordsG stInit) ++ (Int.toBytes 8 k.toInt ++
        Int.toBytes 8 pu.toInt ++ Int.toBytes 8 pv.toInt ++ tail)) ⋆ F) m := by
  have hpos : 0 < top.toNat := Nat.pos_of_ne_zero fun h => htopZ (BitVec.eq_of_toNat_eq h)
  obtain ⟨stInit, ⟨k, pu, pv, lu, lv⟩, rfl⟩ :=
    list_exists_snoc (xs := st) (fun h => by simp [h] at hlen; omega)
  have hsub : (top - 1#64).toNat = stInit.length := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]; simp at hlen; omega
  have hcells := hm
  rw [lkTriSlotEqG stk k pu pv lu lv stInit tail (by simp at hfit; omega)] at hcells
  refine ⟨stInit, k, pu, pv, lu, lv, rfl, hsub, by simp [Int.toBytes_length]; omega,
    by fperm hcells, ?_⟩
  rw [lkTriWordsG_append] at hm; simpa [lkTriWordsG, bytes64, List.append_assoc] using hm

private theorem lkTriStore0G {a0 a1 a2 v0 v1 v2 a : BitVec 64} (w : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m) (ha : a = a0) :
    storeOk m i64 a ∧ (cell64 a0 w ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) (storeMem m i64 a w) := by
  rw [ha]; obtain ⟨h1, h2⟩ := store_cell64 (R := cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) w (by fperm hm)
  exact ⟨h1, by fperm h2⟩

private theorem lkTriStore1G {a0 a1 a2 v0 v1 v2 a : BitVec 64} (w : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m) (ha : a = a1) :
    storeOk m i64 a ∧ (cell64 a0 v0 ⋆ cell64 a1 w ⋆ cell64 a2 v2 ⋆ R) (storeMem m i64 a w) := by
  rw [ha]; obtain ⟨h1, h2⟩ := store_cell64 (R := cell64 a0 v0 ⋆ cell64 a2 v2 ⋆ R) w (by fperm hm)
  exact ⟨h1, by fperm h2⟩

private theorem lkTriStore2G {a0 a1 a2 v0 v1 v2 a : BitVec 64} (w : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m) (ha : a = a2) :
    storeOk m i64 a ∧ (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 w ⋆ R) (storeMem m i64 a w) := by
  rw [ha]; obtain ⟨h1, h2⟩ := store_cell64 (R := cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ R) w (by fperm hm)
  exact ⟨h1, by fperm h2⟩

private theorem lkTriLoad0G {a0 a1 a2 v0 v1 v2 a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {P : BitVec 64 → Prop} (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m)
    (ha : a = a0) (hk : P v0) : ∃ v, loadVal m i64 a = some v ∧ P v :=
  load_cell64_step (R := cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) _ (by fperm hm) ha hk

private theorem lkTriLoad1G {a0 a1 a2 v0 v1 v2 a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {P : BitVec 64 → Prop} (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m)
    (ha : a = a1) (hk : P v1) : ∃ v, loadVal m i64 a = some v ∧ P v :=
  load_cell64_step (R := cell64 a0 v0 ⋆ cell64 a2 v2 ⋆ R) _ (by fperm hm) ha hk

private theorem lkTriLoad2G {a0 a1 a2 v0 v1 v2 a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {P : BitVec 64 → Prop} (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m)
    (ha : a = a2) (hk : P v2) : ∃ v, loadVal m i64 a = some v ∧ P v :=
  load_cell64_step (R := cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ R) _ (by fperm hm) ha hk

private theorem lkTriCells_to_W_g {P0 P1 P2 B1 B2 Wp F : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ (B1 ⋆ B2 ⋆ (Wp ⋆ F))) m) :
    (Wp ⋆ (P0 ⋆ P1 ⋆ P2 ⋆ B1 ⋆ B2 ⋆ F)) m := by fperm hm

/-! ## 3. Loop State & Modular WP Helpers on `LkTwoZoneExtInv` -/

private structure LkGeqTzSt where
  cap : BitVec 64
  stk : BitVec 64
  top : BitVec 64
  cu : BitVec 64
  cv : BitVec 64
  mode : BitVec 32
  val : BitVec 32
  lu : LkLevel
  lv : LkLevel
  frames : List LkGeqFrameG
  rawCap : Nat
  tail : List UInt8

private abbrev LkGeqTzSt.args (st : LkGeqTzSt) : Tup Val [i64, i64, i64, i64, i64, i32, i32] :=
  (st.cap, st.stk, st.top, st.cu, st.cv, st.mode, st.val, ())

private abbrev LkGeqTzSt.work (st : LkGeqTzSt) : Nat :=
  lkGeqStateWorkG st.mode st.lu st.lv st.frames

private abbrev LkGeqTzSt.Mem (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap)
    (F : Mem 64 → Prop) (st : LkGeqTzSt) : Mem 64 → Prop :=
  LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext st.stk st.rawCap) ⋆
    (bytes st.stk (bytes64 (lkTriWordsG st.frames) ++ st.tail) ⋆ F)

private abbrev LkGeqTzSt.Inv (H : LkHeapMap) (ext : AllocMap) (lu0 lv0 : LkLevel)
    (st : LkGeqTzSt) : Prop :=
  st.stk ≠ 0#64 ∧ ext st.stk = none ∧ st.frames.length = st.top.toNat ∧
  st.top.toNat ≤ st.cap.toNat ∧ 0 < st.cap.toNat ∧ st.cap.toNat ≤ 0x01000000 ∧
  24 * st.cap.toNat ≤ st.rawCap ∧ st.rawCap < 2 ^ 64 ∧
  24 * st.frames.length + st.tail.length = st.rawCap ∧
  LiveLevelIn H st.cu st.lu ∧ LiveLevelIn H st.cv st.lv ∧
  st.lu.structDepth < 2 ^ 64 ∧ st.lv.structDepth < 2 ^ 64 ∧
  (∀ f ∈ st.frames, LiveLevelIn H f.2.1 f.2.2.2.1 ∧ LiveLevelIn H f.2.2.1 f.2.2.2.2 ∧
    f.2.2.2.1.structDepth < 2 ^ 64 ∧ f.2.2.2.2.structDepth < 2 ^ 64 ∧
    (f.1 = 0#64 ∨ f.1 = 1#64 ∨ f.1 = 2#64)) ∧
  (st.mode = 0#32 ∨ st.mode = 1#32 ∨ st.mode = 2#32) ∧
  (st.mode = 2#32 → st.val = 0#32 ∨ st.val = 1#32) ∧
  lkGeqStateEvalG st.mode st.val st.lu st.lv st.frames = LkLevel.geqCore lu0 lv0

private abbrev LkGeqGrowInvTz (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap)
    (F : Mem 64 → Prop) (st : LkGeqTzSt) (need : Nat)
    (s : BitVec 64 × BitVec 64 × Nat × List UInt8) (m' : Mem 64) : Prop :=
  let (c', s', rc', tl') := s
  s' ≠ 0#64 ∧ ext s' = none ∧ st.top.toNat + need ≤ c'.toNat ∧ 0 < c'.toNat ∧
  c'.toNat ≤ 0x01000000 ∧ 24 * c'.toNat ≤ rc' ∧ rc' < 2 ^ 64 ∧
  24 * st.frames.length + tl'.length = rc' ∧
  (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext s' rc') ⋆
    (bytes s' (bytes64 (lkTriWordsG st.frames) ++ tl') ⋆ F)) m'

private theorem lkGeqTzSt_upd {H : LkHeapMap} {ext : AllocMap} {lu0 lv0 : LkLevel}
    {st : LkGeqTzSt} (hI : st.Inv H ext lu0 lv0)
    {cu' cv' : BitVec 64} {mode' val' : BitVec 32} {lu' lv' : LkLevel}
    (hcu : LiveLevelIn H cu' lu') (hcv : LiveLevelIn H cv' lv')
    (hdu : lu'.structDepth < 2 ^ 64) (hdv : lv'.structDepth < 2 ^ 64)
    (hm : mode' = 0#32 ∨ mode' = 1#32 ∨ mode' = 2#32)
    (hv : mode' = 2#32 → val' = 0#32 ∨ val' = 1#32)
    (hev : lkGeqStateEvalG mode' val' lu' lv' st.frames = LkLevel.geqCore lu0 lv0) :
    ({ st with cu := cu', cv := cv', mode := mode', val := val', lu := lu', lv := lv' } :
      LkGeqTzSt).Inv H ext lu0 lv0 := by
  rcases hI with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, h14, _, _, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hcu, hcv, hdu, hdv, h14, hm, hv, hev⟩

private abbrev eTriReallocG (rt cap ncap stk : BitVec 64) (Jg : Cont [i64, i64]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var stk, ())
      fun _ => Expr.ret (Arg.imm (t := i32) 2, ())) Blocks.nil) fun Jo =>
  gCmp64 CmpOp.ule (Arg.var ncap) (Arg.var cap) fun c1 =>
  Expr.jnz (Arg.var c1) (Expr.jump Jo.1 ())
    (gCmp64 CmpOp.ugt (Arg.var ncap) (Arg.imm 16777216) fun c2 =>
    Expr.jnz (Arg.var c2) (Expr.jump Jo.1 ())
      (gBin64 (OpCode.mul i64) (Arg.var ncap) (Arg.imm 24) fun sz =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
        (Arg.var rt, Arg.var stk, Arg.var sz, ()) fun np =>
      gCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun c3 =>
      Expr.jnz (Arg.var c3)
        (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var stk, ())
          fun _ => Expr.ret (Arg.imm (t := i32) 2, ()))
        (Expr.jump Jg (Arg.var ncap, Arg.var np.1, ()))))

private theorem lkTriReallocBody_tz_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt ncap : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {lu0 lv0 : LkLevel} {st : LkGeqTzSt} {F : Mem 64 → Prop} {m : Mem 64} {Jg : Cont [i64, i64]}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) (hI : st.Inv H ext lu0 lv0)
    (hncapGt : st.cap.toNat < ncap.toNat) (hncapLt : ncap.toNat ≤ 0x02000002)
    (hm : st.Mem rt H ext F m)
    (hOom : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (2#32, ()) m')
    (hOk : ∀ np newCap tail' m', np ≠ 0#64 → ext np = none → ncap.toNat ≤ 0x01000000 →
      24 * ncap.toNat ≤ newCap → newCap < 2 ^ 64 → 24 * st.frames.length + tail'.length = newCap →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext np newCap) ⋆
        (bytes np (bytes64 (lkTriWordsG st.frames) ++ tail') ⋆ F)) m' → Jg (ncap, np, ()) m') :
    wp Γ Q X (eTriReallocG rt st.cap ncap st.stk Jg) m := by
  rcases hI with ⟨hstk0, hnone, hflen, htopLe, hcapPos, hcapLe, hrawCap, _, htot, _⟩
  have hlenBs : (bytes64 (lkTriWordsG st.frames) ++ st.tail).length = st.rawCap := by
    rw [List.length_append, bytes64_length, lkTriWordsG_length]; omega
  refine wp_join_state0 (α := Unit) (fun _ m' => m = m') (fun _ _ _ heq => by
    subst heq; exact wpCall hFree (lkTwoZoneExt_free_bytes hstk0 (by omega) hnone hlenBs
      (by dsimp only [LkGeqTzSt.Mem] at hm; fperm hm) hOom)) (fun _ hJo => ?_)
  have huleF : ncap.ule st.cap = false := by unfold BitVec.ule; rw [decide_eq_false_iff_not]; omega
  fsimp [wpG]; refine jnzBF huleF ?_
  by_cases htooBig : 0x01000000 < ncap.toNat
  · have hbig := bv64_ult_iff_g.1.mpr (by exact htooBig : (0x01000000#64 : BitVec 64).toNat < _)
    exact jnzBT hbig (hJo () m rfl)
  · have hbig := bv64_ult_iff_g.2.mpr (by exact htooBig : ¬(0x01000000#64 : BitVec 64).toNat < _)
    have hnsz : (ncap * (24 : BitVec 64)).toNat = 24 * ncap.toNat := by
      rw [BitVec.toNat_mul, show (24 : BitVec 64).toNat = 24 from rfl, Nat.mul_comm,
        Nat.mod_eq_of_lt (by omega)]
    have hnszNe : ncap * (24 : BitVec 64) ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [hnsz] at this; change 24 * ncap.toNat = 0 at this; omega
    refine jnzBF hbig ?_
    apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
    dsimp only [LkGeqTzSt.Mem] at hm
    refine lkTwoZoneExt_realloc_any hstk0 hnszNe (by omega)
      (ext := AllocMap.insert ext st.stk st.rawCap) (by simp [AllocMap.insert]) hlenBs
      (by fperm hm) fun np m' hres => ?_
    rcases hres with ⟨rfl, hm'⟩ | ⟨newCap, bs', hnp0, hnewLe, hnewLt, _, hnone', hbsLen', hpre',
      hm'⟩
    · rw [wp_let_cmp_eq, wp_jnz]
      dsimp only [Arg.val, liftCmp, i64]
      simp only [cast_eq, evalBits_eq_beq, beq_iff_eq]
      exact ⟨fun _ => wpCall hFree (lkTwoZoneExt_free_bytes hstk0 (by omega) hnone
        hlenBs hm' hOom), fun h => by cases h⟩
    · rw [allocMap_erase_insert6 hnone] at hnone' hm'
      have hbsEq : bs' = bytes64 (lkTriWordsG st.frames) ++ bs'.drop (24 * st.frames.length) := by
        have hw : 8 * (lkTriWordsG st.frames).length = 24 * st.frames.length := by
          rw [lkTriWordsG_length]; omega
        rw [← hw]; exact bytes_u64_realloc_eq hpre' (by omega) (by rw [hnsz]; omega)
      rw [hbsEq] at hm'
      rw [wp_let_cmp_eq, wp_jnz]
      dsimp only [Arg.val, liftCmp, i64]
      simp only [cast_eq, evalBits_eq_beq, beq_iff_eq]
      exact ⟨fun h => absurd h hnp0, fun _ =>
        hOk np newCap (bs'.drop (24 * st.frames.length)) m' hnp0 hnone' (by omega)
          (by rw [← hnsz]; exact hnewLe) hnewLt (by rw [List.length_drop, hbsLen']; omega)
          (by fperm hm')⟩

private theorem lkGeqTagCheck_tz_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {u : LkLevel}
    {F : Mem 64 → Prop} {m : Mem 64} {tag : BitVec 32} {onHit onMiss : Expr Val Cont [i32]}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hu : LiveLevelIn H p u) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hHit : u ≠ .zero → lkLevelTag u = tag → wp Γ Q X onHit m)
    (hMiss : (u = .zero ∨ lkLevelTag u ≠ tag) → wp Γ Q X onMiss m) :
    wp Γ Q X (gBin64 (OpCode.and i64) (Arg.var p) (Arg.imm 1) fun a =>
      gCmp64 CmpOp.eq (Arg.var a) (Arg.imm 0) fun c =>
      Expr.jnz (Arg.var c) (Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p, ())
        fun t => gCmp32 CmpOp.eq (Arg.var t.1) (Arg.imm tag) fun c2 =>
        Expr.jnz (Arg.var c2) onHit onMiss) onMiss) m := by
  by_cases hz : u = .zero
  · have h1 := (isTaggedScalar_iff_and1_ne p).mp ((liveLevelIn_zero_iff_tz hu).2.mpr hz)
    fsimp [wpG]; exact ⟨fun h => absurd h h1, fun _ => hMiss (Or.inl hz)⟩
  · have h0 := (isTaggedScalar_false_iff_and1_eq p).mp
      (Bool.eq_false_iff.mpr fun h => hz ((liveLevelIn_zero_iff_tz hu).2.mp h))
    fsimp [wpG]; refine ⟨fun _ => wpCall hTag <| lkTwoZoneExt_level_tag hcs hm hu ?_,
      fun h => absurd h0 h⟩
    by_cases ht : lkLevelTag u = tag
    · fsimp [wpG]; exact ⟨fun _ => hHit hz ht, fun h => absurd ht h⟩
    · fsimp [wpG]; exact ⟨fun h => absurd h ht, fun _ => hMiss (Or.inr ht)⟩

private theorem lkGeqGrowPush1_tz_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {lu0 lv0 v1 v2 : LkLevel} {st : LkGeqTzSt} {F : Mem 64 → Prop} {m : Mem 64}
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetRhs : ∀ {stk' rawCap' F' m' Q' X'},
      (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext stk' rawCap') ⋆ F') m' →
      (∀ vp2, LiveLevelIn H vp2 v2 → Q' (vp2, ()) m') → lkCtorGetSpec (st.cv, 1#32, ()) m' Q' X')
    (hGetLhs : ∀ {stk' rawCap' F' m' Q' X'},
      (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext stk' rawCap') ⋆ F') m' →
      (∀ vp1, LiveLevelIn H vp1 v1 → Q' (vp1, ()) m') → lkCtorGetSpec (st.cv, 0#32, ()) m' Q' X')
    (hI : st.Inv H ext lu0 lv0) (hdv1 : v1.structDepth < 2 ^ 64) (hdv2 : v2.structDepth < 2 ^ 64)
    (hwk : lkGeqWork0G st.lu v1 + (1 + lkGeqWork0G st.lu v2) <
      (if st.mode = 0#32 then lkGeqWork0G st.lu st.lv
       else if st.mode = 1#32 then lkGeqWork1G st.lu st.lv else 0))
    (hev : lkGeqContEvalG (LkLevel.geqCore st.lu v1 && LkLevel.geqCore st.lu v2) st.frames =
      LkLevel.geqCore lu0 lv0)
    (hm : st.Mem rt H ext F m)
    (hOom : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (2#32, ()) m')
    (hCont : ∀ cap' stk' vp1 vp2 rawCap' (tail' : List UInt8) m',
      let st' : LkGeqTzSt := ⟨cap', stk', st.top + 1#64, st.cu, vp1, 0#32, st.val, st.lu, v1,
        st.frames ++ [(0#64, st.cu, vp2, st.lu, v2)], rawCap', tail'.drop 24⟩
      st'.work < st.work → st'.Inv H ext lu0 lv0 → st'.Mem rt H ext F m' →
      wp Γ Q X (cont cap' stk' (st.top + 1#64) vp1) m') :
    wp Γ Q X (Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p =>
      gBin64 (OpCode.mul i64) (Arg.var st.top) (Arg.imm 3) fun pb =>
      gIdx8 p.2.1 pb fun p0 => Expr.store (t := i64) (Arg.imm 0) (Arg.var p0)
      (gIdx8Off p.2.1 pb 1 fun p1 => Expr.store (t := i64) (Arg.var st.cu) (Arg.var p1)
      (gIdx8Off p.2.1 pb 2 fun p2 =>
        Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var st.cv, Arg.imm 1, ())
          fun r1 => Expr.store (t := i64) (Arg.var r1.1) (Arg.var p2)
      (gBin64 (OpCode.add i64) (Arg.var st.top) (Arg.imm 1) fun t1 =>
        Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var st.cv, Arg.imm 0, ())
          fun r2 => cont p.1 p.2.1 t1 r2.1)))) Blocks.nil) fun Jg =>
      gCmp64 CmpOp.eq (Arg.var st.top) (Arg.var st.cap) fun c =>
      Expr.jnz (Arg.var c) (gBin64 (OpCode.shl i64) (Arg.var st.cap) (Arg.imm 1) fun nc =>
        eTriReallocG rt st.cap nc st.stk Jg.1)
        (Expr.jump Jg.1 (Arg.var st.cap, Arg.var st.stk, ()))) m := by
  have hI0 := hI; rcases hI with ⟨hstk0, hnone, hflen, htopLe, hcapPos, hcapLe, hrawCap, hrawLt,
    htot, hcu, _, hdu, _, hfrMem, _, _, _⟩
  refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × Nat × List UInt8)
    (fun s => (s.1, s.2.1, ())) (LkGeqGrowInvTz rt H ext F st 1) ?_ ?_
  · rintro _Jg ⟨cap', stk', rawCap', tail'⟩ m4
      ⟨hstk0', hnone', htopLt', hcapPos', hcapLe', hrawCap', hrawLt', htot', hm4⟩
    dsimp only [Blocks.get]; obtain ⟨ha0, ha1, ha2⟩ := lkTriAddrG stk' st.top (by omega)
    obtain ⟨_, _, _, hsp0⟩ := lkTriPushPrepG (stk := stk') (st := st.frames) (tail := tail')
      (F := LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext stk' rawCap') ⋆ F)
      (by omega) (by omega) (by fperm hm4)
    obtain ⟨hok0, hm5⟩ := lkTriStore0G (a := stk' + st.top * 3 * 8) 0#64 hsp0 (by rw [ha0, hflen])
    obtain ⟨hok1, hm6⟩ := lkTriStore1G (a := stk' + (st.top * 3 + 1#64) * 8) st.cu hm5
      (by rw [ha1, hflen])
    fsimp [wpG]; refine ⟨hok0, hok1, wpCall hGet <| hGetRhs (lkTriCells_to_W_g hm6)
      fun vp2 hvp2 => ?_⟩
    obtain ⟨hok2, hm7⟩ := lkTriStore2G (a := stk' + (st.top * 3 + 2#64) * 8) vp2 hm6
      (by rw [ha2, hflen])
    have hm7_w := lkTriPushFinishG_w (lu := st.lu) (lv := v2) (by simp; omega) hm7
    fsimp [wpG]; refine ⟨hok2, wpCall hGet <| hGetLhs hm7_w fun vp1 hvp1 => ?_⟩
    have ht1 := bv64_add_nat (a := st.top) (n := 1) (by omega)
    refine hCont cap' stk' vp1 vp2 rawCap' tail' _
      (by dsimp only [LkGeqTzSt.work, lkGeqStateWorkG]
          simp only [lkGeqStackWorkG_append, lkGeqStackWorkG, lkGeqFrameWorkG, ite_true,
            show (0#64 : BitVec 64) ≠ 2#64 by decide, ite_false]; omega)
      (by dsimp only [LkGeqTzSt.Inv]
          exact ⟨hstk0', hnone', by simp [hflen, ht1], by rw [ht1]; omega, hcapPos', hcapLe',
            hrawCap', hrawLt', by simp [List.length_drop]; omega, hcu, hvp1, hdu, hdv1,
            fun f hf => by
              rcases List.mem_append.mp hf with h1 | h2
              · exact hfrMem f h1
              · simp at h2; subst h2; exact ⟨hcu, hvp2, hdu, hdv2, Or.inl rfl⟩,
            Or.inl rfl, fun h => absurd h (by decide),
            by dsimp only [lkGeqStateEvalG]; rw [lkGeqContEvalG_append]
               simpa [lkGeqContEvalG, lkGeqFrameApplyG] using hev⟩) hm7_w
  · intro Jg hJg; by_cases hfull : st.top = st.cap
    · have hncap := bv64_shl1 hcapLe
      fsimp [wpG]; refine ⟨fun _ => ?_, fun h => absurd hfull h⟩
      exact lkTriReallocBody_tz_wp hFree hRealloc hI0 (by rw [hncap]; omega) (by rw [hncap]; omega)
        hm hOom fun np newCap tail' m' hnp0 hnpNone hle' h24' hlt' htot' hm' =>
        hJg (st.cap <<< (1 : Nat), np, newCap, tail') m' ⟨hnp0, hnpNone,
          by rw [hncap, hfull]; omega, by rw [hncap]; omega, hle', h24', hlt', htot', hm'⟩
    · have htopLt : st.top.toNat + 1 ≤ st.cap.toNat :=
        Nat.lt_of_le_of_ne htopLe fun h => hfull (BitVec.eq_of_toNat_eq h)
      fsimp [wpG]; exact ⟨fun h => absurd h hfull, fun _ =>
        hJg (st.cap, st.stk, st.rawCap, st.tail) m
          ⟨hstk0, hnone, htopLt, hcapPos, hcapLe, hrawCap, hrawLt, htot, hm⟩⟩

private abbrev eGeqPopBranchG (stk base cu cv : BitVec 64) (mode val : BitVec 32)
    (cmp : CmpOp) (nextMode : BitVec 32) (Jp : Cont [i64, i64, i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun p =>
    Expr.jump Jp (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ())) Blocks.nil) fun J =>
  gCmp32 cmp (Arg.var val) (Arg.imm 0) fun c =>
  Expr.jnz (Arg.var c)
    (gIdx8Off stk base 1 fun p1 => Expr.load i64 (Arg.var p1) fun u =>
     gIdx8Off stk base 2 fun p2 => Expr.load i64 (Arg.var p2) fun v =>
     Expr.jump J.1 (Arg.var u, Arg.var v, Arg.imm nextMode, ()))
    (Expr.jump J.1 (Arg.var cu, Arg.var cv, Arg.var mode, ()))

private theorem lkGeqPopBranch_tz_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {stk base cu cv a0 a1 a2 v0 v1 v2 : BitVec 64} {mode val nextMode : BitVec 32} {cmp : CmpOp}
    {R : Mem 64 → Prop} {m : Mem 64} {Jp : Cont [i64, i64, i32]}
    (hcells : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m)
    (ha1 : stk + (base + 1#64) * 8 = a1) (ha2 : stk + (base + 2#64) * 8 = a2)
    (hcmp : cmp = CmpOp.ne ∨ cmp = CmpOp.eq)
    (hT : (if cmp == CmpOp.ne then val ≠ 0#32 else val = 0#32) → Jp (v1, v2, nextMode, ()) m)
    (hF : ¬(if cmp == CmpOp.ne then val ≠ 0#32 else val = 0#32) → Jp (cu, cv, mode, ()) m) :
    wp Γ Q X (eGeqPopBranchG stk base cu cv mode val cmp nextMode Jp) m := by
  refine wp_join_state (ts := [i64, i64, i32]) (α := BitVec 64 × BitVec 64 × BitVec 32)
    (fun s => (s.1, s.2.1, s.2.2, ())) (fun s m' => m = m' ∧ Jp (s.1, s.2.1, s.2.2, ()) m')
    (fun _ _ _ ⟨rfl, h⟩ => h) (fun J hJ => ?_)
  rcases hcmp with rfl | rfl <;> by_cases hv : val = 0#32
  · subst hv; fsimp [wpG]
    exact ⟨fun h => absurd rfl h, fun _ => hJ (cu, cv, mode) m ⟨rfl, hF (by simp)⟩⟩
  · fsimp [wpG]; exact ⟨fun _ => lkTriLoad1G hcells ha1 (lkTriLoad2G hcells ha2
      (hJ (v1, v2, nextMode) m ⟨rfl, hT (by simp [hv])⟩)), fun h => absurd h hv⟩
  · subst hv; fsimp [wpG]; exact ⟨fun _ => lkTriLoad1G hcells ha1 (lkTriLoad2G hcells ha2
      (hJ (v1, v2, nextMode) m ⟨rfl, hT (by simp)⟩)), fun h => absurd rfl h⟩
  · fsimp [wpG]; exact ⟨fun h => absurd h hv, fun _ => hJ (cu, cv, mode) m ⟨rfl, hF (by simp [hv])⟩⟩

private theorem lkGeqMode2Pop_tz_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {lu0 lv0 : LkLevel} {st : LkGeqTzSt} {F : Mem 64 → Prop} {m2 : Mem 64}
    {Jm2 : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hI : st.Inv H ext lu0 lv0) (hmode : st.mode = 2#32) (htopZ : st.top ≠ 0#64)
    (hm2 : st.Mem rt H ext F m2)
    (hJm2 : ∀ st' : LkGeqTzSt, st'.work < st.work → st'.Inv H ext lu0 lv0 →
      st'.Mem rt H ext F m2 → Jm2 st'.args m2) :
    wp Γ Q X (gBin64 (OpCode.sub i64) (Arg.var st.top) (Arg.imm 1) fun t' =>
      gBin64 (OpCode.mul i64) (Arg.var t') (Arg.imm 3) fun b =>
      gIdx8 st.stk b fun p0 => Expr.load i64 (Arg.var p0) fun kv =>
      Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun p =>
        Expr.jump Jm2 (Arg.var st.cap, Arg.var st.stk, Arg.var t', Arg.var p.1, Arg.var p.2.1,
          Arg.var p.2.2.1, Arg.var st.val, ())) Blocks.nil) fun Jp =>
      gCmp64 CmpOp.eq (Arg.var kv) (Arg.imm 0) fun c0 =>
      Expr.jnz (Arg.var c0) (eGeqPopBranchG st.stk b st.cu st.cv 2#32 st.val CmpOp.ne 0 Jp.1)
      (Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun p =>
        Expr.jump Jp.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ())) Blocks.nil) fun Jp1 =>
      gCmp64 CmpOp.eq (Arg.var kv) (Arg.imm 1) fun c1 =>
      Expr.jnz (Arg.var c1) (eGeqPopBranchG st.stk b st.cu st.cv 2#32 st.val CmpOp.eq 0 Jp1.1)
      (eGeqPopBranchG st.stk b st.cu st.cv 2#32 st.val CmpOp.eq 1 Jp1.1))) m2 := by
  rcases hI with ⟨hstk0, hnone, hflen, htopLe, hcapPos, hcapLe, hrawCap, hrawLt, htot, hcu, hcv,
    hdu, hdv, hfrMem, _, hvalB, hinv⟩
  have hval01 := hvalB hmode; dsimp only [LkGeqTzSt.Mem] at hm2
  obtain ⟨frInit, k, pu, pv, fu, fv, hfrEq, htopSub, htot', hcells, hmerged⟩ :=
    lkTriPopPrepG (stk := st.stk) (tail := st.tail)
      (F := LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext st.stk st.rawCap) ⋆ F)
      htopZ hflen (by omega) (by omega) (by fperm hm2)
  obtain ⟨ha0, ha1, ha2⟩ := lkTriAddrG st.stk (st.top - 1#64)
    (by rw [htopSub]; rw [hfrEq] at hflen; simp at hflen; omega)
  obtain ⟨hfu, hfv, hdfu, hdfv, hk012⟩ := hfrMem (k, pu, pv, fu, fv) (by rw [hfrEq]; simp)
  have hInvEq : lkGeqContEvalG (lkGeqFrameApplyG (st.val != 0#32) k fu fv) frInit =
      LkLevel.geqCore lu0 lv0 := by
    dsimp only [lkGeqStateEvalG] at hinv; rw [hmode, hfrEq, lkGeqContEvalG_append] at hinv
    simpa [lkGeqContEvalG] using hinv
  have hWBase : st.work = lkGeqStackWorkG frInit + lkGeqFrameWorkG (k, pu, pv, fu, fv) := by
    dsimp only [LkGeqTzSt.work, lkGeqStateWorkG]; rw [hmode, hfrEq, lkGeqStackWorkG_append]
    simp [lkGeqStackWorkG]
  let PopSt := BitVec 64 × BitVec 64 × BitVec 32 × LkLevel × LkLevel
  fsimp [wpG]; refine lkTriLoad0G hcells (by exact ha0.trans (by rw [htopSub])) ?_
  refine wp_join_state (ts := [i64, i64, i32]) (α := PopSt) (fun s => (s.1, s.2.1, s.2.2.1, ()))
    (fun ⟨nu, nv, nm, nlu, nlv⟩ m' => m2 = m' ∧ LiveLevelIn H nu nlu ∧ LiveLevelIn H nv nlv ∧
      nlu.structDepth < 2 ^ 64 ∧ nlv.structDepth < 2 ^ 64 ∧ (nm = 0#32 ∨ nm = 1#32 ∨ nm = 2#32) ∧
      lkGeqStateWorkG nm nlu nlv frInit < st.work ∧
      lkGeqStateEvalG nm st.val nlu nlv frInit = LkLevel.geqCore lu0 lv0)
    (fun _ ⟨nu, nv, nm, nlu, nlv⟩ _ ⟨rfl, hnu, hnv, hdnu, hdnv, hnm, hwk, hev⟩ =>
      hJm2 ⟨st.cap, st.stk, st.top - 1#64, nu, nv, nm, st.val, nlu, nlv, frInit, st.rawCap,
        Int.toBytes 8 k.toInt ++ Int.toBytes 8 pu.toInt ++ Int.toBytes 8 pv.toInt ++ st.tail⟩
        hwk (by dsimp only [LkGeqTzSt.Inv]; exact ⟨hstk0, hnone, htopSub.symm,
          by rw [htopSub]; rw [hfrEq] at hflen; simp at hflen; omega, hcapPos, hcapLe, hrawCap,
          hrawLt, htot'.trans htot, hnu, hnv, hdnu, hdnv,
          fun f hf => hfrMem f (by rw [hfrEq]; exact List.mem_append_left _ hf),
          hnm, fun _ => hval01, hev⟩) (by dsimp only [LkGeqTzSt.Mem]; fperm hmerged))
    (fun Jp hJp => ?_)
  have hStep : ∀ (nm : BitVec 32) (nlu nlv : LkLevel) (nu nv : BitVec 64),
      LiveLevelIn H nu nlu → LiveLevelIn H nv nlv → nlu.structDepth < 2 ^ 64 →
      nlv.structDepth < 2 ^ 64 → (nm = 0#32 ∨ nm = 1#32 ∨ nm = 2#32) →
      (if nm = 0#32 then lkGeqWork0G nlu nlv else if nm = 1#32 then lkGeqWork1G nlu nlv else 0) <
        lkGeqFrameWorkG (k, pu, pv, fu, fv) →
      (if nm = 0#32 then LkLevel.geqCore nlu nlv else if nm = 1#32 then lkGeqMode1G nlu nlv
        else st.val != 0#32) = lkGeqFrameApplyG (st.val != 0#32) k fu fv →
      Jp (nu, nv, nm, ()) m2 := fun nm nlu nlv nu nv h1 h2 h3 h4 h5 h6 h7 =>
    hJp (nu, nv, nm, nlu, nlv) m2 ⟨rfl, h1, h2, h3, h4, h5,
      by rw [hWBase]; dsimp only [lkGeqStateWorkG]; omega,
      by dsimp only [lkGeqStateEvalG]; rw [h7]; exact hInvEq⟩
  have h1 := ha1.trans (by rw [htopSub]); have h2 := ha2.trans (by rw [htopSub])
  rcases hk012 with rfl | hk12
  · fsimp [wpG]; refine ⟨fun _ => lkGeqPopBranch_tz_wp hcells h1 h2 (Or.inl rfl)
      (fun hv => hStep 0#32 fu fv pu pv hfu hfv hdfu hdfv (Or.inl rfl) (by simp [lkGeqFrameWorkG])
        (by rcases hval01 with h | h <;> simp [h, lkGeqFrameApplyG] at hv ⊢))
      (fun hv => hStep 2#32 st.lu st.lv st.cu st.cv hcu hcv hdu hdv (Or.inr (Or.inr rfl))
        (by simp [lkGeqFrameWorkG]; omega)
        (by rcases hval01 with h | h <;> simp [h, lkGeqFrameApplyG] at hv ⊢)),
      fun h => absurd rfl h⟩
  · have hne0 : k ≠ 0#64 := by rcases hk12 with rfl | rfl <;> decide
    fsimp [wpG]; refine ⟨fun h => absurd h hne0, fun _ => wp_join_state (ts := [i64, i64, i32])
      (α := BitVec 64 × BitVec 64 × BitVec 32) (fun s => (s.1, s.2.1, s.2.2, ()))
      (fun s m' => m2 = m' ∧ Jp (s.1, s.2.1, s.2.2, ()) m') (fun _ _ _ ⟨rfl, h⟩ => h)
      (fun Jp1 hJp1 => ?_)⟩
    have hShort : (k = 1#64 ∨ k = 2#64) → ¬st.val = 0#32 → Jp1 (st.cu, st.cv, 2#32, ()) m2 :=
      fun hk hv => hJp1 (st.cu, st.cv, 2#32) m2 ⟨rfl, hStep 2#32 st.lu st.lv st.cu st.cv hcu hcv
        hdu hdv (Or.inr (Or.inr rfl))
        (by rcases hk with rfl | rfl <;> simp [lkGeqFrameWorkG] <;> omega)
        (by rcases hk with rfl | rfl <;> rcases hval01 with h | h <;>
              simp [h, lkGeqFrameApplyG] at hv ⊢)⟩
    rcases hk12 with rfl | rfl
    · fsimp [wpG]; exact ⟨fun _ => lkGeqPopBranch_tz_wp hcells h1 h2 (Or.inr rfl)
        (fun hv => hJp1 (pu, pv, 0#32) m2 ⟨rfl, hStep 0#32 fu fv pu pv hfu hfv hdfu hdfv
          (Or.inl rfl) (by simp [lkGeqFrameWorkG])
          (by rcases hval01 with h | h <;> simp [h, lkGeqFrameApplyG] at hv ⊢)⟩)
        (fun hv => hShort (Or.inl rfl) (by simpa using hv)), fun h => absurd rfl h⟩
    · fsimp [wpG]; exact ⟨fun h => absurd h (by decide), fun _ => lkGeqPopBranch_tz_wp hcells h1 h2
        (Or.inr rfl)
        (fun hv => hJp1 (pu, pv, 1#32) m2 ⟨rfl, hStep 1#32 fu fv pu pv hfu hfv hdfu hdfv
          (Or.inr (Or.inl rfl)) (by simp [lkGeqFrameWorkG])
          (by rcases hval01 with h | h <;> simp [h, lkGeqFrameApplyG] at hv ⊢)⟩)
        (fun hv => hShort (Or.inr rfl) (by simpa using hv))⟩

public section

/-! ## 4. Main Theorem: `lk_level_is_geq_core_twoZone_wp` -/

/-- Read-only two-zone FrameCalc WP soundness proof of `Core/Level.lean:lk_level_is_geq_core`
(ZERO `LkBaseWorld`, ZERO `lkLevelSize < 2^60`!). -/
theorem lk_level_is_geq_core_twoZone_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetLiveSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec) :
    ∀ xs m Q X, lkLevelIsGeqCoreTwoZoneSpec xs m Q X →
      Func.wp Γ lk_level_is_geq_core.body xs m Q X := by
  dsimp [lk_level_is_geq_core]
  rintro ⟨rt, pool, u0, v0, ⟨⟩⟩ m0 Q X ⟨H, ext, lu0, lv0, F, hcs, hmpzB, hu0, hv0, hm0, hQ0⟩
  unfold Func.wp lk_level_is_geq_core_body
  have hal := lkTwoZoneExt_align16 hm0
  have hdu0 : lu0.structDepth < 2 ^ 64 :=
    Nat.lt_trans (liveLevelIn_structDepth_lt_2_60 hal hu0) (by decide)
  have hdv0 : lv0.structDepth < 2 ^ 64 :=
    Nat.lt_trans (liveLevelIn_structDepth_lt_2_60 hal hv0) (by decide)
  by_cases huv : u0 = v0
  · subst huv; have heq := liveLevelIn_det_tz hmpzB hm0 hu0 hv0; subst heq; fsimp [wpG]
    exact hQ0 1#32 m0 hm0 (Or.inl (by rw [lkGeqCore_self_g]; rfl))
  · fsimp [wpG]; refine ⟨fun h => absurd h huv, fun _ => ?_⟩; by_cases hvZ : v0 = 1#64
    · have hlvZ := (liveLevelIn_zero_iff_tz hv0).1.mp hvZ; subst hvZ
      exact ⟨fun _ => hQ0 1#32 m0 hm0 (Or.inl (by rw [hlvZ, lkGeqCore_zero_r_g]; rfl)),
        fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h hvZ, fun _ =>
        wpCall hMalloc <| lkTwoZoneExt_malloc hm0 fun raw m1 hres => ?_⟩
      rcases hres with ⟨rfl, _, hm1⟩ | ⟨ac1, hraw0, _, hac1, _, _, hac1Lt, hnone1, _, hm1⟩
      · fsimp [wpG]; exact ⟨fun _ => hQ0 2#32 m1 hm1 (Or.inr rfl), fun h => absurd rfl h⟩
      · obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack (by fperm hm1 :
          (region raw ac1 ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw ac1) ⋆
            F)) m1)
        have hcap1_le : 384 ≤ ac1 := hac1; fsimp [wpG]; refine ⟨fun h => absurd h hraw0, fun _ =>
          wp_while_record (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := LkGeqTzSt)
            LkGeqTzSt.args LkGeqTzSt.work (LkGeqTzSt.Inv H ext lu0 lv0)
            (LkGeqTzSt.Mem rt H ext F) emp
            (fun _L hL => hL ⟨16#64, raw, 0#64, u0, v0, 0#32, 0#32, lu0, lv0, [], ac1, bs1⟩ m1
              (by dsimp only [LkGeqTzSt.Inv]
                  exact ⟨hraw0, hnone1, rfl, by decide, by decide, by decide, hcap1_le, by omega,
                    by simp [hbs1Len], hu0, hv0, hdu0, hdv0, fun _ h => by simp at h, Or.inl rfl,
                    fun h => absurd h (by decide), by simp [lkGeqStateEvalG, lkGeqContEvalG]⟩)
              (by dsimp only [LkGeqTzSt.Mem]; rw [sep_emp]; fperm hm1r))
            fun _L st m2 hI hm2 ih => ?_⟩
        have hI0 := hI
        rcases st with ⟨cap, stk, top, cu, cv, mode, val, lu, lv, frames, rawCap, tail⟩
        let st : LkGeqTzSt := ⟨cap, stk, top, cu, cv, mode, val, lu, lv, frames, rawCap, tail⟩
        dsimp only [LkGeqTzSt.Inv] at hI
        rcases hI with ⟨hstk0, hnone, hflen, htopLe, hcapPos, hcapLe, hrawCap, hrawLt, htot, hcu,
          hcv, hdu, hdv, hfrMem, hmode, hvalB, hinv⟩
        rw [sep_emp] at hm2; dsimp only [Blocks.get, LkGeqTzSt.args, LkGeqTzSt.Mem] at hm2 ⊢
        have hlenBs : (bytes64 (lkTriWordsG frames) ++ tail).length = rawCap := by
          rw [List.length_append, bytes64_length, lkTriWordsG_length]; omega
        fsimp [wpG]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        let Next (st' : LkGeqTzSt) (m' : Mem 64) : Prop :=
          st'.work < st.work ∧ st'.Inv H ext lu0 lv0 ∧ st'.Mem rt H ext F m'
        refine wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := LkGeqTzSt)
          LkGeqTzSt.args Next (fun _ st' m' ⟨hm, hi, hmem⟩ =>
            ih st' m' hm hi (by rw [sep_emp]; exact hmem)) (fun J1 hJ1 => ?_)
        rcases hmode with rfl | rfl | rfl
        · fsimp [wpG]; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hRet1 : ∀ m' (he : LkLevel.geqCore lu lv = true), st.Mem rt H ext F m' →
              Next { st with mode := 2#32, val := 1#32 } m' := fun m' he hm' =>
            ⟨by dsimp only [st, LkGeqTzSt.work, lkGeqStateWorkG]
                simp only [ite_true, show (2#32 : BitVec 32) ≠ 0#32 by decide,
                  show (2#32 : BitVec 32) ≠ 1#32 by decide, ite_false]
                have := lkGeqWork0G_pos lu lv; omega,
             lkGeqTzSt_upd hI0 hcu hcv hdu hdv (Or.inr (Or.inr rfl)) (fun _ => Or.inr rfl)
               (by simpa [st, lkGeqStateEvalG, he] using hinv), hm'⟩
          by_cases hcvZ : cv = 1#64
          · have hlvZ := (liveLevelIn_zero_iff_tz hcv).1.mp hcvZ
            have h := hRet1 m2 (by rw [hlvZ, lkGeqCore_zero_r_g]) hm2; subst hcvZ
            exact ⟨fun _ => ih _ m2 h.1 h.2.1 (by rw [sep_emp]; exact h.2.2), fun h => absurd rfl h⟩
          · have hlvNZ : lv ≠ .zero := fun h => hcvZ ((liveLevelIn_zero_iff_tz hcv).1.mpr h)
            refine ⟨fun h => absurd h hcvZ, fun _ =>
              wpCall hEq <| lkTwoZoneExt_level_eq hmpzB hm2 hcu hcv fun _ m3 hm3 heq => ?_⟩
            rcases heq with rfl | rfl
            · cases heqb : (lu == lv) with
              | true =>
                simp only [↓reduceIte]; have hlueq := eq_of_beq heqb
                fsimp [wpG]; refine ⟨fun h => absurd h (by decide), fun _ =>
                  wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := LkGeqTzSt)
                    LkGeqTzSt.args Next (fun _ s m' h => hJ1 s m' h) (fun _ hJ => by
                      have h := hJ _ m3 (hRet1 m3 (by rw [hlueq, lkGeqCore_self_g]) hm3)
                      fsimp [wpG]; exact ⟨fun _ => h, fun h => absurd h (by decide)⟩)⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]; fsimp [wpG]
                let f6 (s : LkGeqTzSt) := (s.cap, s.stk, s.top, s.cu, s.cv, s.mode, ())
                let f3 (s : LkGeqTzSt) := (s.cu, s.cv, s.mode, ())
                let NextV (s : LkGeqTzSt) (m' : Mem 64) := s.val = val ∧ Next s m'
                let NextP (s : LkGeqTzSt) (m' : Mem 64) :=
                  s.cap = cap ∧ s.stk = stk ∧ s.top = top ∧ s.val = val ∧ Next s m'
                refine ⟨fun h => absurd h (by decide), fun _ =>
                  wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := LkGeqTzSt)
                    LkGeqTzSt.args Next (fun _ s m' h => hJ1 s m' h) (fun _ hJm0 => ?_)⟩
                fsimp [wpG]; refine ⟨fun h => absurd rfl h, fun _ =>
                  wp_join_state (ts := [i64, i64, i64, i64, i64, i32]) (α := LkGeqTzSt) f6 NextV
                    (fun _ s m' ⟨hv, hN⟩ => by rw [← hv]; exact hJm0 s m' hN)
                    (fun Jm0a hJm0a => wp_join_state0 (α := Unit)
                      (fun _ m' => m3 = m' ∧ ∀ v1 v2, lv ≠ .max v1 v2) ?_ ?_)⟩
                · rintro _Jnv _ _ ⟨rfl, hnmv⟩
                  refine wp_join_state (ts := [i64, i64, i64, i64, i64, i32]) (α := LkGeqTzSt) f6
                    NextV (fun _ s m' h => hJm0a s m' h) (fun Jm0b hJm0b => wp_join_state0
                      (α := Unit) (fun _ m' => m3 = m' ∧ ∀ u1 u2, lu ≠ .max u1 u2) ?_ ?_)
                  · rintro _Jnu _ _ ⟨rfl, hnmu⟩
                    refine wp_join_state (ts := [i64, i64, i32]) (α := LkGeqTzSt) f3 NextP
                      (fun _ s m' ⟨hc, hs, ht, hv, hN⟩ => by
                        rw [← hc, ← hs, ← ht]; exact hJm0b s m' ⟨hv, hN⟩)
                      (fun Jm0c hJm0c => wp_join_state0 (α := Unit)
                        (fun _ m' => m3 = m' ∧ ∀ u1 u2, lu ≠ .imax u1 u2) ?_ ?_)
                    · rintro _Jni _ _ ⟨rfl, hniu⟩
                      refine wp_join_state (ts := [i64, i64, i32]) (α := LkGeqTzSt) f3 NextP
                        (fun _ s m' h => hJm0c s m' h) (fun Jm0d hJm0d => ?_)
                      have hFall : (∀ u' v', lu = .succ u' → lv ≠ .succ v') →
                          Jm0d (cu, cv, 1#32, ()) m3 := fun hns =>
                        let ⟨heqF, hwkF⟩ := lkGeq_step_fallback_g heqb hlvNZ hnmv hnmu hniu hns
                        hJm0d { st with mode := 1#32 } m3 ⟨rfl, rfl, rfl, rfl,
                          by dsimp only [st, LkGeqTzSt.work, lkGeqStateWorkG]
                             simp only [ite_true, show (1#32 : BitVec 32) ≠ 0#32 by decide,
                               ite_false]; omega,
                          lkGeqTzSt_upd hI0 hcu hcv hdu hdv (Or.inr (Or.inl rfl))
                            (fun h => absurd h (by decide))
                            (by simpa [st, lkGeqStateEvalG, heqF] using hinv), hm3⟩
                      by_cases huZ : lu = .zero
                      · have h1 := (isTaggedScalar_iff_and1_ne cu).mp
                          ((liveLevelIn_zero_iff_tz hcu).2.mpr huZ)
                        fsimp [wpG]; exact ⟨fun h => absurd h h1,
                          fun _ => hFall (fun _ _ h => by rw [huZ] at h; cases h)⟩
                      · have handU := (isTaggedScalar_false_iff_and1_eq cu).mp
                          (Bool.eq_false_iff.mpr fun h => huZ
                            ((liveLevelIn_zero_iff_tz hcu).2.mp h))
                        have handV := (isTaggedScalar_false_iff_and1_eq cv).mp
                          (Bool.eq_false_iff.mpr fun h => hlvNZ
                            ((liveLevelIn_zero_iff_tz hcv).2.mp h))
                        fsimp [wpG]; refine ⟨fun _ => ?_, fun h => absurd handU h⟩
                        refine ⟨fun _ => wpCall hTag <| lkTwoZoneExt_level_tag hcs hm3 hcu ?_,
                          fun h => absurd handV h⟩; cases lu with
                        | succ u' =>
                          fsimp [wpG]; refine ⟨fun _ => wpCall hTag <|
                            lkTwoZoneExt_level_tag hcs hm3 hcv ?_, fun h => absurd rfl h⟩
                          cases lv with
                          | succ v' =>
                            obtain ⟨heqS, hwkS⟩ := lkGeq_step_succ_succ_g heqb
                            fsimp [wpG]; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                            refine wpCall hGet <| lkTwoZoneExt_level_succ_arg_ro hcs hm3 hcu
                              fun up hup => wpCall hGet <| lkTwoZoneExt_level_succ_arg_ro hcs hm3
                                hcv fun vp hvp => ?_
                            exact hJm0d { st with cu := up, cv := vp, lu := u', lv := v' } m3
                              ⟨rfl, rfl, rfl, rfl,
                                by dsimp only [st, LkGeqTzSt.work, lkGeqStateWorkG]; simp; omega,
                                lkGeqTzSt_upd (mode' := 0#32) hI0 hup hvp
                                  (by simp [LkLevel.structDepth] at hdu; omega)
                                  (by simp [LkLevel.structDepth] at hdv; omega) (Or.inl rfl)
                                  (fun h => absurd h (by decide))
                                  (by simpa [st, lkGeqStateEvalG, heqS] using hinv), hm3⟩
                          | zero => exact absurd rfl hlvNZ | max a b => exact absurd rfl (hnmv a b)
                          | _ =>
                            fsimp [wpG]; dsimp only [lkLevelTag]
                            exact ⟨fun h => absurd h (by decide),
                              fun _ => hFall (fun _ _ _ h => by cases h)⟩
                        | zero => exact absurd rfl huZ | max a b => exact absurd rfl (hnmu a b)
                        | imax a b => exact absurd rfl (hniu a b)
                        | _ =>
                          fsimp [wpG]; dsimp only [lkLevelTag]
                          exact ⟨fun h => absurd h (by decide),
                            fun _ => hFall (fun _ _ h => by cases h)⟩
                    · intro Jni hJni
                      refine lkGeqTagCheck_tz_wp hTag hcs hcu hm3 (fun _ ht => ?_)
                        (fun hm => hJni () m3 ⟨rfl, lkGeq_not_imax_g hm⟩); cases lu with
                      | imax u1 u2 =>
                        obtain ⟨heqI, hwkI⟩ := lkGeq_step_imax_l_g heqb hlvNZ hnmv
                        refine wpCall hGet <| lkTwoZoneExt_level_imax_rhs_ro hcs hm3 hcu
                          fun up2 hup2 => ?_
                        exact hJm0c { st with cu := up2, lu := u2 } m3 ⟨rfl, rfl, rfl, rfl,
                          by dsimp only [st, LkGeqTzSt.work, lkGeqStateWorkG]; simp; omega,
                          lkGeqTzSt_upd (mode' := 0#32) hI0 hup2 hcv (lkLevel_imax_depth_lt_g hdu).2
                            hdv (Or.inl rfl) (fun h => absurd h (by decide))
                            (by simpa [st, lkGeqStateEvalG, heqI] using hinv), hm3⟩
                      | _ => simp [lkLevelTag] at ht
                  · intro Jnu hJnu
                    refine lkGeqTagCheck_tz_wp hTag hcs hcu hm3 (fun _ ht => ?_)
                      (fun hm => hJnu () m3 ⟨rfl, lkGeq_not_max_g hm⟩); cases lu with
                    | max u1 u2 =>
                      obtain ⟨heqM, hwkM⟩ := lkGeq_step_max_l_g heqb hlvNZ hnmv
                      refine wp_join_state (ts := [i64, i64])
                        (α := BitVec 64 × BitVec 64 × Nat × List UInt8) (fun s => (s.1, s.2.1, ()))
                        (LkGeqGrowInvTz rt H ext F st 2) ?_ ?_
                      · rintro _Jg ⟨cap', stk', rawCap', tail'⟩ m4 hG
                        dsimp only [Blocks.get, LkGeqGrowInvTz, st] at hG ⊢
                        rcases hG with ⟨hstk0', hnone', hfit2, hcapPos', hcapLe', hrawCap',
                          hrawLt', htot', hm4⟩
                        obtain ⟨ha0, ha1, ha2⟩ := lkTriAddrG stk' top (by omega)
                        obtain ⟨_, _, _, hsp0⟩ := lkTriPushPrepG (stk := stk') (st := frames)
                          (tail := tail')
                          (F := LkTwoZoneExtInv rt H LkPersistMap.empty
                            (AllocMap.insert ext stk' rawCap') ⋆ F)
                          (by omega) (by omega) (by fperm hm4)
                        obtain ⟨hok0, hm5⟩ := lkTriStore0G (a := stk' + top * 3 * 8) 2#64 hsp0
                          (by rw [ha0, hflen])
                        obtain ⟨hok1, hm6⟩ := lkTriStore1G (a := stk' + (top * 3 + 1#64) * 8) cu hm5
                          (by rw [ha1, hflen])
                        obtain ⟨hok2, hm7⟩ := lkTriStore2G (a := stk' + (top * 3 + 2#64) * 8) cv hm6
                          (by rw [ha2, hflen])
                        have ht1 := bv64_add_nat (a := top) (n := 1) (by omega)
                        have ht2 := bv64_add_nat (a := top + 1#64) (n := 1) (by rw [ht1]; omega)
                        rw [ht1] at ht2; let fr1 := frames ++ [(2#64, cu, cv, .max u1 u2, lv)]
                        have hfr1Len : fr1.length = (top + 1#64).toNat := by simp [fr1, hflen, ht1]
                        obtain ⟨hb0, hb1, hb2⟩ := lkTriAddrG stk' (top + 1#64) (by rw [ht1]; omega)
                        obtain ⟨_, _, _, hsp1⟩ := lkTriPushPrepG (st := fr1) (tail := tail'.drop 24)
                          (by simp; omega) (by simp [fr1, List.length_drop]; omega)
                          (lkTriPushFinishG (lu := .max u1 u2) (lv := lv) (by simp; omega) hm7)
                        obtain ⟨hok3, hm8⟩ := lkTriStore0G (a := stk' + (top + 1#64) * 3 * 8) 1#64
                          hsp1 (by rw [hb0, hfr1Len])
                        fsimp [wpG]; refine ⟨hok0, hok1, hok2, hok3, wpCall hGet <|
                          lkTwoZoneExt_level_max_rhs_ro hcs (lkTriCells_to_W_g hm8) hcu
                            fun up2 hup2 => ?_⟩
                        obtain ⟨hok4, hm9⟩ := lkTriStore1G
                          (a := stk' + ((top + 1#64) * 3 + 1#64) * 8) up2 hm8 (by rw [hb1, hfr1Len])
                        obtain ⟨hok5, hm10⟩ := lkTriStore2G
                          (a := stk' + ((top + 1#64) * 3 + 2#64) * 8) cv hm9 (by rw [hb2, hfr1Len])
                        have hm10_w := lkTriPushFinishG_w (lu := u2) (lv := lv)
                          (by simp [fr1, List.length_drop]; omega) hm10
                        fsimp [wpG]; refine ⟨hok4, hok5, wpCall hGet <|
                          lkTwoZoneExt_level_max_lhs_ro hcs hm10_w hcu fun up1 hup1 => ?_⟩
                        obtain ⟨hdu1, hdu2⟩ := lkLevel_max_depth_lt_g hdu
                        exact hJm0b ⟨cap', stk', (top + 1#64) + 1#64, up1, cv, 0#32, val, u1, lv,
                            fr1 ++ [(1#64, up2, cv, u2, lv)], rawCap', (tail'.drop 24).drop 24⟩ _
                          ⟨rfl, by dsimp only [st, LkGeqTzSt.work, lkGeqStateWorkG]
                                   simp only [fr1, lkGeqStackWorkG_append, lkGeqStackWorkG,
                                     lkGeqFrameWorkG, ite_true,
                                     show (1#64 : BitVec 64) ≠ 2#64 by decide, ite_false]; omega,
                            by dsimp only [LkGeqTzSt.Inv]; refine ⟨hstk0', hnone',
                              by simp [fr1, hflen, ht2], by rw [ht2]; omega, hcapPos', hcapLe',
                              hrawCap', hrawLt', by simp [fr1, List.length_drop]; omega, hup1, hcv,
                              hdu1, hdv, fun f hf => by
                                rcases List.mem_append.mp hf with h1 | h2
                                · rcases List.mem_append.mp h1 with h11 | h12
                                  · exact hfrMem f h11
                                  · simp at h12; subst h12
                                    exact ⟨hcu, hcv, hdu, hdv, Or.inr (Or.inr rfl)⟩
                                · simp at h2; subst h2
                                  exact ⟨hup2, hcv, hdu2, hdv, Or.inr (Or.inl rfl)⟩,
                              Or.inl rfl, fun h => absurd h (by decide), by
                                dsimp only [lkGeqStateEvalG]
                                rw [lkGeqContEvalG_append, lkGeqContEvalG_append]
                                simpa [fr1, lkGeqStateEvalG, lkGeqContEvalG, lkGeqFrameApplyG,
                                  heqM] using hinv⟩, hm10_w⟩
                      · intro Jg hJg; have hadd2 := bv64_add_nat (a := top) (n := 2) (by omega)
                        by_cases hneed : cap.toNat < top.toNat + 2
                        · have hgt := bv64_ult_iff_g.1.mpr (by rw [hadd2]; exact hneed :
                            cap.toNat < (top + 2#64).toNat)
                          have hncap := bv64_shl1_add2 hcapLe
                          fsimp [wpG]; refine jnzBT hgt (lkTriReallocBody_tz_wp hFree hRealloc hI0
                            (by dsimp only [st]; rw [hncap]; omega) (by rw [hncap]; omega) hm3
                            (fun m' hm' => hQ0 2#32 m' hm' (Or.inr rfl))
                            fun np newCap tail' m' hnp0 hnpNone hle' h24' hlt' htot' hm' =>
                            hJg ((cap <<< (1 : Nat)) + (2 : BitVec 64), np, newCap, tail') m' (by
                              dsimp only [LkGeqGrowInvTz, st]; exact ⟨hnp0, hnpNone,
                                by rw [hncap]; omega, by rw [hncap]; omega, hle', h24', hlt',
                                htot', hm'⟩))
                        · have hgt := bv64_ult_iff_g.2.mpr (by rw [hadd2]; exact hneed :
                            ¬cap.toNat < (top + 2#64).toNat)
                          fsimp [wpG]; exact jnzBF hgt (hJg (cap, stk, rawCap, tail) m3 (by
                            dsimp only [LkGeqGrowInvTz, st]; exact ⟨hstk0, hnone, by omega, hcapPos,
                              hcapLe, hrawCap, hrawLt, htot, hm3⟩))
                    | _ => simp [lkLevelTag] at ht
                · intro Jnv hJnv; refine lkGeqTagCheck_tz_wp hTag hcs hcv hm3 (fun _ ht => ?_)
                    (fun hm => hJnv () m3 ⟨rfl, lkGeq_not_max_g hm⟩); cases lv with
                  | max v1 v2 =>
                    obtain ⟨heqR, hwkR⟩ := lkGeq_step_max_r_g heqb
                    exact lkGeqGrowPush1_tz_wp (st := st) (lu0 := lu0) (lv0 := lv0)
                      (cont := fun c' s' t' v' => Expr.jump Jm0a
                        (Arg.var c', Arg.var s', Arg.var t', Arg.var cu, Arg.var v',
                          Arg.var (0#32 : BitVec 32), ()))
                      hFree hRealloc hGet
                      (fun hm' hq => lkTwoZoneExt_level_max_rhs_ro hcs hm' hcv hq)
                      (fun hm' hq => lkTwoZoneExt_level_max_lhs_ro hcs hm' hcv hq)
                      hI0 (lkLevel_max_depth_lt_g hdv).1 (lkLevel_max_depth_lt_g hdv).2
                      (by simpa [st] using hwkR) (by simpa [st, lkGeqStateEvalG, heqR] using hinv)
                      hm3 (fun m' hm' => hQ0 2#32 m' hm' (Or.inr rfl))
                      (fun _ _ _ _ _ _ _ hw hi hm => hJm0a _ _ ⟨rfl, hw, hi, hm⟩)
                  | _ => simp [lkLevelTag] at ht
            · clear ih; fsimp [wpG]; exact ⟨fun _ => wpCall hFree <| lkTwoZoneExt_free_bytes hstk0
                (by omega) hnone hlenBs (by fperm hm3) fun m4 hm4 => hQ0 2#32 m4 hm4 (Or.inr rfl),
                fun h => absurd rfl h⟩
        · fsimp [wpG]; refine ⟨fun h => absurd h (by decide), fun _ =>
            wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := LkGeqTzSt)
              LkGeqTzSt.args Next (fun _ s m' h => hJ1 s m' h) (fun _ hJm1 => ?_)⟩
          fsimp [wpG]; refine ⟨fun _ => wp_join_state (ts := [i64, i64, i64, i64, i32, i32])
            (α := LkGeqTzSt) (fun s => (s.cap, s.stk, s.top, s.cv, s.mode, s.val, ()))
            (fun s m' => s.cu = cu ∧ Next s m')
            (fun _ s m' ⟨hcue, hN⟩ => by rw [← hcue]; exact hJm1 s m' hN) (fun Jm1a hJm1a =>
              wp_join_state0 (α := Unit) (fun _ m' => m2 = m' ∧ ∀ v1 v2, lv ≠ .imax v1 v2) ?_ ?_),
            fun h => absurd rfl h⟩
          · rintro _Jni _ _ ⟨rfl, hniv⟩
            have hwk1 : lkGeqWork1G lu lv = 1 := by
              cases lv with | imax a b => exact absurd rfl (hniv a b) | _ => rfl
            have hm1Val : lkGeqMode1G lu lv = ((lu.getLevelOffset == lv.getLevelOffset ||
                lv.getLevelOffset == .zero) && decide (lu.getOffset ≥ lv.getOffset)) := by
              cases lv with | imax a b => exact absurd rfl (hniv a b) | _ => rfl
            have hLH2 := lkTwoZoneExt_to_liveHeapInv hm2 hcs
            refine wpCall hGLOff ⟨rt, H, lu, hLH2, hcu, fun bu hbu _ =>
              wpCall hGLOff ⟨rt, H, lv, hLH2, hcv, fun bv hbv _ =>
              wp_join_state1 (t := i32) (α := BitVec 32) (fun b => b)
                (fun b m' => b = (if (lu.getLevelOffset == lv.getLevelOffset ||
                  lv.getLevelOffset == .zero) then 1#32 else 0#32) ∧ st.Mem rt H ext F m') ?_ ?_⟩⟩
            · rintro _Jb _ m3 ⟨rfl, hm3⟩
              refine wp_join_state1 (t := i32) (α := BitVec 32) (fun v => v)
                (fun v m' => m3 = m' ∧ v = if lkGeqMode1G lu lv then 1#32 else 0#32) ?_ ?_
              · rintro _Jv _ _ ⟨rfl, rfl⟩
                exact hJm1a
                  { st with
                    mode := 2#32
                    val := if lkGeqMode1G lu lv then 1#32 else 0#32 }
                  m3 ⟨rfl, by dsimp only [st, LkGeqTzSt.work, lkGeqStateWorkG]
                              simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide,
                                show (2#32 : BitVec 32) ≠ 0#32 by decide,
                                show (2#32 : BitVec 32) ≠ 1#32 by decide, ite_true, ite_false]
                              rw [hwk1]; omega,
                    lkGeqTzSt_upd hI0 hcu hcv hdu hdv (Or.inr (Or.inr rfl))
                      (fun _ => by cases lkGeqMode1G lu lv <;> simp)
                      (by cases h1 : lkGeqMode1G lu lv <;>
                            simpa [st, lkGeqStateEvalG, h1] using hinv), hm3⟩
              · intro _ hJv
                cases hbo : (lu.getLevelOffset == lv.getLevelOffset || lv.getLevelOffset == .zero)
                · fsimp [wpG]; exact ⟨fun h => absurd rfl h,
                    fun _ => hJv 0#32 m3 ⟨rfl, by rw [hm1Val, hbo]; rfl⟩⟩
                · have hfu := Nat.lt_of_le_of_lt (lkLevel_getOffset_le_structDepth lu) hdu
                  have hfv := Nat.lt_of_le_of_lt (lkLevel_getOffset_le_structDepth lv) hdv
                  fsimp [wpG]; refine ⟨fun _ => wpCall hGOff <|
                    lkTwoZoneExt_level_get_offset hm3 hcu <| wpCall hGOff <|
                    lkTwoZoneExt_level_get_offset hm3 hcv ?_, fun h => absurd h (by decide)⟩
                  by_cases hge : lv.getOffset ≤ lu.getOffset
                  · have hule := (bv64_ule_of_nat_g hfv hfu).1.mpr hge; fsimp [wpG]
                    exact jnzBT hule (hJv 1#32 m3 ⟨rfl, by rw [hm1Val, hbo]; simp [hge]⟩)
                  · have hule := (bv64_ule_of_nat_g hfv hfu).2.mpr hge; fsimp [wpG]
                    exact jnzBF hule (hJv 0#32 m3 ⟨rfl, by rw [hm1Val, hbo]; simp [hge]⟩)
            · intro Jb hJb; by_cases hbvZ : bv = 1#64
              · have hlvZ := (liveLevelIn_zero_iff_tz hbv).1.mp hbvZ; subst hbvZ; fsimp [wpG]
                exact ⟨fun _ => hJb 1#32 m2 ⟨by simp [hlvZ], hm2⟩, fun h => absurd rfl h⟩
              · have hlvNZ : (lv.getLevelOffset == .zero) = false :=
                  beq_false_of_ne fun h => hbvZ ((liveLevelIn_zero_iff_tz hbv).1.mpr h)
                fsimp [wpG]; refine ⟨fun h => absurd h hbvZ, fun _ =>
                  wpCall hEq <| lkTwoZoneExt_level_eq hmpzB hm2 hbu hbv fun _ m3 hm3 hbeq => ?_⟩
                rcases hbeq with rfl | rfl
                · fsimp [wpG]; exact ⟨fun h => (by split at h <;> exact absurd h (by decide)),
                    fun _ => hJb _ m3 ⟨by simp [hlvNZ], hm3⟩⟩
                · fsimp [wpG]; exact ⟨fun _ => wpCall hFree <| lkTwoZoneExt_free_bytes hstk0
                    (by omega) hnone hlenBs (by fperm hm3) fun m4 hm4 =>
                      hQ0 2#32 m4 hm4 (Or.inr rfl), fun h => absurd rfl h⟩
          · intro Jni hJni; refine lkGeqTagCheck_tz_wp hTag hcs hcv hm2 (fun _ ht => ?_)
              (fun hm => hJni () m2 ⟨rfl, lkGeq_not_imax_g hm⟩); cases lv with
            | imax v1 v2 =>
              exact lkGeqGrowPush1_tz_wp (st := st) (lu0 := lu0) (lv0 := lv0)
                (cont := fun c' s' t' v' => Expr.jump Jm1a (Arg.var c', Arg.var s', Arg.var t',
                  Arg.var v', Arg.imm (t := i32) 0, Arg.var val, ()))
                hFree hRealloc hGet
                (fun hm' hq => lkTwoZoneExt_level_imax_rhs_ro hcs hm' hcv hq)
                (fun hm' hq => lkTwoZoneExt_level_imax_lhs_ro hcs hm' hcv hq)
                hI0 (lkLevel_imax_depth_lt_g hdv).1 (lkLevel_imax_depth_lt_g hdv).2
                (by dsimp only [st, lkGeqWork1G]; simp only [ite_true,
                      show (1#32 : BitVec 32) ≠ 0#32 by decide, ite_false]; omega)
                (by simpa [st, lkGeqStateEvalG, lkGeqMode1G] using hinv) hm2
                (fun m' hm' => hQ0 2#32 m' hm' (Or.inr rfl))
                (fun _ _ _ _ _ _ _ hw hi hm => hJm1a _ _ ⟨rfl, hw, hi, hm⟩)
            | _ => simp [lkLevelTag] at ht
        · have hval01 := hvalB rfl; fsimp [wpG]; refine ⟨fun h => absurd h (by decide), fun _ =>
            wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := LkGeqTzSt)
              LkGeqTzSt.args Next (fun _ s m' h => hJ1 s m' h) (fun _ hJm2 => ?_)⟩
          fsimp [wpG]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          by_cases htopZ : top = 0#64
          · subst htopZ; have hfrNil := List.eq_nil_of_length_eq_zero hflen; subst hfrNil
            clear ih; exact ⟨fun _ => wpCall hFree <| lkTwoZoneExt_free_bytes hstk0 (by omega)
              hnone hlenBs (by fperm hm2) fun m3 hm3 => hQ0 val m3 hm3 (Or.inl (by
                rcases hval01 with rfl | rfl <;>
                  simpa [lkGeqStateEvalG, lkGeqContEvalG] using hinv.symm)),
              fun h => absurd rfl h⟩
          · exact ⟨fun h => absurd h htopZ, fun _ => lkGeqMode2Pop_tz_wp (st := st) hI0 rfl htopZ
              hm2 (fun st' hw hi hm => hJm2 st' m2 ⟨hw, hi, hm⟩)⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 liveLevelIn_det_tz
#assert_std3 lkTwoZoneExt_level_succ_arg_ro
#assert_std3 lkTwoZoneExt_level_max_lhs_ro
#assert_std3 lkTwoZoneExt_level_max_rhs_ro
#assert_std3 lkTwoZoneExt_level_imax_lhs_ro
#assert_std3 lkTwoZoneExt_level_imax_rhs_ro
#assert_std3 lkTwoZoneExt_level_param_name_ro
#assert_std3 lkTwoZoneExt_level_mvar_name_ro
#assert_std3 lkLevelIsGeqCoreTwoZoneSpec
#assert_std3 lkLevelIsGeqCoreTwoZoneSpec_xfree
#assert_std3 lk_level_is_geq_core_twoZone_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpGeqCore
