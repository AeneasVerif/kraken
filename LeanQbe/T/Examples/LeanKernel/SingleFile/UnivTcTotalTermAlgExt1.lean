/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
public import LeanQbe.T.Examples.LeanKernel.Core.Abstract
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInst
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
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
# Total Memory-Safety Exact-RC Algebraic Extension WPs Part 1 (`SingleFile/UnivTcTotalTermAlgExt1`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) real compiled C0 WP proofs
closing all `LocalCtx.mk_binding` and `Nat` size-guard gaps on `LkTwoZoneExtInv` + exact `LkRcInv`
(ALL 4 target functions ALREADY belong to `sfFullCompiledTcMod.fns`, `0` new C0 functions,
`0` mocks, `0` `hNoSyn`, `0` `LkBaseWorld`!):

1. `lk_nat_size_in_bytes_le_wp`: inclusive `limbs.length ≤ lkMaxMpzLimbs` WP for
   `lk_nat_size_in_bytes.body` (handles the transient `limbLenNat = lkMaxMpzLimbs` MPZ drop path).
2. `lk_expr_lower_loose_bvars_rc_wp`: exact-RC `LkTwoZoneExtInv` + `LkAlgRcState` WP for
   `lk_expr_lower_loose_bvars.body` wrapping `lk_expr_shift_loose_bvars_core_rc_wp`.
3. `lk_expr_has_loose_bvar_heap_wp`: read-only `LiveExprIn H` WP for `lk_expr_has_loose_bvar.body`
   directly over `MultiHeapInv ⋆ Eq mR` (ZERO `LkExprMemDet`, ZERO `hNoSyn`!).
4. `lk_expr_abstract_rc_wp`: exact-RC `LkTwoZoneExtInv` + `LkAlgRcState` WP for
   `lk_expr_abstract.body` reusing `UnivAlgExprWpInstCore`'s shared 5-word DFS engine!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Std.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
  (bytes64_append region_sep_unpack bytes_to_region_sep bytes8_to_cell64 bytes_u64_realloc_eq)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate (lkShiftBVarFn)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (rcUnit)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase (liveNameIn_upNameAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcTotalTermAlgExt1 leaked arch imports: {arch.toList}"

local fc_simp_set! wpU := [
  op1_eq_mk, op2_eq_mk, op3_eq_mk,
  wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq, wp_let_and_eq, wp_let_or_eq,
  wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_zext_eq, wp_let_trunc_eq,
  wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq,
  evalBits_uge_eq, evalBool_eq_beq, evalBool_ne_bne, evalBool_ult_eq, evalBool_ule_eq,
  evalBool_ugt_eq, evalBool_uge_eq, lift1, lift2, liftCmp, shl_three, cast_eq,
  Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
  Bool.not_eq_true, beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff
]

private theorem jnz_t {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem jnz_p {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
private theorem jnz_np {P A B : Prop} (hp : ¬P) (hb : B) : (P → A) ∧ (¬P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩

private theorem wp_fwd_join_a {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h

private theorem region_sep_unpack_a {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (region p n ⋆ F) m) : ∃ bs : List UInt8, bs.length = n ∧ (bytes p bs ⋆ F) m :=
  region_sep_unpack h

private theorem bytes_to_region_a {p : BitVec 64} {bs : List UInt8} {n : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hlen : bs.length = n) (h : (bytes p bs ⋆ F) m) : (region p n ⋆ F) m := by
  have h1 := bytes_to_region_sep (A := emp) (B := F) hlen (by rw [emp_sep]; exact h)
  rw [emp_sep] at h1; exact h1

/-! ## 1. `lk_nat_size_in_bytes` Inclusive-Limb (`≤ lkMaxMpzLimbs`) WP -/

public section

/-- Canonical `LkObj` `Nat` memory predicate with inclusive limb bound
`limbs.length ≤ lkMaxMpzLimbs` (matching `lk_finish_mpz_limbs` & `lk_nat_size_in_bytes`). -/
@[expose] def LkNatMemLe (o : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  fun m =>
    if n ≤ lkMaxSmallNat then
      o = lkBox (BitVec.ofNat 64 n) ∧ emp m
    else
      ∃ (e : LkHeapObj) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64)
        (limbs : List (BitVec 64)) (limbCap : Nat),
        isTaggedScalar o = false ∧
        e.pay = .mpz mpAlloc mpSize mpD limbs limbCap ∧
        e.pay.Wf e.hdr e.cap ∧
        mpD ≠ 0#64 ∧
        mpSize.toNat = limbs.length ∧
        limbs.length ≤ lkMaxMpzLimbs ∧
        0 < limbs.length ∧
        limbs[limbs.length - 1]! ≠ 0#64 ∧
        limbsVal limbs = n ∧
        e.atPtr o m

/-- Inclusive-limb WP spec of `lk_nat_size_in_bytes(a) -> lkNatSizeInBytes aVal`. -/
@[expose] def lkNatSizeInBytesLeSpec : Spec [i64] [i64] :=
  fun (a, ()) m Q _ =>
    ∃ (aVal : Nat) (R : Mem 64 → Prop),
      (LkNatMemLe a aVal ⋆ R) m ∧ Q (lkNatSizeInBytes aVal, ()) m

theorem lkNatSizeInBytesLeSpec_xfree : lkNatSizeInBytesLeSpec.XFree := by xfree

theorem lkNatSizeInBytesLeSpec_mono : SpecMono lkNatSizeInBytesLeSpec := by
  rintro ⟨a, ⟨⟩⟩ m Q1 Q2 _ _ ⟨aVal, R, hm, hq⟩ himp
  exact ⟨aVal, R, hm, himp _ _ hq⟩

theorem lk_nat_size_in_bytes_le_wp (Γ : Env) :
    ∀ xs m Q X, lkNatSizeInBytesLeSpec xs m Q X →
      Func.wp Γ lk_nat_size_in_bytes.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X ⟨aVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_size_in_bytes, lk_nat_size_in_bytes_body]
  by_cases ha : aVal ≤ lkMaxSmallNat
  · unfold LkNatMemLe at hm; simp only [ha, ↓reduceIte] at hm
    rcases sep_iff.mp hm with ⟨_, _, _, _, ⟨rfl, _⟩, _⟩
    have haOdd : (lkBox (BitVec.ofNat 64 aVal) &&& 1#64) ≠ 0#64 :=
      bne_iff_ne.mp (isTaggedScalar_lkBox _)
    unfold lkNatSizeInBytes at hQ; simp only [ha, ↓reduceIte] at hQ; sym => fsteps
  · unfold LkNatMemLe at hm; simp only [ha, ↓reduceIte] at hm
    rcases sep_iff.mp hm with ⟨m1, m2, rfl, hd, ⟨e, ma, ms, md, ls, lc, haSc, hpay, _, hmd,
      hsz, hlenMax, hpos, htop, hval, hm1⟩, hm2⟩
    have hmA : (e.atPtr a ⋆ R) (m1 ∪ m2) := sep_iff.mpr ⟨m1, m2, rfl, hd, hm1, hm2⟩
    have haEv : (a &&& 1#64) = 0#64 := by unfold isTaggedScalar at haSc; simpa using haSc
    have hnonNeg : ms.slt 0#32 = false := by
      rw [BitVec.slt, BitVec.toInt_eq_toNat_cond]
      simp [show 2 * ms.toNat < 2 ^ 32 by unfold lkMaxMpzLimbs at hlenMax; omega]
    have hlenEq : ls.length = limbLenNat aVal := hval ▸ limbLenNat_eq_of_nonzero_last hpos htop
    have hresEq : BitVec.ofNat 64 (8 * (ms.setWidth 64).toNat) = lkNatSizeInBytes aVal := by
      unfold lkNatSizeInBytes; simp only [ha, ↓reduceIte]
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ms.isLt (by decide)),
        hsz, hlenEq, Nat.mul_comm]
    unfold LkHeapObj.atPtr at hmA; rw [hpay] at hmA
    unfold LkObjPayload.atPtr at hmA; dsimp only at hmA; simp only [hmd, ↓reduceIte] at hmA
    have hmsCell : (cell (t := i32) (a + 12#64) ms ⋆ (LeanObjHdr.bytesRep.atPtr a e.hdr ⋆
        cell (t := i32) (a + 8#64) ma ⋆ cell64 (a + 16#64) md ⋆
        region (a + 24#64) (e.cap - 24) ⋆ array64 md ls ⋆
        region (md + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8) ⋆ R)) (m1 ∪ m2) := by
      fperm hmA
    have hld : loadVal (m1 ∪ m2) i32 (a + 12#64) = some ms := loadVal_cell (by decide) hmsCell
    fsimp [wpU]
    refine ⟨fun h => absurd haEv h, fun _ => ⟨ms, hld, ?_⟩⟩
    have hsltF : ms.slt 0#32 = false := hnonNeg
    refine wp_fwd_join_a fun J hJ => ?_
    fsimp [wpU]
    exact jnz_f hsltF (hJ (ms.setWidth 64, ()) (m1 ∪ m2) (by
      fsimp [wpU]; rw [hresEq]; exact hQ))

/-! ## 2. `lk_expr_lower_loose_bvars` Exact-RC `LkTwoZoneExtInv` WP -/

/-- Exact-RC WP spec of `lk_expr_lower_loose_bvars(rt, e, s, d)` on `LkTwoZoneExtInv` +
`LkAlgRcState`, preserving `LkHeapPin H H'` (hence `H ⊆_heap H'` on all branches including OOM). -/
@[expose] def lkExprLowerLooseBVarsRcSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, ep, s, d, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap)
      (e : LkExpr) (F : Mem 64 → Prop),
      LkExtFramed ext F ∧ LkAlgRcState M H R ∧ LiveExprIn H ep e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapPin H H' →
        LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → LiveExprIn H' r (e.lowerLooseBVarsPure s.toNat d.toNat)) → Q (r, ()) m'

theorem lkExprLowerLooseBVarsRcSpec_xfree : lkExprLowerLooseBVarsRcSpec.XFree := by xfree

theorem lkExprLowerLooseBVarsRcSpec_mono : SpecMono lkExprLowerLooseBVarsRcSpec := by
  rintro ⟨rt, ep, s, d, ⟨⟩⟩ m Q1 Q2 _ _ ⟨M, H, R, ext, e, F, hFr, hSt, he, hm, hQ⟩ himp
  exact ⟨M, H, R, ext, e, F, hFr, hSt, he, hm,
    fun r H' m' hPin hSt' hm' hr => himp _ _ (hQ r H' m' hPin hSt' hm' hr)⟩

theorem lk_expr_lower_loose_bvars_rc_wp (Γ : Env)
    (hCore : Γ.Has "lk_expr_shift_loose_bvars_core" lkExprShiftLooseBVarsCoreRcSpec) :
    ∀ xs m Q X, lkExprLowerLooseBVarsRcSpec xs m Q X →
      Func.wp Γ lk_expr_lower_loose_bvars.body xs m Q X := by
  dsimp [lk_expr_lower_loose_bvars]; rintro ⟨rt, ep, s, d, ⟨⟩⟩ m Q X
    ⟨M, H, R, ext, e, F, hFr, hSt, he, hm, hQ⟩
  unfold Func.wp lk_expr_lower_loose_bvars_body
  apply wp_call_of_spec; apply hCore; dsimp only [vals, Arg.val, lkExprShiftLooseBVarsCoreRcSpec]
  exact ⟨M, H, R, ext, e, F, hFr, hSt, he, hm, fun r H' m' hPin hSt' hm' hr =>
    hQ r H' m' hPin hSt' hm'
      (by simpa [lkShiftBVarFn, show (1 : BitVec 32) ≠ 0#32 by decide] using hr)⟩

/-! ## 3. `lk_expr_has_loose_bvar` Pure Memory-Safety `LiveExprIn`-Backed WP (ZERO `hNoSyn`!) -/

/-- Pure memory-safety `LiveExprIn H`-backed WP spec for `lk_expr_has_loose_bvar(rt, ep, idx)`
directly over read-only `MultiHeapInv rt regs live ⋆ Eq mR` (ZERO `LkExprMemDet`, ZERO `hNoSyn`!).
-/
@[expose] def lkExprHasLooseBVarHeapSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, ep, _idx, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (addrs : List (BitVec 64)) (F : Mem 64 → Prop)
      (e0 : LkExpr) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      LkHeapWf H ∧ (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) ∧ LkHeapTcWf M H ∧
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkHeapObjsMem H addrs ⋆ F) mR ∧
      LiveExprIn H ep e0 ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) → Q (res, ()) m'

theorem lkExprHasLooseBVarHeapSpec_xfree : lkExprHasLooseBVarHeapSpec.XFree := by xfree

theorem lkExprHasLooseBVarHeapSpec_mono : SpecMono lkExprHasLooseBVarHeapSpec := by
  rintro ⟨rt, ep, idx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨M, H, addrs, F, e0, regs, live, mR, h1, h2, h3, h4, h5,
    hm, hmR, he0, hQ⟩ himp
  exact ⟨M, H, addrs, F, e0, regs, live, mR, h1, h2, h3, h4, h5, hm, hmR, he0,
    fun res regs' m' hg hm' hr => himp _ _ (hQ res regs' m' hg hm' hr)⟩

end

/-! ### Private `lkHeapObjsMem` Read-Only Extractors & Self-Contained `MsPsetBuf` Helpers -/

private abbrev MsSlot24s := List (BitVec 64 × BitVec 64 × BitVec 64)
private abbrev MsPairWork := List (BitVec 64 × BitVec 64 × LkExpr)

private def msPairWords : MsPairWork → List (BitVec 64)
  | [] => []
  | (a, b, _) :: rest => a :: b :: msPairWords rest

private theorem msPairWords_len (st : MsPairWork) : (msPairWords st).length = 2 * st.length := by
  induction st with
  | nil => rfl
  | cons _ _ ih => simp only [msPairWords, List.length_cons, ih]; omega

private theorem msPairWords_append (a b : MsPairWork) :
    msPairWords (a ++ b) = msPairWords a ++ msPairWords b := by
  induction a with | nil => rfl | cons _ _ ih => simp [msPairWords, ih]

private abbrev msPairBs (st : MsPairWork) (tl : List UInt8) : List UInt8 :=
  bytes64 (msPairWords st) ++ tl

private def msExprWorkSize : MsPairWork → Nat
  | [] => 0
  | (_, _, e) :: rest => lkExprSize e + msExprWorkSize rest

private theorem msExprWorkSize_append (a b : MsPairWork) :
    msExprWorkSize (a ++ b) = msExprWorkSize a + msExprWorkSize b := by
  induction a <;> simp [msExprWorkSize, *, Nat.add_assoc]

private structure MsPsetBuf (psRaw : BitVec 64) (psCap : Nat) where
  entries : BitVec 64
  cap : BitVec 64
  len : BitVec 64
  es : MsSlot24s
  allocCap : Nat

private def msPLive (live0 : AllocMap) (psRaw : BitVec 64) (psCap : Nat) (stk : BitVec 64)
    (stkCap : Nat) (pb : MsPsetBuf psRaw psCap) : AllocMap :=
  let base := (live0.insert psRaw psCap).insert stk stkCap
  if pb.entries = 0#64 then base else base.insert pb.entries pb.allocCap

private def MsPsetBuf.mem {psRaw : BitVec 64} {psCap : Nat} (pb : MsPsetBuf psRaw psCap) :
    Mem 64 → Prop :=
  lkPsetHdrMem psRaw pb.entries pb.cap pb.len ⋆
    lkSlot24BufFoot pb.entries pb.cap pb.es pb.allocCap ⋆ region (psRaw + 24#64) (psCap - 24)

private def MsPsetBuf.Wf {psRaw : BitVec 64} {psCap : Nat} (pb : MsPsetBuf psRaw psCap)
    (live0 : AllocMap) (stk : BitVec 64) : Prop :=
  24 ≤ psCap ∧ psCap ≤ 2 ^ 64 ∧ (pb.entries = 0#64 ↔ pb.cap = 0#64) ∧
  pb.len.toNat ≤ pb.cap.toNat ∧ pb.cap.toNat < 2 ^ 59 ∧
  (pb.entries ≠ 0#64 → pb.entries ≠ psRaw ∧ pb.entries ≠ stk ∧ live0 pb.entries = none ∧
    pb.es.length = pb.cap.toNat ∧ lkHmapCountUsed pb.es ≤ pb.len.toNat ∧
    pb.cap.toNat * 24 ≤ pb.allocCap ∧ pb.allocCap ≤ 2 ^ 64)

private structure MsPsetStkWf (regs0 regs : List RegionEntry) (live0 : AllocMap)
    (psRaw cap stk top : BitVec 64) (psCap stkCap : Nat) (pb : MsPsetBuf psRaw psCap)
    (st : MsPairWork) (tail : List UInt8) : Prop where
  geom : SameRegionsGeom regs0 regs
  stk0 : stk ≠ 0#64
  nePS : stk ≠ psRaw
  liveStk : live0 stk = none
  pbWf : pb.Wf live0 stk
  stLen : st.length = top.toNat
  topLe : top.toNat ≤ cap.toNat
  capPos : 0 < cap.toNat
  capLe : cap.toNat ≤ 0x01000000
  stkCapLe : 16 * cap.toNat ≤ stkCap
  totLen : 16 * st.length + tail.length = stkCap
  stkFit : stk.toNat + stkCap < 2 ^ 64

private theorem MsPsetStkWf.bsLen {regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail}
    (h : MsPsetStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail) :
    (msPairBs st tail).length = stkCap := by
  rw [List.length_append, bytes64_length, msPairWords_len]; have := h.totLen; omega

private theorem MsPsetStkWf.upd {regs0 regs regs' live0 psRaw cap stk top psCap stkCap pb pb' st
    tail} (h : MsPsetStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail)
    (hg : SameRegionsGeom regs0 regs') (hp : pb'.Wf live0 stk) :
    MsPsetStkWf regs0 regs' live0 psRaw cap stk top psCap stkCap pb' st tail :=
  ⟨hg, h.stk0, h.nePS, h.liveStk, hp, h.stLen, h.topLe, h.capPos, h.capLe, h.stkCapLe, h.totLen,
   h.stkFit⟩

private theorem ms_allocMap_er_ins (M : AllocMap) (p : BitVec 64) (c : Nat) (h : M p = none) :
    (M.insert p c).erase p = M := by
  funext q; unfold AllocMap.erase AllocMap.insert; by_cases hq : q = p <;> simp [hq, h]

private theorem msPLive_stk_some {live0 psRaw psCap stk stkCap} {pb : MsPsetBuf psRaw psCap}
    (hwf : pb.Wf live0 stk) : msPLive live0 psRaw psCap stk stkCap pb stk = some stkCap := by
  unfold msPLive; by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he]; simp [AllocMap.insert]
  · rw [ite_eq_right he]; have hne := (hwf.2.2.2.2.2 he).2.1
    simp [AllocMap.insert, Ne.symm hne]

private theorem msPLive_erase_stk {live0 psRaw psCap stk stkCap} {pb : MsPsetBuf psRaw psCap}
    (hnePS : stk ≠ psRaw) (hliveStk : live0 stk = none) (hwf : pb.Wf live0 stk) :
    (msPLive live0 psRaw psCap stk stkCap pb).erase stk =
      if pb.entries = 0#64 then live0.insert psRaw psCap
      else (live0.insert psRaw psCap).insert pb.entries pb.allocCap := by
  unfold msPLive; by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he, ite_eq_left he]
    exact ms_allocMap_er_ins _ _ _ (by simp [AllocMap.insert, hnePS, hliveStk])
  · rw [ite_eq_right he, ite_eq_right he]; have hne := (hwf.2.2.2.2.2 he).2.1
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases h1 : q = stk <;> by_cases h2 : q = pb.entries <;> by_cases h3 : q = psRaw <;>
      simp_all [Ne.symm hne]

private theorem msPLive_realloc {live0 psRaw psCap stk stkCap np newStkCap}
    {pb : MsPsetBuf psRaw psCap} (hnePS : stk ≠ psRaw) (hliveStk : live0 stk = none)
    (hwf : pb.Wf live0 stk)
    (hnone : ((msPLive live0 psRaw psCap stk stkCap pb).erase stk) np = none) :
    np ≠ psRaw ∧ live0 np = none ∧ pb.Wf live0 np ∧
    ((msPLive live0 psRaw psCap stk stkCap pb).erase stk).insert np newStkCap =
      msPLive live0 psRaw psCap np newStkCap pb := by
  rw [msPLive_erase_stk hnePS hliveStk hwf] at hnone ⊢
  by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he] at hnone ⊢
    have hnpPs : np ≠ psRaw := fun h => by subst h; simp [AllocMap.insert] at hnone
    have hnp0 : live0 np = none := by simpa [AllocMap.insert, hnpPs] using hnone
    refine ⟨hnpPs, hnp0, ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1,
      fun h => absurd he h⟩, ?_⟩
    unfold msPLive; rw [ite_eq_left he]
  · rw [ite_eq_right he] at hnone ⊢
    have hnpE : np ≠ pb.entries := fun h => by subst h; simp [AllocMap.insert] at hnone
    have hnpPs : np ≠ psRaw := fun h => by subst h; simp [AllocMap.insert, hnpE] at hnone
    have hnp0 : live0 np = none := by simpa [AllocMap.insert, hnpE, hnpPs] using hnone
    have hE := hwf.2.2.2.2.2 he
    refine ⟨hnpPs, hnp0, ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1,
      fun _ => ⟨hE.1, Ne.symm hnpE, hE.2.2⟩⟩, ?_⟩
    unfold msPLive; rw [ite_eq_right he]; funext q; unfold AllocMap.insert
    by_cases h1 : q = np <;> by_cases h2 : q = pb.entries <;> simp_all

private theorem msRegion_to_psetHdr {p : BitVec 64} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hle : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ F) m) :
    ∃ e0 c0 l0, (lkPsetHdrMem p e0 c0 l0 ⋆ region (p + 24#64) (cap - 24) ⋆ F) m := by
  have hsp : region p cap = (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) (cap - 24)) := by
    rw [region_split_at (a := 8) (by omega) hfit,
      region_split_at (p := p + 8#64) (a := 8) (by omega) (by omega),
      region_split_at (p := p + 8#64 + 8#64) (a := 8) (by omega) (by omega),
      show p + 8#64 + 8#64 = p + 16#64 by bv_omega,
      show p + 16#64 + 8#64 = p + 24#64 by bv_omega, show cap - 8 - 8 - 8 = cap - 24 by omega]
    ac_rfl
  rw [hsp] at hm
  have st : ∀ {q : BitVec 64} {R : Mem 64 → Prop}, (region q 8 ⋆ R) m → ∃ v, (cell64 q v ⋆ R) m :=
    fun h => sep_ex_l.mp (sep_mono (P' := fun m' => ∃ v : BitVec 64, cell64 _ v m')
      (fun _ => region_to_cell_bits (b := 8)) h)
  obtain ⟨e0, hm1⟩ := st (by fperm hm : (region p 8 ⋆ _) m)
  obtain ⟨c0, hm2⟩ := st (by fperm hm1 : (region (p + 8#64) 8 ⋆ _) m)
  obtain ⟨l0, hm3⟩ := st (by fperm hm2 : (region (p + 16#64) 8 ⋆ _) m)
  exact ⟨e0, c0, l0, by unfold lkPsetHdrMem; fperm hm3⟩

private theorem msPsetHdr_to_region {p e0 c0 l0 : BitVec 64} {cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hle : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (lkPsetHdrMem p e0 c0 l0 ⋆ region (p + 24#64) (cap - 24) ⋆ F) m) :
    (region p cap ⋆ F) m := by
  have h1 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) (cap - 24) ⋆ F) m := by
    unfold lkPsetHdrMem at hm
    have ha := sep_mono (fun _ => cell64_to_region8) (by fperm hm : (cell64 p e0 ⋆ _) m)
    have hb := sep_mono (fun _ => cell64_to_region8) (by fperm ha : (cell64 (p + 8#64) c0 ⋆ _) m)
    have hc := sep_mono (fun _ => cell64_to_region8) (by fperm hb : (cell64 (p + 16#64) l0 ⋆ _) m)
    fperm hc
  have hsp : region p cap = (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) (cap - 24)) := by
    rw [region_split_at (a := 8) (by omega) hfit,
      region_split_at (p := p + 8#64) (a := 8) (by omega) (by omega),
      region_split_at (p := p + 8#64 + 8#64) (a := 8) (by omega) (by omega),
      show p + 8#64 + 8#64 = p + 16#64 by bv_omega,
      show p + 16#64 + 8#64 = p + 24#64 by bv_omega, show cap - 8 - 8 - 8 = cap - 24 by omega]
    ac_rfl
  rw [hsp]; fperm h1

private theorem msSlot24Array_to_region :
    ∀ (p : BitVec 64) (es : MsSlot24s) (F : Mem 64 → Prop) (m : Mem 64),
      es.length * 24 ≤ 2 ^ 64 → (lkSlot24Array p es ⋆ F) m → (region p (es.length * 24) ⋆ F) m
  | _, [], _, _, _, hm => by
    unfold lkSlot24Array at hm; rw [emp_sep] at hm; simp [region_zero, emp_sep, hm]
  | p, (a, b, c) :: rest, F, m, hfit, hm => by
    unfold lkSlot24Array lkSlot24Cell at hm
    have h1 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
        lkSlot24Array (p + 24#64) rest ⋆ F) m := by
      have ha := sep_mono (fun _ => cell64_to_region8) (by fperm hm : (cell64 p a ⋆ _) m)
      have hb := sep_mono (fun _ => cell64_to_region8) (by fperm ha : (cell64 (p + 8#64) b ⋆ _) m)
      have hc := sep_mono (fun _ => cell64_to_region8) (by fperm hb : (cell64 (p + 16#64) c ⋆ _) m)
      fperm hc
    have h2 := msSlot24Array_to_region (p + 24#64) rest
      (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆ F) m
      (by simp only [List.length_cons] at hfit; omega) (by fperm h1)
    have hsp : region p (((a, b, c) :: rest).length * 24) = (region p 8 ⋆ region (p + 8#64) 8 ⋆
        region (p + 16#64) 8 ⋆ region (p + 24#64) (rest.length * 24)) := by
      simp only [List.length_cons] at hfit ⊢
      rw [region_split_at (a := 8) (by omega) (by omega),
        region_split_at (p := p + 8#64) (a := 8) (by omega) (by omega),
        region_split_at (p := p + 8#64 + 8#64) (a := 8) (by omega) (by omega),
        show p + 8#64 + 8#64 = p + 16#64 by bv_omega,
        show p + 16#64 + 8#64 = p + 24#64 by bv_omega,
        show (rest.length + 1) * 24 - 8 - 8 - 8 = rest.length * 24 by omega]
      ac_rfl
    rw [hsp]; fperm h2

private theorem msSlot24Buf_to_region {p cap : BitVec 64} {es : MsSlot24s} {allocCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hlen : es.length = cap.toNat)
    (hle : cap.toNat * 24 ≤ allocCap) (hfit : allocCap ≤ 2 ^ 64)
    (hm : ((lkSlot24Array p es ⋆ region (p + BitVec.ofNat 64 (cap.toNat * 24))
      (allocCap - cap.toNat * 24)) ⋆ F) m) : (region p allocCap ⋆ F) m := by
  have h1 := msSlot24Array_to_region p es
    (region (p + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24) ⋆ F) m
    (by omega) (by fperm hm)
  rw [hlen] at h1
  rw [region_split_at (p := p) (a := cap.toNat * 24) (b := allocCap) hle hfit]; fperm h1

private theorem objs_ctor_sep {H : LkHeapMap} {addrs : List (BitVec 64)} {F G : Mem 64 → Prop}
    {mR m : Mem 64} {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hpayWf : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hmR : (lkHeapObjsMem H addrs ⋆ F) mR) (hm : (G ⋆ Eq mR) m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ (o : LkHeapObj) (R : Mem 64 → Prop),
      H p = some o ∧ o.hdr.tag.toNat = tag ∧ o.hdr.other.toNat = objs.length ∧
      o.pay = .ctor objs sc ∧ o.pay.Wf o.hdr o.cap ∧
      (o.atPtr p ⋆ R) m := by
  rcases hc with ⟨_, _, ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · have hmem := (hdom p).mp ⟨o, ho⟩
    rw [lkHeapObjsMem_split_mem H hnd hmem ho] at hmR
    have h1 : (o.atPtr p ⋆ (lkHeapObjsMem H (addrs.erase p) ⋆ F ⋆ G)) m := by
      rcases sep_iff.mp hm with ⟨mG, mR', rfl, hd, hG, rfl⟩
      rcases sep_iff.mp hmR with ⟨mO, mRest, rfl, hd2, hO, hRest⟩
      have h1 := sep_iff.mpr ⟨mO, mRest, rfl, hd2, hO, hRest⟩
      have h2 := sep_iff.mpr ⟨mG, mO ∪ mRest, rfl, hd, hG, h1⟩
      fperm h2
    exact ⟨o, _, ho, ht, hoth, hpay, hpayWf p o ho, h1⟩
  · cases hp

private theorem objs_expr_ctor {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) :
    ∃ objs sc, LkTwoZoneCtor H LkPersistMap.empty p (lkExprTag e).toNat objs sc ∧
      ∃ tail, sc = scalarToBytes i64 e.data ++ tail := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact ⟨_, _, hc, [], by simp⟩
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, hc, [], by simp⟩
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, hc, [], by simp⟩
  | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, hc, _, rfl⟩
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, hc, _, rfl⟩

private theorem objs_expr_bvr {H : LkHeapMap} {addrs : List (BitVec 64)} {F G : Mem 64 → Prop}
    {mR m : Mem 64} {p : BitVec 64} {e : LkExpr} {Q : Post [i64]} {X : XPost}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hpayWf : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hmR : (lkHeapObjsMem H addrs ⋆ F) mR) (hm : (G ⋆ Eq mR) m) (he : LiveExprIn H p e)
    (hQ : Q (BitVec.ofNat 64 (lkDataLooseBVarRange e.data), ()) m) :
    lkExprLooseBVarRangeSpec (p, ()) m Q X := by
  obtain ⟨objs, sc, hc, tail, rfl⟩ := objs_expr_ctor he
  obtain ⟨o, R, _, _, hoth, hpay, hwfO, hmO⟩ := objs_ctor_sep hnd hdom hpayWf hmR hm hc
  unfold LkHeapObj.atPtr at hmO; rw [hpay] at hmO; unfold LkObjPayload.atPtr at hmO
  dsimp only at hmO
  unfold LkObjPayload.Wf at hwfO; rw [hpay] at hwfO
  rcases hwfO with ⟨_, _, _, hlenCap, hcapFit⟩
  have hlen8 : (scalarToBytes i64 e.data).length = 8 := scalarToBytes_length i64 e.data
  rw [bytes_append_split _ _ _ 8 hlen8 (by omega)] at hmO
  have hlen : objs.length < 256 := by rw [← hoth]; exact o.hdr.other.isLt
  have h1 : (BitVec.ofNat 8 objs.length).setWidth 64 <<< 3 = BitVec.ofNat 64 (objs.length * 8) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hlen, Nat.mul_comm]
  have h2 : BitVec.ofNat 64 (8 + objs.length * 8) = 8#64 + BitVec.ofNat 64 (objs.length * 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : 8 + objs.length * 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : objs.length * 8 < 2 ^ 64)]
  have hbytes : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (scalarToBytes i64 e.data) =
      cell64 (p + 8#64 + (BitVec.ofNat 8 objs.length).setWidth 64 <<< 3) e.data := by
    rw [h1, BitVec.add_assoc, ← h2]; rfl
  rw [hbytes] at hmO
  have hothEq : o.hdr.other = BitVec.ofNat 8 objs.length := by
    apply BitVec.eq_of_toNat_eq; rw [hoth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  exact ⟨o.hdr, e.data, _, by rw [hothEq]; fperm hmO, hQ⟩

private theorem objs_expr_tag {H : LkHeapMap} {addrs : List (BitVec 64)} {F G : Mem 64 → Prop}
    {mR m : Mem 64} {p : BitVec 64} {e : LkExpr} {Q : Post [i32]} {X : XPost}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hpayWf : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hmR : (lkHeapObjsMem H addrs ⋆ F) mR) (hm : (G ⋆ Eq mR) m) (he : LiveExprIn H p e)
    (hQ : Q (lkExprTag e, ()) m) : lkObjTagSpec (p, ()) m Q X := by
  obtain ⟨objs, sc, hc, _⟩ := objs_expr_ctor he
  have hns : isTaggedScalar p = false := hc.2.1
  obtain ⟨o, R, _, htag, _, hpay, _, hmO⟩ := objs_ctor_sep hnd hdom hpayWf hmR hm hc
  unfold LkHeapObj.atPtr at hmO; rw [hpay] at hmO; unfold LkObjPayload.atPtr at hmO
  dsimp only at hmO
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
  refine ⟨o.hdr, _, by fperm hmO, ?_⟩
  rw [show o.hdr.tag.setWidth 32 = lkExprTag e by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans o.hdr.tag.isLt (by decide)), htag]]
  exact hQ

private theorem objs_expr_unsh {H : LkHeapMap} {addrs : List (BitVec 64)} {F G : Mem 64 → Prop}
    {mR m : Mem 64} {p : BitVec 64} {e : LkExpr} {Q : Post [i32]} {X : XPost}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hpayWf : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hmR : (lkHeapObjsMem H addrs ⋆ F) mR) (hm : (G ⋆ Eq mR) m) (he : LiveExprIn H p e)
    (hQ : ∀ b : BitVec 32, (b = 0#32 ∨ b = 1#32) → Q (b, ()) m) :
    lkIsLikelyUnsharedSpec (p, ()) m Q X := by
  obtain ⟨objs, sc, hc, _⟩ := objs_expr_ctor he
  have hns : isTaggedScalar p = false := hc.2.1
  obtain ⟨o, R, _, _, _, hpay, _, hmO⟩ := objs_ctor_sep hnd hdom hpayWf hmR hm hc
  unfold LkHeapObj.atPtr at hmO; rw [hpay] at hmO; unfold LkObjPayload.atPtr at hmO
  dsimp only at hmO
  dsimp only [lkIsLikelyUnsharedSpec]; rw [ite_eq_right (by simp [hns])]
  refine ⟨o.hdr, _, by fperm hmO, hQ _ ?_⟩
  by_cases h1 : o.hdr.rc = 1#32 ∨ o.hdr.rc = 0xFFFFFFFF#32
  · rw [ite_eq_left h1]; exact Or.inr rfl
  · rw [ite_eq_right h1]; exact Or.inl rfl

private theorem objs_ctor_get {H : LkHeapMap} {addrs : List (BitVec 64)} {F G : Mem 64 → Prop}
    {mR m : Mem 64} {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    {idx : BitVec 32} {Q : Post [i64]} {X : XPost}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hpayWf : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hmR : (lkHeapObjsMem H addrs ⋆ F) mR) (hm : (G ⋆ Eq mR) m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (hi : idx.toNat < objs.length)
    (hQ : Q (objs[idx.toNat]'hi, ()) m) : lkCtorGetSpec (p, idx, ()) m Q X := by
  obtain ⟨o, R, _, _, hoth, hpay, _, hmO⟩ := objs_ctor_sep hnd hdom hpayWf hmR hm hc
  unfold LkHeapObj.atPtr at hmO; rw [hpay] at hmO; unfold LkObjPayload.atPtr at hmO
  dsimp only at hmO
  have hfoc := array64_focus (p + 8#64) objs hi
  rw [hfoc] at hmO
  have hoff : p + 8#64 + BitVec.ofNat 64 (8 * idx.toNat) = p + 8#64 + (idx.setWidth 64 <<< 3) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have hlt256 : idx.toNat < 256 := by have := o.hdr.other.isLt; omega
    rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : idx.toNat < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : 8 * idx.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx.toNat * 2 ^ 3 < 2 ^ 64), Nat.mul_comm]
  rw [hoff] at hmO
  exact ⟨objs[idx.toNat]'hi, _, by fperm hmO, hQ⟩

private theorem msPairBuf_eq (stk pa pb : BitVec 64) (x : LkExpr) (st : MsPairWork)
    (tl : List UInt8) (hfit : 16 * (st.length + 1) + tl.length < 2 ^ 64) :
    bytes stk (msPairBs (st ++ [(pa, pb, x)]) tl) =
      (bytes stk (bytes64 (msPairWords st)) ⋆ cell64 (stk + BitVec.ofNat 64 (16 * st.length)) pa ⋆
       cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) pb ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) tl) := by
  have h1 : (bytes64 (msPairWords st)).length = 16 * st.length := by
    rw [bytes64_length, msPairWords_len]; omega
  rw [show msPairBs (st ++ [(pa, pb, x)]) tl = bytes64 (msPairWords st) ++
      (Int.toBytes 8 pa.toInt ++ (Int.toBytes 8 pb.toInt ++ tl)) by
    unfold msPairBs; rw [msPairWords_append, bytes64_append]
    simp [msPairWords, bytes64, List.append_assoc]]
  rw [bytes_append_split stk _ _ (16 * st.length) h1 (by simp [Int.toBytes_length, h1]; omega),
    bytes_append_split _ _ _ 8 (Int.toBytes_length 8 _) (by simp [Int.toBytes_length]; omega),
    bytes_append_split _ _ _ 8 (Int.toBytes_length 8 _) (by simp [Int.toBytes_length]; omega)]
  simp only [FC.cell64_eq_bytes, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16 * st.length + 8 + 8 = 16 * (st.length + 1) by omega]; ac_rfl

private theorem msPairBuf_push_prep {stk top : BitVec 64} {st : MsPairWork} {tl : List UInt8}
    {G : Mem 64 → Prop} {m : Mem 64} (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 60)
    (htl16 : 16 ≤ tl.length) (hfit : 16 * st.length + tl.length < 2 ^ 64)
    (hm : (bytes stk (msPairBs st tl) ⋆ G) m) :
    ∃ v0 v1 : BitVec 64,
      stk + ((top <<< (1 : BitVec 64)) * 8#64) = stk + BitVec.ofNat 64 (16 * st.length) ∧
      stk + (((top <<< (1 : BitVec 64)) + 1#64) * 8#64) =
        stk + BitVec.ofNat 64 (16 * st.length + 8) ∧
      (cell64 (stk + BitVec.ofNat 64 (16 * st.length)) v0 ⋆
       cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) v1 ⋆
       bytes stk (bytes64 (msPairWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) (tl.drop 16) ⋆ G) m := by
  have hl0 : (bytes64 (msPairWords st)).length = 16 * st.length := by
    rw [bytes64_length, msPairWords_len]; omega
  unfold msPairBs at hm
  rw [bytes_append_split stk _ _ (16 * st.length) hl0
    (by rw [List.length_append, hl0]; omega)] at hm
  have htlEq : tl = tl.take 8 ++ ((tl.drop 8).take 8 ++ tl.drop 16) := by
    have h1 := (List.take_append_drop 8 tl).symm
    have h2 := (List.take_append_drop 8 (tl.drop 8)).symm
    rw [List.drop_drop] at h2; rw [h2] at h1; exact h1
  rw [htlEq] at hm
  rw [bytes_append_split (stk + BitVec.ofNat 64 (16 * st.length)) _ _ 8
    (by simp [List.length_take]; omega)
    (by simp [List.length_append, List.length_take, List.length_drop]; omega)] at hm
  rw [bytes_append_split (stk + BitVec.ofNat 64 (16 * st.length) + BitVec.ofNat 64 8) _ _ 8
    (by simp [List.length_take, List.length_drop]; omega)
    (by simp [List.length_append, List.length_take, List.length_drop]; omega)] at hm
  have ha1 : stk + BitVec.ofNat 64 (16 * st.length) + BitVec.ofNat 64 8 =
      stk + BitVec.ofNat 64 (16 * st.length + 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : 16 * st.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * st.length + 8 < 2 ^ 64)]
  have ha2 : stk + BitVec.ofNat 64 (16 * st.length + 8) + BitVec.ofNat 64 8 =
      stk + BitVec.ofNat 64 (16 * (st.length + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : 16 * st.length + 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * (st.length + 1) < 2 ^ 64)]; omega
  rw [ha1, ha2] at hm
  have hsh : (top <<< (1 : BitVec 64)).toNat = 2 * top.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have haddr0 : stk + ((top <<< (1 : BitVec 64)) * 8#64) =
      stk + BitVec.ofNat 64 (16 * st.length) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hsh, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
      hstlen, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have haddr1 : stk + (((top <<< (1 : BitVec 64)) + 1#64) * 8#64) =
      stk + BitVec.ofNat 64 (16 * st.length + 8) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_add, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat, hstlen,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have b2c : ∀ {q : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}, bs.length = 8 →
      (bytes q bs ⋆ R) m → ∃ v : BitVec 64, (cell64 q v ⋆ R) m := fun hlen h =>
    sep_ex_l.mp (sep_mono (P' := fun m' => ∃ v : BitVec 64, cell64 _ v m')
      (fun _ hb => bytes8_to_cell64 hlen hb) h)
  obtain ⟨v0, hm1⟩ := b2c (q := stk + BitVec.ofNat 64 (16 * st.length)) (bs := tl.take 8)
    (by simp [List.length_take]; omega)
    (by fperm hm : (bytes (stk + BitVec.ofNat 64 (16 * st.length)) (tl.take 8) ⋆ _) m)
  obtain ⟨v1, hm2⟩ := b2c (q := stk + BitVec.ofNat 64 (16 * st.length + 8))
    (bs := (tl.drop 8).take 8) (by simp [List.length_take, List.length_drop]; omega)
    (by fperm hm1 : (bytes (stk + BitVec.ofNat 64 (16 * st.length + 8)) ((tl.drop 8).take 8) ⋆ _) m)
  exact ⟨v0, v1, haddr0, haddr1, by fperm hm2⟩

private theorem msPsetBuf_insert_step {rt psRaw stk a b : BitVec 64} {regs : List RegionEntry}
    {live0 : AllocMap} {psCap stkCap : Nat} {pb : MsPsetBuf psRaw psCap} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost} (hwf : pb.Wf live0 stk)
    (hm : (MultiHeapInv rt regs (msPLive live0 psRaw psCap stk stkCap pb) ⋆ pb.mem ⋆ R) m)
    (hQ : ∀ (r : BitVec 32) (regs' : List RegionEntry) (pb' : MsPsetBuf psRaw psCap) (m' : Mem 64),
      SameRegionsGeom regs regs' → pb'.Wf live0 stk →
      (MultiHeapInv rt regs' (msPLive live0 psRaw psCap stk stkCap pb') ⋆ pb'.mem ⋆ R) m' →
      (r = 2#32 ∨ r = 0#32 ∨ r = 1#32) → Q (r, ()) m') :
    lkPsetInsertStrongSpec (rt, psRaw, a, b, ()) m Q X := by
  dsimp only [lkPsetInsertStrongSpec]
  have hliveE : pb.entries ≠ 0#64 →
      msPLive live0 psRaw psCap stk stkCap pb pb.entries = some pb.allocCap := fun he => by
    unfold msPLive; rw [ite_eq_right he]; simp [AllocMap.insert]
  refine ⟨regs, msPLive live0 psRaw psCap stk stkCap pb, pb.entries, pb.cap, pb.len, pb.es,
    pb.allocCap, region (psRaw + 24#64) (psCap - 24) ⋆ R, hwf.2.2.1, fun he =>
      let hE := hwf.2.2.2.2.2 he
      ⟨hE.2.2.2.1, hwf.2.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2, hliveE he⟩,
    by unfold MsPsetBuf.mem at hm; fperm hm, ?_⟩
  by_cases hhit : pb.entries ≠ 0#64 ∧ lkPsetProbeAux pb.es (pb.cap - 1#64) a b (lkHashPair a b &&&
    (pb.cap - 1#64)) pb.cap.toNat = true
  · rw [ite_eq_left hhit]
    exact hQ 0#32 regs pb m (SameRegionsGeom.refl regs) hwf hm (Or.inr (Or.inl rfl))
  rw [ite_eq_right hhit]
  rintro r m' (⟨rfl, _, hm'⟩ | ⟨regs1, live1, entries1, cap1, es1, allocCap1, hgeom1, he1, hc1,
    hes1, hcapLt1, hle1, hfit1, _, hcnt1, _, hnoReh, hReh, hmatch⟩)
  · exact hQ 2#32 regs pb m' (SameRegionsGeom.refl regs) hwf (by unfold MsPsetBuf.mem; fperm hm')
      (Or.inl rfl)
  have hBase : entries1 ≠ psRaw ∧ entries1 ≠ stk ∧ live0 entries1 = none ∧
      live1 = msPLive live0 psRaw psCap stk stkCap ⟨entries1, cap1, pb.len, es1, allocCap1⟩ ∧
      pb.len.toNat < cap1.toNat := by
    by_cases hre : pb.cap = 0#64 ∨ pb.cap.ult ((pb.len + 1#64) * 2#64) = true
    · obtain ⟨hnone1, hlenLt1, _, hlive1Eq⟩ := hReh hre
      have hbaseNone : ((live0.insert psRaw psCap).insert stk stkCap) entries1 = none ∧
          live1 = msPLive live0 psRaw psCap stk stkCap
            ⟨entries1, cap1, pb.len, es1, allocCap1⟩ := by
        rw [hlive1Eq]; unfold msPLive at hnone1 ⊢; by_cases he : pb.entries = 0#64
        · rw [ite_eq_left he] at hnone1; rw [ite_eq_left he, ite_eq_left he, ite_eq_right he1]
          exact ⟨hnone1, rfl⟩
        · rw [ite_eq_right he] at hnone1; rw [ite_eq_right he, ite_eq_right he, ite_eq_right he1]
          have hneE : entries1 ≠ pb.entries := fun h => by subst h; simp [AllocMap.insert] at hnone1
          have hE := hwf.2.2.2.2.2 he; refine ⟨by simpa [AllocMap.insert, hneE] using hnone1, ?_⟩
          funext q; unfold AllocMap.erase AllocMap.insert
          by_cases hq : q = pb.entries <;> by_cases hq1 : q = entries1 <;>
            simp [hq, hq1, hneE, hneE.symm, hE.1, hE.2.1, hE.2.2.1]
      have hneStk : entries1 ≠ stk := fun h => by subst h; simp [AllocMap.insert] at hbaseNone
      have hnePS : entries1 ≠ psRaw := fun h => by
        subst h; simp [AllocMap.insert, hneStk] at hbaseNone
      exact ⟨hnePS, hneStk, by simpa [AllocMap.insert, hneStk, hnePS] using hbaseNone.1,
        hbaseNone.2, hlenLt1⟩
    · have hc0 : pb.cap ≠ 0#64 := fun h => hre (Or.inl h)
      have hgf : pb.cap.ult ((pb.len + 1#64) * 2#64) = false :=
        Bool.eq_false_iff.mpr fun h => hre (Or.inr h)
      obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := hnoReh hc0 hgf
      have hE := hwf.2.2.2.2.2 (fun h => hc0 (hwf.2.2.1.mp h))
      have hlen1 : pb.len.toNat < pb.cap.toNat := by
        have := hwf.2.2.2.2.1; have := hwf.2.2.2.1
        have hadd : (pb.len + 1#64).toNat = pb.len.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hmul : ((pb.len + 1#64) * 2#64).toNat = (pb.len.toNat + 1) * 2 := by
          rw [BitVec.toNat_mul, hadd, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        unfold BitVec.ult at hgf; rw [hmul] at hgf; simp only [decide_eq_false_iff_not] at hgf
        omega
      exact ⟨hE.1, hE.2.1, hE.2.2.1, rfl, hlen1⟩
  obtain ⟨hnePS, hneStk, h0, hlive1Eq, hlenLt1⟩ := hBase
  have hcntLe : lkHmapCountUsed es1 ≤ pb.len.toNat := by
    rw [hcnt1]; split
    · exact Nat.zero_le _
    · rename_i he0; exact (hwf.2.2.2.2.2 he0).2.2.2.2.1
  let pbN : MsPsetBuf psRaw psCap := ⟨entries1, cap1, pb.len, es1, allocCap1⟩
  have hwfN : pbN.Wf live0 stk := ⟨hwf.1, hwf.2.1, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩,
    by dsimp [pbN]; omega, hcapLt1, fun _ => ⟨hnePS, hneStk, h0, hes1, hcntLe, hle1, hfit1⟩⟩
  cases hpr : lkPsetInsProbe es1 cap1 a b with
  | none =>
    rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hm'⟩
    exact hQ 2#32 regs1 pbN m' hgeom1 hwfN
      (by rw [hlive1Eq] at hm'; unfold MsPsetBuf.mem; dsimp only [pbN]; fperm hm') (Or.inl rfl)
  | some opt =>
    cases opt with
    | none =>
      rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hm'⟩
      exact hQ 0#32 regs1 pbN m' hgeom1 hwfN
        (by rw [hlive1Eq] at hm'; unfold MsPsetBuf.mem; dsimp only [pbN]; fperm hm')
        (Or.inr (Or.inl rfl))
    | some dst =>
      rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hdst, _, hm'⟩
      have hlen1 : (pb.len + 1#64).toNat = pb.len.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := hwf.2.2.2.2.1; omega)]
      have hcntSet : lkHmapCountUsed (es1.set dst.toNat (a, b, 1#64)) ≤ pb.len.toNat + 1 := by
        have hleS : ∀ (xs : MsSlot24s) (k : Nat) (v : BitVec 64 × BitVec 64 × BitVec 64),
            lkHmapCountUsed (xs.set k v) ≤ lkHmapCountUsed xs + 1 := by
          intro xs; induction xs with
          | nil => intro _ _; simp [lkHmapCountUsed]
          | cons hd tl ih =>
            intro k v; cases k with
            | zero => simp only [List.set_cons_zero, lkHmapCountUsed]; split <;> split <;> omega
            | succ k' =>
              simp only [List.set_cons_succ, lkHmapCountUsed]; have := ih k' v
              split <;> omega
        exact Nat.le_trans (hleS es1 dst.toNat (a, b, 1#64)) (by omega)
      let pb1 : MsPsetBuf psRaw psCap :=
        ⟨entries1, cap1, pb.len + 1#64, es1.set dst.toNat (a, b, 1#64), allocCap1⟩
      have hwf1 : pb1.Wf live0 stk :=
        ⟨hwf.1, hwf.2.1, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩,
         by dsimp [pb1]; change (pb.len + 1#64).toNat ≤ cap1.toNat; rw [hlen1]; omega, hcapLt1,
         fun _ => ⟨hnePS, hneStk, h0, by simp [pb1, hes1],
           by dsimp [pb1]; change lkHmapCountUsed _ ≤ (pb.len + 1#64).toNat
              rw [hlen1]; exact hcntSet,
           hle1, hfit1⟩⟩
      exact hQ 1#32 regs1 pb1 m' hgeom1 hwf1
        (by rw [hlive1Eq] at hm'; unfold MsPsetBuf.mem; dsimp only [pb1]; fperm hm')
        (Or.inr (Or.inr rfl))

private theorem msPset_brk_wp {Γ : Env} {rt psRaw : BitVec 64}
    {regs0 : List RegionEntry} {live0 : AllocMap} {psCap : Nat}
    {mR : Mem 64} {Q : Post [i32]} {X : XPost}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDestroy : Γ.Has "lk_pset_destroy" lkPsetDestroySpec)
    (hps0 : psRaw ≠ 0#64) (hlivePS : live0 psRaw = none) (hps24 : 24 ≤ psCap)
    (hpsFit : psCap < 2 ^ 64)
    {stk : BitVec 64} {found oom : BitVec 32}
    {regs : List RegionEntry} {stkCap : Nat} {pb : MsPsetBuf psRaw psCap} {bs : List UInt8}
    {mB : Mem 64}
    (hgeom : SameRegionsGeom regs0 regs) (hstk0 : stk ≠ 0#64) (hnePS : stk ≠ psRaw)
    (hliveStk : live0 stk = none) (hbsLen : bs.length = stkCap) (hpbWf : pb.Wf live0 stk)
    (hres : oom ≠ 0#32 ∨ found = 0#32 ∨ found = 1#32)
    (hmB : (MultiHeapInv rt regs (msPLive live0 psRaw psCap stk stkCap pb) ⋆
      bytes stk bs ⋆ pb.mem ⋆ Eq mR) mB)
    (hQ : ∀ res regs' m', SameRegionsGeom regs0 regs' →
      (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' →
      (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) → Q (res, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (.var rt, .var stk, ()) fun _ =>
       .call (as := [i64, i64]) (bs := []) "lk_pset_destroy" (.var rt, .var psRaw, ()) fun _ =>
       .call (as := [i64, i64]) (bs := []) "c0_mheap_free" (.var rt, .var psRaw, ()) fun _ =>
       .group (sig := [[i32]]) (fun _ => .cons (fun p => .ret (.var p.1, ())) .nil) fun Js =>
       .let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (.var oom, .imm 0, ())) fun p =>
       .jnz (.var p.1) (.jump Js.1 (.imm 2, ())) (.jump Js.1 (.var found, ()))) mB := by
  have hmReg : (MultiHeapInv rt regs (msPLive live0 psRaw psCap stk stkCap pb) ⋆
      region stk stkCap ⋆ pb.mem ⋆ Eq mR) mB := by
    have h1 := bytes_to_region_a hbsLen (by fperm hmB : (bytes stk bs ⋆ _) mB)
    fperm h1
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs, msPLive live0 psRaw psCap stk stkCap pb, pb.mem ⋆ Eq mR, ?_⟩
  rw [ite_eq_right hstk0]
  refine ⟨stkCap, msPLive_stk_some hpbWf, by fperm hmReg, fun regs1 m1 hgeom1 hm1 => ?_⟩
  rw [msPLive_erase_stk hnePS hliveStk hpbWf] at hm1
  have hge01 := SameRegionsGeom.trans hgeom hgeom1
  unfold MsPsetBuf.mem at hm1
  have hFreePs : ∀ (regsX : List RegionEntry) (mX : Mem 64), SameRegionsGeom regs0 regsX →
      (MultiHeapInv rt regsX (live0.insert psRaw psCap) ⋆
        lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR) mX →
      wp Γ Q X (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (.var rt, .var psRaw, ())
        fun _ =>
        .group (sig := [[i32]]) (fun _ => .cons (fun p => .ret (.var p.1, ())) .nil) fun Js =>
        .let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (.var oom, .imm 0, ())) fun p =>
          .jnz (.var p.1) (.jump Js.1 (.imm 2, ())) (.jump Js.1 (.var found, ()))) mX := by
    intro regsX mX hgeX hmX
    have hregPs := msPsetHdr_to_region (p := psRaw) (cap := psCap) hps24 (by omega)
      (by fperm hmX :
        (lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ _) mX)
    apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
    refine ⟨regsX, live0.insert psRaw psCap, Eq mR, ?_⟩
    rw [ite_eq_right hps0]
    refine ⟨psCap, AllocMap.insert_self _ _ _, by fperm hregPs, fun regsF mF hgeomF hmF => ?_⟩
    rw [ms_allocMap_er_ins live0 psRaw psCap hlivePS] at hmF
    have hgeF := SameRegionsGeom.trans hgeX hgeomF
    refine wp_fwd_join_a fun J hJ => ?_; fsimp [wpU]
    by_cases hoom0 : oom = 0#32
    · rcases hres with hbad | hf0 | hf1
      · exact absurd hoom0 hbad
      · exact ⟨fun h => absurd hoom0 h, fun _ =>
          hJ (found, ()) mF (by fsimp [wpU]; exact hQ found regsF mF hgeF hmF (Or.inl hf0))⟩
      · exact ⟨fun h => absurd hoom0 h, fun _ =>
          hJ (found, ()) mF (by
            fsimp [wpU]; exact hQ found regsF mF hgeF hmF (Or.inr (Or.inl hf1)))⟩
    · exact ⟨fun _ => hJ (2#32, ()) mF (by
          fsimp [wpU]; exact hQ 2#32 regsF mF hgeF hmF (Or.inr (Or.inr rfl))),
        fun h => absurd h hoom0⟩
  apply wp_call_of_spec; apply hDestroy; dsimp only [vals, Arg.val, lkPsetDestroySpec]
  by_cases hes0 : pb.entries = 0#64
  · rw [ite_eq_left hes0] at hm1; unfold lkSlot24BufFoot at hm1
    rw [ite_eq_left hes0, sep_emp] at hm1
    refine ⟨regs1, live0.insert psRaw psCap, pb.entries, pb.cap, pb.len,
      region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR, ?_⟩
    rw [ite_eq_left hes0]
    exact ⟨by rw [hes0] at hm1; fperm hm1, fun m2 hm2 => hFreePs regs1 m2 hge01 (by fperm hm2)⟩
  · rw [ite_eq_right hes0] at hm1; unfold lkSlot24BufFoot at hm1; rw [ite_eq_right hes0] at hm1
    obtain ⟨hnePs, _, hliveEs, hlen, _, hcapLe, hcapFit⟩ := hpbWf.2.2.2.2.2 hes0
    have hregEs := msSlot24Buf_to_region (p := pb.entries) (cap := pb.cap) (es := pb.es)
      (allocCap := pb.allocCap) hlen hcapLe hcapFit (by fperm hm1)
    refine ⟨regs1, (live0.insert psRaw psCap).insert pb.entries pb.allocCap, pb.entries, pb.cap,
      pb.len, region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR, ?_⟩
    rw [ite_eq_right hes0]
    refine ⟨pb.allocCap, AllocMap.insert_self _ _ _, by fperm hregEs, fun regs2 m2 hgeom2 hm2 => ?_⟩
    have herEs : ((live0.insert psRaw psCap).insert pb.entries pb.allocCap).erase pb.entries =
        live0.insert psRaw psCap :=
      ms_allocMap_er_ins _ _ _ (by simp [AllocMap.insert, hnePs, hliveEs])
    rw [herEs] at hm2
    exact hFreePs regs2 m2 (SameRegionsGeom.trans hge01 hgeom2) (by fperm hm2)

private theorem msPair_push1_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {stk top pa : BitVec 64} {pbArg : Arg Val i64} {x : LkExpr} {st : MsPairWork}
    {tl : List UInt8} {G : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 60)
    (htl16 : 16 ≤ tl.length) (hfit : 16 * st.length + tl.length < 2 ^ 64)
    (hm : (bytes stk (msPairBs st tl) ⋆ G) m)
    (hk : ∀ m', (bytes stk (msPairBs (st ++ [(pa, pbArg.val, x)]) (tl.drop 16)) ⋆ G) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (Op.mk (.shl i64) (.var top, .imm 1, ())) fun p1 =>
       .let_ (Op.mk (.mul i64) (.var p1.1, .imm 8, ())) fun p2 =>
       .let_ (Op.mk (.add i64) (.var stk, .var p2.1, ())) fun p3 =>
       .store (t := i64) (.var pa) (.var p3.1)
      (.let_ (Op.mk (.shl i64) (.var top, .imm 1, ())) fun p4 =>
       .let_ (Op.mk (.add i64) (.var p4.1, .imm 1, ())) fun p5 =>
       .let_ (Op.mk (.mul i64) (.var p5.1, .imm 8, ())) fun p6 =>
       .let_ (Op.mk (.add i64) (.var stk, .var p6.1, ())) fun p7 =>
       .store (t := i64) pbArg (.var p7.1) k)) m := by
  obtain ⟨v0, v1, ha0, ha1, hsp⟩ := msPairBuf_push_prep hstlen htopLt htl16 hfit hm
  fsimp [wpU]
  have ha0' : stk + (top <<< (1 : Nat)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (16 * st.length) := by
    change stk + (top <<< (1 : BitVec 64)) * 8#64 = _; exact ha0
  have ha1' : stk + ((top <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (16 * st.length + 8) := by
    change stk + ((top <<< (1 : BitVec 64)) + 1#64) * 8#64 = _; exact ha1
  rw [ha0', ha1']
  obtain ⟨hok0, hm1⟩ := store_cell64 pa (by fperm hsp :
    (cell64 (stk + BitVec.ofNat 64 (16 * st.length)) v0 ⋆ _) m)
  obtain ⟨hok1, hm2⟩ := store_cell64 pbArg.val (by fperm hm1 :
    (cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) v1 ⋆ _) _)
  refine ⟨hok0, hok1, hk _ (by
    rw [msPairBuf_eq stk pa pbArg.val x st (tl.drop 16) (by rw [List.length_drop]; omega)]
    fperm hm2)⟩

private theorem msPair_push1_add_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {stk top pa pb : BitVec 64} {x : LkExpr} {st : MsPairWork}
    {tl : List UInt8} {G : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 60)
    (htl16 : 16 ≤ tl.length) (hfit : 16 * st.length + tl.length < 2 ^ 64)
    (hm : (bytes stk (msPairBs st tl) ⋆ G) m)
    (hk : ∀ m', (bytes stk (msPairBs (st ++ [(pa, pb + 1#64, x)]) (tl.drop 16)) ⋆ G) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (Op.mk (.shl i64) (.var top, .imm 1, ())) fun p1 =>
       .let_ (Op.mk (.mul i64) (.var p1.1, .imm 8, ())) fun p2 =>
       .let_ (Op.mk (.add i64) (.var stk, .var p2.1, ())) fun p3 =>
       .store (t := i64) (.var pa) (.var p3.1)
      (.let_ (Op.mk (.shl i64) (.var top, .imm 1, ())) fun p4 =>
       .let_ (Op.mk (.add i64) (.var p4.1, .imm 1, ())) fun p5 =>
       .let_ (Op.mk (.mul i64) (.var p5.1, .imm 8, ())) fun p6 =>
       .let_ (Op.mk (.add i64) (.var stk, .var p6.1, ())) fun p7 =>
       .let_ (Op.mk (.add i64) (.var pb, .imm 1, ())) fun pb1 =>
       .store (t := i64) (.var pb1.1) (.var p7.1) k)) m := by
  obtain ⟨v0, v1, ha0, ha1, hsp⟩ := msPairBuf_push_prep hstlen htopLt htl16 hfit hm
  fsimp [wpU]
  have ha0' : stk + (top <<< (1 : Nat)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (16 * st.length) := by
    change stk + (top <<< (1 : BitVec 64)) * 8#64 = _; exact ha0
  have ha1' : stk + ((top <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (16 * st.length + 8) := by
    change stk + ((top <<< (1 : BitVec 64)) + 1#64) * 8#64 = _; exact ha1
  rw [ha0', ha1']
  obtain ⟨hok0, hm1⟩ := store_cell64 pa (by fperm hsp :
    (cell64 (stk + BitVec.ofNat 64 (16 * st.length)) v0 ⋆ _) m)
  obtain ⟨hok1, hm2⟩ := store_cell64 (pb + 1#64) (by fperm hm1 :
    (cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) v1 ⋆ _) _)
  refine ⟨hok0, hok1, hk _ (by
    rw [msPairBuf_eq stk pa (pb + 1#64) x st (tl.drop 16) (by rw [List.length_drop]; omega)]
    fperm hm2)⟩

private theorem ms_list_snoc {α : Type} : ∀ {xs : List α}, xs ≠ [] → ∃ init x, xs = init ++ [x]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ =>
    let ⟨init, x, heq⟩ := ms_list_snoc (xs := b :: rest) (by simp)
    ⟨a :: init, x, by simp [heq]⟩

private theorem msPair_stk_grow_wp {Γ : Env}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {rt psRaw cap stk top1 : BitVec 64} {regs0 regs1 : List RegionEntry}
    {live0 : AllocMap} {psCap stkCap : Nat} {pb1 : MsPsetBuf psRaw psCap}
    {stInit : MsPairWork} {tail1 : List UInt8} {mR m1 : Mem 64}
    {Q : Post [i32]} {X : XPost}
    {B : Cont [i64, i64, i64, i32, i32]} {Jre : Cont [i64, i64, i32]}
    (hwfJ : MsPsetStkWf regs0 regs1 live0 psRaw cap stk top1 psCap stkCap pb1 stInit tail1)
    (hm1 : (MultiHeapInv rt regs1 (msPLive live0 psRaw psCap stk stkCap pb1) ⋆
      bytes stk (msPairBs stInit tail1) ⋆ pb1.mem ⋆ Eq mR) m1)
    (mkBrk : ∀ {regs' pb' m'} (found' oom' : BitVec 32),
      MsPsetStkWf regs0 regs' live0 psRaw cap stk top1 psCap stkCap pb' stInit tail1 →
      (oom' ≠ 0#32 ∨ found' = 0#32 ∨ found' = 1#32) →
      (MultiHeapInv rt regs' (msPLive live0 psRaw psCap stk stkCap pb') ⋆
        bytes stk (msPairBs stInit tail1) ⋆ pb'.mem ⋆ Eq mR) m' →
      B (cap, stk, top1, found', oom', ()) m')
    (hJre : ∀ (s : BitVec 64 × BitVec 64 × List RegionEntry × Nat ×
        MsPsetBuf psRaw psCap × List UInt8) m',
      (MsPsetStkWf regs0 s.2.2.1 live0 psRaw s.1 s.2.1 top1 psCap s.2.2.2.1 s.2.2.2.2.1
        stInit s.2.2.2.2.2 ∧ top1.toNat + 3 ≤ s.1.toNat ∧
        (MultiHeapInv rt s.2.2.1 (msPLive live0 psRaw psCap s.2.1 s.2.2.2.1 s.2.2.2.2.1) ⋆
          bytes s.2.1 (msPairBs stInit s.2.2.2.2.2) ⋆ s.2.2.2.2.1.mem ⋆ Eq mR) m') →
      Jre (s.1, s.2.1, 0#32, ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var top1, .imm 3, ())) fun t3 =>
       .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (.var t3.1, .var cap, ())) fun c0 =>
       .jnz (.var c0.1)
         (.let_ (Op.mk (.shl i64) (.var cap, .imm 1, ())) fun sh =>
          .let_ (Op.mk (.add i64) (.var sh.1, .imm 3, ())) fun nc =>
          .let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (.var nc.1, .var cap, ())) fun c1 =>
          .jnz (.var c1.1) (.jump B (.var cap, .var stk, .var top1, .imm 0, .imm 1, ()))
            (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide))
                (.var nc.1, .imm 0x01000000, ())) fun c2 =>
             .jnz (.var c2.1) (.jump B (.var cap, .var stk, .var top1, .imm 0, .imm 1, ()))
               (.let_ (Op.mk (.shl i64) (.var nc.1, .imm 4, ())) fun nb =>
                .call "c0_mheap_realloc" (as := [i64, i64, i64]) (bs := [i64])
                  (.var rt, .var stk, .var nb.1, ()) fun np =>
                .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                    (.var np.1, .imm 0, ())) fun c3 =>
                .jnz (.var c3.1) (.jump B (.var cap, .var stk, .var top1, .imm 0, .imm 1, ()))
                  (.jump Jre (.var nc.1, .var np.1, .imm 0, ())))))
         (.jump Jre (.var cap, .var stk, .imm 0, ()))) m1 := by
  have htopK : (top1 + 3#64).toNat = (top1).toNat + 3 := by
    have := hwfJ.topLe; have := hwfJ.capLe
    rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  fsimp [wpU]
  by_cases hgrow : cap.toNat < (top1).toNat + 3
  · have hultT : cap.ult (top1 + 3#64) = true := by
      unfold BitVec.ult; rw [htopK]; exact decide_eq_true hgrow
    refine jnz_t hultT ?_
    have hcp := hwfJ.capPos; have hcl := hwfJ.capLe
    let ncap := (cap <<< (1 : Nat)) + 3#64
    have hncap : ncap.toNat = 2 * cap.toNat + 3 := by
      have hsh : (cap <<< (1 : Nat)).toNat = 2 * cap.toNat := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm,
          Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_add, hsh, show (3#64 : BitVec 64).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hnewSz : (ncap <<< (4 : Nat)).toNat = 16 * (2 * cap.toNat + 3) := by
      rw [BitVec.toNat_shiftLeft, hncap, Nat.shiftLeft_eq, Nat.mul_comm _ 16,
        Nat.mod_eq_of_lt (by omega)]
    have huleF : ncap.ule cap = false := by unfold BitVec.ule; rw [hncap]; simp; omega
    refine jnz_f huleF ?_
    by_cases hbig : 0x01000000 < ncap.toNat
    · have hbt : (0x01000000#64 : BitVec 64).ult ncap = true := by
        unfold BitVec.ult; simp [hbig]
      exact jnz_t hbt (mkBrk 0#32 1#32 hwfJ (Or.inl (by decide)) hm1)
    · have hbf : (0x01000000#64 : BitVec 64).ult ncap = false := by
        unfold BitVec.ult; simp [hbig]
      refine jnz_f hbf ?_
      apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val, c0MheapReallocSpec]
      rw [ite_eq_right hwfJ.stk0]
      refine ⟨regs1, msPLive live0 psRaw psCap stk stkCap pb1, pb1.mem ⋆ Eq mR, stkCap,
        msPairBs stInit tail1, msPLive_stk_some hwfJ.pbWf, hwfJ.bsLen, by fperm hm1, ?_⟩
      have hne0 : ((cap <<< (1 : Nat)) + 3#64) <<< (4 : Nat) ≠ 0#64 := fun hz => by
        have h0 := congrArg BitVec.toNat hz; change (ncap <<< (4 : Nat)).toNat = _ at h0
        rw [hnewSz] at h0; simp at h0
      rw [ite_eq_right (by intro hz0; exact hne0 hz0)]
      rintro np m2 (⟨rfl, _, hm2⟩ | ⟨regs2, newCap, bs', hgeom2, hnp0, _, hnewLe, _, _, _,
        hfit', hnoneNp, hbsLen', hpre', hm2⟩)
      · fsimp [wpU]
        exact jnz_p rfl (mkBrk 0#32 1#32 hwfJ (Or.inl (by decide)) (by fperm hm2))
      · obtain ⟨hnePS', hliveNp, hpb1Wf', hliveEq⟩ :=
          msPLive_realloc hwfJ.nePS hwfJ.liveStk hwfJ.pbWf hnoneNp
        rw [hliveEq] at hm2
        have hpwLen : 8 * (msPairWords stInit).length = 16 * stInit.length := by
          rw [msPairWords_len]; omega
        have hnewLe' : 16 * (2 * cap.toNat + 3) ≤ newCap := by
          change (ncap <<< (4 : Nat)).toNat ≤ newCap at hnewLe; rwa [hnewSz] at hnewLe
        have hbsEq : bs' = msPairBs stInit (bs'.drop (16 * stInit.length)) := by
          have := hwfJ.totLen; have := hwfJ.stLen; have := hwfJ.topLe
          unfold msPairBs; rw [← hpwLen]; exact bytes_u64_realloc_eq hpre' (by omega)
            (by rw [hpwLen]; change _ ≤ (ncap <<< (4 : Nat)).toNat; rw [hnewSz]; omega)
        rw [hbsEq] at hm2; fsimp [wpU]
        exact jnz_np hnp0 (hJre (ncap, np, regs2, newCap, pb1, bs'.drop (16 * stInit.length))
          m2 ⟨⟨SameRegionsGeom.trans hwfJ.geom hgeom2, hnp0, hnePS', hliveNp, hpb1Wf',
            hwfJ.stLen, by dsimp only; have := hwfJ.topLe; rw [hncap]; omega,
            by dsimp only; rw [hncap]; omega,
            by dsimp only; omega, by dsimp only; rw [hncap]; exact hnewLe',
            by dsimp only; rw [List.length_drop, hbsLen']; have := hwfJ.stLen
               have := hwfJ.topLe; omega,
            hfit'⟩, by dsimp only; have := hwfJ.topLe; rw [hncap]; omega, by fperm hm2⟩)
  · have hultF : cap.ult (top1 + 3#64) = false := by
      unfold BitVec.ult; rw [htopK]; exact decide_eq_false hgrow
    exact jnz_f hultF (hJre (cap, stk, regs1, stkCap, pb1, tail1) m1
      ⟨hwfJ, by dsimp only; omega, hm1⟩)

public section

theorem lk_expr_has_loose_bvar_heap_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hRange : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hPsetInit : Γ.Has "lk_pset_init" lkPsetInitSpec)
    (hPsetIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec)
    (hPsetDest : Γ.Has "lk_pset_destroy" lkPsetDestroySpec) :
    ∀ xs m Q X, lkExprHasLooseBVarHeapSpec xs m Q X →
      Func.wp Γ lk_expr_has_loose_bvar.body xs m Q X := by
  dsimp [lk_expr_has_loose_bvar]
  rintro ⟨rt, ep, idx, ⟨⟩⟩ m0 Q X
    ⟨M, H, addrs, F, e0, regs0, live0, mR, hnd, hdom, hwfH, hpayWf, htc, hm0, hmR, he0, hQ0⟩
  unfold Func.wp lk_expr_has_loose_bvar_body
  have hb0 := liveExprIn_bvarBounded he0
  have hbvrEq0 := (lkExpr_data_invariant e0 hb0).1
  apply wp_call_of_spec; apply hRange; dsimp only [vals, Arg.val]
  refine objs_expr_bvr hnd hdom hpayWf hmR hm0 he0 ?_
  have hr0Nat : (BitVec.ofNat 64 (lkDataLooseBVarRange e0.data)).toNat =
      e0.structLooseBVarRange := by
    have hlt20 := lkDataLooseBVarRange_lt_d e0.data
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbvrEq0]
  by_cases hshort0 : e0.structLooseBVarRange ≤ idx.toNat
  · have hule : (BitVec.ofNat 64 (lkDataLooseBVarRange e0.data)).ule idx = true := by
      unfold BitVec.ule; rw [hr0Nat]; simp [hshort0]
    fsimp [wpU]
    exact jnz_t hule (hQ0 0#32 regs0 m0 (SameRegionsGeom.refl regs0) hm0 (Or.inl rfl))
  have hule : (BitVec.ofNat 64 (lkDataLooseBVarRange e0.data)).ule idx = false := by
    unfold BitVec.ule; rw [hr0Nat]; simp [hshort0]
  fsimp [wpU]; refine jnz_f hule ?_
  apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
  refine ⟨regs0, live0, Eq mR, hm0, ?_⟩
  rintro psRaw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, psCap, hgeom1, hps0, _, hpsGe, hpsLt, _, _, _,
    hlivePS, hm1⟩)
  · fsimp [wpU]
    exact jnz_p rfl (hQ0 2#32 regs0 m1 (SameRegionsGeom.refl regs0) hm1 (Or.inr (Or.inr rfl)))
  have hps24 : 24 ≤ psCap := by simpa using hpsGe
  obtain ⟨eInit, cInit, lInit, hm1p⟩ := msRegion_to_psetHdr hps24 (by omega) (by fperm hm1)
  fsimp [wpU]; refine jnz_np hps0 ?_
  apply wp_call_of_spec; apply hPsetInit; dsimp only [vals, Arg.val, lkPsetInitSpec]
  refine ⟨eInit, cInit, lInit, region (psRaw + 24#64) (psCap - 24) ⋆
    MultiHeapInv rt regs1 (live0.insert psRaw psCap) ⋆ Eq mR, by fperm hm1p, fun m2 hm2 => ?_⟩
  fsimp [wpU]
  apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
  refine ⟨regs1, live0.insert psRaw psCap, lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆
    region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR, by fperm hm2, ?_⟩
  rintro raw m3 (⟨rfl, _, hm3⟩ | ⟨regs2, stkCap0, hgeom2, hstk0, _, hstkGe, _, _, _, hstkFit,
    hliveStk1, hm3⟩)
  · fsimp [wpU]; refine jnz_p rfl ?_
    apply wp_call_of_spec; apply hPsetDest; dsimp only [vals, Arg.val, lkPsetDestroySpec]
    refine ⟨regs1, live0.insert psRaw psCap, 0#64, 0#64, 0#64,
      region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR, ?_⟩
    simp only [↓reduceIte]
    refine ⟨by fperm hm3, fun m4 hm4 => ?_⟩
    have hregPs := msPsetHdr_to_region (p := psRaw) (cap := psCap) hps24 (by omega)
      (by fperm hm4 :
        (lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ _) m4)
    apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
    refine ⟨regs1, live0.insert psRaw psCap, Eq mR, ?_⟩; rw [ite_eq_right hps0]
    refine ⟨psCap, AllocMap.insert_self _ _ _, by fperm hregPs, fun regs3 m5 hgeom3 hm5 => ?_⟩
    rw [ms_allocMap_er_ins live0 psRaw psCap hlivePS] at hm5
    fsimp [wpU]
    exact hQ0 2#32 regs3 m5 (SameRegionsGeom.trans hgeom1 hgeom3) hm5 (Or.inr (Or.inr rfl))
  have hstk512 : 512 ≤ stkCap0 := by
    simpa [show ((32 : BitVec 64) <<< (4 : BitVec 64)).toNat = 512 by decide] using hstkGe
  let pb0 : MsPsetBuf psRaw psCap := ⟨0#64, 0#64, 0#64, [], 0⟩
  have hnePS : raw ≠ psRaw := fun h => by subst h; simp [AllocMap.insert] at hliveStk1
  have hliveStk0 : live0 raw = none := by simpa [AllocMap.insert, hnePS] using hliveStk1
  have hpb0Wf : pb0.Wf live0 raw :=
    ⟨hps24, by omega, ⟨fun _ => rfl, fun _ => rfl⟩, by dsimp [pb0]; decide, by dsimp [pb0]; decide,
     fun h => absurd rfl h⟩
  obtain ⟨bs0, hbs0Len, hm3r⟩ := region_sep_unpack_a (by fperm hm3 : (region raw stkCap0 ⋆ _) m3)
  have hm3b : (bytes raw (msPairBs [] bs0) ⋆
      (MultiHeapInv rt regs2 (msPLive live0 psRaw psCap raw stkCap0 pb0) ⋆ pb0.mem ⋆ Eq mR))
      m3 := by
    unfold msPairBs msPLive MsPsetBuf.mem lkSlot24BufFoot
    simp only [pb0, ↓reduceIte, msPairWords, bytes64, List.flatMap_nil, List.nil_append, sep_emp]
    fperm hm3r
  obtain ⟨v0, v1, _, _, hsp0⟩ := msPairBuf_push_prep (st := []) (top := 0#64) rfl (by decide)
    (by omega) (by simp [hbs0Len]; omega) hm3b
  fsimp [wpU]; refine jnz_np hstk0 ?_
  have hraw0 : raw + (0 : BitVec 64) * (8 : BitVec 64) =
      raw + BitVec.ofNat 64 (16 * ([] : MsPairWork).length) := by
    change raw + 0#64 = raw + 0#64; rfl
  have hraw8 : raw + (1 : BitVec 64) * (8 : BitVec 64) =
      raw + BitVec.ofNat 64 (16 * ([] : MsPairWork).length + 8) := rfl
  obtain ⟨hok0, hm4⟩ := store_cell64 ep (by fperm hsp0 :
    (cell64 (raw + BitVec.ofNat 64 (16 * ([] : MsPairWork).length)) v0 ⋆ _) m3)
  obtain ⟨hok1, hm5⟩ := store_cell64 idx (by fperm hm4 :
    (cell64 (raw + BitVec.ofNat 64 (16 * ([] : MsPairWork).length + 8)) v1 ⋆ _) _)
  rw [hraw8, hraw0]
  refine ⟨hok0, hok1, ?_⟩
  let m5 := storeMem (storeMem m3 i64 (raw + BitVec.ofNat 64 (16 * ([] : MsPairWork).length)) ep)
    i64 (raw + BitVec.ofNat 64 (16 * ([] : MsPairWork).length + 8)) idx
  change wp Γ Q X _ m5
  have hm5'' : (MultiHeapInv rt regs2 (msPLive live0 psRaw psCap raw stkCap0 pb0) ⋆
      bytes raw (msPairBs [(ep, idx, e0)] (bs0.drop 16)) ⋆ pb0.mem ⋆ Eq mR) m5 := by
    rw [show [(ep, idx, e0)] = [] ++ [(ep, idx, e0)] from rfl, msPairBuf_eq raw ep idx e0 []
      (bs0.drop 16) (by simp [List.length_drop]; omega)]
    fperm hm5
  clear hm0 hm1 hm1p hm2 hm3 hm3r hm3b hm4 hm5 hsp0
  let BrkSt := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
    List RegionEntry × Nat × MsPsetBuf psRaw psCap × List UInt8
  let LpSt := BitVec 64 × BitVec 64 × BitVec 64 × List RegionEntry × Nat ×
    MsPsetBuf psRaw psCap × MsPairWork × List UInt8
  refine wp_while_record_break (β := BrkSt) (α := LpSt)
    (fun b => (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, ()))
    (fun ⟨_, stk, _, found, oom, regs, stkCap, pb, bs⟩ =>
      SameRegionsGeom regs0 regs ∧ stk ≠ 0#64 ∧ stk ≠ psRaw ∧ live0 stk = none ∧
      bs.length = stkCap ∧ pb.Wf live0 stk ∧ (oom ≠ 0#32 ∨ found = 0#32 ∨ found = 1#32))
    (fun ⟨_, stk, _, _, _, regs, stkCap, pb, bs⟩ =>
      MultiHeapInv rt regs (msPLive live0 psRaw psCap stk stkCap pb) ⋆
        bytes stk bs ⋆ pb.mem ⋆ Eq mR)
    (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => msExprWorkSize s.2.2.2.2.2.2.1)
    (fun ⟨cap, stk, top, regs, stkCap, pb, st, tail⟩ =>
      MsPsetStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail ∧
      ∀ x ∈ st, LiveExprIn H x.1 x.2.2)
    (fun ⟨_, stk, _, regs, stkCap, pb, st, tail⟩ =>
      MultiHeapInv rt regs (msPLive live0 psRaw psCap stk stkCap pb) ⋆
        bytes stk (msPairBs st tail) ⋆ pb.mem ⋆ Eq mR) emp ?_ ?_ ?_
  · rintro _B ⟨cap, stk, top, found, oom, regs, stkCap, pb, bs⟩ mB
      ⟨hgm, hstk0B, hneB, hlvB, hbsB, hpbB, hresB⟩ hmB
    rw [sep_emp] at hmB; dsimp only [Blocks.get] at hmB ⊢
    exact msPset_brk_wp hFree hPsetDest hps0 hlivePS hps24 (by omega) hgm hstk0B hneB hlvB
      hbsB hpbB hresB hmB hQ0
  · rintro _B _L ⟨cap, stk, top, regs, stkCap, pb, st, tail⟩ mL hBrk ih ⟨hwf, hstLive⟩ hmL
    rw [sep_emp] at hmL; dsimp only [Blocks.get] at hmL ⊢
    fsimp [wpU]
    by_cases htopZ : top = 0#64
    · subst htopZ; have hnil : st = [] := List.eq_nil_of_length_eq_zero hwf.stLen; subst hnil
      exact jnz_f (by decide) (hBrk (cap, stk, 0#64, 0#32, 0#32, regs, stkCap, pb,
        msPairBs ([] : MsPairWork) tail) mL
        ⟨hwf.geom, hwf.stk0, hwf.nePS, hwf.liveStk, hwf.bsLen, hwf.pbWf, Or.inr (Or.inl rfl)⟩
        (by rw [sep_emp]; exact hmL))
    have htopPos : 0 < top.toNat := Nat.pos_of_ne_zero fun h => htopZ (BitVec.eq_of_toNat_eq h)
    have hugt : (0#64 : BitVec 64).ult top = true := by simp [BitVec.ult, htopPos]
    obtain ⟨stInit, ⟨curP, want, cur⟩, rfl⟩ :=
      ms_list_snoc (show st ≠ [] from fun h => by subst h; have := hwf.stLen; simp at this; omega)
    have hstlen := hwf.stLen; have htotLen := hwf.totLen; have htopLe := hwf.topLe
    have hcapLe := hwf.capLe; have hfit := hwf.stkFit
    simp only [List.length_append, List.length_singleton] at hstlen htotLen
    have htopSub : (top - 1#64).toNat = stInit.length := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ top.toNat; omega)),
        show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
    let tail1 := Int.toBytes 8 curP.toInt ++ Int.toBytes 8 want.toInt ++ tail
    have hmL_norm : (MultiHeapInv rt regs (msPLive live0 psRaw psCap stk stkCap pb) ⋆
        bytes stk (msPairBs stInit tail1) ⋆ pb.mem ⋆ Eq mR) mL := by
      unfold msPairBs at hmL ⊢; rw [msPairWords_append, bytes64_append] at hmL
      simpa [msPairWords, bytes64, tail1, List.append_assoc] using hmL
    have hmL_pop := hmL
    rw [msPairBuf_eq stk curP want cur stInit tail (by omega)] at hmL_pop
    have hwf1 : MsPsetStkWf regs0 regs live0 psRaw cap stk (top - 1#64) psCap stkCap pb stInit
        tail1 :=
      ⟨hwf.geom, hwf.stk0, hwf.nePS, hwf.liveStk, hwf.pbWf, htopSub.symm, by omega,
       hwf.capPos, hcapLe, hwf.stkCapLe, by simp [tail1, Int.toBytes_length]; omega, hfit⟩
    have hsh1 : ((top - 1#64) <<< (1 : BitVec 64)).toNat = 2 * stInit.length := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
        htopSub, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    have ha0 : stk + (((top - 1#64) <<< (1 : BitVec 64)) * 8#64) =
        stk + BitVec.ofNat 64 (16 * stInit.length) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, hsh1, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have ha1 : stk + ((((top - 1#64) <<< (1 : BitVec 64)) + 1#64) * 8#64) =
        stk + BitVec.ofNat 64 (16 * stInit.length + 8) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_add, hsh1, show (1#64 : BitVec 64).toNat = 1 from rfl,
        show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    have hcurL : LiveExprIn H curP cur := hstLive (curP, want, cur) (by simp)
    have hstInitL : ∀ x ∈ stInit, LiveExprIn H x.1 x.2.2 :=
      fun x hx => hstLive x (List.mem_append_left _ hx)
    have hmL_R : ((MultiHeapInv rt regs (msPLive live0 psRaw psCap stk stkCap pb) ⋆
        bytes stk (msPairBs stInit tail1) ⋆ pb.mem) ⋆ Eq mR) mL := by fperm hmL_norm
    have hmeasDrop : msExprWorkSize stInit < msExprWorkSize (stInit ++ [(curP, want, cur)]) := by
      rw [msExprWorkSize_append]; simp only [msExprWorkSize]; have := lkExprSize_pos cur; omega
    have mkBrk : ∀ {regs' pb' m'} (found' oom' : BitVec 32),
        MsPsetStkWf regs0 regs' live0 psRaw cap stk (top - 1#64) psCap stkCap pb' stInit tail1 →
        (oom' ≠ 0#32 ∨ found' = 0#32 ∨ found' = 1#32) →
        (MultiHeapInv rt regs' (msPLive live0 psRaw psCap stk stkCap pb') ⋆
          bytes stk (msPairBs stInit tail1) ⋆ pb'.mem ⋆ Eq mR) m' →
        _B (cap, stk, top - 1#64, found', oom', ()) m' :=
      fun {regs' pb' m'} found' oom' hw hres hm' =>
        hBrk (cap, stk, top - 1#64, found', oom', regs', stkCap, pb', msPairBs stInit tail1) m'
          ⟨hw.geom, hw.stk0, hw.nePS, hw.liveStk, hw.bsLen, hw.pbWf, hres⟩
          (by rw [sep_emp]; exact hm')
    refine jnz_t hugt ?_
    refine load_cell64_step _ (by fperm hmL_pop) ha0 ?_
    refine load_cell64_step _ (by fperm hmL_pop) ha1 ?_; clear hmL hmL_pop
    apply wp_call_of_spec; apply hRange; dsimp only [vals, Arg.val]
    refine objs_expr_bvr hnd hdom hpayWf hmR hmL_R hcurL ?_
    have hbC := liveExprIn_bvarBounded hcurL
    have hrCNat : (BitVec.ofNat 64 (lkDataLooseBVarRange cur.data)).toNat =
        cur.structLooseBVarRange := by
      have hlt20 := lkDataLooseBVarRange_lt_d cur.data
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), (lkExpr_data_invariant cur hbC).1]
    fsimp [wpU]
    by_cases hskipR : cur.structLooseBVarRange ≤ want.toNat
    · have huleC : (BitVec.ofNat 64 (lkDataLooseBVarRange cur.data)).ule want = true := by
        unfold BitVec.ule; rw [hrCNat]; simp [hskipR]
      exact jnz_t huleC (ih (cap, stk, top - 1#64, regs, stkCap, pb, stInit, tail1) mL hmeasDrop
        ⟨hwf1, hstInitL⟩ (by rw [sep_emp]; exact hmL_norm))
    have huleC : (BitVec.ofNat 64 (lkDataLooseBVarRange cur.data)).ule want = false := by
      unfold BitVec.ule; rw [hrCNat]; simp [hskipR]
    refine jnz_f huleC ?_
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine objs_expr_tag hnd hdom hpayWf hmR hmL_R hcurL ?_; fsimp [wpU]
    by_cases htag0 : lkExprTag cur = 0#32
    · cases cur <;> simp [lkExprTag] at htag0
      rename_i bi; dsimp only [lkExprTag]; refine jnz_p rfl ?_
      rcases hcurL with ⟨ip, hcB, _⟩
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine objs_ctor_get hnd hdom hpayWf hmR hmL_R hcB (idx := 0#32) (by simp) ?_
      dsimp only [List.getElem_cons_zero]; fsimp [wpU]
      by_cases hscIp : (ip &&& 1#64) = 0#64
      · exact ⟨fun h => absurd hscIp h, fun _ => ih (cap, stk, top - 1#64, regs, stkCap, pb, stInit,
          tail1) mL hmeasDrop ⟨hwf1, hstInitL⟩ (by rw [sep_emp]; exact hmL_norm)⟩
      · by_cases hbiEq : (ip >>> (1 : Nat)) = want
        · exact ⟨fun _ => jnz_p hbiEq (mkBrk 1#32 0#32 hwf1 (Or.inr (Or.inr rfl)) hmL_norm),
            fun h => absurd h hscIp⟩
        · exact ⟨fun _ => jnz_np hbiEq (ih (cap, stk, top - 1#64, regs, stkCap, pb, stInit,
            tail1) mL hmeasDrop ⟨hwf1, hstInitL⟩ (by rw [sep_emp]; exact hmL_norm)),
            fun h => absurd h hscIp⟩
    refine jnz_np htag0 ?_
    refine wp_join_state1 (t := i32) (α := List RegionEntry × MsPsetBuf psRaw psCap) (fun _ => 0#32)
      (fun ⟨regs1, pb1⟩ m1 =>
        MsPsetStkWf regs0 regs1 live0 psRaw cap stk (top - 1#64) psCap stkCap pb1 stInit tail1 ∧
        (MultiHeapInv rt regs1 (msPLive live0 psRaw psCap stk stkCap pb1) ⋆
          bytes stk (msPairBs stInit tail1) ⋆ pb1.mem ⋆ Eq mR) m1)
      (fun _J2 ⟨regs1, pb1⟩ m1 ⟨hwfJ, hm1⟩ => ?_) (fun J2 hJ2 => ?_)
    · refine wp_join_state (ts := [i64, i64, i32])
        (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × MsPsetBuf psRaw psCap × List UInt8)
        (fun s => (s.1, s.2.1, 0#32, ()))
        (fun ⟨cap', stk', regs2, stkCap', pb2, tail'⟩ m2 =>
          MsPsetStkWf regs0 regs2 live0 psRaw cap' stk' (top - 1#64) psCap stkCap' pb2 stInit
            tail' ∧
          (top - 1#64).toNat + 3 ≤ cap'.toNat ∧
          (MultiHeapInv rt regs2 (msPLive live0 psRaw psCap stk' stkCap' pb2) ⋆
            bytes stk' (msPairBs stInit tail') ⋆ pb2.mem ⋆ Eq mR) m2) ?_ ?_
      · rintro _Jre ⟨cap', stk', regs2, stkCap', pb2, tail'⟩ m2 ⟨hwf2, htop3, hm2⟩
        dsimp only [Blocks.get]
        refine wp_join_state1 (t := i64) (α := BitVec 64 × MsPairWork × List UInt8) (fun s => s.1)
          (fun ⟨top', st', tail''⟩ m3 =>
            msExprWorkSize st' < msExprWorkSize (stInit ++ [(curP, want, cur)]) ∧
            MsPsetStkWf regs0 regs2 live0 psRaw cap' stk' top' psCap stkCap' pb2 st' tail'' ∧
            (∀ x ∈ st', LiveExprIn H x.1 x.2.2) ∧
            (MultiHeapInv rt regs2 (msPLive live0 psRaw psCap stk' stkCap' pb2) ⋆
              bytes stk' (msPairBs st' tail'') ⋆ pb2.mem ⋆ Eq mR) m3)
          (fun _Jt ⟨top', st', tail''⟩ m3 ⟨hmeas, hwf3, hmem', hm3⟩ =>
            ih (cap', stk', top', regs2, stkCap', pb2, st', tail'') m3 hmeas
              ⟨hwf3, hmem'⟩ (by rw [sep_emp]; exact hm3)) (fun Jt hJt => ?_)
        let G2 := MultiHeapInv rt regs2 (msPLive live0 psRaw psCap stk' stkCap' pb2) ⋆
          pb2.mem ⋆ Eq mR
        have hm2G : (bytes stk' (msPairBs stInit tail') ⋆ G2) m2 := by dsimp only [G2]; fperm hm2
        have htop1 : (top - 1#64 + 1#64).toNat = stInit.length + 1 := by
          have := hwf2.capLe
          rw [BitVec.toNat_add, htopSub, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have htop2 : (top - 1#64 + 1#64 + 1#64).toNat = stInit.length + 2 := by
          have := hwf2.capLe
          rw [BitVec.toNat_add, htop1, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have htop3' : (top - 1#64 + 1#64 + 1#64 + 1#64).toNat = stInit.length + 3 := by
          have := hwf2.capLe
          rw [BitVec.toNat_add, htop2, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hLiftR : ∀ {stX : MsPairWork} {tailX : List UInt8} {mX : Mem 64},
            (bytes stk' (msPairBs stX tailX) ⋆ G2) mX →
            ((MultiHeapInv rt regs2 (msPLive live0 psRaw psCap stk' stkCap' pb2) ⋆
              bytes stk' (msPairBs stX tailX) ⋆ pb2.mem) ⋆ Eq mR) mX :=
          fun h => by dsimp only [G2] at h; fperm h
        have mkPush : ∀ {top' ch tl' m'}, msExprWorkSize ch < lkExprSize cur →
            stInit.length + ch.length = top'.toNat → top'.toNat ≤ cap'.toNat →
            16 * (stInit.length + ch.length) + tl'.length = stkCap' →
            (∀ x ∈ ch, LiveExprIn H x.1 x.2.2) →
            (bytes stk' (msPairBs (stInit ++ ch) tl') ⋆ G2) m' → Jt (top', ()) m' :=
          fun {top' ch tl' m'} hsz hln hle htl hmc hm' =>
            hJt (top', stInit ++ ch, tl') m'
              ⟨by rw [msExprWorkSize_append, msExprWorkSize_append]; simp [msExprWorkSize]; omega,
               ⟨hwf2.geom, hwf2.stk0, hwf2.nePS, hwf2.liveStk, hwf2.pbWf,
                by rw [List.length_append]; exact hln, hle, hwf2.capPos, hwf2.capLe, hwf2.stkCapLe,
                by rw [List.length_append]; exact htl, hwf2.stkFit⟩,
               fun x hx => (List.mem_append.mp hx).elim (hstInitL x) (hmc x),
               by dsimp only [G2] at hm'; fperm hm'⟩
        have htl48 : 48 ≤ tail'.length := by have := hwf2.totLen; have := hwf2.stkCapLe; omega
        have mkPush1 : ∀ {p1 w1 e1 m'}, LiveExprIn H p1 e1 → lkExprSize e1 < lkExprSize cur →
            (bytes stk' (msPairBs (stInit ++ [(p1, w1, e1)]) (tail'.drop 16)) ⋆ G2) m' →
            Jt (top - 1#64 + 1#64, ()) m' := fun {p1 w1 e1 m'} h1 hsz hm' =>
          mkPush (by simp [msExprWorkSize]; exact hsz) (by simp [htop1]) (by rw [htop1]; omega)
            (by have := hwf2.totLen; simp [List.length_drop]; omega)
            (fun x hx => by simp at hx; subst hx; exact h1) hm'
        have mkPush2 : ∀ {p1 w1 e1 p2 w2 e2 m'}, LiveExprIn H p1 e1 → LiveExprIn H p2 e2 →
            lkExprSize e1 + lkExprSize e2 < lkExprSize cur →
            (bytes stk' (msPairBs ((stInit ++ [(p1, w1, e1)]) ++ [(p2, w2, e2)])
              ((tail'.drop 16).drop 16)) ⋆ G2) m' → Jt (top - 1#64 + 1#64 + 1#64, ()) m' :=
          fun {p1 w1 e1 p2 w2 e2 m'} h1 h2 hsz hm' =>
            mkPush (ch := [(p1, w1, e1), (p2, w2, e2)]) (tl' := (tail'.drop 16).drop 16)
              (by simp [msExprWorkSize]; exact hsz) (by simp [htop2]) (by rw [htop2]; omega)
              (by have := hwf2.totLen; simp [List.length_drop]; omega)
              (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
              (by rwa [List.append_assoc] at hm')
        have htLt60 : (top - 1#64).toNat < 2 ^ 60 := by have := hwf2.capLe; omega
        have ht1Lt60 : (top - 1#64 + 1#64).toNat < 2 ^ 60 := by
          have := hwf2.capLe; rw [htop1]; omega
        have htl1 : 16 ≤ (tail'.drop 16).length := by rw [List.length_drop]; omega
        have htot1 : 16 * (stInit.length + 1) + (tail'.drop 16).length < 2 ^ 64 := by
          have := hwf2.totLen; have := hwf2.stkFit; simp [List.length_drop]; omega
        have hfit0 : 16 * stInit.length + tail'.length < 2 ^ 64 := by
          have := hwf2.totLen; have := hwf2.stkFit; omega
        clear hmL_norm hmL_R hm1 hm2 hBrk ih hJt mkBrk
        fsimp [wpU]
        cases cur with
        | bvar _ => exact absurd rfl htag0
        | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
          simp [LkExpr.structLooseBVarRange] at hskipR
        | app f a =>
          rcases hcurL with ⟨fp, ap, hcA, hfL, haL⟩
          refine jnz_p rfl ?_
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine objs_ctor_get hnd hdom hpayWf hmR (hLiftR hm2G) hcA (idx := 1#32) (by simp)
            (msPair_push1_step (x := a) htopSub.symm htLt60 (by omega) hfit0 hm2G fun m3 hm3 => ?_)
          fsimp [wpU]; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine objs_ctor_get hnd hdom hpayWf hmR (hLiftR hm3) hcA (idx := 0#32) (by simp)
            (msPair_push1_step (top := top - 1#64 + 1#64) (x := f) (by simp [htop1]) ht1Lt60
              htl1 (by simp only [List.length_append, List.length_singleton]; exact htot1) hm3
              fun m4 hm4 => by
                fsimp [wpU]; exact mkPush2 haL hfL (by simp [lkExprSize]; omega) hm4)
        | lam nm ty b bi | forallE nm ty b bi =>
          dsimp only [lkExprTag]; rcases hcurL with ⟨np, tp, bp, hcB, _, htL, hbL⟩
          refine jnz_np (by decide) (wp_fwd_join_a fun J1 hJ1 =>
            wp_join_state0 (α := Unit) (fun _ m' => m' = m2) (fun _ _ m' hm' => ?_)
              (fun _ hJb => by
                fsimp [wpU]
                first | exact jnz_p rfl (hJb () m2 rfl)
                      | exact jnz_np (by decide) (jnz_p rfl (hJb () m2 rfl))))
          subst hm'; dsimp only [Blocks.get]
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine objs_ctor_get hnd hdom hpayWf hmR (hLiftR hm2G) hcB (idx := 2#32) (by simp)
            (msPair_push1_add_step (pb := want) (x := b) htopSub.symm htLt60 (by omega) hfit0 hm2G
              fun m3 hm3 => ?_)
          fsimp [wpU]; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine objs_ctor_get hnd hdom hpayWf hmR (hLiftR hm3) hcB (idx := 1#32) (by simp)
            (msPair_push1_step (top := top - 1#64 + 1#64) (x := ty) (by simp [htop1]) ht1Lt60
              htl1 (by simp only [List.length_append, List.length_singleton]; exact htot1) hm3
              fun m4 hm4 => by
                fsimp [wpU]; exact hJ1 _ m4 (mkPush2 hbL htL (by simp [lkExprSize]; omega) hm4))
        | letE nm ty val b nd =>
          dsimp only [lkExprTag]; rcases hcurL with ⟨np, tp, vp, bp, hcL, _, htL, hvL, hbL⟩
          refine jnz_np (by decide) (wp_fwd_join_a fun J1 hJ1 =>
            wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _ _ => ?_)
          fsimp [wpU]
          refine jnz_np (by decide) (jnz_np (by decide) (wp_fwd_join_a fun J2' hJ2' => ?_))
          fsimp [wpU]; refine jnz_p rfl ?_
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine objs_ctor_get hnd hdom hpayWf hmR (hLiftR hm2G) hcL (idx := 3#32) (by simp)
            (msPair_push1_add_step (pb := want) (x := b) htopSub.symm htLt60 (by omega) hfit0 hm2G
              fun m3 hm3 => ?_)
          fsimp [wpU]; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine objs_ctor_get hnd hdom hpayWf hmR (hLiftR hm3) hcL (idx := 2#32) (by simp)
            (msPair_push1_step (top := top - 1#64 + 1#64) (x := val) (by simp [htop1]) ht1Lt60
              htl1 (by simp only [List.length_append, List.length_singleton]; exact htot1) hm3
              fun m4 hm4 => ?_)
          fsimp [wpU]; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine objs_ctor_get hnd hdom hpayWf hmR (hLiftR hm4) hcL (idx := 1#32) (by simp)
            (msPair_push1_step (top := top - 1#64 + 1#64 + 1#64) (x := ty) (by simp [htop2])
              (by have := hwf2.capLe; rw [htop2]; omega) (by simp [List.length_drop]; omega)
              (by have := hwf2.totLen; have := hwf2.stkFit; simp [List.length_drop]; omega)
              hm4 fun m5 hm5 => by
                fsimp [wpU]
                exact hJ2' _ m5 (hJ1 _ m5 (mkPush (top' := top - 1#64 + 1#64 + 1#64 + 1#64)
                  (ch := [(bp, want + 1#64, b), (vp, want, val), (tp, want, ty)])
                  (tl' := ((tail'.drop 16).drop 16).drop 16)
                  (by simp only [msExprWorkSize, lkExprSize]; omega) (by rw [htop3']; rfl)
                  (by rw [htop3']; omega) (by have := hwf2.totLen; simp [List.length_drop]; omega)
                  (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
                  (by rwa [List.append_assoc, List.append_assoc] at hm5))))
        | mdata md e' =>
          dsimp only [lkExprTag]; rcases hcurL with ⟨mp, ep', hcM, _, heL⟩
          refine jnz_np (by decide) (wp_fwd_join_a fun J1 hJ1 =>
            wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _ _ => ?_)
          fsimp [wpU]
          refine jnz_np (by decide) (jnz_np (by decide) (wp_fwd_join_a fun J2' hJ2' => ?_))
          fsimp [wpU]; refine jnz_np (by decide) (wp_fwd_join_a fun J3' hJ3' => ?_)
          fsimp [wpU]; refine jnz_p rfl ?_
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine objs_ctor_get hnd hdom hpayWf hmR (hLiftR hm2G) hcM (idx := 1#32) (by simp)
            (msPair_push1_step (x := e') htopSub.symm htLt60 (by omega) hfit0 hm2G fun m3 hm3 => by
              fsimp [wpU]; exact hJ3' _ m3 (hJ2' _ m3 (hJ1 _ m3
                (mkPush1 heL (by simp [lkExprSize]) hm3))))
        | proj sn pi e' =>
          dsimp only [lkExprTag]; rcases hcurL with ⟨sp, ip, ep', hcP, _, _, heL⟩
          refine jnz_np (by decide) (wp_fwd_join_a fun J1 hJ1 =>
            wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _ _ => ?_)
          fsimp [wpU]
          refine jnz_np (by decide) (jnz_np (by decide) (wp_fwd_join_a fun J2' hJ2' => ?_))
          fsimp [wpU]; refine jnz_np (by decide) (wp_fwd_join_a fun J3' hJ3' => ?_)
          fsimp [wpU]; refine jnz_np (by decide) (wp_fwd_join_a fun J4' hJ4' => ?_)
          fsimp [wpU]; refine jnz_p rfl ?_
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine objs_ctor_get hnd hdom hpayWf hmR (hLiftR hm2G) hcP (idx := 2#32) (by simp)
            (msPair_push1_step (x := e') htopSub.symm htLt60 (by omega) hfit0 hm2G fun m3 hm3 => by
              fsimp [wpU]; exact hJ4' _ m3 (hJ3' _ m3 (hJ2' _ m3 (hJ1 _ m3
                (mkPush1 heL (by simp [lkExprSize]) hm3)))))
      · intro _ hJre
        exact msPair_stk_grow_wp hRealloc hwfJ hm1 mkBrk hJre
    · apply wp_call_of_spec; apply hUnsh; dsimp only [vals, Arg.val]
      refine objs_expr_unsh hnd hdom hpayWf hmR hmL_R hcurL fun unsh hunsh => ?_; fsimp [wpU]
      rcases hunsh with rfl | rfl
      · refine jnz_p rfl ?_
        apply wp_call_of_spec; apply hPsetIns; dsimp only [vals, Arg.val]
        refine msPsetBuf_insert_step hwf1.pbWf (R := bytes stk (msPairBs stInit tail1) ⋆ Eq mR)
          (by fperm hmL_norm) fun r regs1 pb1 m1 hgeom1 hpb1Wf hm1 hres => ?_
        have hwf01 := hwf1.upd (SameRegionsGeom.trans hwf1.geom hgeom1) hpb1Wf
        fsimp [wpU]
        rcases hres with rfl | rfl | rfl
        · exact jnz_p rfl (mkBrk 0#32 1#32 hwf01 (Or.inl (by decide)) (by fperm hm1))
        · exact jnz_np (by decide) (jnz_p rfl
            (ih (cap, stk, top - 1#64, regs1, stkCap, pb1, stInit, tail1) m1 hmeasDrop
              ⟨hwf01, hstInitL⟩ (by rw [sep_emp]; fperm hm1)))
        · exact jnz_np (by decide) (jnz_np (by decide)
            (hJ2 (regs1, pb1) m1 ⟨hwf01, by fperm hm1⟩))
      · exact jnz_np (by decide) (hJ2 (regs, pb) mL ⟨hwf1, hmL_norm⟩)
  · intro _ _ _ hL
    exact hL (32#64, raw, 1#64, regs2, stkCap0, pb0, [(ep, idx, e0)], bs0.drop 16) m5
      ⟨⟨SameRegionsGeom.trans hgeom1 hgeom2, hstk0, hnePS, hliveStk0, hpb0Wf, rfl, by decide,
          by decide, by decide, hstk512, by simp [List.length_drop, hbs0Len]; omega, hstkFit⟩,
        fun x hx => by simp at hx; subst hx; exact he0⟩
      (by rw [sep_emp]; exact hm5'')

/-! ## 4. `lk_expr_abstract` Exact-RC `LkTwoZoneExtInv` WP (`lk_expr_abstract_rc_wp`) -/

/-- Exact-RC WP spec of `lk_expr_abstract(rt, pool, e, n, subst)` on `LkTwoZoneExtInv` +
`LkAlgRcState`, preserving fixed `M` and `H ⊆_heap H'` unconditionally (including OOM)! -/
@[expose] def lkExprAbstractRcSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, ep, n, subst, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (e : LkExpr)
      (substExprs : List LkExpr) (substPtrs : List (BitVec 64)) (F : Mem 64 → Prop),
      LkExtFramed ext (array64 subst substPtrs ⋆ F) ∧ LkAlgRcState M H R ∧
      LiveExprIn H ep e ∧ LkExprListLiveBvr H substExprs substPtrs ∧
      substExprs.length = n.toNat ∧ 8 * substPtrs.length < 2 ^ 64 ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 subst substPtrs ⋆ F) m ∧
      ∀ r H' m', H ⊆_heap H' →
        LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ array64 subst substPtrs ⋆ F) m' →
        (r ≠ 0#64 → LiveExprIn H' r (e.abstractPure 0 substExprs)) → Q (r, ()) m'

theorem lkExprAbstractRcSpec_xfree : lkExprAbstractRcSpec.XFree := by xfree

theorem lkExprAbstractRcSpec_mono : SpecMono lkExprAbstractRcSpec := by
  rintro ⟨rt, pool, ep, n, subst, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, R, ext, e, ss, ps, F, hFr, hSt, he, hsub, hlen, hfit, hm, hQ⟩ himp
  exact ⟨M, H, R, ext, e, ss, ps, F, hFr, hSt, he, hsub, hlen, hfit, hm,
    fun r H' m' hle hSt' hm' hr => himp _ _ (hQ r H' m' hle hSt' hm' hr)⟩

end

/-! ### Private `lk_expr_abstract` Pure & Exact-RC DFS Helpers -/

private theorem lkAbstractScan_drop_cons (off n : Nat) (e : LkExpr) (ss : List LkExpr)
    {j : Nat} (hj : j < ss.length) :
    lkAbstractScan off n e (ss.drop j) j =
      match lkAbstractScan off n e (ss.drop (j + 1)) (j + 1) with
      | some idx => some idx
      | none =>
        match e, ss[j] with
        | .fvar n1, .fvar n2 => if n1 == n2 then some (off + n - j - 1) else none
        | .mvar n1, .mvar n2 => if n1 == n2 then some (off + n - j - 1) else none
        | _, _ => none := by
  rw [List.drop_eq_getElem_cons hj]; rfl

private theorem lkAbsPure_ctors (ss : List LkExpr) (hne : ss ≠ []) (off : Nat) :
    (∀ fn a, (LkExpr.app fn a).abstractPure off ss =
      .app (fn.abstractPure off ss) (a.abstractPure off ss)) ∧
    (∀ nm t b bi, (LkExpr.lam nm t b bi).abstractPure off ss =
      .lam nm (t.abstractPure off ss) (b.abstractPure (off + 1) ss) bi) ∧
    (∀ nm t b bi, (LkExpr.forallE nm t b bi).abstractPure off ss =
      .forallE nm (t.abstractPure off ss) (b.abstractPure (off + 1) ss) bi) ∧
    (∀ nm t v b nd, (LkExpr.letE nm t v b nd).abstractPure off ss =
      .letE nm (t.abstractPure off ss) (v.abstractPure off ss) (b.abstractPure (off + 1) ss) nd) ∧
    (∀ md e', (LkExpr.mdata md e').abstractPure off ss = .mdata md (e'.abstractPure off ss)) ∧
    (∀ sn i e', (LkExpr.proj sn i e').abstractPure off ss =
      .proj sn i (e'.abstractPure off ss)) := by
  have hem : ss.isEmpty = false := by cases ss with | nil => exact absurd rfl hne | cons _ _ => rfl
  refine ⟨fun _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ _ => ?_,
    fun _ _ => ?_, fun _ _ _ => ?_⟩ <;> simp [LkExpr.abstractPure, hem]

private theorem lkMDataDepth_abs_le (ss : List LkExpr) :
    ∀ off u, lkMDataDepth (u.abstractPure off ss) ≤ lkMDataDepth u + 0 := by
  intro off u; simp only [Nat.add_zero]
  by_cases hem : ss.isEmpty = true
  · unfold LkExpr.abstractPure; rw [ite_eq_left hem]; exact Nat.le_refl _
  · induction u generalizing off with
    | mdata md c ih =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]
      simp only [lkMDataDepth]; exact Nat.add_le_add_right (ih off) 1
    | fvar _ | mvar _ =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]
      dsimp only; split <;> exact Nat.zero_le _
    | _ => unfold LkExpr.abstractPure; rw [ite_eq_right hem]; exact Nat.zero_le _

private theorem tz_expr_hasFVar_ok {M : Nat} {rt p : BitVec 64} {e : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgRcState M H R) (he : LiveExprIn H p e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if e.structHasFVar then 1#32 else 0#32, ()) m) :
    lkExprHasFVarSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨hdr, R0, hmem⟩ := lkLiveHeapInv_extract_expr_data hinv he
  have hinvD := (lkExpr_data_invariant e (liveExprIn_bvarBounded he)).2.1
  refine ⟨hdr, e.data, R0, hmem, ?_⟩; dsimp only; rw [hinvD]; exact hQ

private theorem tz_expr_hasEMVar_ok {M : Nat} {rt p : BitVec 64} {e : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgRcState M H R) (he : LiveExprIn H p e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if e.structHasExprMVar then 1#32 else 0#32, ()) m) :
    lkExprHasExprMVarSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨hdr, R0, hmem⟩ := lkLiveHeapInv_extract_expr_data hinv he
  have hinvD := (lkExpr_data_invariant e (liveExprIn_bvarBounded he)).2.2.1
  refine ⟨hdr, e.data, R0, hmem, ?_⟩; dsimp only; rw [hinvD]; exact hQ

private theorem lkExprListLiveBvr_len {H : LkHeapMap} :
    ∀ {ss : List LkExpr} {ps : List (BitVec 64)}, LkExprListLiveBvr H ss ps → ss.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (lkExprListLiveBvr_len h)

private theorem lkExprListLiveBvr_get {H : LkHeapMap} :
    ∀ {ss : List LkExpr} {ps : List (BitVec 64)} {i : Nat},
      LkExprListLiveBvr H ss ps → (hs : i < ss.length) → (hp : i < ps.length) →
      LiveExprIn H (ps[i]'hp) (ss[i]'hs)
  | _ :: _, _ :: _, 0, ⟨h0, _⟩, _, _ => h0
  | _ :: _, _ :: _, _ + 1, ⟨_, hr⟩, hs, hp =>
    lkExprListLiveBvr_get hr (Nat.lt_of_succ_lt_succ hs) (Nat.lt_of_succ_lt_succ hp)

private theorem lkExprListLiveBvr_mono {H H' : LkHeapMap} (hle : H ⊆_heap H') :
    ∀ {ss : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H ss ps → LkExprListLiveBvr H' ss ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, hr⟩ => ⟨liveExprIn_mono hle h1, lkExprListLiveBvr_mono hle hr⟩

private theorem dfsFramesWords_len_a (frames : List LkRcDfsFrame) :
    (dfsFramesWords frames).length = 5 * frames.length := by
  induction frames with
  | nil => rfl
  | cons _ _ ih =>
    simp only [dfsFramesWords, List.flatMap_cons, List.length_append, List.length_cons,
      LkRcDfsFrame.words, List.length_nil] at ih ⊢; omega

private def absLoopRoot (rt pool e0p n subst craw sraw : BitVec 64) : E64d :=
  lk_expr_abstract_body Val Cont (rt, pool, e0p, n, subst, ())
  |> kGrpED (ts := []) (fun _ _ => True) |> kFD
  |> kGrpB0D (ts := []) (fun _ _ => True) ()
  |> kCallD (bs := [i64]) (craw, ()) |> kFD |> kCallD (bs := []) ()
  |> kLetD (ts := [i64]) (1280#64, ()) |> kCallD (bs := [i64]) (sraw, ()) |> kFD

private def absLeafScanExpr (rt pool n subst craw : BitVec 64)
    (B L Jc : Cont DfsLoopTs) (Jd3 : Cont DfsDescTs)
    (tag : BitVec 32) (st : Tup Val DfsLoopTs) : E64d :=
  absLoopRoot rt pool 0#64 n subst craw 0#64 |> kGrpED B |> kGrpB0D L st
  |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD |> kGrpED Jc
  |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD |> kGrpED (ts := DfsDescTs) (fun _ _ => True)
  |> kGrpB0D (ts := []) (fun _ _ => True) ()
  |> kGrpB0D (ts := [i64]) (fun _ _ => True) (0#64, ())
  |> kGrpED (ts := DfsDescTs) (fun _ _ => True) |> kFD
  |> kCallD (bs := [i32]) (tag, ()) |> kGrpED Jd3
  |> kGrpB0D (ts := []) (fun _ _ => True) ()

private theorem abs_leaf_scan_wp {Γ : Env}
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNameEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarExtSpec)
    {M : Nat} {rt pool n subst craw : BitVec 64} {crawCap : Nat}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap}
    {e0 : LkExpr} {ss : List LkExpr} {ps : List (BitVec 64)} {F : Mem 64 → Prop}
    {B L Jc : Cont DfsLoopTs} {Jd3 : Cont DfsDescTs}
    {stL : LkRcDfsSt craw} {curNm : LkName} {ml : Mem 64} {Q : Post [i64]} {X : XPost}
    (hsubR : LkExprListLiveBvr H0 ss ps) (hnLen : ss.length = n.toNat)
    (hfit8 : 8 * ps.length < 2 ^ 64) (hsubNe : ss ≠ [])
    (hinvL : LkRcDfsLoopInv M H0 R0 ext0 crawCap e0 (fun off u => u.abstractPure off ss) stL)
    (hoom0 : stL.oom = 0#32) (hhr0 : stL.hasRes = 0#32)
    (hoffEq : stL.off.toNat = stL.topOff) (hcurH : LiveExprIn stL.H stL.cur stL.topE)
    (hml_w : (LkTwoZoneExtInv rt stL.H LkPersistMap.empty stL.ext ⋆
      (stL.cb.mem ⋆ bytes stL.stk (bytes64 (dfsFramesWords stL.frames.reverse) ++ stL.tail) ⋆
        (region (craw + 408#64) (crawCap - 408) ⋆ (array64 subst ps ⋆ F)))) ml)
    (hJd3' : DfsDescContOk M H0 R0 ext0 crawCap e0 (fun off u => u.abstractPure off ss) rt
      (region (craw + 408#64) (crawCap - 408) ⋆ (array64 subst ps ⋆ F)) stL Jd3)
    (hleaf : (stL.topE = .fvar curNm ∧ lkExprTag stL.topE = 1#32) ∨
      (stL.topE = .mvar curNm ∧ lkExprTag stL.topE = 2#32)) :
    wp Γ Q X (absLeafScanExpr rt pool n subst craw B L Jc Jd3
      (lkExprTag stL.topE) stL.proj) ml := by
  let f : Nat → LkExpr → LkExpr := fun off u => u.abstractPure off ss
  let Fa := array64 subst ps ⋆ F
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ Fa
  dsimp only [absLeafScanExpr, absLoopRoot, kFD, kLetD, kCallD, kJnzTD, kJnzED,
    kGrpB0D, kGrpED, lk_expr_abstract_body, Blocks.get, LkRcDfsSt.proj]
  obtain ⟨_, hfrs, _, _⟩ := hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0
  have hcurNmC : ∃ nmP, LiveNameIn stL.H nmP curNm ∧
      ∃ sc, LkTwoZoneCtor stL.H LkPersistMap.empty stL.cur
        (lkExprTag stL.topE).toNat [nmP] sc := by
    rcases hleaf with ⟨he, ht⟩ | ⟨he, ht⟩ <;> rw [he] at hcurH <;>
      rcases hcurH with ⟨nmP, hc, hnm⟩
    · exact ⟨nmP, hnm, _, by rw [ht]; exact hc⟩
    · exact ⟨nmP, hnm, _, by rw [ht]; exact hc⟩
  obtain ⟨nmP, hnmP, _, hcLeaf⟩ := hcurNmC
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine tz_ctor_get_ok hinvL.2.1 hcLeaf (idx := 0#32) (by simp) hml_w ?_
  dsimp only [List.getElem_cons_zero]
  have hsubH := lkExprListLiveBvr_mono hinvL.1.1 hsubR
  have hpsLen : ss.length = ps.length := lkExprListLiveBvr_len hsubH
  let Rcur := dfsTotalRc R0 stL.cb stL.frames stL.oom stL.hasRes stL.res
  let sc := lkAbstractScan stL.off.toNat ss.length stL.topE
  have habsLeaf : f stL.topOff stL.topE =
      match sc ss 0 with | some idx => .bvar idx | none => stL.topE := by
    dsimp only [f, sc]; rw [← hoffEq]
    have hem : ss.isEmpty = false := by
      cases ss with | nil => exact absurd rfl hsubNe | cons _ _ => rfl
    rcases hleaf with ⟨he, _⟩ | ⟨he, _⟩ <;>
      (rw [he]; simp only [LkExpr.abstractPure, hem, Bool.false_eq_true,
        ↓reduceIte]; rfl)
  let Fl := stL.cb.mem ⋆
    bytes stL.stk (bytes64 (dfsFramesWords stL.frames.reverse) ++ stL.tail) ⋆ F1
  refine wp_while_record (ts := [i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 32 × LkHeapMap)
    (fun s => (s.1, s.2.1, s.2.2.1, ()))
    (fun s => if s.2.2.1 = 0#32 then s.2.1.toNat + 1 else 0)
    (fun ⟨r, j, fd, Hc⟩ => j.toNat ≤ ss.length ∧ LkHeapPin stL.H Hc ∧
      ((fd = 0#32 ∧ Hc = stL.H ∧ sc (ss.drop j.toNat) j.toNat = none) ∨
       (fd = 1#32 ∧
         LkAlgRcState M Hc (if r = 0#64 then Rcur else rcAdd1 Rcur r) ∧
         ∃ idx, sc ss 0 = some idx ∧
           (r = 0#64 ∨ LiveExprIn Hc r (.bvar idx)))))
    (fun ⟨_, _, _, Hc⟩ => LkTwoZoneExtInv rt Hc LkPersistMap.empty stL.ext) Fl
    (fun _L hL => hL (stL.res, n, 0#32, stL.H) ml
      ⟨by omega, lkHeapPin_refl stL.H,
       Or.inl ⟨rfl, rfl, by rw [← hnLen, List.drop_length]; rfl⟩⟩
      hml_w)
    fun _L ⟨r, j, fd, Hc⟩ m1 ⟨hjLe, hPinC, hstC⟩ hm1 ihS => ?_
  dsimp only [Blocks.get] at hjLe hPinC hstC hm1 ihS ⊢
  refine wp_join_state0 (α := Unit)
    (fun _ m' => m' = m1 ∧ (j = 0#64 ∨ fd ≠ 0#32)) ?_ (fun Jex hJex => ?_)
  · rintro _ _ m1' ⟨hmEq, hexit⟩
    have hm1' : (LkTwoZoneExtInv rt Hc LkPersistMap.empty stL.ext ⋆ Fl) m1' :=
      hmEq ▸ hm1
    refine wp_fwd_join_a fun Jp hJp => ?_; fsimp [wpU]
    rcases hstC with ⟨rfl, rfl, hnone⟩ | ⟨rfl, hStC, idx, hsome, hresB⟩
    · have hnone0 : sc ss 0 = none := by
        rcases hexit with rfl | hne
        · simpa using hnone
        · exact absurd rfl hne
      refine jnz_p rfl ?_
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine lkAlgRc_inc hinvL.2.1 (liveExprIn_liveObjAt hcurH) hm1'
        fun m2 hle2 hSt2 hm2 => ?_
      have hRc1 : rcAdd1 Rcur stL.cur =
          dfsTotalRc R0 stL.cb stL.frames stL.oom 1#32 stL.cur := by
        funext q; dsimp only [Rcur]; unfold dfsTotalRc
        simp only [hoom0, hhr0, show (0#32 : BitVec 32) ≠ 1#32 by decide,
          and_false, and_true, ↓reduceIte, rcAdd1, rcUnit]; omega
      have hPin2 := lkHeapPin_incAtN stL.cur hinvL.1
      have hcb2 : lkRepCacheWfOn stL.cb stL.ext (stL.H.incAtN stL.cur 1) f := by
        rcases hinvL.2.2.2.2.2.2.1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
        exact ⟨a1, a2, a3, a4, a5, a6, a7, fun ent hE hk =>
          let ⟨e, hK, hV⟩ := a8 ent hE hk
          ⟨e, liveExprIn_mono hle2 hK, liveExprIn_mono hle2 hV⟩⟩
      have hfrs2 := dfsFramesOk_mono (Rbase := fun _ => 0)
        (hle2.to_on.anti fun _ _ => trivial) hfrs
      exact hJp (1#32, stL.cur, stL.oom, ()) m2 (by
        dsimp only [wp, vals, Arg.val]
        let stN : LkRcDfsSt craw :=
          { stL with hasRes := 1#32, res := stL.cur,
                     H := stL.H.incAtN stL.cur 1 }
        exact hJd3' stN m2
          (by dsimp only [stN, LkRcDfsSt.meas]; rw [hoom0, hhr0]
              simp only [↓reduceIte]
              rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
              have hpos : 0 < lkExprDfsWork stL.topE := by
                cases stL.topE <;> simp [lkExprDfsWork] <;> omega
              omega)
          ⟨hPin2, hRc1 ▸ hSt2, hinvL.2.2.1, hinvL.2.2.2.1, hinvL.2.2.2.2.1,
            hinvL.2.2.2.2.2.1, hcb2, hinvL.2.2.2.2.2.2.2.1,
            hinvL.2.2.2.2.2.2.2.2.1, hinvL.2.2.2.2.2.2.2.2.2.1,
            hinvL.2.2.2.2.2.2.2.2.2.2.1, hinvL.2.2.2.2.2.2.2.2.2.2.2.1,
            hinvL.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Or.inl hoom0,
            hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun _ =>
              ⟨Or.inr rfl, hfrs2, (fun h => by cases h),
               (fun _ => by
                 change LiveExprIn _ _ (f stL.topOff stL.topE)
                 rw [habsLeaf, hnone0]; exact liveExprIn_mono hle2 hcurH)⟩⟩
          (by unfold LkRcDfsLoopMem; dsimp only [Fl] at hm2; fperm hm2) rfl)
    · refine jnz_np (by decide) (wp_fwd_join_a fun Jf hJf => ?_); fsimp [wpU]
      have hPin01 := lkHeapPin_trans hinvL.1 hPinC
      have hcb' : lkRepCacheWfOn stL.cb stL.ext Hc f := by
        rcases hinvL.2.2.2.2.2.2.1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
        exact ⟨a1, a2, a3, a4, a5, a6, a7, fun ent hE hk =>
          let ⟨e, hK, hV⟩ := a8 ent hE hk
          ⟨e, liveExprIn_mono hPinC.1 hK, liveExprIn_mono hPinC.1 hV⟩⟩
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0] at hStC
        have hRcO : Rcur =
            dfsTotalRc R0 stL.cb stL.frames 1#32 stL.hasRes r := by
          funext q; dsimp only [Rcur]; unfold dfsTotalRc
          simp only [hhr0, show (0#32 : BitVec 32) ≠ 1#32 by decide,
            show (1#32 : BitVec 32) ≠ 0#32 by decide, and_false, ↓reduceIte]
        exact jnz_p hr0 (hJf _ m1' (by
          dsimp only [wp, vals, Arg.val]
          exact hJp _ m1' (by
            dsimp only [wp, vals, Arg.val]
            exact hJd3' { stL with res := r, oom := 1#32, H := Hc } m1'
              (by dsimp only [LkRcDfsSt.meas]; rw [hoom0, hhr0]; simp)
              ⟨hPin01, hRcO ▸ hStC, hinvL.2.2.1, hinvL.2.2.2.1, hinvL.2.2.2.2.1,
                hinvL.2.2.2.2.2.1, hcb', hinvL.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.1, hinvL.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.1, hinvL.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Or.inr rfl,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun h => by cases h⟩
              (by unfold LkRcDfsLoopMem; dsimp only [Fl] at hm1'; fperm hm1')
              rfl)))
      · rw [ite_eq_right hr0] at hStC
        have hbvrH : LiveExprIn Hc r (.bvar idx) := hresB.resolve_left hr0
        have hRc1 : rcAdd1 Rcur r =
            dfsTotalRc R0 stL.cb stL.frames stL.oom 1#32 r := by
          funext q; dsimp only [Rcur]; unfold dfsTotalRc
          simp only [hoom0, hhr0, show (0#32 : BitVec 32) ≠ 1#32 by decide,
            and_false, and_true, ↓reduceIte, rcAdd1, rcUnit]; omega
        have hfrs' := dfsFramesOk_mono (Rbase := fun _ => 0)
          (hPinC.1.to_on.anti fun _ _ => trivial) hfrs
        exact jnz_np hr0 (hJf _ m1' (by
          dsimp only [wp, vals, Arg.val]
          exact hJp _ m1' (by
            dsimp only [wp, vals, Arg.val]
            exact hJd3' { stL with hasRes := 1#32, res := r, H := Hc } m1'
              (by dsimp only [LkRcDfsSt.meas]; rw [hoom0, hhr0]
                  simp only [↓reduceIte]
                  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
                  have hpos : 0 < lkExprDfsWork stL.topE := by
                    cases stL.topE <;> simp [lkExprDfsWork] <;> omega
                  omega)
              ⟨hPin01, hRc1 ▸ hStC, hinvL.2.2.1, hinvL.2.2.2.1, hinvL.2.2.2.2.1,
                hinvL.2.2.2.2.2.1, hcb', hinvL.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.1, hinvL.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.1, hinvL.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Or.inl hoom0,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun _ =>
                  ⟨Or.inr rfl, hfrs', (fun h => by cases h),
                   (fun _ => by
                     change LiveExprIn _ _ (f stL.topOff stL.topE)
                     rw [habsLeaf, hsome]; exact hbvrH)⟩⟩
              (by unfold LkRcDfsLoopMem; dsimp only [Fl] at hm1'; fperm hm1')
              rfl)))
  · by_cases hj0 : j = 0#64
    · subst hj0; fsimp [wpU]
      exact jnz_f (by decide) (hJex () m1 ⟨rfl, Or.inl rfl⟩)
    · have hjPos : 0 < j.toNat :=
        Nat.pos_of_ne_zero fun h => hj0 (BitVec.eq_of_toNat_eq h)
      have hgt : (0#64 : BitVec 64).ult j = true := by simp [BitVec.ult, hjPos]
      rcases hstC with ⟨rfl, rfl, hnone⟩ | ⟨rfl, _⟩
      · have hj1Nat : (j - 1#64).toNat = j.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            change 1 ≤ j.toNat; omega))]; rfl
        have hj1Lt : (j - 1#64).toNat < ss.length := by omega
        have hld : loadVal m1 i64 (subst + (j - 1#64) * 8#64) =
            some (ps[(j - 1#64).toNat]'(by omega)) := by
          rw [bv64_mul8_d]
          exact loadVal_array64_at_d (p := subst) (xs := ps)
            (i := (j - 1#64).toNat) (by omega) hfit8
            (by dsimp only [Fl, F1, Fa] at hm1; fperm hm1)
        have hsjL := lkExprListLiveBvr_get hsubH hj1Lt (by omega)
        fsimp [wpU]
        refine jnz_t hgt (jnz_p rfl ⟨_, hld, ?_⟩)
        refine wp_join_state (ts := [i64, i32])
          (α := BitVec 64 × BitVec 32 × LkHeapMap)
          (fun p => (p.1, p.2.1, ()))
          (fun ⟨r', fd', H'⟩ m2 => LkHeapPin stL.H H' ∧
            ((fd' = 0#32 ∧ H' = stL.H ∧
              sc (ss.drop (j - 1#64).toNat) (j - 1#64).toNat = none) ∨
             (fd' = 1#32 ∧
               LkAlgRcState M H' (if r' = 0#64 then Rcur else rcAdd1 Rcur r') ∧
               ∃ idx, sc ss 0 = some idx ∧
                 (r' = 0#64 ∨ LiveExprIn H' r' (.bvar idx)))) ∧
            (LkTwoZoneExtInv rt H' LkPersistMap.empty stL.ext ⋆ Fl) m2)
          (fun _ ⟨r', fd', H'⟩ m2 ⟨hP', hS', hm2⟩ =>
            ihS (r', j - 1#64, fd', H') m2
              (by dsimp only; rw [hj1Nat]
                  by_cases hf : fd' = 0#32 <;> simp [hf] <;> omega)
              ⟨by rw [hj1Nat]; omega, hP', hS'⟩ hm2) fun Ji hJi => ?_
        have hnone' : lkAbstractScan stL.off.toNat ss.length stL.topE
            (ss.drop ((j - 1#64).toNat + 1)) ((j - 1#64).toNat + 1) = none := by
          dsimp only [sc] at hnone
          rwa [show (j - 1#64).toNat + 1 = j.toNat by omega]
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine tz_expr_tag_ok hinvL.2.1 hsjL hm1 ?_; fsimp [wpU]
        by_cases htgEq : lkExprTag (ss[(j - 1#64).toNat]'hj1Lt) =
            lkExprTag stL.topE
        · refine jnz_p htgEq ?_
          have hsjNm : ∃ sNm sNmP,
              ((stL.topE = .fvar curNm ∧
                  ss[(j - 1#64).toNat]'hj1Lt = .fvar sNm) ∨
               (stL.topE = .mvar curNm ∧
                  ss[(j - 1#64).toNat]'hj1Lt = .mvar sNm)) ∧
              LiveNameIn stL.H sNmP sNm ∧
              ∃ scS, LkTwoZoneCtor stL.H LkPersistMap.empty
                (ps[(j - 1#64).toNat]'(by omega))
                (lkExprTag stL.topE).toNat [sNmP] scS := by
            rcases hleaf with ⟨hce, hte⟩ | ⟨hce, hte⟩ <;> rw [hte] at htgEq
            · cases hsj : ss[(j - 1#64).toNat]'hj1Lt <;>
                simp only [hsj, lkExprTag] at htgEq
              all_goals try (exact absurd htgEq (by decide))
              rw [hsj] at hsjL; rcases hsjL with ⟨sNmP, hcS, hsnm⟩
              exact ⟨_, sNmP, Or.inl ⟨hce, rfl⟩, hsnm, _,
                by rw [hte]; exact hcS⟩
            · cases hsj : ss[(j - 1#64).toNat]'hj1Lt <;>
                simp only [hsj, lkExprTag] at htgEq
              all_goals try (exact absurd htgEq (by decide))
              rw [hsj] at hsjL; rcases hsjL with ⟨sNmP, hcS, hsnm⟩
              exact ⟨_, sNmP, Or.inr ⟨hce, rfl⟩, hsnm, _,
                by rw [hte]; exact hcS⟩
          obtain ⟨sNm, sNmP, hpair, hsNmL, _, hcS⟩ := hsjNm
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine tz_ctor_get_ok hinvL.2.1 hcS (idx := 0#32) (by simp) hm1 ?_
          dsimp only [List.getElem_cons_zero]
          have hLH := lkTwoZoneExt_to_liveHeapInv hm1 hinvL.2.1.2.2.2.2.2.1
          have hmpz31 : UnivTcDefEqDeltaWpBase.LkHeapMpzWf stL.H :=
            fun p o a s d ls c hp hpay => Nat.lt_trans
              (hinvL.2.1.2.2.2.2.1 p o a s d ls c hp hpay) (by decide)
          apply wp_call_of_spec; apply hNameEq; dsimp only [vals, Arg.val]
          refine ⟨sNm, curNm, liveNameIn_upNameAt hLH hmpz31 hsNmL,
            liveNameIn_upNameAt hLH hmpz31 hnmP, ?_⟩
          by_cases hnmEq : sNm = curNm
          · rw [ite_eq_left hnmEq]; fsimp [wpU]
            refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            have hidxEq : stL.off.toNat + ss.length - (j - 1#64).toNat - 1 =
                stL.off.toNat + (ss.length - (j - 1#64).toNat - 1) := by omega
            have hscDrop : sc (ss.drop (j - 1#64).toNat) (j - 1#64).toNat =
                some (stL.off.toNat + (ss.length - (j - 1#64).toNat - 1)) := by
              dsimp only [sc]
              rw [lkAbstractScan_drop_cons _ _ _ _ hj1Lt, hnone']
              rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (rw [h1, h2]; simp only [beq_iff_eq, hnmEq, ↓reduceIte, hidxEq])
            have hsc0 : sc ss 0 =
                some (stL.off.toNat + (ss.length - (j - 1#64).toNat - 1)) := by
              have haux : ∀ d, d ≤ (j - 1#64).toNat →
                  sc (ss.drop ((j - 1#64).toNat - d))
                    ((j - 1#64).toNat - d) =
                    some (stL.off.toNat +
                      (ss.length - (j - 1#64).toNat - 1)) := by
                intro d; induction d with
                | zero => intro _; simpa using hscDrop
                | succ d' ihD =>
                  intro hd
                  dsimp only [sc] at ihD ⊢
                  rw [lkAbstractScan_drop_cons _ _ _ _ (by omega),
                    show (j - 1#64).toNat - (d' + 1) + 1 =
                      (j - 1#64).toNat - d' by omega,
                    ihD (by omega)]
              simpa using haux (j - 1#64).toNat (Nat.le_refl _)
            have hdelta : (n - (j - 1#64) - 1#64).toNat =
                ss.length - (j - 1#64).toNat - 1 := by
              have h1 : (n - (j - 1#64)).toNat = n.toNat - (j - 1#64).toNat :=
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                change 1 ≤ (n - (j - 1#64)).toNat; rw [h1]; omega)), h1]
              change n.toNat - (j - 1#64).toNat - 1 = _; omega
            refine wp_join_state1 (t := i64)
              (α := BitVec 64 × LkHeapMap) Prod.fst
              (fun ⟨r', H'⟩ m2 => LkHeapPin stL.H H' ∧
                LkAlgRcState M H' (if r' = 0#64 then Rcur else rcAdd1 Rcur r') ∧
                (LkTwoZoneExtInv rt H' LkPersistMap.empty stL.ext ⋆ Fl) m2 ∧
                (r' = 0#64 ∨ LiveExprIn H' r'
                  (.bvar (stL.off.toNat + (ss.length - (j - 1#64).toNat - 1)))))
              (fun _ ⟨r', H'⟩ m2 ⟨hP', hS', hm2, hr'⟩ =>
                hJi (r', 1#32, H') m2
                  ⟨hP', Or.inr ⟨rfl, hS', _, hsc0, hr'⟩, hm2⟩) fun Jb hJb => ?_
            fsimp [wpU]
            by_cases hoffBig : (1048575#64 : BitVec 64).ule stL.off = true
            · exact jnz_t hoffBig (hJb (0#64, stL.H) m1
                ⟨lkHeapPin_refl _, by rw [ite_eq_left rfl]; exact hinvL.2.1,
                  hm1, Or.inl rfl⟩)
            · have hoffLt : stL.off.toNat < 1048575 := by
                have hf := Bool.eq_false_iff.mpr hoffBig
                unfold BitVec.ule at hf; simp at hf; exact hf
              refine jnz_f (Bool.eq_false_iff.mpr hoffBig) ?_
              have hsubMax : (1048575#64 - stL.off).toNat =
                  1048575 - stL.off.toNat := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                  change stL.off.toNat ≤ 1048575; omega))]; rfl
              by_cases hdelBig :
                  (1048575#64 - stL.off).ule (n - (j - 1#64) - 1#64) = true
              · exact jnz_t hdelBig (hJb (0#64, stL.H) m1
                  ⟨lkHeapPin_refl _, by rw [ite_eq_left rfl]; exact hinvL.2.1,
                    hm1, Or.inl rfl⟩)
              · have hdelLt : ss.length - (j - 1#64).toNat - 1 <
                    1048575 - stL.off.toNat := by
                  have hf := Bool.eq_false_iff.mpr hdelBig
                  unfold BitVec.ule at hf; rw [hsubMax, hdelta] at hf
                  exact Nat.lt_of_not_le fun h => by
                    rw [decide_eq_true h] at hf; cases hf
                refine jnz_f (Bool.eq_false_iff.mpr hdelBig) ?_
                apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val,
                  lkBoxSpec]
                let idxN := stL.off.toNat + (ss.length - (j - 1#64).toNat - 1)
                have hsumEq :
                    stL.off + (n - (j - (1 : BitVec 64)) - (1 : BitVec 64)) =
                      BitVec.ofNat 64 idxN := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                  change (stL.off.toNat + (n - (j - 1#64) - 1#64).toNat) %
                      2 ^ 64 = idxN % 2 ^ 64
                  rw [hdelta]
                rw [hsumEq]
                have hleSm : idxN ≤ lkMaxSmallNat := by
                  unfold lkMaxSmallNat; dsimp only [idxN]; omega
                apply wp_call_of_spec; apply hMkBVar; dsimp only [vals, Arg.val]
                exact lkAlgRc_expr_mk_bvar hinvL.2.1
                  (Or.inl (Or.inl ⟨hleSm, rfl⟩)) (isTaggedScalar_lkBox _) hm1
                  fun r' H' m2 hP' hS' hm2 hr' =>
                    hJb (r', H') m2 ⟨hP', hS', hm2,
                      if h0 : r' = 0#64 then Or.inl h0 else Or.inr (hr' h0)⟩
          · rw [ite_eq_right hnmEq]; fsimp [wpU]
            have hscNone : sc (ss.drop (j - 1#64).toNat) (j - 1#64).toNat =
                none := by
              dsimp only [sc]
              rw [lkAbstractScan_drop_cons _ _ _ _ hj1Lt, hnone']
              rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (rw [h1, h2]
                 simp only [beq_iff_eq, Ne.symm hnmEq, ↓reduceIte])
            exact ⟨fun h => absurd rfl h, fun _ =>
              hJi (r, 0#32, stL.H) m1
                ⟨lkHeapPin_refl _, Or.inl ⟨rfl, rfl, hscNone⟩, hm1⟩⟩
        · have hscNone : sc (ss.drop (j - 1#64).toNat) (j - 1#64).toNat =
              none := by
            dsimp only [sc]
            rw [lkAbstractScan_drop_cons _ _ _ _ hj1Lt, hnone']
            rcases hleaf with ⟨h1, h1t⟩ | ⟨h1, h1t⟩ <;>
              cases hsj : ss[(j - 1#64).toNat]'hj1Lt <;>
              simp [h1] <;>
              (rw [hsj, h1t] at htgEq; exact absurd rfl htgEq)
          exact jnz_np htgEq
            (hJi (r, 0#32, stL.H) m1
              ⟨lkHeapPin_refl _, Or.inl ⟨rfl, rfl, hscNone⟩, hm1⟩)
      · fsimp [wpU]
        exact jnz_t hgt (jnz_np (by decide)
          (hJex () m1 ⟨rfl, Or.inr (by decide)⟩))

public section

theorem lk_expr_abstract_rc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNameEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hHasFVar : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec)
    (hHasEMVar : Γ.Has "lk_expr_has_expr_mvar" lkExprHasExprMVarSpec)
    (hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec)
    (hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarExtSpec)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec)
    (hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
    (hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec)
    (hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec)
    (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec)
    (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32))
    (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32))
    (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec)
    (hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec)
    (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec) :
    ∀ xs m Q X, lkExprAbstractRcSpec xs m Q X → Func.wp Γ lk_expr_abstract.body xs m Q X := by
  have env : LkRcDfsEnv Γ := ⟨hRealloc, hFree, hBox, hTag, hInc, hDec, hGet, hBvr, hMkBVar,
    hUnsh, hRepLk, hRepIns, hRepDes, hUpdApp, hUpdLam, hUpdFor, hUpdLet, hUpdMd, hUpdProj⟩
  dsimp [lk_expr_abstract]; rintro ⟨rt, pool, e0p, n, subst, ⟨⟩⟩ m0 Q X
    ⟨M, H0, R0', ext0, e0, ss, ps, F, hFr0, hSt0', he0, hsubR, hnLen, hfit8, hm0, hQ0⟩
  obtain ⟨R0, hR0Le, hPinBase, hSt0, hPin0⟩ := lkPinBase_of_algRc hSt0'
  unfold Func.wp lk_expr_abstract_body
  let f : Nat → LkExpr → LkExpr := fun off u => u.abstractPure off ss
  let Fa := array64 subst ps ⋆ F
  have hMdBound : lkExprMaxSubMDataDepth e0 + 0 ≤ M := by
    simp only [Nat.add_zero]; exact liveExprIn_maxSubMDataDepth_le hSt0.2.2.1 he0
  have hQ0' : ∀ r H' m', LkHeapPin H0 H' →
      LkAlgRcState M H' (if r = 0#64 then R0 else rcAdd1 R0 r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ Fa) m' →
      (r ≠ 0#64 → LiveExprIn H' r (f 0 e0)) → Q (r, ()) m' := fun r H' m' hPin' hSt' hm' hr =>
    hQ0 r H' m' hPin'.1
      (lkAlgRcState_weaken_R (fun q => by by_cases h : r = 0#64 <;> simp [h, rcAdd1, hR0Le q]) hSt')
      (by dsimp only [Fa] at hm'; fperm hm') hr
  refine wp_join_state0 (α := Unit) (fun _ ml => m0 = ml ∧ f 0 e0 = e0) (fun _ _ _ ⟨hEq, hfeq⟩ => by
    subst hEq; apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine lkAlgRc_inc hSt0 (liveExprIn_liveObjAt he0) (by fperm hm0)
      fun m1 hle1 hSt1 hm1 => ?_
    have he0Ne := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he0).1
    exact hQ0' e0p _ m1 (lkHeapPin_incAtN e0p hPin0) (by rw [ite_eq_right he0Ne]; exact hSt1) hm1
      fun _ => by rw [hfeq]; exact liveExprIn_mono hle1 he0) fun Jsc hJsc => ?_
  fsimp [wpU]; by_cases hn0 : n = 0#64
  · refine jnz_p hn0 (hJsc () m0 ⟨rfl, ?_⟩)
    have hnil : ss = [] := List.eq_nil_of_length_eq_zero (by rw [hnLen, hn0]; rfl)
    exact abstractPure_shortCircuit e0 0 ss (Or.inr hnil)
  · have hsubNe : ss ≠ [] := fun h => by
      subst h; simp only [List.length_nil] at hnLen; exact hn0 (BitVec.eq_of_toNat_eq hnLen.symm)
    refine jnz_np hn0 ?_
    refine wp_join_state0 (α := Unit) (fun _ ml => m0 = ml) (fun _ _ _ hEq => ?_)
      (fun Jw hJw => by
        apply wp_call_of_spec; apply hHasFVar; dsimp only [vals, Arg.val]
        refine tz_expr_hasFVar_ok hSt0 he0 (by fperm hm0) ?_; fsimp [wpU]
        cases hfv : e0.structHasFVar with
        | true => exact jnz_np (by decide) (hJw () m0 rfl)
        | false =>
          refine jnz_p rfl ?_; apply wp_call_of_spec; apply hHasEMVar; dsimp only [vals, Arg.val]
          refine tz_expr_hasEMVar_ok hSt0 he0 (by fperm hm0) ?_; fsimp [wpU]
          cases hmv : e0.structHasExprMVar with
          | true => exact jnz_np (by decide) (hJw () m0 rfl)
          | false =>
            exact jnz_p rfl (hJsc () m0
              ⟨rfl, abstractPure_shortCircuit e0 0 ss (Or.inl ⟨hfv, hmv⟩)⟩))
    subst hEq
    apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
    refine lkTwoZoneExt_malloc_buf (F := Fa) (by fperm hm0) fun craw m1 hresC => ?_
    rcases hresC with ⟨rfl, hm1⟩ |
      ⟨crawCap, hcraw0, _, hcrawLe, _, _, _, hcrawFit, hcrawNone, _, hm1⟩
    · fsimp [wpU]
      exact jnz_p rfl (hQ0' 0#64 H0 m1 hPin0
        (by rw [ite_eq_left rfl]; exact hSt0) hm1 fun h => absurd rfl h)
    · fsimp [wpU]; refine jnz_np hcraw0 ?_
      have hcrawLe' : 408 ≤ crawCap := by simpa using hcrawLe
      have hcrawLt : crawCap < 2 ^ 64 := by omega
      rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcrawLe' (by omega)] at hm1
      let F1 := region (craw + 408#64) (crawCap - 408) ⋆ Fa
      apply wp_call_of_spec; apply hRepInit; dsimp only [vals, Arg.val]
      refine lkRepCacheBuf_rc_init (ext := ext0.insert craw crawCap) (H := H0) (f := f)
        hcraw0 (by fperm hm1) fun cb0 hcb0Es hcb0Rc hcb0K0 hcb0Wf m2 hm2 => ?_
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_malloc_buf (F := cb0.mem ⋆ F1) (by fperm hm2) fun sraw m3 hresS => ?_
      rcases hresS with ⟨rfl, hm3⟩ |
        ⟨stkCap, hsraw0, _, hstkLe, _, _, _, hstkFit, hstkNone1, _, hm3⟩
      · fsimp [wpU]; refine jnz_p rfl ?_
        have hStCb0 : LkAlgRcState M H0 (fun q => R0 q + lkRepSlotRc cb0.slots q) := by
          have : (fun q => R0 q + lkRepSlotRc cb0.slots q) = R0 := by
            funext q; rw [hcb0Rc q]; omega
          exact this.symm ▸ hSt0
        have hFrDes0 : LkExtFramed (if cb0.es = craw then ext0.insert craw crawCap
            else (ext0.insert craw crawCap).erase cb0.es) (region craw 408 ⋆ F1) := by
          rw [ite_eq_left hcb0Es]
          exact fun p c hp m' hm' => lkExtFramed_dfs_craw_only hFr0 p c hp m'
            (by dsimp only [F1] at hm'; fperm hm')
        apply wp_call_of_spec; apply hRepDes; dsimp only [vals, Arg.val]
        refine lkRepCacheBuf_rc_destroy hFrDes0 hPinBase hPin0 (fun _ => Nat.le_refl _)
          hStCb0 hcb0Wf (by fperm hm3) fun H4 m4 hPin04 _ hSt4 hm4 => ?_
        rw [ite_eq_left hcb0Es] at hm4
        have hregC : (LkTwoZoneExtInv rt H4 LkPersistMap.empty (ext0.insert craw crawCap) ⋆
            region craw crawCap ⋆ Fa) m4 := by
          rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcrawLe' (by omega)]
          dsimp only [F1] at hm4; fperm hm4
        have hFrC : LkExtFramed ((ext0.insert craw crawCap).erase craw) Fa := by
          rw [allocMap_er_ins_d hcrawNone]; exact hFr0
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_free_buf hcraw0 (by omega) (AllocMap.insert_self _ _ _) hFrC hregC
          fun m5 hm5 => ?_
        rw [allocMap_er_ins_d hcrawNone] at hm5
        exact hQ0' 0#64 H4 m5 hPin04 (by rw [ite_eq_left rfl]; exact hSt4) hm5
          fun h => absurd rfl h
      · fsimp [wpU]; refine jnz_np hsraw0 ?_
        have hsrawCraw : sraw ≠ craw := fun h => by
          subst h; unfold AllocMap.insert at hstkNone1; simp at hstkNone1
        have hsrawNone0 : ext0 sraw = none := by
          unfold AllocMap.insert at hstkNone1; rwa [ite_eq_right hsrawCraw] at hstkNone1
        obtain ⟨bs0, hbs0Len, hm3u⟩ := region_sep_unpack_a (by fperm hm3 :
          (region sraw stkCap ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty _ ⋆ cb0.mem ⋆ F1)) m3)
        let st0 : LkRcDfsSt craw :=
          ⟨32#64, sraw, 0#64, e0p, 0#64, 0#32, 0#64, 0#32, H0,
            (ext0.insert craw crawCap).insert sraw stkCap, cb0, stkCap, [], bs0, e0, 0⟩
        refine wp_while_record_break (brkTs := DfsLoopTs) (lpTs := DfsLoopTs)
          (β := LkRcDfsSt craw) (α := LkRcDfsSt craw)
          LkRcDfsSt.proj (LkRcDfsBrkInv M H0 R0 ext0 crawCap e0 f) (LkRcDfsLoopMem rt F1)
          LkRcDfsSt.proj LkRcDfsSt.meas
          (LkRcDfsLoopInv M H0 R0 ext0 crawCap e0 f) (LkRcDfsLoopMem rt F1) emp
          (fun B bst ml hbrk hml => by
            rw [sep_emp] at hml; dsimp only [Blocks.get, LkRcDfsSt.proj]
            have h := dfs_after_loop_wp (F := Fa) (B := B) (X := X) env hPinBase hFr0 hcraw0
              hcrawNone hcrawLe' hcrawLt hQ0' hbrk hml
            exact h)
          (fun B L stL ml hB ih hinvL hml => by
            rw [sep_emp] at hml; dsimp only [Blocks.get, LkRcDfsSt.proj]
            apply FC.Head.head_wp_cmp_eq rfl rfl
            rcases hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with hoom0 | hoom1
            · refine jnz_t (beq_iff_eq.mpr hoom0) (wp_join_state (ts := DfsLoopTs)
                (α := LkRcDfsSt craw) LkRcDfsSt.proj
                (fun st' m' => st'.meas < stL.meas ∧
                  LkRcDfsLoopInv M H0 R0 ext0 crawCap e0 f st' ∧ LkRcDfsLoopMem rt F1 st' m')
                (fun _ st' m' ⟨hmt, hi', hm'⟩ => ih st' m' hmt hi' (by rw [sep_emp]; exact hm'))
                fun Jc hJc => ?_)
              apply FC.Head.head_wp_cmp_eq rfl rfl
              rcases (hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0).1 with hhr0 | hhr1
              · refine jnz_t (beq_iff_eq.mpr hhr0) ?_
                obtain ⟨_, hfrs, hhr0Ok, _⟩ :=
                  hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0
                obtain ⟨hcur0, hoffEq⟩ := hhr0Ok hhr0
                have hcurH := liveExprIn_mono hinvL.1.1 hcur0
                have hoffLe : stL.off.toNat ≤ stL.frames.length :=
                  hoffEq ▸ dfsFramesOk_off_le hfrs
                have hoff32 : (stL.off.setWidth 32).toNat = stL.off.toNat :=
                  bv64_sw32_d (by have := hinvL.2.2.2.2.2.2.2.2.1
                                  have := hinvL.2.2.2.2.2.2.2.2.2.1
                                  have := hinvL.2.2.2.2.2.2.2.2.2.2.2.1; omega)
                have hml_w : (LkTwoZoneExtInv rt stL.H LkPersistMap.empty stL.ext ⋆
                    (stL.cb.mem ⋆ bytes stL.stk
                      (bytes64 (dfsFramesWords stL.frames.reverse) ++ stL.tail) ⋆ F1)) ml := by
                  unfold LkRcDfsLoopMem at hml; fperm hml
                refine wp_fwd_join_a fun Jd hJd => ?_
                have hJd' : DfsDescContOk M H0 R0 ext0 crawCap e0 f rt F1 stL Jd :=
                  fun st' m' hmt hi' hm' hoff' => hJd _ m' (by
                    dsimp only [wp, vals, Arg.val]; rw [← hoff']
                    exact hJc st' m' ⟨hmt, hi', hm'⟩)
                refine wp_join_state0 (α := Unit) (fun _ m1 => ml = m1 ∧
                    (stL.topE.structHasFVar = true ∨ stL.topE.structHasExprMVar = true))
                  (fun _ _ _ ⟨rfl, hhasV⟩ => ?_)
                  (fun Jns hJns => by
                    apply wp_call_of_spec; apply hHasFVar; dsimp only [vals, Arg.val]
                    refine tz_expr_hasFVar_ok hinvL.2.1 hcurH hml_w ?_; fsimp [wpU]
                    cases hfv : stL.topE.structHasFVar with
                    | true => exact jnz_np (by decide) (hJns () ml ⟨rfl, Or.inl hfv⟩)
                    | false =>
                      refine jnz_p rfl ?_
                      apply wp_call_of_spec; apply hHasEMVar; dsimp only [vals, Arg.val]
                      refine tz_expr_hasEMVar_ok hinvL.2.1 hcurH hml_w ?_; fsimp [wpU]
                      cases hmv : stL.topE.structHasExprMVar with
                      | true => exact jnz_np (by decide) (hJns () ml ⟨rfl, Or.inr hmv⟩)
                      | false =>
                        refine jnz_p rfl (dfs_inc_res_wp env hinvL hoom0 hhr0 ?_ hml_w hJd')
                        have heq : f stL.topOff stL.topE = stL.topE :=
                          abstractPure_shortCircuit stL.topE stL.topOff ss (Or.inl ⟨hfv, hmv⟩)
                        rw [heq]; exact hcurH)
                refine wp_join_state1 (t := i64) (α := BitVec 64) id
                  (fun hit m1 => ml = m1 ∧
                    (hit = 0#64 ∨ (hit ≠ 0#64 ∧ LiveExprIn stL.H hit (f stL.topOff stL.topE))))
                  ?_ ?_
                · rintro _ hit _ ⟨rfl, hhit⟩
                  refine wp_fwd_join_a fun Jd2 hJd2 => ?_; fsimp [wpU]
                  by_cases hhit0 : hit = 0#64
                  · refine ⟨fun h => absurd hhit0 h, fun _ => ?_⟩
                    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                    refine tz_expr_tag_ok hinvL.2.1 hcurH hml_w
                      (wp_fwd_join_a fun Jd3 hJd3 => ?_)
                    have hJd3' : DfsDescContOk M H0 R0 ext0 crawCap e0 f rt F1 stL Jd3 :=
                      fun st' m' hmt hi' hm' ho =>
                        hJd3 _ m' (hJd2 _ m' (hJd' st' m' hmt hi' hm' ho))
                    refine wp_join_state0 (α := LkName)
                      (fun curNm m1 => ml = m1 ∧
                        ((stL.topE = .fvar curNm ∧ lkExprTag stL.topE = 1#32) ∨
                         (stL.topE = .mvar curNm ∧ lkExprTag stL.topE = 2#32)))
                      (fun _ curNm _ ⟨rfl, hleaf⟩ => ?_) (fun Jlf hJlf => ?_)
                    · exact abs_leaf_scan_wp (pool := pool) (B := B) (L := L) (Jc := Jc)
                        (Q := Q) (X := X) hBox hTag hInc hGet hNameEq hMkBVar hsubR hnLen
                        hfit8 hsubNe hinvL hoom0 hhr0 hoffEq hcurH hml_w hJd3' hleaf
                    · -- Dispatch FVAR / MVAR vs compound push
                      fsimp [wpU]
                      by_cases ht1 : lkExprTag stL.topE = 1#32
                      · cases he : stL.topE <;> simp only [he, lkExprTag] at ht1
                        all_goals try (exact absurd ht1 (by decide))
                        exact jnz_p rfl (hJlf _ ml ⟨rfl, Or.inl ⟨he, by rw [he]; rfl⟩⟩)
                      · refine jnz_np ht1 ?_
                        by_cases ht2 : lkExprTag stL.topE = 2#32
                        · cases he : stL.topE <;> simp only [he, lkExprTag] at ht2
                          all_goals try (exact absurd ht2 (by decide))
                          exact jnz_p rfl (hJlf _ ml ⟨rfl, Or.inr ⟨he, by rw [he]; rfl⟩⟩)
                        · refine jnz_np ht2 ?_
                          have hcomp : match stL.topE with
                            | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _
                            | .mdata _ _ | .proj _ _ _ => True | _ => False := by
                            cases he : stL.topE
                            all_goals first
                              | trivial
                              | (rw [he] at ht1; exact absurd rfl ht1)
                              | (rw [he] at ht2; exact absurd rfl ht2)
                              | (rw [he] at hhasV; simp [LkExpr.structHasFVar,
                                  LkExpr.structHasExprMVar] at hhasV)
                          have h := dfs_push_wp (F := Fa) (Q := Q) (X := X) (B := B) (L := L)
                            (Jc := Jc) (Jd3 := Jd3) env hinvL hoom0 hhr0 hcomp hml
                            (fun st' m' hmt hi' hm' =>
                              ih st' m' hmt hi' (by rw [sep_emp]; exact hm'))
                            hJd3'
                          dsimp only [dfsPushExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD,
                            kJnzED, kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body,
                            Blocks.get, LkRcDfsSt.proj] at h
                          exact h
                  · exact ⟨fun _ => dfs_inc_res_wp env hinvL hoom0 hhr0
                      (by rcases hhit with h0 | ⟨_, hr⟩; exact absurd h0 hhit0; exact hr)
                      hml_w fun st' m' hmt hi' hm' ho => hJd2 _ m' (hJd' st' m' hmt hi' hm' ho),
                      fun h => absurd h hhit0⟩
                · intro Jh hJh; apply wp_call_of_spec; apply hUnsh; dsimp only [vals, Arg.val]
                  refine tz_expr_unsh_ok hinvL.2.1 hcurH hml_w fun b hb => ?_; fsimp [wpU]
                  rcases hb with rfl | rfl
                  · refine jnz_p rfl ?_; apply wp_call_of_spec; apply hRepLk
                    dsimp only [vals, Arg.val]
                    refine lkRepCacheBuf_rc_lookup hinvL.2.1.1 hinvL.2.2.2.2.2.2.1 hcurH
                      (by unfold LkRcDfsLoopMem at hml; fperm hml) fun r hr => ?_
                    rw [hoff32, hoffEq] at hr; exact hJh r ml ⟨rfl, hr⟩
                  · exact jnz_np (by decide) (hJh 0#64 ml ⟨rfl, Or.inl rfl⟩)
              · refine jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hhr1]; decide) ?_
                have h := dfs_ascent_wp (F := Fa) (Q := Q) (X := X) (B := B) (L := L) (Jc := Jc)
                  (K := 0) env hPinBase hFr0 hMdBound (lkMDataDepth_abs_le ss)
                  (lkAbsPure_ctors ss hsubNe) hinvL hoom0 hhr1 hml
                  (fun bst m' hbk hmb => hB bst m' hbk (by rw [sep_emp]; exact hmb))
                  fun st' m' hmt hi' hm' => hJc st' m' ⟨hmt, hi', hm'⟩
                dsimp only [dfsAscentExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD, kJnzED,
                  kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body, Blocks.get,
                  LkRcDfsSt.proj] at h
                exact h
            · exact jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hoom1]; decide)
                (hB stL ml ⟨hinvL, fun h => absurd (hoom1.symm.trans h) (by decide)⟩
                  (by rw [sep_emp]; exact hml)))
          fun _ _ _ hL => hL st0 m3
            ⟨hPin0,
              by have hRc0 : dfsTotalRc R0 cb0 [] 0#32 0#32 0#64 = R0 := by
                   funext q; unfold dfsTotalRc dfsStackRc; rw [hcb0Rc q]
                   rw [ite_eq_right (fun h => absurd h.2 (by decide))]; omega
                 exact hRc0.symm ▸ hSt0,
              hsraw0, hsrawCraw, hsrawNone0, by simp [cacheBaseExtD, st0, hcb0Es],
              by rcases hcb0Wf with ⟨a1, a2, a3, a4, a5, a6, _, a8⟩
                 exact ⟨a1, a2, a3, a4, a5, a6, fun h => absurd hcb0Es h, a8⟩,
              fun ent hE hk => absurd (hcb0K0 ent hE) hk, rfl,
              by dsimp only [st0]; decide, by dsimp only [st0]; decide,
              by dsimp only [st0]; decide, by change 1280 ≤ stkCap at hstkLe; dsimp [st0]; omega,
              by dsimp only [st0]; omega, hstkFit, by simp [st0, hbs0Len], Or.inl rfl,
              (fun _ h => by cases h),
              fun _ => ⟨Or.inl rfl, ⟨rfl, rfl⟩, fun _ => ⟨he0, rfl⟩, fun h => by cases h⟩⟩
            (by rw [sep_emp]; unfold LkRcDfsLoopMem; dsimp only [st0, List.reverse_nil,
              dfsFramesWords, List.flatMap_nil, bytes64, List.nil_append]; fperm hm3u)

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 LkNatMemLe
#assert_std3 lkNatSizeInBytesLeSpec
#assert_std3 lkNatSizeInBytesLeSpec_xfree
#assert_std3 lkNatSizeInBytesLeSpec_mono
#assert_std3 lk_nat_size_in_bytes_le_wp
#assert_std3 lkExprLowerLooseBVarsRcSpec
#assert_std3 lkExprLowerLooseBVarsRcSpec_xfree
#assert_std3 lkExprLowerLooseBVarsRcSpec_mono
#assert_std3 lk_expr_lower_loose_bvars_rc_wp
#assert_std3 lkExprHasLooseBVarHeapSpec
#assert_std3 lkExprHasLooseBVarHeapSpec_xfree
#assert_std3 lkExprHasLooseBVarHeapSpec_mono
#assert_std3 lk_expr_has_loose_bvar_heap_wp
#assert_std3 lkExprAbstractRcSpec
#assert_std3 lkExprAbstractRcSpec_xfree
#assert_std3 lkExprAbstractRcSpec_mono
#assert_std3 lk_expr_abstract_rc_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
