/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — `10` `v2HeapInv` Decl & CInfo Ctor Discharges
(`SingleFile/UnivV2CapstoneWireInd2Ctors`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Discharges ALL `10` `v2HeapInv` decl/cinfo constructor obligations of `v2SimpleIndL12ExternsOk`
directly from real compiled C0 WPs in `sfCanonΓL1 lkSfRtLiveMod ro` (with arbitrary
`ext : AllocMap` via `lkDecExtCoreSpec`, ZERO `lkDecodeModel.inv`!):
`lk_cval_mk`, `lk_ax_val_mk`, `lk_induct_val_mk`, `lk_ctor_val_mk`, `lk_rec_rule_mk`,
`lk_rec_val_mk`, and `lk_cinfo_mk_{ax,induct,ctor,rec}` via one unified `v2_mkCtorExt_step`
combinator!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Ctors

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ExprEq Core.Abstract Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsDecl Env.ProofsDeclCtors
open Kernel Wp FullWpCanon FullWpEmbed FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivDeclStepTotalSafeDec
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_unpack_mh)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivAlgExprWpBase (rcAddList)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireInd2Ctors leaked arch imports: {arch.toList}"

/-! ## 0. Zero-Reduction Sublist Helper & Private Memory Lemmas -/

private meta def flattenConsC2 (fuel : Nat) (e0 : Lean.Expr) :
    Lean.MetaM (Option (List Lean.Expr)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let e := e0.consumeMData
    if e.isAppOf ``List.nil then return some []
    else if e.isAppOfArity ``List.cons 3 then
      let some tl ← flattenConsC2 fuel (e.getArg! 2) | return none
      return some (e.getArg! 1 :: tl)
    else if e.isAppOfArity ``HAppend.hAppend 6 then
      let some a ← flattenConsC2 fuel (e.getArg! 4) | return none
      let some b ← flattenConsC2 fuel (e.getArg! 5) | return none
      return some (a ++ b)
    else if e.isAppOfArity ``List.append 3 then
      let some a ← flattenConsC2 fuel (e.getArg! 1) | return none
      let some b ← flattenConsC2 fuel (e.getArg! 2) | return none
      return some (a ++ b)
    else if e.isAppOfArity ``LeanQbe.T.Module.fns 1 then
      if let some m' ← Lean.Meta.unfoldDefinition? (e.getArg! 0) then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← flattenConsC2 fuel (m'.getAppArgs[0]!)
      return none
    else if let .proj _ 0 m := e then
      if let some m' ← Lean.Meta.unfoldDefinition? m then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← flattenConsC2 fuel (m'.getAppArgs[0]!)
      return none
    else if e.isConst then
      if let some e' ← Lean.Meta.unfoldDefinition? e then
        return ← flattenConsC2 fuel e'
      return none
    else return none

private meta def mkListExprC2 (u : Lean.Level) (elTy : Lean.Expr) : List Lean.Expr → Lean.Expr
  | [] => Lean.mkApp (.const ``List.nil [u]) elTy
  | x :: xs => Lean.mkApp3 (.const ``List.cons [u]) elTy x (mkListExprC2 u elTy xs)

private meta def proveSublistLinearC2 (u : Lean.Level) (elTy : Lean.Expr) :
    List Lean.Expr → List Lean.Expr → Option Lean.Expr
  | [], [] => some (Lean.mkApp (.const ``List.Sublist.slnil [u]) elTy)
  | [], y :: ys => do
    let p ← proveSublistLinearC2 u elTy [] ys
    return Lean.mkApp5 (.const ``List.Sublist.cons [u]) elTy
      (mkListExprC2 u elTy []) (mkListExprC2 u elTy ys) y p
  | _ :: _, [] => none
  | x :: xs, y :: ys =>
    if x.consumeMData == y.consumeMData then do
      let p ← proveSublistLinearC2 u elTy xs ys
      return Lean.mkApp5 (.const ``List.Sublist.cons_cons [u]) elTy
        (mkListExprC2 u elTy xs) (mkListExprC2 u elTy ys) y p
    else do
      let p ← proveSublistLinearC2 u elTy (x :: xs) ys
      return Lean.mkApp5 (.const ``List.Sublist.cons [u]) elTy
        (mkListExprC2 u elTy (x :: xs)) (mkListExprC2 u elTy ys) y p

local elab "sub_spine_c2" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← g.getType
  if !ty.isAppOfArity ``List.Sublist 3 then
    throwError "sub_spine_c2: expected List.Sublist, got {ty}"
  let elTy := ty.getArg! 0; let lhs := ty.getArg! 1; let rhs := ty.getArg! 2
  let u ← Lean.Meta.getLevel elTy
  let u' := match u with | .succ v => v | _ => .zero
  let some xs ← flattenConsC2 200 lhs | throwError "sub_spine_c2: cannot flatten lhs"
  let some ys ← flattenConsC2 200 rhs | throwError "sub_spine_c2: cannot flatten rhs"
  let some pf ← pure (proveSublistLinearC2 u' elTy xs ys)
    | throwError "sub_spine_c2: lhs is not an ordered sublist of rhs"
  g.assign pf

private def c2LiveNames : List Sym :=
  [ "lk_dec", "lk_alloc_ctor", "lk_ctor_set", "lk_ctor_set_uint8"
  , "lk_cval_mk", "lk_ax_val_mk", "lk_induct_val_mk", "lk_ctor_val_mk"
  , "lk_rec_rule_mk", "lk_rec_val_mk", "lk_cinfo_mk_tag"
  , "lk_cinfo_mk_ax", "lk_cinfo_mk_induct", "lk_cinfo_mk_ctor", "lk_cinfo_mk_rec" ]

private theorem c2LiveNames_all_live : c2LiveNames.all sfIsLiveName = true := by t_kernel_rfl

private theorem c2_allLive {fs : List Fn}
    (h : (fs.map Fn.name).all (fun nm => c2LiveNames.contains nm) = true) :
    (fs.map Fn.name).all sfIsLiveName = true :=
  List.all_eq_true.mpr fun nm hnm =>
    List.all_eq_true.mp c2LiveNames_all_live nm
      (List.contains_iff_mem.mp (List.all_eq_true.mp h nm hnm))

private theorem c2_obj_sub_core {os : List Fn} (h : List.Sublist os lkObj_fns) :
    List.Sublist os lkCoreFullMod.fns := by
  have h1 : List.Sublist os lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    exact (h.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact h1.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))

private theorem c2_core_decl_sub_rt {cs ds : List Fn}
    (hc : List.Sublist cs lkCoreFullMod.fns) (hd : List.Sublist ds lkDecl_fns) :
    List.Sublist (cs ++ ds) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact (hc.append hd).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))))))))))

private theorem c2_has_dec_extCore (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec :=
  fun xs m Q X hs => sfCanonΓL1_has_dec_ext_or_decode ro hnd xs m Q X (Or.inl hs)

private theorem c2_array8_eq_bytes_small {p : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 1023) :
    array (t := i8) p bs = bytes p (bs.map UInt8.ofBitVec) := by
  induction bs generalizing p with
  | nil => simp [array, bytes_nil]
  | cons b bs ih =>
    dsimp only [array, List.map_cons]
    have h1b : BitVec.ofNat 64 i8.bytes = 1#64 := rfl
    rw [h1b, ih (by simp at hlen; omega)]
    have hcell : cell (t := i8) p b = bytes p [UInt8.ofBitVec b] := by
      unfold cell bytes; dsimp only [Ty.bytes, Ty.size, toBits, scalarToBytes]
      have hto : ∀ x : BitVec 8, Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [UInt8.ofBitVec x] :=
        by decide
      rw [hto b]
    rw [hcell]; unfold bytes
    have h1 : p + BitVec.ofNat 64 [UInt8.ofBitVec b].length = p + 1#64 := rfl
    rw [← h1]
    have hle : [UInt8.ofBitVec b].length + (bs.map UInt8.ofBitVec).length ≤ 2 ^ 64 := by
      simp at hlen ⊢; omega
    exact (Mem.At_append_sep [UInt8.ofBitVec b] (bs.map UInt8.ofBitVec) p hle).symm

private theorem c2_not_liveExpr_of_scLen_lt8 {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hpay : eo.pay = .ctor objs sc) (hlt : sc.length < 8) :
    ∀ e : LkExpr, ¬ LiveExprIn (H.insert p eo) p e := by
  have h8 : ∀ w : BitVec 64, (scalarToBytes i64 w).length = 8 := fun w => by
    rw [scalarToBytes_length]; rfl
  have hchk : ∀ {tag : Nat} {os' : List (BitVec 64)} {sc' : List UInt8},
      LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p tag os' sc' →
      8 ≤ sc'.length → False := by
    intro _ _ _ ⟨_, _, h⟩ hge
    rcases h with ⟨o, ho, _, _, hp⟩ | ⟨_, hpe, _⟩
    · rw [lkHeapMap_insert_self] at ho; cases ho; rw [hpay] at hp; cases hp; omega
    · cases hpe
  intro e he
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact hchk hc (by rw [h8]; exact Nat.le_refl 8)
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact hchk hc (by rw [h8]; exact Nat.le_refl 8)
  | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact hchk hc (by rw [List.length_append, h8, List.length_singleton]; decide)
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact hchk hc (by rw [h8]; exact Nat.le_refl 8)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩
    exact hchk hc (by rw [List.length_append, h8, List.length_singleton]; decide)

private theorem c2_reach_mono_rcAddList {H : LkHeapMap} {R : BitVec 64 → Nat}
    {xs : List (BitVec 64)} {q : BitVec 64} (h : HeapReach H (rcSupp R) q) :
    HeapReach H (rcSupp (rcAddList R xs)) q :=
  heapReach_mono_roots
    (fun p hp => Nat.lt_of_lt_of_le hp (UnivAlgExprWpBase.rcAddList_ge_base R xs p)) h

private theorem c2_rcAddList_mem_pos {R : BitVec 64 → Nat} {xs : List (BitVec 64)} {x : BitVec 64}
    (hx : x ∈ xs) : 0 < rcAddList R xs x := by
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
    rw [UnivAlgExprWpBase.rcAddList_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · unfold rcAdd1; simp
    · have := ih htl; unfold rcAdd1; split <;> omega

private theorem c2_region_split_byte {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpos : 0 < n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ F) m) :
    ∃ b : BitVec 8, (cell (t := i8) p b ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m := by
  rw [region_split_at (a := 1) hpos hfit] at hm
  exact sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 1) h)
    (by framecalc using hm : (region p 1 ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m))

private theorem c2_ctor_slot_addr (p : BitVec 64) (i : BitVec 32) (off : BitVec 64)
    (h : 8#64 + (i.setWidth 64 <<< 3) = off) :
    p + 8#64 + (i.setWidth 64 <<< 3) = p + off := by rw [BitVec.add_assoc, h]

private theorem c2_ctor_u8_addr (p : BitVec 64) (off : BitVec 32) (tot : BitVec 64)
    (h : 8#64 + off.setWidth 64 = tot) : p + 8#64 + off.setWidth 64 = p + tot := by
  rw [BitVec.add_assoc, h]

private theorem c2_bv64_add_assoc_eq (o a b c : BitVec 64) (h : a + b = c) :
    o + a + b = o + c := by rw [BitVec.add_assoc, h]

private theorem c2_array64_unfold3 (p a0 a1 a2 : BitVec 64) :
    array64 (p + 8#64) [a0, a1, a2] =
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2) := by
  simp only [array64, sep_emp,
    show p + 8#64 + 8 = p + 16#64 from c2_bv64_add_assoc_eq p 8#64 8 16#64 (by decide),
    show p + 16#64 + 8 = p + 24#64 from c2_bv64_add_assoc_eq p 16#64 8 24#64 (by decide)]; ac_rfl

private theorem c2_array64_unfold5 (p a0 a1 a2 a3 a4 : BitVec 64) :
    array64 (p + 8#64) [a0, a1, a2, a3, a4] =
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2 ⋆
       cell64 (p + 32#64) a3 ⋆ cell64 (p + 40#64) a4) := by
  simp only [array64, sep_emp,
    show p + 8#64 + 8 = p + 16#64 from c2_bv64_add_assoc_eq p 8#64 8 16#64 (by decide),
    show p + 16#64 + 8 = p + 24#64 from c2_bv64_add_assoc_eq p 16#64 8 24#64 (by decide),
    show p + 24#64 + 8 = p + 32#64 from c2_bv64_add_assoc_eq p 24#64 8 32#64 (by decide),
    show p + 32#64 + 8 = p + 40#64 from c2_bv64_add_assoc_eq p 32#64 8 40#64 (by decide)]; ac_rfl

private theorem c2_array64_unfold6 (p a0 a1 a2 a3 a4 a5 : BitVec 64) :
    array64 (p + 8#64) [a0, a1, a2, a3, a4, a5] =
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2 ⋆
       cell64 (p + 32#64) a3 ⋆ cell64 (p + 40#64) a4 ⋆ cell64 (p + 48#64) a5) := by
  simp only [array64, sep_emp,
    show p + 8#64 + 8 = p + 16#64 from c2_bv64_add_assoc_eq p 8#64 8 16#64 (by decide),
    show p + 16#64 + 8 = p + 24#64 from c2_bv64_add_assoc_eq p 16#64 8 24#64 (by decide),
    show p + 24#64 + 8 = p + 32#64 from c2_bv64_add_assoc_eq p 24#64 8 32#64 (by decide),
    show p + 32#64 + 8 = p + 40#64 from c2_bv64_add_assoc_eq p 32#64 8 40#64 (by decide),
    show p + 40#64 + 8 = p + 48#64 from c2_bv64_add_assoc_eq p 40#64 8 48#64 (by decide)]; ac_rfl

private theorem c2_array64_unfold7 (p a0 a1 a2 a3 a4 a5 a6 : BitVec 64) :
    array64 (p + 8#64) [a0, a1, a2, a3, a4, a5, a6] =
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2 ⋆
       cell64 (p + 32#64) a3 ⋆ cell64 (p + 40#64) a4 ⋆ cell64 (p + 48#64) a5 ⋆
       cell64 (p + 56#64) a6) := by
  simp only [array64, sep_emp,
    show p + 8#64 + 8 = p + 16#64 from c2_bv64_add_assoc_eq p 8#64 8 16#64 (by decide),
    show p + 16#64 + 8 = p + 24#64 from c2_bv64_add_assoc_eq p 16#64 8 24#64 (by decide),
    show p + 24#64 + 8 = p + 32#64 from c2_bv64_add_assoc_eq p 24#64 8 32#64 (by decide),
    show p + 32#64 + 8 = p + 40#64 from c2_bv64_add_assoc_eq p 32#64 8 40#64 (by decide),
    show p + 40#64 + 8 = p + 48#64 from c2_bv64_add_assoc_eq p 40#64 8 48#64 (by decide),
    show p + 48#64 + 8 = p + 56#64 from c2_bv64_add_assoc_eq p 48#64 8 56#64 (by decide)]; ac_rfl

private theorem c2_array8_unfold2 (p : BitVec 64) (a0 a1 : BitVec 8) :
    array (t := i8) p [a0, a1] = (cell (t := i8) p a0 ⋆ cell (t := i8) (p + 1#64) a1) := by
  simp only [array, sep_emp]; rfl

private theorem c2_array8_unfold7 (p : BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 8) :
    array (t := i8) p [a0, a1, a2, a3, a4, a5, a6] =
      (cell (t := i8) p a0 ⋆ cell (t := i8) (p + 1#64) a1 ⋆ cell (t := i8) (p + 2#64) a2 ⋆
       cell (t := i8) (p + 3#64) a3 ⋆ cell (t := i8) (p + 4#64) a4 ⋆
       cell (t := i8) (p + 5#64) a5 ⋆ cell (t := i8) (p + 6#64) a6) := by
  simp only [array, sep_emp, show BitVec.ofNat 64 i8.bytes = 1#64 from rfl]
  rw [c2_bv64_add_assoc_eq p 1#64 1#64 2#64 (by decide),
    c2_bv64_add_assoc_eq p 2#64 1#64 3#64 (by decide),
    c2_bv64_add_assoc_eq p 3#64 1#64 4#64 (by decide),
    c2_bv64_add_assoc_eq p 4#64 1#64 5#64 (by decide),
    c2_bv64_add_assoc_eq p 5#64 1#64 6#64 (by decide)]; ac_rfl

public section

/-! ## 1. Exact-RC `ext`-Framed Constructor Spec & Unified `v2HeapInv` Combinator -/

/-- Chained `lkDecExtCoreSpec` rollback on OOM across a list of consumed arguments (supports
arbitrary `ext : AllocMap`!). -/
@[expose] def lkDecChainExtSpec (rt : BitVec 64) :
    List (BitVec 64) → Mem 64 → (Mem 64 → Prop) → Prop
  | [], m, Q => Q m
  | x :: xs, m, Q =>
    lkDecExtCoreSpec (rt, x, ()) m (fun _ m' => lkDecChainExtSpec rt xs m' Q) (fun _ _ _ _ => False)

/-- Uniform `lk_alloc_ctor` OOM-rollback + success postcondition shape using `lkDecChainExtSpec`
(exact `ext`-framed upgrade of `lkMkCtorSpecCore`). -/
@[expose] def lkMkCtorExtSpec (rt : BitVec 64) (tag : Nat) (objs : List (BitVec 64))
    (scBytes : List (BitVec 8)) (oomDrops : List (BitVec 64))
    (m : Mem 64) (Q : Post [i64]) : Prop :=
  let al := lkCtorAlignedSize objs.length scBytes.length
  ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
    (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
    (∀ m1, MultiMayOom regs al →
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
      lkDecChainExtSpec rt oomDrops m1 (fun m2 => Q (0#64, ()) m2)) ∧
    (∀ p m', lkCtorAllocPost rt regs live rm tag objs scBytes R p m' → Q (p, ()) m')

/-- Discharge `lkDecChainExtSpec rt drops` directly from `v2HeapInv H (rcAddList R drops)`. -/
theorem v2_decChainExt_step {rt : BitVec 64} {ext : AllocMap} {F : Mem 64 → Prop}
    {R : BitVec 64 → Nat} :
    ∀ (drops : List (BitVec 64)) {H : LkHeapMap} {m : Mem 64} {Q : Mem 64 → Prop},
      LkExtFramed ext F → v2HeapInv H (rcAddList R drops) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m →
      (∀ H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' R →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q m') →
      lkDecChainExtSpec rt drops m Q
  | [], H, m, _, _, hInv, hm, hQ =>
    hQ H m (LkHeapLeOn.refl _ H) (by simpa [rcAddList] using hInv) hm
  | x :: xs, H, m, _, hFr, hInv, hm, hQ => by
    rw [UnivAlgExprWpBase.rcAddList_cons] at hInv
    refine v2HeapInv_dec hFr hInv hm fun _ H1 m1 hle1 _ h1 hm1 =>
      v2_decChainExt_step xs hFr h1 hm1 fun H2 m2 hle2 h2 hm2 =>
        hQ H2 m2 (lkHeapLeOn_reach_trans (hle1.anti fun _ hr => c2_reach_mono_rcAddList hr) hle2)
          h2 hm2

/-- Unified `v2HeapInv` constructor allocation combinator: discharges `lkMkCtorExtSpec` for ANY
non-expr constructor (`scBytes.length < 8`, e.g. all `10` decl/cinfo constructors!) in ONE call! -/
theorem v2_mkCtorExt_step {rt : BitVec 64} {tag : Nat} {objs drops : List (BitVec 64)}
    {scBytes : List (BitVec 8)} {H : LkHeapMap} {ext : AllocMap} {R : BitVec 64 → Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (htag : tag ≤ lkMaxCtorTag) (hobjs : objs.length ≤ lkMaxCtorNumObjs)
    (hsc : scBytes.length < 8)
    (hcapMax : allocCap (lkCtorAlignedSize objs.length scBytes.length) ≤ 2 ^ 64)
    (hFr : LkExtFramed ext F)
    (hInv : v2HeapInv H (rcAddList R drops))
    (hInvObjs : v2HeapInv H (rcAddList R objs))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m',
      ((r = 0#64 ∧ LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧ v2HeapInv H' R ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (r ≠ 0#64 ∧ H ⊆_heap H' ∧ v2HeapInv H' (rcAdd1 R r) ∧
        LkTwoZoneCtor H' LkPersistMap.empty r tag objs (scBytes.map UInt8.ofBitVec) ∧
        (∃ eo, H' r = some eo ∧ eo.hdr.rc = 1#32) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) →
      Q (r, ()) m') :
    lkMkCtorExtSpec rt tag objs scBytes drops m Q := by
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hpost => ?_⟩
  · have hm1TZ := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact v2_decChainExt_step drops hFr hInv hm1TZ fun H' m2 hle h2 hm2 =>
      hQ 0#64 H' m2 (Or.inl ⟨rfl, hle, h2, hm2⟩)
  · rcases hpost with ⟨regs', cap, hgeom, hp0, hpAl, hpNs, halLe, hcapEq, hpNone, hm'⟩
    have halBound : lkCtorAlignedSize objs.length scBytes.length ≤ 2100 := by
      unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize lkMaxCtorNumObjs at *; omega
    have hcapLt : cap ≤ 2 ^ 64 := hcapEq ▸ hcapMax
    let scU8 := scBytes.map UInt8.ofBitVec
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag objs.length scBytes.length, cap := cap, pay := .ctor objs scU8 }
    have hscLenEq : scU8.length = scBytes.length := List.length_map _
    have hszLe : 8 + objs.length * 8 + scBytes.length ≤
        lkCtorAlignedSize objs.length scBytes.length := by
      unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; omega
    have hwfEo : eo.pay.Wf eo.hdr eo.cap := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr]
      rw [hscLenEq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold lkMaxCtorTag at htag; omega),
        Nat.mod_eq_of_lt (by unfold lkMaxCtorNumObjs at hobjs; omega)]
      exact ⟨htag, rfl, hobjs, by omega, hcapLt⟩
    have hcsEo : LkObjCsSzWf eo := fun os sc hp => by
      dsimp only [eo] at hp; cases hp
      have hcsEq : eo.hdr.csSz.toNat = lkCtorAlignedSize objs.length scBytes.length := by
        dsimp only [eo, lkMkCtorHdr]
        rw [ite_eq_left (by omega : lkCtorAlignedSize objs.length scBytes.length < 65536),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hcsEq, hscLenEq]; exact ⟨hszLe, halLe⟩
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo, LkObjPayload.atPtr]; rw [hscLenEq]
      rw [← c2_array8_eq_bytes_small (by omega : scBytes.length ≤ 1023)]
      fperm hm'
    obtain ⟨hHnone, hmTZ'⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (by dsimp only [eo, lkMkCtorHdr]; decide) hpNone hwfEo rfl hm1Pay
    have hchLive : ∀ c ∈ objs, LkLiveObjAtH H c := fun c hc =>
      hInvObjs.1.2.2.2.2.2.2.2 c (c2_rcAddList_mem_pos hc)
    have ⟨hle, hInv'⟩ := v2HeapInv_insert_fresh_steal hInvObjs hp0 hpNs hHnone
      rfl rfl (fun _ _ _ _ _ h => by cases h)
      hcsEo hchLive (fun e he => False.elim
        (c2_not_liveExpr_of_scLen_lt8 (eo := eo) rfl (by rw [hscLenEq]; exact hsc) e he))
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p tag objs scU8 :=
      ⟨hp0, hpNs, Or.inl ⟨eo, lkHeapMap_insert_self H p eo,
        by dsimp only [eo, lkMkCtorHdr]; rw [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold lkMaxCtorTag at htag; omega)],
        by dsimp only [eo, lkMkCtorHdr]; rw [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold lkMaxCtorNumObjs at hobjs; omega)],
        rfl⟩⟩
    exact hQ p (H.insert p eo) m'
      (Or.inr ⟨hp0, hle, hInv', hCtor, ⟨eo, lkHeapMap_insert_self H p eo, rfl⟩, hmTZ'⟩)

/-! ## 2. Real Compiled C0 WPs for `10` Decl/CInfo Ctors over `lkDecExtCoreSpec` -/

/-- `ext`-framed `lk_cval_mk` spec (`lkMkCtorExtSpec`). -/
@[expose] def lkCvalMkExtSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, nm, lps, ty, ()) m Q _ => lkMkCtorExtSpec rt 0 [nm, lps, ty] [] [nm, lps, ty] m Q

/-- Compiled WP of `lk_cval_mk.body` for `lkCvalMkExtSpec`. -/
theorem lk_cval_mk_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkCvalMkExtSpec xs m Q X → Func.wp Γ lk_cval_mk.body xs m Q X := by
  dsimp [lk_cval_mk]; rintro ⟨rt, nm, lps, ty, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_cval_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, _, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecExtCoreSpec_mono hd3 fun _ m4 hq => ?_
          dsimp only [lkDecChainExtSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 0) ⋆ array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
      region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
    rw [c2_array64_unfold3] at hm1
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 0) ⋆ region (p + 32#64) (cap - 32) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1,
        fun m2 hm2 => ?_⟩
      rw [c2_ctor_slot_addr p 0 8#64 (by decide)] at hm2
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
        fun m3 hm3 => ?_⟩
      rw [c2_ctor_slot_addr p 1 16#64 (by decide)] at hm3
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
        fun m4 hm4 => ?_⟩
      rw [c2_ctor_slot_addr p 2 24#64 (by decide)] at hm4
      sym => fsteps; tactic =>
        refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
        dsimp only [List.length, array, sep_emp, FK] at hm4 ⊢
        rw [c2_array64_unfold3]; framecalc using hm4

/-- `ext`-framed `lk_ax_val_mk` spec (`lkMkCtorExtSpec`). -/
@[expose] def lkAxValMkExtSpec : Spec [i64, i64, i32] [i64] :=
  fun (rt, cv, isu, ()) m Q _ =>
    lkMkCtorExtSpec rt 0 [cv] [if isu ≠ 0#32 then 1#8 else 0#8] [cv] m Q

/-- Compiled WP of `lk_ax_val_mk.body` for `lkAxValMkExtSpec`. -/
theorem lk_ax_val_mk_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkAxValMkExtSpec xs m Q X → Func.wp Γ lk_ax_val_mk.body xs m Q X := by
  dsimp [lk_ax_val_mk]; rintro ⟨rt, cv, isu, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_ax_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hq => ?_
      dsimp only [lkDecChainExtSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hcap24 : 24 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ array64 (p + 8#64) [1#64] ⋆
      region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
    simp only [array64, sep_emp] at hm1
    obtain ⟨old0, hm1b⟩ := c2_region_split_byte (m := m1) (p := p + 16#64) (n := cap - 16)
      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ cell64 (p + 8#64) 1#64 ⋆ R)
      (by omega) (by omega) (by framecalc using hm1)
    rw [c2_bv64_add_assoc_eq p 16#64 1#64 17#64 (by decide),
      show cap - 16 - 1 = cap - 17 by omega] at hm1b
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ region (p + 17#64) (cap - 17) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1b,
        fun m2 hm2 => ?_⟩
      rw [c2_ctor_slot_addr p 0 8#64 (by decide)] at hm2
      by_cases hisu : isu = 0#32
      · subst hisu; simp only [not_true_eq_false, ↓reduceIte] at hQ
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨old0, _, by rw [c2_ctor_u8_addr p 8 16#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [c2_ctor_u8_addr p 8 16#64 (by decide)] at hm3
          sym => fsteps; tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [List.length, array, array64, sep_emp, FK] at hm3 ⊢; framecalc using hm3
      · rw [ite_eq_left hisu] at hQ
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨old0, _, by rw [c2_ctor_u8_addr p 8 16#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [c2_ctor_u8_addr p 8 16#64 (by decide)] at hm3
          sym => fsteps; tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [List.length, array, array64, sep_emp, FK] at hm3 ⊢; framecalc using hm3

/-- `ext`-framed `lk_induct_val_mk` spec (`lkMkCtorExtSpec`). -/
@[expose] def lkInductValMkExtSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, cv, np, ni, all, ctors, ()) m Q _ =>
    lkMkCtorExtSpec rt 0 [cv, np, ni, all, ctors, 1#64]
      [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] [cv, np, ni, all, ctors] m Q

/-- Compiled WP of `lk_induct_val_mk.body` for `lkInductValMkExtSpec`. -/
theorem lk_induct_val_mk_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkInductValMkExtSpec xs m Q X → Func.wp Γ lk_induct_val_mk.body xs m Q X := by
  dsimp [lk_induct_val_mk]
  rintro ⟨rt, cv, np, ni, all, ctors, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_induct_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecExtCoreSpec_mono hd3 fun _ m4 hd4 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecExtCoreSpec_mono hd4 fun _ m5 hd5 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecExtCoreSpec_mono hd5 fun _ m6 hq => ?_
              dsimp only [lkDecChainExtSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hcap64 : 64 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 6 7) ⋆
      array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64, 1#64, 1#64] ⋆
      region (p + 56#64) (cap - 56) ⋆ R) m1 at hm1
    rw [c2_array64_unfold6] at hm1
    obtain ⟨b0, hm1b⟩ := c2_region_split_byte (by omega) (by omega)
      (by framecalc using hm1 : (region (p + 56#64) (cap - 56) ⋆ _) m1)
    rw [c2_bv64_add_assoc_eq p 56#64 1#64 57#64 (by decide)] at hm1b
    obtain ⟨b1, hm1b⟩ := c2_region_split_byte (by omega) (by omega)
      (by framecalc using hm1b : (region (p + 57#64) (cap - 56 - 1) ⋆ _) m1)
    rw [c2_bv64_add_assoc_eq p 57#64 1#64 58#64 (by decide)] at hm1b
    obtain ⟨b2, hm1b⟩ := c2_region_split_byte (by omega) (by omega)
      (by framecalc using hm1b : (region (p + 58#64) (cap - 56 - 1 - 1) ⋆ _) m1)
    rw [c2_bv64_add_assoc_eq p 58#64 1#64 59#64 (by decide)] at hm1b
    obtain ⟨b3, hm1b⟩ := c2_region_split_byte (by omega) (by omega)
      (by framecalc using hm1b : (region (p + 59#64) (cap - 56 - 1 - 1 - 1) ⋆ _) m1)
    rw [c2_bv64_add_assoc_eq p 59#64 1#64 60#64 (by decide)] at hm1b
    obtain ⟨b4, hm1b⟩ := c2_region_split_byte (by omega) (by omega)
      (by framecalc using hm1b : (region (p + 60#64) (cap - 56 - 1 - 1 - 1 - 1) ⋆ _) m1)
    rw [c2_bv64_add_assoc_eq p 60#64 1#64 61#64 (by decide)] at hm1b
    obtain ⟨b5, hm1b⟩ := c2_region_split_byte (by omega) (by omega)
      (by framecalc using hm1b : (region (p + 61#64) (cap - 56 - 1 - 1 - 1 - 1 - 1) ⋆ _) m1)
    rw [c2_bv64_add_assoc_eq p 61#64 1#64 62#64 (by decide)] at hm1b
    obtain ⟨b6, hm1b⟩ := c2_region_split_byte (by omega) (by omega)
      (by framecalc using hm1b : (region (p + 62#64) (cap - 56 - 1 - 1 - 1 - 1 - 1 - 1) ⋆ _) m1)
    rw [c2_bv64_add_assoc_eq p 62#64 1#64 63#64 (by decide),
      show cap - 56 - 1 - 1 - 1 - 1 - 1 - 1 - 1 = cap - 63 by omega] at hm1b
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 6 7) ⋆ region (p + 63#64) (cap - 63) ⋆ R
    have hm1f : (cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
        cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) 1#64 ⋆ cell64 (p + 48#64) 1#64 ⋆
        cell (t := i8) (p + 56#64) b0 ⋆ cell (t := i8) (p + 57#64) b1 ⋆
        cell (t := i8) (p + 58#64) b2 ⋆ cell (t := i8) (p + 59#64) b3 ⋆
        cell (t := i8) (p + 60#64) b4 ⋆ cell (t := i8) (p + 61#64) b5 ⋆
        cell (t := i8) (p + 62#64) b6 ⋆ FK) m1 := by dsimp only [FK]; framecalc using hm1b
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1f,
        fun m2 hm2 => ?_⟩
      rw [c2_ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [c2_ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [c2_ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 3 32#64 (by decide)]; framecalc using hm4,
              fun m5 hm5 => ?_⟩
            rw [c2_ctor_slot_addr p 3 32#64 (by decide)] at hm5
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 4 40#64 (by decide)]; framecalc using hm5,
                fun m6 hm6 => ?_⟩
              rw [c2_ctor_slot_addr p 4 40#64 (by decide)] at hm6
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                refine ⟨1#64, _,
                  by rw [c2_ctor_slot_addr p 5 48#64 (by decide)]; framecalc using hm6,
                  fun m7 hm7 => ?_⟩
                rw [c2_ctor_slot_addr p 5 48#64 (by decide)] at hm7
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                  refine ⟨b0, _,
                    by rw [c2_ctor_u8_addr p 48 56#64 (by decide)]; framecalc using hm7,
                    fun m8 hm8 => ?_⟩
                  rw [c2_ctor_u8_addr p 48 56#64 (by decide)] at hm8
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hSetU8
                    dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                    refine ⟨b1, _,
                      by rw [c2_ctor_u8_addr p 49 57#64 (by decide)]; framecalc using hm8,
                      fun m9 hm9 => ?_⟩
                    rw [c2_ctor_u8_addr p 49 57#64 (by decide)] at hm9
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hSetU8
                      dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                      refine ⟨b2, _,
                        by rw [c2_ctor_u8_addr p 50 58#64 (by decide)]; framecalc using hm9,
                        fun m10 hm10 => ?_⟩
                      rw [c2_ctor_u8_addr p 50 58#64 (by decide)] at hm10
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hSetU8
                        dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                        refine ⟨b3, _,
                          by rw [c2_ctor_u8_addr p 51 59#64 (by decide)]; framecalc using hm10,
                          fun m11 hm11 => ?_⟩
                        rw [c2_ctor_u8_addr p 51 59#64 (by decide)] at hm11
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hSetU8
                          dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                          refine ⟨b4, _,
                            by rw [c2_ctor_u8_addr p 52 60#64 (by decide)]; framecalc using hm11,
                            fun m12 hm12 => ?_⟩
                          rw [c2_ctor_u8_addr p 52 60#64 (by decide)] at hm12
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hSetU8
                            dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                            refine ⟨b5, _,
                              by rw [c2_ctor_u8_addr p 53 61#64 (by decide)]; framecalc using hm12,
                              fun m13 hm13 => ?_⟩
                            rw [c2_ctor_u8_addr p 53 61#64 (by decide)] at hm13
                            sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hSetU8
                              dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                              refine ⟨b6, _,
                                by rw [c2_ctor_u8_addr p 54 62#64 (by decide)]
                                   framecalc using hm13,
                                fun m14 hm14 => ?_⟩
                              rw [c2_ctor_u8_addr p 54 62#64 (by decide)] at hm14
                              sym => fsteps; tactic =>
                                refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                  hnone, ?_⟩
                                dsimp only [List.length, FK] at hm14 ⊢
                                rw [c2_array64_unfold6, c2_array8_unfold7,
                                  c2_bv64_add_assoc_eq p 56#64 1#64 57#64 (by decide),
                                  c2_bv64_add_assoc_eq p 56#64 2#64 58#64 (by decide),
                                  c2_bv64_add_assoc_eq p 56#64 3#64 59#64 (by decide),
                                  c2_bv64_add_assoc_eq p 56#64 4#64 60#64 (by decide),
                                  c2_bv64_add_assoc_eq p 56#64 5#64 61#64 (by decide),
                                  c2_bv64_add_assoc_eq p 56#64 6#64 62#64 (by decide)]
                                framecalc using hm14

/-- `ext`-framed `lk_ctor_val_mk` spec (`lkMkCtorExtSpec`). -/
@[expose] def lkCtorValMkExtSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, cv, ind, cidx, np, nf, ()) m Q _ =>
    lkMkCtorExtSpec rt 0 [cv, ind, cidx, np, nf] [0#8] [cv, ind, cidx, np, nf] m Q

/-- Compiled WP of `lk_ctor_val_mk.body` for `lkCtorValMkExtSpec`. -/
theorem lk_ctor_val_mk_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkCtorValMkExtSpec xs m Q X → Func.wp Γ lk_ctor_val_mk.body xs m Q X := by
  dsimp [lk_ctor_val_mk]
  rintro ⟨rt, cv, ind, cidx, np, nf, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_ctor_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecExtCoreSpec_mono hd3 fun _ m4 hd4 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecExtCoreSpec_mono hd4 fun _ m5 hd5 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecExtCoreSpec_mono hd5 fun _ m6 hq => ?_
              dsimp only [lkDecChainExtSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hcap56 : 56 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 5 1) ⋆
      array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64, 1#64] ⋆
      region (p + 48#64) (cap - 48) ⋆ R) m1 at hm1
    rw [c2_array64_unfold5] at hm1
    obtain ⟨b0, hm1b⟩ := c2_region_split_byte (by omega) (by omega)
      (by framecalc using hm1 : (region (p + 48#64) (cap - 48) ⋆ _) m1)
    rw [c2_bv64_add_assoc_eq p 48#64 1#64 49#64 (by decide),
      show cap - 48 - 1 = cap - 49 by omega] at hm1b
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 5 1) ⋆ region (p + 49#64) (cap - 49) ⋆ R
    have hm1f : (cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
        cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) 1#64 ⋆
        cell (t := i8) (p + 48#64) b0 ⋆ FK) m1 := by dsimp only [FK]; framecalc using hm1b
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1f,
        fun m2 hm2 => ?_⟩
      rw [c2_ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [c2_ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [c2_ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 3 32#64 (by decide)]; framecalc using hm4,
              fun m5 hm5 => ?_⟩
            rw [c2_ctor_slot_addr p 3 32#64 (by decide)] at hm5
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 4 40#64 (by decide)]; framecalc using hm5,
                fun m6 hm6 => ?_⟩
              rw [c2_ctor_slot_addr p 4 40#64 (by decide)] at hm6
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                refine ⟨b0, _,
                  by rw [c2_ctor_u8_addr p 40 48#64 (by decide)]; framecalc using hm6,
                  fun m7 hm7 => ?_⟩
                rw [c2_ctor_u8_addr p 40 48#64 (by decide)] at hm7
                sym => fsteps; tactic =>
                  refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                  dsimp only [List.length, array, sep_emp, FK] at hm7 ⊢
                  rw [c2_array64_unfold5]; framecalc using hm7

/-- Compiled WP of `lk_rec_rule_mk.body` for `lkCvalMkExtSpec`. -/
theorem lk_rec_rule_mk_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkCvalMkExtSpec xs m Q X → Func.wp Γ lk_rec_rule_mk.body xs m Q X :=
  lk_cval_mk_ext_wp Γ hDec hAlloc hSet

/-- `ext`-framed `lk_rec_val_mk` spec (`lkMkCtorExtSpec`). -/
@[expose] def lkRecValMkExtSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, cv, all, np, ni, nm, ()) m Q _ =>
    lkMkCtorExtSpec rt 0 [cv, all, np, ni, nm, 1#64, 1#64] [0#8, 0#8] [cv, all, np, ni, nm] m Q

/-- Compiled WP of `lk_rec_val_mk.body` for `lkRecValMkExtSpec`. -/
theorem lk_rec_val_mk_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkRecValMkExtSpec xs m Q X → Func.wp Γ lk_rec_val_mk.body xs m Q X := by
  dsimp [lk_rec_val_mk]
  rintro ⟨rt, cv, all, np, ni, nm, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_rec_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecExtCoreSpec_mono hd3 fun _ m4 hd4 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecExtCoreSpec_mono hd4 fun _ m5 hd5 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecExtCoreSpec_mono hd5 fun _ m6 hq => ?_
              dsimp only [lkDecChainExtSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hcap72 : 72 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 7 2) ⋆
      array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64, 1#64, 1#64, 1#64] ⋆
      region (p + 64#64) (cap - 64) ⋆ R) m1 at hm1
    rw [c2_array64_unfold7] at hm1
    obtain ⟨b0, hm1b⟩ := c2_region_split_byte (by omega) (by omega)
      (by framecalc using hm1 : (region (p + 64#64) (cap - 64) ⋆ _) m1)
    rw [c2_bv64_add_assoc_eq p 64#64 1#64 65#64 (by decide)] at hm1b
    obtain ⟨b1, hm1b⟩ := c2_region_split_byte (by omega) (by omega)
      (by framecalc using hm1b : (region (p + 65#64) (cap - 64 - 1) ⋆ _) m1)
    rw [c2_bv64_add_assoc_eq p 65#64 1#64 66#64 (by decide),
      show cap - 64 - 1 - 1 = cap - 66 by omega] at hm1b
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 7 2) ⋆ region (p + 66#64) (cap - 66) ⋆ R
    have hm1f : (cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
        cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) 1#64 ⋆ cell64 (p + 48#64) 1#64 ⋆
        cell64 (p + 56#64) 1#64 ⋆
        cell (t := i8) (p + 64#64) b0 ⋆ cell (t := i8) (p + 65#64) b1 ⋆ FK) m1 := by
      dsimp only [FK]; framecalc using hm1b
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1f,
        fun m2 hm2 => ?_⟩
      rw [c2_ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [c2_ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [c2_ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 3 32#64 (by decide)]; framecalc using hm4,
              fun m5 hm5 => ?_⟩
            rw [c2_ctor_slot_addr p 3 32#64 (by decide)] at hm5
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 4 40#64 (by decide)]; framecalc using hm5,
                fun m6 hm6 => ?_⟩
              rw [c2_ctor_slot_addr p 4 40#64 (by decide)] at hm6
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                refine ⟨1#64, _,
                  by rw [c2_ctor_slot_addr p 5 48#64 (by decide)]; framecalc using hm6,
                  fun m7 hm7 => ?_⟩
                rw [c2_ctor_slot_addr p 5 48#64 (by decide)] at hm7
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                  refine ⟨1#64, _,
                    by rw [c2_ctor_slot_addr p 6 56#64 (by decide)]; framecalc using hm7,
                    fun m8 hm8 => ?_⟩
                  rw [c2_ctor_slot_addr p 6 56#64 (by decide)] at hm8
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hSetU8
                    dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                    refine ⟨b0, _,
                      by rw [c2_ctor_u8_addr p 56 64#64 (by decide)]; framecalc using hm8,
                      fun m9 hm9 => ?_⟩
                    rw [c2_ctor_u8_addr p 56 64#64 (by decide)] at hm9
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hSetU8
                      dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                      refine ⟨b1, _,
                        by rw [c2_ctor_u8_addr p 57 65#64 (by decide)]; framecalc using hm9,
                        fun m10 hm10 => ?_⟩
                      rw [c2_ctor_u8_addr p 57 65#64 (by decide)] at hm10
                      sym => fsteps; tactic =>
                        refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                        dsimp only [List.length, FK] at hm10 ⊢
                        rw [c2_array64_unfold7, c2_array8_unfold2,
                          c2_bv64_add_assoc_eq p 64#64 1#64 65#64 (by decide)]
                        framecalc using hm10

/-- `ext`-framed `lk_cinfo_mk_tag` spec backed by `lkDecExtCoreSpec`. -/
@[expose] def lkCinfoMkTagExtSpec : Spec [i64, i32, i64] [i64] :=
  fun (rt, tag, val, ()) m Q _ =>
    if 7 < tag.toNat then
      lkDecExtCoreSpec (rt, val, ()) m (fun _ m' => Q (0#64, ()) m') (fun _ _ _ _ => False)
    else
      lkMkCtorExtSpec rt tag.toNat [val] [] [val] m Q

/-- `ext`-framed single-field wrapper spec (`lk_cinfo_mk_{ax,induct,ctor,rec}`). -/
@[expose] def lkWrap1ExtSpec (tag : Nat) : Spec [i64, i64] [i64] :=
  fun (rt, v, ()) m Q _ => lkMkCtorExtSpec rt tag [v] [] [v] m Q

/-- Compiled WP of `lk_cinfo_mk_tag.body` for `lkCinfoMkTagExtSpec`. -/
theorem lk_cinfo_mk_tag_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkCinfoMkTagExtSpec xs m Q X → Func.wp Γ lk_cinfo_mk_tag.body xs m Q X := by
  dsimp [lk_cinfo_mk_tag]; rintro ⟨rt, tag, val, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cinfo_mk_tag_body; dsimp only [lkCinfoMkTagExtSpec] at hspec
  by_cases hgt : 7 < tag.toNat
  · have hult : (7#32 : BitVec 32).ult tag = true := by simp [BitVec.ult, hgt]
    rw [ite_eq_left hgt] at hspec
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono hspec fun _ m' hq => ?_; sym => fsteps
  · have hult : (7#32 : BitVec 32).ult tag = false := by simp [BitVec.ult, hgt]
    rw [ite_eq_right hgt] at hspec
    rcases hspec with ⟨regs, live, rm, R, hm, hOom, hQ⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
      rw [ite_eq_right (show ¬ (lkMaxCtorTag < tag.toNat ∨
          lkMaxCtorNumObjs < BitVec.toNat (1 : BitVec 32) ∨
          lkMaxCtorScalarsSize < BitVec.toNat (0 : BitVec 32)) by
        unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize
        change ¬ (243 < tag.toNat ∨ 255 < 1 ∨ 1023 < 0); omega)]
      refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, _, hnone, hm1⟩
      · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hq => ?_
          dsimp only [lkDecChainExtSpec] at hq; clear hQ; sym => fsteps
      · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
        change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat 1 0) ⋆ array64 (p + 8#64) [1#64] ⋆
          region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
        simp only [array64, sep_emp] at hm1
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [c2_ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1,
            fun m2 hm2 => ?_⟩
          rw [c2_ctor_slot_addr p 0 8#64 (by decide)] at hm2
          sym => fsteps; tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [List.length, array, array64, sep_emp] at hm2 ⊢; framecalc using hm2

/-! ## 3. Direct `sfCanonΓL1` Discharges for ALL `10` Decl/CInfo Constructors -/

private theorem sfCanonΓL1_has_cinfo_mk_tag_ext (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_tag" lkCinfoMkTagExtSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set])
    (f := lk_cinfo_mk_tag)
    (c2_core_decl_sub_rt (c2_obj_sub_core (by sub_spine_c2)) (by sub_spine_c2))
    (c2_allLive (by decide)) lk_cinfo_mk_tag_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_cinfo_mk_tag_ext_wp _ (c2_has_dec_extCore ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
        (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd) xs m Q _ hs

private theorem c2_listName_mono {H H' : LkHeapMap} (hle : H ⊆_heap H') :
    ∀ {xs : List LkName} {p : BitVec 64}, LiveLpsIn H p xs → LiveLpsIn H' p xs
  | [], _, h => h
  | _ :: _, _, ⟨hp, tp, hc, hhd, htl⟩ =>
    ⟨hp, tp, lkTwoZoneCtor_mono hle.to_lkHeapMono hc, liveNameIn_mono hle hhd,
      c2_listName_mono hle htl⟩

private theorem c2_cval_mono {H H' : LkHeapMap} (hle : H ⊆_heap H')
    {cv : LkConstantVal} {p : BitVec 64} (h : LkConstantVal.Realizes H LkPersistMap.empty cv p) :
    LkConstantVal.Realizes H' LkPersistMap.empty cv p := by
  rcases cv with ⟨nm, lps, ty⟩
  rcases h with ⟨np, lp, tp, hc, hnm, hlps, hty⟩
  exact ⟨np, lp, tp, lkTwoZoneCtor_mono hle.to_lkHeapMono hc, liveNameIn_mono hle hnm,
    c2_listName_mono hle hlps, liveExprIn_mono hle hty⟩

private theorem c2_rule_mono {H H' : LkHeapMap} (hle : H ⊆_heap H')
    {r : LkRecursorRule} {p : BitVec 64} (h : LkRecursorRule.Realizes H LkPersistMap.empty r p) :
    LkRecursorRule.Realizes H' LkPersistMap.empty r p := by
  rcases r with ⟨ct, nf, rhs⟩
  rcases h with ⟨cp, np, rp, hc, hct, hnf, hrhs⟩
  exact ⟨cp, np, rp, lkTwoZoneCtor_mono hle.to_lkHeapMono hc, liveNameIn_mono hle hct,
    lkNatTwoZone_mono hle.to_lkHeapMono hnf, liveExprIn_mono hle hrhs⟩

private theorem c2_listRule_mono {H H' : LkHeapMap} (hle : H ⊆_heap H') :
    ∀ {rs : List LkRecursorRule} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty) rs p →
      LkListRealizes H' LkPersistMap.empty (LkRecursorRule.Realizes H' LkPersistMap.empty) rs p
  | [], _, h => h
  | _ :: _, _, ⟨hp, tp, hc, hhd, htl⟩ =>
    ⟨hp, tp, lkTwoZoneCtor_mono hle.to_lkHeapMono hc, c2_rule_mono hle hhd,
      c2_listRule_mono hle htl⟩

/-- Direct `sfCanonΓL1` discharge of `lk_cval_mk` (`v2CvalMkSpec`). -/
theorem sfCanonΓL1_has_v2_cval_mk (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cval_mk" v2CvalMkSpec := by
  have hExt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cval_mk" lkCvalMkExtSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set]) (f := lk_cval_mk)
      (c2_core_decl_sub_rt (c2_obj_sub_core (by sub_spine_c2)) (by sub_spine_c2))
      (c2_allLive (by decide)) lk_cval_mk_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) fun xs m Q hs =>
        lk_cval_mk_ext_wp _ (c2_has_dec_extCore ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd) xs m Q _ hs
  rintro ⟨rt, nmP, lpP, tyP, ⟨⟩⟩ m Q X ⟨H, ext, R, nm, lps, ty, F, hInv, hFr, hnm, hlp, hty, hm, hQ⟩
  have hBag : rcAddList R [nmP, lpP, tyP] = rcAdd1 (rcAdd1 (rcAdd1 R nmP) lpP) tyP := by
    funext q; simp only [rcAddList, rcAdd1]; split <;> split <;> split <;> omega
  refine hExt (rt, nmP, lpP, tyP, ()) m Q X
    (v2_mkCtorExt_step (by decide) (by simp; decide) (by simp) (by simp; decide) hFr
      (hBag ▸ hInv) (hBag ▸ hInv) hm fun r H' m' hres => ?_)
  rcases hres with ⟨rfl, hle, hInv', hm'⟩ | ⟨hr0, hsub, hInv', hc, _, hm'⟩
  · exact hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hInv') (fun h => absurd rfl h) hm'
  · exact hQ r H' m' hsub.to_on (by rw [ite_eq_right hr0]; exact hInv')
      (fun _ => ⟨nmP, lpP, tyP, hc, liveNameIn_mono hsub hnm, c2_listName_mono hsub hlp,
        liveExprIn_mono hsub hty⟩) hm'

/-- Direct `sfCanonΓL1` discharge of `lk_ax_val_mk` (`v2AxValMkSpec`). -/
theorem sfCanonΓL1_has_v2_ax_val_mk (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ax_val_mk" v2AxValMkSpec := by
  have hExt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ax_val_mk" lkAxValMkExtSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8])
      (f := lk_ax_val_mk)
      (c2_core_decl_sub_rt (c2_obj_sub_core (by sub_spine_c2)) (by sub_spine_c2))
      (c2_allLive (by decide)) lk_ax_val_mk_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) fun xs m Q hs =>
        lk_ax_val_mk_ext_wp _ (c2_has_dec_extCore ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd) xs m Q _ hs
  rintro ⟨rt, cvP, isu, ⟨⟩⟩ m Q X ⟨H, ext, R, cv, F, hInv, hFr, hcv, hm, hQ⟩
  have hBag : rcAddList R [cvP] = rcAdd1 R cvP := by funext q; simp [rcAddList]
  refine hExt (rt, cvP, isu, ()) m Q X
    (v2_mkCtorExt_step (by decide) (by simp; decide) (by simp) (by simp; decide) hFr
      (hBag ▸ hInv) (hBag ▸ hInv) hm fun r H' m' hres => ?_)
  rcases hres with ⟨rfl, hle, hInv', hm'⟩ | ⟨hr0, hsub, hInv', hc, _, hm'⟩
  · exact hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hInv') (fun h => absurd rfl h) hm'
  · have hscEq : [if isu ≠ 0#32 then 1#8 else 0#8].map UInt8.ofBitVec =
        [if (isu != 0#32) = true then (1 : UInt8) else 0] := by
      by_cases h : isu = 0#32 <;> simp [h]
    rw [hscEq] at hc
    exact hQ r H' m' hsub.to_on (by rw [ite_eq_right hr0]; exact hInv')
      (fun _ => ⟨cvP, hc, c2_cval_mono hsub hcv⟩) hm'

/-- Direct `sfCanonΓL1` discharge of `lk_induct_val_mk` (`v2InductValMkSpec`). -/
theorem sfCanonΓL1_has_v2_induct_val_mk (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_induct_val_mk" v2InductValMkSpec := by
  have hExt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_induct_val_mk" lkInductValMkExtSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8])
      (f := lk_induct_val_mk)
      (c2_core_decl_sub_rt (c2_obj_sub_core (by sub_spine_c2)) (by sub_spine_c2))
      (c2_allLive (by decide)) lk_induct_val_mk_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) fun xs m Q hs =>
        lk_induct_val_mk_ext_wp _ (c2_has_dec_extCore ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd) xs m Q _ hs
  rintro ⟨rt, cvP, npP, niP, allP, ctorsP, ⟨⟩⟩ m Q X
    ⟨H, ext, R, cv, np, ni, allN, ctorsN, F, hInv, hFr, hcv, hnp, hni, hall, hct, hm, hQ⟩
  have hBagD : rcAddList R [cvP, npP, niP, allP, ctorsP] =
      rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R cvP) npP) niP) allP) ctorsP := by
    funext q; simp only [rcAddList, rcAdd1]; split <;> split <;> split <;> split <;> split <;> omega
  have hBagO : rcAddList R [cvP, npP, niP, allP, ctorsP, 1#64] =
      rcAdd1 (rcAddList R [cvP, npP, niP, allP, ctorsP]) 1#64 := by
    funext q; simp only [rcAddList, rcAdd1]
    split <;> split <;> split <;> split <;> split <;> split <;> omega
  have hInvD : v2HeapInv H (rcAddList R [cvP, npP, niP, allP, ctorsP]) := hBagD ▸ hInv
  have hInvO : v2HeapInv H (rcAddList R [cvP, npP, niP, allP, ctorsP, 1#64]) :=
    hBagO ▸ v2HeapInv_add_scalar hInvD (Or.inr (by decide))
  refine hExt (rt, cvP, npP, niP, allP, ctorsP, ()) m Q X
    (v2_mkCtorExt_step (by decide) (by simp; decide) (by simp) (by simp; decide) hFr hInvD hInvO hm
      fun r H' m' hres => ?_)
  rcases hres with ⟨rfl, hle, hInv', hm'⟩ | ⟨hr0, hsub, hInv', hc, hrc, hm'⟩
  · exact hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hInv') (fun h => absurd rfl h) hm'
  · exact hQ r H' m' hsub.to_on (by rw [ite_eq_right hr0]; exact hInv')
      (fun _ => ⟨⟨rfl, cvP, npP, niP, allP, ctorsP, 1#64, hc, c2_cval_mono hsub hcv,
        lkNatTwoZone_mono hsub.to_lkHeapMono hnp, lkNatTwoZone_mono hsub.to_lkHeapMono hni,
        c2_listName_mono hsub hall, c2_listName_mono hsub hct, Or.inl (Or.inl ⟨by decide, rfl⟩)⟩,
        hrc⟩)
      hm'

/-- Direct `sfCanonΓL1` discharge of `lk_ctor_val_mk` (`v2CtorValMkSpec`). -/
theorem sfCanonΓL1_has_v2_ctor_val_mk (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_val_mk" v2CtorValMkSpec := by
  have hExt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ctor_val_mk" lkCtorValMkExtSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8])
      (f := lk_ctor_val_mk)
      (c2_core_decl_sub_rt (c2_obj_sub_core (by sub_spine_c2)) (by sub_spine_c2))
      (c2_allLive (by decide)) lk_ctor_val_mk_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) fun xs m Q hs =>
        lk_ctor_val_mk_ext_wp _ (c2_has_dec_extCore ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd) xs m Q _ hs
  rintro ⟨rt, cvP, indP, cidxP, npP, nfP, ⟨⟩⟩ m Q X
    ⟨H, ext, R, cv, indN, cidx, np, nf, F, hInv, hFr, hcv, hind, hcidx, hnp, hnf, hm, hQ⟩
  have hBag : rcAddList R [cvP, indP, cidxP, npP, nfP] =
      rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R cvP) indP) cidxP) npP) nfP := by
    funext q; simp only [rcAddList, rcAdd1]; split <;> split <;> split <;> split <;> split <;> omega
  refine hExt (rt, cvP, indP, cidxP, npP, nfP, ()) m Q X
    (v2_mkCtorExt_step (by decide) (by simp; decide) (by simp) (by simp; decide) hFr
      (hBag ▸ hInv) (hBag ▸ hInv) hm fun r H' m' hres => ?_)
  rcases hres with ⟨rfl, hle, hInv', hm'⟩ | ⟨hr0, hsub, hInv', hc, hrc, hm'⟩
  · exact hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hInv') (fun h => absurd rfl h) hm'
  · exact hQ r H' m' hsub.to_on (by rw [ite_eq_right hr0]; exact hInv')
      (fun _ => ⟨⟨cvP, indP, cidxP, npP, nfP, hc, c2_cval_mono hsub hcv,
        liveNameIn_mono hsub hind, lkNatTwoZone_mono hsub.to_lkHeapMono hcidx,
        lkNatTwoZone_mono hsub.to_lkHeapMono hnp, lkNatTwoZone_mono hsub.to_lkHeapMono hnf⟩,
        hrc⟩) hm'

/-- Direct `sfCanonΓL1` discharge of `lk_rec_rule_mk` (`v2RecRuleMkSpec`). -/
theorem sfCanonΓL1_has_v2_rec_rule_mk (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rec_rule_mk" v2RecRuleMkSpec := by
  have hExt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rec_rule_mk" lkCvalMkExtSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set])
      (f := lk_rec_rule_mk)
      (c2_core_decl_sub_rt (c2_obj_sub_core (by sub_spine_c2)) (by sub_spine_c2))
      (c2_allLive (by decide)) lk_rec_rule_mk_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) fun xs m Q hs =>
        lk_rec_rule_mk_ext_wp _ (c2_has_dec_extCore ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd) xs m Q _ hs
  rintro ⟨rt, ctP, nfP, rhsP, ⟨⟩⟩ m Q X
    ⟨H, ext, R, ctN, nf, rhsE, F, hInv, hFr, hct, hnf, hrhs, hm, hQ⟩
  have hBag : rcAddList R [ctP, nfP, rhsP] = rcAdd1 (rcAdd1 (rcAdd1 R ctP) nfP) rhsP := by
    funext q; simp only [rcAddList, rcAdd1]; split <;> split <;> split <;> omega
  refine hExt (rt, ctP, nfP, rhsP, ()) m Q X
    (v2_mkCtorExt_step (by decide) (by simp; decide) (by simp) (by simp; decide) hFr
      (hBag ▸ hInv) (hBag ▸ hInv) hm fun r H' m' hres => ?_)
  rcases hres with ⟨rfl, hle, hInv', hm'⟩ | ⟨hr0, hsub, hInv', hc, _, hm'⟩
  · exact hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hInv') (fun h => absurd rfl h) hm'
  · exact hQ r H' m' hsub.to_on (by rw [ite_eq_right hr0]; exact hInv')
      (fun _ => ⟨ctP, nfP, rhsP, hc, liveNameIn_mono hsub hct,
        lkNatTwoZone_mono hsub.to_lkHeapMono hnf, liveExprIn_mono hsub hrhs⟩) hm'

/-- Direct `sfCanonΓL1` discharge of `lk_rec_val_mk` (`v2RecValMkSpec`). -/
theorem sfCanonΓL1_has_v2_rec_val_mk (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rec_val_mk" v2RecValMkSpec := by
  have hExt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rec_val_mk" lkRecValMkExtSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint8])
      (f := lk_rec_val_mk)
      (c2_core_decl_sub_rt (c2_obj_sub_core (by sub_spine_c2)) (by sub_spine_c2))
      (c2_allLive (by decide)) lk_rec_val_mk_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) fun xs m Q hs =>
        lk_rec_val_mk_ext_wp _ (c2_has_dec_extCore ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd)
          (FullWpL1Env.sfCanonΓL1_has_ctor_set_u8 ro hnd) xs m Q _ hs
  rintro ⟨rt, cvP, allP, npP, niP, nmP, ⟨⟩⟩ m Q X
    ⟨H, ext, R, cv, allN, np, ni, nm, F, hInv, hFr, hcv, hall, hnp, hni, hnm, hm, hQ⟩
  have hBagD : rcAddList R [cvP, allP, npP, niP, nmP] =
      rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R cvP) allP) npP) niP) nmP := by
    funext q; simp only [rcAddList, rcAdd1]; split <;> split <;> split <;> split <;> split <;> omega
  have hBagO : rcAddList R [cvP, allP, npP, niP, nmP, 1#64, 1#64] =
      rcAdd1 (rcAdd1 (rcAddList R [cvP, allP, npP, niP, nmP]) 1#64) 1#64 := by
    funext q; simp only [rcAddList, rcAdd1]
    split <;> split <;> split <;> split <;> split <;> split <;> omega
  have hInvD : v2HeapInv H (rcAddList R [cvP, allP, npP, niP, nmP]) := hBagD ▸ hInv
  have hInvO : v2HeapInv H (rcAddList R [cvP, allP, npP, niP, nmP, 1#64, 1#64]) :=
    hBagO ▸ v2HeapInv_add_scalar
      (v2HeapInv_add_scalar hInvD (Or.inr (by decide))) (Or.inr (by decide))
  refine hExt (rt, cvP, allP, npP, niP, nmP, ()) m Q X
    (v2_mkCtorExt_step (by decide) (by simp; decide) (by simp) (by simp; decide) hFr hInvD hInvO hm
      fun r H' m' hres => ?_)
  rcases hres with ⟨rfl, hle, hInv', hm'⟩ | ⟨hr0, hsub, hInv', hc, hrc, hm'⟩
  · exact hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hInv') (fun h => absurd rfl h) hm'
  · exact hQ r H' m' hsub.to_on (by rw [ite_eq_right hr0]; exact hInv')
      (fun _ => ⟨⟨cvP, allP, npP, niP, nmP, 1#64, 1#64, hc, c2_cval_mono hsub hcv,
        c2_listName_mono hsub hall, lkNatTwoZone_mono hsub.to_lkHeapMono hnp,
        lkNatTwoZone_mono hsub.to_lkHeapMono hni, lkNatTwoZone_mono hsub.to_lkHeapMono hnm,
        Or.inl (Or.inl ⟨by decide, rfl⟩), rfl⟩, hrc⟩) hm'

private theorem c2_v2CinfoMk_of_wrap1 {α : Type}
    {ValReal : LkHeapMap → α → BitVec 64 → Prop} {toCInfo : α → LkConstInfo} {tag : Nat}
    (htag : tag ≤ lkMaxCtorTag)
    (hWrap : ∀ {H H' : LkHeapMap} {p vP : BitVec 64} {v : α},
      H ⊆_heap H' → LkTwoZoneCtor H' LkPersistMap.empty p tag [vP] [] →
      ValReal H v vP → LiveCInfoIn H' p (toCInfo v))
    {xs m Q X} (h : v2CinfoMkSpec ValReal toCInfo xs m Q X) :
    lkWrap1ExtSpec tag xs m Q X := by
  rcases xs with ⟨rt, vP, ⟨⟩⟩
  rcases h with ⟨H, ext, R, v, F, hInv, hFr, hv, hm, hQ⟩
  have hBag : rcAddList R [vP] = rcAdd1 R vP := by funext q; simp [rcAddList]
  refine v2_mkCtorExt_step htag (by simp; decide) (by simp) (by simp; decide) hFr
    (hBag ▸ hInv) (hBag ▸ hInv) hm fun r H' m' hres => ?_
  rcases hres with ⟨rfl, hle, hInv', hm'⟩ | ⟨hr0, hsub, hInv', hc, _, hm'⟩
  · exact hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hInv') (fun h => absurd rfl h) hm'
  · exact hQ r H' m' hsub.to_on (by rw [ite_eq_right hr0]; exact hInv')
      (fun _ => hWrap hsub hc hv) hm'

/-- Direct `sfCanonΓL1` discharge of `lk_cinfo_mk_ax` (`v2CinfoMkSpec`). -/
theorem sfCanonΓL1_has_v2_cinfo_mk_ax (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_ax"
      (v2CinfoMkSpec (fun H v p => LkAxiomVal.Realizes H LkPersistMap.empty v p)
        LkConstInfo.axInfo) := by
  have hExt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_ax" (lkWrap1ExtSpec 0) :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_cinfo_mk_tag]) (f := lk_cinfo_mk_ax)
      (c2_core_decl_sub_rt (cs := []) (List.nil_sublist _) (by sub_spine_c2))
      (c2_allLive (by decide)) lk_cinfo_mk_ax_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) fun ⟨rt, v, ⟨⟩⟩ m Q hs => by
        dsimp [lk_cinfo_mk_ax]; unfold Func.wp lk_cinfo_mk_ax_body
        apply wp_call_of_spec; apply sfCanonΓL1_has_cinfo_mk_tag_ext ro hnd
        dsimp only [vals, Arg.val, lkCinfoMkTagExtSpec]; rw [ite_eq_right (by decide)]; exact hs
  intro xs m Q X hs
  refine hExt xs m Q X (c2_v2CinfoMk_of_wrap1 (by decide) (fun hsub hc hv => ?_) hs)
  rcases hv with ⟨cvp, hcvc, hcv⟩
  exact ⟨_, hc, ⟨cvp, lkTwoZoneCtor_mono hsub.to_lkHeapMono hcvc, c2_cval_mono hsub hcv⟩⟩

/-- Direct `sfCanonΓL1` discharge of `lk_cinfo_mk_induct` (`v2CinfoMkSpec`). -/
theorem sfCanonΓL1_has_v2_cinfo_mk_induct (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_induct"
      (v2CinfoMkSpec (fun H iv p => LkInductiveVal.Realizes H LkPersistMap.empty iv p)
        LkConstInfo.inductInfo) := by
  have hExt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_induct" (lkWrap1ExtSpec 5) :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_cinfo_mk_tag]) (f := lk_cinfo_mk_induct)
      (c2_core_decl_sub_rt (cs := []) (List.nil_sublist _) (by sub_spine_c2))
      (c2_allLive (by decide)) lk_cinfo_mk_induct_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) fun ⟨rt, v, ⟨⟩⟩ m Q hs => by
        dsimp [lk_cinfo_mk_induct]; unfold Func.wp lk_cinfo_mk_induct_body
        apply wp_call_of_spec; apply sfCanonΓL1_has_cinfo_mk_tag_ext ro hnd
        dsimp only [vals, Arg.val, lkCinfoMkTagExtSpec]; rw [ite_eq_right (by decide)]; exact hs
  intro xs m Q X hs
  refine hExt xs m Q X (c2_v2CinfoMk_of_wrap1 (by decide) (fun hsub hc hv => ?_) hs)
  rcases hv with ⟨hir, cvp, npp, nip, ap, cp, nnp, hivc, hcv, hnp, hni, ha, hct, hnn⟩
  exact ⟨_, hc, ⟨hir, cvp, npp, nip, ap, cp, nnp, lkTwoZoneCtor_mono hsub.to_lkHeapMono hivc,
    c2_cval_mono hsub hcv, lkNatTwoZone_mono hsub.to_lkHeapMono hnp,
    lkNatTwoZone_mono hsub.to_lkHeapMono hni, c2_listName_mono hsub ha,
    c2_listName_mono hsub hct, lkNatTwoZone_mono hsub.to_lkHeapMono hnn⟩⟩

/-- Direct `sfCanonΓL1` discharge of `lk_cinfo_mk_ctor` (`v2CinfoMkSpec`). -/
theorem sfCanonΓL1_has_v2_cinfo_mk_ctor (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_ctor"
      (v2CinfoMkSpec (fun H cv p => LkConstructorVal.Realizes H LkPersistMap.empty cv p)
        LkConstInfo.ctorInfo) := by
  have hExt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_ctor" (lkWrap1ExtSpec 6) :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_cinfo_mk_tag]) (f := lk_cinfo_mk_ctor)
      (c2_core_decl_sub_rt (cs := []) (List.nil_sublist _) (by sub_spine_c2))
      (c2_allLive (by decide)) lk_cinfo_mk_ctor_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) fun ⟨rt, v, ⟨⟩⟩ m Q hs => by
        dsimp [lk_cinfo_mk_ctor]; unfold Func.wp lk_cinfo_mk_ctor_body
        apply wp_call_of_spec; apply sfCanonΓL1_has_cinfo_mk_tag_ext ro hnd
        dsimp only [vals, Arg.val, lkCinfoMkTagExtSpec]; rw [ite_eq_right (by decide)]; exact hs
  intro xs m Q X hs
  refine hExt xs m Q X (c2_v2CinfoMk_of_wrap1 (by decide) (fun hsub hc hv => ?_) hs)
  rcases hv with ⟨cvp, ip, cip, npp, nfp, hcvc, hcv, hi, hci, hnp, hnf⟩
  exact ⟨_, hc, ⟨cvp, ip, cip, npp, nfp, lkTwoZoneCtor_mono hsub.to_lkHeapMono hcvc,
    c2_cval_mono hsub hcv, liveNameIn_mono hsub hi, lkNatTwoZone_mono hsub.to_lkHeapMono hci,
    lkNatTwoZone_mono hsub.to_lkHeapMono hnp, lkNatTwoZone_mono hsub.to_lkHeapMono hnf⟩⟩

/-- Direct `sfCanonΓL1` discharge of `lk_cinfo_mk_rec` (`v2CinfoMkSpec`). -/
theorem sfCanonΓL1_has_v2_cinfo_mk_rec (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo) := by
  have hExt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_rec" (lkWrap1ExtSpec 7) :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_cinfo_mk_tag]) (f := lk_cinfo_mk_rec)
      (c2_core_decl_sub_rt (cs := []) (List.nil_sublist _) (by sub_spine_c2))
      (c2_allLive (by decide)) lk_cinfo_mk_rec_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) fun ⟨rt, v, ⟨⟩⟩ m Q hs => by
        dsimp [lk_cinfo_mk_rec]; unfold Func.wp lk_cinfo_mk_rec_body
        apply wp_call_of_spec; apply sfCanonΓL1_has_cinfo_mk_tag_ext ro hnd
        dsimp only [vals, Arg.val, lkCinfoMkTagExtSpec]; rw [ite_eq_right (by decide)]; exact hs
  intro xs m Q X hs
  refine hExt xs m Q X (c2_v2CinfoMk_of_wrap1 (by decide) (fun hsub hc hv => ?_) hs)
  rcases hv with ⟨cvp, ap, npp, nip, nmp, nminp, rp, hrvc, hcv, ha, hnp, hni, hnm, hnmin, hrs⟩
  exact ⟨_, hc, ⟨cvp, ap, npp, nip, nmp, nminp, rp, lkTwoZoneCtor_mono hsub.to_lkHeapMono hrvc,
    c2_cval_mono hsub hcv, c2_listName_mono hsub ha, lkNatTwoZone_mono hsub.to_lkHeapMono hnp,
    lkNatTwoZone_mono hsub.to_lkHeapMono hni, lkNatTwoZone_mono hsub.to_lkHeapMono hnm,
    lkNatTwoZone_mono hsub.to_lkHeapMono hnmin, c2_listRule_mono hsub hrs⟩⟩

end

#assert_std3 lkDecChainExtSpec
#assert_std3 lkMkCtorExtSpec
#assert_std3 v2_decChainExt_step
#assert_std3 v2_mkCtorExt_step
#assert_std3 lkCvalMkExtSpec
#assert_std3 lk_cval_mk_ext_wp
#assert_std3 lkAxValMkExtSpec
#assert_std3 lk_ax_val_mk_ext_wp
#assert_std3 lkInductValMkExtSpec
#assert_std3 lk_induct_val_mk_ext_wp
#assert_std3 lkCtorValMkExtSpec
#assert_std3 lk_ctor_val_mk_ext_wp
#assert_std3 lk_rec_rule_mk_ext_wp
#assert_std3 lkRecValMkExtSpec
#assert_std3 lk_rec_val_mk_ext_wp
#assert_std3 lkCinfoMkTagExtSpec
#assert_std3 lkWrap1ExtSpec
#assert_std3 lk_cinfo_mk_tag_ext_wp
#assert_std3 sfCanonΓL1_has_v2_cval_mk
#assert_std3 sfCanonΓL1_has_v2_ax_val_mk
#assert_std3 sfCanonΓL1_has_v2_induct_val_mk
#assert_std3 sfCanonΓL1_has_v2_ctor_val_mk
#assert_std3 sfCanonΓL1_has_v2_rec_rule_mk
#assert_std3 sfCanonΓL1_has_v2_rec_val_mk
#assert_std3 sfCanonΓL1_has_v2_cinfo_mk_ax
#assert_std3 sfCanonΓL1_has_v2_cinfo_mk_induct
#assert_std3 sfCanonΓL1_has_v2_cinfo_mk_ctor
#assert_std3 sfCanonΓL1_has_v2_cinfo_mk_rec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Ctors
