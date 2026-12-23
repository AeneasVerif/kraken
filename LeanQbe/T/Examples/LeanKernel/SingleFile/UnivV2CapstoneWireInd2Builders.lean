/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Ctors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — `lk_mk_rec_name`, `lk_level_mk_param`, `lk_level_lparams_to_levels`,
& `lk_name_mk_num` (`SingleFile/UnivV2CapstoneWireInd2Builders`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Discharges the remaining `3` `v2HeapInv` name/level builder obligations of `v2SimpleIndL12ExternsOk`
(`lk_mk_rec_name`, `lk_level_mk_param`, `lk_level_lparams_to_levels`) plus reusable exact-RC
`lk_name_mk_num` (`v2NameMkNumSpec`) directly from compiled C0 WPs in `sfCanonΓL1 lkSfRtLiveMod ro`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Builders

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsLeanObjDec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ExprEq Core.Abstract Core.Name Core.Level
open Core.ProofsTwoZone Core.ProofsNameLevelCtors Core.ProofsCoreAlgLevel
open Env.Decl Env.Spec Env.ProofsDecl Env.ProofsDeclCtors
open Kernel Wp FullWpCanon FullWpEmbed FullWpBadHdr FullWpL1Env FullWpL1Env2
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpSpecs
open UnivDeclStepTotalSafeDec
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_to_liveHeapInv
  lkTwoZoneExt_unpack_mh lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivAlgExprWpBase (rcAddList)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2CapstoneWireInd2Ctors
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
    throwError "SingleFile.UnivV2CapstoneWireInd2Builders leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private meta def flattenConsB2 (fuel : Nat) (e0 : Lean.Expr) :
    Lean.MetaM (Option (List Lean.Expr)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let e := e0.consumeMData
    if e.isAppOf ``List.nil then return some []
    else if e.isAppOfArity ``List.cons 3 then
      let some tl ← flattenConsB2 fuel (e.getArg! 2) | return none
      return some (e.getArg! 1 :: tl)
    else if e.isAppOfArity ``HAppend.hAppend 6 then
      let some a ← flattenConsB2 fuel (e.getArg! 4) | return none
      let some b ← flattenConsB2 fuel (e.getArg! 5) | return none
      return some (a ++ b)
    else if e.isAppOfArity ``List.append 3 then
      let some a ← flattenConsB2 fuel (e.getArg! 1) | return none
      let some b ← flattenConsB2 fuel (e.getArg! 2) | return none
      return some (a ++ b)
    else if e.isAppOfArity ``LeanQbe.T.Module.fns 1 then
      if let some m' ← Lean.Meta.unfoldDefinition? (e.getArg! 0) then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← flattenConsB2 fuel (m'.getAppArgs[0]!)
      return none
    else if let .proj _ 0 m := e then
      if let some m' ← Lean.Meta.unfoldDefinition? m then
        if m'.isAppOf ``LeanQbe.T.Module.mk then
          return ← flattenConsB2 fuel (m'.getAppArgs[0]!)
      return none
    else if e.isConst then
      if let some e' ← Lean.Meta.unfoldDefinition? e then
        return ← flattenConsB2 fuel e'
      return none
    else return none

private meta def mkListExprB2 (u : Lean.Level) (elTy : Lean.Expr) : List Lean.Expr → Lean.Expr
  | [] => Lean.mkApp (.const ``List.nil [u]) elTy
  | x :: xs => Lean.mkApp3 (.const ``List.cons [u]) elTy x (mkListExprB2 u elTy xs)

private meta def proveSublistLinearB2 (u : Lean.Level) (elTy : Lean.Expr) :
    List Lean.Expr → List Lean.Expr → Option Lean.Expr
  | [], [] => some (Lean.mkApp (.const ``List.Sublist.slnil [u]) elTy)
  | [], y :: ys => do
    let p ← proveSublistLinearB2 u elTy [] ys
    return Lean.mkApp5 (.const ``List.Sublist.cons [u]) elTy
      (mkListExprB2 u elTy []) (mkListExprB2 u elTy ys) y p
  | _ :: _, [] => none
  | x :: xs, y :: ys =>
    if x.consumeMData == y.consumeMData then do
      let p ← proveSublistLinearB2 u elTy xs ys
      return Lean.mkApp5 (.const ``List.Sublist.cons_cons [u]) elTy
        (mkListExprB2 u elTy xs) (mkListExprB2 u elTy ys) y p
    else do
      let p ← proveSublistLinearB2 u elTy (x :: xs) ys
      return Lean.mkApp5 (.const ``List.Sublist.cons [u]) elTy
        (mkListExprB2 u elTy (x :: xs)) (mkListExprB2 u elTy ys) y p

local elab "sub_spine_b2" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← g.getType
  if !ty.isAppOfArity ``List.Sublist 3 then
    throwError "sub_spine_b2: expected List.Sublist, got {ty}"
  let elTy := ty.getArg! 0; let lhs := ty.getArg! 1; let rhs := ty.getArg! 2
  let u ← Lean.Meta.getLevel elTy
  let u' := match u with | .succ v => v | _ => .zero
  let some xs ← flattenConsB2 200 lhs | throwError "sub_spine_b2: cannot flatten lhs"
  let some ys ← flattenConsB2 200 rhs | throwError "sub_spine_b2: cannot flatten rhs"
  let some pf ← pure (proveSublistLinearB2 u' elTy xs ys)
    | throwError "sub_spine_b2: lhs is not an ordered sublist of rhs"
  g.assign pf

private def b2LiveNames : List Sym :=
  [ "c0_mheap_malloc", "c0_mheap_free"
  , "lk_inc", "lk_dec", "lk_alloc_ctor", "lk_ctor_get", "lk_ctor_set"
  , "lk_ctor_set_uint64", "lk_alloc_string"
  , "lk_mix_hash", "lk_name_hash", "lk_name_num_hash_part", "lk_name_mk_str", "lk_name_mk_num"
  , "lk_list_cons", "lk_level_mk_data", "lk_level_mk_param", "lk_level_lparams_to_levels"
  , "lk_mk_rec_name" ]

private theorem b2LiveNames_all_live : b2LiveNames.all sfIsLiveName = true := by t_kernel_rfl

private theorem b2_allLive {fs : List Fn}
    (h : (fs.map Fn.name).all (fun nm => b2LiveNames.contains nm) = true) :
    (fs.map Fn.name).all sfIsLiveName = true :=
  List.all_eq_true.mpr fun nm hnm =>
    List.all_eq_true.mp b2LiveNames_all_live nm
      (List.contains_iff_mem.mp (List.all_eq_true.mp h nm hnm))

private theorem b2_dbFns_len : lkDecodeBridgeExtraFns.length = 141 := by t_kernel_rfl
private theorem b2_dbSpecs_len : lkDecodeBridgeExtraSpecs.length = 141 := by t_kernel_rfl

private theorem b2_has_db_extra (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (k : Nat) (hk0 : k < 141) (f : Fn)
    (hf : lkDecodeBridgeExtraFns[k]'(b2_dbFns_len.symm ▸ hk0) = f)
    (hlive : b2LiveNames.contains f.name = true) {S : Spec f.as f.rs}
    (hspec : lkDecodeBridgeExtraSpecs[k]'(b2_dbSpecs_len.symm ▸ hk0) =
      ⟨f.name, f.as, f.rs, S, false⟩) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X hs =>
  sfCanonΓL1_embeds_decodeBridge ro hnd f
    (List.mem_append_right _ (hf ▸ List.getElem_mem (b2_dbFns_len.symm ▸ hk0)))
    (List.all_eq_true.mp b2LiveNames_all_live _ (List.contains_iff_mem.mp hlive)) xs m Q X X
    (Env.Sat.has_of_noExit_false lkDecodeBridgeEnv_sat
      (List.mem_append_right _ (hspec ▸ List.getElem_mem (b2_dbSpecs_len.symm ▸ hk0)))
      rfl xs m Q X hs)

private theorem b2_has_dec_extCore (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec :=
  fun xs m Q X hs => sfCanonΓL1_has_dec_ext_or_decode ro hnd xs m Q X (Or.inl hs)

private theorem b2_core_decl_sub_rt {cs ds : List Fn}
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

private theorem b2_bv64_add_assoc_eq (o a b c : BitVec 64) (h : a + b = c) :
    o + a + b = o + c := by rw [BitVec.add_assoc, h]

private theorem b2_ctor_slot_addr (p : BitVec 64) (i : BitVec 32) (off : BitVec 64)
    (h : 8#64 + (i.setWidth 64 <<< 3) = off) :
    p + 8#64 + (i.setWidth 64 <<< 3) = p + off := by rw [BitVec.add_assoc, h]

private theorem b2_ctor_u8_addr (p : BitVec 64) (off : BitVec 32) (tot : BitVec 64)
    (h : 8#64 + off.setWidth 64 = tot) : p + 8#64 + off.setWidth 64 = p + tot := by
  rw [BitVec.add_assoc, h]

private theorem b2_region_split_byte {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpos : 0 < n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ F) m) :
    ∃ b : BitVec 8, (cell (t := i8) p b ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m := by
  rw [region_split_at (a := 1) hpos hfit] at hm
  exact sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 1) h)
    (by framecalc using hm : (region p 1 ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m))

private theorem b2_region_to_cell64 {a : BitVec 64} {m : Mem 64} (h : region a 8 m) :
    ∃ v : BitVec 64, cell64 a v m := by
  obtain ⟨v, hv⟩ := region_to_cell_bits (b := 8) h
  exact ⟨v, by rwa [cell64_eq_cell]⟩

private theorem b2_reach_mono_rcAdd1 {H : LkHeapMap} {R : BitVec 64 → Nat} {x q : BitVec 64}
    (h : HeapReach H (rcSupp R) q) : HeapReach H (rcSupp (rcAdd1 R x)) q :=
  heapReach_mono_roots (fun p hp => by simp only [rcSupp, rcAdd1] at hp ⊢; split <;> omega) h

private theorem b2_ctor1_u64_pay_eq (p a w : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [a] (scalarToBytes i64 w)).atPtr p cap =
      (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) w ⋆ region (p + 24#64) (cap - 24)) := by
  funext m0; apply propext; dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_nil, sep_emp]
  have hsc : bytes (p + 16#64) (scalarToBytes i64 w) = cell64 (p + 16#64) w := rfl
  have ha1 : p + BitVec.ofNat 64 (8 + [a].length * 8) = p + 16#64 := rfl
  have ha2 : p + BitVec.ofNat 64 (8 + [a].length * 8 + (scalarToBytes i64 w).length) =
      p + 24#64 := by rw [show [a].length = 1 from rfl, scalarToBytes_length]; rfl
  have hs1 : 8 + [a].length * 8 + (scalarToBytes i64 w).length = 24 := by
    rw [show [a].length = 1 from rfl, scalarToBytes_length]; rfl
  rw [ha1, ha2, hs1, hsc]

private theorem b2_ctor2_u64_pay_eq (p a b w : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [a, b] (scalarToBytes i64 w)).atPtr p cap =
      (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) b ⋆ cell64 (p + 24#64) w ⋆
       region (p + 32#64) (cap - 32)) := by
  funext m0; apply propext; dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_cons, array64_nil, sep_emp]
  have hsc : bytes (p + 24#64) (scalarToBytes i64 w) = cell64 (p + 24#64) w := rfl
  have ha1 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : p + BitVec.ofNat 64 (8 + [a, b].length * 8) = p + 24#64 := rfl
  have ha3 : p + BitVec.ofNat 64 (8 + [a, b].length * 8 + (scalarToBytes i64 w).length) =
      p + 32#64 := by rw [show [a, b].length = 2 from rfl, scalarToBytes_length]; rfl
  have hs1 : 8 + [a, b].length * 8 + (scalarToBytes i64 w).length = 32 := by
    rw [show [a, b].length = 2 from rfl, scalarToBytes_length]; rfl
  rw [ha1, ha2, ha3, hs1, hsc]

private theorem b2_extFramed_insert_raw {ext : AllocMap} {p : BitVec 64} {cap : Nat}
    {P F : Mem 64 → Prop} (hdom : ∀ m, P m → p ∈ m) (hFr : LkExtFramed ext F) :
    LkExtFramed (AllocMap.insert ext p cap) (P ⋆ F) := by
  intro q c hqc m hm
  obtain ⟨mP, mF, hu, _, hP, hF⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]
  by_cases hqp : q = p
  · subst hqp; exact Or.inl (hdom mP hP)
  · simp only [AllocMap.insert, hqp, ↓reduceIte] at hqc
    exact Or.inr (hFr q c hqc mF hF)

private theorem b2_region_split_array64 :
    ∀ {p : BitVec 64} (n : Nat) {F : Mem 64 → Prop} {m : Mem 64},
      n * 8 ≤ 2 ^ 64 → (region p (n * 8) ⋆ F) m →
      ∃ vs : List (BitVec 64), vs.length = n ∧ (array64 p vs ⋆ F) m
  | _, 0, _, _, _, hm => ⟨[], rfl, by simpa [region_zero, array64_nil] using hm⟩
  | p, n + 1, F, m, hfit, hm => by
    rw [show (n + 1) * 8 = 8 + n * 8 by omega] at hm
    rw [region_split_at (a := 8) (by omega) (by omega)] at hm
    rw [show 8 + n * 8 - 8 = n * 8 by omega] at hm
    obtain ⟨v0, hm0⟩ := sep_ex_l.mp (sep_mono (fun _ h => b2_region_to_cell64 h)
      (by framecalc using hm : (region p 8 ⋆ (region (p + 8#64) (n * 8) ⋆ F)) m))
    change (cell64 p v0 ⋆ (region (p + 8#64) (n * 8) ⋆ F)) m at hm0
    obtain ⟨vs, hlen, hm1⟩ := b2_region_split_array64 n (by omega)
      (by framecalc using hm0 : (region (p + 8#64) (n * 8) ⋆ (cell64 p v0 ⋆ F)) m)
    exact ⟨v0 :: vs, by simp [hlen], by rw [array64_cons]; framecalc using hm1⟩

private theorem b2_array64_extract :
    ∀ {p : BitVec 64} (xs : List (BitVec 64)) (i : Nat) (hi : i < xs.length)
      {F : Mem 64 → Prop} {m : Mem 64},
      (array64 p xs ⋆ F) m →
      ∃ R : Mem 64 → Prop,
        (cell64 (p + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆ R) m ∧
        ∀ v m', (cell64 (p + BitVec.ofNat 64 (i * 8)) v ⋆ R) m' →
          (array64 p (xs.set i v) ⋆ F) m'
  | _, [], _, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | p, x :: xs, 0, _, F, m, hm => by
    rw [array64_cons] at hm
    refine ⟨array64 (p + 8#64) xs ⋆ F,
      by simp only [Nat.zero_mul, BitVec.add_zero]; fperm hm,
      fun v m' hm' => by
        simp only [List.set_cons_zero, array64_cons]
        simp only [Nat.zero_mul, BitVec.add_zero] at hm'; fperm hm'⟩
  | p, x :: xs, i + 1, hi, F, m, hm => by
    rw [array64_cons] at hm
    obtain ⟨R, hR, hRep⟩ := b2_array64_extract xs i (Nat.lt_of_succ_lt_succ hi)
      (by fperm hm : (array64 (p + 8#64) xs ⋆ (cell64 p x ⋆ F)) m)
    have hadd : p + 8#64 + BitVec.ofNat 64 (i * 8) = p + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [show (i + 1) * 8 = 8 + i * 8 by omega, Nat.add_mod_mod]
    rw [hadd] at hR
    refine ⟨R, hR, fun v m' hm' => ?_⟩
    have hm1 := hRep v m' (by rwa [hadd])
    simp only [List.set_cons_succ, array64_cons]; fperm hm1

private theorem b2_heapReach_mono_on {H H' : LkHeapMap} {R : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H R) H H') {q : BitVec 64} (hq : HeapReach H R q) :
    HeapReach H' R q := by
  induction hq with
  | root hr => exact TwoZoneReach.root hr
  | @step x y hx he ih =>
    refine TwoZoneReach.step ih ?_
    rcases he with ⟨t, os, sc, hc, hm⟩ |
      ⟨es, ⟨hx0, hxns, ⟨ox, ac, hox, hsz, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hm⟩
    · exact Or.inl ⟨t, os, sc, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hx hc, hm⟩
    · obtain ⟨ox', hox', hpay', htag', _, _⟩ := hle x ox hx hox
      exact Or.inr ⟨es, ⟨hx0, hxns, Or.inl ⟨ox', ac, hox', by rw [htag']; exact hsz,
        hpay'.trans hpay⟩⟩, hm⟩
    · cases hpe

private theorem b2_bytes4_rec (s : BitVec 64) :
    bytes (s + 32#64) [114, 101, 99, 0] =
      (cell (t := i8) (s + 32#64) 114#8 ⋆ cell (t := i8) (s + 33#64) 101#8 ⋆
       cell (t := i8) (s + 34#64) 99#8 ⋆ cell (t := i8) (s + 35#64) 0#8) := by
  have h1b : ∀ (a : BitVec 64) (b : BitVec 8), cell (t := i8) a b = bytes a [UInt8.ofBitVec b] := by
    intro a b; unfold cell bytes; dsimp only [Ty.bytes, Ty.size, toBits, scalarToBytes]
    have hto : ∀ x : BitVec 8, Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [UInt8.ofBitVec x] :=
      by decide
    rw [hto b]
  rw [h1b (s + 32#64) 114#8, h1b (s + 33#64) 101#8, h1b (s + 34#64) 99#8, h1b (s + 35#64) 0#8]
  have hs1 : s + 32#64 + BitVec.ofNat 64 [114].length = s + 33#64 :=
    b2_bv64_add_assoc_eq s 32#64 1#64 33#64 (by decide)
  have hs2 : s + 32#64 + BitVec.ofNat 64 [114, 101].length = s + 34#64 :=
    b2_bv64_add_assoc_eq s 32#64 2#64 34#64 (by decide)
  have hs3 : s + 32#64 + BitVec.ofNat 64 [114, 101, 99].length = s + 35#64 :=
    b2_bv64_add_assoc_eq s 32#64 3#64 35#64 (by decide)
  calc
    bytes (s + 32#64) [114, 101, 99, 0]
      = bytes (s + 32#64) [114, 101, 99] ⋆ bytes (s + 35#64) [0] := by
          unfold bytes
          rw [show ([114, 101, 99, 0] : List UInt8) = [114, 101, 99] ++ [0] from rfl,
            ← hs3]; exact Mem.At_append_sep [114, 101, 99] [0] (s + 32#64) (by decide)
    _ = (bytes (s + 32#64) [114, 101] ⋆ bytes (s + 34#64) [99]) ⋆ bytes (s + 35#64) [0] := by
          congr 1; unfold bytes
          rw [show ([114, 101, 99] : List UInt8) = [114, 101] ++ [99] from rfl,
            ← hs2]; exact Mem.At_append_sep [114, 101] [99] (s + 32#64) (by decide)
    _ = ((bytes (s + 32#64) [114] ⋆ bytes (s + 33#64) [101]) ⋆ bytes (s + 34#64) [99]) ⋆
          bytes (s + 35#64) [0] := by
          congr 2; unfold bytes
          rw [show ([114, 101] : List UInt8) = [114] ++ [101] from rfl,
            ← hs1]; exact Mem.At_append_sep [114] [101] (s + 32#64) (by decide)
    _ = bytes (s + 32#64) [114] ⋆ bytes (s + 33#64) [101] ⋆ bytes (s + 34#64) [99] ⋆
          bytes (s + 35#64) [0] := by ac_rfl

private theorem b2_has_list_cons_v2_lvl (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_cons" (v2ListConsSpec LiveLevelIn) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkObj_fns := by sub_spine_b2
  have hL : List.Sublist [lk_list_cons] lkLevelCore_fns := by sub_spine_b2
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set] ++ [lk_list_cons])
      lkCoreFullMod.fns := by
    have hNm : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkNameMod.fns := by
      dsimp only [lkNameMod, lkMpzBridgeMod]
      exact (((hO.trans (List.sublist_append_right _ _)).trans
        (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _))
    have hLf : List.Sublist [lk_list_cons] lkLevel_fns := by
      dsimp only [lkLevel_fns]
      exact (hL.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
    have hLv : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set] ++ [lk_list_cons])
        lkLevelMod.fns := hNm.append hLf
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod]
    exact hLv.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))
  let Scons : Spec [i64, i64, i64] [i64] :=
    fun (rt, hd, tl, ()) m Q _ => lkMkCtorExtSpec rt 1 [hd, tl] [] [hd, tl] m Q
  have hExt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_cons" Scons :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set]) (f := lk_list_cons)
      (lkCore_sub_rtCoreEnv_d2 hCore) (b2_allLive (by decide)) lk_list_cons_wf
      (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      fun ⟨rt, hd, tl, ⟨⟩⟩ m Q ⟨regs, live, rm, R, hm, hOom, hQ⟩ => by
        dsimp [lk_list_cons]; unfold Func.wp lk_list_cons_body
        apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd
        dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
        rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
        refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
        rcases hres with ⟨rfl, hoom, hm1⟩ |
            ⟨regs', cap, hgeom, hp0, hpAl, hpNs, halLe, hcapEq, _, _, _, hpNone, hm1⟩
        · sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply b2_has_dec_extCore ro hnd; dsimp only [vals, Arg.val]
            refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply b2_has_dec_extCore ro hnd; dsimp only [vals, Arg.val]
              refine lkDecExtCoreSpec_mono hd2 fun _ m3 hq => ?_
              dsimp only [lkDecChainExtSpec] at hq; clear hQ; sym => fsteps
        · change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
            lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
            region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
          simp only [array64, sep_emp, show p + 8#64 + 8 = p + 16#64 from
            b2_bv64_add_assoc_eq p 8#64 8 16#64 (by decide)] at hm1
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd
            dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [b2_ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1,
              fun m2 hm2 => ?_⟩
            rw [b2_ctor_slot_addr p 0 8#64 (by decide)] at hm2
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd
              dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, _, by rw [b2_ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
                fun m3 hm3 => ?_⟩
              rw [b2_ctor_slot_addr p 1 16#64 (by decide)] at hm3
              sym => fsteps; tactic =>
                refine ⟨regs', cap, hgeom, hp0, hpAl, hpNs, halLe, hcapEq, hpNone, ?_⟩
                dsimp only [List.length, array, array64, sep_emp] at hm3 ⊢
                rw [show p + 8#64 + 8 = p + 16#64 from
                  b2_bv64_add_assoc_eq p 8#64 8 16#64 (by decide)]; framecalc using hm3
  rintro ⟨rt, hd, tl, ⟨⟩⟩ m Q X ⟨H, ext, R, a, as, F, hInv, hFr, ha, has, hm, hQ⟩
  have hBag : rcAddList R [hd, tl] = rcAdd1 (rcAdd1 R hd) tl := by
    funext q; simp only [rcAddList, rcAdd1]; split <;> split <;> omega
  refine hExt (rt, hd, tl, ()) m Q X
    (v2_mkCtorExt_step (by decide) (by simp; decide) (by simp) (by simp; decide) hFr
      (hBag ▸ hInv) (hBag ▸ hInv) hm fun r H' m' hres => ?_)
  rcases hres with ⟨rfl, hle, hInv', hm'⟩ | ⟨hr0, hsub, hInv', hc, _, hm'⟩
  · exact hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hInv') (fun h => absurd rfl h) hm'
  · have hListMono : ∀ {xs : List LkLevel} {q : BitVec 64},
        LiveLevelsIn H q xs → LiveLevelsIn H' q xs := by
      intro xs; induction xs with
      | nil => intro _ h; exact h
      | cons _ _ ih =>
        intro _ ⟨xp, qp, hc0, hx, hxs⟩
        exact ⟨xp, qp, lkTwoZoneCtor_mono hsub.to_lkHeapMono hc0, liveLevelIn_mono hsub hx, ih hxs⟩
    exact hQ r H' m' hsub.to_on (by rw [ite_eq_right hr0]; exact hInv')
      (fun _ => ⟨hd, tl, hc, liveLevelIn_mono hsub ha, hListMono has⟩) hm'

public section

/-! ## 1. `lk_mk_rec_name`, `lk_level_mk_param`, `lk_level_lparams_to_levels`, & `lk_name_mk_num` -/

/-- Direct `sfCanonΓL1` discharge of `lk_mk_rec_name` (`v2MkRecNameSpec`). -/
theorem sfCanonΓL1_has_v2_mk_rec_name (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_mk_rec_name" v2MkRecNameSpec := by
  have h1 : List.Sublist [lk_inc, lk_alloc_string] lkObj_fns := by sub_spine_b2
  have h2 : List.Sublist [lk_name_mk_str] lkNameCore_fns := by sub_spine_b2
  have hCore : List.Sublist ([lk_inc, lk_alloc_string] ++ [lk_name_mk_str]) lkCoreFullMod.fns := by
    have ha : List.Sublist [lk_inc, lk_alloc_string] lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact (h1.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
    have hb : List.Sublist ([lk_inc, lk_alloc_string] ++ [lk_name_mk_str]) lkNameMod.fns :=
      ha.append h2
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
    exact hb.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))))
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_inc, lk_alloc_string, lk_name_mk_str])
    (f := lk_mk_rec_name) (b2_core_decl_sub_rt hCore (by sub_spine_b2))
    (b2_allLive (by decide)) lk_mk_rec_name_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) fun ⟨rt, nmP, ⟨⟩⟩ m Q hs => ?_
  rcases hs with ⟨H, ext, R, nm, F, hInv, hFr, hnm, hnmR, hm, hQ⟩
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  dsimp [lk_mk_rec_name]; unfold Func.wp lk_mk_rec_name_body
  apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_alloc_string_region ro hnd
  dsimp only [vals, Arg.val, lkAllocStringRegionSpec]; rw [ite_eq_right (by decide)]
  refine ⟨regs, live, rm, R0, hmU, fun s m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs1, cap1, hgeom, hs0, hsAl, hsNs, h36, hcapEq, _, hsNone, hm1⟩
  · have hm1TZ := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    have hq := hQ 0#64 H m1 (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hInv)
      (fun h => absurd rfl h) hm1TZ
    clear hIns hKeep hQ; sym => fsteps
  · change 36 ≤ cap1 at h36; change cap1 = allocCap 36 at hcapEq
    have hcapLt : cap1 ≤ 2 ^ 64 := by rw [hcapEq]; decide
    change (MultiHeapInv rt regs1 (AllocMap.insert live s cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
      cell64 (s + 8#64) 4#64 ⋆ cell64 (s + 16#64) 4#64 ⋆ cell64 (s + 24#64) 3#64 ⋆
      region (s + 32#64) 3 ⋆ cell (t := i8) (s + 32#64 + 4#64 - 1#64) 0#8 ⋆
      region (s + 32#64 + 4#64) (cap1 - 36) ⋆ R0) m1 at hm1
    have h35 : s + 32#64 + 4#64 - 1#64 = s + 35#64 := by bv_omega
    have h36a : s + 32#64 + 4#64 = s + 36#64 := by bv_omega
    rw [h35, h36a] at hm1
    let FK := MultiHeapInv rt regs1 (AllocMap.insert live s cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
      cell64 (s + 8#64) 4#64 ⋆ cell64 (s + 16#64) 4#64 ⋆ cell64 (s + 24#64) 3#64 ⋆
      region (s + 36#64) (cap1 - 36) ⋆ R0
    obtain ⟨b0, hm1b⟩ := b2_region_split_byte (by decide) (by decide)
      (by dsimp only [FK]; framecalc using hm1 :
        (region (s + 32#64) 3 ⋆ (cell (t := i8) (s + 35#64) 0#8 ⋆ FK)) m1)
    rw [b2_bv64_add_assoc_eq s 32#64 1#64 33#64 (by decide)] at hm1b
    obtain ⟨b1, hm1b⟩ := b2_region_split_byte (by decide) (by decide)
      (by framecalc using hm1b :
        (region (s + 33#64) 2 ⋆ (cell (t := i8) (s + 32#64) b0 ⋆
          cell (t := i8) (s + 35#64) 0#8 ⋆ FK)) m1)
    rw [b2_bv64_add_assoc_eq s 33#64 1#64 34#64 (by decide)] at hm1b
    obtain ⟨b2, hm1b⟩ := b2_region_split_byte (by decide) (by decide)
      (by framecalc using hm1b :
        (region (s + 34#64) 1 ⋆ (cell (t := i8) (s + 33#64) b1 ⋆
          cell (t := i8) (s + 32#64) b0 ⋆ cell (t := i8) (s + 35#64) 0#8 ⋆ FK)) m1)
    rw [show (1 : Nat) - 1 = 0 from rfl, region_zero, emp_sep] at hm1b
    clear hm1
    sym => fsteps_nogrp; ftactic =>
      rename_i m2 _ _ hm2
      let eoS : LkHeapObj :=
        { hdr := lkStrHdr, cap := cap1, pay := .string 4 4 3 [114, 101, 99, 0] }
      have hwfS : eoS.pay.Wf eoS.hdr eoS.cap := by
        dsimp only [eoS, LkObjPayload.Wf, lkStrHdr, lkTagString]
        exact ⟨rfl, by decide, by decide, rfl, by omega, hcapLt⟩
      have hcsS : LkObjCsSzWf eoS := fun _ _ hp => by cases hp
      have hm2Pay : (MultiHeapInv rt regs1 (AllocMap.insert live s cap1) ⋆
          lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr s eoS.hdr ⋆ eoS.pay.atPtr s cap1 ⋆ R0) m2 := by
        dsimp only [eoS, LkObjPayload.atPtr, FK] at hm2 ⊢; rw [b2_bytes4_rec]; framecalc using hm2
      obtain ⟨hsHnone, hm2TZ⟩ := hIns s cap1 regs1 m2 eoS.hdr eoS.pay hgeom hs0 hsAl hsNs
        (by dsimp only [eoS, lkStrHdr]; decide) hsNone hwfS rfl hm2Pay
      have ⟨hle1, hInv1⟩ := v2HeapInv_insert_fresh_steal (R := R) (cs := [])
        (by simpa [rcAddList] using hInv) hs0 hsNs hsHnone rfl rfl (fun _ _ _ _ _ h => by cases h)
        hcsS (fun _ h => by cases h)
        (fun e he => by
          cases e with
          | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
            rcases he with ⟨_, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
            · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
            · cases hpe
          | const _ _ | app _ _ | mdata _ _ =>
            rcases he with ⟨_, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
            · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
            · cases hpe
          | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
            rcases he with ⟨_, _, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
            · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
            · cases hpe
          | letE _ _ _ _ _ =>
            rcases he with ⟨_, _, _, _, ⟨_, _, ⟨ox, hox, _, _, hp⟩ | ⟨_, hpe, _⟩⟩, _⟩
            · rw [lkHeapMap_insert_self] at hox; cases hox; cases hp
            · cases hpe)
      have hsStr : LiveStrIn (LkHeapMap.insert H s eoS) s [114, 101, 99] :=
        ⟨hs0, hsNs, by decide, Or.inl ⟨eoS, 4, 4, 3, lkHeapMap_insert_self H s eoS,
          by dsimp only [eoS, lkStrHdr]; decide, rfl, rfl⟩⟩
      have hnm1 : LiveNameIn (LkHeapMap.insert H s eoS) nmP nm := liveNameIn_mono hle1 hnm
      have hnmR1 : HeapReach (LkHeapMap.insert H s eoS) (rcSupp (rcAdd1 R s)) nmP :=
        b2_heapReach_mono_on hle1.to_on (b2_reach_mono_rcAdd1 hnmR)
      have hnmLive : LkLiveObjAtH (LkHeapMap.insert H s eoS) nmP := by
        cases nm with
        | anonymous => rw [hnm1]; exact Or.inr (Or.inl (by decide))
        | str _ _ | num _ _ =>
          rcases hnm1 with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
          · exact Or.inr (Or.inr ⟨o, ho⟩)
          · cases hpe
      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd
      dsimp only [vals, Arg.val]
      refine v2HeapInv_inc hInv1 hnmLive (Or.inr (Or.inr hnmR1)) hm2TZ
        fun m3 hle2 hInv2 hm3 => ?_
      have hSwap : rcAdd1 (rcAdd1 R s) nmP = rcAdd1 (rcAdd1 R nmP) s := by
        funext q; unfold rcAdd1; split <;> split <;> omega
      apply wp_call_of_spec; apply UnivArenaDriverWpBase.sfCanonΓL1_has_name_mk_str_ext ro hnd
      dsimp only [vals, Arg.val]
      refine v2HeapInv_name_mk_str_step hFr (hSwap ▸ hInv2) (liveNameIn_mono hle2 hnm1)
        (liveStrIn_mono hle2 hsStr) hm3 fun r H3 m4 hres3 => ?_
      rcases hres3 with ⟨rfl, hle3, hInv3, hm4⟩ | ⟨hr0, hle3, _, hInv3, hrNm, hm4⟩
      · have hle03 := lkHeapLeOn_reach_trans (hle1.trans hle2).to_on hle3
        exact hQ 0#64 H3 m4 hle03 (by rw [ite_eq_left rfl]; exact hInv3) (fun h => absurd rfl h) hm4
      · exact hQ r H3 m4 ((hle1.trans hle2).trans hle3).to_on
          (by rw [ite_eq_right hr0]; exact hInv3) (fun _ => ⟨_, hrNm⟩) hm4

/-- Direct `sfCanonΓL1` discharge of `lk_level_mk_param` (`v2LevelMkParamSpec`). -/
theorem sfCanonΓL1_has_v2_level_mk_param (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_param" v2LevelMkParamSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns := by
    sub_spine_b2
  have hN : List.Sublist [lk_mix_hash, lk_name_hash] lkNameCore_fns := by sub_spine_b2
  have hL : List.Sublist [lk_level_mk_data, lk_level_mk_param] lkLevelCore_fns := by sub_spine_b2
  have hCore : List.Sublist
      ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash, lk_name_hash,
        lk_level_mk_data] ++ [lk_level_mk_param]) lkCoreFullMod.fns := by
    have hMb : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64]
        lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact (hO.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
    have hLf : List.Sublist [lk_level_mk_data, lk_level_mk_param] lkLevel_fns := by
      dsimp only [lkLevel_fns]
      exact (hL.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
    have hLv : List.Sublist
        (([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] ++
          [lk_mix_hash, lk_name_hash]) ++ [lk_level_mk_data, lk_level_mk_param])
        lkLevelMod.fns := (hMb.append hN).append hLf
    have hEq :
        (([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] ++
          [lk_mix_hash, lk_name_hash]) ++ [lk_level_mk_data, lk_level_mk_param]) =
        ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash, lk_name_hash,
          lk_level_mk_data] ++ [lk_level_mk_param]) := rfl
    rw [hEq] at hLv
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod]
    exact hLv.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))
  have hMix : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_mix_hash" lkMixHashSpec :=
    b2_has_db_extra ro hnd 24 (by decide) lk_mix_hash rfl (by decide) rfl
  have hNH : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_hash" lkNameHashSpec :=
    b2_has_db_extra ro hnd 29 (by decide) lk_name_hash rfl (by decide) rfl
  have hMkD : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_data" lkLevelMkDataSpec :=
    b2_has_db_extra ro hnd 33 (by decide) lk_level_mk_data rfl (by decide) rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash,
      lk_name_hash, lk_level_mk_data]) (f := lk_level_mk_param)
    (lkCore_sub_rtCoreEnv_d2 hCore) (b2_allLive (by decide)) lk_level_mk_param_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun ⟨rt, nmP, ⟨⟩⟩ m Q hs => ?_
  rcases hs with ⟨H, ext, R, nm, F, hInv, hFr, hnm, hm, hQ⟩
  have hinvL : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  have hNmH : lkNameHashAt nmP nm.hash m := v2_liveName_hashAt hinvL hnm
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  dsimp [lk_level_mk_param]; unfold Func.wp lk_level_mk_param_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNmH ?_
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hMkD; dsimp only [vals, Arg.val, lkLevelMkDataSpec]
  apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd
  dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R0, hmU, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hgeom, hp0, hpAl, hpNs, halLe, hcapEq, _, _, hpFit, hpNone, hm1⟩
  · have hm1TZ := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    clear hIns hKeep
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply b2_has_dec_extCore ro hnd; dsimp only [vals, Arg.val]
      refine v2HeapInv_dec hFr hInv hm1TZ fun _ H1 m2 hle1 _ h1 hm2 => ?_
      have hq := hQ 0#64 H1 m2 hle1 (by rw [ite_eq_left rfl]; exact h1) (fun h => absurd rfl h) hm2
      clear hQ; sym => fsteps
  · have hcap24 : 24 ≤ cap := halLe
    have hcapLt : cap ≤ 2 ^ 64 := by omega
    let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆
      region (p + 16#64) (cap - 16) ⋆ R0) m1 at hm1
    simp only [array64, sep_emp] at hm1
    rw [region_split_at (a := 8) (by omega) (by omega),
      b2_bv64_add_assoc_eq p 16#64 8#64 24#64 (by decide),
      show cap - 16 - 8 = cap - 24 by omega] at hm1
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆ region (p + 24#64) (cap - 24) ⋆ R0
    obtain ⟨oldD, hm1c⟩ := sep_ex_l.mp (sep_mono (fun _ h => b2_region_to_cell64 h)
      (by dsimp only [FK]; framecalc using hm1 :
        (region (p + 16#64) 8 ⋆ (cell64 (p + 8#64) 1#64 ⋆ FK)) m1))
    change (cell64 (p + 16#64) oldD ⋆ (cell64 (p + 8#64) 1#64 ⋆ FK)) m1 at hm1c
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd
      dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [b2_ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1c,
        fun m2 hm2 => ?_⟩
      rw [b2_ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_set_u64 ro hnd
        dsimp only [vals, Arg.val, lkCtorSetU64Spec]
        refine ⟨oldD, _, by rw [b2_ctor_u8_addr p 8 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [b2_ctor_u8_addr p 8 16#64 (by decide)] at hm3
        sym => fsteps; tactic =>
          let eo : LkHeapObj := {
            hdr := lkMkCtorHdr 4 1 8, cap := cap,
            pay := .ctor [nmP] (scalarToBytes i64 (LkLevel.param nm).data) }
          have hwfEo : eo.pay.Wf eo.hdr eo.cap := by
            dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr]
            rw [scalarToBytes_length, show [nmP].length = 1 from rfl]
            exact ⟨by decide, by decide, by decide, by omega, hcapLt⟩
          have hcsEo : LkObjCsSzWf eo := fun _ _ hp => by
            dsimp only [eo] at hp; cases hp
            dsimp only [eo]; rw [scalarToBytes_length, show [nmP].length = 1 from rfl,
              show (lkMkCtorHdr 4 1 8).csSz.toNat = 24 by decide]
            exact ⟨by decide, by omega⟩
          have hdataEq : lkLevelMkData (lkMixHash 2239#64 nm.hash) 0 false true =
              (LkLevel.param nm).data := rfl
          have hdataEq2 :
              lkLevelMkData (lkMixHash 2239#64 nm.hash) (0#64 : BitVec 64).toNat
                (0#32 != 0#32) (1#32 != 0#32) = (LkLevel.param nm).data := hdataEq
          have hm3Pay : (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
              lkRtMetaMem rt rm' ⋆
              LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m3 := by
            dsimp only [eo, FK] at hm3 ⊢; rw [b2_ctor1_u64_pay_eq, ← hdataEq2]; framecalc using hm3
          obtain ⟨hHnone, hmTZ'⟩ := hIns p cap regs' m3 eo.hdr eo.pay hgeom hp0 hpAl hpNs
            (by dsimp only [eo, lkMkCtorHdr]; decide) hpNone hwfEo rfl hm3Pay
          have hRlist : rcAddList R [nmP] = rcAdd1 R nmP := by funext q; simp [rcAddList]
          have hnmL : LkLiveObjAtH H nmP := hInv.1.2.2.2.2.2.2.2 nmP (by unfold rcSupp rcAdd1; simp)
          have hMdP : ∀ e, LiveExprIn (LkHeapMap.insert H p eo) p e →
              lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e := by
            intro e he
            cases e with
            | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
              rcases he with ⟨_, ⟨_, _, ⟨ox, hox, ht, _, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
              · rw [lkHeapMap_insert_self] at hox; cases hox; simp [eo, lkMkCtorHdr] at ht
              · cases hpe
            | const _ _ | app _ _ | mdata _ _ =>
              rcases he with ⟨_, _, ⟨_, _, ⟨ox, hox, _, hoth, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
              · rw [lkHeapMap_insert_self] at hox; cases hox; simp [eo, lkMkCtorHdr] at hoth
              · cases hpe
            | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
              rcases he with ⟨_, _, _, ⟨_, _, ⟨ox, hox, _, hoth, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
              · rw [lkHeapMap_insert_self] at hox; cases hox; simp [eo, lkMkCtorHdr] at hoth
              · cases hpe
            | letE _ _ _ _ _ =>
              rcases he with ⟨_, _, _, _, ⟨_, _, ⟨ox, hox, _, hoth, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
              · rw [lkHeapMap_insert_self] at hox; cases hox; simp [eo, lkMkCtorHdr] at hoth
              · cases hpe
          have ⟨hle, hInv'⟩ := v2HeapInv_insert_fresh_steal (hRlist ▸ hInv) hp0 hpNs hHnone rfl rfl
            (fun _ _ _ _ _ h => by cases h) hcsEo (fun c hc => by
              cases List.mem_singleton.mp hc; exact hnmL) hMdP
          have hLv : LiveLevelIn (LkHeapMap.insert H p eo) p (.param nm) :=
            ⟨nmP, ⟨hp0, hpNs, Or.inl ⟨eo, lkHeapMap_insert_self H p eo,
              by dsimp only [eo, lkMkCtorHdr]; decide, rfl, rfl⟩⟩, liveNameIn_mono hle hnm⟩
          exact hQ p (LkHeapMap.insert H p eo) m3 hle.to_on (by rw [ite_eq_right hp0]; exact hInv')
            (fun _ => hLv) hmTZ'

/-- Direct `sfCanonΓL1` discharge of `lk_level_lparams_to_levels` (`v2LparamsToLevelsSpec`). -/
theorem sfCanonΓL1_has_v2_lparams_to_levels (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec := by
  have hM0 : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0_mheap_fns := by sub_spine_b2
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns := by
    rw [c0MultiHeapMod_fns]; exact hM0.trans (List.sublist_append_right _ _)
  have hO : List.Sublist [lk_inc, lk_dec, lk_ctor_get] lkObj_fns := by sub_spine_b2
  have hLc : List.Sublist [lk_list_cons, lk_level_mk_param] lkLevelCore_fns := by sub_spine_b2
  have hLg : List.Sublist [lk_level_lparams_to_levels] lkLevelNormGeq_fns := by sub_spine_b2
  have hCore : List.Sublist
      ([c0_mheap_malloc, c0_mheap_free, lk_inc, lk_dec, lk_ctor_get, lk_list_cons,
        lk_level_mk_param] ++ [lk_level_lparams_to_levels]) lkCoreFullMod.fns := by
    have hMb : List.Sublist ([c0_mheap_malloc, c0_mheap_free] ++ [lk_inc, lk_dec, lk_ctor_get])
        lkNameMod.fns := by
      dsimp only [lkNameMod, lkMpzBridgeMod]
      exact ((((hM.trans (List.sublist_append_left _ lkMpzLimbPrims)).append hO).trans
        (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _))
    have hLf : List.Sublist ([lk_list_cons, lk_level_mk_param] ++ [lk_level_lparams_to_levels])
        lkLevel_fns := by
      dsimp only [lkLevel_fns]
      exact (hLc.trans (List.sublist_append_left _ _)).append hLg
    have hLv : List.Sublist
        (([c0_mheap_malloc, c0_mheap_free] ++ [lk_inc, lk_dec, lk_ctor_get]) ++
          ([lk_list_cons, lk_level_mk_param] ++ [lk_level_lparams_to_levels]))
        lkLevelMod.fns := hMb.append hLf
    have hEq :
        (([c0_mheap_malloc, c0_mheap_free] ++ [lk_inc, lk_dec, lk_ctor_get]) ++
          ([lk_list_cons, lk_level_mk_param] ++ [lk_level_lparams_to_levels])) =
        ([c0_mheap_malloc, c0_mheap_free, lk_inc, lk_dec, lk_ctor_get, lk_list_cons,
          lk_level_mk_param] ++ [lk_level_lparams_to_levels]) := rfl
    rw [hEq] at hLv
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod]
    exact hLv.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, lk_inc, lk_dec, lk_ctor_get,
      lk_list_cons, lk_level_mk_param]) (f := lk_level_lparams_to_levels)
    (lkCore_sub_rtCoreEnv_d2 hCore) (b2_allLive (by decide)) lk_level_lparams_to_levels_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun ⟨rt, lp, ⟨⟩⟩ m Q hs => ?_
  rcases hs with ⟨H, ext, R, lps, F, hInv, hFr, hlp, hlpR, hm, hQ⟩
  dsimp [lk_level_lparams_to_levels]; unfold Func.wp lk_level_lparams_to_levels_body
  cases lps with
  | nil =>
    have hlp1 : lp = 1#64 := hlp; subst hlp1
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    have hq := hQ 1#64 H m (LkHeapLeOn.refl _ H)
      (by rw [ite_eq_right (by decide)]; exact v2HeapInv_add_scalar hInv (Or.inr (by decide)))
      (fun _ => rfl) hm
    clear hQ; sym => fsteps
  | cons nm0 tl0 =>
    rcases hlp with ⟨np0, tp0, hc0, hnm0, htl0⟩
    have hlpNs : (lp &&& 1#64) = 0#64 := by
      have h := hc0.2.1; unfold isTaggedScalar at h; simpa using h
    have hlpAll : LiveLpsIn H lp (nm0 :: tl0) := ⟨np0, tp0, hc0, hnm0, htl0⟩
    have hInvL : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
    have hGetNode : ∀ {cur : BitVec 64} {x : LkName} {xs : List LkName},
        LiveLpsIn H cur (x :: xs) →
        ∃ (xp tp : BitVec 64), (cur &&& 1#64) = 0#64 ∧
          (∀ {K : Post [i64]}, K (xp, ()) m →
            lkCtorGetSpec (cur, 0#32, ()) m K (fun _ _ _ _ => False)) ∧
          (∀ {K : Post [i64]}, K (tp, ()) m →
            lkCtorGetSpec (cur, 1#32, ()) m K (fun _ _ _ _ => False)) ∧
          LiveNameIn H xp x ∧ LiveLpsIn H tp xs := by
      intro cur x xs ⟨xp, tp, hc, hx, hxs⟩
      obtain ⟨_, R1, _, _, _, hmc⟩ := liveCtor_sep hInvL hc
      simp only [array64, sep_emp, show cur + 8#64 + 8 = cur + 16#64 from
        b2_bv64_add_assoc_eq cur 8#64 8 16#64 (by decide)] at hmc
      have hns : (cur &&& 1#64) = 0#64 := by
        have h := hc.2.1; unfold isTaggedScalar at h; simpa using h
      refine ⟨xp, tp, hns, ?_, ?_, hx, hxs⟩
      · intro K hK; dsimp only [lkCtorGetSpec]
        exact ⟨xp, _, by rw [b2_ctor_slot_addr cur 0#32 8#64 (by decide)]; framecalc using hmc, hK⟩
      · intro K hK; dsimp only [lkCtorGetSpec]
        exact ⟨tp, _, by rw [b2_ctor_slot_addr cur 1#32 16#64 (by decide)]; framecalc using hmc, hK⟩
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List LkName)
        (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.length)
        (fun s => LiveLpsIn H s.2.1 s.2.2 ∧
          s.1.toNat + s.2.2.length = (nm0 :: tl0).length ∧ s.1.toNat ≤ 0x0FFFFFFF)
        (fun _ => Eq m) emp
        (fun _ hL1 => hL1 (0#64, lp, nm0 :: tl0) m ⟨hlpAll, by simp, by simp⟩ (by rw [sep_emp]))
        fun _ ⟨len, cur, rem⟩ m1 ⟨hrem, hsum, hleM⟩ hm1 ih1 => ?_
      rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hrem hsum hleM ⊢
      cases rem with
      | nil =>
        have hcur1 : cur = 1#64 := hrem; subst hcur1
        have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
        have hlenEq : len.toNat = (nm0 :: tl0).length := by simp at hsum; exact hsum
        have hlenPos : 0 < len.toNat := by simp at hlenEq; omega
        have hlenLe : len.toNat ≤ 0x0FFFFFFF := hleM
        have hsz8 : (len <<< 3#64).toNat = len.toNat * 8 := by
          have hsh : len <<< 3#64 = len <<< (3 : Nat) := rfl
          rw [hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
            show len.toNat * 2 ^ 3 = len.toNat * 8 by omega]
          exact Nat.mod_eq_of_lt (by omega)
        clear ih1; sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd
          dsimp only [vals, Arg.val]
          refine lkTwoZoneExt_malloc_buf (rt := rt) (sz := len <<< 3#64) hm fun raw m2 hres => ?_
          rcases hres with ⟨rfl, hm2⟩ |
              ⟨cap, hraw0, _, hcapGe, _, hcap16, _, hrawFit, hrawNone, _, hm2⟩
          · have hq := hQ 0#64 H m2 (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hInv)
              (fun h => absurd rfl h) hm2
            clear hQ; sym => fsteps
          · rw [hsz8] at hcapGe
            have hcapSplit : (region raw (len.toNat * 8) ⋆
                region (raw + BitVec.ofNat 64 (len.toNat * 8)) (cap - len.toNat * 8)) =
                region raw cap := (region_split_at hcapGe (by omega)).symm
            rw [← hcapSplit] at hm2
            let Fsl := region (raw + BitVec.ofNat 64 (len.toNat * 8)) (cap - len.toNat * 8) ⋆ F
            obtain ⟨initArr, hinitLen, hm2a⟩ := b2_region_split_array64 len.toNat (by omega)
              (by dsimp only [Fsl]; framecalc using hm2 :
                (region raw (len.toNat * 8) ⋆
                  (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext raw cap) ⋆ Fsl)) m2)
            let ext1 := AllocMap.insert ext raw cap
            have hFr1_arr : ∀ xs : List (BitVec 64), xs.length = len.toNat →
                LkExtFramed ext1 (array64 raw xs ⋆ Fsl) := fun xs hxl =>
              b2_extFramed_insert_raw (fun mA hmA => by
                cases hfl : xs with
                | nil => simp [hfl] at hxl; omega
                | cons x0 xs0 =>
                  rw [hfl, array64_cons] at hmA
                  obtain ⟨mC, _, hu, _, hC, _⟩ := sep_iff.mp hmA
                  rw [← hu, union_eq, mem_union_iff]; left
                  rw [cell64_eq_cell] at hC
                  obtain ⟨bs, hl, rfl⟩ := cell_to_region (b := 8) hC
                  rw [mem_At_iff]; exact ⟨0, by omega, by simp⟩)
                (fun q c hqc mS hmS => by
                  obtain ⟨_, mF, hu, _, _, hF⟩ := sep_iff.mp hmS
                  rw [← hu, union_eq, mem_union_iff]; exact Or.inr (hFr q c hqc mF hF))
            have hFreeStep : ∀ {Hx : LkHeapMap} {xs : List (BitVec 64)}
                {mx : Mem 64} {Kx : Post []},
                xs.length = len.toNat →
                (LkTwoZoneExtInv rt Hx LkPersistMap.empty ext1 ⋆ array64 raw xs ⋆ Fsl) mx →
                (∀ m', (LkTwoZoneExtInv rt Hx LkPersistMap.empty ext ⋆ F) m' → Kx () m') →
                c0MheapFreeSpec (rt, raw, ()) mx Kx (fun _ _ _ _ => False) := by
              intro Hx xs mx Kx hxl hmx hKx
              have hreg :
                  (LkTwoZoneExtInv rt Hx LkPersistMap.empty ext1 ⋆ region raw cap ⋆ F) mx := by
                rw [← hcapSplit]
                have h1 : (array64 raw xs ⋆
                    (LkTwoZoneExtInv rt Hx LkPersistMap.empty ext1 ⋆ Fsl)) mx := by
                  framecalc using hmx
                have h2 := sep_mono (fun _ hx => array64_to_region (by omega) hx) h1
                change (region raw (8 * xs.length) ⋆
                    (LkTwoZoneExtInv rt Hx LkPersistMap.empty ext1 ⋆ Fsl)) mx at h2
                rw [hxl, show 8 * len.toNat = len.toNat * 8 by omega] at h2
                dsimp only [Fsl] at h2; framecalc using h2
              have hextErase : ext1.erase raw = ext := by
                funext q; by_cases hqr : q = raw
                · subst hqr; simp [AllocMap.erase, hrawNone]
                · simp [ext1, AllocMap.erase, hqr]
              exact lkTwoZoneExt_free_buf (rt := rt) (ext := ext1) (p := raw) (cap := cap)
                hraw0 (by omega) (by simp [ext1]) (hextErase ▸ hFr) hreg
                fun m' hm' => hKx m' (hextErase ▸ hm')
            sym => fsteps_nogrp; ftactic =>
              refine wp_while_record (ts := [i64, i64])
                (α := BitVec 64 × BitVec 64 × List LkName × List (BitVec 64) × List (BitVec 64))
                (fun s => (s.2.1, s.1, ())) (fun s => s.2.2.1.length)
                (fun s =>
                  LiveLpsIn H s.2.1 s.2.2.1 ∧
                  s.1.toNat + s.2.2.1.length = len.toNat ∧
                  s.2.2.2.1.length = s.1.toNat ∧
                  s.2.2.2.2.length = len.toNat ∧
                  s.2.2.2.2.take s.1.toNat = s.2.2.2.1 ∧
                  (∀ k (hk1 : k < s.2.2.2.1.length) (hk2 : k < (nm0 :: tl0).length),
                    LiveNameIn H (s.2.2.2.1[k]'hk1) ((nm0 :: tl0)[k]'hk2) ∧
                    HeapReach H (rcSupp R) (s.2.2.2.1[k]'hk1)) ∧
                  s.2.2.1 = (nm0 :: tl0).drop s.1.toNat ∧
                  HeapReach H (rcSupp R) s.2.1)
                (fun s => LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆
                  array64 raw s.2.2.2.2 ⋆ Fsl) emp
                (fun _ hL2 => hL2 (0#64, lp, nm0 :: tl0, [], initArr) m2
                  ⟨hlpAll, by simp [hlenEq], rfl, hinitLen, by simp,
                    fun _ hk _ => absurd hk (Nat.not_lt_zero _), rfl, hlpR⟩
                  (by rw [sep_emp]; framecalc using hm2a))
                fun _ ⟨idx, cur2, rem2, filled, buf⟩ m3
                  ⟨hrem2, hsum2, hflLen, hbufLen, htake, hflOk, hdrop, hcur2R⟩ hm3 ih2 => ?_
              rw [sep_emp] at hm3
              dsimp only [Blocks.get] at hrem2 hsum2 hflLen hbufLen htake hflOk hdrop hcur2R ⊢
              have hInvL3 : LkLiveHeapInv rt H m3 :=
                lkTwoZoneExt_to_liveHeapInv (by framecalc using hm3) hInv.1.2.2.2.2.2.1
              cases rem2 with
              | cons x xs =>
                have hlt : idx.toNat < len.toNat := by simp at hsum2; omega
                have hult : idx.ult len = true := by simp [BitVec.ult, hlt]
                rcases hrem2 with ⟨xp, tp, hc2, hx2, hxs2⟩
                obtain ⟨_, R2, _, _, _, hmc2⟩ := liveCtor_sep hInvL3 hc2
                simp only [array64, sep_emp, show cur2 + 8#64 + 8 = cur2 + 16#64 from
                  b2_bv64_add_assoc_eq cur2 8#64 8 16#64 (by decide)] at hmc2
                have hxR : HeapReach H (rcSupp R) xp :=
                  TwoZoneReach.step hcur2R (Or.inl ⟨1, [xp, tp], [], hc2, List.mem_cons_self⟩)
                have htpR : HeapReach H (rcSupp R) tp :=
                  TwoZoneReach.step hcur2R (Or.inl ⟨1, [xp, tp], [], hc2,
                    List.mem_cons_of_mem _ List.mem_cons_self⟩)
                have hxEq : (nm0 :: tl0)[idx.toNat]'(by omega) = x := by
                  have h1 := congrArg List.head? hdrop
                  rw [List.head?_drop, List.getElem?_eq_getElem (by omega)] at h1
                  exact Option.some.inj h1.symm
                have hxsEq : xs = (nm0 :: tl0).drop (idx.toNat + 1) := by
                  have h1 := congrArg List.tail hdrop
                  simp only [List.tail_cons, List.tail_drop] at h1; exact h1
                have hidx1 : (idx + 1#64).toNat = idx.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hsh3 : raw + idx * 8#64 = raw + BitVec.ofNat 64 (idx.toNat * 8) := by
                  bv_omega
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
                  dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨xp, _,
                    by rw [b2_ctor_slot_addr cur2 0 8#64 (by decide)]; framecalc using hmc2, ?_⟩
                  obtain ⟨Rarr, hm3s, hrepack⟩ := b2_array64_extract buf idx.toNat (by omega)
                    (by framecalc using hm3 : (array64 raw buf ⋆ _) m3)
                  rw [← hsh3] at hm3s
                  clear hm3 hmc2
                  sym => fsteps_nogrp; ftactic =>
                    rename_i m4 hm4
                    have hm4a := hrepack xp m4 (by rw [← hsh3]; framecalc using hm4)
                    have hInvL4 : LkLiveHeapInv rt H m4 :=
                      lkTwoZoneExt_to_liveHeapInv (by framecalc using hm4a) hInv.1.2.2.2.2.2.1
                    obtain ⟨_, R4, _, _, _, hmc4⟩ := liveCtor_sep hInvL4 hc2
                    simp only [array64, sep_emp, show cur2 + 8#64 + 8 = cur2 + 16#64 from
                      b2_bv64_add_assoc_eq cur2 8#64 8 16#64 (by decide)] at hmc4
                    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
                    dsimp only [vals, Arg.val, lkCtorGetSpec]
                    refine ⟨tp, _,
                      by rw [b2_ctor_slot_addr cur2 1 16#64 (by decide)]; framecalc using hmc4, ?_⟩
                    have htake' : (buf.set idx.toNat xp).take (idx.toNat + 1) = filled ++ [xp] := by
                      rw [List.take_add_one,
                        List.getElem?_eq_getElem (by rw [List.length_set, hbufLen]; omega),
                        List.getElem_set_self (by rw [List.length_set, hbufLen]; omega),
                        Option.toList_some]
                      have htk : (buf.set idx.toNat xp).take idx.toNat = buf.take idx.toNat := by
                        apply List.ext_getElem (by simp [hbufLen])
                        intro k hk1 hk2
                        rw [List.getElem_take, List.getElem_take,
                          List.getElem_set_ne
                            (by simp only [List.length_take, List.length_set] at hk1; omega)]
                      rw [htk, htake]
                    exact ih2 (idx + 1#64, tp, xs, filled ++ [xp], buf.set idx.toNat xp) m4
                      (by simp)
                      ⟨hxs2, by simp only [List.length_cons] at hsum2 ⊢; rw [hidx1]; omega,
                        by simp [hflLen, hidx1], by simp [hbufLen], by rw [hidx1]; exact htake',
                        fun k hk1 hk2 => by
                          by_cases hke : k < filled.length
                          · rw [List.getElem_append_left hke]; exact hflOk k hke hk2
                          · have hkEq : k = idx.toNat := by simp [hflLen] at hk1; omega
                            subst hkEq
                            have hzero : idx.toNat - filled.length = 0 := by omega
                            rw [List.getElem_append_right (by omega)]
                            simp only [hzero, List.getElem_cons_zero, hxEq]
                            exact ⟨hx2, hxR⟩,
                        by rw [hidx1]; exact hxsEq, htpR⟩
                      (by rw [sep_emp]; dsimp only [Fsl, ext1]; framecalc using hm4a)
              | nil =>
                have hidxEq : idx.toNat = len.toNat := by simp at hsum2; exact hsum2
                have hult : idx.ult len = false := by simp [BitVec.ult, hidxEq]
                have hbufEq : filled = buf := by
                  have h1 := htake; rw [hidxEq, ← hbufLen, List.take_length] at h1; exact h1.symm
                have hbufLen' : filled.length = len.toNat := by omega
                have hm3' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆
                    array64 raw filled ⋆ Fsl) m3 := by rwa [← hbufEq] at hm3
                have hFr1 : LkExtFramed ext1 (array64 raw filled ⋆ Fsl) :=
                  hFr1_arr filled hbufLen'
                clear ih2; sym => fsteps_nogrp; ftactic =>
                  refine wp_while_record (ts := [i64, i64])
                    (α := BitVec 64 × BitVec 64 × LkHeapMap)
                    (fun s => (s.1, s.2.1, ())) (fun s => s.1.toNat)
                    (fun s =>
                      s.1.toNat ≤ len.toNat ∧
                      LkHeapLeOn (HeapReach H (rcSupp R)) H s.2.2 ∧
                      v2HeapInv s.2.2 (rcAdd1 R s.2.1) ∧
                      LiveLevelsIn s.2.2 s.2.1 (((nm0 :: tl0).drop s.1.toNat).map LkLevel.param))
                    (fun s => LkTwoZoneExtInv rt s.2.2 LkPersistMap.empty ext1 ⋆
                      array64 raw filled ⋆ Fsl) emp
                    (fun _ hL3 => hL3 (len, 1#64, H) m3
                      ⟨Nat.le_refl _, LkHeapLeOn.refl _ H,
                        v2HeapInv_add_scalar hInv
                          (Or.inr (show isTaggedScalar 1#64 = true by decide)),
                        by rw [hlenEq, List.drop_length]; rfl⟩
                      (by rw [sep_emp]; exact hm3'))
                    fun _ ⟨remK, acc, Hk⟩ m4 ⟨hkLe, hleHk, hInvk, haccLv⟩ hm4 ih3 => ?_
                  rw [sep_emp] at hm4; dsimp only [Blocks.get] at hkLe hleHk hInvk haccLv ⊢
                  by_cases hk0 : remK = 0#64
                  · subst hk0
                    have hult0 : (0#64 : BitVec 64).ult 0#64 = false := rfl
                    have haccAll : LiveLevelsIn Hk acc ((nm0 :: tl0).map LkLevel.param) := by
                      simpa using haccLv
                    have hacc0 : acc ≠ 0#64 := by rcases haccAll with ⟨_, _, hc, _⟩; exact hc.1
                    clear ih3; sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                      dsimp only [vals, Arg.val]
                      refine hFreeStep (by omega) hm4 fun m5 hm5 => ?_
                      have hq := hQ acc Hk m5 hleHk
                        (by rw [ite_eq_right hacc0]; exact hInvk) (fun _ => haccAll) hm5
                      clear hQ; sym => fsteps
                  · have hkPos : 0 < remK.toNat :=
                      Nat.pos_of_ne_zero fun h => hk0 (BitVec.eq_of_toNat_eq h)
                    have hult0 : (0#64 : BitVec 64).ult remK = true := by simp [BitVec.ult, hkPos]
                    have hkSub : (remK - 1#64).toNat = remK.toNat - 1 := by
                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                        (by change 1 ≤ _; omega)), show (1#64 : BitVec 64).toNat = 1 from rfl]
                    have hkIdx : (remK - 1#64).toNat < filled.length := by omega
                    have hshK : raw + (remK - 1#64) * 8#64 =
                        raw + BitVec.ofNat 64 ((remK - 1#64).toNat * 8) := by
                      bv_omega
                    let nmK := filled[(remK - 1#64).toNat]'hkIdx
                    have ⟨hnmKH, hnmKRH⟩ := hflOk (remK - 1#64).toNat hkIdx (by omega)
                    have hnmK : LiveNameIn Hk nmK ((nm0 :: tl0)[(remK - 1#64).toNat]'(by omega)) :=
                      liveNameIn_mono_on hleHk (fun _ _ hx he => TwoZoneReach.step hx he)
                        hnmKRH hnmKH
                    have hnmKR : HeapReach Hk (rcSupp (rcAdd1 R acc)) nmK :=
                      b2_reach_mono_rcAdd1 (b2_heapReach_mono_on hleHk hnmKRH)
                    have hnmKL : LkLiveObjAtH Hk nmK := by
                      cases hnmV : (nm0 :: tl0)[(remK - 1#64).toNat]'(by omega) with
                      | anonymous => rw [hnmV] at hnmK; rw [hnmK]; exact Or.inr (Or.inl (by decide))
                      | str _ _ | num _ _ =>
                        rw [hnmV] at hnmK
                        rcases hnmK with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
                        · exact Or.inr (Or.inr ⟨o, ho⟩)
                        · cases hpe
                    obtain ⟨_, hm4arr, _⟩ := b2_array64_extract filled (remK - 1#64).toNat hkIdx
                      (by framecalc using hm4 : (array64 raw filled ⋆ _) m4)
                    rw [← hshK] at hm4arr
                    sym => fsteps_nogrp; ftactic =>
                      dsimp only [Prod.fst, Prod.snd]
                      refine wp_load_cell64 hm4arr ?_
                      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_inc ro hnd
                      dsimp only [vals, Arg.val]
                      refine v2HeapInv_inc hInvk hnmKL (Or.inr (Or.inr hnmKR))
                        (by framecalc using hm4) fun m5 hleInc hInv5 hm5 => ?_
                      apply wp_call_of_spec; apply sfCanonΓL1_has_v2_level_mk_param ro hnd
                      dsimp only [vals, Arg.val]
                      refine ⟨LkHeapMap.incAtN Hk nmK 1, ext1, rcAdd1 R acc,
                        (nm0 :: tl0)[(remK - 1#64).toNat]'(by omega), array64 raw filled ⋆ Fsl,
                        hInv5, hFr1, liveNameIn_mono hleInc hnmK, hm5,
                        fun pp H5 m6 hle5 hInv6 hppLv hm6 => ?_⟩
                      have hle05 : LkHeapLeOn (HeapReach H (rcSupp R)) H H5 :=
                        lkHeapLeOn_reach_trans hleHk (lkHeapLeOn_reach_trans hleInc.to_on
                          (hle5.anti fun _ hr => b2_reach_mono_rcAdd1 hr))
                      by_cases hpp0 : pp = 0#64
                      · subst hpp0; rw [ite_eq_left rfl] at hInv6
                        clear ih3; sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply b2_has_dec_extCore ro hnd
                          dsimp only [vals, Arg.val]
                          refine v2HeapInv_dec hFr1 hInv6 hm6 fun _ H6 m7 hle6 _ hInv7 hm7 => ?_
                          have hle06 := lkHeapLeOn_reach_trans hle05 hle6
                          apply wp_call_of_spec; apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                          dsimp only [vals, Arg.val]
                          refine hFreeStep (by omega) (by fperm hm7) fun m8 hm8 => ?_
                          have hq := hQ 0#64 H6 m8 hle06 (by rw [ite_eq_left rfl]; exact hInv7)
                            (fun h => absurd rfl h) hm8
                          clear hQ; sym => fsteps
                      · rw [ite_eq_right hpp0] at hInv6
                        have hSwap6 : rcAdd1 (rcAdd1 R acc) pp = rcAdd1 (rcAdd1 R pp) acc := by
                          funext q; unfold rcAdd1; split <;> split <;> omega
                        have haccR5 : HeapReach Hk (rcSupp (rcAdd1 R acc)) acc :=
                          TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)
                        have haccR5' : HeapReach (LkHeapMap.incAtN Hk nmK 1)
                            (rcSupp (rcAdd1 R acc)) acc :=
                          TwoZoneReach.root (by unfold rcSupp rcAdd1; simp)
                        have hacc5 : LiveLevelsIn H5 acc
                            (((nm0 :: tl0).drop remK.toNat).map LkLevel.param) :=
                          UnivTcDefEqDeltaWpBase.liveLevelsIn_mono_on hle5
                            (fun _ _ hx he => TwoZoneReach.step hx he) haccR5'
                            (UnivTcDefEqDeltaWpBase.liveLevelsIn_mono_on hleInc.to_on
                              (fun _ _ hx he => TwoZoneReach.step hx he) haccR5 haccLv)
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply b2_has_list_cons_v2_lvl ro hnd
                          dsimp only [vals, Arg.val]
                          refine ⟨H5, ext1, R,
                            LkLevel.param ((nm0 :: tl0)[(remK - 1#64).toNat]'(by omega)),
                            ((nm0 :: tl0).drop remK.toNat).map LkLevel.param,
                            array64 raw filled ⋆ Fsl,
                            hSwap6 ▸ hInv6, hFr1, hppLv hpp0, hacc5, hm6,
                            fun acc' H6 m7 hle6 hInv7 hacc' hm7 => ?_⟩
                          have hle06 := lkHeapLeOn_reach_trans hle05 hle6
                          by_cases hacc0 : acc' = 0#64
                          · subst hacc0; rw [ite_eq_left rfl] at hInv7
                            clear ih3; sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec
                              apply FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd
                              dsimp only [vals, Arg.val]
                              refine hFreeStep (by omega) (by fperm hm7) fun m8 hm8 => ?_
                              have hq := hQ 0#64 H6 m8 hle06 (by rw [ite_eq_left rfl]; exact hInv7)
                                (fun h => absurd rfl h) hm8
                              clear hQ; sym => fsteps
                          · rw [ite_eq_right hacc0] at hInv7
                            have hdropCons : (nm0 :: tl0).drop (remK - 1#64).toNat =
                                ((nm0 :: tl0)[(remK - 1#64).toNat]'(by omega)) ::
                                  (nm0 :: tl0).drop remK.toNat := by
                              rw [List.drop_eq_getElem_cons (by omega),
                                show (remK - 1#64).toNat + 1 = remK.toNat by omega]
                            sym => fsteps; tactic =>
                              exact ih3 (remK - 1#64, acc', H6) m7 (by dsimp only; omega)
                                ⟨by dsimp only; omega, hle06, hInv7,
                                  by rw [hdropCons]; exact hacc' hacc0⟩
                                (by rw [sep_emp]; fperm hm7)
      | cons y ys =>
        obtain ⟨_, tp, hns, _, hget1, _, hys⟩ := hGetNode hrem
        by_cases hlim : 0x0FFFFFFF ≤ len.toNat
        · have hltF : len.ult 0x0FFFFFFF#64 = false := by simp [BitVec.ult]; omega
          have hq := hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hInv)
            (fun h => absurd rfl h) hm
          clear ih1 hQ; sym => fsteps
        · have hltT : len.ult 0x0FFFFFFF#64 = true := by simp [BitVec.ult]; omega
          have hlen1 : (len + 1#64).toNat = len.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
            dsimp only [vals, Arg.val]
            refine hget1 ?_
            exact ih1 (len + 1#64, tp, ys) m (by simp)
              ⟨hys, by simp only [List.length_cons] at hsum ⊢; rw [hlen1]; omega,
                by rw [hlen1]; omega⟩ (by rw [sep_emp])

/-- `lk_name_mk_num(rt, pre, num)` over `v2HeapInv` + `LkTwoZoneExtInv` (consumes `pre, num`). -/
@[expose] def v2NameMkNumSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, preP, numP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (preN : LkName) (k : Nat) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 (rcAdd1 R preP) numP) ∧ LkExtFramed ext F ∧
      LiveNameIn H preP preN ∧ LiveNatIn H numP k ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LiveNameIn H' r (.num preN k)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

private theorem b2_liveNat_numHashPart {rt p : BitVec 64} {H : LkHeapMap} {k : Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hInv : UnivTcWhnfDeepWpBase.LkHeapMpzWf H) (hkn : LiveNatIn H p k)
    (hQ : Q (lkNameNumHashPart k, ()) m) :
    lkNameNumHashPartSpec (p, ()) m Q X := by
  dsimp only [lkNameNumHashPartSpec]
  rcases hkn with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, ho, _, hpay, hdNe,
      hszEq, hpos, htop, hval⟩) | ⟨_, _, _, _, hpe, _⟩
  · unfold lkMaxSmallNat at hle
    have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 k)) = true := by
      unfold isTaggedScalar lkBox
      have h1 : (((BitVec.ofNat 64 k <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
        cases i with | zero => simp | succ _ => simp
      rw [h1]; decide
    rw [ite_eq_left hsc]
    have hunb : lkUnbox (lkBox (BitVec.ofNat 64 k)) = lkNameNumHashPart k := by
      unfold lkUnbox lkBox lkNameNumHashPart
      rw [ite_eq_left (by omega : k < 2 ^ 64)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ofNat]
      by_cases h1 : i + 1 < 64
      · have hnt : Nat.testBit 1 (1 + i) = false := by
          have : 1 < 2 ^ (1 + i) := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by omega))
          exact Nat.testBit_lt_two_pow this
        simp [show 1 + i < 64 by omega, hi, hnt]
      · have hi63 : i = 63 := by omega
        have htest : Nat.testBit k 63 = false := Nat.testBit_lt_two_pow (by omega : k < 2 ^ 63)
        simp [hi63, htest]
    rwa [hunb]
  · have hns : isTaggedScalar p = false := by
      rcases sep_pure_l.mp hm with ⟨_, hm1⟩
      obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hm1 :
        (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
      exact (w.objWf p eo (Or.inl ho)).2.1
    rw [ite_eq_right (by rw [hns]; decide)]
    obtain ⟨m1, m2, hu, hd, htz, hF⟩ := sep_iff.mp hm
    unfold LkTwoZoneExtInv at htz
    obtain ⟨m1a, m1b, hu1, hd1, hcore, hpers⟩ := sep_iff.mp htz.2
    rcases hcore with ⟨regs, live, rm, addrs, dsRest, dsCap, _, _, _, hdom, _, _, _, _, _, _, _, _,
      _, _, hmem⟩
    have hcomb : (lkHeapObjsMem H addrs ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
         lkDelStackMem rm [] dsRest dsCap ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         LkPersistMem LkPersistMap.empty ⋆ F)) m := by
      have h1 := sep_iff.mpr ⟨m1a, m1b, hu1, hd1, hmem, hpers⟩
      have h2 := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hF⟩
      fperm h2
    have hsepO : ∃ G, (eo.atPtr p ⋆ G) m := by
      have go : ∀ {as : List (BitVec 64)} {F0 : Mem 64 → Prop},
          p ∈ as → (lkHeapObjsMem H as ⋆ F0) m → ∃ G, (eo.atPtr p ⋆ G) m := by
        intro as; induction as with
        | nil => intro _ hp _; cases hp
        | cons a as ih =>
          intro F0 hp h0; dsimp only [lkHeapObjsMem] at h0
          rcases List.mem_cons.mp hp with rfl | htl
          · rw [ho] at h0; exact ⟨lkHeapObjsMem H as ⋆ F0, by fperm h0⟩
          · cases hma : H a with
            | none =>
              rw [hma] at h0
              obtain ⟨_, _, _, _, hF0, _⟩ := sep_iff.mp h0
              obtain ⟨_, _, _, _, hFalse, _⟩ := sep_iff.mp hF0
              exact False.elim hFalse
            | some oa =>
              rw [hma] at h0
              exact ih htl (by fperm h0 : (lkHeapObjsMem H as ⋆ (oa.atPtr a ⋆ F0)) m)
      exact go ((hdom p).mp ⟨eo, ho⟩) hcomb
    obtain ⟨G, hG⟩ := hsepO
    dsimp only [LkHeapObj.atPtr] at hG; rw [hpay] at hG
    dsimp only [LkObjPayload.atPtr] at hG; rw [ite_eq_right hdNe] at hG
    by_cases hs1 : mpS = 1#32
    · have hlen1 : limbs.length = 1 := by rw [← hszEq, hs1]; rfl
      rcases limbs with _ | ⟨l0, _ | _⟩ <;> simp at hlen1
      rw [array64_cons, array64_nil, sep_emp] at hG
      have hvalEq : k = l0.toNat := by simp [limbsVal] at hval; omega
      have hhashEq : l0 = lkNameNumHashPart k := by
        unfold lkNameNumHashPart; rw [ite_eq_left (by omega : k < 2 ^ 64)]
        rw [hvalEq]; simp
      refine ⟨mpS, mpD, LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ cell (t := i32) (p + 8#64) mpA ⋆
        region (p + 24#64) (eo.cap - 24) ⋆
        region (mpD + BitVec.ofNat 64 ([l0].length * 8)) (lcap - [l0].length * 8) ⋆ G, ?_⟩
      rw [ite_eq_left hs1]
      refine ⟨l0, by fperm hG, ?_⟩; rwa [hhashEq]
    · have hlen2 : 2 ≤ limbs.length := by
        have hne1 : limbs.length ≠ 1 :=
          fun h1 => hs1 (BitVec.eq_of_toNat_eq (by rw [hszEq, h1]; rfl))
        omega
      have hkGe : 2 ^ 64 ≤ k := by
        have htopNe : limbs[limbs.length - 1]! ≠ 0#64 :=
          (hInv p eo mpA mpS mpD limbs lcap ho hpay).2.2.2
        have go : ∀ (ls : List (BitVec 64)), 2 ≤ ls.length → ls[ls.length - 1]! ≠ 0#64 →
            2 ^ 64 ≤ limbsVal ls := by
          intro ls; induction ls with
          | nil => intro hl; simp at hl
          | cons a tl ih =>
            intro hl ht
            cases tl with
            | nil => simp at hl
            | cons b tl2 =>
              cases tl2 with
              | nil =>
                simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub] at ht
                have hbPos : 1 ≤ b.toNat :=
                  Nat.pos_of_ne_zero fun hz => ht (BitVec.eq_of_toNat_eq hz)
                simp only [limbsVal]; omega
              | cons c tl3 =>
                have ht' : (b :: c :: tl3)[(b :: c :: tl3).length - 1]! ≠ 0#64 := by
                  simpa [List.length_cons] using ht
                have hih := ih (by simp) ht'
                unfold limbsVal; omega
        rw [← hval]; exact go limbs hlen2 htopNe
      have hhashEq : 17#64 = lkNameNumHashPart k := by
        unfold lkNameNumHashPart; rw [ite_eq_right (by omega : ¬ k < 2 ^ 64)]
      refine ⟨mpS, mpD, LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ cell (t := i32) (p + 8#64) mpA ⋆
        cell64 (p + 16#64) mpD ⋆ region (p + 24#64) (eo.cap - 24) ⋆
        array64 mpD limbs ⋆
        region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (lcap - limbs.length * 8) ⋆ G, ?_⟩
      rw [ite_eq_right hs1]
      refine ⟨by fperm hG, ?_⟩; rwa [hhashEq]
  · cases hpe

/-- Direct `sfCanonΓL1` discharge of `lk_name_mk_num` (`v2NameMkNumSpec`). -/
theorem sfCanonΓL1_has_v2_name_mk_num (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_mk_num" v2NameMkNumSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns := by
    sub_spine_b2
  have hN : List.Sublist [lk_mix_hash, lk_name_num_hash_part, lk_name_hash, lk_name_mk_num]
      lkNameCore_fns := by sub_spine_b2
  have hCore : List.Sublist
      ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash,
        lk_name_num_hash_part, lk_name_hash] ++ [lk_name_mk_num]) lkCoreFullMod.fns := by
    have hMb : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64]
        lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact (hO.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
    have hNm : List.Sublist
        ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] ++
          [lk_mix_hash, lk_name_num_hash_part, lk_name_hash, lk_name_mk_num]) lkNameMod.fns :=
      hMb.append hN
    have hEq :
        ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] ++
          [lk_mix_hash, lk_name_num_hash_part, lk_name_hash, lk_name_mk_num]) =
        ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash,
          lk_name_num_hash_part, lk_name_hash] ++ [lk_name_mk_num]) := rfl
    rw [hEq] at hNm
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
    exact hNm.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))))
  have hMix : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_mix_hash" lkMixHashSpec :=
    b2_has_db_extra ro hnd 24 (by decide) lk_mix_hash rfl (by decide) rfl
  have hNH : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_hash" lkNameHashSpec :=
    b2_has_db_extra ro hnd 29 (by decide) lk_name_hash rfl (by decide) rfl
  have hNumH : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_num_hash_part" lkNameNumHashPartSpec :=
    b2_has_db_extra ro hnd 27 (by decide) lk_name_num_hash_part rfl (by decide) rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash,
      lk_name_num_hash_part, lk_name_hash]) (f := lk_name_mk_num)
    (lkCore_sub_rtCoreEnv_d2 hCore) (b2_allLive (by decide)) lk_name_mk_num_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) fun ⟨rt, preP, numP, ⟨⟩⟩ m Q hs => ?_
  rcases hs with ⟨H, ext, R, preN, k, F, hInv, hFr, hpre, hnum, hm, hQ⟩
  have hinvL : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hInv.1.2.2.2.2.2.1
  have hPreH : lkNameHashAt preP preN.hash m := v2_liveName_hashAt hinvL hpre
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  dsimp [lk_name_mk_num]; unfold Func.wp lk_name_mk_num_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hPreH ?_
  apply wp_call_of_spec; apply hNumH; dsimp only [vals, Arg.val]
  refine b2_liveNat_numHashPart hm hInv.1.2.2.2.1 hnum ?_
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_alloc_ctor_region ro hnd
  dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R0, hmU, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hgeom, hp0, hpAl, hpNs, halLe, hcapEq, _, _, hpFit, hpNone, hm1⟩
  · have hm1TZ := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    have hSwap : rcAdd1 (rcAdd1 R preP) numP = rcAdd1 (rcAdd1 R numP) preP := by
      funext q; unfold rcAdd1; split <;> split <;> omega
    clear hIns hKeep
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply b2_has_dec_extCore ro hnd; dsimp only [vals, Arg.val]
      refine v2HeapInv_dec hFr (hSwap ▸ hInv) hm1TZ fun _ H1 m2 hle1 _ h1 hm2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply b2_has_dec_extCore ro hnd; dsimp only [vals, Arg.val]
        refine v2HeapInv_dec hFr h1 hm2 fun _ H2 m3 hle2 _ h2 hm3 => ?_
        have hle02 := lkHeapLeOn_reach_trans (hle1.anti fun _ hr => b2_reach_mono_rcAdd1 hr) hle2
        have hq := hQ 0#64 H2 m3 hle02 (by rw [ite_eq_left rfl]; exact h2)
          (fun h => absurd rfl h) hm3
        clear hQ; sym => fsteps
  · have hcap32 : 32 ≤ cap := halLe
    have hcapLt : cap ≤ 2 ^ 64 := by omega
    let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
      region (p + 24#64) (cap - 24) ⋆ R0) m1 at hm1
    simp only [array64, sep_emp, show p + 8#64 + 8 = p + 16#64 from
      b2_bv64_add_assoc_eq p 8#64 8 16#64 (by decide)] at hm1
    rw [region_split_at (a := 8) (by omega) (by omega),
      b2_bv64_add_assoc_eq p 24#64 8#64 32#64 (by decide),
      show cap - 24 - 8 = cap - 32 by omega] at hm1
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 2 8) ⋆ region (p + 32#64) (cap - 32) ⋆ R0
    obtain ⟨oldH, hm1c⟩ := sep_ex_l.mp (sep_mono (fun _ h => b2_region_to_cell64 h)
      (by dsimp only [FK]; framecalc using hm1 :
        (region (p + 24#64) 8 ⋆ (cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆ FK)) m1))
    change (cell64 (p + 24#64) oldH ⋆
      (cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆ FK)) m1 at hm1c
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd
      dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [b2_ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1c,
        fun m2 hm2 => ?_⟩
      rw [b2_ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_set ro hnd
        dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [b2_ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [b2_ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_set_u64 ro hnd
          dsimp only [vals, Arg.val, lkCtorSetU64Spec]
          refine ⟨oldH, _, by rw [b2_ctor_u8_addr p 16 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [b2_ctor_u8_addr p 16 24#64 (by decide)] at hm4
          sym => fsteps; tactic =>
            let eo : LkHeapObj := {
              hdr := lkMkCtorHdr 2 2 8, cap := cap,
              pay := .ctor [preP, numP] (scalarToBytes i64 (LkName.num preN k).hash) }
            have hwfEo : eo.pay.Wf eo.hdr eo.cap := by
              dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr]
              rw [scalarToBytes_length, show [preP, numP].length = 2 from rfl]
              exact ⟨by decide, by decide, by decide, by omega, hcapLt⟩
            have hcsEo : LkObjCsSzWf eo := fun _ _ hp => by
              dsimp only [eo] at hp; cases hp
              dsimp only [eo]; rw [scalarToBytes_length, show [preP, numP].length = 2 from rfl,
                show (lkMkCtorHdr 2 2 8).csSz.toNat = 32 by decide]
              exact ⟨by decide, by omega⟩
            have hHashEq : lkMixHash preN.hash (lkNameNumHashPart k) = (LkName.num preN k).hash :=
              rfl
            have hm4Pay : (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                lkRtMetaMem rt rm' ⋆
                LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m4 := by
              dsimp only [eo, FK] at hm4 ⊢; rw [b2_ctor2_u64_pay_eq, ← hHashEq]; framecalc using hm4
            obtain ⟨hHnone, hmTZ'⟩ := hIns p cap regs' m4 eo.hdr eo.pay hgeom hp0 hpAl hpNs
              (by dsimp only [eo, lkMkCtorHdr]; decide) hpNone hwfEo rfl hm4Pay
            have hRlist : rcAddList R [preP, numP] = rcAdd1 (rcAdd1 R preP) numP := by
              funext q; simp only [rcAddList, rcAdd1]; split <;> split <;> omega
            have hpreL : LkLiveObjAtH H preP :=
              hInv.1.2.2.2.2.2.2.2 preP (by unfold rcSupp rcAdd1; simp; omega)
            have hnumL : LkLiveObjAtH H numP :=
              hInv.1.2.2.2.2.2.2.2 numP (by unfold rcSupp rcAdd1; simp)
            have hMdP : ∀ e, LiveExprIn (LkHeapMap.insert H p eo) p e →
                lkMDataDepth e ≤ 0 ∧ LkExprEmptyMData e := by
              intro e he
              cases e with
              | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
                rcases he with ⟨_, ⟨_, _, ⟨ox, hox, _, hoth, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
                · rw [lkHeapMap_insert_self] at hox; cases hox; simp [eo, lkMkCtorHdr] at hoth
                · cases hpe
              | const _ _ | app _ _ | mdata _ _ =>
                rcases he with ⟨_, _, ⟨_, _, ⟨ox, hox, ht, _, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
                · rw [lkHeapMap_insert_self] at hox; cases hox; simp [eo, lkMkCtorHdr] at ht
                · cases hpe
              | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
                rcases he with ⟨_, _, _, ⟨_, _, ⟨ox, hox, _, hoth, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
                · rw [lkHeapMap_insert_self] at hox; cases hox; simp [eo, lkMkCtorHdr] at hoth
                · cases hpe
              | letE _ _ _ _ _ =>
                rcases he with ⟨_, _, _, _, ⟨_, _, ⟨ox, hox, _, hoth, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
                · rw [lkHeapMap_insert_self] at hox; cases hox; simp [eo, lkMkCtorHdr] at hoth
                · cases hpe
            have ⟨hle, hInv'⟩ := v2HeapInv_insert_fresh_steal (hRlist ▸ hInv)
              hp0 hpNs hHnone rfl rfl
              (fun _ _ _ _ _ h => by cases h) hcsEo (fun c hc => by
                rcases List.mem_cons.mp hc with rfl | hc1
                · exact hpreL
                · rcases List.mem_cons.mp hc1 with rfl | hc2
                  · exact hnumL
                  · cases hc2) hMdP
            have hNm : LiveNameIn (LkHeapMap.insert H p eo) p (.num preN k) :=
              ⟨preP, numP, ⟨hp0, hpNs, Or.inl ⟨eo, lkHeapMap_insert_self H p eo,
                by dsimp only [eo, lkMkCtorHdr]; decide, rfl, rfl⟩⟩,
                liveNameIn_mono hle hpre, lkNatTwoZone_mono hle.to_lkHeapMono hnum⟩
            exact hQ p (LkHeapMap.insert H p eo) m4 hle.to_on
              (by rw [ite_eq_right hp0]; exact hInv')
              (fun _ => hNm) hmTZ'

end

#assert_std3 sfCanonΓL1_has_v2_mk_rec_name
#assert_std3 sfCanonΓL1_has_v2_level_mk_param
#assert_std3 sfCanonΓL1_has_v2_lparams_to_levels
#assert_std3 v2NameMkNumSpec
#assert_std3 sfCanonΓL1_has_v2_name_mk_num

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Builders
