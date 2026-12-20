/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeLvl
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Expr-DFS Invariants, `Mpz`/`String` Read Helpers, & Cleanup for `lk_expr_check_structural`
(`SingleFile/UnivAddDeclLeafTotalSafeStructBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 shard:

1. **Uniform `LiveExprIn` / `LiveLitIn` / `LiveNatIn` / `LiveStrIn` / `LiveLevelListIn`
   Extractors:**
   - `liveExpr_extract_lt`: extracts exact tag, `nobjs`, `objs`, `tail`, and `o.pay` for all 12
     `LkExpr` constructors;
   - `lkMpz_fields_sep` & `lkString_fields_sep`: exact C0 field & element-cell projections for
     `LkMpz` (`mp_alloc`, `mp_size`, `mp_d`, `mp_d[0]`, `mp_d[mp_size - 1]`) and `LkString`
     (`m_size`, `m_capacity`, `m_length`, trailing NUL byte).
2. **`ExprStkMatches` & `exprStkWeight` Termination Infrastructure:**
   - `isCompoundExpr`, `exprStkWeight`, `ExprStkMatches`, `exprStkMatches_push`,
     `exprStkMatches_pop`, `exprStkMatches_take_prefix`.
3. **Top-Level `lkExprCheckStructuralSafeSpec` & Exit-Cleanup WP (`lkStruct_cleanup_wp`):**
   - `lkExprCheckStructuralSafeSpec` (uniform across all `rt`, directly discharges
     `SfAddDeclLeafTotalSafe.hStSafe` via `LkDecodePreservesReach.refl`!);
   - `lkStruct_cleanup_wp`: destroys `vis`, frees `mraw`, frees `stk`, restores `w.live` EXACTLY,
     and re-packs `lkDecodeModel.inv rt st rest ⋆ F`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsContainers Runtime.ProofsHashMap
open Core.Abstract Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Env.Environment Env.Spec Env.ProofsUpstreamBase Env.ProofsDecl Env.ProofsEnv
open TypeChecker.EngineWpState
open Kernel FullWpCanon FullWpBadHdr FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivTcCicEnvWpLvlChk
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivAddDeclLeafTotalSafeBase UnivAddDeclLeafTotalSafeLvl
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclLeafTotalSafeStructBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. `LkExpr` / `LkLit` / `LkMpz` / `LkString` / `LkLevelList` Extractors -/

/-- Compound `LkExpr` constructors pushed onto the DFS post-order stack. -/
@[expose] def isCompoundExpr : LkExpr → Bool
  | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _
  | .mdata _ _ | .proj _ _ _ => true
  | _ => false

theorem liveExpr_extract_lt {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (o : LkHeapObj) (objs : List (BitVec 64)) (tail : List UInt8),
      H p = some o ∧
      o.hdr.other.toNat = objs.length ∧
      o.pay = .ctor objs (scalarToBytes i64 e.data ++ tail) ∧
      tail.length ≤ 1 ∧
      match e with
      | .bvar i => o.hdr.tag.toNat = 0 ∧ tail = [] ∧ ∃ ip, objs = [ip] ∧ LiveNatIn H ip i
      | .fvar nm => o.hdr.tag.toNat = 1 ∧ tail = [] ∧ ∃ np, objs = [np] ∧ LiveNameIn H np nm
      | .mvar nm => o.hdr.tag.toNat = 2 ∧ tail = [] ∧ ∃ np, objs = [np] ∧ LiveNameIn H np nm
      | .sort u => o.hdr.tag.toNat = 3 ∧ tail = [] ∧ ∃ up, objs = [up] ∧ LiveLevelIn H up u
      | .const nm us => o.hdr.tag.toNat = 4 ∧ tail = [] ∧
          ∃ np usp, objs = [np, usp] ∧ LiveNameIn H np nm ∧
            LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us usp
      | .app f a => o.hdr.tag.toNat = 5 ∧ tail = [] ∧
          ∃ fp ap, objs = [fp, ap] ∧ LiveExprIn H fp f ∧ LiveExprIn H ap a
      | .lam nm ty b _ => o.hdr.tag.toNat = 6 ∧ tail.length = 1 ∧
          ∃ np tp bp, objs = [np, tp, bp] ∧ LiveNameIn H np nm ∧
            LiveExprIn H tp ty ∧ LiveExprIn H bp b
      | .forallE nm ty b _ => o.hdr.tag.toNat = 7 ∧ tail.length = 1 ∧
          ∃ np tp bp, objs = [np, tp, bp] ∧ LiveNameIn H np nm ∧
            LiveExprIn H tp ty ∧ LiveExprIn H bp b
      | .letE nm ty v b _ => o.hdr.tag.toNat = 8 ∧ tail.length = 1 ∧
          ∃ np tp vp bp, objs = [np, tp, vp, bp] ∧ LiveNameIn H np nm ∧
            LiveExprIn H tp ty ∧ LiveExprIn H vp v ∧ LiveExprIn H bp b
      | .lit l => o.hdr.tag.toNat = 9 ∧ tail = [] ∧ ∃ lp, objs = [lp] ∧ LiveLitIn H lp l
      | .mdata _ b => o.hdr.tag.toNat = 10 ∧ tail = [] ∧
          ∃ mp bp, objs = [mp, bp] ∧ LiveExprIn H bp b
      | .proj nm idx b => o.hdr.tag.toNat = 11 ∧ tail = [] ∧
          ∃ sp ip bp, objs = [sp, ip, bp] ∧ LiveNameIn H sp nm ∧
            LiveNatIn H ip idx ∧ LiveExprIn H bp b := by
  cases e with
  | bvar i =>
    rcases h with ⟨ip, hc, hi, _⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [ip], [], ho, hno, by simpa using hpay, by simp, ht, rfl, ip, rfl, hi⟩
  | fvar nm =>
    rcases h with ⟨np, hc, hnm⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [np], [], ho, hno, by simpa using hpay, by simp, ht, rfl, np, rfl, hnm⟩
  | mvar nm =>
    rcases h with ⟨np, hc, hnm⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [np], [], ho, hno, by simpa using hpay, by simp, ht, rfl, np, rfl, hnm⟩
  | sort u =>
    rcases h with ⟨up, hc, hu, _⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [up], [], ho, hno, by simpa using hpay, by simp, ht, rfl, up, rfl, hu⟩
  | const nm us =>
    rcases h with ⟨np, usp, hc, hnm, hus, _⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [np, usp], [], ho, hno, by simpa using hpay, by simp, ht, rfl,
      np, usp, rfl, hnm, hus⟩
  | app f a =>
    rcases h with ⟨fp, ap, hc, hf, ha⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [fp, ap], [], ho, hno, by simpa using hpay, by simp, ht, rfl,
      fp, ap, rfl, hf, ha⟩
  | lam nm ty b bi =>
    rcases h with ⟨np, tp, bp, hc, hnm, hty, hb⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [np, tp, bp], [bi.toU8.toNat.toUInt8], ho, hno, hpay, by simp,
      ht, rfl, np, tp, bp, rfl, hnm, hty, hb⟩
  | forallE nm ty b bi =>
    rcases h with ⟨np, tp, bp, hc, hnm, hty, hb⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [np, tp, bp], [bi.toU8.toNat.toUInt8], ho, hno, hpay, by simp,
      ht, rfl, np, tp, bp, rfl, hnm, hty, hb⟩
  | letE nm ty v b nd =>
    rcases h with ⟨np, tp, vp, bp, hc, hnm, hty, hv, hb⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [np, tp, vp, bp], [if nd then 1 else 0], ho, hno, hpay, by simp,
      ht, rfl, np, tp, vp, bp, rfl, hnm, hty, hv, hb⟩
  | lit l =>
    rcases h with ⟨lp, hc, hl⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [lp], [], ho, hno, by simpa using hpay, by simp, ht, rfl, lp, rfl, hl⟩
  | mdata md b =>
    rcases h with ⟨mp, bp, hc, _, hb⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [mp, bp], [], ho, hno, by simpa using hpay, by simp, ht, rfl,
      mp, bp, rfl, hb⟩
  | proj nm idx b =>
    rcases h with ⟨sp, ip, bp, hc, hnm, hi, hb⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, [sp, ip, bp], [], ho, hno, by simpa using hpay, by simp, ht, rfl,
      sp, ip, bp, rfl, hnm, hi, hb⟩

theorem liveLit_extract_lt {H : LkHeapMap} {p : BitVec 64} {l : LkLiteral}
    (h : LiveLitIn H p l) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (o : LkHeapObj) (vp : BitVec 64),
      H p = some o ∧ o.hdr.other.toNat = 1 ∧ o.pay = .ctor [vp] [] ∧
      match l with
      | .natVal n => o.hdr.tag.toNat = 0 ∧ LiveNatIn H vp n
      | .strVal bs => o.hdr.tag.toNat = 1 ∧ LiveStrIn H vp bs := by
  cases l with
  | natVal n =>
    rcases h with ⟨vp, hc, hn⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, vp, ho, hno, hpay, ht, hn⟩
  | strVal bs =>
    rcases h with ⟨vp, hc, hs⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, vp, ho, hno, hpay, ht, hs⟩

theorem liveLevelList_extract_lt {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (h : LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us p) :
    match us with
    | [] => p = 1#64
    | u :: rest =>
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      ∃ (o : LkHeapObj) (hp tp : BitVec 64),
        H p = some o ∧ o.hdr.tag.toNat = 1 ∧ o.hdr.other.toNat = 2 ∧
        o.pay = .ctor [hp, tp] [] ∧ LiveLevelIn H hp u ∧
        LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) rest tp := by
  cases us with
  | nil => exact h
  | cons u rest =>
    rcases h with ⟨hp, tp, hc, hu, hrest⟩
    obtain ⟨hp0, hns, o, ho, ht, hno, hpay⟩ := liveCtor_extract_lt hc
    exact ⟨hp0, hns, o, hp, tp, ho, ht, hno, hpay, hu, hrest⟩

/-- Extract all C0 `LkMpz` fields (`hdr`, `mp_alloc`, `mp_size`, `mp_d`, and `limbs` array) from
a live `.mpz` object in `o.atPtr p ⋆ F`. -/
theorem lkMpz_fields_sep {p : BitVec 64} {o : LkHeapObj}
    {mpAlloc mpSize : BitVec 32} {mpD : BitVec 64} {limbs : List (BitVec 64)} {lcap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hpay : o.pay = .mpz mpAlloc mpSize mpD limbs lcap) (hm : (o.atPtr p ⋆ F) m) :
    ∃ F' : Mem 64 → Prop,
      (cell64 p o.hdr.toWord ⋆ cell (t := i32) (p + 8#64) mpAlloc ⋆
       cell (t := i32) (p + 12#64) mpSize ⋆ cell64 (p + 16#64) mpD ⋆
       (if mpD = 0#64 then emp else array64 mpD limbs) ⋆ F') m := by
  dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; dsimp only [LkObjPayload.atPtr] at hm
  have hhdr : LeanObjHdr.bytesRep.atPtr p o.hdr = cell64 p o.hdr.toWord := rfl
  rw [hhdr] at hm
  by_cases hd : mpD = 0#64
  · rw [ite_eq_left hd] at hm ⊢
    exact ⟨region (p + 24#64) (o.cap - 24) ⋆ F, by framecalc using hm⟩
  · rw [ite_eq_right hd] at hm ⊢
    exact ⟨region (p + 24#64) (o.cap - 24) ⋆
      region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (lcap - limbs.length * 8) ⋆ F,
      by framecalc using hm⟩

/-- Extract all C0 `LkString` fields (`hdr`, `m_size`, `m_capacity`, `m_length`, and trailing NUL
byte at `p + 32 + (m_size - 1)`) from a live `.string` object. -/
theorem lkString_fields_sep {p : BitVec 64} {o : LkHeapObj}
    {sz arrCap ulen : Nat} {bs : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hpay : o.pay = .string sz arrCap ulen (bs ++ [0]))
    (hsz : sz = bs.length + 1) (hfit : sz ≤ 2 ^ 64) (hm : (o.atPtr p ⋆ F) m) :
    ∃ F' : Mem 64 → Prop,
      (cell64 p o.hdr.toWord ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 arrCap) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 ulen) ⋆
       cell (t := i8) (p + 32#64 + BitVec.ofNat 64 bs.length) 0#8 ⋆ F') m := by
  dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; dsimp only [LkObjPayload.atPtr] at hm
  have hhdr : LeanObjHdr.bytesRep.atPtr p o.hdr = cell64 p o.hdr.toWord := rfl
  rw [hhdr] at hm
  have happ := eq_append_At (p + 32#64) bs [0] (by simp; omega)
  have h0 :
      Int.toBytes i8.bytes
        (BitVec.setWidth (8 * i8.bytes) (toBits i8 (0#8 : BitVec 8))).toInt =
      [0] := by decide
  have hbytes : bytes (p + 32#64) (bs ++ [0]) =
      (bytes (p + 32#64) bs ⋆ cell (t := i8) (p + 32#64 + BitVec.ofNat 64 bs.length) 0#8) := by
    unfold bytes cell; rw [h0]; exact happ
  rw [hbytes] at hm
  exact ⟨bytes (p + 32#64) bs ⋆
    region (p + BitVec.ofNat 64 (32 + (bs ++ [0]).length))
      (o.cap - (32 + (bs ++ [0]).length)) ⋆ F,
    by framecalc using hm⟩

/-! ## 2. `Expr` DFS Stack Weight & Matching Invariant -/

/-- Total termination weight of a ghost expression DFS stack `g : List (LkExpr × Bool)`. -/
@[expose] def exprStkWeight : List (LkExpr × Bool) → Nat
  | [] => 0
  | (e, post) :: rest => lkDfsFrameWeight (lkExprWeight e) post + exprStkWeight rest

theorem exprStkWeight_append (a b : List (LkExpr × Bool)) :
    exprStkWeight (a ++ b) = exprStkWeight a + exprStkWeight b := by
  induction a with
  | nil => simp [exprStkWeight]
  | cons x xs ih => rcases x with ⟨e, p⟩; simp only [List.cons_append, exprStkWeight, ih]; omega

/-- Matching between physical 2-word stack array `elems` (first `g.length` pairs) and `g`. -/
@[expose] def ExprStkMatches (H : LkHeapMap) (elems : List (BitVec 64))
    (g : List (LkExpr × Bool)) : Prop :=
  g.length * 2 ≤ elems.length ∧
  ∀ (k : Nat) (hk : k < g.length),
    let cur := elems.getD (k * 2) 0#64
    let post := elems.getD (k * 2 + 1) 0#64
    let (e, isPost) := g[k]'hk
    LiveExprIn H cur e ∧
    (if isPost then post = 1#64 ∧ isCompoundExpr e = true else post = 0#64)

private theorem list_getD_set_ne_st {α : Type} {xs : List α} {i j : Nat} {v d : α} (hne : j ≠ i) :
    (xs.set i v).getD j d = xs.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

private theorem list_getD_set_eq_st {α : Type} {xs : List α} {i : Nat} {v d : α}
    (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

theorem exprStkMatches_take_prefix {H : LkHeapMap} {oldVs newVs : List (BitVec 64)}
    {g : List (LkExpr × Bool)}
    (hm : ExprStkMatches H oldVs g) (hlen : g.length * 2 ≤ newVs.length)
    (hpref : newVs.take (g.length * 2) = oldVs.take (g.length * 2)) :
    ExprStkMatches H newVs g := by
  refine ⟨hlen, fun k hk => ?_⟩
  have hlt1 : k * 2 < g.length * 2 := by omega
  have hlt2 : k * 2 + 1 < g.length * 2 := by omega
  have hg1 : newVs.getD (k * 2) 0#64 = oldVs.getD (k * 2) 0#64 := by
    have h1 := congrArg (fun l => l.getD (k * 2) 0#64) hpref
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hlt1, ↓reduceIte] at h1
    exact h1
  have hg2 : newVs.getD (k * 2 + 1) 0#64 = oldVs.getD (k * 2 + 1) 0#64 := by
    have h2 := congrArg (fun l => l.getD (k * 2 + 1) 0#64) hpref
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hlt2, ↓reduceIte] at h2
    exact h2
  rw [hg1, hg2]; exact hm.2 k hk

theorem exprStkMatches_push {H : LkHeapMap} {elems : List (BitVec 64)}
    {g : List (LkExpr × Bool)} {cur post : BitVec 64} {e : LkExpr} {isPost : Bool}
    (hm : ExprStkMatches H elems g) (hcap : (g.length + 1) * 2 ≤ elems.length)
    (he : LiveExprIn H cur e)
    (hp : if isPost then post = 1#64 ∧ isCompoundExpr e = true else post = 0#64) :
    ExprStkMatches H ((elems.set (g.length * 2) cur).set (g.length * 2 + 1) post)
      (g ++ [(e, isPost)]) := by
  refine ⟨by simp; omega, fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < g.length
  · rw [list_getD_set_ne_st (by omega), list_getD_set_ne_st (by omega),
        list_getD_set_ne_st (by omega), list_getD_set_ne_st (by omega),
        List.getElem_append_left hlt]
    exact hm.2 k hlt
  · have hkEq : k = g.length := by omega
    subst hkEq
    rw [list_getD_set_ne_st (by omega), list_getD_set_eq_st (by omega),
        list_getD_set_eq_st (by simp; omega), List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact ⟨he, hp⟩

theorem exprStkMatches_pop {H : LkHeapMap} {elems : List (BitVec 64)}
    {g : List (LkExpr × Bool)} (hne : g ≠ []) (hm : ExprStkMatches H elems g) :
    ∃ (gInit : List (LkExpr × Bool)) (e : LkExpr) (isPost : Bool),
      g = gInit ++ [(e, isPost)] ∧
      gInit.length = g.length - 1 ∧
      ExprStkMatches H elems gInit ∧
      LiveExprIn H (elems.getD (gInit.length * 2) 0#64) e ∧
      (if isPost then elems.getD (gInit.length * 2 + 1) 0#64 = 1#64 ∧ isCompoundExpr e = true
       else elems.getD (gInit.length * 2 + 1) 0#64 = 0#64) ∧
      exprStkWeight g = exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight e) isPost := by
  obtain ⟨gInit, ⟨e, isPost⟩, hgEq⟩ := list_snoc_of_ne_nil_lt hne
  have hlenG : g.length = gInit.length + 1 := by rw [hgEq]; simp
  have hlenEl : g.length * 2 ≤ elems.length := hm.1
  have hltLast : gInit.length < g.length := by omega
  have hgetLast : g[gInit.length]'hltLast = (e, isPost) := by
    subst hgEq; rw [List.getElem_append_right (Nat.le_refl _)]; simp
  refine ⟨gInit, e, isPost, hgEq, by omega, ⟨by omega, fun k hk => ?_⟩, ?_, ?_, ?_⟩
  · have hk' : k < g.length := by omega
    have hge : g[k]'hk' = gInit[k]'hk := by subst hgEq; exact List.getElem_append_left hk
    have h := hm.2 k hk'; rwa [hge] at h
  · have h := hm.2 gInit.length hltLast; rw [hgetLast] at h; exact h.1
  · have h := hm.2 gInit.length hltLast; rw [hgetLast] at h; exact h.2
  · rw [hgEq, exprStkWeight_append]; simp [exprStkWeight]

/-! ## 3. `lkExprCheckStructuralSafeSpec` & Exit-Cleanup WP -/

/-- Total-safety specification of `lk_expr_check_structural(rt, e)` directly over
`lkDecodeModel.inv rt st rest ⋆ F`: preserves `st`, `rest`, and `F` 100% unchanged (modulo
internal `MultiHeapInv` region updates)! Uniform across all `rt`. -/
@[expose] def lkExprCheckStructuralSafeSpec : Spec [i64, i64] [i32] :=
  fun (rt, e, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (eV : LkExpr) (F : Mem 64 → Prop),
      LiveExprIn st.1 e eV ∧
      (lkDecodeModel.inv rt st rest ⋆ F) m ∧
      ∀ (rc : BitVec 32) (m' : Mem 64),
        (lkDecodeModel.inv rt st rest ⋆ F) m' → Q (rc, ()) m'

theorem lkExprCheckStructuralSafeSpec_mono : SpecMono lkExprCheckStructuralSafeSpec := by
  rintro ⟨rt, e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, eV, F, he, hm, hQ⟩ hi
  exact ⟨st, rest, eV, F, he, hm, fun rc m' hm' => hi _ _ (hQ rc m' hm')⟩

theorem lkExprCheckStructuralSafeSpec_xfree : lkExprCheckStructuralSafeSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Loop invariant for `lk_expr_check_structural` over `LkDecodeZoneData`. -/
@[expose] def StructSafeInv (rt mraw : BitVec 64) (mcap : Nat)
    (H : LkHeapMap) (addrs : List (BitVec 64)) (live0 : AllocMap) (R0 : Mem 64 → Prop)
    (st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × List (LkExpr × Bool))
    (mL : Mem 64) : Prop :=
  let (cap, stk, top, _err, g) := st
  ∃ (regs : List RegionEntry) (scap : Nat) (elems : List (BitVec 64))
    (sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)),
    stk ≠ 0#64 ∧ AllocMap.insert live0 mraw mcap stk = none ∧
    32 ≤ cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧
    cap.toNat * 16 ≤ scap ∧ scap ≤ 2 ^ 64 ∧
    elems.length = cap.toNat * 2 ∧
    top.toNat = g.length ∧ g.length ≤ cap.toNat ∧
    ExprStkMatches H elems g ∧
    (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆
     region (mraw + 32#64) (mcap - 32) ⋆
     array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
       (scap - elems.length * 8) ⋆
     lkHeapObjsMem H addrs ⋆ R0) mL

/-- Cleanup after `lk_expr_check_structural`'s DFS loop:
`lk_hmap_destroy(&rt->mh, vis); c0_mheap_free(&rt->mh, mraw); c0_mheap_free(&rt->mh, stk);`
`return err;` restores `live0` EXACTLY! -/
theorem lkStruct_cleanup_wp {Γ : Env} {rt mraw cap stk : BitVec 64} {err : BitVec 32}
    {mcap scap : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {live0 : AllocMap}
    {R0 : Mem 64 → Prop} {regs : List RegionEntry} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {mL : Mem 64} {Q : Post [i32]}
    (hDestroy : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hmNe : mraw ≠ 0#64) (hmNone : live0 mraw = none) (hmLe : 32 ≤ mcap) (hmFit : mcap ≤ 2 ^ 64)
    (hstkNe : stk ≠ 0#64) (hstkNone : AllocMap.insert live0 mraw mcap stk = none)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2)
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆
      array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
        (scap - elems.length * 8) ⋆
      lkHeapObjsMem H addrs ⋆ R0) mL)
    (hQ : ∀ (regs' : List RegionEntry) (m' : Mem 64),
      (MultiHeapInv rt regs' live0 ⋆ lkHeapObjsMem H addrs ⋆ R0) m' → Q (err, ()) m') :
    wp Γ Q (fun _ _ _ _ => False)
      (.call (as := [i64, i64]) (bs := []) "lk_hmap_destroy"
        (Arg.var (t := i64) rt, Arg.var (t := i64) mraw, ()) fun _ =>
        .call (as := [i64, i64]) (bs := []) "c0_mheap_free"
          (Arg.var (t := i64) rt, Arg.var (t := i64) mraw, ()) fun _ =>
          .call (as := [i64, i64]) (bs := []) "c0_mheap_free"
            (Arg.var (t := i64) rt, Arg.var (t := i64) stk, ()) fun _ =>
            .ret (Arg.var (t := i32) err, ())) mL := by
  have hnePair : stk ≠ mraw := fun heq => by
    rw [heq, AllocMap.insert_self] at hstkNone; cases hstkNone
  have hstkNone0 : live0 stk = none := by rwa [AllocMap.insert_ne _ hnePair] at hstkNone
  apply wp_call_of_spec; apply hDestroy; dsimp only [vals, Arg.val]
  refine lkLeafHmap_destroy_step
    (R := region (mraw + 32#64) (mcap - 32) ⋆
          array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
            (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0)
    (by framecalc using hmL) fun regs1 m1 hm1 => ?_
  have hmRegM :
      (MultiHeapInv rt regs1 (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap) ⋆
      region mraw mcap ⋆
      (array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
        (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0)) m1 := by
    have h0 : (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆ region (mraw + 32#64) (mcap - 32) ⋆
        (MultiHeapInv rt regs1 (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap) ⋆
         array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
           (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0)) m1 := by framecalc using hm1
    have h1 := hmapHdr_slack_to_region hmLe hmFit h0
    framecalc using h1
  have hmLive : (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap) mraw = some mcap := by
    rw [AllocMap.insert_ne _ hnePair.symm, AllocMap.insert_self]
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs1, AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap,
    array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
      (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0, ?_⟩
  rw [ite_eq_right hmNe]
  refine ⟨mcap, hmLive, hmRegM, fun regs2 m2 _ hm2 => ?_⟩
  have hlive2 : (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap).erase mraw =
      AllocMap.insert live0 stk scap := by
    rw [allocMap_erase_insert_comm_ne hnePair.symm, allocMap_erase_insert_self_of_none hmNone]
  rw [hlive2] at hm2
  have hmRegS : (MultiHeapInv rt regs2 (AllocMap.insert live0 stk scap) ⋆ region stk scap ⋆
      (lkHeapObjsMem H addrs ⋆ R0)) m2 := by
    have h0 : (array64 stk elems ⋆
        region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
        (MultiHeapInv rt regs2 (AllocMap.insert live0 stk scap) ⋆
         lkHeapObjsMem H addrs ⋆ R0)) m2 := by framecalc using hm2
    have h1 := array64_slack_to_region (by omega) hscapFit h0
    framecalc using h1
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs2, AllocMap.insert live0 stk scap, lkHeapObjsMem H addrs ⋆ R0, ?_⟩
  rw [ite_eq_right hstkNe]
  refine ⟨scap, AllocMap.insert_self live0 stk scap, hmRegS, fun regs3 m3 _ hm3 => ?_⟩
  rw [allocMap_erase_insert_self_of_none hstkNone0] at hm3
  exact hQ regs3 m3 (by framecalc using hm3)

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 isCompoundExpr
#assert_std3 liveExpr_extract_lt
#assert_std3 liveLit_extract_lt
#assert_std3 liveLevelList_extract_lt
#assert_std3 lkMpz_fields_sep
#assert_std3 lkString_fields_sep
#assert_std3 exprStkWeight
#assert_std3 exprStkWeight_append
#assert_std3 ExprStkMatches
#assert_std3 exprStkMatches_take_prefix
#assert_std3 exprStkMatches_push
#assert_std3 exprStkMatches_pop
#assert_std3 lkExprCheckStructuralSafeSpec
#assert_std3 lkExprCheckStructuralSafeSpec_mono
#assert_std3 lkExprCheckStructuralSafeSpec_xfree
#assert_std3 StructSafeInv
#assert_std3 lkStruct_cleanup_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructBase
